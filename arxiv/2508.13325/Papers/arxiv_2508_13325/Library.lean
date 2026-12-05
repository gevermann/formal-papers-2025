module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "An Infinite Library",
   arXiv:2508.13325, https://arxiv.org/abs/2508.13325v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13325.Book
public import Papers.arxiv_2508_13325.CozeroCompletion

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# An Infinite Library and Sharpness of the Cozero Completion

This module formalizes Section 3 and the headline topological and lattice-theoretic results of Klaas
Pieter Hart, *An Infinite Library* (`arXiv:2508.13325v1`), under standard Lean axioms.

Starting from the doubly indexed sheet space $(N \times \mathbb{N} \times \mathbb{N}) \cup
\{\infty\}$ (`PreLibrary`), where basic neighborhoods of $\infty$ are the diagonal tails
$$V_k = \{\infty\} \cup \bigcup_{m \ge k} \bigcup_{n \ge k} N \times \{(m, n)\},$$
we apply F. B. Jones's alternating rational/irrational sewing construction independently along each
column $m \in \mathbb{N}$ to obtain the quotient space $L$ (`Library`):

- **Decomposition into clopen column books and $\infty$**: each column $m \in \mathbb{N}$ embeds
  both openly and closedly as a copy $B_m$ (`libraryBook m`) of Jones's book `Book`, the books
  $\{B_m\}_{m \in \mathbb{N}}$ are pairwise disjoint clopen subspaces of $L$, and
  $L = \bigl(\bigcup_{m \in \mathbb{N}} B_m\bigr) \cup \{\infty\}$.
- **Closed quotient projection, $T_3$ regularity, and first-countability**: the quotient map
  $\pi : (N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\} \to L$ (`libraryQuotient`) is a
  closed map; for every $k \in \mathbb{N}$, the image $V_{k + 1}$ (`libraryBasicNhds (k + 1)`) is a
  closed neighborhood of $\infty$ contained in the interior of $V_k$; and $L$ is first-countable and
  $T_3$ (regular and $T_1$).
- **Failure of complete regularity at $\infty$**: any continuous map $f : L \to [0, 1]$ vanishing on
  the initial axes (or even on the initial rational seams across all columns) vanishes along a
  single dense $G_\delta$-subset $G \subseteq \mathbb{R}$ on every sheet $(m, n)$ with $n \ge 1$,
  which converges to $\infty$ along $m = k$, $n = k + 1$, forcing $f(\infty) = 0$. Hence $L$ is not
  completely regular.
- **Singleton zero-sets, $F_\sigma$/$G_\delta$ sets, and point-wise complete regularity**: every
  point $z \neq \infty$ can be separated from any disjoint closed set by a continuous map into
  $[0, 1]$ (`exists_continuous_unitInterval_of_ne_libraryInfty`); the continuous function taking
  value $2^{-m}$ on $B_m$ and $0$ at $\infty$ (`libraryInftyZeroMap`) witnesses
  $\{\infty\} \in \mathcal{Z}(L)$, while zero-set witnesses on `Book` extend by $1$ outside each
  clopen column $B_m$; moreover, every open subset of $L$ is $F_\sigma$ (`TopologicalSpace.IsFσ`)
  and every closed subset of $L$ is $G_\delta$.
- **Sharpness of Bezhanishvili's Dedekind–MacNeille completion theorem**: in $L$, the cozero
  sublattice $\mathrm{Coz}(L)$ is meet-dense in $\mathrm{O}(L)$ (since singletons are zero-sets)
  but not join-dense (since $L$ is not completely regular), demonstrating that complete regularity
  cannot be weakened to regularity in the Dedekind–MacNeille characterization of $\mathrm{O}(X)$
  over $\mathrm{Coz}(X)$.

## Main declarations

- `Papers.arxiv_2508_13325.PreLibrary`, `Papers.arxiv_2508_13325.preLibraryBasicNhds`,
  `Papers.arxiv_2508_13325.preLibrarySetoid`, `Papers.arxiv_2508_13325.Library`,
  `Papers.arxiv_2508_13325.libraryQuotient`, `Papers.arxiv_2508_13325.libraryInfty`:
  the pre-quotient space $(N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\}$, its columnwise
  Jones equivalence relation, the library $L$, and the point $\infty \in L$.
- `Papers.arxiv_2508_13325.libraryBookEmbed`, `Papers.arxiv_2508_13325.libraryBook`,
  `Papers.arxiv_2508_13325.libraryBasicNhds`, `Papers.arxiv_2508_13325.isClopen_libraryBook`,
  `Papers.arxiv_2508_13325.isOpenEmbedding_libraryBookEmbed`,
  `Papers.arxiv_2508_13325.isClosedEmbedding_libraryBookEmbed`,
  `Papers.arxiv_2508_13325.univ_eq_iUnion_libraryBook_union_infty`,
  `Papers.arxiv_2508_13325.libraryBasicNhds_succ_subset_interior`:
  clopen column books $B_m$ and closed basic neighborhoods $V_k$ at $\infty$.
- `Papers.arxiv_2508_13325.isClosedMap_libraryQuotient`,
  `Papers.arxiv_2508_13325.instT1SpaceLibrary`,
  `Papers.arxiv_2508_13325.instFirstCountableTopologyLibrary`,
  `Papers.arxiv_2508_13325.instRegularSpaceLibrary`,
  `Papers.arxiv_2508_13325.instT3SpaceLibrary`:
  closedness of $\pi$, first-countability, and $T_3$ regularity of $L$.
- `Papers.arxiv_2508_13325.libraryZeroSheetAxes`,
  `Papers.arxiv_2508_13325.libraryZeroSheetRationals`,
  `Papers.arxiv_2508_13325.apply_libraryInfty_eq_zero_of_zero_on_axes`,
  `Papers.arxiv_2508_13325.exists_continuous_unitInterval_of_ne_libraryInfty`,
  `Papers.arxiv_2508_13325.not_completelyRegularSpace_library`,
  `Papers.arxiv_2508_13325.regularSpace_and_not_completelyRegularSpace_library`:
  propagation of zeros to $\infty$ via Baire category, complete regularity away from $\infty$,
  and failure of complete regularity at $\infty$.
- `Papers.arxiv_2508_13325.libraryInftyZeroMap`,
  `Papers.arxiv_2508_13325.singleton_libraryInfty_mem_zeroSets`,
  `Papers.arxiv_2508_13325.singleton_mem_zeroSets_library`,
  `Papers.arxiv_2508_13325.isFSigma_of_isOpen_library`,
  `Papers.arxiv_2508_13325.isGδ_of_isClosed_library`,
  `Papers.arxiv_2508_13325.library_main_theorem`,
  `Papers.arxiv_2508_13325.library_firstCountable_t3_summary`:
  singleton zero-sets, $F_\sigma$/$G_\delta$ sets, and the main summary theorems on $L$.
- `Papers.arxiv_2508_13325.cozeroOpens_infDense_library`,
  `Papers.arxiv_2508_13325.not_cozeroOpens_supDense_library`,
  `Papers.arxiv_2508_13325.not_isCanonicalDMCompletionOfCozero_library`,
  `Papers.arxiv_2508_13325.not_exists_orderIso_dedekindCut_cozeroOpens_library`,
  `Papers.arxiv_2508_13325.exists_t3Space_singleton_zeroSets_not_dmCompletion`,
  `Papers.arxiv_2508_13325.exists_t3Space_singleton_zeroSets_not_exists_orderIso_dmCompletion`:
  sharpness of Bezhanishvili's Dedekind–MacNeille completion characterization.

## Source correspondence

- `library.tex`, lines 47–51 and 69–87 (Abstract and Introduction):
  `instFirstCountableTopologyLibrary`, `library_main_theorem`, `library_firstCountable_t3_summary`.
- `library.tex`, lines 375–388 (construction of
  $(N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\}$, $V_k$, column books $B_m$, and $L$):
  `PreLibrary`, `preLibraryBasicNhds`, `preLibrarySetoid`, `Library`, `libraryQuotient`,
  `libraryInfty`, `libraryBookEmbed`, `libraryBook`, `libraryBasicNhds`,
  `univ_eq_iUnion_libraryBook_union_infty`, `isClopen_libraryBook`.
- `library.tex`, lines 389–406 (regularity vs. non-complete
  regularity of $L$): `libraryBasicNhds_succ_subset_interior`, `instRegularSpaceLibrary`,
  `apply_libraryInfty_eq_zero_of_zero_on_axes`,
  `exists_continuous_unitInterval_of_ne_libraryInfty`, `not_completelyRegularSpace_library`,
  `regularSpace_and_not_completelyRegularSpace_library`.
- `library.tex`, lines 408–417 (every singleton in $L$ is a
  zero-set): `libraryInftyZeroMap`, `zeroSet_libraryInftyZeroMap`,
  `singleton_libraryInfty_mem_zeroSets`, `singleton_mem_zeroSets_library`.
- `library.tex`, lines 421–433 (closedness of $\pi$, open sets are
  $F_\sigma$, closed sets are $G_\delta$, and main theorem): `isClosedMap_libraryQuotient`,
  `isFSigma_of_isOpen_library`, `isGδ_of_isClosed_library`, `library_main_theorem`.
- `library.tex`, lines 435–449 (sharpness of Dedekind–MacNeille
  completion of $\mathrm{Coz}(X)$): `cozeroOpens_infDense_library`,
  `not_cozeroOpens_supDense_library`, `not_isCanonicalDMCompletionOfCozero_library`,
  `not_exists_orderIso_dedekindCut_cozeroOpens_library`,
  `exists_t3Space_singleton_zeroSets_not_dmCompletion`,
  `exists_t3Space_singleton_zeroSets_not_exists_orderIso_dmCompletion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13325

open Filter Set PaperLib.TopologicalSpace TopologicalSpace Topology

/-! ### 1. Construction of $(N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\}$ (`PreLibrary`)
and the Library $L$ (`Library`) -/

private lemma isOpen_prod_nat_nat_iff {X : Type*} [TopologicalSpace X] {W : Set (X × ℕ × ℕ)} :
    IsOpen W ↔ ∀ m n : ℕ, IsOpen {x : X | (x, m, n) ∈ W} := by
  refine ⟨fun hW m n ↦ hW.preimage (continuous_id.prodMk continuous_const), fun h ↦ ?_⟩
  have heq : W = ⋃ mn : ℕ × ℕ, {x : X | (x, mn.1, mn.2) ∈ W} ×ˢ ({mn} : Set (ℕ × ℕ)) := by
    ext ⟨x, m, n⟩; simp
  rw [heq]
  exact isOpen_iUnion fun mn ↦ (h mn.1 mn.2).prod (isOpen_discrete {mn})

/-- Underlying carrier of the doubly indexed sheet space
$(N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\}$ prior to applying Jones's sewing quotient
along each column $m \in \mathbb{N}$. -/
inductive PreLibrary : Type
  | sheet (p : NiemytzkyPlane) (m n : ℕ) : PreLibrary
  | infty : PreLibrary

/-- `PreLibrary` is inhabited by `PreLibrary.infty`. -/
instance instInhabitedPreLibrary : Inhabited PreLibrary := ⟨PreLibrary.infty⟩

/-- `PreLibrary` is nontrivial. -/
instance instNontrivialPreLibrary : Nontrivial PreLibrary :=
  ⟨⟨PreLibrary.sheet (niemytzkyBoundaryPt 0) 0 0, PreLibrary.infty, nofun⟩⟩

/-- Basic neighborhood $V_k = \{\infty\} \cup \bigcup_{m \ge k} \bigcup_{n \ge k}
N \times \{(m, n)\}$ of `PreLibrary.infty`. -/
def preLibraryBasicNhds (k : ℕ) : Set PreLibrary :=
  {PreLibrary.infty} ∪ {x | ∃ p m n, m ≥ k ∧ n ≥ k ∧ x = PreLibrary.sheet p m n}

/-- Explicit equational unfolding of `preLibraryBasicNhds`. -/
lemma preLibraryBasicNhds_def (k : ℕ) :
    preLibraryBasicNhds k =
      {PreLibrary.infty} ∪ {x | ∃ p m n, m ≥ k ∧ n ≥ k ∧ x = PreLibrary.sheet p m n} :=
  rfl

/-- Membership characterization for `preLibraryBasicNhds k`. -/
@[simp, grind =]
lemma mem_preLibraryBasicNhds {k : ℕ} {x : PreLibrary} :
    x ∈ preLibraryBasicNhds k ↔
      x = PreLibrary.infty ∨ ∃ p m n, m ≥ k ∧ n ≥ k ∧ x = PreLibrary.sheet p m n :=
  Iff.rfl

private lemma sheet_mem_preLibraryBasicNhds_iff {k m n : ℕ} {p : NiemytzkyPlane} :
    PreLibrary.sheet p m n ∈ preLibraryBasicNhds k ↔ k ≤ m ∧ k ≤ n := by
  simp

private lemma preLibraryBasicNhds_antitone : Antitone preLibraryBasicNhds := by
  intro k₁ k₂ hk x hx
  rcases mem_preLibraryBasicNhds.mp hx with rfl | ⟨p, m, n, hm, hn, rfl⟩
  exacts [Or.inl rfl, Or.inr ⟨p, m, n, hk.trans hm, hk.trans hn, rfl⟩]

/-- Topology on `PreLibrary`: a subset $W$ is open if and only if its slice on every sheet
$N \times \{(m, n)\}$ is open in `NiemytzkyPlane` and, whenever $\infty \in W$, $W$ contains
`preLibraryBasicNhds k` for some $k \in \mathbb{N}$. -/
instance instTopologicalSpacePreLibrary : TopologicalSpace PreLibrary where
  IsOpen W :=
    (∀ m n : ℕ, IsOpen {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ W}) ∧
      (PreLibrary.infty ∈ W → ∃ k : ℕ, preLibraryBasicNhds k ⊆ W)
  isOpen_univ := ⟨fun _ _ ↦ isOpen_univ, fun _ ↦ ⟨0, Set.subset_univ _⟩⟩
  isOpen_inter W₁ W₂ hW₁ hW₂ := by
    refine ⟨fun m n ↦ (hW₁.1 m n).inter (hW₂.1 m n), fun ⟨h₁, h₂⟩ ↦ ?_⟩
    rcases hW₁.2 h₁ with ⟨k₁, hk₁⟩
    rcases hW₂.2 h₂ with ⟨k₂, hk₂⟩
    exact ⟨max k₁ k₂, fun x hx ↦
      ⟨hk₁ (preLibraryBasicNhds_antitone (le_max_left k₁ k₂) hx),
        hk₂ (preLibraryBasicNhds_antitone (le_max_right k₁ k₂) hx)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun m n ↦ ?_, fun ⟨W, hWS, hinf⟩ ↦ ?_⟩
    · have heq : {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ ⋃₀ S} =
          ⋃ W ∈ S, {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ W} := by
        ext p; simp
      rw [heq]
      exact isOpen_biUnion fun W hWS ↦ (hS W hWS).1 m n
    · rcases (hS W hWS).2 hinf with ⟨k, hk⟩
      exact ⟨k, hk.trans (Set.subset_sUnion_of_mem hWS)⟩

/-- Explicit equational unfolding of `IsOpen` on `PreLibrary`. -/
lemma isOpen_preLibrary_def (W : Set PreLibrary) :
    IsOpen W =
      ((∀ m n : ℕ, IsOpen {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ W}) ∧
        (PreLibrary.infty ∈ W → ∃ k : ℕ, preLibraryBasicNhds k ⊆ W)) :=
  rfl

/-- Characterization of open subsets of `PreLibrary`. -/
@[grind =]
lemma isOpen_preLibrary_iff {W : Set PreLibrary} :
    IsOpen W ↔
      (∀ m n : ℕ, IsOpen {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ W}) ∧
        (PreLibrary.infty ∈ W → ∃ k : ℕ, preLibraryBasicNhds k ⊆ W) :=
  Iff.rfl

/-- Every basic neighborhood `preLibraryBasicNhds k` is open in `PreLibrary`. -/
theorem isOpen_preLibraryBasicNhds (k : ℕ) : IsOpen (preLibraryBasicNhds k) :=
  isOpen_preLibrary_iff.mpr
    ⟨fun m n ↦ by by_cases h : k ≤ m ∧ k ≤ n <;> simp [h], fun _ ↦ ⟨k, Subset.rfl⟩⟩

/-- Every basic neighborhood `preLibraryBasicNhds k` is closed (hence clopen) in `PreLibrary`. -/
theorem isClosed_preLibraryBasicNhds (k : ℕ) : IsClosed (preLibraryBasicNhds k) := by
  rw [← isOpen_compl_iff, isOpen_preLibrary_iff]
  exact ⟨fun m n ↦ by by_cases h : k ≤ m ∧ k ≤ n <;> simp [h], fun hinf ↦ (hinf (Or.inl rfl)).elim⟩

/-- The countable family `{preLibraryBasicNhds k | k ∈ ℕ}` forms a neighborhood basis at
`PreLibrary.infty`. -/
theorem hasBasis_nhds_preLibrary_infty :
    (𝓝 PreLibrary.infty).HasBasis (fun _ : ℕ ↦ True) preLibraryBasicNhds := by
  rw [Filter.hasBasis_iff]
  intro S
  refine ⟨fun hS ↦ ?_, fun ⟨k, _, hsub⟩ ↦
    mem_of_superset ((isOpen_preLibraryBasicNhds k).mem_nhds (Or.inl rfl)) hsub⟩
  rcases mem_nhds_iff.mp hS with ⟨W, hWS, hW_open, hinfW⟩
  rcases (isOpen_preLibrary_iff.mp hW_open).2 hinfW with ⟨k, hk⟩
  exact ⟨k, trivial, hk.trans hWS⟩

/-- The sheet inclusion `(p, m, n) ↦ PreLibrary.sheet p m n` is an open topological embedding of
`NiemytzkyPlane × ℕ × ℕ` into `PreLibrary`. -/
theorem isOpenEmbedding_preLibrary_sheet :
    Topology.IsOpenEmbedding
      (fun q : NiemytzkyPlane × ℕ × ℕ ↦ PreLibrary.sheet q.1 q.2.1 q.2.2) := by
  let ι : NiemytzkyPlane × ℕ × ℕ → PreLibrary := fun q ↦ PreLibrary.sheet q.1 q.2.1 q.2.2
  have hinj : Function.Injective ι := by
    rintro ⟨p₁, m₁, n₁⟩ ⟨p₂, m₂, n₂⟩ h
    injection h with hp hm hn
    exact Prod.ext hp (Prod.ext hm hn)
  have hcont : Continuous ι :=
    continuous_def.mpr fun W hW ↦ isOpen_prod_nat_nat_iff.mpr (isOpen_preLibrary_iff.mp hW).1
  have hopen : IsOpenMap ι := fun U hU ↦ by
    rw [isOpen_preLibrary_iff]
    refine ⟨fun m n ↦ ?_, fun ⟨q, _, hq⟩ ↦ by cases hq⟩
    have heq : {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ ι '' U} =
        {p : NiemytzkyPlane | (p, m, n) ∈ U} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_image, ι]
      exact ⟨fun ⟨⟨q, m', n'⟩, hU', heq'⟩ ↦ by cases heq'; exact hU',
        fun hpU ↦ ⟨(p, m, n), hpU, rfl⟩⟩
    rw [heq]
    exact (isOpen_prod_nat_nat_iff.mp hU) m n
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

/-- The singleton `{PreLibrary.infty}` is closed in `PreLibrary`. -/
theorem isClosed_singleton_preLibrary_infty :
    IsClosed ({PreLibrary.infty} : Set PreLibrary) := by
  rw [← isOpen_compl_iff]
  have hrange :
      Set.range (fun q : NiemytzkyPlane × ℕ × ℕ ↦ PreLibrary.sheet q.1 q.2.1 q.2.2) =
        ({PreLibrary.infty} : Set PreLibrary)ᶜ := by
    ext x
    cases x with
    | sheet p m n => exact ⟨fun _ ↦ nofun, fun _ ↦ ⟨(p, m, n), rfl⟩⟩
    | infty => simp
  rw [← hrange]
  exact isOpenEmbedding_preLibrary_sheet.isOpen_range

private lemma isClosed_image_preLibrary_sheet {K : Set NiemytzkyPlane} (hK : IsClosed K)
    (m n : ℕ) : IsClosed ((fun p : NiemytzkyPlane ↦ PreLibrary.sheet p m n) '' K) := by
  rw [← isOpen_compl_iff, isOpen_preLibrary_iff]
  refine ⟨fun m' n' ↦ ?_, fun _ ↦ ⟨m + 1, ?_⟩⟩
  · by_cases h : m' = m ∧ n' = n
    · rcases h with ⟨rfl, rfl⟩
      convert hK.isOpen_compl using 1
      ext p; simp
    · have h_univ :
          {p : NiemytzkyPlane |
            PreLibrary.sheet p m' n' ∈
              ((fun q : NiemytzkyPlane ↦ PreLibrary.sheet q m n) '' K)ᶜ} = Set.univ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, PreLibrary.sheet.injEq,
          Set.mem_univ, iff_true]
        rintro ⟨q, _, rfl, hmm, hnn⟩
        exact h ⟨hmm.symm, hnn.symm⟩
      rw [h_univ]
      exact isOpen_univ
  · rintro x (rfl | ⟨p, m', n', hm', _, rfl⟩) ⟨q, _, hq⟩
    · cases hq
    · injection hq with _ hmm _
      omega

/-- Equivalence relation on `PreLibrary` applying Jones's book equivalence `bookSetoid` along each
column $m \in \mathbb{N}$ while leaving `PreLibrary.infty` isolated. -/
def preLibrarySetoid : Setoid PreLibrary where
  r x y :=
    match x, y with
    | PreLibrary.sheet p₁ m₁ n₁, PreLibrary.sheet p₂ m₂ n₂ =>
        m₁ = m₂ ∧ bookSetoid.r (p₁, n₁) (p₂, n₂)
    | PreLibrary.infty, PreLibrary.infty => True
    | _, _ => False
  iseqv := by
    refine ⟨fun x ↦ ?_, fun {x y} h ↦ ?_, fun {x y z} h₁₂ h₂₃ ↦ ?_⟩
    · cases x
      exacts [⟨rfl, bookSetoid.refl _⟩, trivial]
    · cases x <;> cases y
      exacts [⟨h.1.symm, bookSetoid.symm h.2⟩, h, h, trivial]
    · cases x <;> cases y <;> cases z
      exacts [⟨h₁₂.1.trans h₂₃.1, bookSetoid.trans h₁₂.2 h₂₃.2⟩, h₂₃.elim, h₁₂.elim, h₁₂.elim,
        h₁₂.elim, h₁₂.elim, h₂₃.elim, trivial]

/-- Explicit equational unfolding of `preLibrarySetoid.r`. -/
lemma preLibrarySetoid_rel_def (x y : PreLibrary) :
    preLibrarySetoid.r x y =
      match x, y with
      | PreLibrary.sheet p₁ m₁ n₁, PreLibrary.sheet p₂ m₂ n₂ =>
          m₁ = m₂ ∧ bookSetoid.r (p₁, n₁) (p₂, n₂)
      | PreLibrary.infty, PreLibrary.infty => True
      | _, _ => False :=
  rfl

/-- Characterization of `preLibrarySetoid.r`. -/
@[grind =]
theorem preLibrarySetoid_rel_iff {x y : PreLibrary} :
    preLibrarySetoid.r x y ↔
      (x = PreLibrary.infty ∧ y = PreLibrary.infty) ∨
        ∃ p₁ m₁ n₁ p₂ m₂ n₂,
          x = PreLibrary.sheet p₁ m₁ n₁ ∧ y = PreLibrary.sheet p₂ m₂ n₂ ∧
            m₁ = m₂ ∧ bookSetoid.r (p₁, n₁) (p₂, n₂) := by
  cases x with
  | sheet p₁ m₁ n₁ =>
    cases y with
    | sheet p₂ m₂ n₂ =>
      refine ⟨fun ⟨hm, hb⟩ ↦ Or.inr ⟨p₁, m₁, n₁, p₂, m₂, n₂, rfl, rfl, hm, hb⟩, ?_⟩
      rintro (⟨h, _⟩ | ⟨q₁, k₁, l₁, q₂, k₂, l₂, h₁, h₂, hk, hb⟩)
      · cases h
      · cases h₁; cases h₂; exact ⟨hk, hb⟩
    | infty => simp [preLibrarySetoid_rel_def]
  | infty =>
    cases y <;> simp [preLibrarySetoid_rel_def]

/-- The Infinite Library $L$: the quotient topological space of `PreLibrary` modulo
`preLibrarySetoid`, consisting of countably many column books $B_m$ together with $\infty$. -/
def Library : Type := Quotient preLibrarySetoid

/-- Explicit equational unfolding of `Library`. -/
lemma library_def : Library = Quotient preLibrarySetoid := rfl

/-- Quotient topology on `Library` induced from `PreLibrary`. -/
instance instTopologicalSpaceLibrary : TopologicalSpace Library := instTopologicalSpaceQuotient

/-- Canonical quotient map $\pi : (N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\} \to L$. -/
def libraryQuotient : PreLibrary → Library := Quotient.mk preLibrarySetoid

/-- Explicit equational unfolding of `libraryQuotient`. -/
lemma libraryQuotient_def : libraryQuotient = Quotient.mk preLibrarySetoid := rfl

/-- Continuity of `libraryQuotient`. -/
theorem continuous_libraryQuotient : Continuous libraryQuotient := continuous_quotient_mk'

/-- Surjectivity of `libraryQuotient`. -/
theorem surjective_libraryQuotient : Function.Surjective libraryQuotient := Quotient.mk_surjective

/-- `libraryQuotient` is a topological quotient map. -/
theorem isQuotientMap_libraryQuotient : Topology.IsQuotientMap libraryQuotient :=
  isQuotientMap_quotient_mk'

/-- Exact fiber equality criterion for `libraryQuotient`. -/
@[grind =]
theorem libraryQuotient_eq_iff {x y : PreLibrary} :
    libraryQuotient x = libraryQuotient y ↔ preLibrarySetoid.r x y :=
  Quotient.eq

/-- The point at infinity $\infty \in L$. -/
def libraryInfty : Library := libraryQuotient PreLibrary.infty

/-- Explicit equational unfolding of `libraryInfty`. -/
lemma libraryInfty_def : libraryInfty = libraryQuotient PreLibrary.infty := rfl

/-- `libraryQuotient x` equals `libraryInfty` if and only if $x = \infty$. -/
@[simp, grind =]
theorem libraryQuotient_eq_libraryInfty_iff {x : PreLibrary} :
    libraryQuotient x = libraryInfty ↔ x = PreLibrary.infty := by
  rw [libraryInfty_def, libraryQuotient_eq_iff, preLibrarySetoid_rel_iff]
  cases x <;> simp

/-- `Library` is inhabited by `libraryInfty`. -/
instance instInhabitedLibrary : Inhabited Library := ⟨libraryInfty⟩

/-- `Library` is nontrivial. -/
instance instNontrivialLibrary : Nontrivial Library where
  exists_pair_ne :=
    ⟨libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt 0) 0 0), libraryInfty, by simp⟩

/-- Canonical embedding $B \hookrightarrow L$ onto the $m$-th column book $B_m$. -/
def libraryBookEmbed (m : ℕ) : Book → Library :=
  Quotient.lift (fun q : NiemytzkyPlane × ℕ ↦ libraryQuotient (PreLibrary.sheet q.1 m q.2))
    fun _ _ hab ↦ libraryQuotient_eq_iff.mpr ⟨rfl, hab⟩

/-- Explicit equational unfolding of `libraryBookEmbed`. -/
lemma libraryBookEmbed_def (m : ℕ) :
    libraryBookEmbed m =
      Quotient.lift (fun q : NiemytzkyPlane × ℕ ↦ libraryQuotient (PreLibrary.sheet q.1 m q.2))
        fun _ _ hab ↦ libraryQuotient_eq_iff.mpr ⟨rfl, hab⟩ :=
  rfl

/-- Evaluation of `libraryBookEmbed m` on `bookQuotient q`. -/
@[simp, grind =]
lemma libraryBookEmbed_bookQuotient (m : ℕ) (q : NiemytzkyPlane × ℕ) :
    libraryBookEmbed m (bookQuotient q) = libraryQuotient (PreLibrary.sheet q.1 m q.2) :=
  rfl

/-- The $m$-th column book $B_m \subseteq L$, defined as the range of `libraryBookEmbed m`. -/
def libraryBook (m : ℕ) : Set Library := Set.range (libraryBookEmbed m)

/-- Explicit equational unfolding of `libraryBook`. -/
lemma libraryBook_def (m : ℕ) : libraryBook m = Set.range (libraryBookEmbed m) := rfl

/-- Membership characterization for `libraryBook m`. -/
@[simp, grind =]
lemma mem_libraryBook {m : ℕ} {z : Library} :
    z ∈ libraryBook m ↔ ∃ b : Book, libraryBookEmbed m b = z :=
  Iff.rfl

/-- Image $V_k \subseteq L$ of the $k$-th basic neighborhood `preLibraryBasicNhds k` under
`libraryQuotient`. -/
def libraryBasicNhds (k : ℕ) : Set Library := libraryQuotient '' preLibraryBasicNhds k

/-- Explicit equational unfolding of `libraryBasicNhds`. -/
lemma libraryBasicNhds_def (k : ℕ) :
    libraryBasicNhds k = libraryQuotient '' preLibraryBasicNhds k :=
  rfl

/-- `libraryInfty` belongs to `libraryBasicNhds k` for every $k \in \mathbb{N}$. -/
theorem libraryInfty_mem_libraryBasicNhds (k : ℕ) : libraryInfty ∈ libraryBasicNhds k :=
  ⟨PreLibrary.infty, Or.inl rfl, rfl⟩

/-- Each column embedding `libraryBookEmbed m : Book → Library` is injective. -/
theorem libraryBookEmbed_injective (m : ℕ) : Function.Injective (libraryBookEmbed m) := by
  intro b₁ b₂ h
  rcases surjective_bookQuotient b₁ with ⟨q₁, rfl⟩
  rcases surjective_bookQuotient b₂ with ⟨q₂, rfl⟩
  rw [libraryBookEmbed_bookQuotient, libraryBookEmbed_bookQuotient, libraryQuotient_eq_iff] at h
  exact bookQuotient_eq_iff.mpr h.2

/-- Exact preimage of the $m$-th column book `libraryBook m` under `libraryQuotient`. -/
theorem preimage_libraryQuotient_libraryBook (m : ℕ) :
    libraryQuotient ⁻¹' libraryBook m =
      {x : PreLibrary | ∃ (p : NiemytzkyPlane) (n : ℕ), x = PreLibrary.sheet p m n} := by
  ext x
  simp only [Set.mem_preimage, mem_libraryBook, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨p, n, hx⟩ ↦ ⟨bookQuotient (p, n), hx ▸ rfl⟩⟩
  rintro ⟨b, hb⟩
  rcases surjective_bookQuotient b with ⟨⟨q, k⟩, rfl⟩
  rw [libraryBookEmbed_bookQuotient] at hb
  have hrel : preLibrarySetoid.r (PreLibrary.sheet q m k) x := libraryQuotient_eq_iff.mp hb
  cases x with
  | infty => exact hrel.elim
  | sheet p m' n =>
    rcases hrel with ⟨rfl, _⟩
    exact ⟨p, n, rfl⟩

/-- Distinct column books $B_{m_1}$ and $B_{m_2}$ ($m_1 \neq m_2$) are disjoint in `Library`. -/
theorem disjoint_libraryBook {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (libraryBook m₁) (libraryBook m₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨b₁, rfl⟩ ⟨b₂, hb₂⟩
  rcases surjective_bookQuotient b₁ with ⟨⟨p₁, n₁⟩, rfl⟩
  rcases surjective_bookQuotient b₂ with ⟨⟨p₂, n₂⟩, rfl⟩
  rw [libraryBookEmbed_bookQuotient, libraryBookEmbed_bookQuotient, libraryQuotient_eq_iff] at hb₂
  exact hne hb₂.1.symm

/-- `libraryInfty` does not belong to any column book $B_m$. -/
theorem libraryInfty_notMem_libraryBook (m : ℕ) : libraryInfty ∉ libraryBook m := by
  rintro ⟨b, hb⟩
  rcases surjective_bookQuotient b with ⟨⟨p, n⟩, rfl⟩
  rw [libraryBookEmbed_bookQuotient, libraryQuotient_eq_libraryInfty_iff] at hb
  cases hb

/-- Decomposition of the library: $L = \bigl(\bigcup_{m \in \mathbb{N}} B_m\bigr) \cup \{\infty\}$.
-/
theorem univ_eq_iUnion_libraryBook_union_infty :
    (Set.univ : Set Library) = (⋃ m : ℕ, libraryBook m) ∪ {libraryInfty} := by
  ext z
  simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, true_iff]
  rcases surjective_libraryQuotient z with ⟨x, rfl⟩
  cases x with
  | sheet p m n => exact Or.inl ⟨m, bookQuotient (p, n), rfl⟩
  | infty => exact Or.inr rfl

/-- Every column book $B_m$ (`libraryBook m`) is open in `Library`. -/
theorem isOpen_libraryBook (m : ℕ) : IsOpen (libraryBook m) := by
  rw [← isQuotientMap_libraryQuotient.isOpen_preimage, preimage_libraryQuotient_libraryBook,
    isOpen_preLibrary_iff]
  refine ⟨fun m' n' ↦ ?_, fun ⟨p, n, h⟩ ↦ by cases h⟩
  by_cases hm : m' = m
  · subst hm
    convert isOpen_univ using 1
    ext p; simp
  · convert isOpen_empty using 1
    ext p; simp [hm]

/-- Every column book $B_m$ (`libraryBook m`) is closed in `Library`. -/
theorem isClosed_libraryBook (m : ℕ) : IsClosed (libraryBook m) := by
  rw [← isQuotientMap_libraryQuotient.isClosed_preimage, ← isOpen_compl_iff,
    preimage_libraryQuotient_libraryBook, isOpen_preLibrary_iff]
  refine ⟨fun m' n' ↦ ?_, fun _ ↦ ⟨m + 1, ?_⟩⟩
  · by_cases hm : m' = m
    · subst hm
      convert isOpen_empty using 1
      ext p; simp
    · convert isOpen_univ using 1
      ext p; simp [hm]
  · rintro x (rfl | ⟨p, m', n', hm', _, rfl⟩) ⟨q, k, hqk⟩
    · cases hqk
    · injection hqk with _ hmm _
      omega

/-- Every column book $B_m$ (`libraryBook m`) is clopen in `Library`. -/
theorem isClopen_libraryBook (m : ℕ) : IsClopen (libraryBook m) :=
  ⟨isClosed_libraryBook m, isOpen_libraryBook m⟩

/-- Continuity of `libraryBookEmbed m : Book → Library`. -/
theorem continuous_libraryBookEmbed (m : ℕ) : Continuous (libraryBookEmbed m) := by
  rw [isQuotientMap_bookQuotient.continuous_iff]
  have hsheet : Continuous (fun q : NiemytzkyPlane × ℕ ↦ PreLibrary.sheet q.1 m q.2) :=
    isOpenEmbedding_preLibrary_sheet.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuous_libraryQuotient.comp hsheet

/-- Each column inclusion `libraryBookEmbed m : Book → Library` is an open topological embedding. -/
theorem isOpenEmbedding_libraryBookEmbed (m : ℕ) :
    Topology.IsOpenEmbedding (libraryBookEmbed m) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_libraryBookEmbed m) (libraryBookEmbed_injective m) fun U hU ↦ ?_
  rw [← isQuotientMap_libraryQuotient.isOpen_preimage, isOpen_preLibrary_iff]
  refine ⟨fun m' n ↦ ?_, fun ⟨b, _, hb⟩ ↦ (libraryInfty_notMem_libraryBook m ⟨b, hb⟩).elim⟩
  by_cases hm : m' = m
  · subst hm
    have heq : {p : NiemytzkyPlane |
        PreLibrary.sheet p m' n ∈ libraryQuotient ⁻¹' (libraryBookEmbed m' '' U)} =
        {p : NiemytzkyPlane | bookQuotient (p, n) ∈ U} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← libraryBookEmbed_bookQuotient m' (p, n),
        (libraryBookEmbed_injective m').mem_set_image]
    rw [heq]
    exact hU.preimage (continuous_bookQuotient.comp (continuous_id.prodMk continuous_const))
  · have heq : {p : NiemytzkyPlane |
        PreLibrary.sheet p m' n ∈ libraryQuotient ⁻¹' (libraryBookEmbed m '' U)} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨b, _, hb⟩
      have hmem : PreLibrary.sheet p m' n ∈ libraryQuotient ⁻¹' libraryBook m := ⟨b, hb⟩
      rw [preimage_libraryQuotient_libraryBook] at hmem
      rcases hmem with ⟨q, k, hqk⟩
      injection hqk with _ hmm _
      exact hm hmm
    rw [heq]
    exact isOpen_empty

/-- Each column inclusion `libraryBookEmbed m : Book → Library` is also a closed topological
embedding. -/
theorem isClosedEmbedding_libraryBookEmbed (m : ℕ) :
    Topology.IsClosedEmbedding (libraryBookEmbed m) :=
  { toIsEmbedding := (isOpenEmbedding_libraryBookEmbed m).toIsEmbedding
    isClosed_range := isClosed_libraryBook m }

/-- Exact saturation `libraryQuotient ⁻¹' libraryBasicNhds k`: in addition to
`preLibraryBasicNhds k`, saturation picks up the rational boundary seam on sheet $k - 1$ (when
$k - 1$ is even) or the irrational boundary seam on sheet $k - 1$ (when $k - 1$ is odd) across all
columns $m \ge k$. -/
theorem preimage_libraryQuotient_libraryBasicNhds (k : ℕ) :
    libraryQuotient ⁻¹' libraryBasicNhds k =
      preLibraryBasicNhds k ∪
        {x | ∃ p m n, k = n + 1 ∧ m ≥ k ∧
          ((Even n ∧ p ∈ rationalAxis) ∨ (Odd n ∧ p ∈ irrationalAxis)) ∧
          x = PreLibrary.sheet p m n} := by
  ext x
  simp only [libraryBasicNhds_def, Set.mem_preimage, Set.mem_image, Set.mem_union,
     Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [libraryQuotient_eq_iff] at hyx
    rcases mem_preLibraryBasicNhds.mp hy with rfl | ⟨q, m', n', hm', hn', rfl⟩
    · cases x with
      | infty => exact Or.inl (Or.inl rfl)
      | sheet p m n => exact hyx.elim
    · cases x with
      | infty => exact hyx.elim
      | sheet p m n =>
        rcases hyx with ⟨rfl, hbook⟩
        rcases bookSetoid_rel_iff.mp hbook with h_eq | hstep | hstep_rev
        · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
          exact Or.inl (Or.inr ⟨q, m', n', hm', hn', rfl⟩)
        · rcases bookStepRel_iff.mp hstep with ⟨_, hn_eq, _, hp_eq⟩ | ⟨_, hn_eq, _, hp_eq⟩
          · exact Or.inl (Or.inr ⟨p, m', n, hm', by omega, rfl⟩)
          · exact Or.inl (Or.inr ⟨p, m', n, hm', by omega, rfl⟩)
        · by_cases hnk : k ≤ n
          · exact Or.inl (Or.inr ⟨p, m', n, hm', hnk, rfl⟩)
          · rcases bookStepRel_iff.mp hstep_rev with
              ⟨heven, hn'_eq, hrat, _⟩ | ⟨hodd, hn'_eq, hirr, _⟩
            · exact Or.inr ⟨p, m', n, by omega, hm', Or.inl ⟨heven, hrat⟩, rfl⟩
            · exact Or.inr ⟨p, m', n, by omega, hm', Or.inr ⟨hodd, hirr⟩, rfl⟩
  · rintro (hx | ⟨p, m, n, rfl, hm, hseam, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · refine ⟨PreLibrary.sheet p m (n + 1),
        Or.inr ⟨p, m, n + 1, hm, le_rfl, rfl⟩, libraryQuotient_eq_iff.mpr ⟨rfl, ?_⟩⟩
      rw [bookSetoid_rel_iff]
      refine Or.inr (Or.inr (bookStepRel_iff.mpr ?_))
      rcases hseam with ⟨heven, hrat⟩ | ⟨hodd, hirr⟩
      · exact Or.inl ⟨heven, rfl, hrat, rfl⟩
      · exact Or.inr ⟨hodd, rfl, hirr, rfl⟩

/-! ### 2. Closedness of $\pi$, Basic Neighborhoods at $\infty$, $T_1$, and First-Countability -/

private lemma mem_niemytzkyAxis_of_bookStepRel {a b : NiemytzkyPlane × ℕ} (h : BookStepRel a b) :
    a.1 ∈ niemytzkyAxis ∧ b.1 = a.1 ∧ b.2 = a.2 + 1 := by
  rcases bookStepRel_iff.mp h with ⟨_, hb2, hrat, hb1⟩ | ⟨_, hb2, hirr, hb1⟩
  · rcases mem_rationalAxis.mp hrat with ⟨q, hq⟩
    exact ⟨hq ▸ by simp, hb1, hb2⟩
  · rcases mem_irrationalAxis.mp hirr with ⟨x, _, hx⟩
    exact ⟨hx ▸ by simp, hb1, hb2⟩

/-- The quotient projection `libraryQuotient : PreLibrary → Library` is a closed map. -/
theorem isClosedMap_libraryQuotient : IsClosedMap libraryQuotient := by
  intro F hF
  let S : Set PreLibrary := libraryQuotient ⁻¹' (libraryQuotient '' F)
  rw [← isQuotientMap_libraryQuotient.isClosed_preimage, ← isOpen_compl_iff, isOpen_preLibrary_iff]
  refine ⟨fun m n ↦ ?_, fun hinf_not_S ↦ ?_⟩
  · rw [← isClosed_compl_iff]
    let S₁ : Set NiemytzkyPlane := {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ F}
    let S₂ : Set NiemytzkyPlane := {p : NiemytzkyPlane |
      ∃ (q : NiemytzkyPlane) (k : ℕ), PreLibrary.sheet q m k ∈ F ∧
        (BookStepRel (q, k) (p, n) ∨ BookStepRel (p, n) (q, k))}
    have heq : {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ Sᶜ}ᶜ = S₁ ∪ S₂ := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, S, Set.mem_preimage, Set.mem_image,
        libraryQuotient_eq_iff, Set.mem_union, S₁, S₂]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hyF, hrel⟩
        cases y with
        | infty => exact hrel.elim
        | sheet q m' k =>
          rcases hrel with ⟨rfl, hbook⟩
          rcases bookSetoid_rel_iff.mp hbook with h_eq | hqp | hpq
          · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
            exact Or.inl hyF
          · exact Or.inr ⟨q, k, hyF, Or.inl hqp⟩
          · exact Or.inr ⟨q, k, hyF, Or.inr hpq⟩
      · rintro (hpF | ⟨q, k, hqkF, hqp | hpq⟩)
        exacts [⟨PreLibrary.sheet p m n, hpF, rfl, bookSetoid.refl (p, n)⟩,
          ⟨PreLibrary.sheet q m k, hqkF, rfl, bookSetoid_rel_iff.mpr (Or.inr (Or.inl hqp))⟩,
          ⟨PreLibrary.sheet q m k, hqkF, rfl, bookSetoid_rel_iff.mpr (Or.inr (Or.inr hpq))⟩]
    rw [heq]
    refine (isOpen_compl_iff.mp ((isOpen_preLibrary_iff.mp hF.isOpen_compl).1 m n)).union
      (isClosed_of_subset_niemytzkyAxis fun p hp ↦ ?_)
    rcases hp with ⟨q, k, _, hqp | hpq⟩
    · rcases mem_niemytzkyAxis_of_bookStepRel hqp with ⟨hq_axis, hpq_eq, _⟩
      dsimp at hq_axis hpq_eq
      exact hpq_eq ▸ hq_axis
    · exact (mem_niemytzkyAxis_of_bookStepRel hpq).1
  · rcases (isOpen_preLibrary_iff.mp hF.isOpen_compl).2
      (fun hinfF ↦ hinf_not_S ⟨PreLibrary.infty, hinfF, rfl⟩) with ⟨k, hk_sub⟩
    refine ⟨k + 1, fun x hx hxS ↦ ?_⟩
    rcases mem_preLibraryBasicNhds.mp hx with rfl | ⟨p, m, n, hm_ge, hn_ge, rfl⟩
    · exact hinf_not_S hxS
    · rcases hxS with ⟨y, hyF, hyx⟩
      rw [libraryQuotient_eq_iff] at hyx
      cases y with
      | infty => exact hyx.elim
      | sheet q m' l =>
        rcases hyx with ⟨rfl, hbook⟩
        have hl_ge : k ≤ l := by
          rcases bookSetoid_rel_iff.mp hbook with h_eq | hqp | hpq
          · have : l = n := (Prod.ext_iff.mp h_eq).2; omega
          · have : n = l + 1 := (mem_niemytzkyAxis_of_bookStepRel hqp).2.2; omega
          · have : l = n + 1 := (mem_niemytzkyAxis_of_bookStepRel hpq).2.2; omega
        exact hk_sub (sheet_mem_preLibraryBasicNhds_iff.mpr ⟨by omega, hl_ge⟩) hyF

/-- Every basic neighborhood image `libraryBasicNhds k` is closed in `Library`. -/
theorem isClosed_libraryBasicNhds (k : ℕ) : IsClosed (libraryBasicNhds k) :=
  isClosedMap_libraryQuotient _ (isClosed_preLibraryBasicNhds k)

private lemma libraryBasicNhds_succ_subset_interior_aux (k : ℕ) :
    libraryBasicNhds (k + 1) ⊆ interior (libraryBasicNhds k) := by
  let O : Set Library := (libraryQuotient '' (preLibraryBasicNhds k)ᶜ)ᶜ
  have hO_open : IsOpen O :=
    (isClosedMap_libraryQuotient _ (isOpen_preLibraryBasicNhds k).isClosed_compl).isOpen_compl
  have hO_sub : O ⊆ libraryBasicNhds k := by
    intro z hz
    rcases surjective_libraryQuotient z with ⟨x, rfl⟩
    have hx : x ∈ preLibraryBasicNhds k := by
      by_contra hx_not
      exact hz ⟨x, hx_not, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hsucc_O : libraryBasicNhds (k + 1) ⊆ O := by
    rintro z hz ⟨x, hx_not, rfl⟩
    have hx_pre : x ∈ libraryQuotient ⁻¹' libraryBasicNhds (k + 1) := hz
    rw [preimage_libraryQuotient_libraryBasicNhds] at hx_pre
    rcases hx_pre with hx_k1 | ⟨p, m, n, hkn, hm, _, rfl⟩
    · exact hx_not (preLibraryBasicNhds_antitone (Nat.le_succ k) hx_k1)
    · exact hx_not (sheet_mem_preLibraryBasicNhds_iff.mpr ⟨by omega, by omega⟩)
  exact hsucc_O.trans (interior_maximal hO_sub hO_open)

/-- For every $k \in \mathbb{N}$, `libraryInfty` lies in `interior (libraryBasicNhds k)`. -/
theorem libraryInfty_mem_interior_libraryBasicNhds (k : ℕ) :
    libraryInfty ∈ interior (libraryBasicNhds k) :=
  libraryBasicNhds_succ_subset_interior_aux k (libraryInfty_mem_libraryBasicNhds (k + 1))

/-- For every $k \in \mathbb{N}$, the closed neighborhood `libraryBasicNhds (k + 1)` of
`libraryInfty` is contained in the interior of `libraryBasicNhds k`. -/
theorem libraryBasicNhds_succ_subset_interior (k : ℕ) :
    IsClosed (libraryBasicNhds (k + 1)) ∧
      libraryInfty ∈ interior (libraryBasicNhds (k + 1)) ∧
      libraryBasicNhds (k + 1) ⊆ interior (libraryBasicNhds k) :=
  ⟨isClosed_libraryBasicNhds (k + 1), libraryInfty_mem_interior_libraryBasicNhds (k + 1),
    libraryBasicNhds_succ_subset_interior_aux k⟩

/-- The countable family `{libraryBasicNhds k | k ∈ ℕ}` of closed neighborhoods forms a
neighborhood basis at `libraryInfty` in `Library`. -/
theorem hasBasis_nhds_libraryInfty :
    (𝓝 libraryInfty).HasBasis (fun _ : ℕ ↦ True) libraryBasicNhds := by
  rw [Filter.hasBasis_iff]
  intro S
  refine ⟨fun hS ↦ ?_, fun ⟨k, _, hsub⟩ ↦
    mem_of_superset (mem_interior_iff_mem_nhds.mp (libraryInfty_mem_interior_libraryBasicNhds k))
      hsub⟩
  rcases mem_nhds_iff.mp hS with ⟨U, hUS, hU_open, hinfU⟩
  have hpre_open : IsOpen (libraryQuotient ⁻¹' U) := hU_open.preimage continuous_libraryQuotient
  rcases (isOpen_preLibrary_iff.mp hpre_open).2 hinfU with ⟨k, hk⟩
  exact ⟨k, trivial, (Set.image_subset_iff.mpr hk).trans hUS⟩

/-- `Library` is a $T_1$-space. -/
instance instT1SpaceLibrary : T1Space Library where
  t1 z := by
    have hz_univ : z ∈ (Set.univ : Set Library) := trivial
    rw [univ_eq_iUnion_libraryBook_union_infty] at hz_univ
    rcases hz_univ with hm | hinf
    · rcases Set.mem_iUnion.mp hm with ⟨m, b, rfl⟩
      rw [← Set.image_singleton]
      exact (isClosedEmbedding_libraryBookEmbed m).isClosedMap {b} isClosed_singleton
    · rw [Set.mem_singleton_iff.mp hinf, libraryInfty_def, ← Set.image_singleton]
      exact isClosedMap_libraryQuotient _ isClosed_singleton_preLibrary_infty

/-- `Library` is a $T_0$-space. -/
instance instT0SpaceLibrary : T0Space Library := inferInstance

/-- `Library` is first-countable. -/
instance instFirstCountableTopologyLibrary : FirstCountableTopology Library where
  nhds_generated_countable z := by
    have hz_univ : z ∈ (Set.univ : Set Library) := trivial
    rw [univ_eq_iUnion_libraryBook_union_infty] at hz_univ
    rcases hz_univ with hm | hinf
    · rcases Set.mem_iUnion.mp hm with ⟨m, b, rfl⟩
      rw [← (isOpenEmbedding_libraryBookEmbed m).map_nhds_eq b]
      infer_instance
    · rw [Set.mem_singleton_iff.mp hinf]
      exact hasBasis_nhds_libraryInfty.isCountablyGenerated

/-! ### 3. Regularity and Failure of Complete Regularity on `Library` -/

/-- `Library` is a regular topological space: every point in a column book $B_m$ inherits closed
neighborhood bases from the clopen embedding of `Book`, while at `libraryInfty` the closed basic
neighborhoods `libraryBasicNhds (k + 1)` sit inside `interior (libraryBasicNhds k)`. -/
instance instRegularSpaceLibrary : RegularSpace Library := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun z s hs ↦ ?_
  have hz_univ : z ∈ (Set.univ : Set Library) := trivial
  rw [univ_eq_iUnion_libraryBook_union_infty] at hz_univ
  rcases hz_univ with hm | hinf
  · rcases Set.mem_iUnion.mp hm with ⟨m, b, rfl⟩
    have hb_nhds : libraryBookEmbed m ⁻¹' s ∈ 𝓝 b :=
      (continuous_libraryBookEmbed m).continuousAt hs
    rcases exists_mem_nhds_isClosed_subset hb_nhds with ⟨C, hC_nhds, hC_closed, hC_sub⟩
    refine ⟨libraryBookEmbed m '' C, ?_,
      (isClosedEmbedding_libraryBookEmbed m).isClosedMap C hC_closed,
      Set.image_subset_iff.mpr hC_sub⟩
    rw [← (isOpenEmbedding_libraryBookEmbed m).map_nhds_eq b]
    exact Filter.image_mem_map hC_nhds
  · rw [Set.mem_singleton_iff.mp hinf] at hs ⊢
    rcases hasBasis_nhds_libraryInfty.mem_iff.mp hs with ⟨k, _, hk_sub⟩
    rcases libraryBasicNhds_succ_subset_interior k with ⟨hcl, hmem_int, hsub_int⟩
    exact ⟨libraryBasicNhds (k + 1), mem_interior_iff_mem_nhds.mp hmem_int, hcl,
      hsub_int.trans (interior_subset.trans hk_sub)⟩

/-- `Library` is a $T_3$-space (regular and $T_0$). -/
instance instT3SpaceLibrary : T3Space Library := inferInstance

/-- Union of the horizontal boundary axes on the initial sheet $n = 0$ across all column books
$B_m$ ($m \in \mathbb{N}$). -/
def libraryZeroSheetAxes : Set Library :=
  {z | ∃ (x : ℝ) (m : ℕ), z = libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m 0)}

/-- Explicit equational unfolding of `libraryZeroSheetAxes`. -/
lemma libraryZeroSheetAxes_def :
    libraryZeroSheetAxes =
      {z | ∃ (x : ℝ) (m : ℕ),
        z = libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m 0)} :=
  rfl

/-- Membership characterization for `libraryZeroSheetAxes`. -/
@[simp, grind =]
lemma mem_libraryZeroSheetAxes {z : Library} :
    z ∈ libraryZeroSheetAxes ↔
      ∃ (x : ℝ) (m : ℕ), z = libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m 0) :=
  Iff.rfl

/-- Union of the initial rational seams $Q_0$ across all column books $B_m$ ($m \in \mathbb{N}$). -/
def libraryZeroSheetRationals : Set Library :=
  ⋃ m : ℕ, libraryBookEmbed m '' bookRationalSeam 0

/-- Explicit equational unfolding of `libraryZeroSheetRationals`. -/
lemma libraryZeroSheetRationals_def :
    libraryZeroSheetRationals = ⋃ m : ℕ, libraryBookEmbed m '' bookRationalSeam 0 :=
  rfl

/-- Membership characterization for `libraryZeroSheetRationals`. -/
@[simp, grind =]
lemma mem_libraryZeroSheetRationals {z : Library} :
    z ∈ libraryZeroSheetRationals ↔
      ∃ (m : ℕ) (q : ℚ), z = libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt q) m 0) := by
  rw [libraryZeroSheetRationals_def, Set.mem_iUnion]
  refine ⟨?_, fun ⟨m, q, hz⟩ ↦
    ⟨m, bookQuotient (niemytzkyBoundaryPt q, 0), mem_bookRationalSeam.mpr ⟨q, rfl⟩, hz.symm⟩⟩
  rintro ⟨m, b, hb, rfl⟩
  rcases mem_bookRationalSeam.mp hb with ⟨q, rfl⟩
  exact ⟨m, q, rfl⟩

/-- `libraryZeroSheetRationals` is contained in `libraryZeroSheetAxes`. -/
theorem libraryZeroSheetRationals_subset_libraryZeroSheetAxes :
    libraryZeroSheetRationals ⊆ libraryZeroSheetAxes := by
  intro z hz
  rcases mem_libraryZeroSheetRationals.mp hz with ⟨m, q, rfl⟩
  exact ⟨q, m, rfl⟩

private lemma isClosed_preLibrary_zeroSheet_slice {A : Set NiemytzkyPlane} (hA : IsClosed A) :
    IsClosed {w : PreLibrary | ∃ p ∈ A, ∃ m : ℕ, w = PreLibrary.sheet p m 0} := by
  rw [← isOpen_compl_iff, isOpen_preLibrary_iff]
  refine ⟨fun m n ↦ ?_, fun _ ↦ ⟨1, ?_⟩⟩
  · by_cases hn : n = 0
    · subst hn
      convert hA.isOpen_compl using 1
      ext p; simp
    · convert isOpen_univ using 1
      ext p; simp [hn]
  · rintro x (rfl | ⟨p, m, n, _, hn, rfl⟩) ⟨q, _, m', hq⟩
    · cases hq
    · injection hq with _ _ hn0
      omega

/-- `libraryZeroSheetAxes` is closed in `Library`. -/
theorem isClosed_libraryZeroSheetAxes : IsClosed libraryZeroSheetAxes := by
  let F : Set PreLibrary := {w | ∃ p ∈ niemytzkyAxis, ∃ m : ℕ, w = PreLibrary.sheet p m 0}
  have heq : libraryZeroSheetAxes = libraryQuotient '' F := by
    ext z
    simp only [mem_libraryZeroSheetAxes, Set.mem_image, F, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, m, hz⟩ ↦ ⟨PreLibrary.sheet (niemytzkyBoundaryPt x) m 0,
      ⟨niemytzkyBoundaryPt x, by simp, m, rfl⟩, hz.symm⟩, ?_⟩
    rintro ⟨_, ⟨p, hp_axis, m, rfl⟩, rfl⟩
    have hp_eq : p = niemytzkyBoundaryPt p.1.1 :=
      eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, mem_niemytzkyAxis.mp hp_axis⟩
    exact ⟨p.1.1, m, congrArg (fun q ↦ libraryQuotient (PreLibrary.sheet q m 0)) hp_eq⟩
  rw [heq]
  exact isClosedMap_libraryQuotient F (isClosed_preLibrary_zeroSheet_slice isClosed_niemytzkyAxis)

/-- `libraryInfty` does not belong to `libraryZeroSheetAxes`. -/
theorem libraryInfty_notMem_libraryZeroSheetAxes : libraryInfty ∉ libraryZeroSheetAxes := by
  rintro ⟨x, m, h⟩
  exact PreLibrary.noConfusion (libraryQuotient_eq_libraryInfty_iff.mp h.symm)

/-- `libraryZeroSheetRationals` is closed in `Library`. -/
theorem isClosed_libraryZeroSheetRationals : IsClosed libraryZeroSheetRationals := by
  let F : Set PreLibrary := {w | ∃ p ∈ rationalAxis, ∃ m : ℕ, w = PreLibrary.sheet p m 0}
  have heq : libraryZeroSheetRationals = libraryQuotient '' F := by
    ext z
    simp only [mem_libraryZeroSheetRationals, Set.mem_image, F, Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, q, hz⟩ ↦ ⟨PreLibrary.sheet (niemytzkyBoundaryPt q) m 0,
      ⟨niemytzkyBoundaryPt q, mem_rationalAxis.mpr ⟨q, rfl⟩, m, rfl⟩, hz.symm⟩, ?_⟩
    rintro ⟨_, ⟨p, hp_rat, m, rfl⟩, rfl⟩
    rcases mem_rationalAxis.mp hp_rat with ⟨q, rfl⟩
    exact ⟨m, q, rfl⟩
  rw [heq]
  exact isClosedMap_libraryQuotient F (isClosed_preLibrary_zeroSheet_slice isClosed_rationalAxis)

/-- `libraryInfty` does not belong to `libraryZeroSheetRationals`. -/
theorem libraryInfty_notMem_libraryZeroSheetRationals :
    libraryInfty ∉ libraryZeroSheetRationals :=
  fun h ↦ libraryInfty_notMem_libraryZeroSheetAxes
    (libraryZeroSheetRationals_subset_libraryZeroSheetAxes h)

/-- Common dense $G_\delta$-set from vanishing on `libraryZeroSheetRationals`: every continuous map
$f : L \to [0, 1]$ vanishing on `libraryZeroSheetRationals` vanishes along a single dense
$G_\delta$-subset $G \subseteq \mathbb{R}$ across all sheets $(m, n)$ with $n \ge 1$. -/
theorem exists_isGδ_dense_library_zero_of_zero_on_rationals {f : Library → unitInterval}
    (hf : Continuous f) (hf0 : ∀ z ∈ libraryZeroSheetRationals, f z = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧
      ∀ x ∈ G, ∀ m n : ℕ, 1 ≤ n →
        f (libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m n)) = 0 := by
  have hcol : ∀ m : ℕ, ∃ Gm : Set ℝ, IsGδ Gm ∧ Dense Gm ∧
      ∀ x ∈ Gm, ∀ n : ℕ, 1 ≤ n →
        f (libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m n)) = 0 := fun m ↦ by
    rcases exists_isGδ_dense_book_zero (hf.comp (continuous_libraryBookEmbed m))
      (fun b hb ↦ hf0 (libraryBookEmbed m b) (Set.mem_iUnion.mpr ⟨m, b, hb, rfl⟩)) with
      ⟨Gm, hGm_gd, hGm_dense, _, _, hGm_zero⟩
    exact ⟨Gm, hGm_gd, hGm_dense, fun x hx n hn ↦ hGm_zero x hx n hn⟩
  choose Gseq hG_gd hG_dense hG_zero using hcol
  exact ⟨⋂ m : ℕ, Gseq m, IsGδ.iInter hG_gd, dense_iInter_of_Gδ hG_gd hG_dense,
    fun x hx m n hn ↦ hG_zero m x (Set.mem_iInter.mp hx m) n hn⟩

/-- Sharp rational-seam continuity propagation to $\infty$: every continuous map $f : L \to [0, 1]$
vanishing on `libraryZeroSheetRationals` satisfies $f(\infty) = 0$. -/
theorem apply_libraryInfty_eq_zero_of_zero_on_rationals {f : Library → unitInterval}
    (hf : Continuous f) (hf0 : ∀ z ∈ libraryZeroSheetRationals, f z = 0) :
    f libraryInfty = 0 := by
  rcases exists_isGδ_dense_library_zero_of_zero_on_rationals hf hf0 with
    ⟨G, _, hG_dense, hG_zero⟩
  rcases hG_dense.nonempty with ⟨x₀, hx₀⟩
  let u : ℕ → PreLibrary := fun k ↦ PreLibrary.sheet (niemytzkyBoundaryPt x₀) k (k + 1)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 PreLibrary.infty) := by
    rw [hasBasis_nhds_preLibrary_infty.tendsto_right_iff]
    intro K _
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    exact sheet_mem_preLibraryBasicNhds_iff.mpr ⟨hk, by omega⟩
  have hlim_inf : Filter.Tendsto (fun k ↦ f (libraryQuotient (u k))) Filter.atTop
      (𝓝 (f libraryInfty)) :=
    (hf.comp continuous_libraryQuotient).continuousAt.tendsto.comp hu_tendsto
  have hlim_zero : Filter.Tendsto (fun k ↦ f (libraryQuotient (u k))) Filter.atTop
      (𝓝 (0 : unitInterval)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦
      (hG_zero x₀ hx₀ k (k + 1) (by omega)).symm)
  exact tendsto_nhds_unique hlim_inf hlim_zero

/-- Common dense $G_\delta$-set across all columns and sheets: if $f : L \to [0, 1]$ is continuous
and $f(\pi((x, 0), m, 0)) = 0$ for all $x \in \mathbb{R}$ and $m \in \mathbb{N}$, then there exists
a single dense $G_\delta$-set $G \subseteq \mathbb{R}$ such that $f(\pi((x, 0), m, n)) = 0$ for all
$x \in G$ and all $m, n \in \mathbb{N}$. -/
theorem exists_isGδ_dense_library_zero_of_zero_on_axes {f : Library → unitInterval}
    (hf : Continuous f)
    (hf0 : ∀ (x : ℝ) (m : ℕ),
      f (libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m 0)) = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧
      ∀ x ∈ G, ∀ m n : ℕ,
        f (libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m n)) = 0 := by
  rcases exists_isGδ_dense_library_zero_of_zero_on_rationals hf
      (fun z hz ↦ by
        rcases mem_libraryZeroSheetRationals.mp hz with ⟨m, q, rfl⟩
        exact hf0 q m) with
    ⟨G, hG_gd, hG_dense, hG_zero⟩
  refine ⟨G, hG_gd, hG_dense, fun x hx m n ↦ ?_⟩
  rcases n with _ | k
  · exact hf0 x m
  · exact hG_zero x hx m (k + 1) (by omega)

/-- Continuity propagation to `libraryInfty`: if $f : L \to [0, 1]$ is continuous and vanishes at
every initial boundary point $\pi((x, 0), m, 0)$ ($x \in \mathbb{R}$, $m \in \mathbb{N}$), then
$f(\infty) = 0$. -/
theorem apply_libraryInfty_eq_zero_of_zero_on_axes {f : Library → unitInterval}
    (hf : Continuous f)
    (hf0 : ∀ (x : ℝ) (m : ℕ),
      f (libraryQuotient (PreLibrary.sheet (niemytzkyBoundaryPt x) m 0)) = 0) :
    f libraryInfty = 0 :=
  apply_libraryInfty_eq_zero_of_zero_on_rationals hf fun z hz ↦ by
    rcases mem_libraryZeroSheetRationals.mp hz with ⟨m, q, rfl⟩
    exact hf0 q m

/-- `Library` is **not** completely regular: `libraryInfty` cannot be separated from the disjoint
closed set `libraryZeroSheetAxes` by a continuous function into `[0, 1]`. -/
theorem not_completelyRegularSpace_library : ¬ CompletelyRegularSpace Library := by
  intro hcr
  rcases hcr.completely_regular libraryInfty libraryZeroSheetAxes
      isClosed_libraryZeroSheetAxes libraryInfty_notMem_libraryZeroSheetAxes with
    ⟨f, hf_cont, hf_inf, hf_axes⟩
  let g : Library → unitInterval := unitInterval.symm ∘ f
  have hg_zero : g libraryInfty = 0 :=
    apply_libraryInfty_eq_zero_of_zero_on_axes (unitInterval.continuous_symm.comp hf_cont)
      fun x m ↦ by simp [g, hf_axes ⟨x, m, rfl⟩]
  have hg_one : g libraryInfty = 1 := by simp [g, hf_inf]
  exact one_ne_zero (hg_one.symm.trans hg_zero)

/-- `Library` is not a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
theorem not_t35Space_library : ¬ T35Space Library :=
  fun _ ↦ not_completelyRegularSpace_library inferInstance

/-- The library $L$ (`Library`) is regular, but not completely regular. -/
theorem regularSpace_and_not_completelyRegularSpace_library :
    RegularSpace Library ∧ ¬ CompletelyRegularSpace Library :=
  ⟨inferInstance, not_completelyRegularSpace_library⟩

/-- Every point $z \neq \infty$ in `Library` can be separated from any disjoint closed subset $K$
by a continuous map $f : L \to [0, 1]$ with $f(z) = 0$ and $f|_K \equiv 1$: since $z \in B_m$ for
some $m \in \mathbb{N}$ and $B_m$ is clopen and homeomorphic to `Book`, a Urysohn bump on `Book`
extends by $1$ outside $B_m$. -/
theorem exists_continuous_unitInterval_of_ne_libraryInfty {z : Library} (hz : z ≠ libraryInfty)
    {K : Set Library} (hK : IsClosed K) (hzK : z ∉ K) :
    ∃ f : C(Library, unitInterval), f z = 0 ∧ ∀ w ∈ K, f w = 1 := by
  have hz_univ : z ∈ (Set.univ : Set Library) := trivial
  rw [univ_eq_iUnion_libraryBook_union_infty] at hz_univ
  rcases hz_univ with hm | hinf
  · rcases Set.mem_iUnion.mp hm with ⟨m, b, rfl⟩
    let U : Set Book := (libraryBookEmbed m) ⁻¹' Kᶜ
    have hU : IsOpen U := hK.isOpen_compl.preimage (continuous_libraryBookEmbed m)
    have hbU : b ∈ U := by simpa [U] using hzK
    rcases exists_book_bump b hU hbU with ⟨g, _, hg_zero, hg_one, _⟩
    let Φ : PreLibrary → unitInterval := fun
      | PreLibrary.sheet p m' n => if m' = m then g (bookQuotient (p, n)) else 1
      | PreLibrary.infty => 1
    have hΦ_cont : Continuous Φ := by
      rw [continuous_def]
      intro V hV
      rw [isOpen_preLibrary_iff]
      refine ⟨fun m' n ↦ ?_, fun h1V ↦ ⟨m + 1, fun x hx ↦ ?_⟩⟩
      · by_cases hm' : m' = m
        · subst hm'
          have hcont_slice : Continuous (fun p : NiemytzkyPlane ↦ g (bookQuotient (p, n))) :=
            g.continuous.comp (continuous_bookQuotient.comp (continuous_id.prodMk continuous_const))
          change IsOpen ((fun p : NiemytzkyPlane ↦ Φ (PreLibrary.sheet p m' n)) ⁻¹' V)
          simpa [Φ] using hV.preimage hcont_slice
        · simp [Φ, hm']
      · rcases mem_preLibraryBasicNhds.mp hx with rfl | ⟨p, m', n, hm', _, rfl⟩
        · exact h1V
        · have hne : m' ≠ m := by omega
          change (if m' = m then g (bookQuotient (p, n)) else 1) ∈ V
          split_ifs with hm_eq
          · exact (hne hm_eq).elim
          · exact h1V
    have hΦ_rel : ∀ x y : PreLibrary, preLibrarySetoid.r x y → Φ x = Φ y := by
      rintro (⟨p₁, m₁, n₁⟩ | _) (⟨p₂, m₂, n₂⟩ | _) hrel
      · rcases hrel with ⟨rfl, hbook⟩
        dsimp [Φ]
        split_ifs with hm₁
        · exact congrArg g (bookQuotient_eq_iff.mpr hbook)
        · rfl
      · exact hrel.elim
      · exact hrel.elim
      · rfl
    let f : C(Library, unitInterval) :=
      ⟨Quotient.lift Φ hΦ_rel, isQuotientMap_libraryQuotient.continuous_iff.mpr hΦ_cont⟩
    refine ⟨f, ?_, ?_⟩
    · rcases surjective_bookQuotient b with ⟨⟨p, n⟩, rfl⟩
      change (if m = m then g (bookQuotient (p, n)) else 1) = 0
      simp [hg_zero]
    · intro w hwK
      rcases surjective_libraryQuotient w with ⟨x, rfl⟩
      cases x with
      | sheet p m' n =>
        change (if m' = m then g (bookQuotient (p, n)) else 1) = 1
        split_ifs with hm'
        · subst hm'
          exact hg_one _ fun hmemU ↦ hmemU (by simpa [U] using hwK)
        · rfl
      | infty => rfl
  · exact (hz (Set.mem_singleton_iff.mp hinf)).elim

/-! ### 4. Every Singleton Set in `Library` Is a Zero-Set -/

private lemma continuous_preLibraryInftyZero :
    Continuous (fun
      | PreLibrary.sheet _ m _ => (((2 : ℝ) ^ m)⁻¹ : ℝ)
      | PreLibrary.infty => 0) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_preLibrary_iff]
  refine ⟨fun m n ↦ ?_, fun h0U ↦ ?_⟩
  · exact hU.preimage continuous_const
  · rcases Metric.isOpen_iff.mp hU 0 h0U with ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε :=
      exists_pow_lt_of_lt_one hε (by norm_num)
    have hk' : ((2 : ℝ) ^ k)⁻¹ < ε := by simpa [one_div, inv_pow] using hk
    refine ⟨k, fun x hx ↦ ?_⟩
    rcases mem_preLibraryBasicNhds.mp hx with rfl | ⟨p, m, n, hm, _, rfl⟩
    · exact h0U
    · refine hball ?_
      change dist (((2 : ℝ) ^ m)⁻¹) 0 < ε
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
      have hle : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact hle.trans_lt hk'

/-- Continuous real-valued function on `Library` taking the value $2^{-m}$ on each column book
$B_m$ (`libraryBook m`) and $0$ at `libraryInfty`. -/
noncomputable def libraryInftyZeroMap : C(Library, ℝ) where
  toFun := Quotient.lift
    (fun
      | PreLibrary.sheet _ m _ => ((2 : ℝ) ^ m)⁻¹
      | PreLibrary.infty => 0)
    fun x y hrel ↦ by
      cases x <;> cases y
      exacts [congrArg (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) hrel.1, hrel.elim, hrel.elim, rfl]
  continuous_toFun := by
    exact isQuotientMap_libraryQuotient.continuous_iff.mpr continuous_preLibraryInftyZero

/-- On the $m$-th column book $B_m$, `libraryInftyZeroMap` takes the constant value $2^{-m}$. -/
@[simp, grind =]
theorem libraryInftyZeroMap_libraryBookEmbed (m : ℕ) (b : Book) :
    libraryInftyZeroMap (libraryBookEmbed m b) = ((2 : ℝ) ^ m)⁻¹ := by
  rcases surjective_bookQuotient b with ⟨⟨p, n⟩, rfl⟩
  rfl

/-- For every point $z \in B_m$ (`libraryBook m`), `libraryInftyZeroMap z = ((2 : ℝ) ^ m)⁻¹`. -/
theorem libraryInftyZeroMap_eq_of_mem_libraryBook {m : ℕ} {z : Library} (hz : z ∈ libraryBook m) :
    libraryInftyZeroMap z = ((2 : ℝ) ^ m)⁻¹ := by
  rcases hz with ⟨b, rfl⟩
  exact libraryInftyZeroMap_libraryBookEmbed m b

/-- At `libraryInfty`, `libraryInftyZeroMap` vanishes. -/
@[simp, grind =]
theorem libraryInftyZeroMap_libraryInfty : libraryInftyZeroMap libraryInfty = 0 :=
  rfl

/-- The exact zero-set of `libraryInftyZeroMap` is the singleton `{libraryInfty}`. -/
theorem zeroSet_libraryInftyZeroMap : libraryInftyZeroMap.zeroSet = {libraryInfty} := by
  ext z
  rw [ContinuousMap.mem_zeroSet_iff, Set.mem_singleton_iff]
  rcases surjective_libraryQuotient z with ⟨x, rfl⟩
  cases x with
  | sheet p m n =>
    change ((2 : ℝ) ^ m)⁻¹ = 0 ↔ libraryQuotient (PreLibrary.sheet p m n) = libraryInfty
    have hne : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
    simp [hne]
  | infty =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The singleton `{libraryInfty}` is a zero-set in `Library`. -/
theorem singleton_libraryInfty_mem_zeroSets :
    ({libraryInfty} : Set Library) ∈ TopologicalSpace.zeroSets Library :=
  TopologicalSpace.mem_zeroSets_iff.mpr ⟨libraryInftyZeroMap, zeroSet_libraryInftyZeroMap⟩

/-- Every singleton `{libraryBookEmbed m b}` inside a column book $B_m$ is a zero-set in `Library`,
obtained by extending a zero-set witness on `Book` by $1$ outside the clopen subspace $B_m$. -/
theorem singleton_libraryBookEmbed_mem_zeroSets (m : ℕ) (b : Book) :
    ({libraryBookEmbed m b} : Set Library) ∈ TopologicalSpace.zeroSets Library := by
  rcases TopologicalSpace.mem_zeroSets_iff.mp (singleton_mem_zeroSets_book b) with ⟨g, hg_zero⟩
  let Φ : PreLibrary → ℝ := fun
    | PreLibrary.sheet p m' n => if m' = m then g (bookQuotient (p, n)) else 1
    | PreLibrary.infty => 1
  have hΦ_cont : Continuous Φ := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_preLibrary_iff]
    refine ⟨fun m' n ↦ ?_, fun h1U ↦ ⟨m + 1, fun x hx ↦ ?_⟩⟩
    · by_cases hm' : m' = m
      · subst hm'
        have hcont_slice : Continuous (fun p : NiemytzkyPlane ↦ g (bookQuotient (p, n))) :=
          g.continuous.comp (continuous_bookQuotient.comp (continuous_id.prodMk continuous_const))
        change IsOpen ((fun p : NiemytzkyPlane ↦ Φ (PreLibrary.sheet p m' n)) ⁻¹' U)
        simpa [Φ] using hU.preimage hcont_slice
      · simp [Φ, hm']
    · rcases mem_preLibraryBasicNhds.mp hx with rfl | ⟨p, m', n, hm', _, rfl⟩
      · exact h1U
      · have hne : m' ≠ m := by omega
        change (if m' = m then g (bookQuotient (p, n)) else 1) ∈ U
        split_ifs with hm_eq
        · exact (hne hm_eq).elim
        · exact h1U
  have hΦ_rel : ∀ x y : PreLibrary, preLibrarySetoid.r x y → Φ x = Φ y := by
    rintro (⟨p₁, m₁, n₁⟩ | _) (⟨p₂, m₂, n₂⟩ | _) hrel
    · rcases hrel with ⟨rfl, hbook⟩
      dsimp [Φ]
      split_ifs with hm₁
      · exact congrArg g (bookQuotient_eq_iff.mpr hbook)
      · rfl
    · exact hrel.elim
    · exact hrel.elim
    · rfl
  let G : C(Library, ℝ) :=
    ⟨Quotient.lift Φ hΦ_rel, isQuotientMap_libraryQuotient.continuous_iff.mpr hΦ_cont⟩
  refine TopologicalSpace.mem_zeroSets_iff.mpr ⟨G, ?_⟩
  ext z
  rw [ContinuousMap.mem_zeroSet_iff, Set.mem_singleton_iff]
  rcases surjective_libraryQuotient z with ⟨x, rfl⟩
  cases x with
  | sheet p m' n =>
    change (if m' = m then g (bookQuotient (p, n)) else 1) = 0 ↔
      libraryQuotient (PreLibrary.sheet p m' n) = libraryBookEmbed m b
    split_ifs with hm'
    · subst hm'
      have hg_iff : g (bookQuotient (p, n)) = 0 ↔ bookQuotient (p, n) = b := by
        rw [← ContinuousMap.mem_zeroSet_iff, hg_zero, Set.mem_singleton_iff]
      rw [hg_iff, ← libraryBookEmbed_bookQuotient m' (p, n),
        (libraryBookEmbed_injective m').eq_iff]
    · refine ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ ?_⟩
      have hmem : PreLibrary.sheet p m' n ∈ libraryQuotient ⁻¹' libraryBook m := ⟨b, h.symm⟩
      rw [preimage_libraryQuotient_libraryBook] at hmem
      rcases hmem with ⟨q, k, hqk⟩
      injection hqk with _ hmm _
      exact (hm' hmm).elim
  | infty =>
    change (1 : ℝ) = 0 ↔ libraryInfty = libraryBookEmbed m b
    exact ⟨fun h ↦ (one_ne_zero h).elim,
      fun h ↦ (libraryInfty_notMem_libraryBook m ⟨b, h.symm⟩).elim⟩

/-- Every singleton subset `{x}` in `Library` is a zero-set of a continuous real-valued function. -/
theorem singleton_mem_zeroSets_library (x : Library) :
    ({x} : Set Library) ∈ TopologicalSpace.zeroSets Library := by
  have hx_univ : x ∈ (Set.univ : Set Library) := trivial
  rw [univ_eq_iUnion_libraryBook_union_infty] at hx_univ
  rcases hx_univ with hm | hinf
  · rcases Set.mem_iUnion.mp hm with ⟨m, b, rfl⟩
    exact singleton_libraryBookEmbed_mem_zeroSets m b
  · rw [Set.mem_singleton_iff.mp hinf]
    exact singleton_libraryInfty_mem_zeroSets

/-! ### 5. Open Sets Are $F_\sigma$, Closed Sets Are $G_\delta$, and Headline Theorems -/

/-- Every open subset of `Library` is an $F_\sigma$-set. -/
theorem isFSigma_of_isOpen_library {O : Set Library} (hO : IsOpen O) : IsFσ O := by
  classical
  let W : Set PreLibrary := libraryQuotient ⁻¹' O
  have hW_open : IsOpen W := hO.preimage continuous_libraryQuotient
  let W_inf : Set PreLibrary := if PreLibrary.infty ∈ W then {PreLibrary.infty} else ∅
  have hW_inf_closed : IsClosed W_inf := by
    dsimp [W_inf]
    split_ifs
    exacts [isClosed_singleton_preLibrary_infty, isClosed_empty]
  have hW_sheet_fsigma : ∀ m n : ℕ,
      IsFσ ((fun p : NiemytzkyPlane ↦ PreLibrary.sheet p m n) ''
        {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ W}) := fun m n ↦ by
    rcases isFσ_iff_eq_iUnion_nat.mp
      (isFSigma_of_isOpen_niemytzkyPlane ((isOpen_preLibrary_iff.mp hW_open).1 m n)) with
      ⟨C, hC_closed, hC_eq⟩
    rw [hC_eq, Set.image_iUnion]
    exact IsFσ.iUnion fun k ↦
      IsFσ.of_isClosed (isClosed_image_preLibrary_sheet (hC_closed k) m n)
  let fam : Option (ℕ × ℕ) → Set PreLibrary := fun
    | none => W_inf
    | some ⟨m, n⟩ => (fun p : NiemytzkyPlane ↦ PreLibrary.sheet p m n) ''
        {p : NiemytzkyPlane | PreLibrary.sheet p m n ∈ W}
  have hW_decomp : W = ⋃ i : Option (ℕ × ℕ), fam i := by
    ext x
    cases x with
    | sheet p m n =>
      have hnot : PreLibrary.sheet p m n ∉ W_inf := by dsimp [W_inf]; split_ifs <;> simp
      simp only [Set.mem_iUnion, Option.exists, Prod.exists, fam, hnot, false_or, Set.mem_image,
        PreLibrary.sheet.injEq, Set.mem_ofPred_eq]
      exact ⟨fun hpW ↦ ⟨m, n, p, hpW, rfl, rfl, rfl⟩,
        fun ⟨_, _, _, hqW, hqp, hmm, hnn⟩ ↦ hqp ▸ hmm ▸ hnn ▸ hqW⟩
    | infty =>
      dsimp [fam, W_inf]
      split_ifs with hmem <;> simp [Option.exists, hmem]
  have hW_fsigma : IsFσ W := by
    rw [hW_decomp]
    exact IsFσ.iUnion fun
      | none => IsFσ.of_isClosed hW_inf_closed
      | some ⟨m, n⟩ => hW_sheet_fsigma m n
  rcases isFσ_iff_eq_iUnion_nat.mp hW_fsigma with ⟨F, hF_closed, hW_eq⟩
  refine isFσ_iff_eq_iUnion_nat.mpr
    ⟨fun k ↦ libraryQuotient '' F k, fun k ↦ isClosedMap_libraryQuotient _ (hF_closed k), ?_⟩
  rw [← Set.image_iUnion, ← hW_eq]
  exact (Set.image_preimage_eq O surjective_libraryQuotient).symm

/-- Every closed subset of `Library` is a $G_\delta$-set. -/
theorem isGδ_of_isClosed_library {F : Set Library} (hF : IsClosed F) : IsGδ F :=
  isFσ_compl_iff.mp (isFSigma_of_isOpen_library hF.isOpen_compl)

/-- Main theorem on the Infinite Library $L$ (`Library`): $L$ is regular, not completely regular,
every singleton subset of $L$ is a zero-set, and every closed subset of $L$ is a $G_\delta$-set. -/
theorem library_main_theorem :
    RegularSpace Library ∧
      ¬ CompletelyRegularSpace Library ∧
      (∀ x : Library, ({x} : Set Library) ∈ TopologicalSpace.zeroSets Library) ∧
      (∀ F : Set Library, IsClosed F → IsGδ F) :=
  ⟨inferInstance, not_completelyRegularSpace_library,
    singleton_mem_zeroSets_library, fun _ hF ↦ isGδ_of_isClosed_library hF⟩

/-- Full topological summary of the Infinite Library $L$ (`Library`): $L$ is first-countable and
$T_3$, not completely regular, every singleton subset of $L$ is a zero-set, and every closed subset
of $L$ is a $G_\delta$-set. -/
theorem library_firstCountable_t3_summary :
    FirstCountableTopology Library ∧
      T3Space Library ∧
      ¬ CompletelyRegularSpace Library ∧
      (∀ x : Library, ({x} : Set Library) ∈ TopologicalSpace.zeroSets Library) ∧
      (∀ F : Set Library, IsClosed F → IsGδ F) :=
  ⟨inferInstance, inferInstance, not_completelyRegularSpace_library,
    singleton_mem_zeroSets_library, fun _ hF ↦ isGδ_of_isClosed_library hF⟩

/-! ### 6. Sharpness of Bezhanishvili's Dedekind–MacNeille Completion Characterization -/

/-- `CozeroOpens Library` is meet-dense in `TopologicalSpace.Opens Library`: every open set in
`Library` is the infimum in `Opens Library` of the cozero open sets containing it. -/
theorem cozeroOpens_infDense_library (U : Opens Library) :
    sInf {V : Opens Library | ∃ C : CozeroOpens Library, C.1 = V ∧ U ≤ V} = U :=
  cozeroOpens_infDense_of_singleton_mem_zeroSets singleton_mem_zeroSets_library U

/-- `CozeroOpens Library` is **not** join-dense in `TopologicalSpace.Opens Library`: not every open
set in `Library` is the supremum of the cozero open sets contained in it. -/
theorem not_cozeroOpens_supDense_library :
    ¬ ∀ U : Opens Library,
        sSup {V : Opens Library | ∃ C : CozeroOpens Library, C.1 = V ∧ V ≤ U} = U :=
  fun hSup ↦
    not_completelyRegularSpace_library
      (cozeroOpens_supDense_iff_completelyRegularSpace.mp hSup)

/-- `TopologicalSpace.Opens Library` is **not** the canonical Dedekind–MacNeille completion of
`CozeroOpens Library`. -/
theorem not_isCanonicalDMCompletionOfCozero_library :
    ¬ IsCanonicalDMCompletionOfCozero Library :=
  fun hDM ↦ not_completelyRegularSpace_library (isCanonicalDMCompletionOfCozero_iff.mp hDM).1

/-- There is no order isomorphism `DedekindCut (CozeroOpens Library) ≃o TopologicalSpace.Opens
Library` sending each principal cut `DedekindCut.principal C` to `C.1`. -/
theorem not_exists_orderIso_dedekindCut_cozeroOpens_library :
    ¬ ∃ e : DedekindCut (CozeroOpens Library) ≃o TopologicalSpace.Opens Library,
        ∀ C : CozeroOpens Library, e (DedekindCut.principal C) = C.1 :=
  fun hex ↦
    not_isCanonicalDMCompletionOfCozero_library
      (isCanonicalDMCompletionOfCozero_iff_exists_orderIso.mpr hex)

/-- Sharpness of Bezhanishvili's Dedekind–MacNeille completion characterization: there exists a
first-countable $T_3$ topological space $X$ (namely `Library`) in which every singleton subset is a
zero-set and every closed subset is a $G_\delta$-set, yet $\mathrm{O}(X)$ is not the canonical
Dedekind–MacNeille completion of $\mathrm{Coz}(X)$. -/
theorem exists_t3Space_singleton_zeroSets_not_dmCompletion :
    ∃ (X : Type) (_ : TopologicalSpace X),
      RegularSpace X ∧ T0Space X ∧ FirstCountableTopology X ∧
        (∀ x : X, ({x} : Set X) ∈ TopologicalSpace.zeroSets X) ∧
        (∀ F : Set X, IsClosed F → IsGδ F) ∧
        ¬ IsCanonicalDMCompletionOfCozero X :=
  ⟨Library, inferInstance, inferInstance, inferInstance, inferInstance,
    singleton_mem_zeroSets_library, fun _ hF ↦ isGδ_of_isClosed_library hF,
    not_isCanonicalDMCompletionOfCozero_library⟩

/-- Sharpness of Bezhanishvili's Dedekind–MacNeille completion characterization in terms of
`DedekindCut`: there exists a first-countable $T_3$ topological space $X$ (namely `Library`) in
which every singleton subset is a zero-set and every closed subset is a $G_\delta$-set, yet there is
no order isomorphism `DedekindCut (CozeroOpens X) ≃o TopologicalSpace.Opens X` sending each
principal cut `DedekindCut.principal C` to `C.1`. -/
theorem exists_t3Space_singleton_zeroSets_not_exists_orderIso_dmCompletion :
    ∃ (X : Type) (_ : TopologicalSpace X),
      RegularSpace X ∧ T0Space X ∧ FirstCountableTopology X ∧
        (∀ x : X, ({x} : Set X) ∈ TopologicalSpace.zeroSets X) ∧
        (∀ F : Set X, IsClosed F → IsGδ F) ∧
        ¬ ∃ e : DedekindCut (CozeroOpens X) ≃o TopologicalSpace.Opens X,
          ∀ C : CozeroOpens X, e (DedekindCut.principal C) = C.1 :=
  ⟨Library, inferInstance, inferInstance, inferInstance, inferInstance,
    singleton_mem_zeroSets_library, fun _ hF ↦ isGδ_of_isClosed_library hF,
    not_exists_orderIso_dedekindCut_cozeroOpens_library⟩

end Papers.arxiv_2508_13325
