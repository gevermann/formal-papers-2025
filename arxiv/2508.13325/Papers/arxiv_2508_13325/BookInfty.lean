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

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# One-Point Extension of Jones's Book ($B \cup \{\infty\}$)

This module formalizes the second part of Section 2 of Klaas Pieter Hart, *An Infinite Library*
(`arXiv:2508.13325v1`), under standard Lean axioms.

Adjoining a point at infinity $\infty$ to `TopologicalSpace.NiemytzkyPlane × ℕ` (`PreBookInfty`)
with basic neighborhoods $U_m = \{\infty\} \cup (N \times \{n \in \mathbb{N} \mid n \ge m\})$ and
passing to the quotient `BookInfty` modulo Jones's alternating sewing relation
(`preBookInftySetoid`), we prove:

- `Book` embeds openly onto `{bookInftyPt}ᶜ` (`isOpenEmbedding_bookToBookInfty`).
- The quotient map $\pi : (N \times \mathbb{N}) \cup \{\infty\} \to B \cup \{\infty\}$ is closed
  (`isClosedMap_bookInftyQuotient`), and $B \cup \{\infty\}$ is first-countable and $T_3$
  (regular and $T_1$) (`instFirstCountableTopologyBookInfty`, `instT3SpaceBookInfty`).
- $B \cup \{\infty\}$ is **not** completely regular (`not_completelyRegularSpace_bookInfty`,
  `regularSpace_and_not_completelyRegularSpace_bookInfty`): `bookInftyPt` cannot be separated from
  the disjoint closed subset `bookInftyFirstRationalSeam` ($Q_0$) by any continuous real-valued
  function.
- Every open subset of `BookInfty` and of `Book` is an $F_\sigma$-set in the sense of
  `TopologicalSpace.IsFσ` (`isFSigma_of_isOpen_bookInfty`, `isFSigma_of_isOpen_book`), and dually
  every closed subset is a $G_\delta$-set (`isGδ_of_isClosed_bookInfty`, `isGδ_of_isClosed_book`).
- Although `{bookInftyPt}` is a $G_\delta$-set (`isGδ_singleton_bookInftyPt`), it is **not** a
  real zero-set (`singleton_bookInftyPt_notMem_zeroSets`), whereas every singleton `{z}` with
  $z \neq \infty$ is a zero-set (`singleton_mem_zeroSets_of_ne_bookInftyPt`; summarized by
  `singleton_mem_zeroSets_bookInfty_iff`).

## Main declarations

- `PreBookInfty`, `preBookInftyBasicNhds`, `preBookInftySetoid`, `BookInfty`, `bookInftyQuotient`,
  `bookInftyPt`, `bookToBookInfty`, `isOpenEmbedding_bookToBookInfty`,
  `isClosedMap_bookInftyQuotient`, `instT1SpaceBookInfty`, `instFirstCountableTopologyBookInfty`,
  `instRegularSpaceBookInfty`, `instT3SpaceBookInfty`.
- `bookInftyFirstRationalSeam`, `isClosed_bookInftyFirstRationalSeam`,
  `bookInftyPt_notMem_bookInftyFirstRationalSeam`, `apply_bookInftyPt_eq_zero_of_eqOn_zero`,
  `not_completelyRegularSpace_bookInfty`, `regularSpace_and_not_completelyRegularSpace_bookInfty`.
- `isFSigma_of_isOpen_bookInfty`, `isGδ_of_isClosed_bookInfty`, `isGδ_singleton_bookInftyPt`,
  `isFSigma_of_isOpen_book`, `isGδ_of_isClosed_book`, `singleton_bookInftyPt_notMem_zeroSets`,
  `singleton_mem_zeroSets_of_ne_bookInftyPt`, `singleton_mem_zeroSets_bookInfty_iff`.

## Source correspondence

- `library.tex`, lines 285–315:
  `PreBookInfty`, `BookInfty`, `isClosedMap_bookInftyQuotient`, `instT3SpaceBookInfty`,
  `not_completelyRegularSpace_bookInfty`.
- `library.tex`, lines 84–85 and 335–368:
  `isFSigma_of_isOpen_bookInfty`, `isGδ_of_isClosed_bookInfty`, `isGδ_singleton_bookInftyPt`,
  `isFSigma_of_isOpen_book`, `isGδ_of_isClosed_book`, `singleton_bookInftyPt_notMem_zeroSets`,
  `singleton_mem_zeroSets_of_ne_bookInftyPt`, `singleton_mem_zeroSets_bookInfty_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13325

open Filter Set PaperLib.TopologicalSpace TopologicalSpace Topology

/-! ### 1. Local product, step, and finite-fiber quotient helpers -/

private lemma isOpen_prod_nat_iff {X : Type*} [TopologicalSpace X] {W : Set (X × ℕ)} :
    IsOpen W ↔ ∀ n : ℕ, IsOpen {x : X | (x, n) ∈ W} := by
  refine ⟨fun hW n ↦ hW.preimage (continuous_id.prodMk continuous_const), fun h ↦ ?_⟩
  have heq : W = ⋃ n : ℕ, {x : X | (x, n) ∈ W} ×ˢ ({n} : Set ℕ) := by ext ⟨x, n⟩; simp
  rw [heq]; exact isOpen_iUnion fun n ↦ (h n).prod (isOpen_discrete {n})

private lemma bookStepRel_eq_mk_succ {a b : NiemytzkyPlane × ℕ} (h : BookStepRel a b) :
    b = (a.1, a.2 + 1) := by
  rcases bookStepRel_iff.mp h with ⟨_, hb2, _, hb1⟩ | ⟨_, hb2, _, hb1⟩ <;> exact Prod.ext hb1 hb2

private lemma bookStepRel_fst_mem_niemytzkyAxis {a b : NiemytzkyPlane × ℕ} (h : BookStepRel a b) :
    a.1 ∈ niemytzkyAxis := by
  rcases bookStepRel_iff.mp h with ⟨_, _, hrat, _⟩ | ⟨_, _, hirr, _⟩
  · rcases mem_rationalAxis.mp hrat with ⟨q, hq⟩; rw [hq]; simp
  · rcases mem_irrationalAxis.mp hirr with ⟨x, _, hx⟩; rw [hx]; simp

private lemma finite_preimage_singleton_bookQuotient (b : Book) :
    (bookQuotient ⁻¹' {b}).Finite := by
  rcases surjective_bookQuotient b with ⟨⟨p, n⟩, rfl⟩
  refine (Set.toFinite {(p, n), (p, n - 1), (p, n + 1)}).subset fun c hc ↦ ?_
  have hrel : bookSetoid.r c (p, n) := bookQuotient_eq_iff.mp hc
  rcases bookSetoid_rel_iff.mp hrel with rfl | hcp | hpc
  · exact Set.mem_insert _ _
  · have hsucc := Prod.ext_iff.mp (bookStepRel_eq_mk_succ hcp)
    have hc_eq : c = (p, n - 1) := Prod.ext hsucc.1.symm (by omega)
    exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hc_eq))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_singleton_iff.mpr (bookStepRel_eq_mk_succ hpc)))

private lemma firstCountableTopology_of_isQuotientMap_isClosedMap_finite_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology X]
    {π : X → Y} (hquot : Topology.IsQuotientMap π) (hcl : IsClosedMap π)
    (hfin : ∀ y : Y, (π ⁻¹' {y}).Finite) : FirstCountableTopology Y where
  nhds_generated_countable y := by
    classical
    choose u hu using fun x : X ↦ Filter.exists_antitone_basis (𝓝 x)
    let U : X → ℕ → Set X := fun x k ↦ interior (u x k)
    let s : Finset X := (hfin y).toFinset
    let V : ℕ → Set X := fun k ↦ ⋃ x ∈ s, U x k
    let W : ℕ → Set Y := fun k ↦ (π '' (V k)ᶜ)ᶜ
    have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦
      (hcl _ (isOpen_biUnion fun x _ ↦ isOpen_interior).isClosed_compl).isOpen_compl
    have hyW : ∀ k : ℕ, y ∈ W k := fun k ⟨z, hzV, hπz⟩ ↦
      hzV (Set.mem_biUnion ((hfin y).mem_toFinset.mpr hπz)
        (mem_interior_iff_mem_nhds.mpr ((hu z).mem k)))
    have hbasis : (𝓝 y).HasBasis (fun _ : ℕ ↦ True) W := by
      rw [Filter.hasBasis_iff]; intro S
      refine ⟨fun hS ↦ ?_, fun ⟨k, _, hsub⟩ ↦ mem_of_superset ((hW_open k).mem_nhds (hyW k)) hsub⟩
      rcases mem_nhds_iff.mp hS with ⟨O, hOS, hO_open, hyO⟩
      have hpre_open : IsOpen (π ⁻¹' O) := hO_open.preimage hquot.continuous
      have hex_k : ∀ x : X, x ∈ s → ∃ k : ℕ, U x k ⊆ π ⁻¹' O := fun x hx ↦ by
        have hπx : π x = y := (hfin y).mem_toFinset.mp hx
        rcases (hu x).toHasBasis.mem_iff.mp (hpre_open.mem_nhds (by simpa [hπx] using hyO)) with
          ⟨k, _, hk⟩
        exact ⟨k, interior_subset.trans hk⟩
      choose k_fn hk_fn using fun x : s ↦ hex_k x.1 x.2
      let K : ℕ := s.attach.sup k_fn
      refine ⟨K, trivial, fun y' hy' ↦ ?_⟩
      rcases hquot.surjective y' with ⟨z, rfl⟩
      have hzV : z ∈ V K := by by_contra hz_not; exact hy' ⟨z, hz_not, rfl⟩
      rcases Set.mem_iUnion₂.mp hzV with ⟨x, hxs, hzx⟩
      exact hOS (hk_fn ⟨x, hxs⟩
        (interior_mono ((hu x).antitone (Finset.le_sup (s.mem_attach ⟨x, hxs⟩))) hzx))
    exact hbasis.isCountablyGenerated

private lemma regularSpace_of_isQuotientMap_isClosedMap_finite_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    {π : X → Y} (hquot : Topology.IsQuotientMap π) (hcl : IsClosedMap π)
    (hfin : ∀ y : Y, (π ⁻¹' {y}).Finite) : RegularSpace Y := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun y s hs ↦ ?_
  rcases mem_nhds_iff.mp hs with ⟨O, hOs, hO_open, hyO⟩
  have hpre_open : IsOpen (π ⁻¹' O) := hO_open.preimage hquot.continuous
  have hex_C : ∀ x ∈ π ⁻¹' {y}, ∃ C : Set X, C ∈ 𝓝 x ∧ IsClosed C ∧ C ⊆ π ⁻¹' O := fun x hx ↦ by
    have hπx : π x = y := hx
    exact exists_mem_nhds_isClosed_subset (hpre_open.mem_nhds (by simpa [hπx] using hyO))
  choose C hC_nhds hC_closed hC_sub using fun x : (π ⁻¹' {y}) ↦ hex_C x.1 x.2
  have _ : Finite (π ⁻¹' {y}) := (hfin y).to_subtype
  let U : Set X := ⋃ x : (π ⁻¹' {y}), interior (C x)
  let K : Set X := ⋃ x : (π ⁻¹' {y}), C x
  let t : Set Y := π '' K
  let W : Set Y := (π '' Uᶜ)ᶜ
  have hW_open : IsOpen W :=
    (hcl _ (isOpen_iUnion fun _ ↦ isOpen_interior).isClosed_compl).isOpen_compl
  have hyW : y ∈ W := fun ⟨z, hzU, hπz⟩ ↦
    hzU (Set.mem_iUnion.mpr ⟨⟨z, hπz⟩, mem_interior_iff_mem_nhds.mpr (hC_nhds ⟨z, hπz⟩)⟩)
  have hWt : W ⊆ t := fun y' hy' ↦ by
    rcases hquot.surjective y' with ⟨z, rfl⟩
    have hzU : z ∈ U := by by_contra hz_not; exact hy' ⟨z, hz_not, rfl⟩
    rcases Set.mem_iUnion.mp hzU with ⟨x, hzx⟩
    exact ⟨z, Set.mem_iUnion.mpr ⟨x, interior_subset hzx⟩, rfl⟩
  have hts : t ⊆ s := by
    rintro _ ⟨z, hzK, rfl⟩
    rcases Set.mem_iUnion.mp hzK with ⟨x, hzx⟩
    exact hOs (hC_sub x hzx)
  exact ⟨t, mem_of_superset (hW_open.mem_nhds hyW) hWt,
    hcl K (isClosed_iUnion_of_finite hC_closed), hts⟩

/-! ### 2. One-point extension $(N \times \mathbb{N}) \cup \{\infty\}$ (`PreBookInfty`) and
$B \cup \{\infty\}$ (`BookInfty`) -/

/-- Underlying carrier of the one-point extension $(N \times \mathbb{N}) \cup \{\infty\}$ prior to
the Jones sewing quotient. -/
inductive PreBookInfty : Type
  | sheet (p : NiemytzkyPlane) (n : ℕ) : PreBookInfty
  | infty : PreBookInfty

/-- `PreBookInfty` is inhabited by `PreBookInfty.infty`. -/
instance instInhabitedPreBookInfty : Inhabited PreBookInfty := ⟨PreBookInfty.infty⟩
/-- `PreBookInfty` is nontrivial. -/
instance instNontrivialPreBookInfty : Nontrivial PreBookInfty :=
  ⟨⟨PreBookInfty.sheet (niemytzkyBoundaryPt 0) 0, PreBookInfty.infty, nofun⟩⟩

/-- Basic neighborhood $U_m = \{\infty\} \cup (N \times \{n \in \mathbb{N} \mid n \ge m\})$ of
`PreBookInfty.infty`. -/
def preBookInftyBasicNhds (m : ℕ) : Set PreBookInfty :=
  {PreBookInfty.infty} ∪ {x | ∃ p n, n ≥ m ∧ x = PreBookInfty.sheet p n}
/-- Explicit equational unfolding of `preBookInftyBasicNhds`. -/
lemma preBookInftyBasicNhds_def (m : ℕ) :
    preBookInftyBasicNhds m =
      {PreBookInfty.infty} ∪ {x | ∃ p n, n ≥ m ∧ x = PreBookInfty.sheet p n} := rfl
/-- Membership characterization for `preBookInftyBasicNhds m`. -/
@[simp, grind =]
lemma mem_preBookInftyBasicNhds {m : ℕ} {x : PreBookInfty} :
    x ∈ preBookInftyBasicNhds m ↔
      x = PreBookInfty.infty ∨ ∃ p n, n ≥ m ∧ x = PreBookInfty.sheet p n := Iff.rfl

private lemma sheet_mem_preBookInftyBasicNhds_iff {m n : ℕ} {p : NiemytzkyPlane} :
    PreBookInfty.sheet p n ∈ preBookInftyBasicNhds m ↔ m ≤ n := by simp

private lemma preBookInftyBasicNhds_antitone : Antitone preBookInftyBasicNhds := by
  intro m₁ m₂ hm x hx
  rcases mem_preBookInftyBasicNhds.mp hx with rfl | ⟨p, n, hn, rfl⟩
  exacts [Or.inl rfl, Or.inr ⟨p, n, hm.trans hn, rfl⟩]

/-- Topology on `PreBookInfty`: a subset $W$ is open if and only if its slice on every sheet
$N \times \{n\}$ is open in `NiemytzkyPlane` and, whenever $\infty \in W$, $W$ contains
`preBookInftyBasicNhds m` for some $m \in \mathbb{N}$. -/
instance instTopologicalSpacePreBookInfty : TopologicalSpace PreBookInfty where
  IsOpen W :=
    (∀ n : ℕ, IsOpen {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ W}) ∧
      (PreBookInfty.infty ∈ W → ∃ m : ℕ, preBookInftyBasicNhds m ⊆ W)
  isOpen_univ := ⟨fun _ ↦ isOpen_univ, fun _ ↦ ⟨0, Set.subset_univ _⟩⟩
  isOpen_inter W₁ W₂ hW₁ hW₂ := by
    refine ⟨fun n ↦ (hW₁.1 n).inter (hW₂.1 n), fun ⟨h₁, h₂⟩ ↦ ?_⟩
    rcases hW₁.2 h₁ with ⟨m₁, hm₁⟩; rcases hW₂.2 h₂ with ⟨m₂, hm₂⟩
    exact ⟨max m₁ m₂, fun x hx ↦
      ⟨hm₁ (preBookInftyBasicNhds_antitone (le_max_left m₁ m₂) hx),
        hm₂ (preBookInftyBasicNhds_antitone (le_max_right m₁ m₂) hx)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun n ↦ ?_, fun ⟨W, hWS, hinf⟩ ↦ ?_⟩
    · have heq : {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ ⋃₀ S} =
          ⋃ W ∈ S, {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ W} := by ext p; simp
      rw [heq]; exact isOpen_biUnion fun W hWS ↦ (hS W hWS).1 n
    · rcases (hS W hWS).2 hinf with ⟨m, hm⟩
      exact ⟨m, hm.trans (Set.subset_sUnion_of_mem hWS)⟩

/-- Explicit equational unfolding of `IsOpen` on `PreBookInfty`. -/
lemma isOpen_preBookInfty_def (W : Set PreBookInfty) :
    IsOpen W =
      ((∀ n : ℕ, IsOpen {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ W}) ∧
        (PreBookInfty.infty ∈ W → ∃ m : ℕ, preBookInftyBasicNhds m ⊆ W)) := rfl
/-- Characterization of open subsets of `PreBookInfty`. -/
@[grind =]
lemma isOpen_preBookInfty_iff {W : Set PreBookInfty} :
    IsOpen W ↔
      (∀ n : ℕ, IsOpen {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ W}) ∧
        (PreBookInfty.infty ∈ W → ∃ m : ℕ, preBookInftyBasicNhds m ⊆ W) := Iff.rfl

/-- Every basic neighborhood `preBookInftyBasicNhds m` is open in `PreBookInfty`. -/
theorem isOpen_preBookInftyBasicNhds (m : ℕ) : IsOpen (preBookInftyBasicNhds m) :=
  isOpen_preBookInfty_iff.mpr ⟨fun n ↦ by by_cases hmn : m ≤ n <;> simp [hmn],
    fun _ ↦ ⟨m, Subset.rfl⟩⟩

/-- Every basic neighborhood `preBookInftyBasicNhds m` is closed (hence clopen) in
`PreBookInfty`. -/
theorem isClosed_preBookInftyBasicNhds (m : ℕ) : IsClosed (preBookInftyBasicNhds m) := by
  rw [← isOpen_compl_iff, isOpen_preBookInfty_iff]
  exact ⟨fun n ↦ by by_cases hmn : m ≤ n <;> simp [hmn], fun hinf ↦ (hinf (Or.inl rfl)).elim⟩

/-- The countable family `{preBookInftyBasicNhds m | m ∈ ℕ}` is a neighborhood basis at
`PreBookInfty.infty`. -/
theorem hasBasis_nhds_preBookInfty_infty :
    (𝓝 PreBookInfty.infty).HasBasis (fun _ : ℕ ↦ True) preBookInftyBasicNhds := by
  rw [Filter.hasBasis_iff]; intro S
  refine ⟨fun hS ↦ ?_, fun ⟨m, _, hsub⟩ ↦
    mem_of_superset ((isOpen_preBookInftyBasicNhds m).mem_nhds (Or.inl rfl)) hsub⟩
  rcases mem_nhds_iff.mp hS with ⟨W, hWS, hW_open, hinfW⟩
  rcases (isOpen_preBookInfty_iff.mp hW_open).2 hinfW with ⟨m, hm⟩
  exact ⟨m, trivial, hm.trans hWS⟩

private lemma tendsto_preBookInfty_sheet_atTop (p : ℕ → NiemytzkyPlane) :
    Filter.Tendsto (fun n : ℕ ↦ PreBookInfty.sheet (p n) n) Filter.atTop
      (𝓝 PreBookInfty.infty) := by
  rw [hasBasis_nhds_preBookInfty_infty.tendsto_right_iff]; intro m _
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  exact sheet_mem_preBookInftyBasicNhds_iff.mpr hn

/-- The sheet inclusion `(p, n) ↦ PreBookInfty.sheet p n` is an open topological embedding of
`NiemytzkyPlane × ℕ` into `PreBookInfty`. -/
theorem isOpenEmbedding_preBookInfty_sheet :
    Topology.IsOpenEmbedding (fun q : NiemytzkyPlane × ℕ ↦ PreBookInfty.sheet q.1 q.2) := by
  let ι : NiemytzkyPlane × ℕ → PreBookInfty := fun q ↦ PreBookInfty.sheet q.1 q.2
  have hinj : Function.Injective ι := by
    rintro ⟨p₁, n₁⟩ ⟨p₂, n₂⟩ h; injection h with hp hn; exact Prod.ext hp hn
  have hcont : Continuous ι :=
    continuous_def.mpr fun W hW ↦ isOpen_prod_nat_iff.mpr (isOpen_preBookInfty_iff.mp hW).1
  have hopen : IsOpenMap ι := fun U hU ↦ by
    rw [isOpen_preBookInfty_iff]
    refine ⟨fun n ↦ ?_, fun ⟨q, _, hq⟩ ↦ by cases hq⟩
    have heq : {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ ι '' U} =
        {p : NiemytzkyPlane | (p, n) ∈ U} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_image, ι]
      exact ⟨fun ⟨⟨q, k⟩, hqk, heq'⟩ ↦ by cases heq'; exact hqk, fun hpU ↦ ⟨(p, n), hpU, rfl⟩⟩
    rw [heq]; exact (isOpen_prod_nat_iff.mp hU) n
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

/-- The singleton `{PreBookInfty.infty}` is closed in `PreBookInfty`. -/
theorem isClosed_singleton_preBookInfty_infty :
    IsClosed ({PreBookInfty.infty} : Set PreBookInfty) := by
  rw [← isOpen_compl_iff]
  have hrange : Set.range (fun q : NiemytzkyPlane × ℕ ↦ PreBookInfty.sheet q.1 q.2) =
      ({PreBookInfty.infty} : Set PreBookInfty)ᶜ := by
    ext x; cases x with
    | sheet p n => exact ⟨fun _ ↦ nofun, fun _ ↦ ⟨(p, n), rfl⟩⟩
    | infty => simp
  rw [← hrange]; exact isOpenEmbedding_preBookInfty_sheet.isOpen_range

private lemma isClosed_image_preBookInfty_sheet {K : Set NiemytzkyPlane} (hK : IsClosed K)
    (n : ℕ) : IsClosed ((fun p : NiemytzkyPlane ↦ PreBookInfty.sheet p n) '' K) := by
  rw [← isOpen_compl_iff, isOpen_preBookInfty_iff]
  refine ⟨fun m ↦ ?_, fun _ ↦ ⟨n + 1, ?_⟩⟩
  · by_cases hmn : m = n
    · subst hmn; convert hK.isOpen_compl using 1; ext p; simp
    · simp [Ne.symm hmn]
  · rintro x (rfl | ⟨p, k, hk, rfl⟩) ⟨q, _, hq⟩
    · cases hq
    · injection hq with _ hnk; omega

private instance instFirstCountableTopologyPreBookInfty : FirstCountableTopology PreBookInfty where
  nhds_generated_countable
    | PreBookInfty.sheet p n => by
      rw [← isOpenEmbedding_preBookInfty_sheet.map_nhds_eq (p, n)]; infer_instance
    | PreBookInfty.infty => hasBasis_nhds_preBookInfty_infty.isCountablyGenerated

private instance instRegularSpacePreBookInfty : RegularSpace PreBookInfty := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  cases x with
  | sheet p n =>
    rcases mem_nhds_iff.mp hs with ⟨W, hWs, hW_open, hpW⟩
    rcases exists_mem_nhds_isClosed_subset (((isOpen_preBookInfty_iff.mp hW_open).1 n).mem_nhds hpW)
      with ⟨K, hK_nhds, hK_closed, hK_sub⟩
    let t : Set PreBookInfty := (fun q : NiemytzkyPlane ↦ PreBookInfty.sheet q n) '' K
    let U : Set PreBookInfty :=
      (fun q : NiemytzkyPlane × ℕ ↦ PreBookInfty.sheet q.1 q.2) '' (interior K ×ˢ {n})
    have hU_open : IsOpen U :=
      isOpenEmbedding_preBookInfty_sheet.isOpenMap _ (isOpen_interior.prod (isOpen_discrete {n}))
    have hpU : PreBookInfty.sheet p n ∈ U :=
      ⟨(p, n), ⟨mem_interior_iff_mem_nhds.mpr hK_nhds, rfl⟩, rfl⟩
    have hUt : U ⊆ t := by
      rintro _ ⟨⟨q, k⟩, ⟨hq, hk⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hk; subst hk; exact ⟨q, interior_subset hq, rfl⟩
    exact ⟨t, mem_of_superset (hU_open.mem_nhds hpU) hUt,
      isClosed_image_preBookInfty_sheet hK_closed n,
      by rintro _ ⟨q, hqK, rfl⟩; exact hWs (hK_sub hqK)⟩
  | infty =>
    rcases hasBasis_nhds_preBookInfty_infty.mem_iff.mp hs with ⟨m, _, hm_sub⟩
    exact ⟨preBookInftyBasicNhds m, (isOpen_preBookInftyBasicNhds m).mem_nhds (Or.inl rfl),
      isClosed_preBookInftyBasicNhds m, hm_sub⟩

/-- Equivalence relation on `PreBookInfty` lifting `bookSetoid` on sheets and isolating
`PreBookInfty.infty`. -/
def preBookInftySetoid : Setoid PreBookInfty where
  r x y :=
    match x, y with
    | PreBookInfty.sheet p₁ n₁, PreBookInfty.sheet p₂ n₂ => bookSetoid.r (p₁, n₁) (p₂, n₂)
    | PreBookInfty.infty, PreBookInfty.infty => True
    | _, _ => False
  iseqv := by
    refine ⟨fun x ↦ ?_, fun {x y} h ↦ ?_, fun {x y z} h₁₂ h₂₃ ↦ ?_⟩
    · cases x; exacts [bookSetoid.refl _, trivial]
    · cases x <;> cases y; exacts [bookSetoid.symm h, h, h, trivial]
    · cases x <;> cases y <;> cases z
      exacts [bookSetoid.trans h₁₂ h₂₃, h₂₃.elim, h₁₂.elim, h₁₂.elim, h₁₂.elim, h₁₂.elim, h₂₃.elim,
        trivial]

/-- Explicit equational unfolding of `preBookInftySetoid.r`. -/
lemma preBookInftySetoid_rel_def (x y : PreBookInfty) :
    preBookInftySetoid.r x y =
      match x, y with
      | PreBookInfty.sheet p₁ n₁, PreBookInfty.sheet p₂ n₂ => bookSetoid.r (p₁, n₁) (p₂, n₂)
      | PreBookInfty.infty, PreBookInfty.infty => True
      | _, _ => False := rfl
/-- Characterization of `preBookInftySetoid.r`. -/
@[grind =]
theorem preBookInftySetoid_rel_iff {x y : PreBookInfty} :
    preBookInftySetoid.r x y ↔
      (x = PreBookInfty.infty ∧ y = PreBookInfty.infty) ∨
        ∃ p₁ n₁ p₂ n₂,
          x = PreBookInfty.sheet p₁ n₁ ∧ y = PreBookInfty.sheet p₂ n₂ ∧
            bookSetoid.r (p₁, n₁) (p₂, n₂) := by
  cases x <;> cases y <;> simp [preBookInftySetoid_rel_def]

/-- The one-point quotient extension $B \cup \{\infty\}$ of Jones's book $B$. -/
def BookInfty : Type := Quotient preBookInftySetoid
/-- Explicit equational unfolding of `BookInfty`. -/
lemma bookInfty_def : BookInfty = Quotient preBookInftySetoid := rfl
/-- Quotient topology on `BookInfty` induced from `PreBookInfty`. -/
instance instTopologicalSpaceBookInfty : TopologicalSpace BookInfty :=
  instTopologicalSpaceQuotient

/-- Canonical quotient map $\pi : (N \times \mathbb{N}) \cup \{\infty\} \to B \cup \{\infty\}$. -/
def bookInftyQuotient : PreBookInfty → BookInfty := Quotient.mk preBookInftySetoid
/-- Explicit equational unfolding of `bookInftyQuotient`. -/
lemma bookInftyQuotient_def : bookInftyQuotient = Quotient.mk preBookInftySetoid := rfl
/-- Continuity of `bookInftyQuotient`. -/
theorem continuous_bookInftyQuotient : Continuous bookInftyQuotient := continuous_quotient_mk'
/-- Surjectivity of `bookInftyQuotient`. -/
theorem surjective_bookInftyQuotient : Function.Surjective bookInftyQuotient :=
  Quotient.mk_surjective
/-- `bookInftyQuotient` is a topological quotient map. -/
theorem isQuotientMap_bookInftyQuotient : Topology.IsQuotientMap bookInftyQuotient :=
  isQuotientMap_quotient_mk'
/-- Exact fiber equality criterion for `bookInftyQuotient`. -/
@[grind =]
theorem bookInftyQuotient_eq_iff {x y : PreBookInfty} :
    bookInftyQuotient x = bookInftyQuotient y ↔ preBookInftySetoid.r x y := Quotient.eq

/-- The point at infinity $\infty \in B \cup \{\infty\}$. -/
def bookInftyPt : BookInfty := bookInftyQuotient PreBookInfty.infty
/-- Explicit equational unfolding of `bookInftyPt`. -/
lemma bookInftyPt_def : bookInftyPt = bookInftyQuotient PreBookInfty.infty := rfl

/-- `bookInftyQuotient x` equals `bookInftyPt` if and only if $x = \infty$. -/
@[simp, grind =]
theorem bookInftyQuotient_eq_bookInftyPt_iff {x : PreBookInfty} :
    bookInftyQuotient x = bookInftyPt ↔ x = PreBookInfty.infty := by
  rw [bookInftyPt_def, bookInftyQuotient_eq_iff, preBookInftySetoid_rel_iff]; cases x <;> simp

/-- `BookInfty` is inhabited by `bookInftyPt`. -/
instance instInhabitedBookInfty : Inhabited BookInfty := ⟨bookInftyPt⟩
/-- `BookInfty` is nontrivial. -/
instance instNontrivialBookInfty : Nontrivial BookInfty where
  exists_pair_ne :=
    ⟨bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt 0) 0), bookInftyPt, by simp⟩

/-- Canonical inclusion $B \hookrightarrow B \cup \{\infty\}$ descending from the sheet embedding
$N \times \mathbb{N} \hookrightarrow (N \times \mathbb{N}) \cup \{\infty\}$. -/
def bookToBookInfty : Book → BookInfty :=
  Quotient.lift (fun q : NiemytzkyPlane × ℕ ↦ bookInftyQuotient (PreBookInfty.sheet q.1 q.2))
    fun _ _ hab ↦ bookInftyQuotient_eq_iff.mpr hab
/-- Explicit equational unfolding of `bookToBookInfty`. -/
lemma bookToBookInfty_def :
    bookToBookInfty =
      Quotient.lift (fun q : NiemytzkyPlane × ℕ ↦ bookInftyQuotient (PreBookInfty.sheet q.1 q.2))
        fun _ _ hab ↦ bookInftyQuotient_eq_iff.mpr hab := rfl
/-- Evaluation of `bookToBookInfty` on `bookQuotient q`. -/
@[simp, grind =]
lemma bookToBookInfty_bookQuotient (q : NiemytzkyPlane × ℕ) :
    bookToBookInfty (bookQuotient q) = bookInftyQuotient (PreBookInfty.sheet q.1 q.2) := rfl

/-- `bookToBookInfty` is injective. -/
theorem bookToBookInfty_injective : Function.Injective bookToBookInfty := by
  intro b₁ b₂ h
  rcases surjective_bookQuotient b₁ with ⟨q₁, rfl⟩
  rcases surjective_bookQuotient b₂ with ⟨q₂, rfl⟩
  rw [bookToBookInfty_bookQuotient, bookToBookInfty_bookQuotient, bookInftyQuotient_eq_iff] at h
  exact bookQuotient_eq_iff.mpr h

/-- The range of `bookToBookInfty` is `{bookInftyPt}ᶜ`. -/
theorem range_bookToBookInfty : Set.range bookToBookInfty = {bookInftyPt}ᶜ := by
  ext z; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨b, rfl⟩; rcases surjective_bookQuotient b with ⟨q, rfl⟩; simp
  · rcases surjective_bookInftyQuotient z with ⟨x, rfl⟩
    cases x with
    | sheet p n => exact ⟨bookQuotient (p, n), rfl⟩
    | infty => exact (hz rfl).elim

/-- `bookToBookInfty` is continuous. -/
theorem continuous_bookToBookInfty : Continuous bookToBookInfty :=
  isQuotientMap_bookQuotient.continuous_iff.mpr
    (continuous_bookInftyQuotient.comp isOpenEmbedding_preBookInfty_sheet.continuous)

/-- `bookToBookInfty : Book → BookInfty` is an open topological embedding. -/
theorem isOpenEmbedding_bookToBookInfty : Topology.IsOpenEmbedding bookToBookInfty := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_bookToBookInfty bookToBookInfty_injective fun U hU ↦ ?_
  rw [← isQuotientMap_bookInftyQuotient.isOpen_preimage, isOpen_preBookInfty_iff]
  refine ⟨fun n ↦ ?_, fun ⟨b, _, hb⟩ ↦ ?_⟩
  · have heq : {p : NiemytzkyPlane |
        PreBookInfty.sheet p n ∈ bookInftyQuotient ⁻¹' (bookToBookInfty '' U)} =
        {p : NiemytzkyPlane | (p, n) ∈ bookQuotient ⁻¹' U} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← bookToBookInfty_bookQuotient (p, n), bookToBookInfty_injective.mem_set_image]
    rw [heq]; exact (isOpen_prod_nat_iff.mp (hU.preimage continuous_bookQuotient)) n
  · have hrange : bookInftyPt ∈ Set.range bookToBookInfty := ⟨b, hb⟩
    rw [range_bookToBookInfty] at hrange; exact (hrange rfl).elim

/-! ### 3. Closedness of $\pi$, $T_3$ regularity, and failure of complete regularity at $\infty$ -/

/-- The quotient map `bookInftyQuotient : PreBookInfty → BookInfty` is a closed map. -/
theorem isClosedMap_bookInftyQuotient : IsClosedMap bookInftyQuotient := by
  intro F hF
  let S : Set PreBookInfty := bookInftyQuotient ⁻¹' (bookInftyQuotient '' F)
  rw [← isQuotientMap_bookInftyQuotient.isClosed_preimage, ← isOpen_compl_iff,
    isOpen_preBookInfty_iff]
  refine ⟨fun n ↦ ?_, fun hinf_not_S ↦ ?_⟩
  · rw [← isClosed_compl_iff]
    let S₁ : Set NiemytzkyPlane := {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ F}
    let S₂ : Set NiemytzkyPlane := {p : NiemytzkyPlane |
      ∃ (q : NiemytzkyPlane) (k : ℕ), PreBookInfty.sheet q k ∈ F ∧
        (BookStepRel (q, k) (p, n) ∨ BookStepRel (p, n) (q, k))}
    have heq : {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ Sᶜ}ᶜ = S₁ ∪ S₂ := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, S, Set.mem_preimage, Set.mem_image,
        bookInftyQuotient_eq_iff, Set.mem_union, S₁, S₂]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hyF, hrel⟩
        cases y with
        | infty => exact hrel.elim
        | sheet q k =>
          rcases bookSetoid_rel_iff.mp hrel with h_eq | hqp | hpq
          · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩; exact Or.inl hyF
          · exact Or.inr ⟨q, k, hyF, Or.inl hqp⟩
          · exact Or.inr ⟨q, k, hyF, Or.inr hpq⟩
      · rintro (hpF | ⟨q, k, hqkF, hqp | hpq⟩)
        exacts [⟨PreBookInfty.sheet p n, hpF, bookSetoid.refl (p, n)⟩,
          ⟨PreBookInfty.sheet q k, hqkF, bookSetoid_rel_iff.mpr (Or.inr (Or.inl hqp))⟩,
          ⟨PreBookInfty.sheet q k, hqkF, bookSetoid_rel_iff.mpr (Or.inr (Or.inr hpq))⟩]
    rw [heq]
    refine (isOpen_compl_iff.mp ((isOpen_preBookInfty_iff.mp hF.isOpen_compl).1 n)).union
      (isClosed_of_subset_niemytzkyAxis fun p hp ↦ ?_)
    rcases hp with ⟨q, k, _, hqp | hpq⟩
    · have hq_eq : p = q := (Prod.ext_iff.mp (bookStepRel_eq_mk_succ hqp)).1
      exact hq_eq ▸ bookStepRel_fst_mem_niemytzkyAxis hqp
    · exact bookStepRel_fst_mem_niemytzkyAxis hpq
  · rcases (isOpen_preBookInfty_iff.mp hF.isOpen_compl).2
      (fun hinfF ↦ hinf_not_S ⟨PreBookInfty.infty, hinfF, rfl⟩) with ⟨m, hm_sub⟩
    refine ⟨m + 1, fun x hx hxS ↦ ?_⟩
    rcases mem_preBookInftyBasicNhds.mp hx with rfl | ⟨p, n, hn_ge, rfl⟩
    · exact hinf_not_S hxS
    · rcases hxS with ⟨y, hyF, hyx⟩
      rw [bookInftyQuotient_eq_iff] at hyx
      cases y with
      | infty => exact hyx.elim
      | sheet q k =>
        have hk_ge : m ≤ k := by
          rcases bookSetoid_rel_iff.mp hyx with h_eq | hqp | hpq
          · have : k = n := (Prod.ext_iff.mp h_eq).2; omega
          · have : n = k + 1 := (Prod.ext_iff.mp (bookStepRel_eq_mk_succ hqp)).2; omega
          · have : k = n + 1 := (Prod.ext_iff.mp (bookStepRel_eq_mk_succ hpq)).2; omega
        exact hm_sub (sheet_mem_preBookInftyBasicNhds_iff.mpr hk_ge) hyF

private lemma finite_preimage_singleton_bookInftyQuotient (z : BookInfty) :
    (bookInftyQuotient ⁻¹' {z}).Finite := by
  rcases surjective_bookInftyQuotient z with ⟨x, rfl⟩
  cases x with
  | infty =>
    refine (Set.finite_singleton PreBookInfty.infty).subset fun y hy ↦ ?_
    change bookInftyQuotient y = bookInftyPt at hy
    exact Set.mem_singleton_iff.mpr (bookInftyQuotient_eq_bookInftyPt_iff.mp hy)
  | sheet p n =>
    refine ((finite_preimage_singleton_bookQuotient (bookQuotient (p, n))).image
      (fun q ↦ PreBookInfty.sheet q.1 q.2)).subset fun y hy ↦ ?_
    change bookInftyQuotient y = bookInftyQuotient (PreBookInfty.sheet p n) at hy
    rw [bookInftyQuotient_eq_iff] at hy
    cases y with
    | infty => exact hy.elim
    | sheet q k => exact ⟨(q, k), bookQuotient_eq_iff.mpr hy, rfl⟩

/-- `BookInfty` is a $T_1$-space. -/
instance instT1SpaceBookInfty : T1Space BookInfty where
  t1 z := by
    rcases surjective_bookInftyQuotient z with ⟨x, rfl⟩
    rw [← Set.image_singleton]; apply isClosedMap_bookInftyQuotient
    cases x with
    | sheet p n =>
      have heq : ({PreBookInfty.sheet p n} : Set PreBookInfty) =
          (fun q : NiemytzkyPlane ↦ PreBookInfty.sheet q n) '' {p} := by simp
      rw [heq]; exact isClosed_image_preBookInfty_sheet isClosed_singleton n
    | infty => exact isClosed_singleton_preBookInfty_infty
/-- `BookInfty` is first-countable. -/
instance instFirstCountableTopologyBookInfty : FirstCountableTopology BookInfty :=
  firstCountableTopology_of_isQuotientMap_isClosedMap_finite_fibers
    isQuotientMap_bookInftyQuotient isClosedMap_bookInftyQuotient
    finite_preimage_singleton_bookInftyQuotient
/-- `BookInfty` is a regular topological space. -/
instance instRegularSpaceBookInfty : RegularSpace BookInfty :=
  regularSpace_of_isQuotientMap_isClosedMap_finite_fibers
    isQuotientMap_bookInftyQuotient isClosedMap_bookInftyQuotient
    finite_preimage_singleton_bookInftyQuotient
/-- `BookInfty` is a $T_3$-space (regular and $T_1$). -/
instance instT3SpaceBookInfty : T3Space BookInfty := inferInstance

/-- Image of the initial rational seam $Q_0 \subseteq B$ inside $B \cup \{\infty\}$. -/
def bookInftyFirstRationalSeam : Set BookInfty := bookToBookInfty '' bookRationalSeam 0
/-- Explicit equational unfolding of `bookInftyFirstRationalSeam`. -/
lemma bookInftyFirstRationalSeam_def :
    bookInftyFirstRationalSeam = bookToBookInfty '' bookRationalSeam 0 := rfl

/-- `bookInftyFirstRationalSeam` is closed in `BookInfty`. -/
theorem isClosed_bookInftyFirstRationalSeam : IsClosed bookInftyFirstRationalSeam := by
  have heq : bookInftyFirstRationalSeam =
      bookInftyQuotient '' ((fun p : NiemytzkyPlane ↦ PreBookInfty.sheet p 0) '' rationalAxis) := by
    ext z; simp only [bookInftyFirstRationalSeam_def, bookRationalSeam_def, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨p, k⟩, ⟨hp, hk⟩, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hk; subst hk; exact ⟨PreBookInfty.sheet p 0, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨bookQuotient (p, 0), ⟨(p, 0), ⟨hp, rfl⟩, rfl⟩, rfl⟩
  rw [heq]
  exact isClosedMap_bookInftyQuotient _ (isClosed_image_preBookInfty_sheet isClosed_rationalAxis 0)

/-- `bookInftyPt` does not belong to `bookInftyFirstRationalSeam`. -/
theorem bookInftyPt_notMem_bookInftyFirstRationalSeam :
    bookInftyPt ∉ bookInftyFirstRationalSeam := by
  rintro ⟨b, _, hb⟩
  have hmem : bookInftyPt ∈ Set.range bookToBookInfty := ⟨b, hb⟩
  rw [range_bookToBookInfty] at hmem; exact hmem rfl

/-- Every continuous map $f : B \cup \{\infty\} \to [0, 1]$ vanishing on
`bookInftyFirstRationalSeam` necessarily vanishes at `bookInftyPt`. -/
theorem apply_bookInftyPt_eq_zero_of_eqOn_zero {f : BookInfty → unitInterval} (hf : Continuous f)
    (hf0 : ∀ z ∈ bookInftyFirstRationalSeam, f z = 0) :
    f bookInftyPt = 0 := by
  rcases exists_isGδ_dense_book_zero (hf.comp continuous_bookToBookInfty)
    (fun z hz ↦ hf0 (bookToBookInfty z) ⟨z, hz, rfl⟩) with ⟨G, _, hG_dense, _, _, hG_zero⟩
  rcases hG_dense.nonempty with ⟨x₀, hx₀G⟩
  let u : ℕ → PreBookInfty := fun n ↦ PreBookInfty.sheet (niemytzkyBoundaryPt x₀) n
  have hu_lim : Filter.Tendsto (fun n ↦ f (bookInftyQuotient (u n))) Filter.atTop
      (𝓝 (f bookInftyPt)) :=
    (hf.comp continuous_bookInftyQuotient).continuousAt.tendsto.comp
      (tendsto_preBookInfty_sheet_atTop _)
  have hu_zero : Filter.Tendsto (fun n ↦ f (bookInftyQuotient (u n))) Filter.atTop
      (𝓝 (0 : unitInterval)) :=
    tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦
      (hG_zero x₀ hx₀G n hn).symm)
  exact tendsto_nhds_unique hu_lim hu_zero

/-- $B \cup \{\infty\}$ (`BookInfty`) is **not** completely regular: `bookInftyPt` cannot be
separated from the disjoint closed subset `bookInftyFirstRationalSeam` by a continuous real-valued
function. -/
theorem not_completelyRegularSpace_bookInfty : ¬ CompletelyRegularSpace BookInfty := by
  intro hcr
  rcases hcr.completely_regular bookInftyPt bookInftyFirstRationalSeam
      isClosed_bookInftyFirstRationalSeam bookInftyPt_notMem_bookInftyFirstRationalSeam with
    ⟨f, hf_cont, hf_inf, hf_seam⟩
  let g : BookInfty → unitInterval := unitInterval.symm ∘ f
  have hg_inf_zero : g bookInftyPt = 0 :=
    apply_bookInftyPt_eq_zero_of_eqOn_zero (unitInterval.continuous_symm.comp hf_cont)
      fun z hz ↦ by simp [g, hf_seam hz]
  have hg_inf_one : g bookInftyPt = 1 := by simp [g, hf_inf]
  exact one_ne_zero (hg_inf_one.symm.trans hg_inf_zero)

/-- $B \cup \{\infty\}$ (`BookInfty`) is a regular topological space that is **not** completely
regular. -/
theorem regularSpace_and_not_completelyRegularSpace_bookInfty :
    RegularSpace BookInfty ∧ ¬ CompletelyRegularSpace BookInfty :=
  ⟨inferInstance, not_completelyRegularSpace_bookInfty⟩

/-! ### 4. Open sets are $F_\sigma$, closed sets are $G_\delta$, and zero-set classification of
singletons in $B \cup \{\infty\}$ -/

/-- Every open subset of `BookInfty` is an $F_\sigma$-set. -/
theorem isFSigma_of_isOpen_bookInfty {O : Set BookInfty} (hO : IsOpen O) : IsFσ O := by
  classical
  let W : Set PreBookInfty := bookInftyQuotient ⁻¹' O
  have hW_open : IsOpen W := hO.preimage continuous_bookInftyQuotient
  let W_inf : Set PreBookInfty := if PreBookInfty.infty ∈ W then {PreBookInfty.infty} else ∅
  have hW_inf_closed : IsClosed W_inf := by
    dsimp [W_inf]; split_ifs; exacts [isClosed_singleton_preBookInfty_infty, isClosed_empty]
  have hW_sheet_fsigma : ∀ n : ℕ,
      IsFσ ((fun p : NiemytzkyPlane ↦ PreBookInfty.sheet p n) ''
        {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ W}) := fun n ↦ by
    rcases isFσ_iff_eq_iUnion_nat.mp
      (isFSigma_of_isOpen_niemytzkyPlane ((isOpen_preBookInfty_iff.mp hW_open).1 n)) with
      ⟨C, hC_closed, hC_eq⟩
    rw [hC_eq, Set.image_iUnion]
    exact IsFσ.iUnion fun k ↦
      IsFσ.of_isClosed (isClosed_image_preBookInfty_sheet (hC_closed k) n)
  let fam : Option ℕ → Set PreBookInfty := fun
    | none => W_inf
    | some n => (fun p : NiemytzkyPlane ↦ PreBookInfty.sheet p n) ''
        {p : NiemytzkyPlane | PreBookInfty.sheet p n ∈ W}
  have hW_decomp : W = ⋃ i : Option ℕ, fam i := by
    ext x; cases x with
    | sheet p n =>
      have hnot : PreBookInfty.sheet p n ∉ W_inf := by dsimp [W_inf]; split_ifs <;> simp
      simp only [Set.mem_iUnion, Option.exists, fam, hnot, false_or, Set.mem_image,
        PreBookInfty.sheet.injEq, Set.mem_ofPred_eq]
      exact ⟨fun hpW ↦ ⟨n, p, hpW, rfl, rfl⟩, fun ⟨_, _, hqW, hqp, hmn⟩ ↦ hqp ▸ hmn ▸ hqW⟩
    | infty =>
      dsimp [fam, W_inf]; split_ifs with hmem <;> simp [Option.exists, hmem]
  have hW_fsigma : IsFσ W := by
    rw [hW_decomp]
    exact IsFσ.iUnion fun
      | none => IsFσ.of_isClosed hW_inf_closed
      | some n => hW_sheet_fsigma n
  rcases isFσ_iff_eq_iUnion_nat.mp hW_fsigma with ⟨F, hF_closed, hW_eq⟩
  refine isFσ_iff_eq_iUnion_nat.mpr
    ⟨fun k ↦ bookInftyQuotient '' F k, fun k ↦ isClosedMap_bookInftyQuotient _ (hF_closed k), ?_⟩
  rw [← Set.image_iUnion, ← hW_eq]
  exact (Set.image_preimage_eq O surjective_bookInftyQuotient).symm

/-- Every closed subset of `BookInfty` is a $G_\delta$-set. -/
theorem isGδ_of_isClosed_bookInfty {F : Set BookInfty} (hF : IsClosed F) : IsGδ F :=
  isFσ_compl_iff.mp (isFSigma_of_isOpen_bookInfty hF.isOpen_compl)
/-- In particular, the singleton `{bookInftyPt}` is a $G_\delta$-subset of `BookInfty`. -/
theorem isGδ_singleton_bookInftyPt : IsGδ ({bookInftyPt} : Set BookInfty) :=
  isGδ_of_isClosed_bookInfty isClosed_singleton

/-- Every open subset of `Book` is an $F_\sigma$-set. -/
theorem isFSigma_of_isOpen_book {O : Set Book} (hO : IsOpen O) : IsFσ O := by
  rcases isFσ_iff_eq_iUnion_nat.mp
    (isFSigma_of_isOpen_bookInfty (isOpenEmbedding_bookToBookInfty.isOpenMap O hO)) with
    ⟨F, hF_closed, hF_eq⟩
  refine isFσ_iff_eq_iUnion_nat.mpr
    ⟨fun k ↦ bookToBookInfty ⁻¹' F k,
      fun k ↦ (hF_closed k).preimage continuous_bookToBookInfty, ?_⟩
  rw [← Set.preimage_iUnion, ← hF_eq, Set.preimage_image_eq O bookToBookInfty_injective]
/-- Every closed subset of `Book` is a $G_\delta$-set. -/
theorem isGδ_of_isClosed_book {F : Set Book} (hF : IsClosed F) : IsGδ F :=
  isFσ_compl_iff.mp (isFSigma_of_isOpen_book hF.isOpen_compl)

/-- Although `{bookInftyPt}` is a $G_\delta$-set in `BookInfty`, it is **not** a zero-set of any
continuous real-valued function on `BookInfty`. -/
theorem singleton_bookInftyPt_notMem_zeroSets :
    ({bookInftyPt} : Set BookInfty) ∉ TopologicalSpace.zeroSets BookInfty := by
  intro hmem
  rcases TopologicalSpace.mem_zeroSets_iff.mp hmem with ⟨g, hg_zero⟩
  let f₀ : BookInfty → unitInterval := fun z ↦
    ⟨min 1 |g z|, ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩⟩
  have hf₀_cont : Continuous f₀ := (continuous_const.min g.continuous.abs).subtype_mk _
  have hf₀_infty : (f₀ bookInftyPt : ℝ) = 0 := by
    have hg0 : g bookInftyPt = 0 :=
      ContinuousMap.mem_zeroSet_iff.mp (hg_zero ▸ Set.mem_singleton bookInftyPt)
    simp [f₀, hg0]
  let ψ : NiemytzkyPlane → unitInterval :=
    fun q ↦ f₀ (bookInftyQuotient (PreBookInfty.sheet q 0))
  have hψ_cont : Continuous ψ :=
    hf₀_cont.comp (continuous_bookInftyQuotient.comp
      (isOpenEmbedding_preBookInfty_sheet.continuous.comp (continuous_id.prodMk continuous_const)))
  have hψ_pos : ∀ a : ℝ, 0 < (ψ (niemytzkyBoundaryPt a) : ℝ) := fun a ↦ by
    have hne : bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt a) 0) ≠ bookInftyPt := by
      simp
    have hg_ne : g (bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt a) 0)) ≠ 0 :=
      fun h0 ↦ hne (Set.mem_singleton_iff.mp (hg_zero ▸ ContinuousMap.mem_zeroSet_iff.mpr h0))
    exact lt_min zero_lt_one (abs_pos.mpr hg_ne)
  let A : ℕ × ℕ → Set ℝ := fun ⟨k, m⟩ ↦
    {a : ℝ | ((2 : ℝ) ^ k)⁻¹ ≤ (ψ (niemytzkyBoundaryPt a) : ℝ) ∧
      ∀ q ∈ openTangentDisc a m, (ψ (niemytzkyBoundaryPt a) : ℝ) / 2 < (ψ q : ℝ)}
  have hcover : (Set.univ : Set ℝ) ⊆ ⋃ p : ℕ × ℕ, closure (A p) := by
    intro a _
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < (ψ (niemytzkyBoundaryPt a) : ℝ) :=
      exists_pow_lt_of_lt_one (hψ_pos a) (by norm_num)
    have hk' : ((2 : ℝ) ^ k)⁻¹ ≤ (ψ (niemytzkyBoundaryPt a) : ℝ) :=
      (by simpa [one_div, inv_pow] using hk : ((2 : ℝ) ^ k)⁻¹ < _).le
    let W : Set NiemytzkyPlane :=
      {q : NiemytzkyPlane | (ψ (niemytzkyBoundaryPt a) : ℝ) / 2 < (ψ q : ℝ)}
    have hW_open : IsOpen W := isOpen_lt continuous_const (continuous_subtype_val.comp hψ_cont)
    have haW : niemytzkyBoundaryPt a ∈ W := by
      change (ψ (niemytzkyBoundaryPt a) : ℝ) / 2 < (ψ (niemytzkyBoundaryPt a) : ℝ)
      linarith [hψ_pos a]
    rcases (hasBasis_nhds_axisBasicNhds a).mem_iff.mp (hW_open.mem_nhds haW) with ⟨m, _, hmW⟩
    exact Set.mem_iUnion.mpr
      ⟨(k, m), subset_closure ⟨hk', fun q hq ↦ hmW (mem_axisBasicNhds.mpr (Or.inl hq))⟩⟩
  have hd_int : Dense (⋃ p : ℕ × ℕ, interior (closure (A p))) :=
    dense_iUnion_interior_of_closed (fun _ ↦ isClosed_closure)
      (Set.Subset.antisymm (Set.subset_univ _) hcover)
  rcases hd_int.nonempty with ⟨w₀, hw₀⟩
  rcases Set.mem_iUnion.mp hw₀ with ⟨⟨k, m⟩, hw₀_int⟩
  rcases isOpen_interior.exists_Ioo_subset ⟨w₀, hw₀_int⟩ with ⟨a, b, hab, hIoo_int⟩
  have hIoo_cl : Set.Ioo a b ⊆ closure (A (k, m)) := hIoo_int.trans interior_subset
  let D : Set ℝ := A (k, m) ∩ Set.Ioo a b
  have hD_cl : Set.Ioo a b ⊆ closure D := fun x hx ↦
    mem_closure_iff.mpr fun V hV hxV ↦
      let ⟨z, hzVI, hzA⟩ := mem_closure_iff.mp (hIoo_cl hx) (V ∩ Set.Ioo a b)
        (hV.inter isOpen_Ioo) ⟨hxV, hx⟩
      ⟨z, hzVI.1, hzA, hzVI.2⟩
  have hdisc_eq : (⋃ d ∈ D, openTangentDisc d m) = ⋃ x ∈ Set.Ioo a b, openTangentDisc x m :=
    iUnion_openTangentDisc_eq_of_subset_closure Set.inter_subset_right hD_cl m
  have hψ_lb : ∀ x ∈ Set.Ioo a b, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ (ψ (niemytzkyBoundaryPt x) : ℝ) := by
    intro x hx
    have hdisc_lb : openTangentDisc x m ⊆
        {q : NiemytzkyPlane | ((2 : ℝ) ^ (k + 1))⁻¹ ≤ (ψ q : ℝ)} := by
      intro q hq
      have hq_u : q ∈ ⋃ y ∈ Set.Ioo a b, openTangentDisc y m := Set.mem_biUnion hx hq
      rw [← hdisc_eq] at hq_u
      rcases Set.mem_iUnion₂.mp hq_u with ⟨d, ⟨hdA, _⟩, hqd⟩
      have hpow_eq : ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ / 2 := by rw [pow_succ, mul_inv]; ring
      change ((2 : ℝ) ^ (k + 1))⁻¹ ≤ (ψ q : ℝ); linarith [hdA.1, hdA.2 q hqd]
    exact closure_minimal hdisc_lb
      (isClosed_le continuous_const (continuous_subtype_val.comp hψ_cont))
      (niemytzkyBoundaryPt_mem_closure_openTangentDisc x m)
  let h : Book → unitInterval := fun z ↦
    ⟨max 0 (1 - (2 : ℝ) ^ (k + 1) * (f₀ (bookToBookInfty z) : ℝ)),
      ⟨le_max_left _ _, max_le zero_le_one (by
        have hnonneg : 0 ≤ (2 : ℝ) ^ (k + 1) * (f₀ (bookToBookInfty z) : ℝ) :=
          mul_nonneg (by positivity) (unitInterval.nonneg _)
        linarith)⟩⟩
  have hh_cont : Continuous h :=
    (continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp (hf₀_cont.comp continuous_bookToBookInfty))))).subtype_mk _
  have hh0 : ∀ x ∈ Set.Ioo a b, h (bookQuotient (niemytzkyBoundaryPt x, 0)) = 0 := by
    intro x hx; apply Subtype.ext
    change max (0 : ℝ) (1 - (2 : ℝ) ^ (k + 1) * (ψ (niemytzkyBoundaryPt x) : ℝ)) = 0
    refine max_eq_left ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hmul : 1 ≤ (2 : ℝ) ^ (k + 1) * (ψ (niemytzkyBoundaryPt x) : ℝ) := calc
      (1 : ℝ) = (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1))⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ (2 : ℝ) ^ (k + 1) * (ψ (niemytzkyBoundaryPt x) : ℝ) :=
        mul_le_mul_of_nonneg_left (hψ_lb x hx) hpos.le
    linarith
  rcases exists_isGδ_dense_book_zero_on_Ioo hab hh_cont hh0 with
    ⟨G, _, _, hIoo_cl_G, _, hG_zero⟩
  have hG_ne : G.Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, closure_empty, Set.subset_empty_iff] at hIoo_cl_G
    exact (Set.nonempty_Ioo.mpr hab).ne_empty hIoo_cl_G
  rcases hG_ne with ⟨x₀, hx₀G⟩
  have hseq_lb : ∀ n : ℕ,
      ((2 : ℝ) ^ (k + 1))⁻¹ ≤
        (f₀ (bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt x₀) n)) : ℝ) := by
    intro n
    have hh_n : max (0 : ℝ) (1 - (2 : ℝ) ^ (k + 1) *
        (f₀ (bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt x₀) n)) : ℝ)) = 0 :=
      congrArg Subtype.val (hG_zero x₀ hx₀G n)
    have hmax_le : 1 - (2 : ℝ) ^ (k + 1) *
        (f₀ (bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt x₀) n)) : ℝ) ≤ 0 :=
      hh_n ▸ le_max_right _ _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [inv_le_iff_one_le_mul₀' hpos]; linarith
  have hseq_lim : Filter.Tendsto
      (fun n : ℕ ↦ (f₀ (bookInftyQuotient (PreBookInfty.sheet (niemytzkyBoundaryPt x₀) n)) : ℝ))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    rw [← hf₀_infty]
    exact ((continuous_subtype_val.comp hf₀_cont).comp
      continuous_bookInftyQuotient).continuousAt.tendsto.comp (tendsto_preBookInfty_sheet_atTop _)
  have hle_zero : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 0 := ge_of_tendsto' hseq_lim hseq_lb
  have hpos_inv : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  linarith

/-- Every singleton `{z}` in `BookInfty` distinct from `bookInftyPt` **is** a zero-set of a
continuous real-valued function on `BookInfty`. -/
theorem singleton_mem_zeroSets_of_ne_bookInftyPt (z : BookInfty) (hz : z ≠ bookInftyPt) :
    ({z} : Set BookInfty) ∈ TopologicalSpace.zeroSets BookInfty := by
  have hz_mem : z ∈ ({bookInftyPt} : Set BookInfty)ᶜ := hz
  rw [← range_bookToBookInfty] at hz_mem
  rcases hz_mem with ⟨b, rfl⟩
  rcases exists_book_bump b isOpen_univ (Set.mem_univ b) with ⟨f, M, hf_zero, _, hf_tail⟩
  let Φ : PreBookInfty → unitInterval := fun
    | PreBookInfty.sheet p n => f (bookQuotient (p, n))
    | PreBookInfty.infty => 1
  have hΦ_cont : Continuous Φ := by
    rw [continuous_def]; intro W hW; rw [isOpen_preBookInfty_iff]
    refine ⟨fun n ↦ hW.preimage
      (f.continuous.comp (continuous_bookQuotient.comp (continuous_id.prodMk continuous_const))),
      fun hinfW ↦ ⟨M, fun x hx ↦ ?_⟩⟩
    rcases mem_preBookInftyBasicNhds.mp hx with rfl | ⟨p, n, hn_ge, rfl⟩
    · exact hinfW
    · change f (bookQuotient (p, n)) ∈ W; rw [hf_tail p n hn_ge]; exact hinfW
  have hΦ_rel : ∀ x y : PreBookInfty, preBookInftySetoid.r x y → Φ x = Φ y := by
    rintro (⟨p₁, n₁⟩ | _) (⟨p₂, n₂⟩ | _) hrel
    exacts [congrArg f (bookQuotient_eq_iff.mpr hrel), hrel.elim, hrel.elim, rfl]
  let Φ_quot : BookInfty → unitInterval := Quotient.lift Φ hΦ_rel
  have hΦ_quot_cont : Continuous Φ_quot :=
    isQuotientMap_bookInftyQuotient.continuous_iff.mpr hΦ_cont
  let F : C(BookInfty, ℝ) := ⟨fun w ↦ (Φ_quot w : ℝ), continuous_subtype_val.comp hΦ_quot_cont⟩
  refine TopologicalSpace.mem_zeroSets_iff.mpr ⟨F, ?_⟩
  ext w; rw [ContinuousMap.mem_zeroSet_iff, Set.mem_singleton_iff]
  rcases surjective_bookInftyQuotient w with ⟨x, rfl⟩
  cases x with
  | sheet p n =>
    have h0 : ((f (bookQuotient (p, n)) : ℝ) = 0) ↔ f (bookQuotient (p, n)) = 0 :=
      (Subtype.ext_iff (a1 := f (bookQuotient (p, n))) (a2 := 0)).symm
    change (f (bookQuotient (p, n)) : ℝ) = 0 ↔
      bookInftyQuotient (PreBookInfty.sheet p n) = bookToBookInfty b
    rw [h0, hf_zero, ← bookToBookInfty_bookQuotient (p, n), bookToBookInfty_injective.eq_iff]
  | infty =>
    change (1 : ℝ) = 0 ↔ bookInftyPt = bookToBookInfty b
    exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ (hz h.symm).elim⟩

/-- A singleton `{z}` in `BookInfty` is a zero-set of a continuous real-valued function if and
only if `z ≠ bookInftyPt`. -/
theorem singleton_mem_zeroSets_bookInfty_iff (z : BookInfty) :
    ({z} : Set BookInfty) ∈ TopologicalSpace.zeroSets BookInfty ↔ z ≠ bookInftyPt :=
  ⟨fun hmem heq ↦ singleton_bookInftyPt_notMem_zeroSets (heq ▸ hmem),
    singleton_mem_zeroSets_of_ne_bookInftyPt z⟩

end Papers.arxiv_2508_13325
