module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "An Infinite Library",
   arXiv:2508.13325, https://arxiv.org/abs/2508.13325v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Separation.PSpace
public import Papers.arxiv_2508_13325.Niemytzki

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Irrational

/-!
# Jones's Book and Sheet Zero-Propagation

This module formalizes the first part of Section 2 of Klaas Pieter Hart, *An Infinite Library*
(`arXiv:2508.13325v1`), under standard Lean axioms. (The one-point extension $B \cup \{\infty\}$ is
formalized in `Papers.arxiv_2508_13325.BookInfty`.)

Starting from `TopologicalSpace.NiemytzkyPlane × ℕ` (with discrete `ℕ`), we apply F. B. Jones's
alternating sewing construction along the rational and irrational boundary sets $Q$ (`rationalAxis`)
and $P$ (`irrationalAxis`):

- **Jones's Book $B$ (`Book`)**: for even $n \in \mathbb{N}$ we identify $((q, 0), n)$ with
  $((q, 0), n + 1)$ along $q \in \mathbb{Q}$, and for odd $n \in \mathbb{N}$ we identify
  $((p, 0), n)$ with $((p, 0), n + 1)$ along irrational $p \in \mathbb{R} \setminus \mathbb{Q}$.
  Since $P$ and $Q$ are disjoint, every equivalence class has size at most $2$. The quotient map
  $\pi : N \times \mathbb{N} \to B$ is closed, $B$ is first-countable and Tychonoff
  ($T_{3\frac{1}{2}}$), and every singleton $\{b\} \subseteq B$ is a real zero-set.
- **Boundary zero-propagation along the sheets**: any continuous map $f : B \to [0, 1]$ vanishing on
  $Q_0$ satisfies $\inf \{F(q, 0, n) \mid q \in I \cap \mathbb{Q}\} = 0$ for even $n$ and vanishes
  on a dense $G_\delta$-set of irrationals for odd $n$ and $n + 1$, yielding a single dense
  $G_\delta$-subset $G \subseteq \mathbb{R} \setminus \mathbb{Q}$ along which $F(x, 0, n) = 0$ for
  all $n \ge 1$ (together with a localized open-interval version on $(a, b)$).

## Main declarations

- `BookStepRel`, `bookSetoid`, `bookSetoid_rel_iff`, `Book`, `bookQuotient`, `bookRationalSeam`,
  `bookIrrationalSeam`, `isClosedMap_bookQuotient`, `instFirstCountableTopologyBook`,
  `exists_book_bump`, `instCompletelyRegularSpaceBook`, `instT35SpaceBook`,
  `singleton_mem_zeroSets_book`.
- `book_even_inf_zero_and_odd_gdelta`, `exists_isGδ_dense_book_zero`,
  `exists_isGδ_dense_book_zero_on_Ioo`: inductive zero-propagation along the sheets of $B$.

## Source correspondence

- `library.tex`, lines 244–266: `Book`, `bookQuotient`,
  `bookRationalSeam`, `bookIrrationalSeam`, `isClosedMap_bookQuotient`, `instT35SpaceBook`,
  `singleton_mem_zeroSets_book`.
- `library.tex`, lines 268–283:
  `book_even_inf_zero_and_odd_gdelta`, `exists_isGδ_dense_book_zero`,
  `exists_isGδ_dense_book_zero_on_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13325

open Filter Set TopologicalSpace Topology

/-! ### 1. General closed-quotient helpers for finite fibers and discrete sheet products -/

private lemma continuous_prod_nat_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X × ℕ → Y} :
    Continuous g ↔ ∀ n : ℕ, Continuous (fun x : X ↦ g (x, n)) := by
  refine ⟨fun hg n ↦ hg.comp (continuous_id.prodMk continuous_const), fun h ↦ ?_⟩
  rw [continuous_def]; intro U hU
  have heq : g ⁻¹' U = ⋃ n : ℕ, {x : X | g (x, n) ∈ U} ×ˢ ({n} : Set ℕ) := by ext ⟨x, n⟩; simp
  rw [heq]; exact isOpen_iUnion fun n ↦ ((h n).isOpen_preimage U hU).prod (isOpen_discrete {n})

private lemma isOpen_prod_nat_iff {X : Type*} [TopologicalSpace X] {W : Set (X × ℕ)} :
    IsOpen W ↔ ∀ n : ℕ, IsOpen {x : X | (x, n) ∈ W} := by
  refine ⟨fun hW n ↦ hW.preimage (continuous_id.prodMk continuous_const), fun h ↦ ?_⟩
  have heq : W = ⋃ n : ℕ, {x : X | (x, n) ∈ W} ×ˢ ({n} : Set ℕ) := by ext ⟨x, n⟩; simp
  rw [heq]; exact isOpen_iUnion fun n ↦ (h n).prod (isOpen_discrete {n})

private lemma isClosed_prod_nat_iff {X : Type*} [TopologicalSpace X] {F : Set (X × ℕ)} :
    IsClosed F ↔ ∀ n : ℕ, IsClosed {x : X | (x, n) ∈ F} := by
  rw [← isOpen_compl_iff, isOpen_prod_nat_iff]
  exact forall_congr' fun n ↦ isOpen_compl_iff (s := {x : X | (x, n) ∈ F})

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

/-! ### 2. Jones's Book $B$ (`Book`), seams, closed quotient map, and Tychonoff zero-sets -/

/-- Elementary sewing relation on `TopologicalSpace.NiemytzkyPlane × ℕ`: identifies $((q, 0), n)$
with $((q, 0), n + 1)$ for even $n$ and $q \in \mathbb{Q}$, and identifies $((p, 0), n)$ with
$((p, 0), n + 1)$ for odd $n$ and irrational $p$. -/
def BookStepRel (a b : NiemytzkyPlane × ℕ) : Prop :=
  (Even a.2 ∧ b.2 = a.2 + 1 ∧ a.1 ∈ rationalAxis ∧ b.1 = a.1) ∨
    (Odd a.2 ∧ b.2 = a.2 + 1 ∧ a.1 ∈ irrationalAxis ∧ b.1 = a.1)
/-- Explicit equational unfolding of `BookStepRel`. -/
lemma bookStepRel_def (a b : NiemytzkyPlane × ℕ) :
    BookStepRel a b =
      ((Even a.2 ∧ b.2 = a.2 + 1 ∧ a.1 ∈ rationalAxis ∧ b.1 = a.1) ∨
        (Odd a.2 ∧ b.2 = a.2 + 1 ∧ a.1 ∈ irrationalAxis ∧ b.1 = a.1)) := rfl
/-- Logical equivalence characterization of `BookStepRel`. -/
@[grind =]
lemma bookStepRel_iff {a b : NiemytzkyPlane × ℕ} :
    BookStepRel a b ↔
      (Even a.2 ∧ b.2 = a.2 + 1 ∧ a.1 ∈ rationalAxis ∧ b.1 = a.1) ∨
        (Odd a.2 ∧ b.2 = a.2 + 1 ∧ a.1 ∈ irrationalAxis ∧ b.1 = a.1) := Iff.rfl

private lemma BookStepRel.eq_mk_succ {a b : NiemytzkyPlane × ℕ} (h : BookStepRel a b) :
    b = (a.1, a.2 + 1) := by
  rcases h with ⟨_, hb2, _, hb1⟩ | ⟨_, hb2, _, hb1⟩ <;> exact Prod.ext hb1 hb2

private lemma BookStepRel.fst_mem_niemytzkyAxis {a b : NiemytzkyPlane × ℕ} (h : BookStepRel a b) :
    a.1 ∈ niemytzkyAxis := by
  rcases h with ⟨_, _, hrat, _⟩ | ⟨_, _, hirr, _⟩
  · rcases mem_rationalAxis.mp hrat with ⟨q, hq⟩; rw [hq]; simp
  · rcases mem_irrationalAxis.mp hirr with ⟨x, _, hx⟩; rw [hx]; simp

private lemma BookStepRel.right_unique {a b c : NiemytzkyPlane × ℕ}
    (hab : BookStepRel a b) (hac : BookStepRel a c) : b = c := by
  rw [hab.eq_mk_succ, hac.eq_mk_succ]

private lemma BookStepRel.left_unique {a b c : NiemytzkyPlane × ℕ}
    (hac : BookStepRel a c) (hbc : BookStepRel b c) : a = b := by
  have hc₂ := hbc.eq_mk_succ; rw [hac.eq_mk_succ, Prod.mk.injEq] at hc₂
  exact Prod.ext hc₂.1 (Nat.add_right_cancel hc₂.2)

private lemma BookStepRel.not_trans {a b c : NiemytzkyPlane × ℕ}
    (hab : BookStepRel a b) (hbc : BookStepRel b c) : False := by
  rcases hab with ⟨ha_even, hb2, ha_rat, hb1⟩ | ⟨ha_odd, hb2, ha_irr, hb1⟩
  · rcases hbc with ⟨hb_even, _, _, _⟩ | ⟨_, _, hb_irr, _⟩
    · exact (Nat.not_even_iff_odd.mpr (hb2 ▸ ha_even.add_one)) hb_even
    · exact Set.disjoint_left.mp disjoint_irrationalAxis_rationalAxis (hb1 ▸ hb_irr) ha_rat
  · rcases hbc with ⟨_, _, hb_rat, _⟩ | ⟨hb_odd, _, _, _⟩
    · exact Set.disjoint_left.mp disjoint_irrationalAxis_rationalAxis ha_irr (hb1 ▸ hb_rat)
    · exact (Nat.not_even_iff_odd.mpr hb_odd) (hb2 ▸ ha_odd.add_one)

/-- Equivalence relation on `TopologicalSpace.NiemytzkyPlane × ℕ` generated by `BookStepRel`. -/
def bookSetoid : Setoid (NiemytzkyPlane × ℕ) := Relation.EqvGen.setoid BookStepRel
/-- Explicit equational unfolding of `bookSetoid`. -/
lemma bookSetoid_def : bookSetoid = Relation.EqvGen.setoid BookStepRel := rfl

/-- Exact three-case characterization of `bookSetoid`: because `rationalAxis` and `irrationalAxis`
are disjoint, no point participates in both an even-sheet identification and an odd-sheet
identification, so every equivalence class has cardinality at most $2$. -/
@[grind =]
theorem bookSetoid_rel_iff {a b : NiemytzkyPlane × ℕ} :
    bookSetoid.r a b ↔ a = b ∨ BookStepRel a b ∨ BookStepRel b a := by
  let R : NiemytzkyPlane × ℕ → NiemytzkyPlane × ℕ → Prop :=
    fun x y ↦ x = y ∨ BookStepRel x y ∨ BookStepRel y x
  have hR_equiv : Equivalence R := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · rintro _ _ (rfl | hxy | hyx)
      exacts [Or.inl rfl, Or.inr (Or.inr hxy), Or.inr (Or.inl hyx)]
    · rintro _ _ _ (rfl | hxy | hyx) (rfl | hyz | hzy)
      exacts [Or.inl rfl, Or.inr (Or.inl hyz), Or.inr (Or.inr hzy), Or.inr (Or.inl hxy),
        (hxy.not_trans hyz).elim, Or.inl (hxy.left_unique hzy), Or.inr (Or.inr hyx),
        Or.inl (hyx.right_unique hyz), (hzy.not_trans hyx).elim]
  refine ⟨fun hab ↦ ?_, ?_⟩
  · change Relation.EqvGen BookStepRel a b at hab
    induction hab with
    | rel _ _ h => exact Or.inr (Or.inl h)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact hR_equiv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact hR_equiv.trans ih₁ ih₂
  · rintro (rfl | hab | hba)
    exacts [bookSetoid.refl a, Relation.EqvGen.rel a b hab,
      Relation.EqvGen.symm b a (Relation.EqvGen.rel b a hba)]

private lemma fst_eq_of_bookSetoid_rel {a b : NiemytzkyPlane × ℕ} (h : bookSetoid.r a b) :
    a.1 = b.1 := by
  rcases bookSetoid_rel_iff.mp h with rfl | hab | hba
  exacts [rfl, (Prod.ext_iff.mp hab.eq_mk_succ).1.symm, (Prod.ext_iff.mp hba.eq_mk_succ).1]

private lemma bookSetoid_class_of_step {u v : NiemytzkyPlane × ℕ} (huv : BookStepRel u v) :
    ∃ (x : ℝ) (m : ℕ),
      BookStepRel (niemytzkyBoundaryPt x, m) (niemytzkyBoundaryPt x, m + 1) ∧
        ∀ c : NiemytzkyPlane × ℕ,
          bookSetoid.r u c ↔
            c = (niemytzkyBoundaryPt x, m) ∨ c = (niemytzkyBoundaryPt x, m + 1) := by
  have hu_axis : u.1 ∈ niemytzkyAxis := huv.fst_mem_niemytzkyAxis
  have hu_eq : u = (niemytzkyBoundaryPt u.1.1.1, u.2) :=
    Prod.ext (eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, mem_niemytzkyAxis.mp hu_axis⟩) rfl
  have hv_eq : v = (niemytzkyBoundaryPt u.1.1.1, u.2 + 1) := by
    rw [huv.eq_mk_succ]
    exact Prod.ext (eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, mem_niemytzkyAxis.mp hu_axis⟩) rfl
  refine ⟨u.1.1.1, u.2, by rwa [← hu_eq, ← hv_eq], fun c ↦ ?_⟩
  rw [bookSetoid_rel_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | huc | hcu)
    exacts [Or.inl hu_eq, Or.inr (hv_eq ▸ (huv.right_unique huc).symm), (hcu.not_trans huv).elim]
  · rintro (rfl | rfl)
    exacts [Or.inl hu_eq, Or.inr (Or.inl (hv_eq ▸ huv))]

private lemma bookSetoid_class_cases (a : NiemytzkyPlane × ℕ) :
    (∀ c : NiemytzkyPlane × ℕ, bookSetoid.r a c ↔ c = a) ∨
      ∃ (x : ℝ) (m : ℕ),
        BookStepRel (niemytzkyBoundaryPt x, m) (niemytzkyBoundaryPt x, m + 1) ∧
          ∀ c : NiemytzkyPlane × ℕ,
            bookSetoid.r a c ↔
              c = (niemytzkyBoundaryPt x, m) ∨ c = (niemytzkyBoundaryPt x, m + 1) := by
  classical
  by_cases hex : ∃ b : NiemytzkyPlane × ℕ, b ≠ a ∧ bookSetoid.r a b
  · rcases hex with ⟨b, hba, hab_rel⟩
    rcases bookSetoid_rel_iff.mp hab_rel with rfl | hab | hba_step
    · exact (hba rfl).elim
    · exact Or.inr (bookSetoid_class_of_step hab)
    · rcases bookSetoid_class_of_step hba_step with ⟨x, m, hstep, hpair⟩
      exact Or.inr ⟨x, m, hstep, fun c ↦
        ⟨fun hac ↦ (hpair c).mp (bookSetoid.trans (bookSetoid.symm hab_rel) hac),
          fun hc ↦ bookSetoid.trans hab_rel ((hpair c).mpr hc)⟩⟩
  · push Not at hex
    exact Or.inl fun c ↦
      ⟨fun hac ↦ by by_contra hne; exact hex c hne hac, fun hca ↦ hca ▸ bookSetoid.refl a⟩

/-- Jones's book $B$: the quotient topological space of `TopologicalSpace.NiemytzkyPlane × ℕ` modulo
`bookSetoid`, obtained by sewing successive Niemytzki sheets alternately along $Q$ and $P$. -/
def Book : Type := Quotient bookSetoid
/-- Explicit equational unfolding of `Book`. -/
lemma book_def : Book = Quotient bookSetoid := rfl
/-- Quotient topology on `Book` induced from `TopologicalSpace.NiemytzkyPlane × ℕ`. -/
instance instTopologicalSpaceBook : TopologicalSpace Book := instTopologicalSpaceQuotient

/-- Canonical quotient map $\pi : N \times \mathbb{N} \to B$. -/
def bookQuotient : NiemytzkyPlane × ℕ → Book := Quotient.mk bookSetoid
/-- Explicit equational unfolding of `bookQuotient`. -/
lemma bookQuotient_def : bookQuotient = Quotient.mk bookSetoid := rfl
/-- The quotient projection `bookQuotient` is continuous. -/
theorem continuous_bookQuotient : Continuous bookQuotient := continuous_quotient_mk'
/-- The quotient projection `bookQuotient` is surjective. -/
theorem surjective_bookQuotient : Function.Surjective bookQuotient := Quotient.mk_surjective
/-- The quotient projection `bookQuotient` is a topological quotient map. -/
theorem isQuotientMap_bookQuotient : Topology.IsQuotientMap bookQuotient :=
  isQuotientMap_quotient_mk'
/-- Exact fiber equality criterion for `bookQuotient`. -/
@[grind =]
theorem bookQuotient_eq_iff {a b : NiemytzkyPlane × ℕ} :
    bookQuotient a = bookQuotient b ↔ bookSetoid.r a b := Quotient.eq

/-- On even sheets $n$, `bookQuotient` identifies $((q, 0), n + 1)$ with $((q, 0), n)$ for every
rational $q \in \mathbb{Q}$. -/
theorem bookQuotient_niemytzkyBoundaryPt_rat_succ {n : ℕ} (hn : Even n) (q : ℚ) :
    bookQuotient (niemytzkyBoundaryPt q, n + 1) = bookQuotient (niemytzkyBoundaryPt q, n) := by
  rw [bookQuotient_eq_iff, bookSetoid_rel_iff]
  exact Or.inr (Or.inr (Or.inl ⟨hn, rfl, mem_rationalAxis.mpr ⟨q, rfl⟩, rfl⟩))

/-- On odd sheets $n$, `bookQuotient` identifies $((x, 0), n + 1)$ with $((x, 0), n)$ for every
irrational $x \in \mathbb{R}$. -/
theorem bookQuotient_niemytzkyBoundaryPt_irrational_succ {n : ℕ} (hn : Odd n) {x : ℝ}
    (hx : Irrational x) :
    bookQuotient (niemytzkyBoundaryPt x, n + 1) = bookQuotient (niemytzkyBoundaryPt x, n) := by
  rw [bookQuotient_eq_iff, bookSetoid_rel_iff]
  exact Or.inr (Or.inr (Or.inr ⟨hn, rfl, mem_irrationalAxis.mpr ⟨x, hx, rfl⟩, rfl⟩))

/-- The $n$-th rational boundary subset $Q_n = \pi(Q \times \{n\}) \subseteq B$. -/
def bookRationalSeam (n : ℕ) : Set Book := bookQuotient '' (rationalAxis ×ˢ {n})
/-- Explicit equational unfolding of `bookRationalSeam`. -/
lemma bookRationalSeam_def (n : ℕ) :
    bookRationalSeam n = bookQuotient '' (rationalAxis ×ˢ {n}) := rfl
/-- Membership characterization for `bookRationalSeam n`. -/
@[simp, grind =]
lemma mem_bookRationalSeam {n : ℕ} {z : Book} :
    z ∈ bookRationalSeam n ↔ ∃ q : ℚ, bookQuotient (niemytzkyBoundaryPt q, n) = z := by
  rw [bookRationalSeam_def]
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨(niemytzkyBoundaryPt q, n), ⟨mem_rationalAxis.mpr ⟨q, rfl⟩, rfl⟩, hq⟩⟩
  rintro ⟨⟨p, k⟩, ⟨hp, hk⟩, rfl⟩; rcases mem_rationalAxis.mp hp with ⟨q, rfl⟩
  rw [Set.mem_singleton_iff] at hk; subst hk; exact ⟨q, rfl⟩

/-- When $n$ is even, $Q \times \{n + 1\}$ and $Q \times \{n\}$ project to the same rational seam
$Q_n$ in `Book`. -/
theorem bookRationalSeam_succ_of_even {n : ℕ} (hn : Even n) :
    bookRationalSeam (n + 1) = bookRationalSeam n := by
  ext z; simp only [mem_bookRationalSeam, bookQuotient_niemytzkyBoundaryPt_rat_succ hn]

/-- The $n$-th irrational boundary subset $P_n = \pi(P \times \{n\}) \subseteq B$. -/
def bookIrrationalSeam (n : ℕ) : Set Book := bookQuotient '' (irrationalAxis ×ˢ {n})
/-- Explicit equational unfolding of `bookIrrationalSeam`. -/
lemma bookIrrationalSeam_def (n : ℕ) :
    bookIrrationalSeam n = bookQuotient '' (irrationalAxis ×ˢ {n}) := rfl
/-- Membership characterization for `bookIrrationalSeam n`. -/
@[simp, grind =]
lemma mem_bookIrrationalSeam {n : ℕ} {z : Book} :
    z ∈ bookIrrationalSeam n ↔
      ∃ x : ℝ, Irrational x ∧ bookQuotient (niemytzkyBoundaryPt x, n) = z := by
  rw [bookIrrationalSeam_def]
  refine ⟨?_, fun ⟨x, hx, heq⟩ ↦
    ⟨(niemytzkyBoundaryPt x, n), ⟨mem_irrationalAxis.mpr ⟨x, hx, rfl⟩, rfl⟩, heq⟩⟩
  rintro ⟨⟨p, k⟩, ⟨hp, hk⟩, rfl⟩; rcases mem_irrationalAxis.mp hp with ⟨x, hx, rfl⟩
  rw [Set.mem_singleton_iff] at hk; subst hk; exact ⟨x, hx, rfl⟩

/-- When $n$ is odd, $P \times \{n + 1\}$ and $P \times \{n\}$ project to the same irrational seam
$P_n$ in `Book`. -/
theorem bookIrrationalSeam_succ_of_odd {n : ℕ} (hn : Odd n) :
    bookIrrationalSeam (n + 1) = bookIrrationalSeam n := by
  ext z; simp only [mem_bookIrrationalSeam]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (bookQuotient_niemytzkyBoundaryPt_irrational_succ hn hx) ▸ h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (bookQuotient_niemytzkyBoundaryPt_irrational_succ hn hx).symm ▸ h⟩⟩

/-- `Book` is inhabited by `bookQuotient (niemytzkyBoundaryPt 0, 0)`. -/
instance instInhabitedBook : Inhabited Book := ⟨bookQuotient (niemytzkyBoundaryPt 0, 0)⟩
/-- `Book` is nontrivial: `bookQuotient (niemytzkyBoundaryPt 0, 0)` and
`bookQuotient (niemytzkyBoundaryPt 1, 0)` are distinct. -/
instance instNontrivialBook : Nontrivial Book where
  exists_pair_ne :=
    ⟨bookQuotient (niemytzkyBoundaryPt 0, 0), bookQuotient (niemytzkyBoundaryPt 1, 0), fun heq ↦
      zero_ne_one (niemytzkyBoundaryPt_injective
        (fst_eq_of_bookSetoid_rel (bookQuotient_eq_iff.mp heq)))⟩

/-- The quotient map `bookQuotient : NiemytzkyPlane × ℕ → Book` is a closed map. -/
theorem isClosedMap_bookQuotient : IsClosedMap bookQuotient := by
  intro F hF
  rw [← isQuotientMap_bookQuotient.isClosed_preimage, isClosed_prod_nat_iff]; intro n
  let S₁ : Set NiemytzkyPlane := {p : NiemytzkyPlane | (p, n) ∈ F}
  let S₂ : Set NiemytzkyPlane :=
    {p : NiemytzkyPlane | ∃ q ∈ F, BookStepRel q (p, n) ∨ BookStepRel (p, n) q}
  have h_eq : {p : NiemytzkyPlane | (p, n) ∈ bookQuotient ⁻¹' (bookQuotient '' F)} = S₁ ∪ S₂ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, bookQuotient_eq_iff,
      bookSetoid_rel_iff, Set.mem_union, S₁, S₂]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hqF, rfl | hqp | hpq⟩
      exacts [Or.inl hqF, Or.inr ⟨q, hqF, Or.inl hqp⟩, Or.inr ⟨q, hqF, Or.inr hpq⟩]
    · rintro (hpF | ⟨q, hqF, hqp | hpq⟩)
      exacts [⟨(p, n), hpF, Or.inl rfl⟩, ⟨q, hqF, Or.inr (Or.inl hqp)⟩,
        ⟨q, hqF, Or.inr (Or.inr hpq)⟩]
  rw [h_eq]
  refine ((isClosed_prod_nat_iff.mp hF) n).union (isClosed_of_subset_niemytzkyAxis fun p hp ↦ ?_)
  rcases hp with ⟨q, _, hqp | hpq⟩
  · have hq_eq : p = q.1 := (Prod.ext_iff.mp hqp.eq_mk_succ).1
    exact hq_eq ▸ hqp.fst_mem_niemytzkyAxis
  · exact hpq.fst_mem_niemytzkyAxis

private lemma finite_preimage_singleton_bookQuotient (b : Book) :
    (bookQuotient ⁻¹' {b}).Finite := by
  rcases surjective_bookQuotient b with ⟨a, rfl⟩
  rcases bookSetoid_class_cases a with hsingle | ⟨x, m, _, hpair⟩
  · exact (Set.finite_singleton a).subset fun c hc ↦
      Set.mem_singleton_iff.mpr ((hsingle c).mp (bookQuotient_eq_iff.mp (Eq.symm hc)))
  · refine ((Set.finite_singleton (niemytzkyBoundaryPt x, m)).insert
      (niemytzkyBoundaryPt x, m + 1)).subset fun c hc ↦ ?_
    rcases (hpair c).mp (bookQuotient_eq_iff.mp (Eq.symm hc)) with rfl | rfl
    exacts [Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _]

/-- `Book` is a $T_1$-space. -/
instance instT1SpaceBook : T1Space Book where
  t1 b := by
    rcases surjective_bookQuotient b with ⟨a, rfl⟩
    rw [← Set.image_singleton]; exact isClosedMap_bookQuotient {a} isClosed_singleton
/-- `Book` is first-countable. -/
instance instFirstCountableTopologyBook : FirstCountableTopology Book :=
  firstCountableTopology_of_isQuotientMap_isClosedMap_finite_fibers
    isQuotientMap_bookQuotient isClosedMap_bookQuotient finite_preimage_singleton_bookQuotient

private def descendBookMap (φ : NiemytzkyPlane × ℕ → unitInterval)
    (hcont : ∀ n : ℕ, Continuous (fun q : NiemytzkyPlane ↦ φ (q, n)))
    (hstep : ∀ ⦃c d : NiemytzkyPlane × ℕ⦄, BookStepRel c d → φ c = φ d) :
    C(Book, unitInterval) :=
  have hrel : ∀ a b : NiemytzkyPlane × ℕ, bookSetoid.r a b → φ a = φ b := fun a b hab ↦ by
    rcases bookSetoid_rel_iff.mp hab with rfl | hab_s | hba_s
    · rfl
    · exact hstep hab_s
    · exact (hstep hba_s).symm
  ⟨Quotient.lift φ hrel,
    isQuotientMap_bookQuotient.continuous_iff.mpr (continuous_prod_nat_iff.mpr hcont)⟩

private lemma descendBookMap_bookQuotient (φ : NiemytzkyPlane × ℕ → unitInterval)
    (hcont : ∀ n : ℕ, Continuous (fun q : NiemytzkyPlane ↦ φ (q, n)))
    (hstep : ∀ ⦃c d : NiemytzkyPlane × ℕ⦄, BookStepRel c d → φ c = φ d)
    (qn : NiemytzkyPlane × ℕ) :
    descendBookMap φ hcont hstep (bookQuotient qn) = φ qn := rfl

private lemma singleSheetBookBump_props {a₀ : NiemytzkyPlane × ℕ}
    (hsingle : ∀ c : NiemytzkyPlane × ℕ, bookSetoid.r a₀ c ↔ c = a₀)
    {U : Set Book} (ψ : C(NiemytzkyPlane, unitInterval))
    (hψ_zero : ∀ q : NiemytzkyPlane, ψ q = 0 ↔ q = a₀.1)
    (hψ_one : ∀ q : NiemytzkyPlane, bookQuotient (q, a₀.2) ∉ U → ψ q = 1)
    (hstep : ∀ ⦃c d : NiemytzkyPlane × ℕ⦄, BookStepRel c d →
      (if c.2 = a₀.2 then ψ c.1 else 1) = (if d.2 = a₀.2 then ψ d.1 else 1)) :
    ∃ (f : C(Book, unitInterval)) (M : ℕ),
      (∀ z : Book, f z = 0 ↔ z = bookQuotient a₀) ∧
        (∀ z : Book, z ∉ U → f z = 1) ∧
        ∀ (q : NiemytzkyPlane) (n : ℕ), M ≤ n → f (bookQuotient (q, n)) = 1 := by
  let φ : NiemytzkyPlane × ℕ → unitInterval := fun qn ↦ if qn.2 = a₀.2 then ψ qn.1 else 1
  have hcont : ∀ n : ℕ, Continuous (fun q ↦ φ (q, n)) := fun n ↦ by
    by_cases hn : n = a₀.2
    · simpa [φ, hn] using ψ.continuous
    · simpa [φ, hn] using continuous_const
  refine ⟨descendBookMap φ hcont hstep, a₀.2 + 1, ?_, ?_, fun q n hle ↦ ?_⟩
  · intro z; rcases surjective_bookQuotient z with ⟨⟨q, n⟩, rfl⟩
    have hsymm : bookSetoid.r (q, n) a₀ ↔ bookSetoid.r a₀ (q, n) :=
      ⟨bookSetoid.symm, bookSetoid.symm⟩
    rw [descendBookMap_bookQuotient, bookQuotient_eq_iff, hsymm, hsingle (q, n)]; dsimp [φ]
    split_ifs with hn
    · rw [hψ_zero]; exact ⟨fun hq ↦ Prod.ext hq hn, fun hqn ↦ congrArg Prod.fst hqn⟩
    · exact ⟨fun h ↦ (one_ne_zero h).elim, fun hqn ↦ (hn (congrArg Prod.snd hqn)).elim⟩
  · intro z hzU; rcases surjective_bookQuotient z with ⟨⟨q, n⟩, rfl⟩
    rw [descendBookMap_bookQuotient]; dsimp [φ]; split_ifs with hn
    · subst hn; exact hψ_one q hzU
    · rfl
  · have hn : n ≠ a₀.2 := by omega
    rw [descendBookMap_bookQuotient]; simp [φ, hn]

/-- Unified Urysohn bump construction on `Book`: for every point $b \in B$ and every open
neighborhood $U \ni b$, there exist a continuous map $f : B \to [0, 1]$ and a sheet bound $M \in
\mathbb{N}$ such that $f$ vanishes uniquely at $b$, equals $1$ outside $U$, and equals $1$ on all
sheets $n \ge M$. -/
theorem exists_book_bump (b : Book) {U : Set Book} (hU : IsOpen U) (hbU : b ∈ U) :
    ∃ (f : C(Book, unitInterval)) (M : ℕ),
      (∀ z : Book, f z = 0 ↔ z = b) ∧
        (∀ z : Book, z ∉ U → f z = 1) ∧
        ∀ (q : NiemytzkyPlane) (n : ℕ), M ≤ n → f (bookQuotient (q, n)) = 1 := by
  rcases surjective_bookQuotient b with ⟨a₀, rfl⟩
  rcases bookSetoid_class_cases a₀ with hsingle | ⟨x, m, hstep_m, hpair⟩
  · have hW₀_open : IsOpen {q : NiemytzkyPlane | bookQuotient (q, a₀.2) ∈ U} :=
      (isOpen_prod_nat_iff.mp (hU.preimage continuous_bookQuotient)) a₀.2
    rcases a₀.1.snd_eq_zero_or_pos with hp0 | hp_pos
    · let x₀ : ℝ := a₀.1.1.1
      have hp_eq : a₀.1 = niemytzkyBoundaryPt x₀ := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hp0⟩
      rcases (isOpen_niemytzkyPlane_iff.mp hW₀_open).2 x₀ (hp_eq ▸ hbU) with ⟨r, hr, hr_sub⟩
      refine singleSheetBookBump_props hsingle (tangentBump x₀ r hr)
        (fun q ↦ (tangentBump_eq_zero_iff hr).trans (hp_eq ▸ Iff.rfl))
        (fun q hqU ↦ tangentBump_eq_one_of_notMem hr fun hqD ↦ hqU (hr_sub hqD))
        (fun c d hcd ↦ ?_)
      let y : ℝ := c.1.1.1
      have hc_pt : c.1 = niemytzkyBoundaryPt y :=
        eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, mem_niemytzkyAxis.mp hcd.fst_mem_niemytzkyAxis⟩
      have hd_eq : d = (niemytzkyBoundaryPt y, c.2 + 1) := by rw [hcd.eq_mk_succ, hc_pt]
      by_cases hyx : y = x₀
      · have hc_ne : c.2 ≠ a₀.2 := fun hc_n₀ ↦ by
          have hc_a₀ : c = a₀ := Prod.ext (by rw [hc_pt, hyx, ← hp_eq]) hc_n₀
          have hd_a₀ : d = a₀ := (hsingle d).mp (Relation.EqvGen.rel a₀ d (hc_a₀ ▸ hcd))
          have hd2 : d.2 = a₀.2 + 1 := by rw [hd_eq, hc_n₀]
          have : a₀.2 + 1 = a₀.2 := hd2 ▸ congrArg Prod.snd hd_a₀; omega
        have hd_ne : d.2 ≠ a₀.2 := fun hd_n₀ ↦ by
          have hd_a₀ : d = a₀ := Prod.ext (by rw [hd_eq, hyx, ← hp_eq]) hd_n₀
          have hc_a₀ : c = a₀ := (hsingle c).mp
            (Relation.EqvGen.symm c a₀ (Relation.EqvGen.rel c a₀ (hd_a₀ ▸ hcd)))
          have hd2 : a₀.2 = c.2 + 1 := by rw [← hd_n₀, hd_eq]
          have hc2 : c.2 = a₀.2 := congrArg Prod.snd hc_a₀; omega
        simp [hc_ne, hd_ne]
      · rw [hd_eq, hc_pt]; split_ifs <;> simp [tangentBump_boundary_of_ne hr hyx]
    · rcases (isOpen_niemytzkyPlane_iff.mp hW₀_open).1 a₀.1 hbU hp_pos with ⟨ε, hε, hε_sub⟩
      refine singleSheetBookBump_props hsingle (upperBallBump a₀.1 hp_pos ε hε)
        (fun _ ↦ upperBallBump_eq_zero_iff hp_pos hε)
        (fun q hqU ↦ upperBallBump_eq_one_of_dist_ge hp_pos hε
          ((min_le_left ε a₀.1.1.2).trans (not_lt.mp fun hlt ↦ hqU (hε_sub hlt))))
        (fun c d hcd ↦ ?_)
      let y : ℝ := c.1.1.1
      have hc_pt : c.1 = niemytzkyBoundaryPt y :=
        eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, mem_niemytzkyAxis.mp hcd.fst_mem_niemytzkyAxis⟩
      have hd_pt : d.1 = niemytzkyBoundaryPt y := by rw [hcd.eq_mk_succ, hc_pt]
      rw [hc_pt, hd_pt]; split_ifs <;> simp [upperBallBump_boundary a₀.1 hp_pos ε hε y]
  · have hc₁_eq : bookQuotient (niemytzkyBoundaryPt x, m) = bookQuotient a₀ :=
      bookQuotient_eq_iff.mpr (bookSetoid.symm ((hpair _).mpr (Or.inl rfl)))
    have hc₂_eq : bookQuotient (niemytzkyBoundaryPt x, m + 1) = bookQuotient a₀ :=
      bookQuotient_eq_iff.mpr (bookSetoid.symm ((hpair _).mpr (Or.inr rfl)))
    rcases (isOpen_niemytzkyPlane_iff.mp
      ((isOpen_prod_nat_iff.mp (hU.preimage continuous_bookQuotient)) m)).2 x
      (by simpa [hc₁_eq] using hbU) with ⟨r₁, hr₁, hr₁_sub⟩
    rcases (isOpen_niemytzkyPlane_iff.mp
      ((isOpen_prod_nat_iff.mp (hU.preimage continuous_bookQuotient)) (m + 1))).2 x
      (by simpa [hc₂_eq] using hbU) with ⟨r₂, hr₂, hr₂_sub⟩
    let φ : NiemytzkyPlane × ℕ → unitInterval := fun qn ↦
      if qn.2 = m then tangentBump x r₁ hr₁ qn.1
      else if qn.2 = m + 1 then tangentBump x r₂ hr₂ qn.1 else 1
    have hcont : ∀ n : ℕ, Continuous (fun q ↦ φ (q, n)) := fun n ↦ by
      by_cases hnm : n = m
      · simpa [φ, hnm] using (tangentBump x r₁ hr₁).continuous
      · by_cases hnm1 : n = m + 1
        · simpa [φ, hnm, hnm1] using (tangentBump x r₂ hr₂).continuous
        · simpa [φ, hnm, hnm1] using continuous_const
    have hstep : ∀ ⦃c d : NiemytzkyPlane × ℕ⦄, BookStepRel c d → φ c = φ d := fun c d hcd ↦ by
      let y : ℝ := c.1.1.1
      have hc_pt : c.1 = niemytzkyBoundaryPt y :=
        eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, mem_niemytzkyAxis.mp hcd.fst_mem_niemytzkyAxis⟩
      have hd_eq : d = (niemytzkyBoundaryPt y, c.2 + 1) := by rw [hcd.eq_mk_succ, hc_pt]
      by_cases hyx : y = x
      · subst hyx
        have hc_eq' : c = (niemytzkyBoundaryPt y, c.2) := Prod.ext hc_pt rfl
        by_cases hcm : c.2 = m
        · subst hcm
          rw [hc_eq', hd_eq]
          simp [φ, (tangentBump_eq_zero_iff hr₁).mpr rfl, (tangentBump_eq_zero_iff hr₂).mpr rfl]
        · have hcm1 : c.2 ≠ m + 1 := fun h_eq ↦ by
            have hc_c₂ : c = (niemytzkyBoundaryPt y, m + 1) := by rw [hc_eq', h_eq]
            exact hstep_m.not_trans (hc_c₂ ▸ hcd)
          have hdm : c.2 + 1 ≠ m := fun h_eq ↦ by
            have hd_c₁ : d = (niemytzkyBoundaryPt y, m) := by rw [hd_eq, h_eq]
            exact hcd.not_trans (hd_c₁ ▸ hstep_m)
          rw [hc_eq', hd_eq]; simp [φ, hcm, hcm1, hdm]
      · have hb₁ := tangentBump_boundary_of_ne hr₁ hyx
        have hb₂ := tangentBump_boundary_of_ne hr₂ hyx
        have hc_val : φ c = 1 := by dsimp [φ]; rw [hc_pt]; split_ifs <;> simp [hb₁, hb₂]
        have hd_val : φ d = 1 := by rw [hd_eq]; dsimp [φ]; split_ifs <;> simp [hb₁, hb₂]
        rw [hc_val, hd_val]
    refine ⟨descendBookMap φ hcont hstep, m + 2, ?_, ?_, fun q n hle ↦ ?_⟩
    · intro z; rcases surjective_bookQuotient z with ⟨⟨q, n⟩, rfl⟩
      have hsymm : bookSetoid.r (q, n) a₀ ↔ bookSetoid.r a₀ (q, n) :=
        ⟨bookSetoid.symm, bookSetoid.symm⟩
      rw [descendBookMap_bookQuotient, bookQuotient_eq_iff, hsymm, hpair (q, n)]; dsimp [φ]
      split_ifs with hnm hnm1
      · rw [tangentBump_eq_zero_iff hr₁]
        exact ⟨fun hq ↦ Or.inl (Prod.ext hq hnm),
          fun h ↦ h.elim (congrArg Prod.fst) (congrArg Prod.fst)⟩
      · rw [tangentBump_eq_zero_iff hr₂]
        exact ⟨fun hq ↦ Or.inr (Prod.ext hq hnm1),
          fun h ↦ h.elim (fun hqn ↦ (hnm (congrArg Prod.snd hqn)).elim) (congrArg Prod.fst)⟩
      · exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ h.elim
          (fun hqn ↦ (hnm (congrArg Prod.snd hqn)).elim)
          (fun hqn ↦ (hnm1 (congrArg Prod.snd hqn)).elim)⟩
    · intro z hzU; rcases surjective_bookQuotient z with ⟨⟨q, n⟩, rfl⟩
      rw [descendBookMap_bookQuotient]; dsimp [φ]
      split_ifs with hnm hnm1
      · subst hnm; exact tangentBump_eq_one_of_notMem hr₁ fun hqD ↦ hzU (hr₁_sub hqD)
      · subst hnm1; exact tangentBump_eq_one_of_notMem hr₂ fun hqD ↦ hzU (hr₂_sub hqD)
      · rfl
    · have hnm : n ≠ m := by omega
      have hnm1 : n ≠ m + 1 := by omega
      rw [descendBookMap_bookQuotient]; simp [φ, hnm, hnm1]

/-- `Book` is completely regular: points and closed subsets are separated by continuous maps into
`unitInterval`. -/
instance instCompletelyRegularSpaceBook : CompletelyRegularSpace Book := by
  rw [completelyRegularSpace_iff_isOpen]; intro b U hU hbU
  rcases exists_book_bump b hU hbU with ⟨f, _, hf_zero, hf_one, _⟩
  exact ⟨f, f.continuous, (hf_zero b).mpr rfl, fun z hz ↦ hf_one z hz⟩
/-- `Book` is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
instance instT35SpaceBook : T35Space Book := ⟨⟩
/-- `Book` is a regular topological space. -/
instance instRegularSpaceBook : RegularSpace Book := inferInstance

/-- Every singleton `{b}` in `Book` is a zero-set of a continuous real-valued function. -/
theorem singleton_mem_zeroSets_book (b : Book) :
    ({b} : Set Book) ∈ TopologicalSpace.zeroSets Book := by
  rcases exists_book_bump b isOpen_univ (Set.mem_univ b) with ⟨f, _, hf_zero, _, _⟩
  let g : C(Book, ℝ) := ⟨fun z ↦ (f z : ℝ), continuous_subtype_val.comp f.continuous⟩
  refine TopologicalSpace.mem_zeroSets_iff.mpr ⟨g, ?_⟩
  ext z; rw [ContinuousMap.mem_zeroSet_iff, Set.mem_singleton_iff, ← hf_zero z]
  exact (Subtype.ext_iff (a1 := f z) (a2 := 0)).symm

/-! ### 3. Induction along the sheets, common dense $G_\delta$-set, and localized variant -/

private lemma sInf_ratBoundaryValues_eq_zero_of_forall_zero
    {g : NiemytzkyPlane → unitInterval} {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (h0 : ∀ q : ℚ, (q : ℝ) ∈ I → g (niemytzkyBoundaryPt q) = 0) :
    sInf (ratBoundaryValues g I) = 0 := by
  have hne : (ratBoundaryValues g I).Nonempty := nonempty_ratBoundaryValues g hI_open hI_ne
  have hsub : ratBoundaryValues g I ⊆ {0} := by
    rw [ratBoundaryValues_def]; rintro _ ⟨q, hqI, rfl⟩; simp [h0 q hqI]
  have heq : ratBoundaryValues g I = {0} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr
      (let ⟨y, hy⟩ := hne; (Set.mem_singleton_iff.mp (hsub hy)) ▸ hy))
  rw [heq, csInf_singleton]

private lemma isGδ_dense_on_iInter {ι : Type*} [Countable ι] {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    (hU₀_ne : U₀.Nonempty) {G : ι → Set ℝ} (hG : ∀ i, IsGδ (G i))
    (hcl : ∀ i, U₀ ⊆ closure (G i ∩ U₀)) :
    IsGδ (U₀ ∩ ⋂ i, G i) ∧ (U₀ ∩ ⋂ i, G i) ⊆ U₀ ∧ U₀ ⊆ closure (U₀ ∩ ⋂ i, G i) := by
  refine ⟨hU₀.isGδ.inter (IsGδ.iInter hG), Set.inter_subset_left, ?_⟩
  have _ : Nonempty U₀ := hU₀_ne.to_subtype
  have _ : BaireSpace U₀ := hU₀.baireSpace
  let G' : ι → Set U₀ := fun i ↦ (Subtype.val : U₀ → ℝ) ⁻¹' G i
  have hG'_gd : ∀ i, IsGδ (G' i) := fun i ↦ (hG i).preimage continuous_subtype_val
  have hG'_dense : ∀ i, Dense (G' i) := fun i ↦ by
    rw [Subtype.dense_iff]
    exact (hcl i).trans (closure_mono fun z ⟨hzG, hzU⟩ ↦ ⟨⟨z, hzU⟩, hzG, rfl⟩)
  have hinter : Dense (⋂ i, G' i) := dense_iInter_of_Gδ hG'_gd hG'_dense
  rw [Subtype.dense_iff] at hinter
  refine hinter.trans (closure_mono ?_)
  rintro _ ⟨y, hy, rfl⟩; exact ⟨y.2, by simpa [G'] using hy⟩

private lemma book_sheet_zero_propagation_on {U₀ : Set ℝ} (hU₀ : IsOpen U₀) (hU₀_ne : U₀.Nonempty)
    {f : Book → unitInterval} (hf : Continuous f)
    (hf0 : ∀ ⦃c d : ℝ⦄, c < d → Set.Ioo c d ⊆ U₀ →
      sInf (ratBoundaryValues (fun p ↦ (f ∘ bookQuotient) (p, 0)) (Set.Ioo c d)) = 0) :
    (∀ k : ℕ, ∀ ⦃c d : ℝ⦄, c < d → Set.Ioo c d ⊆ U₀ →
      sInf (ratBoundaryValues (fun p ↦ (f ∘ bookQuotient) (p, 2 * k)) (Set.Ioo c d)) = 0) ∧
      (∀ k : ℕ, ∃ G_k : Set ℝ, IsGδ G_k ∧ G_k ⊆ U₀ ∧ U₀ ⊆ closure G_k ∧
        G_k ⊆ {x : ℝ | Irrational x} ∧
        ∀ x ∈ G_k, (f ∘ bookQuotient) (niemytzkyBoundaryPt x, 2 * k + 2) = 0 ∧
          (f ∘ bookQuotient) (niemytzkyBoundaryPt x, 2 * k + 1) = 0) := by
  let F : NiemytzkyPlane × ℕ → unitInterval := f ∘ bookQuotient
  have hF_cont : ∀ n : ℕ, Continuous (fun p : NiemytzkyPlane ↦ F (p, n)) := fun n ↦
    hf.comp (continuous_bookQuotient.comp (continuous_id.prodMk continuous_const))
  have hirr_cl : U₀ ⊆ closure ({x : ℝ | Irrational x} ∩ U₀) := fun x hxU ↦
    mem_closure_iff.mpr fun V hV hxV ↦
      let ⟨z, ⟨hzV, hzU⟩, hz_irr⟩ :=
        dense_irrational.inter_open_nonempty (V ∩ U₀) (hV.inter hU₀) ⟨x, hxV, hxU⟩
      ⟨z, hzV, hz_irr, hzU⟩
  have hodd_step : ∀ k : ℕ,
      (∀ ⦃c d : ℝ⦄, c < d → Set.Ioo c d ⊆ U₀ →
        sInf (ratBoundaryValues (fun p ↦ F (p, 2 * k)) (Set.Ioo c d)) = 0) →
      ∃ G_k : Set ℝ, IsGδ G_k ∧ G_k ⊆ U₀ ∧ U₀ ⊆ closure G_k ∧ G_k ⊆ {x : ℝ | Irrational x} ∧
        ∀ x ∈ G_k, F (niemytzkyBoundaryPt x, 2 * k + 2) = 0 ∧
          F (niemytzkyBoundaryPt x, 2 * k + 1) = 0 := by
    intro k heven
    have hinf_odd : ∀ ⦃c d : ℝ⦄, c < d → Set.Ioo c d ⊆ U₀ →
        sInf (ratBoundaryValues (fun p ↦ F (p, 2 * k + 1)) (Set.Ioo c d)) = 0 := by
      intro c d hcd hsub
      have hrat_eq : ratBoundaryValues (fun p ↦ F (p, 2 * k + 1)) (Set.Ioo c d) =
          ratBoundaryValues (fun p ↦ F (p, 2 * k)) (Set.Ioo c d) := by
        simp only [ratBoundaryValues_def, F, Function.comp_apply,
          bookQuotient_niemytzkyBoundaryPt_rat_succ (even_two_mul k)]
      rw [hrat_eq]; exact heven hcd hsub
    rcases exists_isGδ_dense_subset_boundary_zero_on hU₀ (hF_cont (2 * k + 1)) hinf_odd with
      ⟨G₀, hG₀_gd, hG₀_sub, hG₀_cl, hG₀_zero⟩
    let fam : Bool → Set ℝ := fun i ↦ if i then G₀ else {x : ℝ | Irrational x}
    have hfam_gd : ∀ i : Bool, IsGδ (fam i) := Bool.rec IsGδ.setOfPred_irrational hG₀_gd
    have hfam_cl : ∀ i : Bool, U₀ ⊆ closure (fam i ∩ U₀) := Bool.rec hirr_cl (by
      dsimp [fam]; rw [Set.inter_eq_self_of_subset_left hG₀_sub]; exact hG₀_cl)
    rcases isGδ_dense_on_iInter hU₀ hU₀_ne hfam_gd hfam_cl with ⟨hGk_gd, hGk_sub, hGk_cl⟩
    refine ⟨U₀ ∩ ⋂ i : Bool, fam i, hGk_gd, hGk_sub, hGk_cl,
      fun x hx ↦ Set.mem_iInter.mp hx.2 false, fun x hx ↦ ?_⟩
    have hx_irr : Irrational x := Set.mem_iInter.mp hx.2 false
    have h1 : F (niemytzkyBoundaryPt x, 2 * k + 1) = 0 := hG₀_zero x (Set.mem_iInter.mp hx.2 true)
    have h2 : F (niemytzkyBoundaryPt x, 2 * k + 2) = F (niemytzkyBoundaryPt x, 2 * k + 1) := by
      simpa [F] using congrArg f (bookQuotient_niemytzkyBoundaryPt_irrational_succ ⟨k, rfl⟩ hx_irr)
    exact ⟨h2.trans h1, h1⟩
  have heven_all : ∀ k : ℕ, ∀ ⦃c d : ℝ⦄, c < d → Set.Ioo c d ⊆ U₀ →
      sInf (ratBoundaryValues (fun p ↦ F (p, 2 * k)) (Set.Ioo c d)) = 0 := by
    intro k; induction k with
    | zero => exact hf0
    | succ k ih =>
      rcases hodd_step k ih with ⟨G_prev, hG_gd, hG_sub, hG_cl, _, hG_zero⟩
      intro c d hcd hsub
      exact sInf_ratBoundaryValues_eq_zero_on hU₀ (hF_cont (2 * (k + 1))) hG_gd
        (by rw [Set.inter_eq_self_of_subset_left hG_sub]; exact hG_cl)
        (fun x hx ↦ (hG_zero x hx.1).1) isOpen_Ioo (Set.nonempty_Ioo.mpr hcd) hsub
  exact ⟨heven_all, fun k ↦ hodd_step k (heven_all k)⟩

/-- Inductive zero-propagation along the sheets of `Book`: if $f : B \to [0, 1]$ is continuous and
vanishes on the initial rational seam $Q_0$, then for $F = f \circ \pi$:
- for every even $n \in \mathbb{N}$ and every nonempty open interval $I \subseteq \mathbb{R}$,
  $\inf \{F(q, 0, n) \mid q \in I \cap \mathbb{Q}\} = 0$; and
- for every odd $n \in \mathbb{N}$, there exists a dense $G_\delta$-subset
  $G \subseteq \mathbb{R} \setminus \mathbb{Q}$ on which $F(x, 0, n + 1) = F(x, 0, n) = 0$. -/
theorem book_even_inf_zero_and_odd_gdelta {f : Book → unitInterval} (hf : Continuous f)
    (hf0 : ∀ z ∈ bookRationalSeam 0, f z = 0) :
    (∀ n : ℕ, Even n → ∀ ⦃I : Set ℝ⦄, IsOpen I → I.OrdConnected → I.Nonempty →
      sInf (ratBoundaryValues (fun p ↦ (f ∘ bookQuotient) (p, n)) I) = 0) ∧
      (∀ n : ℕ, Odd n → ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ G ⊆ {x : ℝ | Irrational x} ∧
        ∀ x ∈ G, (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n + 1) = 0 ∧
          (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n) = 0) := by
  have hprop := book_sheet_zero_propagation_on isOpen_univ ⟨0, trivial⟩ hf fun c d hcd _ ↦
    sInf_ratBoundaryValues_eq_zero_of_forall_zero isOpen_Ioo (Set.nonempty_Ioo.mpr hcd) fun q _ ↦
      hf0 _ (mem_bookRationalSeam.mpr ⟨q, rfl⟩)
  have hodd : ∀ k : ℕ, ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ G ⊆ {x : ℝ | Irrational x} ∧
      ∀ x ∈ G, (f ∘ bookQuotient) (niemytzkyBoundaryPt x, 2 * k + 2) = 0 ∧
        (f ∘ bookQuotient) (niemytzkyBoundaryPt x, 2 * k + 1) = 0 := fun k ↦ by
    rcases hprop.2 k with ⟨G, hG_gd, _, hG_cl, hG_irr, hG_zero⟩
    exact ⟨G, hG_gd, dense_iff_closure_eq.mpr (Set.Subset.antisymm (Set.subset_univ _) hG_cl),
      hG_irr, hG_zero⟩
  refine ⟨fun n hn I hI_open hI_conn hI_ne ↦ ?_, fun n ⟨k, hk⟩ ↦ hk ▸ hodd k⟩
  rcases even_iff_two_dvd.mp hn with ⟨_ | k, rfl⟩
  · exact sInf_ratBoundaryValues_eq_zero_of_forall_zero hI_open hI_ne fun q _ ↦
      hf0 _ (mem_bookRationalSeam.mpr ⟨q, rfl⟩)
  · rcases hodd k with ⟨G, hG_gd, hG_dense, _, hG_zero⟩
    exact sInf_ratBoundaryValues_eq_zero_of_isGδ_dense
      (hf.comp (continuous_bookQuotient.comp (continuous_id.prodMk continuous_const)))
      hG_gd hG_dense (fun x hx ↦ (hG_zero x hx).1) hI_open hI_conn hI_ne

/-- Existence of a single dense $G_\delta$-subset $G \subseteq \mathbb{R} \setminus \mathbb{Q}$
along which every continuous map $f : B \to [0, 1]$ vanishing on $Q_0$ satisfies
$F(x, 0, n + 1) = F(x, 0, n) = 0$ for all odd $n \in \mathbb{N}$ (and hence $F(x, 0, n) = 0$ for
all $n \ge 1$). -/
theorem exists_isGδ_dense_book_zero {f : Book → unitInterval} (hf : Continuous f)
    (hf0 : ∀ z ∈ bookRationalSeam 0, f z = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ G ⊆ {x : ℝ | Irrational x} ∧
      (∀ x ∈ G, ∀ n : ℕ, Odd n →
        (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n + 1) = 0 ∧
          (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n) = 0) ∧
      (∀ x ∈ G, ∀ n : ℕ, 1 ≤ n →
        (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n) = 0) := by
  have hodd_all := (book_even_inf_zero_and_odd_gdelta hf hf0).2
  choose Gseq hG_gd hG_dense hG_irr hG_zero using fun k : ℕ ↦ hodd_all (2 * k + 1) ⟨k, rfl⟩
  let G : Set ℝ := ⋂ k : ℕ, Gseq k
  have hodd : ∀ x ∈ G, ∀ n : ℕ, Odd n →
      (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n + 1) = 0 ∧
        (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n) = 0 := by
    intro x hxG n ⟨k, hk⟩; subst hk; exact hG_zero k x (Set.mem_iInter.mp hxG k)
  refine ⟨G, IsGδ.iInter hG_gd, dense_iInter_of_Gδ hG_gd hG_dense,
    (Set.iInter_subset Gseq 0).trans (hG_irr 0), hodd, fun x hxG n hn1 ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn_odd
  · have hpred_odd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    have hsucc : (2 * k - 1) + 1 = k + k := by omega
    simpa [hsucc] using (hodd x hxG (2 * k - 1) hpred_odd).1
  · exact (hodd x hxG n hn_odd).2

/-- Localized open-interval version of sheet zero-propagation: if $f : B \to [0, 1]$ is continuous
and $f(\pi((x, 0), 0)) = 0$ for all $x \in (a, b)$ ($a < b$), then there exists a $G_\delta$-subset
$G \subseteq (a, b)$ of irrationals that is dense in $(a, b)$ and satisfies
$f(\pi((x, 0), n)) = 0$ for all $x \in G$ and all $n \in \mathbb{N}$. -/
theorem exists_isGδ_dense_book_zero_on_Ioo {a b : ℝ} (hab : a < b)
    {f : Book → unitInterval} (hf : Continuous f)
    (hf0 : ∀ x ∈ Set.Ioo a b, f (bookQuotient (niemytzkyBoundaryPt x, 0)) = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ G ⊆ Set.Ioo a b ∧ Set.Ioo a b ⊆ closure G ∧
      (∀ x ∈ G, Irrational x) ∧
      ∀ x ∈ G, ∀ n : ℕ, (f ∘ bookQuotient) (niemytzkyBoundaryPt x, n) = 0 := by
  have hU₀_ne : (Set.Ioo a b).Nonempty := Set.nonempty_Ioo.mpr hab
  have hprop := book_sheet_zero_propagation_on isOpen_Ioo hU₀_ne hf fun c d hcd hsub ↦
    sInf_ratBoundaryValues_eq_zero_of_forall_zero isOpen_Ioo (Set.nonempty_Ioo.mpr hcd)
      fun q hq ↦ hf0 q (hsub hq)
  choose Gseq hG_gd hG_sub hG_cl hG_irr hG_zero using hprop.2
  have hG_cl' : ∀ k : ℕ, Set.Ioo a b ⊆ closure (Gseq k ∩ Set.Ioo a b) := fun k ↦ by
    rw [Set.inter_eq_self_of_subset_left (hG_sub k)]; exact hG_cl k
  rcases isGδ_dense_on_iInter isOpen_Ioo hU₀_ne hG_gd hG_cl' with ⟨hgd, hsub, hcl⟩
  refine ⟨Set.Ioo a b ∩ ⋂ k : ℕ, Gseq k, hgd, hsub, hcl,
    fun x hx ↦ hG_irr 0 (Set.mem_iInter.mp hx.2 0), fun x hx n ↦ ?_⟩
  rcases n with _ | m
  · exact hf0 x (hsub hx)
  · rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2 : m + 1 = 2 * (k - 1) + 2 := by omega
      rw [h2]; exact (hG_zero (k - 1) x (Set.mem_iInter.mp hx.2 (k - 1))).1
    · rw [hk]; exact (hG_zero k x (Set.mem_iInter.mp hx.2 k)).2

end Papers.arxiv_2508_13325
