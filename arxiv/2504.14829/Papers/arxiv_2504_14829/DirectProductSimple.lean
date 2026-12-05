module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2504_14829.Defs

import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.Zorn

/-!
# Structural Aspects of Ring M-Ideals: Direct Products and Direct Sums of Simple Rings

Structural theory of ring `M`-ideals in the first part of Section 5 (*Some Structural Aspects*) of
Blecher & Goswami, *M-ideals: from Banach spaces to rings* (`arXiv:2504.14829v3`,
`paper.tex`, lines 526–652).

## Source correspondence
* `Lemma \ref{pros}` (lines 530–537): `isMIdeal_iff_isRelativelyIrreducible_of_inf_eq_bot`,
  `isMIdeal_iff_isRelativelyIrreducible_of_isCompl`.
* `Theorem \ref{fix}` (lines 539–585): `piIdealOrderIso`, `IsMIdeal.of_piIdealOrderIso`,
  `isMIdeal_piIdeal_of_forall_ne_bot`, `isMIdeal_piIdeal_of_exists_eq_bot`, `isMIdeal_pi_iff`.
* `Remark \ref{sdp}` (lines 587–591): `subdirect_zmod6_isMIdeal_not_surjective`,
  `subdirect_zmod60_isMIdeal_projection_not_isMIdeal`,
  `subdirect_zmod30_projections_isMIdeal_not_isMIdeal`, `not_isMIdeal_span_two_zmod90`.
* `Lemma \ref{fl1}` (lines 597–612) & `Remark` (lines 614–615):
  `isCentral_idempotent_of_identity_mem`, `exists_isCompl_iff_exists_identity`,
  `exists_le_isMIdeal_not_isCompl_of_not_isCompl`, `isCompl_or_exists_le_proper_isMIdeal`,
  `isMIdeal_sSup_of_directedOn`, `exists_maximal_proper_isMIdeal_of_ne_top`.
* `Theorem \ref{dss}`, prose counterexample (lines 643–645), & `Corollary \ref{nmi}`
  (lines 617–652): `bot_proper_isMIdeal_not_isAtom_rat` (illustrating why `I ≠ ⊥` is imposed in
  `Theorem \ref{dss}(1)–(2)` per §2 lines 115–116), `tfae_directSum_simpleRings`,
  `forall_proper_isMIdeal_isCompl_iff_exists_ringEquiv_pi_simple`,
  `isSimpleRing_finSuppMatrix_nat_rat`, `eq_bot_or_eq_ker_or_eq_top_unitization_finSuppMatrix`,
  `unitized_finSuppMatrix_simple_mIdeal_not_isCompl`,
  `isSimpleRing_of_no_nonzero_proper_isMIdeal`.
-/

public section

namespace Papers.arxiv_2504_14829

open TwoSidedIdeal

/-! ### 1. Nontrivial ideal decompositions and relative irreducibility -/

section IdealDecomposition
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- If `I ⊓ J = ⊥` with `J ≠ ⊥`, then `I` is an `M`-ideal iff `I` is relatively irreducible. -/
theorem isMIdeal_iff_isRelativelyIrreducible_of_inf_eq_bot {I J : TwoSidedIdeal R}
    (hIJ : I ⊓ J = ⊥) (hJ : J ≠ ⊥) : IsMIdeal I ↔ IsRelativelyIrreducible I := by
  rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible]
  exact or_iff_right fun hI ↦ hJ (hI.eq_bot_of_inf_eq_bot hIJ)

/-- If `IsCompl I J` with `J ≠ ⊥`, then `I` is an `M`-ideal iff `I` is relatively irreducible. -/
theorem isMIdeal_iff_isRelativelyIrreducible_of_isCompl {I J : TwoSidedIdeal R}
    (hIJ : IsCompl I J) (hJ : J ≠ ⊥) : IsMIdeal I ↔ IsRelativelyIrreducible I :=
  isMIdeal_iff_isRelativelyIrreducible_of_inf_eq_bot hIJ.disjoint.eq_bot hJ

end IdealDecomposition

/-! ### 2. M-ideals in finite direct products of rings -/

section FiniteDirectProduct
variable {ι : Type*} {R : ι → Type*} [∀ k, Ring (R k)]

private def piTwoSidedIdeal (I : ∀ k, TwoSidedIdeal (R k)) : TwoSidedIdeal (∀ k, R k) :=
  mk' {x : ∀ k, R k | ∀ k, x k ∈ I k} (fun k ↦ (I k).zero_mem)
    (fun hx hy k ↦ (I k).add_mem (hx k) (hy k)) (fun hx k ↦ (I k).neg_mem (hx k))
    (fun {a x} hx k ↦ (I k).mul_mem_left (a k) (x k) (hx k))
    (fun {x b} hx k ↦ (I k).mul_mem_right (x k) (b k) (hx k))
private theorem mem_piTwoSidedIdeal {I : ∀ k, TwoSidedIdeal (R k)} {x : ∀ k, R k} :
    x ∈ piTwoSidedIdeal I ↔ ∀ k, x k ∈ I k := mem_mk' _ _ _ _ _ _ x
private theorem evalRingHom_surjective (k : ι) : Function.Surjective (Pi.evalRingHom R k) :=
  fun y ↦ by classical exact ⟨Pi.single k y, Pi.single_eq_same k y⟩
private def singleCoordIdeal [DecidableEq ι] (j : ι) (L : TwoSidedIdeal (R j)) :
    ∀ k, TwoSidedIdeal (R k) := fun k ↦ if h : k = j then h ▸ L else ⊥
private theorem singleCoordIdeal_same [DecidableEq ι] (j : ι) (L : TwoSidedIdeal (R j)) :
    singleCoordIdeal j L j = L := by simp [singleCoordIdeal]
private theorem singleCoordIdeal_of_ne [DecidableEq ι] {j k : ι} (h : k ≠ j)
    (L : TwoSidedIdeal (R j)) : singleCoordIdeal j L k = ⊥ := by simp [singleCoordIdeal, h]
private theorem singleCoordIdeal_eq_bot_iff [DecidableEq ι] {j : ι} {L : TwoSidedIdeal (R j)} :
    singleCoordIdeal j L = ⊥ ↔ L = ⊥ := by
  refine ⟨fun h ↦ by simpa [singleCoordIdeal] using congr_fun h j, fun h ↦ ?_⟩
  subst h; funext k; by_cases hk : k = j
  · subst hk; simp [singleCoordIdeal]
  · simp [singleCoordIdeal, hk]

/-- Canonical order isomorphism `(∀ k, TwoSidedIdeal (R k)) ≃o TwoSidedIdeal (∀ k, R k)` for a
finite direct product of unital rings. -/
def piIdealOrderIso [Fintype ι] : (∀ k, TwoSidedIdeal (R k)) ≃o TwoSidedIdeal (∀ k, R k) where
  toFun := piTwoSidedIdeal
  invFun J k := J.map (Pi.evalRingHom R k)
  left_inv I := funext fun k ↦ by
    classical
    refine le_antisymm (span_le.mpr ?_) fun y hy ↦
      subset_span ⟨Pi.single k y, mem_piTwoSidedIdeal.mpr fun j ↦ ?_, Pi.single_eq_same k y⟩
    · rintro _ ⟨x, hx, rfl⟩; exact mem_piTwoSidedIdeal.mp hx k
    · by_cases hjk : j = k
      · subst hjk; simpa using hy
      · simp [Pi.single_eq_of_ne hjk, (I j).zero_mem]
  right_inv J := by
    classical
    refine le_antisymm (fun x hx ↦ ?_)
      (fun x hx ↦ mem_piTwoSidedIdeal.mpr fun k ↦ subset_span ⟨x, hx, rfl⟩)
    choose z hzJ hzk using fun k : ι ↦
      (mem_map_iff_of_surjective (Pi.evalRingHom R k) (evalRingHom_surjective k)).mp
        (mem_piTwoSidedIdeal.mp hx k)
    simp only [Pi.evalRingHom_apply] at hzk
    have hsingle (k : ι) : Pi.single k (x k) ∈ J := by
      have hmul : Pi.single k (1 : R k) * z k = Pi.single k (x k) := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp [hzk j]
        · simp [Pi.single_eq_of_ne hjk]
      exact hmul ▸ J.mul_mem_left (Pi.single k (1 : R k)) (z k) (hzJ k)
    have hsum : (∑ k : ι, Pi.single k (x k)) = x := by ext j; simp [Finset.sum_apply]
    exact hsum ▸ sum_mem fun k _ ↦ hsingle k
  map_rel_iff' {I₁ I₂} := by
    classical
    refine ⟨fun h k y hy ↦ ?_, fun h x hx ↦ mem_piTwoSidedIdeal.mpr fun k ↦
      h k (mem_piTwoSidedIdeal.mp hx k)⟩
    have hx : Pi.single k y ∈ piTwoSidedIdeal I₁ := mem_piTwoSidedIdeal.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa using hy
      · simp [Pi.single_eq_of_ne hjk, (I₁ j).zero_mem]
    simpa using mem_piTwoSidedIdeal.mp (h hx) k

/-- Underlying carrier formula for `piIdealOrderIso`. -/
theorem piIdealOrderIso_def [Fintype ι] (I : ∀ k, TwoSidedIdeal (R k)) :
    (piIdealOrderIso I : Set (∀ k, R k)) = {x | ∀ k, x k ∈ I k} := by
  ext x; exact mem_piTwoSidedIdeal

/-- Membership in `piIdealOrderIso I` is coordinatewise membership in `I k`. -/
@[simp, grind =] theorem mem_piIdealOrderIso [Fintype ι] {I : ∀ k, TwoSidedIdeal (R k)}
    {x : ∀ k, R k} : x ∈ piIdealOrderIso I ↔ ∀ k, x k ∈ I k := mem_piTwoSidedIdeal

/-- Evaluating `piIdealOrderIso.symm J` at `k` pushes `J` forward along `Pi.evalRingHom R k`. -/
@[simp, grind =] theorem piIdealOrderIso_symm_apply [Fintype ι] (J : TwoSidedIdeal (∀ k, R k))
    (k : ι) : piIdealOrderIso.symm J k = J.map (Pi.evalRingHom R k) := by rfl

private theorem piIdeal_single_eq_bot_iff [Fintype ι] [DecidableEq ι] {j : ι}
    {L : TwoSidedIdeal (R j)} : piIdealOrderIso (singleCoordIdeal j L) = ⊥ ↔ L = ⊥ := by
  rw [← piIdealOrderIso.map_bot, piIdealOrderIso.injective.eq_iff, singleCoordIdeal_eq_bot_iff]
private theorem piIdeal_inf_single_eq_bot_iff [Fintype ι] [DecidableEq ι]
    {B : ∀ k, TwoSidedIdeal (R k)} {j : ι} {L : TwoSidedIdeal (R j)} :
    piIdealOrderIso B ⊓ piIdealOrderIso (singleCoordIdeal j L) = ⊥ ↔ B j ⊓ L = ⊥ := by
  rw [← piIdealOrderIso.map_inf, ← piIdealOrderIso.map_bot, piIdealOrderIso.injective.eq_iff]
  refine ⟨fun h ↦ by simpa [singleCoordIdeal_same] using congr_fun h j, fun h ↦ funext fun m ↦ ?_⟩
  by_cases hmj : m = j
  · subst hmj; simpa [singleCoordIdeal_same] using h
  · simp [singleCoordIdeal_of_ne hmj]

/-- Every coordinate factor `I k` of an `M`-ideal `piIdealOrderIso I` is an `M`-ideal of `R k`. -/
theorem IsMIdeal.of_piIdealOrderIso [Fintype ι] {I : ∀ k, TwoSidedIdeal (R k)}
    (hI : IsMIdeal (piIdealOrderIso I)) (k : ι) : IsMIdeal (I k) := by
  classical
  refine isMIdeal_iff_two'.mpr fun J₁ J₂ h₁₂ hIJ₁ hIJ₂ ↦ ?_
  have hm := hI.inf_ne_bot
    (mt piIdeal_inf_single_eq_bot_iff.mp (by simpa [singleCoordIdeal_same] using h₁₂))
    (mt piIdeal_inf_single_eq_bot_iff.mp hIJ₁) (mt piIdeal_inf_single_eq_bot_iff.mp hIJ₂)
  rw [← piIdealOrderIso.map_inf] at hm
  refine fun h0 ↦ hm ?_
  rw [← piIdealOrderIso.map_inf, ← piIdealOrderIso.map_bot, piIdealOrderIso.injective.eq_iff]
  funext j; by_cases hjk : j = k
  · subst hjk; simpa [singleCoordIdeal_same] using h0
  · simp [singleCoordIdeal_of_ne hjk]

/-- In a nonempty finite direct product of nontrivial unital rings, `piIdealOrderIso I` is
essential iff every `I k` is essential in `R k`. -/
theorem isEssential_piIdealOrderIso_iff [Fintype ι] [Nonempty ι] [∀ k, Nontrivial (R k)]
    {I : ∀ k, TwoSidedIdeal (R k)} :
    IsEssential (piIdealOrderIso I) ↔ ∀ k, IsEssential (I k) := by
  classical
  refine ⟨fun hI k ↦ isEssential_iff.mpr ⟨fun hk0 ↦
    hI.inf_ne_bot (mt piIdeal_single_eq_bot_iff.mp (top_ne_bot (α := TwoSidedIdeal (R k))))
      (piIdeal_inf_single_eq_bot_iff.mpr (by simp [hk0])),
    fun K hK ↦ mt piIdeal_inf_single_eq_bot_iff.mpr
      (hI.inf_ne_bot (mt piIdeal_single_eq_bot_iff.mp hK))⟩, fun hI ↦ ?_⟩
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  refine isEssential_iff.mpr ⟨fun h0 ↦ (hI k₀).ne_bot
    (congr_fun (piIdealOrderIso.injective (h0.trans piIdealOrderIso.map_bot.symm)) k₀),
    fun J hJ ↦ ?_⟩
  obtain ⟨L, rfl⟩ := piIdealOrderIso.surjective J
  rw [← piIdealOrderIso.map_bot, piIdealOrderIso.injective.ne_iff] at hJ
  obtain ⟨k, hk⟩ : ∃ k, L k ≠ ⊥ := by by_contra! hall; exact hJ (funext hall)
  rw [← piIdealOrderIso.map_inf, ← piIdealOrderIso.map_bot, piIdealOrderIso.injective.ne_iff]
  exact fun h0 ↦ (hI k).inf_ne_bot hk (congr_fun h0 k)

/-- In a nonempty finite direct product of unital rings, `piIdealOrderIso I` is relatively
irreducible iff at most one `I j` is nonzero and `I j` is relatively irreducible. -/
theorem isRelativelyIrreducible_piIdealOrderIso_iff [Fintype ι] [Nonempty ι]
    {I : ∀ k, TwoSidedIdeal (R k)} :
    IsRelativelyIrreducible (piIdealOrderIso I) ↔
      ∃ j : ι, (∀ k, k ≠ j → I k = ⊥) ∧ IsRelativelyIrreducible (I j) := by
  classical
  have hle_s (k : ι) (K : TwoSidedIdeal (R k)) (hK : K ≤ I k) :
      piIdealOrderIso (singleCoordIdeal k K) ≤ piIdealOrderIso I := by
    rw [piIdealOrderIso.map_rel_iff]; intro m; by_cases hmk : m = k
    · subst hmk; simpa [singleCoordIdeal_same] using hK
    · simp [singleCoordIdeal_of_ne hmk]
  refine ⟨fun hI ↦ ?_, fun ⟨j, hzero, hj⟩ ↦ ?_⟩
  · have hI' := isRelativelyIrreducible_iff.mp hI
    by_cases hex : ∃ j : ι, I j ≠ ⊥
    · obtain ⟨j, hj⟩ := hex
      refine ⟨j, fun k hkj ↦ by_contra fun hk ↦
        (hI' (hle_s j (I j) le_rfl) (hle_s k (I k) le_rfl)
          (piIdeal_inf_single_eq_bot_iff.mpr (by rw [singleCoordIdeal_of_ne hkj, bot_inf_eq]))).elim
          (hj ∘ piIdeal_single_eq_bot_iff.mp) (hk ∘ piIdeal_single_eq_bot_iff.mp),
        isRelativelyIrreducible_iff.mpr fun K₁ K₂ hK₁ hK₂ hK₁₂ ↦
          (hI' (hle_s j K₁ hK₁) (hle_s j K₂ hK₂)
            (piIdeal_inf_single_eq_bot_iff.mpr (by simpa [singleCoordIdeal_same] using hK₁₂))).imp
            piIdeal_single_eq_bot_iff.mp piIdeal_single_eq_bot_iff.mp⟩
    · have hall : ∀ k : ι, I k = ⊥ := fun k ↦ by_contra fun hk ↦ hex ⟨k, hk⟩
      obtain ⟨j⟩ := ‹Nonempty ι›
      exact ⟨j, fun k _ ↦ hall k, by rw [hall j]; exact isRelativelyIrreducible_bot⟩
  · refine isRelativelyIrreducible_iff.mpr fun J₁ J₂ hJ₁ hJ₂ hJ₁₂ ↦ ?_
    obtain ⟨A₁, rfl⟩ := piIdealOrderIso.surjective J₁
    obtain ⟨A₂, rfl⟩ := piIdealOrderIso.surjective J₂
    rw [piIdealOrderIso.map_rel_iff] at hJ₁ hJ₂
    rw [← piIdealOrderIso.map_inf, ← piIdealOrderIso.map_bot,
      piIdealOrderIso.injective.eq_iff] at hJ₁₂
    simp only [← piIdealOrderIso.map_bot, piIdealOrderIso.injective.eq_iff]
    rcases isRelativelyIrreducible_iff.mp hj (hJ₁ j) (hJ₂ j) (congr_fun hJ₁₂ j) with h1 | h2
    · exact Or.inl <| funext fun k ↦ if hkj : k = j then hkj ▸ h1
        else le_bot_iff.mp ((hJ₁ k).trans_eq (hzero k hkj))
    · exact Or.inr <| funext fun k ↦ if hkj : k = j then hkj ▸ h2
        else le_bot_iff.mp ((hJ₂ k).trans_eq (hzero k hkj))

/-- When `2 ≤ Fintype.card ι` and every factor `I k` is nonzero, `piIdealOrderIso I` is an
`M`-ideal iff every `I k` is essential in `R k`. -/
theorem isMIdeal_piIdeal_of_forall_ne_bot [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    [∀ k, Nontrivial (R k)] {I : ∀ k, TwoSidedIdeal (R k)} (hI : ∀ k, I k ≠ ⊥) :
    IsMIdeal (piIdealOrderIso I) ↔ ∀ k, IsEssential (I k) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible, isEssential_piIdealOrderIso_iff,
    isRelativelyIrreducible_piIdealOrderIso_iff]
  refine or_iff_left fun ⟨j, hzero, _⟩ ↦ ?_
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hkj⟩ := exists_ne j; exact hI k (hzero k hkj)

/-- When `2 ≤ Fintype.card ι` and some factor `I k` is zero, `piIdealOrderIso I` is an `M`-ideal
iff `I` vanishes outside one coordinate `j` with `I j` relatively irreducible. -/
theorem isMIdeal_piIdeal_of_exists_eq_bot [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    [∀ k, Nontrivial (R k)] {I : ∀ k, TwoSidedIdeal (R k)} (hbot : ∃ k, I k = ⊥) :
    IsMIdeal (piIdealOrderIso I) ↔
      ∃ j : ι, (∀ k, k ≠ j → I k = ⊥) ∧ IsRelativelyIrreducible (I j) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible, isEssential_piIdealOrderIso_iff,
    isRelativelyIrreducible_piIdealOrderIso_iff]
  exact or_iff_right fun hall ↦ let ⟨k, hk⟩ := hbot; (hall k).ne_bot hk

/-- Classification of `M`-ideals in a finite direct product of `≥ 2` nontrivial unital rings as
products of `M`-ideals that are either all essential or supported in a single coordinate. -/
theorem isMIdeal_pi_iff [Fintype ι] (hcard : 2 ≤ Fintype.card ι) [∀ k, Nontrivial (R k)]
    {J : TwoSidedIdeal (∀ k, R k)} :
    IsMIdeal J ↔ ∃ I : ∀ k, TwoSidedIdeal (R k), J = piIdealOrderIso I ∧
      (∀ k, IsMIdeal (I k)) ∧
      ((∀ k, I k ≠ ⊥ ∧ IsEssential (I k)) ∨
        ∃ j : ι, (∀ k, k ≠ j → I k = ⊥) ∧ IsRelativelyIrreducible (I j)) := by
  refine ⟨fun hJ ↦ ?_, ?_⟩
  · obtain ⟨I, rfl⟩ := piIdealOrderIso.surjective J
    refine ⟨I, rfl, fun k ↦ hJ.of_piIdealOrderIso k, ?_⟩
    by_cases hall : ∀ k, I k ≠ ⊥
    · exact Or.inl fun k ↦ ⟨hall k, (isMIdeal_piIdeal_of_forall_ne_bot hcard hall).mp hJ k⟩
    · have hex : ∃ k, I k = ⊥ := by by_contra! h; exact hall h
      exact Or.inr ((isMIdeal_piIdeal_of_exists_eq_bot hcard hex).mp hJ)
  · rintro ⟨I, rfl, _, hcases⟩
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible, isEssential_piIdealOrderIso_iff,
      isRelativelyIrreducible_piIdealOrderIso_iff]
    exact hcases.imp (fun h k ↦ (h k).2) id

end FiniteDirectProduct

/-! ### 3. Subdirect product counterexamples -/

section SubdirectCounterexamples

private theorem mem_span_singleton_comm {S : Type*} [CommRing S] {g x : S} :
    x ∈ TwoSidedIdeal.span ({g} : Set S) ↔ ∃ k : S, g * k = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸
    (TwoSidedIdeal.span ({g} : Set S)).mul_mem_right g k (subset_span (Set.mem_singleton g))⟩
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy => exact ⟨1, by rw [Set.mem_singleton_iff.mp hy, mul_one]⟩
  | zero => exact ⟨0, mul_zero g⟩
  | add _ _ _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, mul_add g a b⟩
  | neg _ _ ihx => obtain ⟨a, rfl⟩ := ihx; exact ⟨-a, mul_neg g a⟩
  | left_absorb c _ _ ihy => obtain ⟨a, rfl⟩ := ihy; exact ⟨c * a, by ring⟩
  | right_absorb c _ _ ihy => obtain ⟨a, rfl⟩ := ihy; exact ⟨a * c, by ring⟩
private theorem isAtom_span_two_zmod6 : IsAtom (TwoSidedIdeal.span {(2 : ZMod 6)}) := by
  refine ⟨fun h0 ↦ (by decide : (2 : ZMod 6) ≠ 0)
    ((mem_bot (ZMod 6)).mp (h0 ▸ subset_span (Set.mem_singleton 2))),
    fun K hK ↦ eq_bot_iff.mpr fun x hxK ↦ (mem_bot (ZMod 6)).mpr <| by_contra fun hx0 ↦ ?_⟩
  obtain ⟨k, rfl⟩ := mem_span_singleton_comm.mp (hK.le hxK)
  have hxval : (2 : ZMod 6) * k = 2 ∨ (2 : ZMod 6) * k = 4 := by revert hx0; fin_cases k <;> decide
  have h2mem : (2 : ZMod 6) ∈ K := hxval.elim (fun h2 ↦ h2 ▸ hxK)
    (fun h4 ↦ (by decide : (2 : ZMod 6) * 4 = 2) ▸ K.mul_mem_left 2 4 (h4 ▸ hxK))
  exact hK.ne (le_antisymm hK.le (span_le.mpr (Set.singleton_subset_iff.mpr h2mem)))

/-- Subdirect product counterexample in `ZMod 6`: `(2)` is an `M`-ideal of `ZMod 6`, whereas under
`ZMod 6 →+* ZMod 2 × ZMod 3` its first projection onto `ZMod 2` is `⊥ ≠ ⊤`. -/
theorem subdirect_zmod6_isMIdeal_not_surjective :
    let J : TwoSidedIdeal (ZMod 6) := TwoSidedIdeal.span {(2 : ZMod 6)}
    let π₁ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
    let π₂ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
    Function.Injective (RingHom.prod π₁ π₂) ∧ Function.Surjective π₁ ∧ Function.Surjective π₂ ∧
      IsMIdeal J ∧ J.map π₁ = ⊥ ∧ J.map π₁ ≠ ⊤ := by
  intro J π₁ π₂
  have hπ₁ : J.map π₁ = ⊥ := by
    rw [eq_bot_iff, map, span_le]; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := mem_span_singleton_comm.mp hx
    exact (mem_bot (ZMod 2)).mpr (by rw [map_mul, show π₁ 2 = 0 by decide, zero_mul])
  exact ⟨by decide, ZMod.castHom_surjective _, ZMod.castHom_surjective _,
    isMIdeal_of_isAtom isAtom_span_two_zmod6, hπ₁, hπ₁ ▸ bot_ne_top⟩

private theorem not_isMIdeal_span_of_witnesses {S : Type*} [CommRing S] (g g₁ g₂ w₁₂ w₁ w₂ : S)
    (hw₁₂ : w₁₂ ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (h₁₂ : (∃ k, g₁ * k = w₁₂) ∧ (∃ k, g₂ * k = w₁₂))
    (h₁ : (∃ k, g * k = w₁) ∧ (∃ k, g₁ * k = w₁)) (h₂ : (∃ k, g * k = w₂) ∧ (∃ k, g₂ * k = w₂))
    (hzero : ∀ x : S, (∃ a, g * a = x) → (∃ b, g₁ * b = x) → (∃ c, g₂ * c = x) → x = 0) :
    ¬ IsMIdeal (TwoSidedIdeal.span ({g} : Set S)) := fun hJ ↦ by
  have hne {A B : TwoSidedIdeal S} {w : S} (hw : w ≠ 0) (hA : w ∈ A) (hB : w ∈ B) : A ⊓ B ≠ ⊥ :=
    fun h0 ↦ hw ((mem_bot S).mp (h0 ▸ (mem_inf S).mpr ⟨hA, hB⟩))
  refine hJ.inf_ne_bot
    (hne hw₁₂ (mem_span_singleton_comm.mpr h₁₂.1) (mem_span_singleton_comm.mpr h₁₂.2))
    (hne hw₁ (mem_span_singleton_comm.mpr h₁.1) (mem_span_singleton_comm.mpr h₁.2))
    (hne hw₂ (mem_span_singleton_comm.mpr h₂.1) (mem_span_singleton_comm.mpr h₂.2))
    (eq_bot_iff.mpr fun x hx ↦ ?_)
  rcases (mem_inf S).mp hx with ⟨hxJ, hx₁₂⟩; rcases (mem_inf S).mp hx₁₂ with ⟨hx₁, hx₂⟩
  exact (mem_bot S).mpr (hzero x (mem_span_singleton_comm.mp hxJ)
    (mem_span_singleton_comm.mp hx₁) (mem_span_singleton_comm.mp hx₂))
private theorem mul_eq_zero_of_dvd {S : Type*} [CommRing S] {g c x : S} (hcg : c * g = 0) :
    (∃ a, g * a = x) → c * x = 0 := fun ⟨a, ha⟩ ↦ by rw [← ha, ← _root_.mul_assoc, hcg, zero_mul]

private theorem not_isMIdeal_span_two_zmod30 : ¬ IsMIdeal (TwoSidedIdeal.span {(2 : ZMod 30)}) :=
  not_isMIdeal_span_of_witnesses 2 3 5 15 6 10 (by decide) (by decide) (by decide)
    ⟨⟨5, by decide⟩, ⟨3, by decide⟩⟩ ⟨⟨3, by decide⟩, ⟨2, by decide⟩⟩
    ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩ fun x ha hb hc ↦ by
    calc x = (15 : ZMod 30) * x + (6 : ZMod 30) * x - 2 * ((10 : ZMod 30) * x) := by ring
      _ = 0 := by
        rw [mul_eq_zero_of_dvd (by decide) ha, mul_eq_zero_of_dvd (by decide) hc,
          mul_eq_zero_of_dvd (by decide) hb]; ring

/-- Subdirect product counterexample in `ZMod 60`: `(2)` is an essential (hence `M`-)ideal of
`ZMod 60`, whereas under the subdirect embedding `ZMod 60 →+* ZMod 30 × ZMod 4` its first
projection onto `ZMod 30` is `(2)`, which is not an `M`-ideal of `ZMod 30`. -/
theorem subdirect_zmod60_isMIdeal_projection_not_isMIdeal :
    let J : TwoSidedIdeal (ZMod 60) := TwoSidedIdeal.span {(2 : ZMod 60)}
    let π₁ : ZMod 60 →+* ZMod 30 := ZMod.castHom (by decide : 30 ∣ 60) (ZMod 30)
    let π₂ : ZMod 60 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 60) (ZMod 4)
    Function.Injective (RingHom.prod π₁ π₂) ∧ Function.Surjective π₁ ∧ Function.Surjective π₂ ∧
      IsEssential J ∧ IsMIdeal J ∧ J.map π₁ = TwoSidedIdeal.span {(2 : ZMod 30)} ∧
      ¬ IsMIdeal (J.map π₁) := by
  intro J π₁ π₂
  have hmul : ∀ x : ZMod 60, x ≠ 0 → (2 : ZMod 60) * x = 0 → x = 30 := by decide
  have hJ : IsEssential J := by
    refine isEssential_iff.mpr ⟨fun h0 ↦ (by decide : (2 : ZMod 60) ≠ 0)
      ((mem_bot (ZMod 60)).mp (h0 ▸ subset_span (Set.mem_singleton 2))), fun I hI hJI ↦ ?_⟩
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra! h; exact hI (eq_bot_iff.mpr fun x hx ↦ (mem_bot (ZMod 60)).mpr (h x hx))
    obtain ⟨x, hxI, hx0⟩ := hex
    by_cases h2x : (2 : ZMod 60) * x = 0
    · have hx30 : x = 30 := hmul x hx0 h2x
      have h30J : (30 : ZMod 60) ∈ J := mem_span_singleton_comm.mpr ⟨15, by decide⟩
      exact (by decide : (30 : ZMod 60) ≠ 0)
        ((mem_bot (ZMod 60)).mp (hJI ▸ (mem_inf (ZMod 60)).mpr ⟨h30J, hx30 ▸ hxI⟩))
    · have h2xJ : (2 : ZMod 60) * x ∈ J := mem_span_singleton_comm.mpr ⟨x, rfl⟩
      exact h2x ((mem_bot (ZMod 60)).mp
        (hJI ▸ (mem_inf (ZMod 60)).mpr ⟨h2xJ, I.mul_mem_left 2 x hxI⟩))
  have hmap : J.map π₁ = TwoSidedIdeal.span {(2 : ZMod 30)} := by
    refine le_antisymm ?_ (span_le.mpr (Set.singleton_subset_iff.mpr
      (subset_span ⟨2, subset_span (Set.mem_singleton 2), by decide⟩)))
    rw [map, span_le]; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := mem_span_singleton_comm.mp hx
    rw [map_mul, show π₁ 2 = 2 by decide]
    exact mem_span_singleton_comm.mpr ⟨π₁ k, rfl⟩
  exact ⟨by decide, ZMod.castHom_surjective _, ZMod.castHom_surjective _, hJ, hJ.isMIdeal, hmap,
    hmap ▸ not_isMIdeal_span_two_zmod30⟩

/-- Subdirect product counterexample in `ZMod 30`: under `ZMod 30 →+* ZMod 2 × ZMod 3 × ZMod 5`,
`(2)` projects onto the `M`-ideals `⊥`, `⊤`, `⊤`, yet `(2)` is not an `M`-ideal of `ZMod 30`. -/
theorem subdirect_zmod30_projections_isMIdeal_not_isMIdeal :
    let J : TwoSidedIdeal (ZMod 30) := TwoSidedIdeal.span {(2 : ZMod 30)}
    let π₂ : ZMod 30 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 30) (ZMod 2)
    let π₃ : ZMod 30 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 30) (ZMod 3)
    let π₅ : ZMod 30 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 30) (ZMod 5)
    Function.Injective (fun x : ZMod 30 ↦ (π₂ x, π₃ x, π₅ x)) ∧
      J.map π₂ = ⊥ ∧ J.map π₃ = ⊤ ∧ J.map π₅ = ⊤ ∧
      IsMIdeal (J.map π₂) ∧ IsMIdeal (J.map π₃) ∧ IsMIdeal (J.map π₅) ∧ ¬ IsMIdeal J := by
  intro J π₂ π₃ π₅
  have hπ₂ : J.map π₂ = ⊥ := by
    rw [eq_bot_iff, map, span_le]; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := mem_span_singleton_comm.mp hx
    exact (mem_bot (ZMod 2)).mpr (by rw [map_mul, show π₂ 2 = 0 by decide, zero_mul])
  have hπ₃ : J.map π₃ = ⊤ := eq_top _ <| (by decide : (2 : ZMod 3) * 2 = 1) ▸
    (J.map π₃).mul_mem_right 2 2 (subset_span ⟨2, subset_span (Set.mem_singleton 2), by decide⟩)
  have hπ₅ : J.map π₅ = ⊤ := eq_top _ <| (by decide : (2 : ZMod 5) * 3 = 1) ▸
    (J.map π₅).mul_mem_right 2 3 (subset_span ⟨2, subset_span (Set.mem_singleton 2), by decide⟩)
  exact ⟨by decide, hπ₂, hπ₃, hπ₅, hπ₂ ▸ isMIdeal_bot, hπ₃ ▸ isMIdeal_top, hπ₅ ▸ isMIdeal_top,
    not_isMIdeal_span_two_zmod30⟩

/-- Concrete witness in `ZMod 90`: the principal ideal `(2)` is not an `M`-ideal, as witnessed
by the ideals `(9)` and `(5)`. -/
theorem not_isMIdeal_span_two_zmod90 : ¬ IsMIdeal (TwoSidedIdeal.span {(2 : ZMod 90)}) :=
  not_isMIdeal_span_of_witnesses 2 9 5 45 18 10 (by decide) (by decide) (by decide)
    ⟨⟨5, by decide⟩, ⟨9, by decide⟩⟩ ⟨⟨9, by decide⟩, ⟨2, by decide⟩⟩
    ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩ fun x ha hb hc ↦ by
    calc x = (10 : ZMod 90) * x + 2 * ((18 : ZMod 90) * x) - (45 : ZMod 90) * x := by ring
      _ = 0 := by
        rw [mul_eq_zero_of_dvd (by decide) hb, mul_eq_zero_of_dvd (by decide) hc,
          mul_eq_zero_of_dvd (by decide) ha]; ring

end SubdirectCounterexamples

/-! ### 4. Direct-summand ideals and Zorn existence of proper M-ideals -/

section DirectSummandZorn
variable {R : Type*} [Ring R]

/-- Any two-sided identity element `e` of a two-sided ideal `I` in a unital ring `R` is a central
idempotent generating `I` with complementary ideal `span {1 - e}`. -/
theorem isCentral_idempotent_of_identity_mem {I : TwoSidedIdeal R} {e : R} (heI : e ∈ I)
    (he : ∀ x ∈ I, e * x = x ∧ x * e = x) :
    e ∈ Set.center R ∧ IsIdempotentElem e ∧
      I = TwoSidedIdeal.span {e} ∧ IsCompl I (TwoSidedIdeal.span {1 - e}) := by
  have hidem : IsIdempotentElem e := (he e heI).1
  have hcomm (r : R) : r * e = e * r := by
    rw [← (he (r * e) (I.mul_mem_left r e heI)).1, ← _root_.mul_assoc,
      (he (e * r) (I.mul_mem_right e r heI)).2]
  have hspan : I = TwoSidedIdeal.span {e} := le_antisymm
    (fun x hx ↦ (he x hx).1 ▸
      (TwoSidedIdeal.span {e}).mul_mem_right e x (subset_span (Set.mem_singleton e)))
    (span_le.mpr (Set.singleton_subset_iff.mpr heI))
  have hkill : ∀ y ∈ TwoSidedIdeal.span {(1 - e : R)}, e * y = 0 := fun y hy ↦ by
    induction hy using TwoSidedIdeal.span_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz, mul_sub, mul_one, hidem.eq, sub_self]
    | zero => exact mul_zero e
    | add _ _ _ _ ihu ihv => rw [mul_add, ihu, ihv, add_zero]
    | neg _ _ ihu => rw [mul_neg, ihu, neg_zero]
    | left_absorb a _ _ ihu => rw [← _root_.mul_assoc, ← hcomm a, _root_.mul_assoc, ihu, mul_zero]
    | right_absorb _ _ _ ihu => rw [← _root_.mul_assoc, ihu, zero_mul]
  refine ⟨Subring.coe_center R ▸ Subring.mem_center_iff.mpr hcomm, hidem, hspan,
    disjoint_iff.mpr (eq_bot_iff.mpr fun x hx ↦ ?_), codisjoint_iff.mpr (eq_top _ ?_)⟩
  · rcases (mem_inf R).mp hx with ⟨hxI, hx1e⟩
    exact (mem_bot R).mpr (by rw [← (he x hxI).1, hkill x hx1e])
  · have hmem : e + (1 - e) ∈ I ⊔ TwoSidedIdeal.span {(1 - e : R)} :=
      (I ⊔ _).add_mem (mem_sup_left heI) (mem_sup_right (subset_span (Set.mem_singleton (1 - e))))
    rwa [add_sub_cancel] at hmem

/-- A two-sided ideal `I` of a unital ring `R` is a direct summand (`∃ J, IsCompl I J`) iff `I`
possesses a two-sided identity element `e ∈ I`. -/
theorem exists_isCompl_iff_exists_identity {I : TwoSidedIdeal R} :
    (∃ J : TwoSidedIdeal R, IsCompl I J) ↔ ∃ e ∈ I, ∀ x ∈ I, e * x = x ∧ x * e = x := by
  refine ⟨?_, fun ⟨e, heI, he⟩ ↦ ⟨_, (isCentral_idempotent_of_identity_mem heI he).2.2.2⟩⟩
  rintro ⟨J, hIJ⟩
  rcases mem_sup.mp (hIJ.codisjoint.eq_top ▸ mem_top R : (1 : R) ∈ I ⊔ J) with ⟨e, heI, f, hfJ, hef⟩
  refine ⟨e, heI, fun x hxI ↦ ⟨?_, ?_⟩⟩
  · have hfx : f * x = 0 := (mem_bot R).mp <| hIJ.disjoint.eq_bot ▸ (mem_inf R).mpr ⟨by
      rw [eq_sub_iff_add_eq'.mpr hef, sub_mul, one_mul]
      exact I.sub_mem hxI (I.mul_mem_left e x hxI), J.mul_mem_right f x hfJ⟩
    rw [show e * x = (e + f) * x - f * x by rw [add_mul, add_sub_cancel_right], hef, one_mul, hfx,
      sub_zero]
  · have hxf : x * f = 0 := (mem_bot R).mp <| hIJ.disjoint.eq_bot ▸ (mem_inf R).mpr ⟨by
      rw [eq_sub_iff_add_eq'.mpr hef, mul_sub, mul_one]
      exact I.sub_mem hxI (I.mul_mem_right x e hxI), J.mul_mem_left x f hfJ⟩
    rw [show x * e = x * (e + f) - x * f by rw [mul_add, add_sub_cancel_right], hef, mul_one, hxf,
      sub_zero]

/-- If a proper two-sided ideal `I ≠ ⊤` of a unital ring `R` is not a direct summand, Zorn's lemma
yields a proper non-summand `M`-ideal `K` containing `I`. -/
theorem exists_le_isMIdeal_not_isCompl_of_not_isCompl {I : TwoSidedIdeal R} (hItop : I ≠ ⊤)
    (hInot : ¬ ∃ J : TwoSidedIdeal R, IsCompl I J) :
    ∃ K : TwoSidedIdeal R, I ≤ K ∧ K ≠ ⊤ ∧ IsMIdeal K ∧ ¬ ∃ J : TwoSidedIdeal R, IsCompl K J := by
  let 𝒞 : Set (TwoSidedIdeal R) := {K | I ≤ K ∧ K ≠ ⊤ ∧ ¬ ∃ J : TwoSidedIdeal R, IsCompl K J}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒞, ∀ z ∈ c, z ≤ ub := fun c hcsub hch ↦ by
    by_cases hcne : c.Nonempty
    · obtain ⟨K₀, hK₀⟩ := hcne
      let U : TwoSidedIdeal R := mk' {x : R | ∃ K ∈ c, x ∈ K} ⟨K₀, hK₀, K₀.zero_mem⟩
        (fun ⟨K₁, hK₁, hx₁⟩ ⟨K₂, hK₂, hy₂⟩ ↦
          let ⟨K₃, hK₃, h13, h23⟩ := hch.directedOn K₁ hK₁ K₂ hK₂
          ⟨K₃, hK₃, K₃.add_mem (h13 hx₁) (h23 hy₂)⟩)
        (fun ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.neg_mem hx⟩)
        (fun {r x} ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.mul_mem_left r x hx⟩)
        (fun {x r} ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.mul_mem_right x r hx⟩)
      have hmemU (x : R) : x ∈ U ↔ ∃ K ∈ c, x ∈ K := mem_mk' _ _ _ _ _ _ x
      have hzU : ∀ z ∈ c, z ≤ U := fun z hz x hx ↦ (hmemU x).mpr ⟨z, hz, hx⟩
      refine ⟨U, ⟨(hcsub hK₀).1.trans (hzU K₀ hK₀), fun hUtop ↦ ?_, fun hUcompl ↦ ?_⟩, hzU⟩
      · obtain ⟨K, hKc, h1K⟩ := (hmemU 1).mp (hUtop ▸ mem_top R)
        exact (hcsub hKc).2.1 (eq_top K h1K)
      · obtain ⟨e, heU, he⟩ := exists_isCompl_iff_exists_identity.mp hUcompl
        obtain ⟨K, hKc, heK⟩ := (hmemU e).mp heU
        exact (hcsub hKc).2.2 (exists_isCompl_iff_exists_identity.mpr
          ⟨e, heK, fun x hxK ↦ he x (hzU K hKc hxK)⟩)
    · exact ⟨I, ⟨le_rfl, hItop, hInot⟩, fun z hz ↦ False.elim (hcne ⟨z, hz⟩)⟩
  obtain ⟨K, hK⟩ := zorn_le₀ 𝒞 hchain; rcases hK.1 with ⟨hIK, hKtop, hKnot⟩
  refine ⟨K, hIK, hKtop, isMIdeal_iff_two'.mpr fun I₁ I₂ h₁₂ _ _ hKL ↦ ?_, hKnot⟩
  set L := I₁ ⊓ I₂
  have hKL_mem : K ⊔ L ∈ 𝒞 := by
    refine ⟨hIK.trans le_sup_left, fun htop ↦ hKnot ⟨L, disjoint_iff.mpr hKL,
      codisjoint_iff.mpr htop⟩, fun ⟨M, hM⟩ ↦ hKnot ⟨L ⊔ M,
        disjoint_iff.mpr (eq_bot_iff.mpr fun x hx ↦ ?_),
        codisjoint_iff.mpr (by rw [← sup_assoc]; exact hM.codisjoint.eq_top)⟩⟩
    rcases (mem_inf R).mp hx with ⟨hxK, hxLM⟩; rcases mem_sup.mp hxLM with ⟨l, hlL, m, hmM, rfl⟩
    have hm0 : m = 0 := (mem_bot R).mp <| hM.disjoint.eq_bot ▸ (mem_inf R).mpr
      ⟨add_sub_cancel_left l m ▸ (K ⊔ L).sub_mem (mem_sup_left hxK) (mem_sup_right hlL), hmM⟩
    rw [hm0, add_zero] at hxK ⊢; exact hKL ▸ (mem_inf R).mpr ⟨hxK, hlL⟩
  exact h₁₂ (le_bot_iff.mp ((le_inf (le_sup_right.trans (hK.2 hKL_mem le_sup_left))
    le_rfl).trans_eq hKL))

/-- Every proper two-sided ideal `I ≠ ⊤` of a unital ring `R` is either a direct summand (with a
two-sided identity element) or contained in a proper `M`-ideal of `R`. -/
theorem isCompl_or_exists_le_proper_isMIdeal {I : TwoSidedIdeal R} (hItop : I ≠ ⊤) :
    ((∃ J : TwoSidedIdeal R, IsCompl I J) ∧ (∃ e ∈ I, ∀ x ∈ I, e * x = x ∧ x * e = x)) ∨
      ∃ K : TwoSidedIdeal R, I ≤ K ∧ K ≠ ⊤ ∧ IsMIdeal K := by
  by_cases h : ∃ J : TwoSidedIdeal R, IsCompl I J
  · exact Or.inl ⟨h, exists_isCompl_iff_exists_identity.mp h⟩
  · obtain ⟨K, hIK, hKtop, hKm, _⟩ := exists_le_isMIdeal_not_isCompl_of_not_isCompl hItop h
    exact Or.inr ⟨K, hIK, hKtop, hKm⟩

end DirectSummandZorn

section DirectedZornRemark

private theorem mem_sSup_of_directedOn {R : Type*} [NonUnitalNonAssocRing R]
    {𝒟 : Set (TwoSidedIdeal R)} (h𝒟ne : 𝒟.Nonempty) (h𝒟dir : DirectedOn (· ≤ ·) 𝒟)
    {x : R} : x ∈ sSup 𝒟 ↔ ∃ K ∈ 𝒟, x ∈ K := by
  obtain ⟨K₀, hK₀⟩ := h𝒟ne
  let U : TwoSidedIdeal R := mk' {y : R | ∃ K ∈ 𝒟, y ∈ K} ⟨K₀, hK₀, K₀.zero_mem⟩
    (fun ⟨K₁, hK₁, hx₁⟩ ⟨K₂, hK₂, hy₂⟩ ↦
      let ⟨K₃, hK₃, h13, h23⟩ := h𝒟dir K₁ hK₁ K₂ hK₂
      ⟨K₃, hK₃, K₃.add_mem (h13 hx₁) (h23 hy₂)⟩)
    (fun ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.neg_mem hx⟩)
    (fun {r y} ⟨K, hK, hy⟩ ↦ ⟨K, hK, K.mul_mem_left r y hy⟩)
    (fun {y r} ⟨K, hK, hy⟩ ↦ ⟨K, hK, K.mul_mem_right y r hy⟩)
  have hmemU (y : R) : y ∈ U ↔ ∃ K ∈ 𝒟, y ∈ K := mem_mk' _ _ _ _ _ _ y
  have hsSup : sSup 𝒟 = U := le_antisymm
    (sSup_le fun K hK y hy ↦ (hmemU y).mpr ⟨K, hK, hy⟩)
    fun y hy ↦ let ⟨K, hK, hyK⟩ := (hmemU y).mp hy; le_sSup hK hyK
  rw [hsSup]; exact hmemU x

/-- The supremum (directed union) of a nonempty upwardly directed family of `M`-ideals in any
(not necessarily unital or associative) ring is an `M`-ideal. -/
theorem isMIdeal_sSup_of_directedOn {R : Type*} [NonUnitalNonAssocRing R]
    {𝒟 : Set (TwoSidedIdeal R)} (h𝒟ne : 𝒟.Nonempty) (h𝒟dir : DirectedOn (· ≤ ·) 𝒟)
    (h𝒟m : ∀ K ∈ 𝒟, IsMIdeal K) : IsMIdeal (sSup 𝒟) := by
  refine isMIdeal_iff_two'.mpr fun I₁ I₂ h₁₂ hU₁ hU₂ ↦ ?_
  have exists_ne_zero {A : TwoSidedIdeal R} (hA : A ≠ ⊥) : ∃ x ∈ A, x ≠ 0 := by
    by_contra! h
    exact hA (eq_bot_iff.mpr fun x hx ↦ (mem_bot R).mpr (h x hx))
  obtain ⟨x₁, hx₁, hx₁0⟩ := exists_ne_zero hU₁
  obtain ⟨x₂, hx₂, hx₂0⟩ := exists_ne_zero hU₂
  obtain ⟨K₁, hK₁, hx₁K⟩ := (mem_sSup_of_directedOn h𝒟ne h𝒟dir).mp ((mem_inf R).mp hx₁).1
  obtain ⟨K₂, hK₂, hx₂K⟩ := (mem_sSup_of_directedOn h𝒟ne h𝒟dir).mp ((mem_inf R).mp hx₂).1
  obtain ⟨K₃, hK₃, h13, h23⟩ := h𝒟dir K₁ hK₁ K₂ hK₂
  have hK₃I₁ : K₃ ⊓ I₁ ≠ ⊥ := fun h0 ↦
    hx₁0 ((mem_bot R).mp (h0 ▸ (mem_inf R).mpr ⟨h13 hx₁K, ((mem_inf R).mp hx₁).2⟩))
  have hK₃I₂ : K₃ ⊓ I₂ ≠ ⊥ := fun h0 ↦
    hx₂0 ((mem_bot R).mp (h0 ▸ (mem_inf R).mpr ⟨h23 hx₂K, ((mem_inf R).mp hx₂).2⟩))
  have hK₃m := (h𝒟m K₃ hK₃).inf_ne_bot h₁₂ hK₃I₁ hK₃I₂
  exact fun h0 ↦ hK₃m (le_bot_iff.mp ((inf_le_inf_right (I₁ ⊓ I₂) (le_sSup hK₃)).trans_eq h0))

/-- Every proper `M`-ideal `I ≠ ⊤` of a unital ring `R` is contained in a maximal proper
`M`-ideal of `R`. -/
theorem exists_maximal_proper_isMIdeal_of_ne_top {R : Type*} [Ring R] {I : TwoSidedIdeal R}
    (hItop : I ≠ ⊤) (hIm : IsMIdeal I) :
    ∃ K : TwoSidedIdeal R, I ≤ K ∧ K ≠ ⊤ ∧ IsMIdeal K ∧
      ∀ M : TwoSidedIdeal R, K ≤ M → M ≠ ⊤ → IsMIdeal M → M = K := by
  let 𝒞 : Set (TwoSidedIdeal R) := {K | I ≤ K ∧ K ≠ ⊤ ∧ IsMIdeal K}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒞, ∀ z ∈ c, z ≤ ub := fun c hcsub hch ↦ by
    by_cases hcne : c.Nonempty
    · obtain ⟨K₀, hK₀⟩ := hcne
      refine ⟨sSup c, ⟨(hcsub hK₀).1.trans (le_sSup hK₀), fun htop ↦ ?_,
        isMIdeal_sSup_of_directedOn ⟨K₀, hK₀⟩ hch.directedOn fun K hK ↦ (hcsub hK).2.2⟩,
        fun z hz ↦ le_sSup hz⟩
      obtain ⟨K, hKc, h1K⟩ :=
        (mem_sSup_of_directedOn ⟨K₀, hK₀⟩ hch.directedOn (x := (1 : R))).mp (htop ▸ mem_top R)
      exact (hcsub hKc).2.1 (eq_top K h1K)
    · exact ⟨I, ⟨le_rfl, hItop, hIm⟩, fun z hz ↦ False.elim (hcne ⟨z, hz⟩)⟩
  obtain ⟨K, ⟨hIK, hKtop, hKm⟩, hKmax⟩ := zorn_le₀ 𝒞 hchain
  exact ⟨K, hIK, hKtop, hKm, fun M hKM hMtop hMm ↦
    le_antisymm (hKmax ⟨hIK.trans hKM, hMtop, hMm⟩ hKM) hKM⟩

end DirectedZornRemark

/-! ### 5. Characterization of finite direct sums of simple rings -/

section DirectSumSimpleRings
universe u

/-- In the simple ring `ℚ`, `(⊥ : TwoSidedIdeal ℚ)` is trivially an `M`-ideal with `⊥ ≠ ⊤`, yet
it is neither a minimal ideal (`¬ IsAtom ⊥`) nor a simple non-unital ring. This explains why
`I ≠ ⊥` is imposed in `Theorem \ref{dss}(1)–(2)` (following §2, lines 115–116, where the zero
ideal `(0)` is excluded from proper ideals). -/
theorem bot_proper_isMIdeal_not_isAtom_rat :
    (⊥ : TwoSidedIdeal ℚ) ≠ ⊤ ∧ IsMIdeal (⊥ : TwoSidedIdeal ℚ) ∧ ¬ IsAtom (⊥ : TwoSidedIdeal ℚ) ∧
      ¬ IsSimpleRing (⊥ : TwoSidedIdeal ℚ).toNonUnitalSubring ∧ IsSimpleRing ℚ := by
  refine ⟨bot_ne_top, isMIdeal_bot, fun h ↦ h.1 rfl, fun _ ↦ ?_, DivisionRing.isSimpleRing ℚ⟩
  have hsub : Subsingleton (⊥ : TwoSidedIdeal ℚ).toNonUnitalSubring := ⟨fun a b ↦ Subtype.ext <|
    ((mem_bot ℚ).mp (mem_toNonUnitalSubring.mp a.2)).trans
      ((mem_bot ℚ).mp (mem_toNonUnitalSubring.mp b.2)).symm⟩
  exact @false_of_nontrivial_of_subsingleton _ inferInstance hsub

section Helpers
variable {R : Type*} [Ring R]

private theorem isSimpleRing_subring_of_isAtom_of_isCompl {I J : TwoSidedIdeal R}
    (hAtom : IsAtom I) (hIJ : IsCompl I J) : IsSimpleRing I.toNonUnitalSubring := by
  obtain ⟨e, heI, he⟩ := exists_isCompl_iff_exists_identity.mp ⟨J, hIJ⟩
  have : Nontrivial I.toNonUnitalSubring := ⟨⟨⟨e, mem_toNonUnitalSubring.mpr heI⟩, 0, fun h0 ↦ by
    have he0 : e = 0 := congrArg Subtype.val h0
    exact hAtom.ne_bot (eq_bot_iff.mpr fun x hx ↦
      (mem_bot R).mpr (by rw [← (he x hx).1, he0, zero_mul]))⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun L ↦ ?_
  let K : TwoSidedIdeal R := mk'
    {x : R | ∃ hx : x ∈ I.toNonUnitalSubring, (⟨x, hx⟩ : I.toNonUnitalSubring) ∈ L}
    ⟨I.toNonUnitalSubring.zero_mem, L.zero_mem⟩
    (fun ⟨hx, hxL⟩ ⟨hy, hyL⟩ ↦ ⟨I.toNonUnitalSubring.add_mem hx hy, L.add_mem hxL hyL⟩)
    (fun ⟨hx, hxL⟩ ↦ ⟨I.toNonUnitalSubring.neg_mem hx, L.neg_mem hxL⟩)
    (fun {r x} ⟨hx, hxL⟩ ↦ by
      have hrx := mem_toNonUnitalSubring.mpr (I.mul_mem_left r x (mem_toNonUnitalSubring.mp hx))
      have hre := mem_toNonUnitalSubring.mpr (I.mul_mem_left r e heI)
      have heq : (⟨r * x, hrx⟩ : I.toNonUnitalSubring) = ⟨r * e, hre⟩ * ⟨x, hx⟩ :=
        Subtype.ext (by change r * x = (r * e) * x; rw [_root_.mul_assoc,
          (he x (mem_toNonUnitalSubring.mp hx)).1])
      exact ⟨hrx, heq ▸ L.mul_mem_left _ _ hxL⟩)
    (fun {x r} ⟨hx, hxL⟩ ↦ by
      have hxr := mem_toNonUnitalSubring.mpr (I.mul_mem_right x r (mem_toNonUnitalSubring.mp hx))
      have her := mem_toNonUnitalSubring.mpr (I.mul_mem_right e r heI)
      have heq : (⟨x * r, hxr⟩ : I.toNonUnitalSubring) = ⟨x, hx⟩ * ⟨e * r, her⟩ :=
        Subtype.ext (by change x * r = x * (e * r); rw [← _root_.mul_assoc,
          (he x (mem_toNonUnitalSubring.mp hx)).2])
      exact ⟨hxr, heq ▸ L.mul_mem_right _ _ hxL⟩)
  have hmemK (x : R) : x ∈ K ↔
      ∃ hx : x ∈ I.toNonUnitalSubring, (⟨x, hx⟩ : I.toNonUnitalSubring) ∈ L := mem_mk' _ _ _ _ _ _ x
  rcases hAtom.le_iff.mp (fun x hx ↦ mem_toNonUnitalSubring.mp ((hmemK x).mp hx).1 : K ≤ I) with
    hK0 | hKeq
  · exact Or.inl <| eq_bot_iff.mpr fun y hyL ↦
      (mem_bot _).mpr (Subtype.ext ((mem_bot R).mp (hK0 ▸ (hmemK y.1).mpr ⟨y.2, hyL⟩)))
  · exact Or.inr <| eq_top_iff.mpr fun y _ ↦
      ((hmemK y.1).mp (hKeq.symm ▸ mem_toNonUnitalSubring.mp y.2)).2
private theorem isAtom_of_isMaximal_isCompl {M A : TwoSidedIdeal R}
    (hM : M.IsMaximal) (hMA : IsCompl M A) : IsAtom A := by
  refine ⟨fun hA0 ↦ hM.ne_top (by simpa [hA0] using hMA.codisjoint.eq_top), fun B hBA ↦ ?_⟩
  rcases eq_or_lt_of_le (le_sup_left : M ≤ M ⊔ B) with hMB | hlt
  · exact le_bot_iff.mp ((le_inf (le_sup_right.trans_eq hMB.symm) hBA.le).trans_eq
      hMA.disjoint.eq_bot)
  · have hmod := TwoSidedIdeal.sup_inf_assoc_of_le M hBA.le
    rw [sup_comm, hM.out.2 (M ⊔ B) hlt, top_inf_eq, hMA.disjoint.eq_bot, sup_bot_eq] at hmod
    exact False.elim (hBA.ne hmod.symm)
private theorem isMaximal_of_isAtom_isCompl {A M : TwoSidedIdeal R}
    (hA : IsAtom A) (hAM : IsCompl A M) : M.IsMaximal := by
  rw [isMaximal_iff]
  refine ⟨fun hMtop ↦ hA.ne_bot (by simpa [hMtop] using hAM.disjoint.eq_bot), fun K hMK ↦ ?_⟩
  rcases hA.le_iff.mp (inf_le_right : K ⊓ A ≤ A) with hKA0 | hKAeq
  · have hmod := TwoSidedIdeal.sup_inf_assoc_of_le A hMK.le
    rw [sup_comm M A, hAM.codisjoint.eq_top, top_inf_eq, inf_comm A K, hKA0, sup_bot_eq] at hmod
    exact False.elim (hMK.ne hmod.symm)
  · exact top_le_iff.mp (hAM.codisjoint.eq_top ▸ sup_le (hKAeq ▸ inf_le_left) hMK.le)
private theorem exists_supIndep_subset_of_atoms (s₀ : Finset (TwoSidedIdeal R))
    (hs₀ : ∀ A ∈ s₀, IsAtom A) : ∃ s ⊆ s₀, s.SupIndep id ∧ s.sup id = s₀.sup id := by
  classical
  induction s₀ using Finset.induction with
  | empty => exact ⟨∅, Finset.Subset.refl ∅, Finset.supIndep_empty id, rfl⟩
  | @insert A t _ ih =>
    obtain ⟨s, hst, hsind, hssup⟩ := ih fun B hB ↦ hs₀ B (Finset.mem_insert_of_mem hB)
    rcases (hs₀ A (Finset.mem_insert_self A t)).le_iff.mp (inf_le_left : A ⊓ s.sup id ≤ A) with
      hdisj | hle
    · exact ⟨insert A s, Finset.insert_subset_insert A hst,
        hsind.insert (disjoint_iff.mpr hdisj), by simp only [Finset.sup_insert, hssup]⟩
    · refine ⟨s, hst.trans (Finset.subset_insert A t), hsind, ?_⟩
      simp only [Finset.sup_insert, id_eq, ← hssup]
      exact (sup_eq_right.mpr (inf_eq_left.mp hle)).symm
private noncomputable def ringEquivQuotientBot : R ≃+* R ⧸ (⊥ : TwoSidedIdeal R) :=
  have hker : ker (NonUnitalRingHom.id R) = ⊥ := by ext x; simp [mem_ker, mem_bot]
  ((quotEquivOfEq hker.symm).trans
    (quotientKerEquivOfSurjective (NonUnitalRingHom.id R) Function.surjective_id)).symm
end Helpers
/-- Equivalence of the direct-summand condition on nonzero proper `M`-ideals, the simple-summand
condition on nonzero proper `M`-ideals, the direct-summand condition on proper ideals, isomorphism
to a finite direct product of simple unital rings, and internal finite direct sum of minimal
ideals. -/
theorem tfae_directSum_simpleRings (R : Type u) [Ring R] :
    List.TFAE
      [∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I → ∃ J : TwoSidedIdeal R, IsCompl I J,
       ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
         IsAtom I ∧ IsSimpleRing I.toNonUnitalSubring ∧ ∃ J : TwoSidedIdeal R, IsCompl I J,
       ∀ I : TwoSidedIdeal R, I ≠ ⊤ → ∃ J : TwoSidedIdeal R, IsCompl I J,
       ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
         Nonempty (R ≃+* ∀ i, S i),
       ∃ s : Finset (TwoSidedIdeal R),
         (∀ J ∈ s, IsAtom J ∧ IsSimpleRing J.toNonUnitalSubring) ∧
         s.SupIndep id ∧ s.sup id = ⊤] := by
  classical
  have h21 (h2 : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
      IsAtom I ∧ IsSimpleRing I.toNonUnitalSubring ∧ ∃ J : TwoSidedIdeal R, IsCompl I J) :
      ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
        ∃ J : TwoSidedIdeal R, IsCompl I J :=
    fun I hb ht hm ↦ (h2 I hb ht hm).2.2
  have h13 (h1 : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
      ∃ J : TwoSidedIdeal R, IsCompl I J) :
      ∀ I : TwoSidedIdeal R, I ≠ ⊤ → ∃ J : TwoSidedIdeal R, IsCompl I J := fun I hItop ↦
    by_contra fun hInot ↦
      let ⟨K, _, hKtop, hKm, hKnot⟩ := exists_le_isMIdeal_not_isCompl_of_not_isCompl hItop hInot
      hKnot (h1 K (fun hKbot ↦ hKnot ⟨⊤, by rw [hKbot]; exact isCompl_bot_top⟩) hKtop hKm)
  have h35 (h3 : ∀ I : TwoSidedIdeal R, I ≠ ⊤ → ∃ J : TwoSidedIdeal R, IsCompl I J) :
      ∃ s : Finset (TwoSidedIdeal R),
        (∀ J ∈ s, IsAtom J ∧ IsSimpleRing J.toNonUnitalSubring) ∧ s.SupIndep id ∧ s.sup id = ⊤ := by
    have hsoc : sSup {A : TwoSidedIdeal R | IsAtom A} = ⊤ := by_contra fun hne ↦ by
      obtain ⟨M, hMmax, hsocM⟩ := exists_le_isMaximal hne
      obtain ⟨A, hMA⟩ := h3 M hMmax.ne_top
      have hA : IsAtom A := isAtom_of_isMaximal_isCompl hMmax hMA
      exact hA.ne_bot (le_bot_iff.mp
        ((le_inf ((le_sSup hA).trans hsocM) le_rfl).trans_eq hMA.disjoint.eq_bot))
    obtain ⟨s₀, hs₀, htop_le⟩ :=
      (isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : TwoSidedIdeal R)).mp isCompactElement_top
        {A : TwoSidedIdeal R | IsAtom A} (hsoc ▸ le_rfl)
    obtain ⟨s, hss₀, hsind, hssup⟩ := exists_supIndep_subset_of_atoms s₀ fun A hA ↦ hs₀ hA
    have hstop : s.sup id = ⊤ := hssup.trans (top_le_iff.mp htop_le)
    refine ⟨s, fun J hJ ↦ ?_, hsind, hstop⟩
    have hJatom : IsAtom J := hs₀ (hss₀ hJ)
    refine ⟨hJatom, isSimpleRing_subring_of_isAtom_of_isCompl hJatom
      ⟨Finset.supIndep_iff_disjoint_erase.mp hsind J hJ, codisjoint_iff.mpr ?_⟩⟩
    change id J ⊔ (s.erase J).sup id = ⊤; rw [← Finset.sup_insert, Finset.insert_erase hJ, hstop]
  have h54 (h5 : ∃ s : Finset (TwoSidedIdeal R),
      (∀ J ∈ s, IsAtom J ∧ IsSimpleRing J.toNonUnitalSubring) ∧ s.SupIndep id ∧ s.sup id = ⊤) :
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
        Nonempty (R ≃+* ∀ i, S i) := by
    rcases h5 with ⟨s, hs_atoms, hsind, hstop⟩
    let n := s.card; let e : Fin n ≃ s := s.equivFin.symm
    let M : Fin n → TwoSidedIdeal R := fun i ↦ (s.erase (e i).1).sup id
    have hcompl (i : Fin n) : IsCompl (e i).1 (M i) :=
      ⟨Finset.supIndep_iff_disjoint_erase.mp hsind (e i).1 (e i).2, codisjoint_iff.mpr <| by
        change id (e i).1 ⊔ M i = ⊤; rw [← Finset.sup_insert, Finset.insert_erase (e i).2, hstop]⟩
    have hmax (i : Fin n) : (M i).IsMaximal :=
      isMaximal_of_isAtom_isCompl (hs_atoms (e i).1 (e i).2).1 (hcompl i)
    have hpair : Pairwise fun i j ↦ M i ⊔ M j = ⊤ := fun i j hij ↦ by
      have hne : (e i).1 ≠ (e j).1 := fun heq ↦ hij (e.injective (Subtype.ext heq))
      have hle : (e i).1 ≤ M j := Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨hne, (e i).2⟩)
      have htop_i : M i ⊔ (e i).1 = ⊤ := by rw [sup_comm]; exact (hcompl i).codisjoint.eq_top
      exact top_le_iff.mp (htop_i.symm.trans_le (sup_le_sup_left hle (M i)))
    have hinf : (⨅ i : Fin n, M i) = ⊥ := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · have : IsEmpty (Fin n) := hn0 ▸ Fin.isEmpty
        simp [show (⊤ : TwoSidedIdeal R) = ⊥ by simpa [Finset.card_eq_zero.mp hn0] using hstop.symm]
      · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hnpos
        have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
        have hiInf : (⨅ i : Fin n, M i) = Finset.univ.inf' huniv M :=
          le_antisymm (Finset.le_inf' huniv _ fun i _ ↦ iInf_le M i)
            (le_iInf fun i ↦ Finset.inf'_le M (Finset.mem_univ i))
        rw [hiInf, ← hsind.sup_inf' huniv (fun i _ ↦ Finset.erase_subset _ s)]
        have hemp : (Finset.univ.inf' huniv fun i : Fin n ↦ s.erase (e i).1) = ∅ := by
          ext J
          simp only [Finset.mem_inf', Finset.mem_univ, true_implies, Finset.notMem_empty, iff_false]
          intro hall; obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
          have hJs : J ∈ s := Finset.erase_subset _ s (hall i₀)
          let j : Fin n := e.symm ⟨J, hJs⟩
          have hj : (e j).1 = J := congrArg Subtype.val (e.apply_symm_apply ⟨J, hJs⟩)
          exact Finset.notMem_erase J s (hj ▸ hall j)
        rw [hemp, Finset.sup_empty]
    exact ⟨n, fun i ↦ R ⧸ M i, inferInstance,
      fun i ↦ isMaximal_iff_isSimpleRing_quotient.mp (hmax i),
      ⟨ringEquivQuotientBot.trans
        ((quotEquivOfEq hinf.symm).trans (quotientInfRingEquivPi M hpair))⟩⟩
  have h42 (h4 : ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
      Nonempty (R ≃+* ∀ i, S i)) :
      ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
        IsAtom I ∧ IsSimpleRing I.toNonUnitalSubring ∧ ∃ J : TwoSidedIdeal R, IsCompl I J := by
    rcases h4 with ⟨n, S, hRing, hSimple, ⟨f⟩⟩; intro I hIbot hItop hm
    let φ : TwoSidedIdeal R ≃o (∀ i : Fin n, TwoSidedIdeal (S i)) :=
      f.mapTwoSidedIdeal.trans piIdealOrderIso.symm
    let L : ∀ i : Fin n, TwoSidedIdeal (S i) := φ I
    have hLbot : L ≠ ⊥ := by rwa [← φ.map_bot, φ.injective.ne_iff]
    have hLtop : L ≠ ⊤ := by rwa [← φ.map_top, φ.injective.ne_iff]
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, L j ≠ ⊥ := by by_contra! hall; exact hLbot (funext hall)
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, L i ≠ ⊤ := by by_contra! hall; exact hLtop (funext hall)
    have hj₀_top : L j₀ = ⊤ := (eq_bot_or_eq_top (L j₀)).resolve_left hj₀
    have hi₀_bot : L i₀ = ⊥ := (eq_bot_or_eq_top (L i₀)).resolve_right hi₀
    have hcard : 2 ≤ Fintype.card (Fin n) :=
      @Fintype.one_lt_card _ _ ⟨⟨i₀, j₀, fun heq ↦ hj₀ (heq ▸ hi₀_bot)⟩⟩
    have : ∀ i : Fin n, Nontrivial (S i) := fun _ ↦ inferInstance
    have hmL : IsMIdeal (piIdealOrderIso L) := by
      have heq : piIdealOrderIso L = f.mapTwoSidedIdeal I :=
        piIdealOrderIso.apply_symm_apply (f.mapTwoSidedIdeal I)
      rwa [heq, isMIdeal_map_orderIso_iff]
    obtain ⟨j, hzero, _⟩ := (isMIdeal_piIdeal_of_exists_eq_bot hcard ⟨i₀, hi₀_bot⟩).mp hmL
    have hjj₀ : j₀ = j := by_contra fun hne ↦ hj₀ (hzero j₀ hne); subst hjj₀
    let L' : ∀ k : Fin n, TwoSidedIdeal (S k) := fun k ↦ if k = j₀ then ⊥ else ⊤
    have hLL' : IsCompl L L' := by
      refine ⟨disjoint_iff.mpr (funext fun k ↦ ?_), codisjoint_iff.mpr (funext fun k ↦ ?_)⟩ <;>
      · by_cases hk : k = j₀
        · subst hk; simp [L', hj₀_top]
        · simp [L', hk, hzero k hk]
    have hICompl : IsCompl I (φ.symm L') :=
      ⟨disjoint_iff.mpr <| φ.injective <| by
        rw [φ.map_inf, φ.apply_symm_apply, φ.map_bot]; exact hLL'.disjoint.eq_bot,
       codisjoint_iff.mpr <| φ.injective <| by
        rw [φ.map_sup, φ.apply_symm_apply, φ.map_top]; exact hLL'.codisjoint.eq_top⟩
    have hLAtom : IsAtom L := ⟨hLbot, fun K hKL ↦ funext fun k ↦ by
      change K k = ⊥; by_cases hk : k = j₀
      · subst hk
        refine (eq_bot_or_eq_top (K k)).resolve_right fun hktop ↦ hKL.ne (funext fun m ↦ ?_)
        by_cases hm_eq : m = k
        · subst hm_eq; rw [hktop, hj₀_top]
        · exact (le_bot_iff.mp ((hKL.le m).trans_eq (hzero m hm_eq))).trans (hzero m hm_eq).symm
      · exact le_bot_iff.mp ((hKL.le k).trans_eq (hzero k hk))⟩
    have hIAtom : IsAtom I := φ.symm_apply_apply I ▸ (φ.symm.isAtom_iff L).mpr hLAtom
    exact ⟨hIAtom, isSimpleRing_subring_of_isAtom_of_isCompl hIAtom hICompl, φ.symm L', hICompl⟩
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h1 ↦ h42 (h54 (h35 (h13 h1))),
      List.isChain_cons_cons.mpr ⟨fun h2 ↦ h13 (h21 h2), List.isChain_cons_cons.mpr
        ⟨fun h3 ↦ h54 (h35 h3), List.isChain_cons_cons.mpr
          ⟨fun h4 ↦ h35 (h13 (h21 (h42 h4))), List.isChain_singleton _⟩⟩⟩⟩)
    fun h5 ↦ h21 (h42 (h54 h5))

/-- Pairwise equivalence between every nonzero proper `M`-ideal of `R` being a direct summand and
`R` being isomorphic to a finite direct product of simple unital rings. -/
theorem forall_proper_isMIdeal_isCompl_iff_exists_ringEquiv_pi_simple {R : Type u} [Ring R] :
    (∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I → ∃ J : TwoSidedIdeal R, IsCompl I J) ↔
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
        Nonempty (R ≃+* ∀ i, S i) :=
  (tfae_directSum_simpleRings R).out 1 4

/-- The non-unital ring `Matrix.FinSuppMatrix ℕ ℚ` of finitely supported countably infinite
matrices over `ℚ` is simple. -/
theorem isSimpleRing_finSuppMatrix_nat_rat : IsSimpleRing (Matrix.FinSuppMatrix ℕ ℚ) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  have hex : ∃ A ∈ I, A ≠ 0 := by
    by_contra! h; exact hI (eq_bot_iff.mpr fun A hA ↦ (mem_bot _).mpr (h A hA))
  obtain ⟨A, hAI, hA0⟩ := hex
  have hnent : ∃ p : ℕ × ℕ, A.entry p.1 p.2 ≠ 0 := by
    by_contra! h; exact hA0 (Matrix.FinSuppMatrix.ext fun i j ↦ h (i, j))
  obtain ⟨⟨i₀, j₀⟩, hentry⟩ := hnent
  have hsingle (i j : ℕ) : Matrix.FinSuppMatrix.single i j (1 : ℚ) ∈ I := by
    have hmul : Matrix.FinSuppMatrix.single i i₀ (A.entry i₀ j₀)⁻¹ * A *
        Matrix.FinSuppMatrix.single j₀ j (1 : ℚ) =
        Matrix.FinSuppMatrix.single i j (1 : ℚ) := by
      have hL : Matrix.FinSuppMatrix.single i i₀ (A.entry i₀ j₀)⁻¹ * A =
          ∑ p ∈ A.toFinsupp.support,
            Matrix.FinSuppMatrix.single i i₀ (A.entry i₀ j₀)⁻¹ *
              Matrix.FinSuppMatrix.single p.1 p.2 (A.entry p.1 p.2) := by
        conv_lhs => rhs; rw [← A.sum_single_eq]
        rw [Finset.mul_sum]
      rw [hL, Finset.sum_mul]
      have hmem : (i₀, j₀) ∈ A.toFinsupp.support := Finsupp.mem_support_iff.mpr hentry
      rw [Finset.sum_eq_single (i₀, j₀)]
      · rw [Matrix.FinSuppMatrix.single_mul_single_same,
          Matrix.FinSuppMatrix.single_mul_single_same, inv_mul_cancel₀ hentry, one_mul]
      · rintro ⟨a, b⟩ _ hne
        rw [Matrix.FinSuppMatrix.single_mul_single]
        split_ifs with ha
        · subst ha
          rw [Matrix.FinSuppMatrix.single_mul_single]
          split_ifs with hb
          · subst hb; exact False.elim (hne rfl)
          · rfl
        · exact zero_mul _
      · intro habs; exact False.elim (habs hmem)
    exact hmul ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hAI)
  refine eq_top_iff.mpr fun B _ ↦ ?_
  rw [← B.sum_single_eq]
  refine sum_mem fun p _ ↦ ?_
  have hmul : Matrix.FinSuppMatrix.single p.1 p.1 (B.entry p.1 p.2) *
      Matrix.FinSuppMatrix.single p.1 p.2 (1 : ℚ) =
      Matrix.FinSuppMatrix.single p.1 p.2 (B.entry p.1 p.2) := by
    rw [Matrix.FinSuppMatrix.single_mul_single_same, mul_one]
  exact hmul ▸ I.mul_mem_left _ _ (hsingle p.1 p.2)

/-- The unitization `Unitization ℚ (Matrix.FinSuppMatrix ℕ ℚ)` has exact ideal lattice
`{⊥, ker fstHom, ⊤}`. -/
theorem eq_bot_or_eq_ker_or_eq_top_unitization_finSuppMatrix
    (J : TwoSidedIdeal (Unitization ℚ (Matrix.FinSuppMatrix ℕ ℚ))) :
    J = ⊥ ∨ J = TwoSidedIdeal.ker (Unitization.fstHom ℚ (Matrix.FinSuppMatrix ℕ ℚ)) ∨
      J = ⊤ := by
  let A := Matrix.FinSuppMatrix ℕ ℚ
  let R := Unitization ℚ A
  let I₀ : TwoSidedIdeal R := TwoSidedIdeal.ker (Unitization.fstHom ℚ A)
  let ι : A →ₙₐ[ℚ] R := Unitization.inrNonUnitalAlgHom ℚ A
  by_cases hJle : J ≤ I₀
  · have hK := isSimpleRing_finSuppMatrix_nat_rat.simple.eq_bot_or_eq_top (J.comap ι)
    rcases hK with hKbot | hKtop
    · left; refine eq_bot_iff.mpr fun z hzJ ↦ (mem_bot R).mpr ?_
      have hzfst : z.fst = 0 := (mem_ker _).mp (hJle hzJ)
      have hzval : z = ((z.snd : A) : R) := Unitization.ext hzfst (Unitization.snd_inr ℚ _).symm
      have hzsnd : z.snd ∈ J.comap ι := (mem_comap ι).mpr (hzval ▸ hzJ)
      rw [hKbot] at hzsnd
      rw [hzval, (mem_bot A).mp hzsnd, Unitization.inr_zero]
    · right; left; refine le_antisymm hJle fun z hzI₀ ↦ ?_
      have hzfst : z.fst = 0 := (mem_ker _).mp hzI₀
      have hzval : z = ((z.snd : A) : R) := Unitization.ext hzfst (Unitization.snd_inr ℚ _).symm
      have hzsnd : z.snd ∈ J.comap ι := hKtop ▸ mem_top A
      exact hzval ▸ (mem_comap ι).mp hzsnd
  · right; right
    have hex : ∃ z ∈ J, z ∉ I₀ := by
      by_contra! h; exact hJle fun z hz ↦ h z hz
    obtain ⟨z, hzJ, hzI₀⟩ := hex
    have hzfst : z.fst ≠ 0 := by simpa [I₀, mem_ker] using hzI₀
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset z.snd.colSupport
    let e : A := Matrix.FinSuppMatrix.single n n (1 : ℚ)
    have hmul0 : z.snd * e = 0 := by
      ext i j
      rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_rowSupport_subset
        (Matrix.FinSuppMatrix.rowSupport_single_subset n n (1 : ℚ)) i j,
        Finset.sum_singleton, Matrix.FinSuppMatrix.entry_eq_zero_of_notMem_colSupport hn i,
        zero_mul, Matrix.FinSuppMatrix.entry_zero]
    have hze : z * (e : R) = ((z.fst • e : A) : R) := by
      ext
      · simp
      · simp [hmul0]
    have hzfe_mem : ((z.fst • e : A) : R) ∈ J := hze ▸ J.mul_mem_right z (e : R) hzJ
    have he_eq : Unitization.inl z.fst⁻¹ * ((z.fst • e : A) : R) = (e : R) := by
      rw [Unitization.inl_mul_inr, smul_smul, inv_mul_cancel₀ hzfst, one_smul]
    have he_mem : (e : R) ∈ J := he_eq ▸ J.mul_mem_left _ _ hzfe_mem
    have he_ne : e ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun M : A ↦ M.entry n n) h0
      simp [e] at h1
    have hK_ne : J.comap ι ≠ ⊥ := fun hbot ↦
      he_ne ((mem_bot A).mp (hbot ▸ (mem_comap ι).mpr he_mem))
    have hK_top : J.comap ι = ⊤ :=
      (isSimpleRing_finSuppMatrix_nat_rat.simple.eq_bot_or_eq_top (J.comap ι)).resolve_left hK_ne
    have hzsnd_mem : (z.snd : R) ∈ J := (mem_comap ι).mp (hK_top ▸ mem_top A)
    have hfst_eq : Unitization.inl z.fst = z - (z.snd : R) :=
      eq_sub_of_add_eq (Unitization.inl_fst_add_inr_snd_eq z)
    have hfst_mem : (Unitization.inl z.fst : R) ∈ J := hfst_eq ▸ J.sub_mem hzJ hzsnd_mem
    have h1_eq : (Unitization.inl z.fst⁻¹ : R) * Unitization.inl z.fst = 1 := by
      rw [← Unitization.inl_mul, inv_mul_cancel₀ hzfst, Unitization.inl_one]
    exact eq_top J (h1_eq ▸ J.mul_mem_left _ _ hfst_mem)

/-- Separating counterexample for `Theorem \ref{dss}` when the direct-summand requirement is
omitted (`paper.tex:643–645`): in `R = Unitization ℚ (Matrix.FinSuppMatrix ℕ ℚ)`, `I₀ = ker fstHom`
is the unique nonzero proper ideal, it is a minimal simple `M`-ideal of `R`, yet neither `I₀` nor
any nonzero proper ideal of `R` is a direct summand. -/
theorem unitized_finSuppMatrix_simple_mIdeal_not_isCompl :
    let R := Unitization ℚ (Matrix.FinSuppMatrix ℕ ℚ)
    let I₀ := TwoSidedIdeal.ker (Unitization.fstHom ℚ (Matrix.FinSuppMatrix ℕ ℚ))
    I₀ ≠ ⊥ ∧ I₀ ≠ ⊤ ∧ IsMIdeal I₀ ∧
      (∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
        IsAtom I ∧ IsSimpleRing I.toNonUnitalSubring) ∧
      ¬ (∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
        ∃ K : TwoSidedIdeal R, IsCompl I K) ∧
      (∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → ¬ ∃ K : TwoSidedIdeal R, IsCompl I K) := by
  intro R I₀
  let A := Matrix.FinSuppMatrix ℕ ℚ
  have hI₀bot : I₀ ≠ ⊥ := fun h0 ↦ by
    let e₀ : A := Matrix.FinSuppMatrix.single 0 0 (1 : ℚ)
    have he₀_mem : (e₀ : R) ∈ I₀ := (mem_ker _).mpr (Unitization.fst_inr ℚ e₀)
    have h0eq : (e₀ : R) = 0 := (mem_bot R).mp (h0 ▸ he₀_mem)
    have h1 : (1 : ℚ) = 0 := by
      simpa [e₀] using congrArg (fun x : R ↦ x.snd.entry 0 0) h0eq
    exact one_ne_zero h1
  have hI₀top : I₀ ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ I₀ := htop ▸ mem_top R
    rw [mem_ker, Unitization.fstHom_apply, Unitization.fst_one] at h1
    exact one_ne_zero h1
  have hI₀atom : IsAtom I₀ := ⟨hI₀bot, fun K hK ↦ by
    rcases eq_bot_or_eq_ker_or_eq_top_unitization_finSuppMatrix K with rfl | rfl | rfl
    · rfl
    · exact False.elim (hK.ne rfl)
    · exact False.elim (hI₀top (top_le_iff.mp hK.le))⟩
  have hI₀m : IsMIdeal I₀ := isMIdeal_of_isAtom hI₀atom
  let e : A ≃+* I₀.toNonUnitalSubring :=
    { toFun := fun a ↦ ⟨(a : R), mem_toNonUnitalSubring.mpr ((mem_ker _).mpr
        (Unitization.fst_inr ℚ a))⟩
      invFun := fun z ↦ z.1.snd
      left_inv := fun a ↦ Unitization.snd_inr ℚ a
      right_inv := fun z ↦ Subtype.ext (Unitization.ext
        ((mem_ker _).mp (mem_toNonUnitalSubring.mp z.2)).symm rfl)
      map_mul' := fun a b ↦ Subtype.ext (Unitization.inr_mul ℚ a b)
      map_add' := fun a b ↦ Subtype.ext (Unitization.inr_add ℚ a b) }
  have hI₀simple : IsSimpleRing I₀.toNonUnitalSubring := by
    have : Nontrivial A := inferInstance
    have : Nontrivial I₀.toNonUnitalSubring := e.injective.nontrivial
    refine IsSimpleRing.of_eq_bot_or_eq_top fun L ↦ ?_
    rcases isSimpleRing_finSuppMatrix_nat_rat.simple.eq_bot_or_eq_top
        (e.mapTwoSidedIdeal.symm L) with hbot | htop
    · left; exact (e.mapTwoSidedIdeal.apply_symm_apply L).symm.trans
        ((congrArg e.mapTwoSidedIdeal hbot).trans e.mapTwoSidedIdeal.map_bot)
    · right; exact (e.mapTwoSidedIdeal.apply_symm_apply L).symm.trans
        ((congrArg e.mapTwoSidedIdeal htop).trans e.mapTwoSidedIdeal.map_top)
  have hno_compl : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → ¬ ∃ K : TwoSidedIdeal R, IsCompl I K :=
    fun I hIbot hItop ⟨K, hIK⟩ ↦ by
      have hIeq : I = I₀ :=
        ((eq_bot_or_eq_ker_or_eq_top_unitization_finSuppMatrix I).resolve_left hIbot).resolve_right
          hItop
      subst hIeq
      rcases eq_bot_or_eq_ker_or_eq_top_unitization_finSuppMatrix K with rfl | rfl | rfl
      · exact hI₀top (by simpa using hIK.codisjoint.eq_top)
      · exact hI₀bot (by simpa [I₀] using hIK.disjoint.eq_bot)
      · exact hI₀bot (by simpa [I₀] using hIK.disjoint.eq_bot)
  refine ⟨hI₀bot, hI₀top, hI₀m, fun I hIbot hItop _ ↦ ?_,
    fun h ↦ hno_compl I₀ hI₀bot hI₀top (h I₀ hI₀bot hI₀top hI₀m), hno_compl⟩
  have hIeq : I = I₀ :=
    ((eq_bot_or_eq_ker_or_eq_top_unitization_finSuppMatrix I).resolve_left hIbot).resolve_right
      hItop
  subst hIeq; exact ⟨hI₀atom, hI₀simple⟩

/-- Every nontrivial unital ring with no nonzero proper `M`-ideals is a simple ring. -/
theorem isSimpleRing_of_no_nonzero_proper_isMIdeal {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → ¬ IsMIdeal I) : IsSimpleRing R := by
  have h1 : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → IsMIdeal I →
      ∃ J : TwoSidedIdeal R, IsCompl I J :=
    fun I hIbot hItop hm ↦ False.elim (h I hIbot hItop hm)
  obtain ⟨s, hs_atoms, _, hstop⟩ := ((tfae_directSum_simpleRings R).out 1 5).mp h1
  have hsne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact (top_ne_bot (α := TwoSidedIdeal R)) (by simpa [hemp] using hstop.symm)
  obtain ⟨J, hJs⟩ := hsne; have hJatom : IsAtom J := (hs_atoms J hJs).1
  have hJtop : J = ⊤ := by_contra fun hJtop ↦ h J hJatom.ne_bot hJtop (isMIdeal_of_isAtom hJatom)
  have htopAtom : IsAtom (⊤ : TwoSidedIdeal R) := hJtop ▸ hJatom
  exact IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ htopAtom.le_iff.mp le_top

end DirectSumSimpleRings

end Papers.arxiv_2504_14829
