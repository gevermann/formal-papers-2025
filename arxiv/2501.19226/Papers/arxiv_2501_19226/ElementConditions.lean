module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Sets.Closeds
public import Papers.arxiv_2501_19226.Defs

import Mathlib.Topology.Instances.RatLemmas

/-!
# Element-Level Connectivity Conditions, Frames, Closed Sets, and Product Lattices

Element-level connectivity conditions `(E1)`–`(E4)` (`IsCondE1`, `IsCondE2`, `IsCondE3`,
`IsAbsolutelyConnected`) in Section 4 (Part I) of *What is connectivity?* by Jean F. Du Plessis,
Zurab Janelidze, and Bernardus A. Wessels (`arXiv:2501.19226`), formalized in Lean inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Diamond of implications, order-isomorphism invariance, and irreducibility bridges:**
  `IsCondE1.ne_bot`, `IsCondE2.ne_bot`, `IsCondE3.ne_bot`, `IsCondE3.eq_singleton_of_eq_sSup`,
  `IsAbsolutelyConnected.isCondE1`, `IsAbsolutelyConnected.isCondE3`, `IsCondE1.isCondE2`,
  `IsCondE3.isCondE2`, `IsAbsolutelyConnected.isCondE2`, `isAbsolutelyConnected_iff_all_four`,
  `IsCompleteSupPrime`, `IsCompleteSupPrime.supPrime`, `IsCompleteSupPrime.completeSupIrred`,
  `IsCompleteSupPrime.isAbsolutelyConnected`, `supPrime_isCondE1`, `supIrred_isCondE2`,
  `completeSupIrred_isCondE3`, `isAtom_isCondE3`, `isAtom_isCondE2`, `orderIso_isCondE1_iff`,
  `orderIso_isCondE2_iff`, `orderIso_isCondE3_iff`, `orderIso_isAbsolutelyConnected_iff`,
  `orderIso_isCompleteSupPrime_iff`.
- **Equivalence of `(E1)`–`(E4)` in frames:** `IsCondE2.isAbsolutelyConnected_of_frame`,
  `frame_condE_tfae`, `frame_isAbsolutelyConnected_iff_isCondE1`,
  `frame_isAbsolutelyConnected_iff_isCondE2`, `frame_isAbsolutelyConnected_iff_isCondE3`.
- **Closed sets in topological spaces:** `closeds_isCondE1_iff_isConnected`,
  `closeds_isCondE2_iff_isConnected`, `closeds_isCondE1_iff_isCondE2`,
  `closeds_isCondE3_iff_singleton`, `closeds_isAbsolutelyConnected_iff_clopen_singleton`.
- **Five-element lattices `Lattice.DiamondM3` and `PentagonN5`:** `diamondM3_isCondE2_atomA`,
  `diamondM3_isCondE3_atomA`, `diamondM3_not_isCondE1_atomA`, `diamondM3_setOf_isCondE1`,
  `diamondM3_setOf_isCondE2`, `diamondM3_setOf_isCondE3`,
  `diamondM3_setOf_isAbsolutelyConnected`, `pentagonN5_isCondE2_b`, `pentagonN5_isCondE3_b`,
  `pentagonN5_not_isCondE1_b`, `pentagonN5_setOf_isCondE1`, `pentagonN5_setOf_isCondE2`,
  `pentagonN5_setOf_isCondE3`, `pentagonN5_setOf_isAbsolutelyConnected`.
- **Product lattices `L × M`, rational counterexample, and sharp separation:**
  `prod_inl_isCondE1_iff`, `prod_inr_isCondE1_iff`, `prod_inl_isCondE2_iff`,
  `prod_inr_isCondE2_iff`, `prod_inl_isCondE3_iff`, `prod_inr_isCondE3_iff`,
  `prod_inl_isAbsolutelyConnected_iff`, `prod_inr_isAbsolutelyConnected_iff`,
  `prod_not_isCondE2_of_ne_bot`, `prod_isCondE1_iff`, `prod_isCondE2_iff`, `prod_isCondE3_iff`,
  `prod_isAbsolutelyConnected_iff`, `closeds_rat_prod_diamondM3_setOf_isCondE2_eq_setOf_isCondE3`,
  `closeds_rat_prod_pentagonN5_setOf_isCondE2_eq_setOf_isCondE3`,
  `exists_nonDiscrete_t2Space_closeds_prod_condE2_eq_condE3`,
  `closeds_prod_diamondM3_condE_pairwise_ne_iff`, `closeds_prod_pentagonN5_condE_pairwise_ne_iff`,
  `closeds_prod_diamondM3_condE_pairwise_ne`, `closeds_prod_pentagonN5_condE_pairwise_ne`,
  `closeds_real_prod_diamondM3_condE_pairwise_ne`, `closeds_real_prod_pentagonN5_condE_pairwise_ne`.

## Source correspondence

From `main.tex` (Section 4, lines 751–840):
- Conditions `(E1)`–`(E4)`, implication diamond, and join-primality / join-irreducibility remarks
  (lines 753–766): `IsCondE3.eq_singleton_of_eq_sSup`, `IsAbsolutelyConnected.isCondE1`,
  `IsAbsolutelyConnected.isCondE3`, `IsCondE1.isCondE2`, `IsCondE3.isCondE2`,
  `isAbsolutelyConnected_iff_all_four`, `supPrime_isCondE1`, `supIrred_isCondE2`,
  `completeSupIrred_isCondE3`, `IsCompleteSupPrime`, `IsCompleteSupPrime.isAbsolutelyConnected`,
  `IsCompleteSupPrime.completeSupIrred`, `isAtom_isCondE3`, `isAtom_isCondE2`.
- Theorem (`\label{thmY}`, line 767): `frame_condE_tfae`,
  `frame_isAbsolutelyConnected_iff_isCondE1`, `frame_isAbsolutelyConnected_iff_isCondE2`,
  `frame_isAbsolutelyConnected_iff_isCondE3`.
- Example (`\label{exaE}`, line 783): `closeds_isCondE1_iff_isConnected`,
  `closeds_isCondE2_iff_isConnected`, `closeds_isCondE1_iff_isCondE2`,
  `closeds_isCondE3_iff_singleton`, `closeds_isAbsolutelyConnected_iff_clopen_singleton`.
- Example (`\label{exaF}`, line 787, Figure `\label{fig:e1_e2_different}`):
  `diamondM3_isCondE2_atomA`, `diamondM3_not_isCondE1_atomA`, `pentagonN5_isCondE2_b`,
  `pentagonN5_not_isCondE1_b`, plus complete subset classifications on `Lattice.DiamondM3` and
  `PentagonN5`.
- Unlabeled product example (line 838):
  `prod_inl_isCondE1_iff`–`prod_inr_isAbsolutelyConnected_iff`,
  `closeds_rat_prod_diamondM3_setOf_isCondE2_eq_setOf_isCondE3`,
  `closeds_rat_prod_pentagonN5_setOf_isCondE2_eq_setOf_isCondE3`,
  `closeds_prod_diamondM3_condE_pairwise_ne_iff`, `closeds_prod_pentagonN5_condE_pairwise_ne_iff`,
  `closeds_real_prod_diamondM3_condE_pairwise_ne`, `closeds_real_prod_pentagonN5_condE_pairwise_ne`.

## Formalization Notes

- Unlabeled product example (`main.tex`, line 838): the text states that for any non-discrete
  Hausdorff space $X$, taking the product of its closed-set lattice with $M_3$ or $N_5$ yields a
  complete lattice in which `(E1)`–`(E4)` are all distinct. When $X = \mathbb{Q}$ with the
  Euclidean topology (which is Hausdorff and non-discrete, yet totally disconnected), every
  connected closed subset of $\mathbb{Q}$ is a singleton, and in both $M_3$ and $N_5$ conditions
  `(E2)` and `(E3)` select the same elements; hence `(E2)` and `(E3)` coincide in both
  $\mathrm{Closeds}(\mathbb{Q}) \times M_3$ and $\mathrm{Closeds}(\mathbb{Q}) \times N_5$
  (`closeds_rat_prod_diamondM3_setOf_isCondE2_eq_setOf_isCondE3`,
  `closeds_rat_prod_pentagonN5_setOf_isCondE2_eq_setOf_isCondE3`). For a $T_1$ (in particular
  Hausdorff) space $X$, the four sets defined by `(E1)`–`(E4)` in
  $\mathrm{Closeds}(X) \times M_3$ or $\mathrm{Closeds}(X) \times N_5$ are pairwise distinct if and
  only if $X$ admits a connected closed subset that is not a subsingleton
  (`closeds_prod_diamondM3_condE_pairwise_ne_iff`, `closeds_prod_pentagonN5_condE_pairwise_ne_iff`),
  instantiated unconditionally on $X = \mathbb{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### Part 1: Implication Diamond, Complete Join-Primality, and Irreducibility Bridges -/

section CompleteLatticeImplications
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

private lemma isTotallyMailDisconnectedIn_pair_of_inf_eq_bot {x y : L}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) (hxy : x ⊓ y = ⊥) :
    IsTotallyMailDisconnectedIn {z : L | z ≠ ⊥} ({x, y} : Set L) := by
  rw [isTotallyMailDisconnectedIn_ne_bot_iff]
  refine ⟨fun z hz ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hz with rfl | hz'
    exacts [hx, (Set.mem_singleton_iff.mp hz') ▸ hy]
  · rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact absurd rfl huv
    · rw [Set.mem_singleton_iff.mp hv']; exact disjoint_iff.mpr hxy
    · rw [Set.mem_singleton_iff.mp hu']; exact (disjoint_iff.mpr hxy).symm
    · exact absurd ((Set.mem_singleton_iff.mp hu').trans (Set.mem_singleton_iff.mp hv').symm) huv

/-- Every element satisfying `(E1)` is non-bottom. -/
lemma IsCondE1.ne_bot {a : L} (ha : IsCondE1 a) : a ≠ ⊥ := (isCondE1_iff.mp ha).1

/-- Every element satisfying `(E2)` is non-bottom. -/
lemma IsCondE2.ne_bot {a : L} (ha : IsCondE2 a) : a ≠ ⊥ := (isCondE2_iff.mp ha).1

/-- Every element satisfying `(E3)` is non-bottom, since `⊥ = sSup ∅` and `∅` is totally
mail-disconnected in `{x : L | x ≠ ⊥}`. -/
lemma IsCondE3.ne_bot {a : L} (ha : IsCondE3 a) : a ≠ ⊥ := by
  rintro rfl
  exact not_isCondE3_bot ha

/-- Consequence of `(E3)`: if `a` satisfies `IsCondE3 a` and `a = sSup S` for a subset `S` totally
mail-disconnected in `{x : L | x ≠ ⊥}`, then `S = {a}`. -/
theorem IsCondE3.eq_singleton_of_eq_sSup {a : L} {S : Set L} (ha : IsCondE3 a)
    (hS : IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S) (haS : a = sSup S) :
    S = {a} := by
  have ha_mem : a ∈ S := isCondE3_iff.mp ha hS haS
  obtain ⟨hSne, hSdisj⟩ := isTotallyMailDisconnectedIn_ne_bot_iff.mp hS
  refine Set.Subset.antisymm (fun s hs ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr ha_mem)
  by_contra hsa
  have hs_le_a : s ≤ a := haS ▸ le_sSup hs
  have hbot : s = ⊥ := le_bot_iff.mp
    ((le_inf le_rfl hs_le_a).trans (disjoint_iff.mp (hSdisj hs ha_mem hsa)).le)
  exact hSne s hs hbot

/-- Condition `(E4)` implies `(E1)`: every absolutely connected element satisfies disjoint binary
join-primality. -/
theorem IsAbsolutelyConnected.isCondE1 {a : L} (ha : IsAbsolutelyConnected a) : IsCondE1 a := by
  refine isCondE1_iff.mpr ⟨ha.ne_bot, fun x y hle hinf ↦ ?_⟩
  by_cases hx : x = ⊥
  · subst hx; exact Or.inr (by simpa using hle)
  · by_cases hy : y = ⊥
    · subst hy; exact Or.inl (by simpa using hle)
    · have hS := isTotallyMailDisconnectedIn_pair_of_inf_eq_bot hx hy hinf
      obtain ⟨s, hs, has⟩ := isAbsolutelyConnected_iff.mp ha hS (by simpa [sSup_pair] using hle)
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · exact Or.inl has
      · exact Or.inr ((Set.mem_singleton_iff.mp hs') ▸ has)

/-- Condition `(E4)` implies `(E3)`: every absolutely connected element satisfies disjoint complete
join-irreducibility. -/
theorem IsAbsolutelyConnected.isCondE3 {a : L} (ha : IsAbsolutelyConnected a) : IsCondE3 a := by
  refine isCondE3_iff.mpr fun S hS haS ↦ ?_
  obtain ⟨s, hs, has⟩ := isAbsolutelyConnected_iff.mp ha hS haS.le
  have hsa : s ≤ a := haS ▸ le_sSup hs
  exact (le_antisymm has hsa) ▸ hs

/-- Condition `(E1)` implies `(E2)`: disjoint binary join-primality implies disjoint binary
join-irreducibility. -/
theorem IsCondE1.isCondE2 {a : L} (ha : IsCondE1 a) : IsCondE2 a := by
  obtain ⟨hne, h1⟩ := isCondE1_iff.mp ha
  refine isCondE2_iff.mpr ⟨hne, fun x y hinf heq ↦ ?_⟩
  rcases h1 heq.le hinf with hax | hay
  · exact Or.inl (le_antisymm (heq ▸ le_sup_left) hax)
  · exact Or.inr (le_antisymm (heq ▸ le_sup_right) hay)

/-- Condition `(E3)` implies `(E2)`: disjoint complete join-irreducibility implies disjoint binary
join-irreducibility. -/
theorem IsCondE3.isCondE2 {a : L} (ha : IsCondE3 a) : IsCondE2 a := by
  refine isCondE2_iff.mpr ⟨ha.ne_bot, fun x y hinf heq ↦ ?_⟩
  by_cases hx : x = ⊥
  · subst hx; exact Or.inr (by simpa [eq_comm] using heq)
  · by_cases hy : y = ⊥
    · subst hy; exact Or.inl (by simpa [eq_comm] using heq)
    · have hS := isTotallyMailDisconnectedIn_pair_of_inf_eq_bot hx hy hinf
      have hmem : a ∈ ({x, y} : Set L) :=
        isCondE3_iff.mp ha hS (by simpa [sSup_pair] using heq)
      rcases Set.mem_insert_iff.mp hmem with rfl | ha'
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_singleton_iff.mp ha').symm

/-- Every absolutely connected element satisfies `(E2)`. -/
theorem IsAbsolutelyConnected.isCondE2 {a : L} (ha : IsAbsolutelyConnected a) : IsCondE2 a :=
  ha.isCondE1.isCondE2

/-- An element `a` of a complete lattice is absolutely connected (`(E4)`) if and only if all four
conditions `(E1)`–`(E4)` hold simultaneously. -/
theorem isAbsolutelyConnected_iff_all_four {a : L} :
    IsAbsolutelyConnected a ↔
      IsCondE1 a ∧ IsCondE2 a ∧ IsCondE3 a ∧ IsAbsolutelyConnected a :=
  ⟨fun ha ↦ ⟨ha.isCondE1, ha.isCondE2, ha.isCondE3, ha⟩, fun h ↦ h.2.2.2⟩

/-- An element `a` of a complete lattice `L` is *completely join-prime* when `a ≤ sSup S` implies
`∃ s ∈ S, a ≤ s` for every subset `S : Set L`. Taking `S = ∅` forces `a ≠ ⊥`. -/
def IsCompleteSupPrime (a : L) : Prop :=
  ∀ ⦃S : Set L⦄, a ≤ sSup S → ∃ s ∈ S, a ≤ s

/-- Definitional unfolding of `IsCompleteSupPrime`. -/
lemma isCompleteSupPrime_def (a : L) :
    IsCompleteSupPrime a = ∀ ⦃S : Set L⦄, a ≤ sSup S → ∃ s ∈ S, a ≤ s := rfl

/-- Definitional equivalence for `IsCompleteSupPrime`. -/
@[grind =]
lemma isCompleteSupPrime_iff {a : L} :
    IsCompleteSupPrime a ↔ ∀ ⦃S : Set L⦄, a ≤ sSup S → ∃ s ∈ S, a ≤ s := Iff.rfl

@[simp]
lemma not_isCompleteSupPrime_bot : ¬ IsCompleteSupPrime (⊥ : L) :=
  fun h ↦ let ⟨_, hs, _⟩ := h sSup_empty.ge; hs

/-- Every completely join-prime element is non-bottom. -/
lemma IsCompleteSupPrime.ne_bot {a : L} (ha : IsCompleteSupPrime a) : a ≠ ⊥ := by
  rintro rfl
  exact not_isCompleteSupPrime_bot ha

/-- Every completely join-prime element is finitely join-prime (`SupPrime`). -/
theorem IsCompleteSupPrime.supPrime {a : L} (ha : IsCompleteSupPrime a) : SupPrime a := by
  refine ⟨fun hmin ↦ ha.ne_bot (le_bot_iff.mp (hmin bot_le)), fun x y hle ↦ ?_⟩
  obtain ⟨s, hs, has⟩ := ha (S := {x, y}) (by simpa [sSup_pair] using hle)
  rcases Set.mem_insert_iff.mp hs with rfl | hs'
  · exact Or.inl has
  · exact Or.inr ((Set.mem_singleton_iff.mp hs') ▸ has)

/-- Every completely join-prime element is completely join-irreducible (`CompleteSupIrred`). -/
theorem IsCompleteSupPrime.completeSupIrred {a : L} (ha : IsCompleteSupPrime a) :
    CompleteSupIrred a := by
  refine completeSupIrred_iff.mpr fun S haS ↦ ?_
  obtain ⟨s, hs, has⟩ := ha haS.le
  exact (le_antisymm has (haS ▸ le_sSup hs)) ▸ hs

/-- Every completely join-prime element is absolutely connected (`(E4)`). -/
theorem IsCompleteSupPrime.isAbsolutelyConnected {a : L} (ha : IsCompleteSupPrime a) :
    IsAbsolutelyConnected a :=
  isAbsolutelyConnected_iff.mpr fun _ _ hle ↦ ha hle

/-- Every join-prime element (`SupPrime`) in a complete lattice satisfies `(E1)`. -/
theorem supPrime_isCondE1 {a : L} (ha : SupPrime a) : IsCondE1 a :=
  isCondE1_iff.mpr ⟨ha.ne_bot, fun _ _ hle _ ↦ ha.le_sup.mp hle⟩

/-- Every join-irreducible element (`SupIrred`) in a complete lattice satisfies `(E2)`. -/
theorem supIrred_isCondE2 {a : L} (ha : SupIrred a) : IsCondE2 a :=
  isCondE2_iff.mpr ⟨ha.ne_bot, fun _ _ _ heq ↦ ha.2 heq.symm⟩

/-- Every completely join-irreducible element (`CompleteSupIrred`) in a complete lattice satisfies
`(E3)`. -/
theorem completeSupIrred_isCondE3 {a : L} (ha : CompleteSupIrred a) : IsCondE3 a :=
  isCondE3_iff.mpr fun S _ haS ↦ completeSupIrred_iff.mp ha S haS

/-- Every atom in a complete lattice satisfies `(E3)`. -/
theorem isAtom_isCondE3 {a : L} (ha : IsAtom a) : IsCondE3 a := by
  refine isCondE3_iff.mpr fun S hS haS ↦ ?_
  obtain ⟨hSne, -⟩ := isTotallyMailDisconnectedIn_ne_bot_iff.mp hS
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    subst h0; exact ha.1 (haS.trans sSup_empty)
  obtain ⟨s, hs⟩ := hne
  have hsa : s ≤ a := haS ▸ le_sSup hs
  rcases ha.le_iff.mp hsa with rfl | rfl
  · exact absurd rfl (hSne _ hs)
  · exact hs

/-- Every atom in a complete lattice satisfies `(E2)`. -/
theorem isAtom_isCondE2 {a : L} (ha : IsAtom a) : IsCondE2 a :=
  (isAtom_isCondE3 ha).isCondE2

private lemma orderIso_isTotallyMailDisconnectedIn_image (e : L ≃o M) {S : Set L}
    (hS : IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S) :
    IsTotallyMailDisconnectedIn {y : M | y ≠ ⊥} (e '' S) := by
  obtain ⟨hSne, hSdisj⟩ := isTotallyMailDisconnectedIn_ne_bot_iff.mp hS
  rw [isTotallyMailDisconnectedIn_ne_bot_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hbot
    exact hSne x hx (e.injective (hbot.trans e.map_bot.symm))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg e h)
    rw [disjoint_iff, ← map_inf, disjoint_iff.mp (hSdisj hx hy hxy), map_bot]

private lemma orderIso_isCondE1_imp (e : L ≃o M) {a : L} (ha : IsCondE1 a) :
    IsCondE1 (e a) := by
  obtain ⟨hne, ha1⟩ := isCondE1_iff.mp ha
  refine isCondE1_iff.mpr ⟨fun h ↦ hne (e.injective (h.trans e.map_bot.symm)),
    fun u v hle hinf ↦ ?_⟩
  have hle' : a ≤ e.symm u ⊔ e.symm v := by rw [← map_sup, e.le_symm_apply]; exact hle
  have hinf' : e.symm u ⊓ e.symm v = ⊥ := by rw [← map_inf, hinf, map_bot]
  rcases ha1 hle' hinf' with hau | hav
  · exact Or.inl (e.le_symm_apply.mp hau)
  · exact Or.inr (e.le_symm_apply.mp hav)

/-- Order isomorphisms between complete lattices preserve and reflect `IsCondE1`. -/
@[simp, grind =]
theorem orderIso_isCondE1_iff (e : L ≃o M) {a : L} :
    IsCondE1 (e a) ↔ IsCondE1 a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ orderIso_isCondE1_imp e.symm h, orderIso_isCondE1_imp e⟩

private lemma orderIso_isCondE2_imp (e : L ≃o M) {a : L} (ha : IsCondE2 a) :
    IsCondE2 (e a) := by
  obtain ⟨hne, ha2⟩ := isCondE2_iff.mp ha
  refine isCondE2_iff.mpr ⟨fun h ↦ hne (e.injective (h.trans e.map_bot.symm)),
    fun u v hinf heq ↦ ?_⟩
  have hinf' : e.symm u ⊓ e.symm v = ⊥ := by rw [← map_inf, hinf, map_bot]
  have heq' : a = e.symm u ⊔ e.symm v := by rw [← map_sup]; exact e.eq_symm_apply.mpr heq
  rcases ha2 hinf' heq' with hau | hav
  · exact Or.inl (e.symm_apply_eq.mp hau)
  · exact Or.inr (e.symm_apply_eq.mp hav)

/-- Order isomorphisms between complete lattices preserve and reflect `IsCondE2`. -/
@[simp, grind =]
theorem orderIso_isCondE2_iff (e : L ≃o M) {a : L} :
    IsCondE2 (e a) ↔ IsCondE2 a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ orderIso_isCondE2_imp e.symm h, orderIso_isCondE2_imp e⟩

private lemma orderIso_isCondE3_imp (e : L ≃o M) {a : L} (ha : IsCondE3 a) :
    IsCondE3 (e a) := by
  refine isCondE3_iff.mpr fun T hT haT ↦ ?_
  have hmem : a ∈ e.symm '' T := isCondE3_iff.mp ha
    (orderIso_isTotallyMailDisconnectedIn_image e.symm hT)
    (by rw [← map_sSup e.symm, ← haT, e.symm_apply_apply])
  rcases hmem with ⟨t, ht, hta⟩
  rwa [← hta, e.apply_symm_apply]

/-- Order isomorphisms between complete lattices preserve and reflect `IsCondE3`. -/
@[simp, grind =]
theorem orderIso_isCondE3_iff (e : L ≃o M) {a : L} :
    IsCondE3 (e a) ↔ IsCondE3 a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ orderIso_isCondE3_imp e.symm h, orderIso_isCondE3_imp e⟩

private lemma orderIso_isAbsolutelyConnected_imp (e : L ≃o M) {a : L}
    (ha : IsAbsolutelyConnected a) : IsAbsolutelyConnected (e a) := by
  refine isAbsolutelyConnected_iff.mpr fun T hT hle ↦ ?_
  obtain ⟨s, hs, has⟩ := isAbsolutelyConnected_iff.mp ha
    (orderIso_isTotallyMailDisconnectedIn_image e.symm hT)
    (by rw [← map_sSup e.symm, e.le_symm_apply]; exact hle)
  rcases hs with ⟨t, ht, rfl⟩
  exact ⟨t, ht, e.le_symm_apply.mp has⟩

/-- Order isomorphisms between complete lattices preserve and reflect `IsAbsolutelyConnected`. -/
@[simp, grind =]
theorem orderIso_isAbsolutelyConnected_iff (e : L ≃o M) {a : L} :
    IsAbsolutelyConnected (e a) ↔ IsAbsolutelyConnected a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ orderIso_isAbsolutelyConnected_imp e.symm h,
   orderIso_isAbsolutelyConnected_imp e⟩

private lemma orderIso_isCompleteSupPrime_imp (e : L ≃o M) {a : L}
    (ha : IsCompleteSupPrime a) : IsCompleteSupPrime (e a) := by
  intro T hle
  obtain ⟨s, hs, has⟩ := ha (S := e.symm '' T)
    (by rw [← map_sSup e.symm, e.le_symm_apply]; exact hle)
  rcases hs with ⟨t, ht, rfl⟩
  exact ⟨t, ht, e.le_symm_apply.mp has⟩

/-- Order isomorphisms between complete lattices preserve and reflect `IsCompleteSupPrime`. -/
@[simp, grind =]
theorem orderIso_isCompleteSupPrime_iff (e : L ≃o M) {a : L} :
    IsCompleteSupPrime (e a) ↔ IsCompleteSupPrime a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ orderIso_isCompleteSupPrime_imp e.symm h,
   orderIso_isCompleteSupPrime_imp e⟩

end CompleteLatticeImplications

/-! ### Part 2: Equivalence of `(E1)`–`(E4)` in Frames -/

section Frames
variable {L : Type*} [Order.Frame L]

/-- In a frame, every element satisfying `(E2)` is absolutely connected (`(E4)`). -/
theorem IsCondE2.isAbsolutelyConnected_of_frame {a : L} (ha : IsCondE2 a) :
    IsAbsolutelyConnected a := by
  obtain ⟨ha_ne, ha2⟩ := isCondE2_iff.mp ha
  refine isAbsolutelyConnected_iff.mpr fun S hS hle ↦ ?_
  obtain ⟨_, hSdisj⟩ := isTotallyMailDisconnectedIn_ne_bot_iff.mp hS
  have ha_eq : a = ⨆ s ∈ S, a ⊓ s := by
    rw [← inf_sSup_eq, inf_eq_left.mpr hle]
  have hex_b : ∃ b ∈ S, a ⊓ b ≠ ⊥ := by
    by_contra! hall
    exact ha_ne (ha_eq.trans (iSup₂_eq_bot.mpr hall))
  obtain ⟨b, hbS, hab_ne⟩ := hex_b
  let r : L := sSup ((fun s ↦ a ⊓ s) '' (S \ {b}))
  have hinf_bot : (a ⊓ b) ⊓ r = ⊥ := by
    rw [inf_sSup_eq]
    refine iSup₂_eq_bot.mpr ?_
    rintro _ ⟨s, ⟨hsS, hsb⟩, rfl⟩
    have hbs : b ≠ s := fun h ↦ hsb (Set.mem_singleton_iff.mpr h.symm)
    exact le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.mp (hSdisj hbS hsS hbs)).le)
  have ha_sup : a = (a ⊓ b) ⊔ r := by
    refine le_antisymm ?_
      (sup_le inf_le_left (sSup_le <| by rintro _ ⟨_, _, rfl⟩; exact inf_le_left))
    nth_rw 1 [ha_eq]
    refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    by_cases hsb : s = b
    · rw [hsb]; exact le_sup_left
    · exact (le_sSup (s := (fun t ↦ a ⊓ t) '' (S \ {b})) ⟨s, ⟨hs, hsb⟩, rfl⟩).trans le_sup_right
  rcases ha2 hinf_bot ha_sup with hab_eq | hr_eq
  · exact ⟨b, hbS, inf_eq_left.mp hab_eq⟩
  · exfalso
    apply hab_ne
    calc
      a ⊓ b = (a ⊓ b) ⊓ a := (inf_eq_left.mpr inf_le_left).symm
      _ = (a ⊓ b) ⊓ r := by rw [hr_eq]
      _ = ⊥ := hinf_bot

/-- In a frame `L`, conditions `(E4)` (`IsAbsolutelyConnected`), `(E1)`, `(E2)`, and `(E3)`
are pairwise equivalent for every element `a : L`. -/
theorem frame_condE_tfae (a : L) :
    List.TFAE [IsAbsolutelyConnected a, IsCondE1 a, IsCondE2 a, IsCondE3 a] := by
  tfae_have 1 → 2 := IsAbsolutelyConnected.isCondE1
  tfae_have 2 → 3 := IsCondE1.isCondE2
  tfae_have 3 → 1 := IsCondE2.isAbsolutelyConnected_of_frame
  tfae_have 1 → 4 := IsAbsolutelyConnected.isCondE3
  tfae_have 4 → 3 := IsCondE3.isCondE2
  tfae_finish

/-- In a frame, an element is absolutely connected (`(E4)`) if and only if it satisfies `(E1)`. -/
theorem frame_isAbsolutelyConnected_iff_isCondE1 {a : L} :
    IsAbsolutelyConnected a ↔ IsCondE1 a :=
  ⟨IsAbsolutelyConnected.isCondE1, fun h ↦ h.isCondE2.isAbsolutelyConnected_of_frame⟩

/-- In a frame, an element is absolutely connected (`(E4)`) if and only if it satisfies `(E2)`. -/
theorem frame_isAbsolutelyConnected_iff_isCondE2 {a : L} :
    IsAbsolutelyConnected a ↔ IsCondE2 a :=
  ⟨IsAbsolutelyConnected.isCondE2, IsCondE2.isAbsolutelyConnected_of_frame⟩

/-- In a frame, an element is absolutely connected (`(E4)`) if and only if it satisfies `(E3)`. -/
theorem frame_isAbsolutelyConnected_iff_isCondE3 {a : L} :
    IsAbsolutelyConnected a ↔ IsCondE3 a :=
  ⟨IsAbsolutelyConnected.isCondE3, fun h ↦ h.isCondE2.isAbsolutelyConnected_of_frame⟩

end Frames

/-! ### Part 3: Lattice of Closed Sets `TopologicalSpace.Closeds X` -/

section ClosedsAnyTopology
variable {X : Type*} [TopologicalSpace X]

private lemma closeds_isConnected_of_isCondE2 {a : TopologicalSpace.Closeds X} (ha : IsCondE2 a) :
    IsConnected (a : Set X) := by
  obtain ⟨ha_ne, ha2⟩ := isCondE2_iff.mp ha
  refine ⟨TopologicalSpace.Closeds.coe_nonempty.mpr ha_ne,
    isPreconnected_closed_iff.mpr fun u v hu hv hcov ⟨p, hpau, hpu⟩ ⟨q, hqav, hqv⟩ ↦ ?_⟩
  by_contra hdisj
  have h0 : (a : Set X) ∩ (u ∩ v) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  let x : TopologicalSpace.Closeds X := ⟨(a : Set X) ∩ u, a.isClosed.inter hu⟩
  let y : TopologicalSpace.Closeds X := ⟨(a : Set X) ∩ v, a.isClosed.inter hv⟩
  have hinf : x ⊓ y = ⊥ := TopologicalSpace.Closeds.ext (by
    change ((a : Set X) ∩ u) ∩ ((a : Set X) ∩ v) = ∅
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hza, hzu⟩, ⟨_, hzv⟩⟩
    exact Set.eq_empty_iff_forall_notMem.mp h0 z ⟨hza, hzu, hzv⟩)
  have hsup : a = x ⊔ y := TopologicalSpace.Closeds.ext (by
    change (a : Set X) = ((a : Set X) ∩ u) ∪ ((a : Set X) ∩ v)
    rw [← Set.inter_union_distrib_left, Set.left_eq_inter]
    exact hcov)
  rcases ha2 hinf hsup with hxa | hya
  · have hq_in_x : q ∈ (x : Set X) := by rw [hxa]; exact hqav
    exact Set.eq_empty_iff_forall_notMem.mp h0 q ⟨hqav, hq_in_x.2, hqv⟩
  · have hp_in_y : p ∈ (y : Set X) := by rw [hya]; exact hpau
    exact Set.eq_empty_iff_forall_notMem.mp h0 p ⟨hpau, hpu, hp_in_y.2⟩

private lemma closeds_isCondE1_of_isConnected {a : TopologicalSpace.Closeds X}
    (hconn : IsConnected (a : Set X)) : IsCondE1 a := by
  refine isCondE1_iff.mpr ⟨TopologicalSpace.Closeds.coe_nonempty.mp hconn.1, fun x y hle hinf ↦ ?_⟩
  have hxy : (x : Set X) ∩ (y : Set X) = ∅ := by
    simpa [← TopologicalSpace.Closeds.coe_inf] using congrArg SetLike.coe hinf
  by_cases hax : ((a : Set X) ∩ (x : Set X)).Nonempty
  · by_cases hay : ((a : Set X) ∩ (y : Set X)).Nonempty
    · obtain ⟨z, _, hzx, hzy⟩ :=
        isPreconnected_closed_iff.mp hconn.2 x y x.isClosed y.isClosed hle hax hay
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp hxy z ⟨hzx, hzy⟩)
    · refine Or.inl fun z hza ↦ ?_
      rcases hle hza with hzx | hzy
      · exact hzx
      · exact False.elim (hay ⟨z, hza, hzy⟩)
  · refine Or.inr fun z hza ↦ ?_
    rcases hle hza with hzx | hzy
    · exact False.elim (hax ⟨z, hza, hzx⟩)
    · exact hzy

/-- In the complete lattice `TopologicalSpace.Closeds X` of any topological space `X`, a closed set
`a` satisfies `(E1)` if and only if it is connected. -/
theorem closeds_isCondE1_iff_isConnected {a : TopologicalSpace.Closeds X} :
    IsCondE1 a ↔ IsConnected (a : Set X) :=
  ⟨fun ha ↦ closeds_isConnected_of_isCondE2 ha.isCondE2, closeds_isCondE1_of_isConnected⟩

/-- In the complete lattice `TopologicalSpace.Closeds X` of any topological space `X`, a closed set
`a` satisfies `(E2)` if and only if it is connected. -/
theorem closeds_isCondE2_iff_isConnected {a : TopologicalSpace.Closeds X} :
    IsCondE2 a ↔ IsConnected (a : Set X) :=
  ⟨closeds_isConnected_of_isCondE2, fun hconn ↦ (closeds_isCondE1_of_isConnected hconn).isCondE2⟩

/-- In `TopologicalSpace.Closeds X` for any topological space `X`, conditions `(E1)` and `(E2)` are
equivalent. -/
theorem closeds_isCondE1_iff_isCondE2 {a : TopologicalSpace.Closeds X} :
    IsCondE1 a ↔ IsCondE2 a :=
  closeds_isCondE1_iff_isConnected.trans closeds_isCondE2_iff_isConnected.symm

end ClosedsAnyTopology

section ClosedsT1
variable {X : Type*} [TopologicalSpace X] [T1Space X]

private lemma closeds_isTotallyMailDisconnectedIn_singletons (A : Set X) :
    IsTotallyMailDisconnectedIn {c : TopologicalSpace.Closeds X | c ≠ ⊥}
      ((fun x : X ↦ ({x} : TopologicalSpace.Closeds X)) '' A) := by
  rw [isTotallyMailDisconnectedIn_ne_bot_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩ hbot
    exact Set.singleton_ne_empty x (by simpa using congrArg SetLike.coe hbot)
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
    rw [disjoint_iff]
    refine TopologicalSpace.Closeds.ext ?_
    ext z
    simp only [TopologicalSpace.Closeds.coe_inf, TopologicalSpace.Closeds.coe_singleton,
      TopologicalSpace.Closeds.coe_bot, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, rfl⟩
    exact hxy rfl

/-- In the lattice `TopologicalSpace.Closeds X` of a $T_1$ space `X`, a closed set `a` satisfies
`(E3)` if and only if `a` is a singleton. -/
theorem closeds_isCondE3_iff_singleton {a : TopologicalSpace.Closeds X} :
    IsCondE3 a ↔ ∃ x : X, (a : Set X) = {x} := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · let S : Set (TopologicalSpace.Closeds X) :=
      (fun x : X ↦ ({x} : TopologicalSpace.Closeds X)) '' (a : Set X)
    have hS := closeds_isTotallyMailDisconnectedIn_singletons (a : Set X)
    have haS : a = sSup S := le_antisymm
      (fun x hxa ↦ (le_sSup (s := S) ⟨x, hxa, rfl⟩) (Set.mem_singleton x))
      (sSup_le <| by rintro _ ⟨x, hxa, rfl⟩ _ rfl; exact hxa)
    obtain ⟨x, _, rfl⟩ := isCondE3_iff.mp ha hS haS
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    have ha_eq : a = ({x} : TopologicalSpace.Closeds X) := TopologicalSpace.Closeds.ext hx
    subst ha_eq
    exact isAtom_isCondE3 (TopologicalSpace.Closeds.isAtom_iff.mpr ⟨x, rfl⟩)

/-- In the lattice `TopologicalSpace.Closeds X` of a $T_1$ space `X`, a closed set `a` is
absolutely connected (`(E4)`) if and only if `a` is a clopen singleton. -/
theorem closeds_isAbsolutelyConnected_iff_clopen_singleton {a : TopologicalSpace.Closeds X} :
    IsAbsolutelyConnected a ↔ ∃ x : X, (a : Set X) = {x} ∧ IsClopen ({x} : Set X) := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := closeds_isCondE3_iff_singleton.mp ha.isCondE3
    have ha_eq : a = ({x} : TopologicalSpace.Closeds X) := TopologicalSpace.Closeds.ext hx
    subst ha_eq
    refine ⟨x, rfl, isClosed_singleton, ?_⟩
    let S : Set (TopologicalSpace.Closeds X) :=
      (fun y : X ↦ ({y} : TopologicalSpace.Closeds X)) '' ({x}ᶜ : Set X)
    have hS := closeds_isTotallyMailDisconnectedIn_singletons ({x}ᶜ : Set X)
    have hsUnion : ⋃₀ ((↑) '' S : Set (Set X)) = ({x}ᶜ : Set X) := by
      ext z
      simp only [S, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and,
        TopologicalSpace.Closeds.coe_singleton, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ hzy ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
    have hx_not_cl : x ∉ closure ({x}ᶜ : Set X) := by
      intro hxcl
      have hle : ({x} : TopologicalSpace.Closeds X) ≤ sSup S := by
        intro z hz
        rcases TopologicalSpace.Closeds.mem_singleton.mp hz with rfl
        rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sSup, hsUnion]
        exact hxcl
      obtain ⟨c, ⟨y, hyx, rfl⟩, hac⟩ := isAbsolutelyConnected_iff.mp ha hS hle
      have hxy : x = y := hac (Set.mem_singleton x)
      exact hyx (Set.mem_singleton_iff.mpr hxy.symm)
    have hcl_eq : closure ({x}ᶜ : Set X) = ({x}ᶜ : Set X) :=
      Set.Subset.antisymm
        (fun z hz ↦ by
          by_contra hzx
          rw [Set.mem_compl_iff, Set.not_notMem] at hzx
          exact hx_not_cl ((Set.mem_singleton_iff.mp hzx) ▸ hz))
        subset_closure
    have hcompl : ({x} : Set X) = (closure ({x}ᶜ : Set X))ᶜ := by
      rw [hcl_eq, compl_compl]
    rw [hcompl]
    exact isClosed_closure.isOpen_compl
  · rintro ⟨x, hx, hclopen⟩
    have ha_eq : a = ({x} : TopologicalSpace.Closeds X) := TopologicalSpace.Closeds.ext hx
    subst ha_eq
    refine IsCompleteSupPrime.isAbsolutelyConnected fun S hle ↦ ?_
    have hx_cl : x ∈ closure (⋃₀ ((↑) '' S : Set (Set X))) := by
      have hmem : x ∈ ((sSup S : TopologicalSpace.Closeds X) : Set X) := hle (Set.mem_singleton x)
      rwa [TopologicalSpace.Closeds.coe_sSup] at hmem
    obtain ⟨z, hzx, hzU⟩ :=
      (mem_closure_iff.mp hx_cl) ({x} : Set X) hclopen.isOpen (Set.mem_singleton x)
    rw [Set.mem_singleton_iff.mp hzx] at hzU
    obtain ⟨_, ⟨s, hsS, rfl⟩, hxs⟩ := Set.mem_sUnion.mp hzU
    exact ⟨s, hsS, fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hxs⟩

end ClosedsT1

/-! ### Part 4: Five-Element Witness Lattices `Lattice.DiamondM3` and `PentagonN5` -/

section DiamondM3AndPentagonN5

private lemma diamondM3_isAtom_atomA : IsAtom Lattice.DiamondM3.atomA :=
  ⟨by decide, fun x hx ↦ by cases x <;> revert hx <;> decide⟩

private lemma diamondM3_isAtom_atomB : IsAtom Lattice.DiamondM3.atomB :=
  ⟨by decide, fun x hx ↦ by cases x <;> revert hx <;> decide⟩

private lemma diamondM3_isAtom_atomC : IsAtom Lattice.DiamondM3.atomC :=
  ⟨by decide, fun x hx ↦ by cases x <;> revert hx <;> decide⟩

/-- In `Lattice.DiamondM3`, the atom `atomA` satisfies `(E3)`. -/
theorem diamondM3_isCondE3_atomA : IsCondE3 Lattice.DiamondM3.atomA :=
  isAtom_isCondE3 diamondM3_isAtom_atomA

/-- In `Lattice.DiamondM3`, the atom `atomA` satisfies `(E2)`. -/
theorem diamondM3_isCondE2_atomA : IsCondE2 Lattice.DiamondM3.atomA :=
  isAtom_isCondE2 diamondM3_isAtom_atomA

/-- In `Lattice.DiamondM3`, the atom `atomA` fails `(E1)` since `atomA ≤ atomB ⊔ atomC` and
`atomB ⊓ atomC = ⊥` with `¬ atomA ≤ atomB` and `¬ atomA ≤ atomC`. -/
theorem diamondM3_not_isCondE1_atomA : ¬ IsCondE1 Lattice.DiamondM3.atomA := by
  intro h
  have hle : Lattice.DiamondM3.atomA ≤ .atomB ⊔ .atomC := by decide
  have hinf : Lattice.DiamondM3.atomB ⊓ .atomC = ⊥ := by decide
  rcases (isCondE1_iff.mp h).2 hle hinf with h1 | h2 <;> revert ‹_› <;> decide

/-- In `Lattice.DiamondM3`, the atom `atomA` is not absolutely connected (`¬ (E4)`). -/
theorem diamondM3_not_isAbsolutelyConnected_atomA :
    ¬ IsAbsolutelyConnected Lattice.DiamondM3.atomA :=
  fun h ↦ diamondM3_not_isCondE1_atomA h.isCondE1

private lemma diamondM3_not_isCondE1_atomB : ¬ IsCondE1 Lattice.DiamondM3.atomB := by
  intro h
  have hle : Lattice.DiamondM3.atomB ≤ .atomA ⊔ .atomC := by decide
  have hinf : Lattice.DiamondM3.atomA ⊓ .atomC = ⊥ := by decide
  rcases (isCondE1_iff.mp h).2 hle hinf with h1 | h2 <;> revert ‹_› <;> decide

private lemma diamondM3_not_isCondE1_atomC : ¬ IsCondE1 Lattice.DiamondM3.atomC := by
  intro h
  have hle : Lattice.DiamondM3.atomC ≤ .atomA ⊔ .atomB := by decide
  have hinf : Lattice.DiamondM3.atomA ⊓ .atomB = ⊥ := by decide
  rcases (isCondE1_iff.mp h).2 hle hinf with h1 | h2 <;> revert ‹_› <;> decide

private lemma diamondM3_not_isCondE2_top : ¬ IsCondE2 Lattice.DiamondM3.top := by
  intro h
  have hinf : Lattice.DiamondM3.atomA ⊓ .atomB = ⊥ := by decide
  have hsup : Lattice.DiamondM3.top = .atomA ⊔ .atomB := by decide
  rcases (isCondE2_iff.mp h).2 hinf hsup with h1 | h2 <;> revert ‹_› <;> decide

@[simp, grind =]
theorem diamondM3_isCondE1_iff {x : Lattice.DiamondM3} : IsCondE1 x ↔ False := by
  refine iff_false_intro ?_
  cases x
  · exact not_isCondE1_bot
  · exact diamondM3_not_isCondE1_atomA
  · exact diamondM3_not_isCondE1_atomB
  · exact diamondM3_not_isCondE1_atomC
  · exact fun h ↦ diamondM3_not_isCondE2_top h.isCondE2

@[simp, grind =]
theorem diamondM3_isCondE2_iff {x : Lattice.DiamondM3} :
    IsCondE2 x ↔ x = .atomA ∨ x = .atomB ∨ x = .atomC := by
  cases x
  · simp [show Lattice.DiamondM3.bot = ⊥ from rfl]
  · simp [diamondM3_isCondE2_atomA]
  · simp [isAtom_isCondE2 diamondM3_isAtom_atomB]
  · simp [isAtom_isCondE2 diamondM3_isAtom_atomC]
  · simp [diamondM3_not_isCondE2_top]

@[simp, grind =]
theorem diamondM3_isCondE3_iff {x : Lattice.DiamondM3} :
    IsCondE3 x ↔ x = .atomA ∨ x = .atomB ∨ x = .atomC := by
  cases x
  · simp [show Lattice.DiamondM3.bot = ⊥ from rfl]
  · simp [diamondM3_isCondE3_atomA]
  · simp [isAtom_isCondE3 diamondM3_isAtom_atomB]
  · simp [isAtom_isCondE3 diamondM3_isAtom_atomC]
  · simp [show ¬ IsCondE3 Lattice.DiamondM3.top from fun h ↦ diamondM3_not_isCondE2_top h.isCondE2]

@[simp, grind =]
theorem diamondM3_isAbsolutelyConnected_iff {x : Lattice.DiamondM3} :
    IsAbsolutelyConnected x ↔ False :=
  iff_false_intro fun h ↦ diamondM3_isCondE1_iff.mp h.isCondE1

/-- In `Lattice.DiamondM3`, no element satisfies `(E1)`. -/
theorem diamondM3_setOf_isCondE1 : {x : Lattice.DiamondM3 | IsCondE1 x} = ∅ := by
  ext x; simp

/-- In `Lattice.DiamondM3`, the elements satisfying `(E2)` are precisely the three atoms. -/
theorem diamondM3_setOf_isCondE2 :
    {x : Lattice.DiamondM3 | IsCondE2 x} = {.atomA, .atomB, .atomC} := by
  ext x; simp

/-- In `Lattice.DiamondM3`, the elements satisfying `(E3)` are precisely the three atoms. -/
theorem diamondM3_setOf_isCondE3 :
    {x : Lattice.DiamondM3 | IsCondE3 x} = {.atomA, .atomB, .atomC} := by
  ext x; simp

/-- In `Lattice.DiamondM3`, no element is absolutely connected (`(E4)`). -/
theorem diamondM3_setOf_isAbsolutelyConnected :
    {x : Lattice.DiamondM3 | IsAbsolutelyConnected x} = ∅ := by
  ext x; simp

private lemma pentagonN5_isCompleteSupPrime_a : IsCompleteSupPrime PentagonN5.a := by
  intro S hle
  by_contra! hnot
  have hsub : ∀ s ∈ S, s ≤ PentagonN5.c := by
    intro s hs
    have hns := hnot s hs
    cases s <;> revert hns <;> decide
  have hac : PentagonN5.a ≤ .c := hle.trans (sSup_le hsub)
  revert hac; decide

private lemma pentagonN5_isCompleteSupPrime_c : IsCompleteSupPrime PentagonN5.c := by
  intro S hle
  by_contra! hnot
  have hsub : ∀ s ∈ S, s ≤ PentagonN5.b := by
    intro s hs
    have hns := hnot s hs
    cases s <;> revert hns <;> decide
  have hcb : PentagonN5.c ≤ .b := hle.trans (sSup_le hsub)
  revert hcb; decide

private lemma pentagonN5_completeSupIrred_b : CompleteSupIrred PentagonN5.b := by
  rw [completeSupIrred_iff_sSup_lt]
  refine (sSup_le fun y hy ↦ ?_).trans_lt (by decide : PentagonN5.a < .b)
  cases y <;> revert hy <;> decide

private lemma pentagonN5_not_isCondE2_top : ¬ IsCondE2 PentagonN5.top := by
  intro h
  have hinf : PentagonN5.a ⊓ .c = ⊥ := by decide
  have hsup : PentagonN5.top = .a ⊔ .c := by decide
  rcases (isCondE2_iff.mp h).2 hinf hsup with h1 | h2 <;> revert ‹_› <;> decide

/-- In `PentagonN5`, the upper side element `b` satisfies `(E3)`. -/
theorem pentagonN5_isCondE3_b : IsCondE3 PentagonN5.b :=
  completeSupIrred_isCondE3 pentagonN5_completeSupIrred_b

/-- In `PentagonN5`, the upper side element `b` satisfies `(E2)`. -/
theorem pentagonN5_isCondE2_b : IsCondE2 PentagonN5.b :=
  pentagonN5_isCondE3_b.isCondE2

/-- In `PentagonN5`, the upper side element `b` fails `(E1)` since `b ≤ a ⊔ c` and `a ⊓ c = ⊥` with
`¬ b ≤ a` and `¬ b ≤ c`. -/
theorem pentagonN5_not_isCondE1_b : ¬ IsCondE1 PentagonN5.b := by
  intro h
  have hle : PentagonN5.b ≤ .a ⊔ .c := by decide
  have hinf : PentagonN5.a ⊓ .c = ⊥ := by decide
  rcases (isCondE1_iff.mp h).2 hle hinf with h1 | h2 <;> revert ‹_› <;> decide

/-- In `PentagonN5`, the upper side element `b` is not absolutely connected (`¬ (E4)`). -/
theorem pentagonN5_not_isAbsolutelyConnected_b : ¬ IsAbsolutelyConnected PentagonN5.b :=
  fun h ↦ pentagonN5_not_isCondE1_b h.isCondE1

@[simp, grind =]
theorem pentagonN5_isCondE1_iff {x : PentagonN5} : IsCondE1 x ↔ x = .a ∨ x = .c := by
  cases x
  · simp [show PentagonN5.bot = ⊥ from rfl]
  · simp [pentagonN5_isCompleteSupPrime_a.isAbsolutelyConnected.isCondE1]
  · simp [pentagonN5_not_isCondE1_b]
  · simp [pentagonN5_isCompleteSupPrime_c.isAbsolutelyConnected.isCondE1]
  · simp [show ¬ IsCondE1 PentagonN5.top from fun h ↦ pentagonN5_not_isCondE2_top h.isCondE2]

@[simp, grind =]
theorem pentagonN5_isCondE2_iff {x : PentagonN5} :
    IsCondE2 x ↔ x = .a ∨ x = .b ∨ x = .c := by
  cases x
  · simp [show PentagonN5.bot = ⊥ from rfl]
  · simp [pentagonN5_isCompleteSupPrime_a.isAbsolutelyConnected.isCondE2]
  · simp [pentagonN5_isCondE2_b]
  · simp [pentagonN5_isCompleteSupPrime_c.isAbsolutelyConnected.isCondE2]
  · simp [pentagonN5_not_isCondE2_top]

@[simp, grind =]
theorem pentagonN5_isCondE3_iff {x : PentagonN5} :
    IsCondE3 x ↔ x = .a ∨ x = .b ∨ x = .c := by
  cases x
  · simp [show PentagonN5.bot = ⊥ from rfl]
  · simp [pentagonN5_isCompleteSupPrime_a.isAbsolutelyConnected.isCondE3]
  · simp [pentagonN5_isCondE3_b]
  · simp [pentagonN5_isCompleteSupPrime_c.isAbsolutelyConnected.isCondE3]
  · simp [show ¬ IsCondE3 PentagonN5.top from fun h ↦ pentagonN5_not_isCondE2_top h.isCondE2]

@[simp, grind =]
theorem pentagonN5_isAbsolutelyConnected_iff {x : PentagonN5} :
    IsAbsolutelyConnected x ↔ x = .a ∨ x = .c := by
  cases x
  · simp [show PentagonN5.bot = ⊥ from rfl]
  · simp [pentagonN5_isCompleteSupPrime_a.isAbsolutelyConnected]
  · simp [pentagonN5_not_isAbsolutelyConnected_b]
  · simp [pentagonN5_isCompleteSupPrime_c.isAbsolutelyConnected]
  · simp [show ¬ IsAbsolutelyConnected PentagonN5.top from
      fun h ↦ pentagonN5_not_isCondE2_top h.isCondE2]

/-- In `PentagonN5`, the elements satisfying `(E1)` are `{.a, .c}`. -/
theorem pentagonN5_setOf_isCondE1 : {x : PentagonN5 | IsCondE1 x} = {.a, .c} := by
  ext x; simp

/-- In `PentagonN5`, the elements satisfying `(E2)` are `{.a, .b, .c}`. -/
theorem pentagonN5_setOf_isCondE2 : {x : PentagonN5 | IsCondE2 x} = {.a, .b, .c} := by
  ext x; simp

/-- In `PentagonN5`, the elements satisfying `(E3)` are `{.a, .b, .c}`. -/
theorem pentagonN5_setOf_isCondE3 : {x : PentagonN5 | IsCondE3 x} = {.a, .b, .c} := by
  ext x; simp

/-- In `PentagonN5`, the absolutely connected elements (`(E4)`) are `{.a, .c}`. -/
theorem pentagonN5_setOf_isAbsolutelyConnected :
    {x : PentagonN5 | IsAbsolutelyConnected x} = {.a, .c} := by
  ext x; simp

end DiamondM3AndPentagonN5

/-! ### Part 5: Product Lattices `L × M`, Rational Counterexample, and Sharp Separation -/

section ProductLattices
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

private lemma prod_fst_filter_ne_bot_tmd {S : Set (L × M)}
    (hS : IsTotallyMailDisconnectedIn {z : L × M | z ≠ ⊥} S) :
    IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} {x : L | x ≠ ⊥ ∧ ∃ m : M, (x, m) ∈ S} := by
  obtain ⟨_, hSdisj⟩ := isTotallyMailDisconnectedIn_ne_bot_iff.mp hS
  rw [isTotallyMailDisconnectedIn_ne_bot_iff]
  refine ⟨fun _ hx ↦ hx.1, fun x₁ ⟨_, m₁, hm₁⟩ x₂ ⟨_, m₂, hm₂⟩ hne ↦ ?_⟩
  have hne_p : (x₁, m₁) ≠ (x₂, m₂) := fun h ↦ hne (congrArg Prod.fst h)
  have hinf := disjoint_iff.mp (hSdisj hm₁ hm₂ hne_p)
  exact disjoint_iff.mpr (congrArg Prod.fst hinf)

private lemma prod_fst_filter_ne_bot_sSup (S : Set (L × M)) :
    sSup {x : L | x ≠ ⊥ ∧ ∃ m : M, (x, m) ∈ S} = (sSup S).1 := by
  rw [Prod.fst_sSup]
  refine le_antisymm (sSup_le fun x ⟨_, m, hm⟩ ↦ le_sSup ⟨(x, m), hm, rfl⟩)
    (sSup_le ?_)
  rintro _ ⟨⟨x, m⟩, hm, rfl⟩
  by_cases hx : x = ⊥
  · subst hx; exact bot_le
  · exact le_sSup ⟨hx, m, hm⟩

private lemma prod_inl_image_tmd {T : Set L}
    (hT : IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} T) :
    IsTotallyMailDisconnectedIn {z : L × M | z ≠ ⊥} ((fun x : L ↦ (x, (⊥ : M))) '' T) := by
  obtain ⟨hTne, hTdisj⟩ := isTotallyMailDisconnectedIn_ne_bot_iff.mp hT
  rw [isTotallyMailDisconnectedIn_ne_bot_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hbot
    exact hTne x hx (congrArg Prod.fst hbot)
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    have h12 : x₁ ≠ x₂ := fun h ↦ hne (congrArg (fun x ↦ (x, (⊥ : M))) h)
    rw [disjoint_iff]
    exact Prod.ext (disjoint_iff.mp (hTdisj hx₁ hx₂ h12)) (by simp)

private lemma prod_inl_image_sSup (T : Set L) :
    sSup ((fun x : L ↦ (x, (⊥ : M))) '' T) = (sSup T, ⊥) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sSup, ← Set.image_comp]; simp
  · rw [Prod.snd_sSup]
    refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩
    exact le_rfl

/-- Left axis embedding `(l, ⊥)` preserves and reflects `(E1)` in `L × M`. -/
@[simp, grind =]
theorem prod_inl_isCondE1_iff {l : L} : IsCondE1 ((l, ⊥) : L × M) ↔ IsCondE1 l := by
  refine ⟨fun h ↦ ?_, fun hl ↦ ?_⟩
  · obtain ⟨hne, h1⟩ := isCondE1_iff.mp h
    refine isCondE1_iff.mpr ⟨fun hl0 ↦ hne (Prod.ext hl0 rfl), fun x y hle hinf ↦ ?_⟩
    have hle' : ((l, ⊥) : L × M) ≤ (x, ⊥) ⊔ (y, ⊥) := ⟨hle, bot_le⟩
    have hinf' : ((x, ⊥) : L × M) ⊓ (y, ⊥) = ⊥ := Prod.ext hinf (by simp)
    rcases h1 hle' hinf' with h1' | h2'
    exacts [Or.inl h1'.1, Or.inr h2'.1]
  · obtain ⟨hne, hl1⟩ := isCondE1_iff.mp hl
    refine isCondE1_iff.mpr ⟨fun h ↦ hne (congrArg Prod.fst h), fun u v hle hinf ↦ ?_⟩
    rcases hl1 hle.1 (congrArg Prod.fst hinf) with hlu | hlv
    exacts [Or.inl ⟨hlu, bot_le⟩, Or.inr ⟨hlv, bot_le⟩]

/-- Right axis embedding `(⊥, m)` preserves and reflects `(E1)` in `L × M`. -/
@[simp, grind =]
theorem prod_inr_isCondE1_iff {m : M} : IsCondE1 ((⊥, m) : L × M) ↔ IsCondE1 m := by
  rw [← orderIso_isCondE1_iff (OrderIso.prodComm (α := L) (β := M))]
  exact prod_inl_isCondE1_iff

/-- Left axis embedding `(l, ⊥)` preserves and reflects `(E2)` in `L × M`. -/
@[simp, grind =]
theorem prod_inl_isCondE2_iff {l : L} : IsCondE2 ((l, ⊥) : L × M) ↔ IsCondE2 l := by
  refine ⟨fun h ↦ ?_, fun hl ↦ ?_⟩
  · obtain ⟨hne, h2⟩ := isCondE2_iff.mp h
    refine isCondE2_iff.mpr ⟨fun hl0 ↦ hne (Prod.ext hl0 rfl), fun x y hinf heq ↦ ?_⟩
    have hinf' : ((x, ⊥) : L × M) ⊓ (y, ⊥) = ⊥ := Prod.ext hinf (by simp)
    have heq' : ((l, ⊥) : L × M) = (x, ⊥) ⊔ (y, ⊥) := Prod.ext heq (by simp)
    rcases h2 hinf' heq' with h1' | h2'
    exacts [Or.inl (congrArg Prod.fst h1'), Or.inr (congrArg Prod.fst h2')]
  · obtain ⟨hne, hl2⟩ := isCondE2_iff.mp hl
    refine isCondE2_iff.mpr ⟨fun h ↦ hne (congrArg Prod.fst h), fun u v hinf heq ↦ ?_⟩
    have hu2 : u.2 = ⊥ := le_bot_iff.mp (le_sup_left.trans (congrArg Prod.snd heq).symm.le)
    have hv2 : v.2 = ⊥ := le_bot_iff.mp (le_sup_right.trans (congrArg Prod.snd heq).symm.le)
    rcases hl2 (congrArg Prod.fst hinf) (congrArg Prod.fst heq) with hu1 | hv1
    exacts [Or.inl (Prod.ext hu1 hu2), Or.inr (Prod.ext hv1 hv2)]

/-- Right axis embedding `(⊥, m)` preserves and reflects `(E2)` in `L × M`. -/
@[simp, grind =]
theorem prod_inr_isCondE2_iff {m : M} : IsCondE2 ((⊥, m) : L × M) ↔ IsCondE2 m := by
  rw [← orderIso_isCondE2_iff (OrderIso.prodComm (α := L) (β := M))]
  exact prod_inl_isCondE2_iff

/-- Left axis embedding `(l, ⊥)` preserves and reflects `(E3)` in `L × M`. -/
@[simp, grind =]
theorem prod_inl_isCondE3_iff {l : L} : IsCondE3 ((l, ⊥) : L × M) ↔ IsCondE3 l := by
  refine ⟨fun h ↦ isCondE3_iff.mpr fun T hT hlT ↦ ?_, fun hl ↦ isCondE3_iff.mpr fun S hS hlS ↦ ?_⟩
  · have heq : ((l, ⊥) : L × M) = (sSup T, ⊥) := Prod.ext hlT rfl
    have hmem : ((l, ⊥) : L × M) ∈ (fun x : L ↦ (x, (⊥ : M))) '' T :=
      isCondE3_iff.mp h (prod_inl_image_tmd hT) (heq.trans (prod_inl_image_sSup T).symm)
    rcases hmem with ⟨t, ht, htl⟩
    have htl' : t = l := congrArg Prod.fst htl
    exact htl' ▸ ht
  · have hl_eq : l = sSup {x : L | x ≠ ⊥ ∧ ∃ m : M, (x, m) ∈ S} :=
      (congrArg Prod.fst hlS).trans (prod_fst_filter_ne_bot_sSup S).symm
    obtain ⟨_, m, hmS⟩ := isCondE3_iff.mp hl (prod_fst_filter_ne_bot_tmd hS) hl_eq
    have hm_bot : m = ⊥ := by
      have hle : m ≤ (sSup S).2 := (le_sSup hmS).2
      exact le_bot_iff.mp (hle.trans_eq (congrArg Prod.snd hlS).symm)
    exact hm_bot ▸ hmS

/-- Right axis embedding `(⊥, m)` preserves and reflects `(E3)` in `L × M`. -/
@[simp, grind =]
theorem prod_inr_isCondE3_iff {m : M} : IsCondE3 ((⊥, m) : L × M) ↔ IsCondE3 m := by
  rw [← orderIso_isCondE3_iff (OrderIso.prodComm (α := L) (β := M))]
  exact prod_inl_isCondE3_iff

/-- Left axis embedding `(l, ⊥)` preserves and reflects `IsAbsolutelyConnected` (`(E4)`) in
`L × M`. -/
@[simp, grind =]
theorem prod_inl_isAbsolutelyConnected_iff {l : L} :
    IsAbsolutelyConnected ((l, ⊥) : L × M) ↔ IsAbsolutelyConnected l := by
  refine ⟨fun h ↦ isAbsolutelyConnected_iff.mpr fun T hT hle ↦ ?_,
    fun hl ↦ isAbsolutelyConnected_iff.mpr fun S hS hle ↦ ?_⟩
  · have hle' : ((l, ⊥) : L × M) ≤ sSup ((fun x : L ↦ (x, (⊥ : M))) '' T) := by
      rw [prod_inl_image_sSup]; exact ⟨hle, le_rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := isAbsolutelyConnected_iff.mp h (prod_inl_image_tmd hT) hle'
    exact ⟨t, ht, hlt.1⟩
  · have hle' : l ≤ sSup {x : L | x ≠ ⊥ ∧ ∃ m : M, (x, m) ∈ S} := by
      rw [prod_fst_filter_ne_bot_sSup]; exact hle.1
    obtain ⟨x, ⟨_, m, hmS⟩, hlx⟩ :=
      isAbsolutelyConnected_iff.mp hl (prod_fst_filter_ne_bot_tmd hS) hle'
    exact ⟨(x, m), hmS, hlx, bot_le⟩

/-- Right axis embedding `(⊥, m)` preserves and reflects `IsAbsolutelyConnected` (`(E4)`) in
`L × M`. -/
@[simp, grind =]
theorem prod_inr_isAbsolutelyConnected_iff {m : M} :
    IsAbsolutelyConnected ((⊥, m) : L × M) ↔ IsAbsolutelyConnected m := by
  rw [← orderIso_isAbsolutelyConnected_iff (OrderIso.prodComm (α := L) (β := M))]
  exact prod_inl_isAbsolutelyConnected_iff

/-- Any pair `(l, m) : L × M` with both coordinates non-bottom fails `(E2)`, since
`(l, m) = (l, ⊥) ⊔ (⊥, m)` with `(l, ⊥) ⊓ (⊥, m) = ⊥`. -/
theorem prod_not_isCondE2_of_ne_bot {l : L} {m : M} (hl : l ≠ ⊥) (hm : m ≠ ⊥) :
    ¬ IsCondE2 (l, m) := by
  intro h
  have hinf : ((l, ⊥) : L × M) ⊓ (⊥, m) = ⊥ := Prod.ext (by simp) (by simp)
  have hsup : ((l, m) : L × M) = (l, ⊥) ⊔ (⊥, m) := Prod.ext (by simp) (by simp)
  rcases (isCondE2_iff.mp h).2 hinf hsup with h1 | h2
  · exact hm (congrArg Prod.snd h1).symm
  · exact hl (congrArg Prod.fst h2).symm

/-- Any pair `(l, m) : L × M` with both coordinates non-bottom fails `(E1)`. -/
theorem prod_not_isCondE1_of_ne_bot {l : L} {m : M} (hl : l ≠ ⊥) (hm : m ≠ ⊥) :
    ¬ IsCondE1 (l, m) :=
  fun h ↦ prod_not_isCondE2_of_ne_bot hl hm h.isCondE2

/-- Any pair `(l, m) : L × M` with both coordinates non-bottom fails `(E3)`. -/
theorem prod_not_isCondE3_of_ne_bot {l : L} {m : M} (hl : l ≠ ⊥) (hm : m ≠ ⊥) :
    ¬ IsCondE3 (l, m) :=
  fun h ↦ prod_not_isCondE2_of_ne_bot hl hm h.isCondE2

/-- Any pair `(l, m) : L × M` with both coordinates non-bottom fails `(E4)`. -/
theorem prod_not_isAbsolutelyConnected_of_ne_bot {l : L} {m : M} (hl : l ≠ ⊥) (hm : m ≠ ⊥) :
    ¬ IsAbsolutelyConnected (l, m) :=
  fun h ↦ prod_not_isCondE2_of_ne_bot hl hm h.isCondE2

/-- Complete characterization of `(E1)` in a product `L × M` of complete lattices. -/
theorem prod_isCondE1_iff {z : L × M} :
    IsCondE1 z ↔ (IsCondE1 z.1 ∧ z.2 = ⊥) ∨ (z.1 = ⊥ ∧ IsCondE1 z.2) := by
  rcases z with ⟨l, m⟩
  by_cases hl : l = ⊥
  · subst hl; simp
  · by_cases hm : m = ⊥
    · subst hm; simp
    · simp [hl, hm, prod_not_isCondE1_of_ne_bot hl hm]

/-- Complete characterization of `(E2)` in a product `L × M` of complete lattices. -/
theorem prod_isCondE2_iff {z : L × M} :
    IsCondE2 z ↔ (IsCondE2 z.1 ∧ z.2 = ⊥) ∨ (z.1 = ⊥ ∧ IsCondE2 z.2) := by
  rcases z with ⟨l, m⟩
  by_cases hl : l = ⊥
  · subst hl; simp
  · by_cases hm : m = ⊥
    · subst hm; simp
    · simp [hl, hm, prod_not_isCondE2_of_ne_bot hl hm]

/-- Complete characterization of `(E3)` in a product `L × M` of complete lattices. -/
theorem prod_isCondE3_iff {z : L × M} :
    IsCondE3 z ↔ (IsCondE3 z.1 ∧ z.2 = ⊥) ∨ (z.1 = ⊥ ∧ IsCondE3 z.2) := by
  rcases z with ⟨l, m⟩
  by_cases hl : l = ⊥
  · subst hl; simp
  · by_cases hm : m = ⊥
    · subst hm; simp
    · simp [hl, hm, prod_not_isCondE3_of_ne_bot hl hm]

/-- Complete characterization of `IsAbsolutelyConnected` (`(E4)`) in a product `L × M` of
complete lattices. -/
theorem prod_isAbsolutelyConnected_iff {z : L × M} :
    IsAbsolutelyConnected z ↔
      (IsAbsolutelyConnected z.1 ∧ z.2 = ⊥) ∨ (z.1 = ⊥ ∧ IsAbsolutelyConnected z.2) := by
  rcases z with ⟨l, m⟩
  by_cases hl : l = ⊥
  · subst hl; simp
  · by_cases hm : m = ⊥
    · subst hm; simp
    · simp [hl, hm, prod_not_isAbsolutelyConnected_of_ne_bot hl hm]

end ProductLattices

section ClosedsProductSeparation

private lemma not_discreteTopology_rat : ¬ DiscreteTopology ℚ := by
  intro hdisc
  have hopen : IsOpen ({(0 : ℚ)} : Set ℚ) := isOpen_discrete _
  have hemp : interior ({(0 : ℚ)} : Set ℚ) = ∅ :=
    Rat.interior_compact_eq_empty isCompact_singleton
  rw [hopen.interior_eq] at hemp
  exact Set.singleton_ne_empty (0 : ℚ) hemp

private lemma closeds_rat_isCondE2_iff_isCondE3 {a : TopologicalSpace.Closeds ℚ} :
    IsCondE2 a ↔ IsCondE3 a := by
  refine ⟨fun ha ↦ ?_, IsCondE3.isCondE2⟩
  obtain ⟨hne, hpre⟩ := closeds_isCondE2_iff_isConnected.mp ha
  have hsub : (a : Set ℚ).Subsingleton := hpre.subsingleton
  obtain ⟨x, hx⟩ := hne
  refine closeds_isCondE3_iff_singleton.mpr ⟨x, ?_⟩
  exact Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hsub hy hx))
    (Set.singleton_subset_iff.mpr hx)

/-- Source discrepancy counterexample on `ℚ`: in `TopologicalSpace.Closeds ℚ × Lattice.DiamondM3`,
conditions `(E2)` and `(E3)` define the exact same subset, even though `ℚ` is a non-discrete
Hausdorff space. -/
theorem closeds_rat_prod_diamondM3_setOf_isCondE2_eq_setOf_isCondE3 :
    {z : TopologicalSpace.Closeds ℚ × Lattice.DiamondM3 | IsCondE2 z} = {z | IsCondE3 z} := by
  ext z
  simp [prod_isCondE2_iff, prod_isCondE3_iff, closeds_rat_isCondE2_iff_isCondE3]

/-- Source discrepancy counterexample on `ℚ`: in `TopologicalSpace.Closeds ℚ × PentagonN5`,
conditions `(E2)` and `(E3)` define the exact same subset, even though `ℚ` is a non-discrete
Hausdorff space. -/
theorem closeds_rat_prod_pentagonN5_setOf_isCondE2_eq_setOf_isCondE3 :
    {z : TopologicalSpace.Closeds ℚ × PentagonN5 | IsCondE2 z} = {z | IsCondE3 z} := by
  ext z
  simp [prod_isCondE2_iff, prod_isCondE3_iff, closeds_rat_isCondE2_iff_isCondE3]

/-- Witnessed by `X = ℚ`, there exists a non-discrete Hausdorff space `X` for which `(E2)` and
`(E3)` coincide in both `TopologicalSpace.Closeds X × Lattice.DiamondM3` and
`TopologicalSpace.Closeds X × PentagonN5`. -/
theorem exists_nonDiscrete_t2Space_closeds_prod_condE2_eq_condE3 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ ¬ DiscreteTopology X ∧
        {z : TopologicalSpace.Closeds X × Lattice.DiamondM3 | IsCondE2 z} = {z | IsCondE3 z} ∧
        {z : TopologicalSpace.Closeds X × PentagonN5 | IsCondE2 z} = {z | IsCondE3 z} :=
  ⟨ℚ, inferInstance, inferInstance, not_discreteTopology_rat,
    closeds_rat_prod_diamondM3_setOf_isCondE2_eq_setOf_isCondE3,
    closeds_rat_prod_pentagonN5_setOf_isCondE2_eq_setOf_isCondE3⟩

section SharpSeparation
variable {X : Type*} [TopologicalSpace X] [T1Space X]

private lemma not_isCondE3_of_not_subsingleton {C : TopologicalSpace.Closeds X}
    (hsub : ¬ (C : Set X).Subsingleton) : ¬ IsCondE3 C := by
  intro h3
  obtain ⟨x, hx⟩ := closeds_isCondE3_iff_singleton.mp h3
  exact hsub (hx ▸ Set.subsingleton_singleton)

private lemma condE_pairwise_ne_of_witnesses {M : Type*} [CompleteLattice M]
    (C : TopologicalSpace.Closeds X) (hC_conn : IsConnected (C : Set X))
    (hC_nsub : ¬ (C : Set X).Subsingleton)
    (m₀ : M) (hm2 : IsCondE2 m₀) (hm3 : IsCondE3 m₀) (hm1 : ¬ IsCondE1 m₀) :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds X × M | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] := by
  have hC1 : IsCondE1 C := closeds_isCondE1_iff_isConnected.mpr hC_conn
  have hC2 : IsCondE2 C := closeds_isCondE2_iff_isConnected.mpr hC_conn
  have hC3 : ¬ IsCondE3 C := not_isCondE3_of_not_subsingleton hC_nsub
  have hC4 : ¬ IsAbsolutelyConnected C := fun h ↦ hC3 h.isCondE3
  have hm4 : ¬ IsAbsolutelyConnected m₀ := fun h ↦ hm1 h.isCondE1
  have ne_of_mem_left {A B : Set (TopologicalSpace.Closeds X × M)}
      {w : TopologicalSpace.Closeds X × M} (hwA : w ∈ A) (hwB : w ∉ B) : A ≠ B :=
    fun heq ↦ hwB (heq ▸ hwA)
  have ne_of_mem_right {A B : Set (TopologicalSpace.Closeds X × M)}
      {w : TopologicalSpace.Closeds X × M} (hwA : w ∉ A) (hwB : w ∈ B) : A ≠ B :=
    fun heq ↦ hwA (heq.symm ▸ hwB)
  refine List.Pairwise.cons (fun _ h ↦ ?_) <|
    List.Pairwise.cons (fun _ h ↦ ?_) <|
    List.Pairwise.cons (fun _ h ↦ ?_) (List.pairwise_singleton _ _)
  · rcases List.mem_cons.mp h with rfl | h
    · exact ne_of_mem_right (w := (⊥, m₀)) (by simp [hm1]) (by simp [hm2])
    · rcases List.mem_cons.mp h with rfl | h
      · exact ne_of_mem_right (w := (⊥, m₀)) (by simp [hm1]) (by simp [hm3])
      · rw [List.mem_singleton.mp h]
        exact ne_of_mem_left (w := (C, ⊥)) (by simp [hC1]) (by simp [hC4])
  · rcases List.mem_cons.mp h with rfl | h
    · exact ne_of_mem_left (w := (C, ⊥)) (by simp [hC2]) (by simp [hC3])
    · rw [List.mem_singleton.mp h]
      exact ne_of_mem_left (w := (⊥, m₀)) (by simp [hm2]) (by simp [hm4])
  · rw [List.mem_singleton.mp h]
    exact ne_of_mem_left (w := (⊥, m₀)) (by simp [hm3]) (by simp [hm4])

private lemma condE_pairwise_ne_iff_of_witness {M : Type*} [CompleteLattice M]
    (m₀ : M) (hm2 : IsCondE2 m₀) (hm3 : IsCondE3 m₀) (hm1 : ¬ IsCondE1 m₀)
    (hm23 : ∀ m : M, IsCondE2 m ↔ IsCondE3 m) :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds X × M | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] ↔
      ∃ C : TopologicalSpace.Closeds X, IsConnected (C : Set X) ∧ ¬ (C : Set X).Subsingleton := by
  refine ⟨fun hpw ↦ ?_, fun ⟨C, hconn, hnsub⟩ ↦
    condE_pairwise_ne_of_witnesses C hconn hnsub m₀ hm2 hm3 hm1⟩
  by_contra! hall
  have h23 : {z : TopologicalSpace.Closeds X × M | IsCondE2 z} = {z | IsCondE3 z} := by
    ext z
    have hX : IsCondE2 z.1 ↔ IsCondE3 z.1 := by
      refine ⟨fun hz2 ↦ ?_, IsCondE3.isCondE2⟩
      have hconn := closeds_isCondE2_iff_isConnected.mp hz2
      have hsub := hall z.1 hconn
      obtain ⟨x, hx⟩ := hconn.1
      exact closeds_isCondE3_iff_singleton.mpr ⟨x,
        Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hsub hy hx))
          (Set.singleton_subset_iff.mpr hx)⟩
    simp [prod_isCondE2_iff, prod_isCondE3_iff, hX, hm23]
  simp only [List.pairwise_cons, List.mem_cons] at hpw
  exact hpw.2.1 _ (Or.inl rfl) h23

/-- Sharp characterization for `TopologicalSpace.Closeds X × Lattice.DiamondM3` over any $T_1$
(in particular Hausdorff) space `X`: the four subsets defined by `(E1)`, `(E2)`, `(E3)`, and `(E4)`
are pairwise distinct if and only if `X` possesses a connected closed subset that is not a
subsingleton. -/
theorem closeds_prod_diamondM3_condE_pairwise_ne_iff :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds X × Lattice.DiamondM3 | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] ↔
      ∃ C : TopologicalSpace.Closeds X, IsConnected (C : Set X) ∧ ¬ (C : Set X).Subsingleton :=
  condE_pairwise_ne_iff_of_witness .atomA diamondM3_isCondE2_atomA diamondM3_isCondE3_atomA
    diamondM3_not_isCondE1_atomA fun m ↦ by simp

/-- Sharp characterization for `TopologicalSpace.Closeds X × PentagonN5` over any $T_1$ (in
particular Hausdorff) space `X`: the four subsets defined by `(E1)`, `(E2)`, `(E3)`, and `(E4)` are
pairwise distinct if and only if `X` possesses a connected closed subset that is not a
subsingleton. -/
theorem closeds_prod_pentagonN5_condE_pairwise_ne_iff :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds X × PentagonN5 | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] ↔
      ∃ C : TopologicalSpace.Closeds X, IsConnected (C : Set X) ∧ ¬ (C : Set X).Subsingleton :=
  condE_pairwise_ne_iff_of_witness .b pentagonN5_isCondE2_b pentagonN5_isCondE3_b
    pentagonN5_not_isCondE1_b fun m ↦ by simp

/-- Repaired separation theorem for `TopologicalSpace.Closeds X × Lattice.DiamondM3`: whenever a
$T_1$ (in particular Hausdorff) space `X` admits a connected closed subset with at least two
points, the four subsets defined by `(E1)`–`(E4)` are pairwise distinct. -/
theorem closeds_prod_diamondM3_condE_pairwise_ne
    (hconn : ∃ C : TopologicalSpace.Closeds X,
      IsConnected (C : Set X) ∧ ¬ (C : Set X).Subsingleton) :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds X × Lattice.DiamondM3 | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] :=
  closeds_prod_diamondM3_condE_pairwise_ne_iff.mpr hconn

/-- Repaired separation theorem for `TopologicalSpace.Closeds X × PentagonN5`: whenever a $T_1$
(in particular Hausdorff) space `X` admits a connected closed subset with at least two points, the
four subsets defined by `(E1)`–`(E4)` are pairwise distinct. -/
theorem closeds_prod_pentagonN5_condE_pairwise_ne
    (hconn : ∃ C : TopologicalSpace.Closeds X,
      IsConnected (C : Set X) ∧ ¬ (C : Set X).Subsingleton) :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds X × PentagonN5 | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] :=
  closeds_prod_pentagonN5_condE_pairwise_ne_iff.mpr hconn

end SharpSeparation

private lemma exists_connected_closed_not_subsingleton_real :
    ∃ C : TopologicalSpace.Closeds ℝ, IsConnected (C : Set ℝ) ∧ ¬ (C : Set ℝ).Subsingleton := by
  refine ⟨⟨Set.Icc (0 : ℝ) 1, isClosed_Icc⟩, isConnected_Icc zero_le_one, fun hsub ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := hsub (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  exact zero_ne_one h01

/-- Unconditional separation of `(E1)`–`(E4)` in
`TopologicalSpace.Closeds ℝ × Lattice.DiamondM3`: all four element-condition subsets are pairwise
distinct. -/
theorem closeds_real_prod_diamondM3_condE_pairwise_ne :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds ℝ × Lattice.DiamondM3 | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] :=
  closeds_prod_diamondM3_condE_pairwise_ne exists_connected_closed_not_subsingleton_real

/-- Unconditional separation of `(E1)`–`(E4)` in `TopologicalSpace.Closeds ℝ × PentagonN5`: all
four element-condition subsets are pairwise distinct. -/
theorem closeds_real_prod_pentagonN5_condE_pairwise_ne :
    List.Pairwise (· ≠ ·)
      [{z : TopologicalSpace.Closeds ℝ × PentagonN5 | IsCondE1 z},
       {z | IsCondE2 z},
       {z | IsCondE3 z},
       {z | IsAbsolutelyConnected z}] :=
  closeds_prod_pentagonN5_condE_pairwise_ne exists_connected_closed_not_subsingleton_real

end ClosedsProductSeparation

end Papers.arxiv_2501_19226
