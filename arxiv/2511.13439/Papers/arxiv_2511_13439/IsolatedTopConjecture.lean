module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2511_13439.TransferSystem

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Isolated-Top Connected-Component Conjecture, Structural Criteria, and Group Verifications

This module formalizes the open connected-component conjecture on lesser simply paired (LSP)
$G$-transfer systems and compatibility with `adjoinBotTop`, together with a complete structural
analysis and concrete group verifications under standard Lean axioms:

1. **Undirected connected components and `adjoinBotTop`**: `TransferSystem.undirRel`,
   `TransferSystem.SameComponent`, `TransferSystem.componentSetoid`, exact characterization of the
   connected component of `⊥` (`TransferSystem.sameComponent_bot_iff`),
   `TransferSystem.HasTwoComponentsIsolatedTop`, and the closed-form edge formula
   `TransferSystem.adjoinBotTop_rel_iff` for adjoining `⊥ → ⊤`.
2. **Isolated-top component conjecture**: `IsolatedTopComponentConjecture`, asking whether every
   $G$-transfer system with two connected components whose `⊤`-component has only `⊤ → ⊤` fails
   to be LSP and forms a compatible pair with `T.adjoinBotTop`.
3. **General structural theorems and height-two classification**:
   - Non-LSP half (`TransferSystem.not_isLesserSimplyPaired_of_ne_bot_of_isolated_top`): holds
     unconditionally for every non-trivial transfer system `T ≠ ⊥` with `⊤` isolated.
   - Compatibility half (`TransferSystem.isCompatiblePair_adjoinBotTop_iff_isSaturated`): when
     every proper subgroup is connected to `⊥`, `T.IsCompatiblePair T.adjoinBotTop` holds iff
     `T.IsSaturated` (while `T.IsCompatiblePair T.saturatedHull.adjoinBotTop` always holds).
   - Complete group-level criterion (`isolatedTopComponentConjecture_iff_height_two`): for any
     nontrivial group `G`, `IsolatedTopComponentConjecture G` holds if and only if `Subgroup G`
     contains a proper nontrivial subgroup and no strict chain `⊥ < K < H < ⊤`.
4. **Concrete group verifications and sharp negative examples**:
   - Positive verifications for semiprime-order groups
     (`isolatedTopComponentConjecture_of_card_eq_prime_mul_prime`), yielding $C_{p^2}$
     (`isolatedTopComponentConjecture_zmod_sq`), $C_{pq}$
     (`isolatedTopComponentConjecture_zmod_mul`), and $D_p$
     (`isolatedTopComponentConjecture_dihedralPrime`).
   - Sharp unsaturated counterexample on $C_8$ (`botStar_zmod_eight_counterexample`,
     `not_isolatedTopComponentConjecture_zmod_eight`) and prime-order boundary case on $C_p$
     (`not_isolatedTopComponentConjecture_zmod_prime`).

## Main declarations

- `Papers.arxiv_2511_13439.TransferSystem.undirRel`,
  `Papers.arxiv_2511_13439.TransferSystem.SameComponent`,
  `Papers.arxiv_2511_13439.TransferSystem.componentSetoid`,
  `Papers.arxiv_2511_13439.TransferSystem.sameComponent_bot_iff`,
  `Papers.arxiv_2511_13439.TransferSystem.HasTwoComponentsIsolatedTop`,
  `Papers.arxiv_2511_13439.TransferSystem.adjoinBotTop`,
  `Papers.arxiv_2511_13439.TransferSystem.adjoinBotTop_rel_iff`
- `Papers.arxiv_2511_13439.IsolatedTopComponentConjecture`,
  `Papers.arxiv_2511_13439.TransferSystem.isSaturated_of_isCompatiblePair_adjoinBotTop`,
  `Papers.arxiv_2511_13439.TransferSystem.isCompatiblePair_adjoinBotTop_of_isSaturated`,
  `Papers.arxiv_2511_13439.TransferSystem.isCompatiblePair_adjoinBotTop_iff_isSaturated`,
  `Papers.arxiv_2511_13439.TransferSystem.isCompatiblePair_adjoinBotTop_saturatedHull`,
  `Papers.arxiv_2511_13439.TransferSystem.not_isLesserSimplyPaired_of_ne_bot_of_isolated_top`,
  `Papers.arxiv_2511_13439.TransferSystem.botStar`,
  `Papers.arxiv_2511_13439.isolatedTopComponentConjecture_iff_height_two`
- `Papers.arxiv_2511_13439.isolatedTopComponentConjecture_of_card_eq_prime_mul_prime`,
  `Papers.arxiv_2511_13439.isolatedTopComponentConjecture_zmod_sq`,
  `Papers.arxiv_2511_13439.isolatedTopComponentConjecture_zmod_mul`,
  `Papers.arxiv_2511_13439.isolatedTopComponentConjecture_dihedralPrime`,
  `Papers.arxiv_2511_13439.botStar_zmod_eight_counterexample`,
  `Papers.arxiv_2511_13439.not_isolatedTopComponentConjecture_zmod_eight`,
  `Papers.arxiv_2511_13439.not_isolatedTopComponentConjecture_zmod_prime`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2): open conjecture on LSP transfer systems and the connected component of
  $G$ (lines 1034–1038), verified on the Hasse-diagram families $C_{p^2}$, $C_{pq}$, and $D_p$
  (lines 1009–1017).

## Formalization Notes

None (lines 1036–1038 state an open `\begin{conjecture}` rather than a claimed theorem).
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

namespace TransferSystem

/-! ### 1. Undirected Connected Components and Adjoining `⊥ → ⊤` -/

section Components

variable {G : Type*} [Group G]

/-- Symmetrized single-step adjacency relation of a $G$-transfer system `T`. -/
def undirRel (T : TransferSystem G) (K H : Subgroup G) : Prop :=
  T.rel K H ∨ T.rel H K

/-- Definitional equation for `TransferSystem.undirRel`. -/
theorem undirRel_def (T : TransferSystem G) (K H : Subgroup G) :
    T.undirRel K H = (T.rel K H ∨ T.rel H K) := rfl

@[simp, grind =]
theorem undirRel_iff (T : TransferSystem G) (K H : Subgroup G) :
    T.undirRel K H ↔ T.rel K H ∨ T.rel H K := Iff.rfl

/-- Reflexivity of `TransferSystem.undirRel`. -/
theorem undirRel_refl (T : TransferSystem G) (H : Subgroup G) : T.undirRel H H :=
  Or.inl (T.refl H)

/-- Symmetry of `TransferSystem.undirRel`. -/
theorem undirRel_symm {T : TransferSystem G} {K H : Subgroup G} (h : T.undirRel K H) :
    T.undirRel H K := h.symm

/-- Two subgroups lie in the same undirected connected component of a $G$-transfer system `T` if
they are linked by a finite undirected path of transfer edges. -/
def SameComponent (T : TransferSystem G) (K H : Subgroup G) : Prop :=
  Relation.ReflTransGen T.undirRel K H

/-- Definitional equation for `TransferSystem.SameComponent`. -/
theorem sameComponent_def (T : TransferSystem G) (K H : Subgroup G) :
    T.SameComponent K H = Relation.ReflTransGen T.undirRel K H := rfl

@[simp, grind =]
theorem sameComponent_iff (T : TransferSystem G) (K H : Subgroup G) :
    T.SameComponent K H ↔ Relation.ReflTransGen T.undirRel K H := Iff.rfl

/-- Reflexivity of `TransferSystem.SameComponent`. -/
@[refl]
theorem SameComponent.refl (T : TransferSystem G) (H : Subgroup G) : T.SameComponent H H :=
  Relation.ReflTransGen.refl

/-- Symmetry of `TransferSystem.SameComponent`. -/
@[symm]
theorem SameComponent.symm {T : TransferSystem G} {K H : Subgroup G} (h : T.SameComponent K H) :
    T.SameComponent H K := by
  induction h with
  | refl => exact SameComponent.refl T K
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (undirRel_symm hbc)).trans ih

/-- Transitivity of `TransferSystem.SameComponent`. -/
@[trans]
theorem SameComponent.trans {T : TransferSystem G} {L K H : Subgroup G}
    (h₁ : T.SameComponent L K) (h₂ : T.SameComponent K H) : T.SameComponent L H :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Every directed edge `K → H` in `T` places `K` and `H` in the same connected component. -/
theorem SameComponent.of_rel {T : TransferSystem G} {K H : Subgroup G} (h : T.rel K H) :
    T.SameComponent K H :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Every reverse edge `H → K` in `T` places `K` and `H` in the same connected component. -/
theorem SameComponent.of_rel_symm {T : TransferSystem G} {K H : Subgroup G} (h : T.rel H K) :
    T.SameComponent K H :=
  Relation.ReflTransGen.single (Or.inr h)

/-- Setoid of undirected connected components of a $G$-transfer system `T` on `Subgroup G`. -/
def componentSetoid (T : TransferSystem G) : Setoid (Subgroup G) where
  r := T.SameComponent
  iseqv := ⟨SameComponent.refl T, SameComponent.symm, SameComponent.trans⟩

/-- Definitional equation for `TransferSystem.componentSetoid`. -/
theorem componentSetoid_def (T : TransferSystem G) :
    T.componentSetoid =
      ⟨T.SameComponent, ⟨SameComponent.refl T, SameComponent.symm, SameComponent.trans⟩⟩ := rfl

/-- Relation characterization for `TransferSystem.componentSetoid`. -/
theorem componentSetoid_rel (T : TransferSystem G) (K H : Subgroup G) :
    T.componentSetoid.r K H ↔ T.SameComponent K H := Iff.rfl

/-- By transitivity and restriction along `⊥`, the connected component of `⊥` in any $G$-transfer
system consists precisely of those subgroups `H` with `⊥ → H` in `T`. -/
theorem sameComponent_bot_iff (T : TransferSystem G) (H : Subgroup G) :
    T.SameComponent ⊥ H ↔ T.rel ⊥ H := by
  refine ⟨fun h ↦ ?_, SameComponent.of_rel⟩
  induction h with
  | refl => exact T.refl ⊥
  | tail _ hbc ih =>
    rcases hbc with h_up | h_down
    · exact T.trans ih h_up
    · simpa only [bot_inf_eq] using T.restrict ih (T.le_of_rel h_down)

/-- In the trivial transfer system `⊥`, connected components are singletons. -/
theorem sameComponent_of_eq_bot {K H : Subgroup G}
    (h : (⊥ : TransferSystem G).SameComponent K H) : K = H := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rcases hbc with h_up | h_down
    · exact ih.trans h_up
    · exact ih.trans h_down.symm

/-- When no proper subgroup maps to `⊤` in `T`, the connected component of `⊤` is `{⊤}`. -/
theorem sameComponent_top_iff_of_isolated_top {T : TransferSystem G}
    (hiso : ∀ K : Subgroup G, T.rel K ⊤ → K = ⊤) (H : Subgroup G) :
    T.SameComponent ⊤ H ↔ H = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ SameComponent.refl T ⊤⟩
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    rcases hbc with h_up | h_down
    · exact top_unique (T.le_of_rel h_up)
    · exact hiso _ h_down

/-- Hypothesis that `T` has two connected components, one containing `⊥` and one containing `⊤`,
and the connected component containing `⊤` has only the reflexive edge `⊤ → ⊤`. -/
def HasTwoComponentsIsolatedTop (T : TransferSystem G) : Prop :=
  Nat.card (Quotient T.componentSetoid) = 2 ∧ ¬ T.SameComponent ⊥ ⊤ ∧
    ∀ ⦃K H : Subgroup G⦄,
      T.SameComponent ⊤ K → T.SameComponent ⊤ H → T.rel K H → K = ⊤ ∧ H = ⊤

/-- Definitional equation for `TransferSystem.HasTwoComponentsIsolatedTop`. -/
theorem hasTwoComponentsIsolatedTop_def (T : TransferSystem G) :
    T.HasTwoComponentsIsolatedTop =
      (Nat.card (Quotient T.componentSetoid) = 2 ∧ ¬ T.SameComponent ⊥ ⊤ ∧
        ∀ ⦃K H : Subgroup G⦄,
          T.SameComponent ⊤ K → T.SameComponent ⊤ H → T.rel K H → K = ⊤ ∧ H = ⊤) := rfl

@[simp, grind =]
theorem hasTwoComponentsIsolatedTop_iff (T : TransferSystem G) :
    T.HasTwoComponentsIsolatedTop ↔
      Nat.card (Quotient T.componentSetoid) = 2 ∧ ¬ T.SameComponent ⊥ ⊤ ∧
        ∀ ⦃K H : Subgroup G⦄,
          T.SameComponent ⊤ K → T.SameComponent ⊤ H → T.rel K H → K = ⊤ ∧ H = ⊤ := Iff.rfl

/-- Characterization of `HasTwoComponentsIsolatedTop` in terms of exhaustive component membership
and singleton `⊤`-component. -/
theorem hasTwoComponentsIsolatedTop_iff_components (T : TransferSystem G) :
    T.HasTwoComponentsIsolatedTop ↔
      ¬ T.SameComponent ⊥ ⊤ ∧
        (∀ H : Subgroup G, T.SameComponent ⊥ H ∨ T.SameComponent ⊤ H) ∧
        (∀ H : Subgroup G, T.SameComponent ⊤ H → H = ⊤) := by
  let q : Subgroup G → Quotient T.componentSetoid := Quotient.mk T.componentSetoid
  have hq : ∀ {K H : Subgroup G}, q K = q H ↔ T.SameComponent K H := Quotient.eq
  let f : Fin 2 → Quotient T.componentSetoid := ![q ⊥, q ⊤]
  have hf_inj_of_ne : ¬ T.SameComponent ⊥ ⊤ → Function.Injective f := fun hne i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [rfl, (hne (hq.mp hij)).elim, (hne (hq.mp hij.symm)).elim, rfl]
  constructor
  · rintro ⟨hcard, hne, hedge⟩
    have : Finite (Quotient T.componentSetoid) := Nat.finite_of_card_ne_zero (by omega)
    have hbij : Function.Bijective f :=
      (Nat.bijective_iff_injective_and_card f).mpr ⟨hf_inj_of_ne hne, by rw [Nat.card_fin, hcard]⟩
    have hiso : ∀ K : Subgroup G, T.rel K ⊤ → K = ⊤ := fun K hK ↦
      (hedge (SameComponent.of_rel_symm hK) (SameComponent.refl T ⊤) hK).1
    refine ⟨hne, fun H ↦ ?_, fun H hH ↦ (sameComponent_top_iff_of_isolated_top hiso H).mp hH⟩
    obtain ⟨i, hi⟩ := hbij.2 (q H)
    fin_cases i
    · exact Or.inl (hq.mp hi)
    · exact Or.inr (hq.mp hi)
  · rintro ⟨hne, hexh, htop⟩
    have hsurj : Function.Surjective f := fun x ↦ by
      obtain ⟨H, rfl⟩ := Quotient.exists_rep x
      rcases hexh H with h0 | h1
      · exact ⟨0, hq.mpr h0⟩
      · exact ⟨1, hq.mpr h1⟩
    have hcard : Nat.card (Quotient T.componentSetoid) = 2 :=
      (Nat.card_eq_of_bijective f ⟨hf_inj_of_ne hne, hsurj⟩).symm.trans (Nat.card_fin 2)
    exact ⟨hcard, hne, fun _ _ hK hH _ ↦ ⟨htop _ hK, htop _ hH⟩⟩

/-- Edge-level characterization of `HasTwoComponentsIsolatedTop`: `⊥ ≠ ⊤`, every proper subgroup
receives an edge from `⊥`, and no proper subgroup maps to `⊤`. -/
theorem hasTwoComponentsIsolatedTop_iff_rel_top (T : TransferSystem G) :
    T.HasTwoComponentsIsolatedTop ↔
      (⊥ : Subgroup G) ≠ ⊤ ∧
        (∀ H : Subgroup G, H ≠ ⊤ → T.rel ⊥ H) ∧
        (∀ K : Subgroup G, T.rel K ⊤ → K = ⊤) := by
  rw [hasTwoComponentsIsolatedTop_iff_components]
  constructor
  · rintro ⟨hne, hexh, htop⟩
    refine ⟨fun hEq ↦ hne (hEq ▸ SameComponent.refl T ⊥), fun H hH ↦ ?_,
      fun K hK ↦ htop K (SameComponent.of_rel_symm hK)⟩
    exact (sameComponent_bot_iff T H).mp ((hexh H).resolve_right fun h ↦ hH (htop H h))
  · rintro ⟨hbt, hbot, hiso⟩
    have htop : ∀ H : Subgroup G, T.SameComponent ⊤ H → H = ⊤ :=
      fun H hH ↦ (sameComponent_top_iff_of_isolated_top hiso H).mp hH
    refine ⟨fun h ↦ hbt (htop ⊥ h.symm), fun H ↦ ?_, htop⟩
    by_cases hH : H = ⊤
    · exact Or.inr (hH ▸ SameComponent.refl T ⊤)
    · exact Or.inl ((sameComponent_bot_iff T H).mpr (hbot H hH))

/-- The $G$-transfer system generated by adjoining the edge `(⊥, ⊤)` to `T`. -/
def adjoinBotTop (T : TransferSystem G) : TransferSystem G :=
  generate (insert (⊥, ⊤) {p : Subgroup G × Subgroup G | T.rel p.1 p.2})

/-- Definitional equation for `TransferSystem.adjoinBotTop`. -/
theorem adjoinBotTop_def (T : TransferSystem G) :
    T.adjoinBotTop = generate (insert (⊥, ⊤) {p : Subgroup G × Subgroup G | T.rel p.1 p.2}) := rfl

private def adjoinBotTopExplicit (T : TransferSystem G) : TransferSystem G where
  rel K H := T.rel K H ∨ K = ⊥
  le_of_rel := by rintro K H (h | rfl); exacts [T.le_of_rel h, bot_le]
  refl H := Or.inl (T.refl H)
  trans := by
    rintro L K H (h₁ | rfl) (h₂ | rfl)
    exacts [Or.inl (T.trans h₁ h₂), Or.inr (le_bot_iff.mp (T.le_of_rel h₁)),
      Or.inr rfl, Or.inr rfl]
  restrict := by
    rintro K H L (h | rfl) hLH
    exacts [Or.inl (T.restrict h hLH), Or.inr (bot_inf_eq L)]
  conj g := by
    rintro (h | rfl)
    exacts [Or.inl (T.conj g h), Or.inr (Subgroup.smul_bot _)]

/-- Closed-form edge characterization of `T.adjoinBotTop`: adjoining `⊥ → ⊤` adds precisely all
edges out of `⊥`. -/
@[simp, grind =]
theorem adjoinBotTop_rel_iff (T : TransferSystem G) (K H : Subgroup G) :
    T.adjoinBotTop.rel K H ↔ T.rel K H ∨ K = ⊥ := by
  have hle : T.adjoinBotTop ≤ adjoinBotTopExplicit T := by
    rw [adjoinBotTop_def, generate_le_iff]
    rintro p (rfl | hp) _
    exacts [Or.inr rfl, Or.inl hp]
  have hge : adjoinBotTopExplicit T ≤ T.adjoinBotTop := by
    rintro K H (hKH | rfl)
    · exact rel_generate_of_mem (p := (K, H)) (Set.mem_insert_of_mem _ hKH) (T.le_of_rel hKH)
    · have hbt : T.adjoinBotTop.rel ⊥ ⊤ := rel_generate_of_mem (Set.mem_insert _ _) bot_le
      simpa only [bot_inf_eq] using T.adjoinBotTop.restrict hbt (le_top : H ≤ ⊤)
  exact ⟨fun h ↦ hle K H h, fun h ↦ hge K H h⟩

/-- Every transfer system is contained in `T.adjoinBotTop`. -/
theorem le_adjoinBotTop (T : TransferSystem G) : T ≤ T.adjoinBotTop :=
  fun K H h ↦ (adjoinBotTop_rel_iff T K H).mpr (Or.inl h)

/-- `T.adjoinBotTop` is always connected. -/
theorem isConnected_adjoinBotTop (T : TransferSystem G) : T.adjoinBotTop.IsConnected :=
  (adjoinBotTop_rel_iff T ⊥ ⊤).mpr (Or.inr rfl)

end Components

end TransferSystem

/-! ### 2. Isolated-Top Connected-Component Conjecture -/

/-- Open conjecture on $G$-transfer systems with two connected components whose `⊤`-component has
only `⊤ → ⊤`: every such transfer system is not lesser simply paired and forms a compatible pair
with `T.adjoinBotTop`. -/
def IsolatedTopComponentConjecture (G : Type*) [Group G] : Prop :=
  ∀ T : TransferSystem G,
    T.HasTwoComponentsIsolatedTop →
      ¬ T.IsLesserSimplyPaired ∧ T.IsCompatiblePair T.adjoinBotTop

/-- Definitional equation for `IsolatedTopComponentConjecture`. -/
theorem isolatedTopComponentConjecture_def (G : Type*) [Group G] :
    IsolatedTopComponentConjecture G =
      (∀ T : TransferSystem G,
        T.HasTwoComponentsIsolatedTop →
          ¬ T.IsLesserSimplyPaired ∧ T.IsCompatiblePair T.adjoinBotTop) := rfl

@[simp, grind =]
theorem isolatedTopComponentConjecture_iff (G : Type*) [Group G] :
    IsolatedTopComponentConjecture G ↔
      ∀ T : TransferSystem G,
        T.HasTwoComponentsIsolatedTop →
          ¬ T.IsLesserSimplyPaired ∧ T.IsCompatiblePair T.adjoinBotTop := Iff.rfl

/-! ### 3. General Structural Theorems and Height-Two Classification -/

namespace TransferSystem

section Structural

variable {G : Type*} [Group G]

private lemma conjAct_smul_top (g : G) : ConjAct.toConjAct g • (⊤ : Subgroup G) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ ⟨g⁻¹ * x * g, Subgroup.mem_top _, by
    simp [ConjAct.toConjAct_smul, mul_assoc]⟩

private lemma conjAct_smul_eq_top_iff (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = ⊤ ↔ H = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ conjAct_smul_top g⟩
  have h' := (congrArg ((ConjAct.toConjAct g)⁻¹ • ·) h).trans
    (ConjAct.toConjAct_inv g ▸ conjAct_smul_top g⁻¹)
  rwa [inv_smul_smul] at h'

/-- If `(T, T.adjoinBotTop)` is a compatible pair, then `T` is saturated. -/
theorem isSaturated_of_isCompatiblePair_adjoinBotTop {T : TransferSystem G}
    (h : T.IsCompatiblePair T.adjoinBotTop) : T.IsSaturated := by
  intro L K H hLK hKH hLH
  have hrefl : T.adjoinBotTop.rel (L ⊓ K) L := by
    rw [inf_of_le_left hLK]; exact T.adjoinBotTop.refl L
  rcases (adjoinBotTop_rel_iff T K H).mp (h.2 (hLK.trans hKH) hKH hLH hrefl) with hrel | rfl
  · exact hrel
  · exact (le_bot_iff.mp hLK) ▸ hLH

/-- When every proper subgroup receives an edge from `⊥` in `T`, saturation of `T` implies that
`(T, T.adjoinBotTop)` is a compatible pair. -/
theorem isCompatiblePair_adjoinBotTop_of_isSaturated {T : TransferSystem G}
    (hbot : ∀ H : Subgroup G, H ≠ ⊤ → T.rel ⊥ H) (hT : T.IsSaturated) :
    T.IsCompatiblePair T.adjoinBotTop := by
  refine ⟨le_adjoinBotTop T, fun {A B C} _ hCA hBA hBC ↦ ?_⟩
  rcases (adjoinBotTop_rel_iff T (B ⊓ C) B).mp hBC with hBC_rel | hBC_bot
  · exact (adjoinBotTop_rel_iff T C A).mpr
      (Or.inl (hT inf_le_right hCA (T.trans hBC_rel hBA)))
  · by_cases hB : B = ⊤
    · have hC : C = ⊥ := by rw [← top_inf_eq C, ← hB, hBC_bot]
      exact (adjoinBotTop_rel_iff T C A).mpr (Or.inr hC)
    · have hBC_T : T.rel (B ⊓ C) B := hBC_bot ▸ hbot B hB
      exact (adjoinBotTop_rel_iff T C A).mpr
        (Or.inl (hT inf_le_right hCA (T.trans hBC_T hBA)))

/-- When every proper subgroup receives an edge from `⊥` in `T`, `(T, T.adjoinBotTop)` is a
compatible pair if and only if `T` is saturated. -/
theorem isCompatiblePair_adjoinBotTop_iff_isSaturated {T : TransferSystem G}
    (hbot : ∀ H : Subgroup G, H ≠ ⊤ → T.rel ⊥ H) :
    T.IsCompatiblePair T.adjoinBotTop ↔ T.IsSaturated :=
  ⟨isSaturated_of_isCompatiblePair_adjoinBotTop,
    isCompatiblePair_adjoinBotTop_of_isSaturated hbot⟩

/-- For any transfer system `T` satisfying `HasTwoComponentsIsolatedTop`, compatibility with
`T.adjoinBotTop` is equivalent to saturation of `T`. -/
theorem HasTwoComponentsIsolatedTop.isCompatiblePair_adjoinBotTop_iff_isSaturated
    {T : TransferSystem G} (hT : T.HasTwoComponentsIsolatedTop) :
    T.IsCompatiblePair T.adjoinBotTop ↔ T.IsSaturated :=
  TransferSystem.isCompatiblePair_adjoinBotTop_iff_isSaturated
    ((hasTwoComponentsIsolatedTop_iff_rel_top T).mp hT).2.1

/-- When every proper subgroup receives an edge from `⊥` in `T`, `T` forms a compatible pair with
`T.saturatedHull.adjoinBotTop`. -/
theorem isCompatiblePair_adjoinBotTop_saturatedHull {T : TransferSystem G}
    (hbot : ∀ H : Subgroup G, H ≠ ⊤ → T.rel ⊥ H) :
    T.IsCompatiblePair T.saturatedHull.adjoinBotTop := by
  have hcompat := isCompatiblePair_adjoinBotTop_of_isSaturated
    (fun H hH ↦ le_saturatedHull T ⊥ H (hbot H hH)) (isSaturated_saturatedHull T)
  exact ⟨(le_saturatedHull T).trans (le_adjoinBotTop T.saturatedHull),
    fun {_ _ _} hBA hCA hrel hBC ↦ hcompat.2 hBA hCA (le_saturatedHull T _ _ hrel) hBC⟩

/-- Every transfer system satisfying `HasTwoComponentsIsolatedTop` is compatible with
`T.saturatedHull.adjoinBotTop`. -/
theorem HasTwoComponentsIsolatedTop.isCompatiblePair_adjoinBotTop_saturatedHull
    {T : TransferSystem G} (hT : T.HasTwoComponentsIsolatedTop) :
    T.IsCompatiblePair T.saturatedHull.adjoinBotTop :=
  TransferSystem.isCompatiblePair_adjoinBotTop_saturatedHull
    ((hasTwoComponentsIsolatedTop_iff_rel_top T).mp hT).2.1

variable (G) in
/-- Largest saturated $G$-transfer system in which `⊤` has no incoming edges from proper
subgroups. -/
private def isolatedTopMaxSaturated : TransferSystem G where
  rel K H := K ≤ H ∧ (H = ⊤ → K = ⊤)
  le_of_rel h := h.1
  refl H := ⟨le_rfl, id⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun hH ↦ h₁.2 (h₂.2 hH)⟩
  restrict hKH hLH := ⟨inf_le_right, fun hL ↦ by
    have hH : _ = ⊤ := top_unique (hL ▸ hLH)
    rw [hKH.2 hH, hL, top_inf_eq]⟩
  conj g hKH := ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hKH.1, fun htop ↦
    (conjAct_smul_eq_top_iff g _).mpr (hKH.2 ((conjAct_smul_eq_top_iff g _).mp htop))⟩

private lemma isSaturated_isolatedTopMaxSaturated :
    (isolatedTopMaxSaturated G).IsSaturated :=
  fun _ _ _ hLK hKH hLH ↦ ⟨hKH, fun hH ↦ top_unique ((hLH.2 hH) ▸ hLK)⟩

/-- Every non-trivial $G$-transfer system `T ≠ ⊥` in which no proper subgroup maps to `⊤` fails
to be lesser simply paired. -/
theorem not_isLesserSimplyPaired_of_ne_bot_of_isolated_top {T : TransferSystem G}
    (hne : T ≠ ⊥) (hiso : ∀ K : Subgroup G, T.rel K ⊤ → K = ⊤) :
    ¬ T.IsLesserSimplyPaired := by
  let V := isolatedTopMaxSaturated G
  let U := V.adjoinBotTop
  have hTV : T ≤ V := fun K H hKH ↦ ⟨T.le_of_rel hKH, fun hH ↦ hiso K (hH ▸ hKH)⟩
  have hV_bot : ∀ H : Subgroup G, H ≠ ⊤ → V.rel ⊥ H := fun _ hH ↦ ⟨bot_le, fun h ↦ (hH h).elim⟩
  have hVV : V.IsCompatiblePair U :=
    isCompatiblePair_adjoinBotTop_of_isSaturated hV_bot isSaturated_isolatedTopMaxSaturated
  have hTU : T.IsCompatiblePair U :=
    ⟨hTV.trans (le_adjoinBotTop V), fun {_ _ _} hBA hCA hrel hBC ↦
      hVV.2 hBA hCA (hTV _ _ hrel) hBC⟩
  have hex : ∃ L M : Subgroup G, T.rel L M ∧ L ≠ M := by
    by_contra! htriv
    exact hne ((isTrivial_iff T).mp fun {_ _} h ↦ htriv _ _ h)
  obtain ⟨L, M, hLM, hLM_ne⟩ := hex
  have hM_bot : M ≠ ⊥ := fun hM ↦ hLM_ne ((le_bot_iff.mp (hM ▸ T.le_of_rel hLM)).trans hM.symm)
  have hM_top : M ≠ ⊤ := fun hM ↦ hLM_ne (hiso L (hM ▸ hLM) |>.trans hM.symm)
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := fun hEq ↦ hM_bot (le_bot_iff.mp (hEq ▸ le_top))
  have hU_ne_hull : U ≠ T.saturatedHull := fun hEq ↦ by
    have hhull_V : T.saturatedHull ≤ V :=
      saturatedHull_minimal hTV isSaturated_isolatedTopMaxSaturated
    have hbt_U : U.rel ⊥ ⊤ := (adjoinBotTop_rel_iff V ⊥ ⊤).mpr (Or.inr rfl)
    exact hbt ((hhull_V ⊥ ⊤ (hEq ▸ hbt_U)).2 rfl)
  have hU_ne_top : U ≠ ⊤ := fun hEq ↦ by
    have hM_U : U.rel M ⊤ := hEq ▸ le_top
    rcases (adjoinBotTop_rel_iff V M ⊤).mp hM_U with hMV | hMb
    · exact hM_top (hMV.2 rfl)
    · exact hM_bot hMb
  intro hlsp
  exact (hlsp U hTU).elim hU_ne_hull hU_ne_top

variable (G) in
/-- Canonical star $G$-transfer system sending `⊥` to every proper subgroup `H ≠ ⊤` and keeping
all other edges reflexive. -/
def botStar : TransferSystem G where
  rel K H := K = H ∨ (K = ⊥ ∧ H ≠ ⊤)
  le_of_rel := by rintro K H (rfl | ⟨rfl, _⟩); exacts [le_rfl, bot_le]
  refl _ := Or.inl rfl
  trans := by
    rintro L K H (rfl | ⟨rfl, hK⟩) (rfl | ⟨hKb, hH⟩)
    exacts [Or.inl rfl, Or.inr ⟨hKb, hH⟩, Or.inr ⟨rfl, hK⟩, Or.inr ⟨rfl, hH⟩]
  restrict := by
    rintro K H L (rfl | ⟨rfl, hH⟩) hLH
    · exact Or.inl (inf_of_le_right hLH)
    · exact Or.inr ⟨bot_inf_eq L, fun hL ↦ hH (top_unique (hL ▸ hLH))⟩
  conj := fun {K H} g ↦ by
    rintro (rfl | ⟨rfl, hH⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Subgroup.smul_bot _, fun htop ↦ hH ((conjAct_smul_eq_top_iff g H).mp htop)⟩

/-- Definitional relation equation for `TransferSystem.botStar`. -/
theorem botStar_rel_def (K H : Subgroup G) :
    (botStar G).rel K H = (K = H ∨ (K = ⊥ ∧ H ≠ ⊤)) := rfl

@[simp, grind =]
theorem botStar_rel_iff (K H : Subgroup G) :
    (botStar G).rel K H ↔ K = H ∨ (K = ⊥ ∧ H ≠ ⊤) := Iff.rfl

/-- On any nontrivial group `G`, `botStar G` satisfies `HasTwoComponentsIsolatedTop`. -/
theorem hasTwoComponentsIsolatedTop_botStar [Nontrivial G] :
    (botStar G).HasTwoComponentsIsolatedTop := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := fun hEq ↦
    hg (Subgroup.mem_bot.mp (hEq ▸ Subgroup.mem_top g))
  rw [hasTwoComponentsIsolatedTop_iff_rel_top]
  refine ⟨hbt, fun H hH ↦ Or.inr ⟨rfl, hH⟩, ?_⟩
  rintro K (rfl | ⟨_, htop⟩)
  exacts [rfl, (htop rfl).elim]

/-- `botStar G` is saturated if and only if `Subgroup G` contains no strict chain
`⊥ < K < H < ⊤`. -/
theorem isSaturated_botStar_iff :
    (botStar G).IsSaturated ↔ ¬ ∃ K H : Subgroup G, ⊥ < K ∧ K < H ∧ H < ⊤ := by
  constructor
  · rintro hsat ⟨K, H, hK, hKH, hHT⟩
    have hrel : (botStar G).rel ⊥ H := Or.inr ⟨rfl, hHT.ne⟩
    rcases hsat bot_le hKH.le hrel with hEq | ⟨hKb, _⟩
    · exact hKH.ne hEq
    · exact hK.ne' hKb
  · intro hno L K H hLK hKH hLH
    rcases hLH with rfl | ⟨rfl, hHT⟩
    · exact Or.inl (le_antisymm hKH hLK)
    · rcases hLK.eq_or_lt with rfl | hK_pos
      · exact Or.inr ⟨rfl, hHT⟩
      · rcases hKH.eq_or_lt with rfl | hKH_lt
        · exact Or.inl rfl
        · exact (hno ⟨K, H, hK_pos, hKH_lt, lt_top_iff_ne_top.mpr hHT⟩).elim

end Structural

end TransferSystem

/-- Complete subgroup-poset characterization of `IsolatedTopComponentConjecture G` on a
nontrivial group `G`: the conjecture holds if and only if `G` possesses at least one proper
nontrivial subgroup and no strict subgroup chain `⊥ < K < H < ⊤`. -/
theorem isolatedTopComponentConjecture_iff_height_two {G : Type*} [Group G] [Nontrivial G] :
    IsolatedTopComponentConjecture G ↔
      (∃ H : Subgroup G, ⊥ < H ∧ H < ⊤) ∧ ¬ ∃ K H : Subgroup G, ⊥ < K ∧ K < H ∧ H < ⊤ := by
  constructor
  · intro hconj
    refine ⟨?_, fun hchain ↦ ?_⟩
    · by_contra hno
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have hbt : (⊥ : Subgroup G) ≠ ⊤ := fun hEq ↦
        hg (Subgroup.mem_bot.mp (hEq ▸ Subgroup.mem_top g))
      have hexh_sub : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤ := fun H ↦ by
        by_contra! h
        exact hno ⟨H, bot_lt_iff_ne_bot.mpr h.1, lt_top_iff_ne_top.mpr h.2⟩
      have hbot_two : (⊥ : TransferSystem G).HasTwoComponentsIsolatedTop := by
        rw [TransferSystem.hasTwoComponentsIsolatedTop_iff_rel_top]
        exact ⟨hbt, fun H hH ↦ ((hexh_sub H).resolve_right hH).symm, fun _ hK ↦ hK⟩
      have hlsp : (⊥ : TransferSystem G).IsLesserSimplyPaired := fun T' _ ↦ by
        by_cases hconn : T'.rel ⊥ ⊤
        · refine Or.inr (TransferSystem.eq_top_iff_forall_rel_top.mpr fun K ↦ ?_)
          rcases hexh_sub K with rfl | rfl
          exacts [hconn, T'.refl ⊤]
        · left
          have htriv : T' = ⊥ := (TransferSystem.isTrivial_iff T').mp fun {K H} hKH ↦ by
            rcases hexh_sub K with rfl | rfl <;> rcases hexh_sub H with rfl | rfl
            exacts [rfl, (hconn hKH).elim, le_antisymm (T'.le_of_rel hKH) le_top, rfl]
          have hbot_hull : (⊥ : TransferSystem G).saturatedHull = ⊥ :=
            le_antisymm
              (TransferSystem.saturatedHull_minimal le_rfl TransferSystem.isSaturated_bot) bot_le
          exact htriv.trans hbot_hull.symm
      exact (hconj ⊥ hbot_two).1 hlsp
    · have hstar :=
        hconj (TransferSystem.botStar G) TransferSystem.hasTwoComponentsIsolatedTop_botStar
      have hsat : (TransferSystem.botStar G).IsSaturated :=
        TransferSystem.isSaturated_of_isCompatiblePair_adjoinBotTop hstar.2
      exact (TransferSystem.isSaturated_botStar_iff.mp hsat) hchain
  · rintro ⟨⟨H₀, hH₀_bot, hH₀_top⟩, hno⟩ T hT
    obtain ⟨_, hbot, hiso⟩ := (TransferSystem.hasTwoComponentsIsolatedTop_iff_rel_top T).mp hT
    have hne_bot : T ≠ ⊥ := fun hEq ↦ by
      have hrel := hbot H₀ hH₀_top.ne
      rw [hEq, TransferSystem.bot_rel] at hrel
      exact hH₀_bot.ne hrel
    have hsat : T.IsSaturated := fun L K H hLK hKH hLH ↦ by
      rcases hLK.eq_or_lt with rfl | hLK_lt
      · exact hLH
      · rcases hKH.eq_or_lt with rfl | hKH_lt
        · exact T.refl K
        · by_cases hHT : H = ⊤
          · subst hHT
            exact absurd (top_unique ((hiso L hLH) ▸ hLK)) hKH_lt.ne
          · exact (hno ⟨K, H, bot_le.trans_lt hLK_lt, hKH_lt, lt_top_iff_ne_top.mpr hHT⟩).elim
    exact ⟨TransferSystem.not_isLesserSimplyPaired_of_ne_bot_of_isolated_top hne_bot hiso,
      TransferSystem.isCompatiblePair_adjoinBotTop_of_isSaturated hbot hsat⟩

/-! ### 4. Semiprime-Order Verifications ($C_{p^2}, C_{pq}, D_p$) and $C_8$ Counterexample -/

/-- Every finite group whose cardinality is a product `p * q` of two primes (equal or distinct,
abelian or non-abelian) satisfies `IsolatedTopComponentConjecture`. -/
theorem isolatedTopComponentConjecture_of_card_eq_prime_mul_prime {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) :
    IsolatedTopComponentConjecture G := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
  have hpq_gt : 1 < Nat.card G := by
    rw [hcard]
    exact hp.one_lt.trans ((Nat.lt_mul_iff_one_lt_right hp.pos).mpr hq.one_lt)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hpq_gt
  rw [isolatedTopComponentConjecture_iff_height_two]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hcard ▸ dvd_mul_right p q)
  have hcard_g : Nat.card (Subgroup.zpowers g) = p := by rw [Nat.card_zpowers, hg]
  have hcard_top : Nat.card (⊤ : Subgroup G) = p * q := Subgroup.card_top.trans hcard
  refine ⟨⟨Subgroup.zpowers g,
    bot_lt_iff_ne_bot.mpr fun h ↦ hp.ne_one (by rw [← hcard_g, h, Subgroup.card_bot]),
    lt_top_iff_ne_top.mpr fun h ↦ ((Nat.lt_mul_iff_one_lt_right hp.pos).mpr hq.one_lt).ne'
      (by rw [← hcard_top, ← h, hcard_g])⟩, ?_⟩
  rintro ⟨K, H, hK, hKH, hHT⟩
  have h1K : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK.ne'
  have hKH_lt : Nat.card K < Nat.card H := Subgroup.card_lt_of_lt hKH
  have hHT_lt : Nat.card H < p * q := hcard_top ▸ Subgroup.card_lt_of_lt hHT
  have hKH_dvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hKH.le
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (hcard ▸ Subgroup.card_subgroup_dvd_card H)
  have hH_prime : (Nat.card H).Prime := by
    rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
    · omega
    · rw [← hab, one_mul]; exact hq
    · rw [← hab, mul_one]; exact hp
    · omega
  rcases hH_prime.eq_one_or_self_of_dvd (Nat.card K) hKH_dvd with hK1 | hK_eq
  · omega
  · omega

/-- `IsolatedTopComponentConjecture` holds for cyclic prime-square groups
`Multiplicative (ZMod (p ^ 2))`. -/
theorem isolatedTopComponentConjecture_zmod_sq {p : ℕ} (hp : p.Prime) :
    IsolatedTopComponentConjecture (Multiplicative (ZMod (p ^ 2))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine isolatedTopComponentConjecture_of_card_eq_prime_mul_prime hp hp ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, sq]

/-- `IsolatedTopComponentConjecture` holds for cyclic semiprime groups
`Multiplicative (ZMod (p * q))`. -/
theorem isolatedTopComponentConjecture_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    IsolatedTopComponentConjecture (Multiplicative (ZMod (p * q))) := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  refine isolatedTopComponentConjecture_of_card_eq_prime_mul_prime hp hq ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `IsolatedTopComponentConjecture` holds for dihedral groups `DihedralGroup p` of prime
index `p`. -/
theorem isolatedTopComponentConjecture_dihedralPrime {p : ℕ} (hp : p.Prime) :
    IsolatedTopComponentConjecture (DihedralGroup p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact isolatedTopComponentConjecture_of_card_eq_prime_mul_prime Nat.prime_two hp
    DihedralGroup.nat_card

private lemma exists_strict_chain_zmod_eight :
    ∃ K H : Subgroup (Multiplicative (ZMod 8)), ⊥ < K ∧ K < H ∧ H < ⊤ := by
  let K : Subgroup (Multiplicative (ZMod 8)) :=
    Subgroup.zpowers (Multiplicative.ofAdd ((4 : ℕ) : ZMod 8))
  let H : Subgroup (Multiplicative (ZMod 8)) :=
    Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ZMod 8))
  have hcardK : Nat.card K = 2 := by
    rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_coe 4 (by decide : (8 : ℕ) ≠ 0)]
    decide
  have hcardH : Nat.card H = 4 := by
    rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_coe 2 (by decide : (8 : ℕ) ≠ 0)]
    decide
  have hcardT : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 8))) = 8 := by
    rw [Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hKH_le : K ≤ H := Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩)
  exact ⟨K, H,
    bot_lt_iff_ne_bot.mpr fun h ↦ by rw [h, Subgroup.card_bot] at hcardK; omega,
    lt_of_le_of_ne hKH_le fun h ↦ by rw [h, hcardH] at hcardK; omega,
    lt_top_iff_ne_top.mpr fun h ↦ by rw [h, hcardT] at hcardH; omega⟩

/-- On `Multiplicative (ZMod 8)`, `TransferSystem.botStar` has two connected components with `⊤`
isolated and is not lesser simply paired, yet is unsaturated and incompatible with
`adjoinBotTop`. -/
theorem botStar_zmod_eight_counterexample :
    let T := TransferSystem.botStar (Multiplicative (ZMod 8))
    T.HasTwoComponentsIsolatedTop ∧ ¬ T.IsLesserSimplyPaired ∧ ¬ T.IsSaturated ∧
      ¬ T.IsCompatiblePair T.adjoinBotTop := by
  intro T
  have hnt : Nontrivial (Multiplicative (ZMod 8)) :=
    ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 0, by decide⟩⟩
  have htwo : T.HasTwoComponentsIsolatedTop := TransferSystem.hasTwoComponentsIsolatedTop_botStar
  obtain ⟨K, H, hK, hKH, hHT⟩ := exists_strict_chain_zmod_eight
  have hne_bot : T ≠ ⊥ := fun hEq ↦ by
    have hrel : T.rel ⊥ K := Or.inr ⟨rfl, (hKH.trans hHT).ne⟩
    rw [hEq, TransferSystem.bot_rel] at hrel
    exact hK.ne hrel
  have hiso : ∀ M : Subgroup (Multiplicative (ZMod 8)), T.rel M ⊤ → M = ⊤ :=
    ((TransferSystem.hasTwoComponentsIsolatedTop_iff_rel_top T).mp htwo).2.2
  have hnsat : ¬ T.IsSaturated :=
    fun hsat ↦ TransferSystem.isSaturated_botStar_iff.mp hsat ⟨K, H, hK, hKH, hHT⟩
  exact ⟨htwo, TransferSystem.not_isLesserSimplyPaired_of_ne_bot_of_isolated_top hne_bot hiso,
    hnsat, fun hcompat ↦
      hnsat (TransferSystem.isSaturated_of_isCompatiblePair_adjoinBotTop hcompat)⟩

/-- `IsolatedTopComponentConjecture` fails on `Multiplicative (ZMod 8)` ($C_8$). -/
theorem not_isolatedTopComponentConjecture_zmod_eight :
    ¬ IsolatedTopComponentConjecture (Multiplicative (ZMod 8)) := by
  intro hconj
  have hc := botStar_zmod_eight_counterexample
  exact hc.2.2.2 (hconj _ hc.1).2

/-- `IsolatedTopComponentConjecture` also fails at the prime-order boundary
`Multiplicative (ZMod p)` because `⊥` has two components `{⊥}` and `{⊤}` and is lesser simply
paired. -/
theorem not_isolatedTopComponentConjecture_zmod_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsolatedTopComponentConjecture (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcardG : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : Nontrivial (Multiplicative (ZMod p)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardG]; exact hp.one_lt)
  rw [isolatedTopComponentConjecture_iff_height_two]
  rintro ⟨⟨H, hH_bot, hH_top⟩, _⟩
  have h1 : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH_bot.ne'
  have hlt : Nat.card H < p := by
    have h := Subgroup.card_lt_of_lt hH_top
    rwa [Subgroup.card_top, hcardG] at h
  have hdvd : Nat.card H ∣ p := by
    have h := Subgroup.card_subgroup_dvd_card H
    rwa [hcardG] at h
  rcases hp.eq_one_or_self_of_dvd (Nat.card H) hdvd with hEq | hEq <;> omega

end Papers.arxiv_2511_13439
