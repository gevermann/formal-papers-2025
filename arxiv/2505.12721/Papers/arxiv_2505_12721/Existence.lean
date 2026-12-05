module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Danilov, "On the existence of stable
   contract systems", arXiv:2505.12721 (v1), https://arxiv.org/abs/2505.12721. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12721/README.md.
-/

public import Papers.arxiv_2505_12721.Defs
public import Papers.arxiv_2505_12721.Desirability

import Mathlib.Order.Preorder.Finite

/-!
# Existence and Duality of Stable Contract Systems

This module formalizes Section 4 ("Existence with two agents") and the Conclusion of
V. I. Danilov's paper *On the existence of stable contract systems* (`arXiv:2505.12721v1`) under
standard Lean axioms, together with multi-agent and classical stable matching existence, an
erratum counterexample with sharp repair for `main.tex:226`, and a 2×2 marriage witness.

## Main declarations

- `Papers.arxiv_2505_12721.isStable_iff_eq_inter_desirability`,
  `Papers.arxiv_2505_12721.isStable_iff_eq_apply_desirability`: symmetric desirability
  characterization and Proposition 1.
- `Papers.arxiv_2505_12721.alkanGaleStep`, `Papers.arxiv_2505_12721.IsAmple`,
  `Papers.arxiv_2505_12721.isAmple_univ`, `Papers.arxiv_2505_12721.isStable_of_isAmple_of_eq`,
  `Papers.arxiv_2505_12721.desirability_choice_subset_alkanGaleStep`,
  `Papers.arxiv_2505_12721.isAmple_alkanGaleStep`,
  `Papers.arxiv_2505_12721.isStable_of_minimal_isAmple`,
  `Papers.arxiv_2505_12721.exists_isStable_via_ample`,
  `Papers.arxiv_2505_12721.isAmple_desirability_of_isStable`: Alkan–Gale ample-system existence.
- `Papers.arxiv_2505_12721.IsModest`, `Papers.arxiv_2505_12721.isModest_empty`,
  `Papers.arxiv_2505_12721.isAcceptable_of_isModest`, `Papers.arxiv_2505_12721.isModest_step`,
  `Papers.arxiv_2505_12721.isStable_of_minimalFor_isModest`,
  `Papers.arxiv_2505_12721.isStable_of_minimal_desirability_isModest`,
  `Papers.arxiv_2505_12721.exists_isStable_via_modest`,
  `Papers.arxiv_2505_12721.isModest_of_isStable`: Sotomayor–Yang modest-system existence.
- `Papers.arxiv_2505_12721.exists_isMultiStable`,
  `Papers.arxiv_2505_12721.exists_isMultiStable_liftFiberChoice`,
  `Papers.arxiv_2505_12721.exists_isClassicalStable`: multi-agent and classical existence.
- `Papers.arxiv_2505_12721.isModest_of_isAmple`,
  `Papers.arxiv_2505_12721.isAmple_desirability_of_isModest`,
  `Papers.arxiv_2505_12721.minimal_isAmple_desirability_iff`: ample–modest duality.
- `Papers.arxiv_2505_12721.maximal_isModest_errata_singleton_false`,
  `Papers.arxiv_2505_12721.not_isStable_errata_singleton_false`,
  `Papers.arxiv_2505_12721.isClassicalBlocking_errata_true`,
  `Papers.arxiv_2505_12721.isStable_of_maximal_isModest_of_minimalFor`: erratum counterexample
  and sharp repair.
- `Papers.arxiv_2505_12721.isClassicalStable_twoByTwoFirmMatching`,
  `Papers.arxiv_2505_12721.isClassicalStable_twoByTwoWorkerMatching`,
  `Papers.arxiv_2505_12721.desirability_twoByTwoFirmMatching_ssubset`: 2×2 marriage witness.

## Source correspondence

- `main.tex` (`arXiv:2505.12721v1`, Section 4 & Conclusion,
  lines 124–236):
  - Lines 126–129: `isStable_iff_eq_inter_desirability`.
  - Lines 132–143 (Proposition 1): `isStable_iff_eq_apply_desirability`.
  - Lines 147–160 (Lemma 3): `alkanGaleStep`, `IsAmple`, `isAmple_univ`,
    `isStable_of_isAmple_of_eq`.
  - Lines 163–183 (Lemma 4 & Corollary): `desirability_choice_subset_alkanGaleStep`,
    `isAmple_alkanGaleStep`, `isStable_of_minimal_isAmple`, `exists_isStable_via_ample`,
    `isAmple_desirability_of_isStable`.
  - Lines 189–195 (Lemma 5): `IsModest`, `isModest_empty`, `isAcceptable_of_isModest`.
  - Lines 197–220 (Lemma 6 & Theorem): `isModest_step`, `isStable_of_minimalFor_isModest`,
    `isStable_of_minimal_desirability_isModest`, `exists_isStable_via_modest`,
    `isModest_of_isStable`.
  - Lines 27, 65–73, 81: `exists_isMultiStable`, `exists_isMultiStable_liftFiberChoice`,
    `exists_isClassicalStable`.
  - Lines 224–236 (Conclusion): `isModest_of_isAmple`, `isAmple_desirability_of_isModest`,
    `minimal_isAmple_desirability_iff`.

## Formalization Notes

- `main.tex`, line 226 (`arXiv:2505.12721v1`, Conclusion):
  the paper asserts *"And a maximal modest $Q$ is stable."* Under inclusion on `Q`
  (`Maximal (IsModest F W) Q`), this is false: in the 1-firm, 2-worker classical market on
  `Bool` where the firm prefers `true` over `false`, `{false}` is maximal among modest systems
  (`D_F({false}) = Set.univ`, while `{false, true}` is not modest), yet `{false}` is blocked by
  `true`. In Section 4 (`main.tex:206`), the true minimality assumption is inclusion-minimality of
  `D_F(Q)` (`MinimalFor (IsModest F W) (desirability F) Q`); combining `Maximal (IsModest F W) Q`
  with `MinimalFor (IsModest F W) (desirability F) Q` yields stability
  (`isStable_of_maximal_isModest_of_minimalFor`).
-/

public section

namespace Papers.arxiv_2505_12721

open PaperLib.Order.SetChoice

/-! ### Symmetric Stability and Fixed-Point Characterization -/

section SymmetricStability

variable {E : Type*}

/-- Symmetric desirability characterization of two-agent stability: `S` is stable for choice
functions `(F, W)` iff `S = desirability F S ∩ desirability W S`. -/
theorem isStable_iff_eq_inter_desirability {F W : Set E → Set E} (hF : IsChoiceFun F)
    (hW : IsChoiceFun W) (S : Set E) :
    IsStable F W S ↔ S = desirability F S ∩ desirability W S := by
  rw [isStable_iff, isAcceptable_iff, isAcceptable_iff,
    choice_eq_self_iff_subset_desirability hF S,
    choice_eq_self_iff_subset_desirability hW S, isUnblocked_iff]
  constructor
  · rintro ⟨hSF, hSW, hUnb⟩
    exact Set.Subset.antisymm (Set.subset_inter hSF hSW) fun e ⟨heF, heW⟩ ↦
      hUnb e (mem_desirability_iff.mp heF) (mem_desirability_iff.mp heW)
  · intro hEq
    refine ⟨fun x hx ↦ (hEq ▸ hx).1, fun x hx ↦ (hEq ▸ hx).2, fun e heF heW ↦ ?_⟩
    exact hEq ▸ ⟨mem_desirability_iff.mpr heF, mem_desirability_iff.mpr heW⟩

/-- Asymmetric fixed-point characterization of two-agent stability: for Plott choice functions
`(F, W)`, `S` is stable iff `S = W (desirability F S)`. -/
theorem isStable_iff_eq_apply_desirability {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) (S : Set E) :
    IsStable F W S ↔ S = W (desirability F S) := by
  set B := desirability F S
  constructor
  · intro hS
    have hEq := (isStable_iff_eq_inter_desirability hF.isChoiceFun hW.isChoiceFun S).mp hS
    have hSB : S ⊆ B := by rw [hEq]; exact Set.inter_subset_left
    have hDW : desirability W B ⊆ desirability W S := desirability_anti hW.isSubstitutable hSB
    have hWB_sub : W B ⊆ S := by
      rw [← desirability_inter_self hW.isChoiceFun B, hEq]
      exact fun x ⟨hxD, hxB⟩ ↦ ⟨hxB, hDW hxD⟩
    rw [hW.eq_of_subset hWB_sub hSB, hS.acceptable_worker.eq]
  · intro hEq
    have hSB : S ⊆ B := by rw [hEq]; exact hW.subset B
    have hAccW : IsAcceptable W S := by rw [isAcceptable_iff, hEq, hW.idem B]
    have hAccF : IsAcceptable F S := by
      rw [isAcceptable_iff, ← self_inter_desirability hF.isChoiceFun S]
      exact Set.inter_eq_left.mpr hSB
    refine isStable_iff.mpr ⟨hAccF, hAccW, isUnblocked_iff.mpr fun e heF heW ↦ ?_⟩
    have heB : e ∈ B := mem_desirability_iff.mpr heF
    have hW_ins : W (insert e S) = S := by
      calc
        W (insert e S) = W ({e} ∪ W B) := by rw [Set.singleton_union, hEq]
        _ = W ({e} ∪ B) := (hW.isPathIndependent.apply_union_right {e} B).symm
        _ = W (insert e B) := by rw [Set.singleton_union]
        _ = W B := by rw [Set.insert_eq_self.mpr heB]
        _ = S := hEq.symm
    rwa [hW_ins] at heW

end SymmetricStability

/-! ### Alkan–Gale Method and Ample Systems -/

section AmpleSystems

variable {E : Type*}

/-- One step of the Alkan–Gale reduction on available contracts `B`. -/
def alkanGaleStep (F W : Set E → Set E) (B : Set E) : Set E := B \ (W B \ F (W B))

/-- Definitional presentation of `alkanGaleStep`. -/
lemma alkanGaleStep_def (F W : Set E → Set E) :
    alkanGaleStep F W = fun B : Set E ↦ B \ (W B \ F (W B)) := by rfl

/-- Applied evaluation of `alkanGaleStep`. -/
@[simp, grind =]
lemma alkanGaleStep_apply (F W : Set E → Set E) (B : Set E) :
    alkanGaleStep F W B = B \ (W B \ F (W B)) := by rfl

/-- `alkanGaleStep F W B` is a subset of `B`. -/
lemma alkanGaleStep_subset (F W : Set E → Set E) (B : Set E) :
    alkanGaleStep F W B ⊆ B := Set.sdiff_subset

/-- Equivalent union decomposition of `alkanGaleStep` for choice functions `F` and `W`. -/
lemma alkanGaleStep_eq_sdiff_union {F W : Set E → Set E} (hF : IsChoiceFun F)
    (hW : IsChoiceFun W) (B : Set E) :
    alkanGaleStep F W B = (B \ W B) ∪ F (W B) := by
  ext x
  simp only [alkanGaleStep_apply, Set.mem_sdiff, Set.mem_union, not_and, not_not]
  constructor
  · rintro ⟨hxB, hx⟩
    by_cases hxW : x ∈ W B
    · exact Or.inr (hx hxW)
    · exact Or.inl ⟨hxB, hxW⟩
  · rintro (⟨hxB, hxW⟩ | hxF)
    · exact ⟨hxB, fun h ↦ (hxW h).elim⟩
    · exact ⟨hW.mem (hF.mem hxF), fun _ ↦ hxF⟩

/-- A contract set `B` is *ample* (`F`-ample) for `(F, W)` if `desirability F (W B) ⊆ B`. -/
def IsAmple (F W : Set E → Set E) (B : Set E) : Prop := desirability F (W B) ⊆ B

/-- Definitional equality for `IsAmple`. -/
lemma isAmple_def (F W : Set E → Set E) (B : Set E) :
    IsAmple F W B = (desirability F (W B) ⊆ B) := by rfl

/-- Characterization of `IsAmple`. -/
@[simp, grind =]
lemma isAmple_iff {F W : Set E → Set E} {B : Set E} :
    IsAmple F W B ↔ desirability F (W B) ⊆ B := by rfl

/-- Projection from `IsAmple F W B` to `desirability F (W B) ⊆ B`. -/
lemma IsAmple.subset {F W : Set E → Set E} {B : Set E} (hB : IsAmple F W B) :
    desirability F (W B) ⊆ B := hB

/-- `Set.univ` is always ample. -/
theorem isAmple_univ (F W : Set E → Set E) : IsAmple F W Set.univ := Set.subset_univ _

/-- If `B` is ample and `W B = F (W B)`, then `W B` is stable. -/
theorem isStable_of_isAmple_of_eq {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {B : Set E} (hB : IsAmple F W B) (hEq : W B = F (W B)) :
    IsStable F W (W B) := by
  refine (isStable_iff_eq_apply_desirability hF hW (W B)).mpr ?_
  have hSub : W B ⊆ desirability F (W B) := by
    calc
      W B = F (W B) := hEq
      _ ⊆ desirability F (W B) := choice_subset_desirability hF.isChoiceFun (W B)
  exact hW.eq_of_subset hSub hB.subset

/-- Every contract desirable for `F` in state `W B` remains in `alkanGaleStep F W B`. -/
theorem desirability_choice_subset_alkanGaleStep {F W : Set E → Set E} (hF : IsChoiceFun F)
    {B : Set E} (hB : IsAmple F W B) :
    desirability F (W B) ⊆ alkanGaleStep F W B := by
  intro x hxD
  refine ⟨hB.subset hxD, fun ⟨hxW, hxF⟩ ↦ hxF ?_⟩
  rw [← desirability_inter_self hF (W B)]
  exact ⟨hxD, hxW⟩

/-- The Alkan–Gale step preserves ampleness. -/
theorem isAmple_alkanGaleStep {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {B : Set E} (hB : IsAmple F W B) :
    IsAmple F W (alkanGaleStep F W B) := by
  set B' := alkanGaleStep F W B
  have hDB_sub : desirability F (W B) ⊆ B' :=
    desirability_choice_subset_alkanGaleStep hF.isChoiceFun hB
  have hFWB_sub_B' : F (W B) ⊆ B' :=
    (choice_subset_desirability hF.isChoiceFun (W B)).trans hDB_sub
  have hFWB_sub_WB' : F (W B) ⊆ W B' :=
    (Set.subset_inter (hF.subset (W B)) hFWB_sub_B').trans
      (hW.inter_subset (alkanGaleStep_subset F W B))
  rw [isAmple_iff]
  calc
    desirability F (W B') ⊆ desirability F (F (W B)) :=
      desirability_anti hF.isSubstitutable hFWB_sub_WB'
    _ = desirability F (W B) := desirability_choice hF (W B)
    _ ⊆ B' := hDB_sub

/-- Every minimal ample system `B` satisfies `W B = F (W B)` and yields a stable system `W B`. -/
theorem isStable_of_minimal_isAmple {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {B : Set E} (hMin : Minimal (IsAmple F W) B) :
    W B = F (W B) ∧ IsStable F W (W B) := by
  have hB' := isAmple_alkanGaleStep hF hW hMin.prop
  have hB_sub : B ⊆ alkanGaleStep F W B := hMin.le_of_le hB' (alkanGaleStep_subset F W B)
  have hEq : W B = F (W B) := by
    refine Set.Subset.antisymm (fun x hxW ↦ ?_) (hF.subset (W B))
    by_contra hxF
    exact (hB_sub (hW.subset B hxW)).2 ⟨hxW, hxF⟩
  exact ⟨hEq, isStable_of_isAmple_of_eq hF hW hMin.prop hEq⟩

/-- Existence of a minimal ample system and a stable contract system on any finite `E`. -/
theorem exists_isStable_via_ample [Finite E] {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) :
    ∃ B, Minimal (IsAmple F W) B ∧ IsStable F W (W B) := by
  obtain ⟨B, -, hMin⟩ :=
    exists_minimal_le_of_wellFoundedLT (IsAmple F W) Set.univ (isAmple_univ F W)
  exact ⟨B, hMin, (isStable_of_minimal_isAmple hF hW hMin).2⟩

/-- Every stable contract system `S` arises from the ample system `desirability F S`. -/
theorem isAmple_desirability_of_isStable {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) {S : Set E} (hS : IsStable F W S) :
    IsAmple F W (desirability F S) ∧
      W (desirability F S) = F (W (desirability F S)) ∧ S = W (desirability F S) := by
  have hEq : S = W (desirability F S) := (isStable_iff_eq_apply_desirability hF hW S).mp hS
  refine ⟨?_, ?_, hEq⟩
  · rw [isAmple_iff, ← hEq]
  · rw [← hEq, hS.acceptable_firm.eq]

end AmpleSystems

/-! ### Sotomayor–Yang Method and Modest Systems -/

section ModestSystems

variable {E : Type*}

/-- A contract system `Q` is *modest* (quasi-stable) for `(F, W)` if
`Q ⊆ W (desirability F Q)`. -/
def IsModest (F W : Set E → Set E) (Q : Set E) : Prop := Q ⊆ W (desirability F Q)

/-- Definitional equality for `IsModest`. -/
lemma isModest_def (F W : Set E → Set E) (Q : Set E) :
    IsModest F W Q = (Q ⊆ W (desirability F Q)) := by rfl

/-- Characterization of `IsModest`. -/
@[simp, grind =]
lemma isModest_iff {F W : Set E → Set E} {Q : Set E} :
    IsModest F W Q ↔ Q ⊆ W (desirability F Q) := by rfl

/-- Projection from `IsModest F W Q` to `Q ⊆ W (desirability F Q)`. -/
lemma IsModest.subset {F W : Set E → Set E} {Q : Set E} (hQ : IsModest F W Q) :
    Q ⊆ W (desirability F Q) := hQ

/-- The empty contract system is always modest. -/
theorem isModest_empty (F W : Set E → Set E) : IsModest F W ∅ := Set.empty_subset _

/-- Every modest system is acceptable for both `W` and `F`. -/
theorem isAcceptable_of_isModest {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {Q : Set E} (hQ : IsModest F W Q) :
    IsAcceptable W Q ∧ IsAcceptable F Q := by
  have hQ_sub_D : Q ⊆ desirability F Q := hQ.subset.trans (hW.subset _)
  have hAccF : IsAcceptable F Q :=
    isAcceptable_iff.mpr ((choice_eq_self_iff_subset_desirability hF.isChoiceFun Q).mpr hQ_sub_D)
  have hAccW : IsAcceptable W Q := by
    rw [isAcceptable_iff]
    refine Set.Subset.antisymm (hW.subset Q) ?_
    have hSub : W (desirability F Q) ∩ Q ⊆ W Q := hW.inter_subset hQ_sub_D
    rwa [Set.inter_eq_right.mpr hQ.subset] at hSub
  exact ⟨hAccW, hAccF⟩

/-- The Sotomayor–Yang update `Q ↦ F (W (desirability F Q))` preserves modesty and shrinks
firm desirability sets. -/
theorem isModest_step {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {Q : Set E} (hQ : IsModest F W Q) :
    IsModest F W (F (W (desirability F Q))) ∧
      desirability F (F (W (desirability F Q))) ⊆ desirability F Q := by
  set Q' := F (W (desirability F Q))
  have hSubD : desirability F Q' ⊆ desirability F Q := by
    rw [desirability_choice hF (W (desirability F Q))]
    exact desirability_anti hF.isSubstitutable hQ.subset
  have hQ'_sub_D : Q' ⊆ desirability F Q' :=
    (choice_eq_self_iff_subset_desirability hF.isChoiceFun Q').mp (hF.idem (W (desirability F Q)))
  have hMod : IsModest F W Q' := by
    rw [isModest_iff]
    exact (Set.subset_inter (hF.subset (W (desirability F Q))) hQ'_sub_D).trans
      (hW.inter_subset hSubD)
  exact ⟨hMod, hSubD⟩

private lemma apply_desirability_of_minimalFor_isModest {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) {Q : Set E} (hMin : MinimalFor (IsModest F W) (desirability F) Q) :
    IsModest F W (F (W (desirability F Q))) ∧
      desirability F (F (W (desirability F Q))) = desirability F Q ∧
      F (W (desirability F Q)) = W (desirability F Q) := by
  set S := F (W (desirability F Q))
  obtain ⟨hS_mod, hDF_sub⟩ := isModest_step hF hW hMin.prop
  have hDF_eq : desirability F S = desirability F Q :=
    Set.Subset.antisymm hDF_sub (hMin.le_of_le hS_mod hDF_sub)
  set A := W (desirability F S)
  have hS_eq_FA : S = F A := by dsimp [S, A]; rw [hDF_eq]
  have hSA : S = A := by
    refine Set.Subset.antisymm (hS_eq_FA ▸ hF.subset A) fun a haA ↦ ?_
    have haD : a ∈ F (insert a S) := mem_desirability_iff.mp (hW.subset _ haA)
    have hEqCons : F A = F (insert a S) :=
      hF.eq_of_subset (hS_eq_FA ▸ Set.subset_insert a S)
        (Set.insert_subset haA (hS_eq_FA ▸ hF.subset A))
    rw [hS_eq_FA, hEqCons]
    exact haD
  exact ⟨hS_mod, hDF_eq, by calc
    F (W (desirability F Q)) = S := rfl
    _ = A := hSA
    _ = W (desirability F Q) := by dsimp [A]; rw [hDF_eq]⟩

/-- If `Q` is modest with inclusion-minimal `desirability F Q`, then `F (W (desirability F Q))`
is modest and stable. -/
theorem isStable_of_minimalFor_isModest {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {Q : Set E} (hMin : MinimalFor (IsModest F W) (desirability F) Q) :
    IsModest F W (F (W (desirability F Q))) ∧ IsStable F W (F (W (desirability F Q))) := by
  obtain ⟨hS_mod, hDF_eq, hEq⟩ := apply_desirability_of_minimalFor_isModest hF hW hMin
  refine ⟨hS_mod, (isStable_iff_eq_apply_desirability hF hW _).mpr ?_⟩
  rw [hDF_eq, hEq]

/-- Equivalence between `MinimalFor (IsModest F W) (desirability F) Q` and modesty of `Q`
paired with minimality of `desirability F Q` among desirability sets of modest systems. -/
lemma minimalFor_isModest_iff {F W : Set E → Set E} {Q : Set E} :
    MinimalFor (IsModest F W) (desirability F) Q ↔
      IsModest F W Q ∧
        Minimal (fun D : Set E ↦ ∃ R, IsModest F W R ∧ D = desirability F R)
          (desirability F Q) := by
  constructor
  · intro hMin
    refine ⟨hMin.prop, ⟨Q, hMin.prop, rfl⟩, ?_⟩
    rintro D ⟨R, hR, rfl⟩ hle
    exact hMin.le_of_le hR hle
  · rintro ⟨hQ, hMin⟩
    exact ⟨hQ, fun R hR hle ↦ hMin.le_of_le ⟨R, hR, rfl⟩ hle⟩

/-- Modest-system stability theorem phrased via `Minimal` on
`{desirability F R | IsModest F W R}`. -/
theorem isStable_of_minimal_desirability_isModest {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) {Q : Set E} (hQ : IsModest F W Q)
    (hMin : Minimal (fun D : Set E ↦ ∃ R, IsModest F W R ∧ D = desirability F R)
      (desirability F Q)) :
    IsModest F W (F (W (desirability F Q))) ∧ IsStable F W (F (W (desirability F Q))) :=
  isStable_of_minimalFor_isModest hF hW (minimalFor_isModest_iff.mpr ⟨hQ, hMin⟩)

/-- Existence of a stable contract system on any finite `E` via the Sotomayor–Yang method. -/
theorem exists_isStable_via_modest [Finite E] {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) :
    ∃ Q, MinimalFor (IsModest F W) (desirability F) Q ∧
      IsStable F W (F (W (desirability F Q))) := by
  let P : Set E → Prop := fun D ↦ ∃ R, IsModest F W R ∧ D = desirability F R
  obtain ⟨D, -, hMinD⟩ :=
    exists_minimal_le_of_wellFoundedLT P (desirability F ∅) ⟨∅, isModest_empty F W, rfl⟩
  obtain ⟨Q, hQ, rfl⟩ := hMinD.prop
  have hMinQ : MinimalFor (IsModest F W) (desirability F) Q :=
    minimalFor_isModest_iff.mpr ⟨hQ, hMinD⟩
  exact ⟨Q, hMinQ, (isStable_of_minimalFor_isModest hF hW hMinQ).2⟩

/-- Every stable contract system `S` is modest and fixed by `Q ↦ F (W (desirability F Q))`. -/
theorem isModest_of_isStable {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {S : Set E} (hS : IsStable F W S) :
    IsModest F W S ∧ F (W (desirability F S)) = S := by
  have hEq : S = W (desirability F S) := (isStable_iff_eq_apply_desirability hF hW S).mp hS
  refine ⟨?_, ?_⟩
  · rw [isModest_iff, ← hEq]
  · rw [← hEq, hS.acceptable_firm.eq]

end ModestSystems

/-! ### Multi-Agent and Classical Stable Matching Existence -/

section MultiAgentExistence

/-- Existence of a multi-agent stable contract system on any finite bipartite network with Plott
choice functions. -/
theorem exists_isMultiStable {F_id W_id E : Type*} [Finite E]
    {Cf : F_id → Set E → Set E} {Cw : W_id → Set E → Set E}
    (firm : E → F_id) (worker : E → W_id)
    (hCf : ∀ f, IsPlott (Cf f)) (hCw : ∀ w, IsPlott (Cw w)) :
    ∃ S, IsMultiStable Cf Cw firm worker S := by
  obtain ⟨B, -, hSt⟩ :=
    exists_isStable_via_ample (isPlott_aggChoice firm hCf) (isPlott_aggChoice worker hCw)
  exact ⟨_, (isMultiStable_iff_isStable_aggChoice
    (fun f ↦ (hCf f).isChoiceFun) (fun w ↦ (hCw w).isChoiceFun) firm worker _).mpr hSt⟩

/-- Existence of a multi-agent stable contract system for lifted per-agent Plott fiber choice
functions. -/
theorem exists_isMultiStable_liftFiberChoice {F_id W_id E : Type*} [Finite E]
    (firm : E → F_id) (worker : E → W_id)
    {Cf : ∀ f : F_id, Set {e : E // firm e = f} → Set {e : E // firm e = f}}
    {Cw : ∀ w : W_id, Set {e : E // worker e = w} → Set {e : E // worker e = w}}
    (hCf : ∀ f, IsPlott (Cf f)) (hCw : ∀ w, IsPlott (Cw w)) :
    ∃ S, IsMultiStable (liftFiberChoice firm Cf) (liftFiberChoice worker Cw) firm worker S :=
  exists_isMultiStable firm worker
    (isPlott_liftFiberChoice firm hCf) (isPlott_liftFiberChoice worker hCw)

/-- Gale–Shapley existence theorem for finite classical bipartite matching markets with arbitrary
per-agent linear orders. -/
theorem exists_isClassicalStable {F_id W_id E : Type*} [Finite E]
    (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}) :
    ∃ S, IsClassicalStable firm worker leF leW S := by
  obtain ⟨B, -, hSt⟩ := exists_isStable_via_ample
    (isPlott_fiberChoice_maximalChoice_of_finite firm leF)
    (isPlott_fiberChoice_maximalChoice_of_finite worker leW)
  exact ⟨_, (isClassicalStable_iff_isStable_fiberChoice_maximalChoice
    firm worker leF leW _).mpr hSt⟩

end MultiAgentExistence

/-! ### Ample–Modest Duality -/

section Duality

variable {E : Type*}

/-- Every ample system `B` induces the modest system `F (W B)`, preserving `desirability F`
of `W B`. -/
theorem isModest_of_isAmple {F W : Set E → Set E} (hF : IsPlott F) (hW : IsPlott W)
    {B : Set E} (hB : IsAmple F W B) :
    IsModest F W (F (W B)) ∧
      desirability F (F (W B)) = desirability F (W B) ∧
      desirability F (W B) ⊆ B ∧
      F (W B) ⊆ desirability F (F (W B)) := by
  have hDesEq : desirability F (F (W B)) = desirability F (W B) := desirability_choice hF (W B)
  have hMod : IsModest F W (F (W B)) := by
    rw [isModest_iff, hDesEq, ← self_inter_desirability hF.isChoiceFun (W B)]
    exact hW.inter_subset hB.subset
  have hSubD : F (W B) ⊆ desirability F (F (W B)) := by
    rw [hDesEq]
    exact choice_subset_desirability hF.isChoiceFun (W B)
  exact ⟨hMod, hDesEq, hB.subset, hSubD⟩

/-- Every modest system `Q` induces the ample system `desirability F Q`. -/
theorem isAmple_desirability_of_isModest {F W : Set E → Set E} (hF : IsPlott F)
    {Q : Set E} (hQ : IsModest F W Q) :
    IsAmple F W (desirability F Q) := by
  rw [isAmple_iff]
  exact desirability_anti hF.isSubstitutable hQ.subset

/-- Duality of minimality: for any modest system `Q`, `desirability F Q` is minimal among ample
systems iff `Q` minimizes `desirability F` among modest systems. -/
theorem minimal_isAmple_desirability_iff {F W : Set E → Set E} (hF : IsPlott F)
    (hW : IsPlott W) {Q : Set E} (hQ : IsModest F W Q) :
    Minimal (IsAmple F W) (desirability F Q) ↔ MinimalFor (IsModest F W) (desirability F) Q := by
  constructor
  · intro hMin
    exact ⟨hQ, fun R hR hle ↦ hMin.le_of_le (isAmple_desirability_of_isModest hF hR) hle⟩
  · intro hMin
    refine ⟨isAmple_desirability_of_isModest hF hQ, fun B hB hBQ ↦ ?_⟩
    obtain ⟨hModR, hDesR, hDB, -⟩ := isModest_of_isAmple hF hW hB
    have hQ_le := hMin.le_of_le hModR (hDesR ▸ hDB.trans hBQ)
    rw [hDesR] at hQ_le
    exact hQ_le.trans hDB

end Duality

/-! ### Erratum Counterexample and Sharp Repair -/

section ErrataAndRepair

/-- Firm preference order on the 1-firm (`Unit`), 2-worker (`Bool`) market (`false < true`). -/
@[instance_reducible]
def errataFirmLe (u : Unit) : LinearOrder {x : Bool // (fun _ : Bool ↦ ()) x = u} :=
  LinearOrder.lift' Subtype.val Subtype.coe_injective

/-- Definitional equality for `errataFirmLe`. -/
lemma errataFirmLe_def (u : Unit) :
    errataFirmLe u =
      LinearOrder.lift' (Subtype.val : {x : Bool // (fun _ : Bool ↦ ()) x = u} → Bool)
        Subtype.coe_injective := by rfl

/-- Order characterization for `errataFirmLe`. -/
lemma errataFirmLe_le_iff {u : Unit} {x y : {x : Bool // (fun _ : Bool ↦ ()) x = u}} :
    (errataFirmLe u).le x y ↔ x.1 ≤ y.1 := by rfl

/-- Strict order characterization for `errataFirmLe`. -/
lemma errataFirmLe_lt_iff {u : Unit} {x y : {x : Bool // (fun _ : Bool ↦ ()) x = u}} :
    (errataFirmLe u).lt x y ↔ x.1 < y.1 := by rfl

/-- In `errataFirmLe ()`, the unique firm strictly prefers `true` over `false`. -/
lemma errataFirmLe_false_lt_true : (errataFirmLe ()).lt ⟨false, rfl⟩ ⟨true, rfl⟩ := by
  rw [errataFirmLe_lt_iff]
  exact Bool.false_lt_true

/-- Worker preference order on the 1-firm (`Unit`), 2-worker (`Bool`) marriage market. -/
@[instance_reducible]
def errataWorkerLe (w : Bool) : LinearOrder {e : Bool // id e = w} :=
  LinearOrder.lift' Subtype.val Subtype.coe_injective

/-- Definitional equality for `errataWorkerLe`. -/
lemma errataWorkerLe_def (w : Bool) :
    errataWorkerLe w = LinearOrder.lift' (Subtype.val : {e : Bool // id e = w} → Bool)
      Subtype.coe_injective := by rfl

/-- Order characterization for `errataWorkerLe`. -/
lemma errataWorkerLe_le_iff {w : Bool} {x y : {e : Bool // id e = w}} :
    (errataWorkerLe w).le x y ↔ x.1 ≤ y.1 := by rfl

/-- Strict order characterization for `errataWorkerLe`. -/
lemma errataWorkerLe_lt_iff {w : Bool} {x y : {e : Bool // id e = w}} :
    (errataWorkerLe w).lt x y ↔ x.1 < y.1 := by rfl

/-- Aggregated firm choice operator in the erratum counterexample. -/
def errataFirmChoice : Set Bool → Set Bool :=
  fiberChoice (fun _ : Bool ↦ ()) (fun u ↦ @maximalChoice _ (errataFirmLe u).toLE)

/-- Definitional equality for `errataFirmChoice`. -/
lemma errataFirmChoice_def :
    errataFirmChoice =
      fiberChoice (fun _ : Bool ↦ ()) (fun u ↦ @maximalChoice _ (errataFirmLe u).toLE) := by
  rfl

/-- Applied evaluation of `errataFirmChoice`. -/
@[simp, grind =]
lemma errataFirmChoice_apply (A : Set Bool) :
    errataFirmChoice A =
      fiberChoice (fun _ : Bool ↦ ()) (fun u ↦ @maximalChoice _ (errataFirmLe u).toLE) A := by
  rfl

/-- Membership characterization for `errataFirmChoice`. -/
lemma mem_errataFirmChoice_iff {A : Set Bool} {e : Bool} :
    e ∈ errataFirmChoice A ↔ e ∈ A ∧ (e = true ∨ true ∉ A) := by
  rw [errataFirmChoice_apply, mem_fiberChoice_iff, mem_maximalChoice_iff]
  constructor
  · rintro ⟨heA, hmax⟩
    refine ⟨heA, ?_⟩
    cases e
    · right
      intro htrue
      have hle : (errataFirmLe ()).le ⟨true, rfl⟩ ⟨false, rfl⟩ :=
        hmax htrue (by rw [errataFirmLe_le_iff]; decide)
      rw [errataFirmLe_le_iff] at hle
      contradiction
    · exact Or.inl rfl
  · rintro ⟨heA, hcond⟩
    refine ⟨heA, fun ⟨b, hb⟩ hyA hle ↦ ?_⟩
    rw [errataFirmLe_le_iff] at hle ⊢
    rcases hcond with rfl | hno
    · cases b <;> simp_all
    · cases b <;> cases e <;> simp_all

/-- Aggregated worker choice operator in the erratum counterexample. -/
def errataWorkerChoice : Set Bool → Set Bool :=
  fiberChoice id (fun w ↦ @maximalChoice _ (errataWorkerLe w).toLE)

/-- Definitional equality for `errataWorkerChoice`. -/
lemma errataWorkerChoice_def :
    errataWorkerChoice =
      fiberChoice id (fun w ↦ @maximalChoice _ (errataWorkerLe w).toLE) := by rfl

/-- Applied evaluation of `errataWorkerChoice`. -/
@[simp, grind =]
lemma errataWorkerChoice_apply (A : Set Bool) :
    errataWorkerChoice A =
      fiberChoice id (fun w ↦ @maximalChoice _ (errataWorkerLe w).toLE) A := by rfl

/-- In the 1-firm, 2-worker erratum counterexample, `errataWorkerChoice` is the identity map. -/
lemma errataWorkerChoice_eq (A : Set Bool) : errataWorkerChoice A = A := by
  ext e
  rw [errataWorkerChoice_apply, mem_fiberChoice_iff, mem_maximalChoice_iff]
  refine ⟨fun h ↦ h.1, fun heA ↦ ⟨heA, fun ⟨y, hy⟩ _ _ ↦ ?_⟩⟩
  have heq : (⟨y, hy⟩ : {x : Bool // id x = id e}) = ⟨e, rfl⟩ := Subtype.ext hy
  rw [heq]

/-- `errataFirmChoice` is a Plott choice function. -/
theorem isPlott_errataFirmChoice : IsPlott errataFirmChoice := by
  rw [errataFirmChoice_def]
  exact isPlott_fiberChoice_maximalChoice_of_finite (fun _ : Bool ↦ ()) errataFirmLe

/-- `errataWorkerChoice` is a Plott choice function. -/
theorem isPlott_errataWorkerChoice : IsPlott errataWorkerChoice := by
  rw [errataWorkerChoice_def]
  exact isPlott_fiberChoice_maximalChoice_of_finite id errataWorkerLe

/-- `{false}` is modest in the 1-firm, 2-worker erratum counterexample. -/
theorem isModest_errata_singleton_false :
    IsModest errataFirmChoice errataWorkerChoice {false} := by
  rw [isModest_iff, errataWorkerChoice_eq]
  rintro x rfl
  rw [mem_desirability_iff, mem_errataFirmChoice_iff]
  exact ⟨Set.mem_insert false {false}, Or.inr (by simp)⟩

/-- `{false}` is maximal (by inclusion) among modest systems in the erratum counterexample. -/
theorem maximal_isModest_errata_singleton_false :
    Maximal (IsModest errataFirmChoice errataWorkerChoice) {false} := by
  refine ⟨isModest_errata_singleton_false, fun R hR hsub x hxR ↦ ?_⟩
  cases x
  · exact Set.mem_singleton false
  · exfalso
    have hD : false ∈ desirability errataFirmChoice R := by
      have hmem := hR.subset (hsub (Set.mem_singleton false))
      rwa [errataWorkerChoice_eq] at hmem
    rw [mem_desirability_iff, mem_errataFirmChoice_iff] at hD
    rcases hD.2 with hEq | hnt
    · contradiction
    · exact hnt (Set.mem_insert_of_mem false hxR)

/-- `{false}` is not two-agent stable in the erratum counterexample. -/
theorem not_isStable_errata_singleton_false :
    ¬ IsStable errataFirmChoice errataWorkerChoice {false} := by
  intro hSt
  have htrueF : true ∈ errataFirmChoice (insert true {false}) :=
    mem_errataFirmChoice_iff.mpr ⟨Set.mem_insert true {false}, Or.inl rfl⟩
  have htrueW : true ∈ errataWorkerChoice (insert true {false}) := by
    rw [errataWorkerChoice_eq]
    exact Set.mem_insert true {false}
  have hmem := hSt.unblocked.mem_of_mem htrueF htrueW
  simp at hmem

/-- `true` classically blocks `{false}` in the 1-firm, 2-worker erratum counterexample. -/
theorem isClassicalBlocking_errata_true :
    IsClassicalBlocking (fun _ : Bool ↦ ()) id errataFirmLe errataWorkerLe {false} true := by
  refine isClassicalBlocking_iff.mpr ⟨by simp, ?_, ?_⟩
  · rintro ⟨s, hs⟩ hs_mem
    have hsf : s = false := by simpa using hs_mem
    subst hsf
    exact errataFirmLe_false_lt_true
  · rintro ⟨t, ht⟩ ht_mem
    have htf : t = false := by simpa using ht_mem
    have hte : t = true := ht
    exact absurd (htf.symm.trans hte) (by decide)

/-- `{false}` is not classically stable in the erratum counterexample. -/
theorem not_isClassicalStable_errata_singleton_false :
    ¬ IsClassicalStable (fun _ : Bool ↦ ()) id errataFirmLe errataWorkerLe {false} :=
  fun hSt ↦ hSt.not_blocking true isClassicalBlocking_errata_true

/-- Sharp repair of the concluding claim: if `Q` is both maximal among modest systems and
minimizes `desirability F` among modest systems, then `Q` is stable. -/
theorem isStable_of_maximal_isModest_of_minimalFor {E : Type*} {F W : Set E → Set E}
    (hF : IsPlott F) (hW : IsPlott W) {Q : Set E} (hMax : Maximal (IsModest F W) Q)
    (hMin : MinimalFor (IsModest F W) (desirability F) Q) :
    IsStable F W Q := by
  obtain ⟨hS_mod, -, hEq⟩ := apply_desirability_of_minimalFor_isModest hF hW hMin
  have hS_st : IsStable F W (F (W (desirability F Q))) :=
    (isStable_of_minimalFor_isModest hF hW hMin).2
  have hQ_sub_S : Q ⊆ F (W (desirability F Q)) := by rw [hEq]; exact hMax.prop.subset
  have hQ_eq_S : Q = F (W (desirability F Q)) :=
    Set.Subset.antisymm hQ_sub_S (hMax.le_of_ge hS_mod hQ_sub_S)
  rwa [hQ_eq_S]

end ErrataAndRepair

/-! ### Non-Trivial 2×2 Marriage Witness -/

section TwoByTwoWitness

/-- Firm preference linear order on `Bool × Bool` (`firm := Prod.fst`): firm `false` prefers
`true > false`, while firm `true` prefers `false > true`. -/
@[instance_reducible]
def twoByTwoFirmLe (f : Bool) : LinearOrder {e : Bool × Bool // e.1 = f} :=
  LinearOrder.lift' (fun e : {e : Bool × Bool // e.1 = f} ↦ xor e.1.2 f) (by
    rintro ⟨⟨f₁, w₁⟩, h₁⟩ ⟨⟨f₂, w₂⟩, h₂⟩ h; dsimp at h₁ h₂
    cases f₁ <;> cases f₂ <;> cases w₁ <;> cases w₂ <;> cases f <;> simp_all)

/-- Definitional equality for `twoByTwoFirmLe`. -/
lemma twoByTwoFirmLe_def (f : Bool) :
    twoByTwoFirmLe f =
      LinearOrder.lift' (fun e : {e : Bool × Bool // e.1 = f} ↦ xor e.1.2 f) (by
        rintro ⟨⟨f₁, w₁⟩, h₁⟩ ⟨⟨f₂, w₂⟩, h₂⟩ h; dsimp at h₁ h₂
        cases f₁ <;> cases f₂ <;> cases w₁ <;> cases w₂ <;> cases f <;> simp_all) := by rfl

/-- Order characterization for `twoByTwoFirmLe`. -/
lemma twoByTwoFirmLe_le_iff {f : Bool} {x y : {e : Bool × Bool // e.1 = f}} :
    (twoByTwoFirmLe f).le x y ↔ xor x.1.2 f ≤ xor y.1.2 f := by rfl

/-- Strict order characterization for `twoByTwoFirmLe`. -/
lemma twoByTwoFirmLe_lt_iff {f : Bool} {x y : {e : Bool × Bool // e.1 = f}} :
    (twoByTwoFirmLe f).lt x y ↔ xor x.1.2 f < xor y.1.2 f := by rfl

/-- Firm `false` prefers `(false, true)` over `(false, false)`. -/
lemma twoByTwoFirmLe_false_lt :
    (twoByTwoFirmLe false).lt ⟨(false, false), rfl⟩ ⟨(false, true), rfl⟩ := by
  rw [twoByTwoFirmLe_lt_iff]; decide

/-- Firm `true` prefers `(true, false)` over `(true, true)`. -/
lemma twoByTwoFirmLe_true_lt :
    (twoByTwoFirmLe true).lt ⟨(true, true), rfl⟩ ⟨(true, false), rfl⟩ := by
  rw [twoByTwoFirmLe_lt_iff]; decide

/-- Worker preference linear order on `Bool × Bool` (`worker := Prod.snd`): worker `false`
prefers `false > true`, while worker `true` prefers `true > false`. -/
@[instance_reducible]
def twoByTwoWorkerLe (w : Bool) : LinearOrder {e : Bool × Bool // e.2 = w} :=
  LinearOrder.lift' (fun e : {e : Bool × Bool // e.2 = w} ↦ e.1.1 == w) (by
    rintro ⟨⟨f₁, w₁⟩, h₁⟩ ⟨⟨f₂, w₂⟩, h₂⟩ h; dsimp at h₁ h₂
    cases f₁ <;> cases f₂ <;> cases w₁ <;> cases w₂ <;> cases w <;> simp_all)

/-- Definitional equality for `twoByTwoWorkerLe`. -/
lemma twoByTwoWorkerLe_def (w : Bool) :
    twoByTwoWorkerLe w =
      LinearOrder.lift' (fun e : {e : Bool × Bool // e.2 = w} ↦ e.1.1 == w) (by
        rintro ⟨⟨f₁, w₁⟩, h₁⟩ ⟨⟨f₂, w₂⟩, h₂⟩ h; dsimp at h₁ h₂
        cases f₁ <;> cases f₂ <;> cases w₁ <;> cases w₂ <;> cases w <;> simp_all) := by rfl

/-- Order characterization for `twoByTwoWorkerLe`. -/
lemma twoByTwoWorkerLe_le_iff {w : Bool} {x y : {e : Bool × Bool // e.2 = w}} :
    (twoByTwoWorkerLe w).le x y ↔ (x.1.1 == w) ≤ (y.1.1 == w) := by rfl

/-- Strict order characterization for `twoByTwoWorkerLe`. -/
lemma twoByTwoWorkerLe_lt_iff {w : Bool} {x y : {e : Bool × Bool // e.2 = w}} :
    (twoByTwoWorkerLe w).lt x y ↔ (x.1.1 == w) < (y.1.1 == w) := by rfl

/-- Worker `false` prefers `(false, false)` over `(true, false)`. -/
lemma twoByTwoWorkerLe_false_lt :
    (twoByTwoWorkerLe false).lt ⟨(true, false), rfl⟩ ⟨(false, false), rfl⟩ := by
  rw [twoByTwoWorkerLe_lt_iff]; decide

/-- Worker `true` prefers `(true, true)` over `(false, true)`. -/
lemma twoByTwoWorkerLe_true_lt :
    (twoByTwoWorkerLe true).lt ⟨(false, true), rfl⟩ ⟨(true, true), rfl⟩ := by
  rw [twoByTwoWorkerLe_lt_iff]; decide

/-- Aggregated firm choice operator in the 2×2 marriage witness. -/
def twoByTwoFirmChoice : Set (Bool × Bool) → Set (Bool × Bool) :=
  fiberChoice Prod.fst (fun f ↦ @maximalChoice _ (twoByTwoFirmLe f).toLE)

/-- Definitional equality for `twoByTwoFirmChoice`. -/
lemma twoByTwoFirmChoice_def :
    twoByTwoFirmChoice =
      fiberChoice Prod.fst (fun f ↦ @maximalChoice _ (twoByTwoFirmLe f).toLE) := by rfl

/-- Applied evaluation of `twoByTwoFirmChoice`. -/
@[simp, grind =]
lemma twoByTwoFirmChoice_apply (A : Set (Bool × Bool)) :
    twoByTwoFirmChoice A =
      fiberChoice Prod.fst (fun f ↦ @maximalChoice _ (twoByTwoFirmLe f).toLE) A := by rfl

/-- Aggregated worker choice operator in the 2×2 marriage witness. -/
def twoByTwoWorkerChoice : Set (Bool × Bool) → Set (Bool × Bool) :=
  fiberChoice Prod.snd (fun w ↦ @maximalChoice _ (twoByTwoWorkerLe w).toLE)

/-- Definitional equality for `twoByTwoWorkerChoice`. -/
lemma twoByTwoWorkerChoice_def :
    twoByTwoWorkerChoice =
      fiberChoice Prod.snd (fun w ↦ @maximalChoice _ (twoByTwoWorkerLe w).toLE) := by rfl

/-- Applied evaluation of `twoByTwoWorkerChoice`. -/
@[simp, grind =]
lemma twoByTwoWorkerChoice_apply (A : Set (Bool × Bool)) :
    twoByTwoWorkerChoice A =
      fiberChoice Prod.snd (fun w ↦ @maximalChoice _ (twoByTwoWorkerLe w).toLE) A := by rfl

/-- Membership characterization for `twoByTwoFirmChoice`. -/
lemma mem_twoByTwoFirmChoice_iff {A : Set (Bool × Bool)} {e : Bool × Bool} :
    e ∈ twoByTwoFirmChoice A ↔ e ∈ A ∧ (e.2 = !e.1 ∨ (e.1, !e.1) ∉ A) := by
  rcases e with ⟨f, w⟩
  rw [twoByTwoFirmChoice_apply, mem_fiberChoice_iff,
    @mem_maximalChoice_iff _ (twoByTwoFirmLe f).toLE]
  constructor
  · rintro ⟨heA, hmax⟩
    refine ⟨heA, ?_⟩
    by_cases hw : w = !f
    · exact Or.inl hw
    · right
      intro hopt
      have hle : (twoByTwoFirmLe f).le ⟨(f, !f), rfl⟩ ⟨(f, w), rfl⟩ :=
        hmax hopt (by rw [twoByTwoFirmLe_le_iff]; cases f <;> cases w <;> simp_all)
      rw [twoByTwoFirmLe_le_iff] at hle
      cases f <;> cases w
      · exact absurd hle (by decide)
      · exact absurd rfl hw
      · exact absurd rfl hw
      · exact absurd hle (by decide)
  · rintro ⟨heA, hcond⟩
    refine ⟨heA, fun ⟨⟨f', w'⟩, hf'⟩ hyA hle ↦ ?_⟩
    dsimp at hf'; subst hf'
    rw [twoByTwoFirmLe_le_iff] at hle ⊢
    rcases hcond with hw | hno
    · cases f' <;> cases w <;> cases w' <;> simp_all
    · cases f' <;> cases w <;> cases w' <;> simp_all

private lemma finite_bool_prod : Finite (Bool × Bool) :=
  Finite.of_injective (fun p : Bool × Bool ↦ cond p.1 (cond p.2 (0 : Fin 4) 1) (cond p.2 2 3))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; cases a <;> cases b <;> cases c <;> cases d <;> simp_all)

/-- `twoByTwoFirmChoice` is a Plott choice function. -/
theorem isPlott_twoByTwoFirmChoice : IsPlott twoByTwoFirmChoice := by
  let _ : Finite (Bool × Bool) := finite_bool_prod
  rw [twoByTwoFirmChoice_def]
  exact isPlott_fiberChoice_maximalChoice_of_finite Prod.fst twoByTwoFirmLe

/-- `twoByTwoWorkerChoice` is a Plott choice function. -/
theorem isPlott_twoByTwoWorkerChoice : IsPlott twoByTwoWorkerChoice := by
  let _ : Finite (Bool × Bool) := finite_bool_prod
  rw [twoByTwoWorkerChoice_def]
  exact isPlott_fiberChoice_maximalChoice_of_finite Prod.snd twoByTwoWorkerLe

/-- Firm-optimal stable matching `{(false, true), (true, false)}` in the 2×2 marriage witness. -/
def twoByTwoFirmMatching : Set (Bool × Bool) := {(false, true), (true, false)}

/-- Definitional equality for `twoByTwoFirmMatching`. -/
lemma twoByTwoFirmMatching_def :
    twoByTwoFirmMatching = {(false, true), (true, false)} := by rfl

/-- Membership characterization for `twoByTwoFirmMatching`. -/
@[simp, grind =]
lemma mem_twoByTwoFirmMatching_iff {e : Bool × Bool} :
    e ∈ twoByTwoFirmMatching ↔ e = (false, true) ∨ e = (true, false) := by rfl

/-- Worker-optimal stable matching `{(false, false), (true, true)}` in the 2×2 marriage
witness. -/
def twoByTwoWorkerMatching : Set (Bool × Bool) := {(false, false), (true, true)}

/-- Definitional equality for `twoByTwoWorkerMatching`. -/
lemma twoByTwoWorkerMatching_def :
    twoByTwoWorkerMatching = {(false, false), (true, true)} := by rfl

/-- Membership characterization for `twoByTwoWorkerMatching`. -/
@[simp, grind =]
lemma mem_twoByTwoWorkerMatching_iff {e : Bool × Bool} :
    e ∈ twoByTwoWorkerMatching ↔ e = (false, false) ∨ e = (true, true) := by rfl

/-- `twoByTwoFirmMatching` is classically stable in the 2×2 marriage market. -/
theorem isClassicalStable_twoByTwoFirmMatching :
    IsClassicalStable Prod.fst Prod.snd twoByTwoFirmLe twoByTwoWorkerLe twoByTwoFirmMatching := by
  refine isClassicalStable_iff.mpr ⟨isClassicalMatching_iff.mpr ⟨?_, ?_⟩, fun e hbl ↦ ?_⟩
  · intro f ⟨f₁, w₁⟩ ⟨hm₁, ha₁⟩ ⟨f₂, w₂⟩ ⟨hm₂, ha₂⟩; cases f <;> simp_all
  · intro w ⟨f₁, w₁⟩ ⟨hm₁, ha₁⟩ ⟨f₂, w₂⟩ ⟨hm₂, ha₂⟩; cases w <;> simp_all
  · rcases e with ⟨f, w⟩
    have hnot : (f, w) ∉ twoByTwoFirmMatching := hbl.not_mem
    have hmem : (f, !f) ∈ twoByTwoFirmMatching := by cases f <;> simp
    have hlt := hbl.firm_lt (s := ⟨(f, !f), rfl⟩) hmem
    rw [twoByTwoFirmLe_lt_iff] at hlt
    cases f <;> cases w
    · exact absurd hlt (by decide)
    · exact hnot (by simp)
    · exact hnot (by simp)
    · exact absurd hlt (by decide)

/-- `twoByTwoWorkerMatching` is classically stable in the 2×2 marriage market. -/
theorem isClassicalStable_twoByTwoWorkerMatching :
    IsClassicalStable Prod.fst Prod.snd twoByTwoFirmLe twoByTwoWorkerLe
      twoByTwoWorkerMatching := by
  refine isClassicalStable_iff.mpr ⟨isClassicalMatching_iff.mpr ⟨?_, ?_⟩, fun e hbl ↦ ?_⟩
  · intro f ⟨f₁, w₁⟩ ⟨hm₁, ha₁⟩ ⟨f₂, w₂⟩ ⟨hm₂, ha₂⟩; cases f <;> simp_all
  · intro w ⟨f₁, w₁⟩ ⟨hm₁, ha₁⟩ ⟨f₂, w₂⟩ ⟨hm₂, ha₂⟩; cases w <;> simp_all
  · rcases e with ⟨f, w⟩
    have hnot : (f, w) ∉ twoByTwoWorkerMatching := hbl.not_mem
    have hmem : (w, w) ∈ twoByTwoWorkerMatching := by cases w <;> simp
    have hlt := hbl.worker_lt (t := ⟨(w, w), rfl⟩) hmem
    rw [twoByTwoWorkerLe_lt_iff] at hlt
    cases f <;> cases w
    · exact hnot (by simp)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hnot (by simp)

/-- `twoByTwoFirmMatching` is two-agent stable for
`(twoByTwoFirmChoice, twoByTwoWorkerChoice)`. -/
theorem isStable_twoByTwoFirmMatching :
    IsStable twoByTwoFirmChoice twoByTwoWorkerChoice twoByTwoFirmMatching := by
  rw [twoByTwoFirmChoice_def, twoByTwoWorkerChoice_def]
  exact (isClassicalStable_iff_isStable_fiberChoice_maximalChoice Prod.fst Prod.snd
    twoByTwoFirmLe twoByTwoWorkerLe twoByTwoFirmMatching).mp
      isClassicalStable_twoByTwoFirmMatching

/-- `twoByTwoWorkerMatching` is two-agent stable for
`(twoByTwoFirmChoice, twoByTwoWorkerChoice)`. -/
theorem isStable_twoByTwoWorkerMatching :
    IsStable twoByTwoFirmChoice twoByTwoWorkerChoice twoByTwoWorkerMatching := by
  rw [twoByTwoFirmChoice_def, twoByTwoWorkerChoice_def]
  exact (isClassicalStable_iff_isStable_fiberChoice_maximalChoice Prod.fst Prod.snd
    twoByTwoFirmLe twoByTwoWorkerLe twoByTwoWorkerMatching).mp
      isClassicalStable_twoByTwoWorkerMatching

/-- The two stable matchings `twoByTwoFirmMatching` and `twoByTwoWorkerMatching` are distinct. -/
theorem twoByTwoFirmMatching_ne_twoByTwoWorkerMatching :
    twoByTwoFirmMatching ≠ twoByTwoWorkerMatching := by
  intro hEq
  have hmem : (false, true) ∈ twoByTwoWorkerMatching := hEq ▸ (by simp)
  simp at hmem

/-- In the 2×2 marriage witness, the firm desirability set of `twoByTwoFirmMatching` equals
`twoByTwoFirmMatching`. -/
lemma desirability_twoByTwoFirmMatching_eq :
    desirability twoByTwoFirmChoice twoByTwoFirmMatching = twoByTwoFirmMatching := by
  ext ⟨f, w⟩
  rw [mem_desirability_iff, mem_twoByTwoFirmChoice_iff]
  simp only [Set.mem_insert_iff, true_or, true_and, mem_twoByTwoFirmMatching_iff]
  cases f <;> cases w <;> simp

/-- In the 2×2 marriage witness, the firm desirability set of `twoByTwoWorkerMatching` equals
`Set.univ`. -/
lemma desirability_twoByTwoWorkerMatching_eq :
    desirability twoByTwoFirmChoice twoByTwoWorkerMatching = Set.univ := by
  ext ⟨f, w⟩
  rw [mem_desirability_iff, mem_twoByTwoFirmChoice_iff]
  simp only [Set.mem_insert_iff, true_or, true_and, Set.mem_univ, iff_true]
  cases f <;> cases w <;> simp

/-- Strict inclusion of firm desirability sets between the two stable matchings in the 2×2
marriage witness: `desirability F M_firm ⊂ desirability F M_worker`. -/
theorem desirability_twoByTwoFirmMatching_ssubset :
    desirability twoByTwoFirmChoice twoByTwoFirmMatching ⊂
      desirability twoByTwoFirmChoice twoByTwoWorkerMatching := by
  rw [desirability_twoByTwoFirmMatching_eq, desirability_twoByTwoWorkerMatching_eq]
  refine ⟨Set.subset_univ _, fun hSub ↦ ?_⟩
  have hmem := hSub (Set.mem_univ (false, false))
  simp at hmem

end TwoByTwoWitness

end Papers.arxiv_2505_12721
