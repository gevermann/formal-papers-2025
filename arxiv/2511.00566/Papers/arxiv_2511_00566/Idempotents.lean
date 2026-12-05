module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Macalister Brough, Marianne Johnson,
   Mark Kambites, Carl-Fredrik Nyberg-Brodda, "Free inverse monoids are co-context-free",
   arXiv:2511.00566 (v1), https://arxiv.org/abs/2511.00566v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.ContextFree.Closure
public import PaperLib.GroupTheory.InverseSemigroup.FreeInverseMonoid.MunnTree

import TauCeti.GroupTheory.FreeGroup.GeodesicEdges

/-!
# Idempotents Avoiding a Rooted Branch in Free Inverse Monoids (`arXiv:2511.00566`, Section 3)

Formalization of Section 3 ("Idempotents avoiding a rooted branch") of Tara Macalister Brough,
Marianne Johnson, Mark Kambites, and Carl-Fredrik Nyberg-Brodda, *"Free inverse monoids are
co-context-free"* (`arXiv:2511.00566v1`, `fimcocf.tex`, lines
82–105) in `namespace Papers.arxiv_2511_00566`: rooted-branch avoidance `AvoidsBranch`, the
idempotent languages `idempotentLanguage X` ($L(\mathcal{E})$) and `avoidingIdempotentLanguage x`
($L(\mathcal{E}_x)$), and the explicit context-free grammars `idempotentCFG X` and
`avoidingIdempotentCFG x` generating them when `X` is finite.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2511_00566`:

- **Branch avoidance**: `AvoidsBranch`, `avoidsBranch_iff_not_adj_munnSubgraph`,
  `avoidsBranch_iff_notMem_munnVerts`, `avoidsBranch_iff_forall_munnVerts_not_isReduced_cons`,
  `avoidsBranch_one`, `avoidsBranch_mul_iff_of_isIdempotentElem`,
  `avoidsBranch_mul_of_isIdempotentElem`, `avoidsBranch_star_of_isIdempotentElem`,
  `isIdempotentElem_conj_of_signed`, `avoidsBranch_conj_of_isIdempotentElem`.
- **Languages $L(\mathcal{E})$ and $L(\mathcal{E}_x)$**: `idempotentLanguage`,
  `mem_idempotentLanguage_iff_mk_eq_one`, `even_length_of_mem_idempotentLanguage`,
  `mk_ofList_comm_of_mem_idempotentLanguage`, `invRev_mem_idempotentLanguage_iff`,
  `avoidingIdempotentLanguage`, `mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem`,
  `avoidingIdempotentLanguage_le_idempotentLanguage`, `invRev_mem_avoidingIdempotentLanguage_iff`.
- **Grammars & context-freeness**: `idempotentCFG`, `mem_rules_idempotentCFG_iff`,
  `derives_idempotentCFG_iff`, `language_idempotentCFG`, `isContextFree_idempotentLanguage`,
  `avoidingNT`, `avoidingNT_injective`, `avoidingIdempotentCFG`,
  `mem_rules_avoidingIdempotentCFG_iff`, `derives_avoidingIdempotentCFG_iff`,
  `language_avoidingIdempotentCFG`, `isContextFree_avoidingIdempotentLanguage`.
- **Rank-2 witnesses**: `mem_avoidingIdempotentLanguage_fin2_inv_pair`,
  `mem_avoidingIdempotentLanguage_fin2_conj`, `notMem_avoidingIdempotentLanguage_fin2_direct`.

## Source correspondence

- `fimcocf.tex` (`arXiv:2511.00566v1`):
  - Section 3, lines 84–86: `AvoidsBranch`, `avoidsBranch_iff_not_adj_munnSubgraph`,
    `avoidsBranch_iff_notMem_munnVerts`, `idempotentLanguage`, `avoidingIdempotentLanguage`,
    `even_length_of_mem_idempotentLanguage`, `mk_ofList_comm_of_mem_idempotentLanguage`.
  - Lemma `\label{idpt}`, Part (1) (lines 91–93, 100–101): `idempotentCFG`,
    `language_idempotentCFG`, `isContextFree_idempotentLanguage`.
  - Lemma `\label{idpt}`, Part (2) (lines 94–96, 103): `avoidingIdempotentCFG`,
    `derives_avoidingIdempotentCFG_iff`, `language_avoidingIdempotentCFG`,
    `isContextFree_avoidingIdempotentLanguage`.

## Formalization notes

None.
-/
@[expose] public section

namespace Papers.arxiv_2511_00566

open PaperLib
open FreeInverseMonoid PaperLib.FreeInverseMonoid

/-! ### 1. Rooted-Branch Avoidance on `FreeInverseMonoid X` -/
section AvoidsBranch
variable {X : Type*}

/-- An element `e : FreeInverseMonoid X` avoids a signed generator `x : X × Bool` if `munnEdges e`
does not contain the root-incident Cayley edge `FreeGroup.letterEdge 1 x`. -/
def AvoidsBranch (e : FreeInverseMonoid X) (x : X × Bool) : Prop :=
  FreeGroup.letterEdge 1 x ∉ munnEdges e
theorem avoidsBranch_def (e : FreeInverseMonoid X) (x : X × Bool) :
    AvoidsBranch e x = (FreeGroup.letterEdge 1 x ∉ munnEdges e) := rfl
@[simp, grind =] theorem avoidsBranch_iff {e : FreeInverseMonoid X} {x : X × Bool} :
    AvoidsBranch e x ↔ FreeGroup.letterEdge 1 x ∉ munnEdges e := Iff.rfl
/-- `e` avoids `x` iff `1` and `FreeGroup.mk [x]` are not adjacent in `munnSubgraph e`. -/
theorem avoidsBranch_iff_not_adj_munnSubgraph {e : FreeInverseMonoid X} {x : X × Bool} :
    AvoidsBranch e x ↔ ¬ (munnSubgraph e).Adj 1 (FreeGroup.mk [x]) := by
  induction e with | h w =>
  rw [← FreeMonoid.ofList_toList w, avoidsBranch_iff, munnEdges_mk_ofList, munnSubgraph_mk_ofList,
    munnSubgraphWord_adj]
  refine not_congr ⟨fun he ↦ ⟨FreeGroup.letterEdge 1 x, he, ?_⟩, fun ⟨e', he', hs⟩ ↦ ?_⟩
  · simpa only [one_mul] using (FreeGroup.cayleySym2OfEdge_letterEdge 1 x).symm
  · have hsym : FreeGroup.cayleySym2OfEdge e' =
        FreeGroup.cayleySym2OfEdge (FreeGroup.letterEdge 1 x) := by
      rw [← hs, FreeGroup.cayleySym2OfEdge_letterEdge, one_mul]
    exact FreeGroup.cayleySym2OfEdge_injective hsym ▸ he'

/-- `e` avoids `x` iff `FreeGroup.mk [x]` does not belong to `munnVerts e`. -/
theorem avoidsBranch_iff_notMem_munnVerts {e : FreeInverseMonoid X} {x : X × Bool} :
    AvoidsBranch e x ↔ FreeGroup.mk [x] ∉ munnVerts e := by
  induction e with | h w =>
  rw [← FreeMonoid.ofList_toList w, avoidsBranch_iff, munnEdges_mk_ofList, munnVerts_mk_ofList,
    letterEdge_one_mem_munnEdgesWord_iff]
/-- Word-level characterization of `AvoidsBranch (mk (.ofList w)) x` via `munnVertsWord w`. -/
@[grind =] theorem avoidsBranch_mk_ofList_iff {w : List (X × Bool)} {x : X × Bool} :
    AvoidsBranch (mk (.ofList w)) x ↔ FreeGroup.mk [x] ∉ munnVertsWord w := by
  rw [avoidsBranch_iff_notMem_munnVerts, munnVerts_mk_ofList]

/-- `e` avoids `x` iff no vertex in `munnVerts e` starts with `x` in freely reduced form. -/
theorem avoidsBranch_iff_forall_munnVerts_not_isReduced_cons {e : FreeInverseMonoid X}
    {x : X × Bool} : AvoidsBranch e x ↔ ∀ h ∈ munnVerts e, ∀ r : List (X × Bool),
      FreeGroup.IsReduced (x :: r) → h ≠ FreeGroup.mk (x :: r) := by
  induction e with | h w =>
  rw [← FreeMonoid.ofList_toList w, avoidsBranch_mk_ofList_iff, munnVerts_mk_ofList,
    mk_singleton_mem_munnVertsWord_iff_exists_isReduced]; push Not; rfl
/-- The identity element `1 : FreeInverseMonoid X` avoids every signed generator `x`. -/
theorem avoidsBranch_one (x : X × Bool) : AvoidsBranch (1 : FreeInverseMonoid X) x := by
  rw [avoidsBranch_iff, munnEdges_one]; exact Finset.notMem_empty _
/-- When `e₁` is idempotent, `e₁ * e₂` avoids `x` if and only if both `e₁` and `e₂` avoid `x`. -/
theorem avoidsBranch_mul_iff_of_isIdempotentElem {e₁ e₂ : FreeInverseMonoid X}
    (he₁ : IsIdempotentElem e₁) {x : X × Bool} :
    AvoidsBranch (e₁ * e₂) x ↔ AvoidsBranch e₁ x ∧ AvoidsBranch e₂ x := by
  rw [avoidsBranch_iff_notMem_munnVerts, avoidsBranch_iff_notMem_munnVerts,
    avoidsBranch_iff_notMem_munnVerts, mem_munnVerts_mul,
    isIdempotentElem_iff_toFreeGroup_eq_one.mp he₁, inv_one, one_mul, not_or]
/-- If `e₁` is idempotent and both `e₁` and `e₂` avoid `x`, then `e₁ * e₂` avoids `x`. -/
theorem avoidsBranch_mul_of_isIdempotentElem {e₁ e₂ : FreeInverseMonoid X}
    (he₁ : IsIdempotentElem e₁) {x : X × Bool} (h₁ : AvoidsBranch e₁ x) (h₂ : AvoidsBranch e₂ x) :
    AvoidsBranch (e₁ * e₂) x := (avoidsBranch_mul_iff_of_isIdempotentElem he₁).mpr ⟨h₁, h₂⟩
/-- Every idempotent `e` in `FreeInverseMonoid X` satisfies `star e = e`, so `star e` avoids `x`
if and only if `e` avoids `x`. -/
theorem avoidsBranch_star_of_isIdempotentElem {e : FreeInverseMonoid X} (he : IsIdempotentElem e)
    {x : X × Bool} : AvoidsBranch (star e) x ↔ AvoidsBranch e x := by
  rw [InverseSemigroup.star_eq_self_of_mem_idempotents he]

/-- Conjugating an idempotent `e : FreeInverseMonoid X` by a signed letter `y : X × Bool` and its
formal inverse `(y.1, !y.2)` produces an idempotent. -/
theorem isIdempotentElem_conj_of_signed {e : FreeInverseMonoid X} (he : IsIdempotentElem e)
    (y : X × Bool) : IsIdempotentElem (mk (.of y) * e * mk (.of (y.1, !y.2))) := by
  rw [isIdempotentElem_iff_toFreeGroup_eq_one] at he ⊢
  rw [map_mul, map_mul, he, mul_one, toFreeGroup_mk, toFreeGroup_mk,
    FreeMonoid.signedToFreeGroup_def, FreeMonoid.signedToFreeGroup_def, FreeMonoid.toList_of,
    FreeMonoid.toList_of, ← FreeGroup.inv_mk_singleton, mul_inv_cancel]

private lemma mk_singleton_ne_one_local {X : Type*} (s : X × Bool) : FreeGroup.mk [s] ≠ 1 := by
  rcases s with ⟨a, _ | _⟩
  · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ :=
      (FreeGroup.inv_mk_singleton (w := (a, true))).symm
    rw [hinv]; exact inv_ne_one.mpr (FreeGroup.of_ne_one a)
  · exact FreeGroup.of_ne_one a

private lemma isReduced_pair_of_ne {X : Type*} {y x : X × Bool} (hyx : y ≠ x) :
    FreeGroup.IsReduced [(y.1, !y.2), x] := by
  refine FreeGroup.isReduced_cons_cons.mpr ⟨fun h1 ↦ ?_, FreeGroup.IsReduced.singleton⟩
  by_contra h2; apply hyx; rcases y with ⟨a₁, b₁⟩; rcases x with ⟨a₂, b₂⟩
  dsimp only at h1 h2; subst h1; cases b₁ <;> cases b₂ <;> simp_all

private lemma notMem_munnVertsWord_conj {X : Type*} {v : List (X × Bool)} {y x : X × Bool}
    (hv : FreeGroup.mk v = 1) (hy : FreeGroup.mk [(y.1, !y.2)] ∉ munnVertsWord v) (hyx : y ≠ x) :
    FreeGroup.mk [x] ∉ munnVertsWord ([y] ++ v ++ [(y.1, !y.2)]) := by
  intro hmem
  have hne1 : FreeGroup.mk [x] ≠ 1 := mk_singleton_ne_one_local x
  have hney : FreeGroup.mk [x] ≠ FreeGroup.mk [y] := fun hEq ↦ hyx <| by
    have hx_red : FreeGroup.IsReduced [x] := FreeGroup.IsReduced.singleton
    have hy_red : FreeGroup.IsReduced [y] := FreeGroup.IsReduced.singleton
    injection hx_red.eq_of_mk_eq hy_red hEq with hxy _; exact hxy.symm
  have hmk_yv : FreeGroup.mk ([y] ++ v) = FreeGroup.mk [y] := by
    rw [← FreeGroup.mul_mk, hv, mul_one]
  rw [mem_munnVertsWord_append, hmk_yv, mem_munnVertsWord_append,
    mem_munnVertsWord_singleton, mem_munnVertsWord_singleton] at hmem
  rcases hmem with ((h1 | h2) | hv_mem) | (h3 | h4)
  · exact hne1 h1
  · exact hney h2
  · rw [show (FreeGroup.mk [y])⁻¹ * FreeGroup.mk [x] = FreeGroup.mk [(y.1, !y.2), x] by
      rw [FreeGroup.inv_mk_singleton]; rfl] at hv_mem
    exact hy (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
      ⟨_, hv_mem, [x], isReduced_pair_of_ne hyx, rfl⟩)
  · exact hney (inv_mul_eq_one.mp h3).symm
  · have hmul := eq_mul_of_inv_mul_eq h4
    rw [← FreeGroup.inv_mk_singleton, mul_inv_cancel] at hmul; exact hne1 hmul
/-- If `e` is idempotent and avoids `(y.1, !y.2)` for `y ≠ x`, its `y`-conjugate avoids `x`. -/
theorem avoidsBranch_conj_of_isIdempotentElem {e : FreeInverseMonoid X} (he : IsIdempotentElem e)
    {y x : X × Bool} (hy : AvoidsBranch e (y.1, !y.2)) (hyx : y ≠ x) :
    AvoidsBranch (mk (.of y) * e * mk (.of (y.1, !y.2))) x := by
  induction e with | h w =>
  rw [← FreeMonoid.ofList_toList w, ← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_singleton,
    ← map_mul, ← map_mul, ← FreeMonoid.ofList_append, ← FreeMonoid.ofList_append,
    avoidsBranch_mk_ofList_iff]
  exact notMem_munnVertsWord_conj
    (by simpa only [isIdempotentElem_iff_toFreeGroup_eq_one, toFreeGroup_mk,
      FreeMonoid.signedToFreeGroup_def] using he)
    (by rwa [← FreeMonoid.ofList_toList w, avoidsBranch_mk_ofList_iff] at hy) hyx
end AvoidsBranch

/-! ### 2. Formal Languages $L(\mathcal{E})$ and $L(\mathcal{E}_x)$ -/
section Languages

/-- The formal language $L(\mathcal{E}) \subseteq (X^\pm)^*$ of all signed words representing
idempotent elements of `FreeInverseMonoid X`. -/
def idempotentLanguage (X : Type*) : Language (X × Bool) :=
  {w : List (X × Bool) | IsIdempotentElem (mk (.ofList w))}
theorem idempotentLanguage_def (X : Type*) :
    idempotentLanguage X = {w : List (X × Bool) | IsIdempotentElem (mk (.ofList w))} := rfl
/-- The formal language $L(\mathcal{E}_x) \subseteq (X^\pm)^*$ of all signed words representing
idempotents of `FreeInverseMonoid X` that avoid `x`. -/
def avoidingIdempotentLanguage {X : Type*} (x : X × Bool) : Language (X × Bool) :=
  {w : List (X × Bool) | IsIdempotentElem (mk (.ofList w)) ∧ AvoidsBranch (mk (.ofList w)) x}
theorem avoidingIdempotentLanguage_def {X : Type*} (x : X × Bool) :
    avoidingIdempotentLanguage x = {w : List (X × Bool) |
      IsIdempotentElem (mk (.ofList w)) ∧ AvoidsBranch (mk (.ofList w)) x} := rfl

variable {X : Type*}

@[simp, grind =] theorem mem_idempotentLanguage_iff {w : List (X × Bool)} :
    w ∈ idempotentLanguage X ↔ IsIdempotentElem (mk (.ofList w)) := Iff.rfl
/-- A signed word `w` lies in `idempotentLanguage X` if and only if `FreeGroup.mk w = 1`. -/
theorem mem_idempotentLanguage_iff_mk_eq_one {w : List (X × Bool)} :
    w ∈ idempotentLanguage X ↔ FreeGroup.mk w = 1 := by
  rw [mem_idempotentLanguage_iff, isIdempotentElem_iff_toFreeGroup_eq_one, toFreeGroup_mk,
    FreeMonoid.signedToFreeGroup_def, FreeMonoid.toList_ofList]
@[simp, grind =] theorem mem_avoidingIdempotentLanguage_iff {x : X × Bool} {w : List (X × Bool)} :
    w ∈ avoidingIdempotentLanguage x ↔
      IsIdempotentElem (mk (.ofList w)) ∧ AvoidsBranch (mk (.ofList w)) x := Iff.rfl
/-- A signed word `w` lies in `avoidingIdempotentLanguage x` iff `FreeGroup.mk w = 1` and
`FreeGroup.mk [x] ∉ munnVertsWord w`. -/
theorem mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem {x : X × Bool}
    {w : List (X × Bool)} : w ∈ avoidingIdempotentLanguage x ↔
      FreeGroup.mk w = 1 ∧ FreeGroup.mk [x] ∉ munnVertsWord w := by
  rw [mem_avoidingIdempotentLanguage_iff, ← mem_idempotentLanguage_iff,
    mem_idempotentLanguage_iff_mk_eq_one, avoidsBranch_mk_ofList_iff]
/-- Every `avoidingIdempotentLanguage x` is contained in `idempotentLanguage X`. -/
theorem avoidingIdempotentLanguage_le_idempotentLanguage (x : X × Bool) :
    avoidingIdempotentLanguage x ≤ idempotentLanguage X := fun _ hw ↦ hw.1
/-- The empty word belongs to `idempotentLanguage X`. -/
theorem nil_mem_idempotentLanguage : ([] : List (X × Bool)) ∈ idempotentLanguage X := by
  rw [mem_idempotentLanguage_iff_mk_eq_one, ← FreeGroup.one_eq_mk]
/-- The empty word belongs to `avoidingIdempotentLanguage x`. -/
theorem nil_mem_avoidingIdempotentLanguage (x : X × Bool) :
    ([] : List (X × Bool)) ∈ avoidingIdempotentLanguage x :=
  ⟨nil_mem_idempotentLanguage, by rw [FreeMonoid.ofList_nil, map_one]; exact avoidsBranch_one x⟩
/-- Every word in `idempotentLanguage X` has even length. -/
theorem even_length_of_mem_idempotentLanguage {w : List (X × Bool)}
    (hw : w ∈ idempotentLanguage X) : Even w.length := even_length_of_isIdempotentElem hw
/-- Elements of `FreeInverseMonoid X` represented by words in `idempotentLanguage X` commute. -/
theorem mk_ofList_comm_of_mem_idempotentLanguage {u v : List (X × Bool)}
    (hu : u ∈ idempotentLanguage X) (hv : v ∈ idempotentLanguage X) :
    mk (.ofList u) * mk (.ofList v) = mk (.ofList v) * mk (.ofList u) :=
  InverseSemigroup.comm_of_idempotent hu hv
/-- `idempotentLanguage X` is invariant under formal word inversion `FreeGroup.invRev`. -/
@[grind =] theorem invRev_mem_idempotentLanguage_iff {w : List (X × Bool)} :
    FreeGroup.invRev w ∈ idempotentLanguage X ↔ w ∈ idempotentLanguage X := by
  rw [mem_idempotentLanguage_iff_mk_eq_one, mem_idempotentLanguage_iff_mk_eq_one,
    ← FreeGroup.inv_mk, inv_eq_one]
/-- `avoidingIdempotentLanguage x` is invariant under formal word inversion `FreeGroup.invRev`. -/
@[grind =] theorem invRev_mem_avoidingIdempotentLanguage_iff {x : X × Bool}
    {w : List (X × Bool)} :
    FreeGroup.invRev w ∈ avoidingIdempotentLanguage x ↔ w ∈ avoidingIdempotentLanguage x := by
  rw [mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem,
    mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem, ← FreeGroup.inv_mk, inv_eq_one,
    mem_munnVertsWord_invRev]
  exact and_congr_right fun hw ↦ by rw [hw, one_mul]
end Languages

/-! ### 3. Explicit Context-Free Grammars for $L(\mathcal{E})$ and $L(\mathcal{E}_x)$ -/
section Grammars

private lemma idempotent_word_dichotomy {X : Type*} {w : List (X × Bool)}
    (hne : w ≠ []) (hmk : FreeGroup.mk w = 1) :
    (∃ w₁ w₂ : List (X × Bool), w = w₁ ++ w₂ ∧ w₁ ≠ [] ∧ w₂ ≠ [] ∧
      FreeGroup.mk w₁ = 1 ∧ FreeGroup.mk w₂ = 1) ∨
    (∃ (y : X × Bool) (v : List (X × Bool)),
      w = [y] ++ v ++ [(y.1, !y.2)] ∧ FreeGroup.mk v = 1 ∧
        FreeGroup.mk [(y.1, !y.2)] ∉ munnVertsWord v) := by
  by_cases hsplit : ∃ k : ℕ, 0 < k ∧ k < w.length ∧ FreeGroup.mk (w.take k) = 1
  · left; obtain ⟨k, hk0, hkl, htake⟩ := hsplit
    refine ⟨w.take k, w.drop k, (List.take_append_drop k w).symm, ?_,
      by rw [ne_eq, List.drop_eq_nil_iff]; omega, htake, ?_⟩
    · intro h0; have hl := congrArg List.length h0
      rw [List.length_take_of_le (Nat.le_of_lt hkl), List.length_nil] at hl; omega
    · have hmul : FreeGroup.mk (w.take k) * FreeGroup.mk (w.drop k) = 1 := by
        rw [FreeGroup.mul_mk, List.take_append_drop, hmk]
      rwa [htake, one_mul] at hmul
  · right; push Not at hsplit; cases w with
    | nil => exact False.elim (hne rfl)
    | cons y rest =>
      have hmem_yi : FreeGroup.mk [(y.1, !y.2)] ∈ munnVertsWord rest := by
        rw [← FreeGroup.inv_mk_singleton]
        have hmk_rest : FreeGroup.mk rest = (FreeGroup.mk [y])⁻¹ :=
          mul_left_cancel (a := FreeGroup.mk [y]) (by
            rw [mul_inv_cancel, show FreeGroup.mk [y] * FreeGroup.mk rest =
              FreeGroup.mk (y :: rest) from rfl, hmk])
        rw [← hmk_rest]; exact mk_mem_munnVertsWord rest
      obtain ⟨v, t, hrest_eq, hv_one, hv_not, _⟩ := exists_firstVisit_singleton hmem_yi
      have ht_nil : t = [] := by
        by_contra ht_ne; let p := y :: (v ++ [(y.1, !y.2)])
        have hp_len : p.length < (y :: rest).length := by
          have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht_ne
          rw [hrest_eq]; simp only [p, List.length_cons, List.length_append]; omega
        have hp_mk : FreeGroup.mk p = 1 := by
          change FreeGroup.mk ([y] ++ (v ++ [(y.1, !y.2)])) = 1
          rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hv_one, one_mul,
            ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
        have hp_take : (y :: rest).take p.length = p := by
          rw [hrest_eq, show y :: (v ++ [(y.1, !y.2)] ++ t) = p ++ t by
            simp only [p, List.cons_append, List.append_assoc], List.take_left]
        exact hsplit p.length (by simp only [p, List.length_cons]; omega) hp_len
          (by rwa [hp_take])
      subst ht_nil; rw [List.append_nil] at hrest_eq
      exact ⟨y, v, by simp only [hrest_eq, List.cons_append, List.nil_append], hv_one, hv_not⟩

private def SymInv {T N : Type*} (P : N → List T → Prop) : Symbol T N → List T → Prop
  | .terminal a, part => part = [a]
  | .nonterminal A, part => P A part

private lemma forall₂_symInv_append {T N : Type*} {P : N → List T → Prop}
    {u₁ u₂ : List (Symbol T N)} {ps : List (List T)} :
    List.Forall₂ (SymInv P) (u₁ ++ u₂) ps ↔ ∃ ps₁ ps₂, ps = ps₁ ++ ps₂ ∧
      List.Forall₂ (SymInv P) u₁ ps₁ ∧ List.Forall₂ (SymInv P) u₂ ps₂ := by
  induction u₁ generalizing ps with
  | nil => simp
  | cons _ _ ih =>
    refine ⟨fun h ↦ ?_, fun ⟨_, _, heq, h₁, h₂⟩ ↦ ?_⟩
    · cases h with | @cons _ p _ _ hp hr =>
        obtain ⟨ps₁, ps₂, rfl, h₁, h₂⟩ := ih.mp hr; exact ⟨p :: ps₁, ps₂, rfl, .cons hp h₁, h₂⟩
    · subst heq; cases h₁ with | @cons _ _ _ _ hp hr => exact .cons hp (ih.mpr ⟨_, _, rfl, hr, h₂⟩)

private lemma derives_nonterminal_ind {T : Type*} {g : ContextFreeGrammar T}
    {P : g.NT → List T → Prop}
    (hstep : ∀ r ∈ g.rules, ∀ ps : List (List T),
      List.Forall₂ (SymInv P) r.output ps → P r.input ps.flatten)
    {A : g.NT} {w : List T} (h : g.Derives [.nonterminal A] (w.map Symbol.terminal)) : P A w := by
  have hterm : ∀ v : List T, List.Forall₂ (SymInv P) (v.map Symbol.terminal)
      (v.map (· :: [])) ∧ (v.map (· :: [])).flatten = v := fun v ↦ by
    induction v with
    | nil => exact ⟨.nil, rfl⟩
    | cons a _ ih => exact ⟨.cons rfl ih.1, congrArg (a :: ·) ih.2⟩
  suffices hchain : ∀ {u : List (Symbol T g.NT)} {v : List T},
      g.Derives u (v.map Symbol.terminal) →
        ∃ ps : List (List T), List.Forall₂ (SymInv P) u ps ∧ ps.flatten = v by
    obtain ⟨ps, hps, rfl⟩ := hchain h
    cases hps with | @cons _ p _ _ hp hnil =>
      cases hnil
      simpa only [SymInv, List.flatten_cons, List.flatten_nil, List.append_nil] using hp
  intro u v huv
  refine Relation.ReflTransGen.head_induction_on huv
    ⟨v.map (· :: []), (hterm v).1, (hterm v).2⟩ ?_
  rintro _ _ ⟨r, hr, hrew⟩ - ⟨ps, hps, rfl⟩
  obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
  rw [List.append_assoc] at hps ⊢
  obtain ⟨ps₁, ps₂₃, rfl, h₁, h₂₃⟩ := forall₂_symInv_append.mp hps
  obtain ⟨ps₂, ps₃, rfl, h₂, h₃⟩ := forall₂_symInv_append.mp h₂₃
  refine ⟨ps₁ ++ [ps₂.flatten] ++ ps₃, ?_, by simp [List.flatten_append, List.append_assoc]⟩
  rw [List.append_assoc]
  exact forall₂_symInv_append.mpr ⟨ps₁, [ps₂.flatten] ++ ps₃, rfl, h₁,
    .cons (hstep r hr ps₂ h₂) h₃⟩

private lemma derives_rule_two_nt {T : Type*} {g : ContextFreeGrammar T} {A B C : g.NT}
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules) {w₁ w₂ : List T}
    (h₁ : g.Derives [.nonterminal B] (w₁.map Symbol.terminal))
    (h₂ : g.Derives [.nonterminal C] (w₂.map Symbol.terminal)) :
    g.Derives [.nonterminal A] ((w₁ ++ w₂).map Symbol.terminal) :=
  ContextFreeGrammar.Produces.trans_derives ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
    (ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨w₁, w₂, rfl, h₁, h₂⟩)

private lemma derives_rule_conj {T : Type*} {g : ContextFreeGrammar T} {A B : g.NT} {y z : T}
    (hr : ⟨A, [.terminal y, .nonterminal B, .terminal z]⟩ ∈ g.rules) {v : List T}
    (hv : g.Derives [.nonterminal B] (v.map Symbol.terminal)) :
    g.Derives [.nonterminal A] (([y] ++ v ++ [z]).map Symbol.terminal) := by
  refine ContextFreeGrammar.Produces.trans_derives
    ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩ ?_
  rw [List.append_assoc]
  refine ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨[y], v ++ [z], rfl, .refl _, ?_⟩
  exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨v, [z], rfl, hv, .refl _⟩

private lemma forall₂_symInv_two {T N : Type*} {P : N → List T → Prop} {B C : N}
    {ps : List (List T)} (h : List.Forall₂ (SymInv P) [.nonterminal B, .nonterminal C] ps) :
    ∃ u₁ u₂, ps.flatten = u₁ ++ u₂ ∧ P B u₁ ∧ P C u₂ := by
  cases h with | @cons _ u₁ _ _ hu₁ hr =>
    cases hr with | @cons _ u₂ _ _ hu₂ hnil => cases hnil; exact ⟨u₁, u₂, by simp, hu₁, hu₂⟩

private lemma forall₂_symInv_conj {T N : Type*} {P : N → List T → Prop} {y z : T} {B : N}
    {ps : List (List T)}
    (h : List.Forall₂ (SymInv P) [.terminal y, .nonterminal B, .terminal z] ps) :
    ∃ v, ps.flatten = [y] ++ v ++ [z] ∧ P B v := by
  cases h with | @cons _ _ _ _ hp₁ hr₁ =>
    cases hr₁ with | @cons _ v _ _ hv hr₂ =>
      cases hr₂ with | @cons _ _ _ _ hp₃ hnil => cases hnil; subst hp₁ hp₃; exact ⟨v, by simp, hv⟩

private lemma mem_enumSigned {X : Type*} [Finite X] (s : X × Bool) :
    let eX := (Finite.exists_equiv_fin X).choose_spec.some
    s ∈ (List.finRange (Finite.exists_equiv_fin X).choose).flatMap fun i ↦
      [(eX.symm i, true), (eX.symm i, false)] := by
  rcases s with ⟨a, b⟩; rw [List.mem_flatMap]
  refine ⟨(Finite.exists_equiv_fin X).choose_spec.some a, List.mem_finRange _, ?_⟩
  cases b <;> simp

/-- Context-free grammar over `X × Bool` with single nonterminal `()` and productions
`E → E E | x E x⁻¹ | ε` for all `x : X × Bool`. -/
noncomputable def idempotentCFG (X : Type*) [Finite X] : ContextFreeGrammar (X × Bool) where
  NT := Unit
  initial := ()
  rules :=
    let _ := Classical.typeDecidableEq (ContextFreeRule (X × Bool) Unit)
    let eX := (Finite.exists_equiv_fin X).choose_spec.some
    (⟨(), []⟩ :: ⟨(), [.nonterminal (), .nonterminal ()]⟩ ::
      ((List.finRange (Finite.exists_equiv_fin X).choose).flatMap fun i ↦
        [(eX.symm i, true), (eX.symm i, false)]).map fun x ↦
          ⟨(), [.terminal x, .nonterminal (), .terminal (x.1, !x.2)]⟩).toFinset
theorem idempotentCFG_def (X : Type*) [Finite X] : idempotentCFG X =
    { NT := Unit, initial := (), rules := (idempotentCFG X).rules } := rfl

@[simp, grind =] theorem mem_rules_idempotentCFG_iff {X : Type*} [Finite X]
    {r : ContextFreeRule (X × Bool) (idempotentCFG X).NT} :
    r ∈ (idempotentCFG X).rules ↔
      r = ⟨(), []⟩ ∨ r = ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∨
        ∃ x : X × Bool, r = ⟨(), [.terminal x, .nonterminal (), .terminal (x.1, !x.2)]⟩ := by
  let r₀ : ContextFreeRule (X × Bool) Unit := r
  change r₀ ∈ @List.toFinset _ (Classical.typeDecidableEq _) _ ↔ _
  rw [@List.mem_toFinset _ (Classical.typeDecidableEq _), List.mem_cons, List.mem_cons,
    List.mem_map]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨x, -, h⟩; exact ⟨x, h.symm⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, mem_enumSigned x, rfl⟩

/-- `idempotentCFG X` derives `w` from `[.nonterminal ()]` iff `w ∈ idempotentLanguage X`. -/
@[simp, grind =] theorem derives_idempotentCFG_iff {X : Type*} [Finite X] {w : List (X × Bool)} :
    (idempotentCFG X).Derives [.nonterminal ()] (w.map Symbol.terminal) ↔
      w ∈ idempotentLanguage X := by
  rw [mem_idempotentLanguage_iff_mk_eq_one]
  refine ⟨derives_nonterminal_ind (P := fun _ u ↦ FreeGroup.mk u = 1) fun r hr ps hps ↦ ?_, ?_⟩
  · rw [mem_rules_idempotentCFG_iff] at hr; rcases hr with rfl | rfl | ⟨x, rfl⟩
    · cases hps; exact FreeGroup.one_eq_mk.symm
    · obtain ⟨u₁, u₂, hfl, hu₁, hu₂⟩ := forall₂_symInv_two hps
      rw [hfl, ← FreeGroup.mul_mk, hu₁, hu₂, mul_one]
    · obtain ⟨u, hfl, hu⟩ := forall₂_symInv_conj hps
      rw [hfl, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hu, mul_one,
        ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
  · suffices hgen : ∀ n : ℕ, ∀ u : List (X × Bool), u.length = n → FreeGroup.mk u = 1 →
        (idempotentCFG X).Derives [.nonterminal ()] (u.map Symbol.terminal) from
      fun hw ↦ hgen w.length w rfl hw
    intro n; induction n using Nat.strongRecOn with | ind n ih =>
      intro u hlen hu; by_cases hne : u = []
      · subst hne; exact ContextFreeGrammar.Produces.single
          ⟨⟨(), []⟩, mem_rules_idempotentCFG_iff.mpr (Or.inl rfl),
            ContextFreeRule.Rewrites.input_output⟩
      · rcases idempotent_word_dichotomy hne hu with
          ⟨u₁, u₂, rfl, hu₁_ne, hu₂_ne, hu₁, hu₂⟩ | ⟨y, v, rfl, hv_one, -⟩
        · have hl₁ : 0 < u₁.length := List.length_pos_of_ne_nil hu₁_ne
          have hl₂ : 0 < u₂.length := List.length_pos_of_ne_nil hu₂_ne
          rw [List.length_append] at hlen
          exact derives_rule_two_nt (g := idempotentCFG X)
            (mem_rules_idempotentCFG_iff.mpr (Or.inr (Or.inl rfl)))
            (ih u₁.length (by omega) u₁ rfl hu₁) (ih u₂.length (by omega) u₂ rfl hu₂)
        · simp only [List.length_append, List.length_singleton] at hlen
          exact derives_rule_conj (g := idempotentCFG X)
            (mem_rules_idempotentCFG_iff.mpr (Or.inr (Or.inr ⟨y, rfl⟩)))
            (ih v.length (by omega) v rfl hv_one)

/-- Over any finite alphabet `X`, `idempotentCFG X` generates `idempotentLanguage X`. -/
theorem language_idempotentCFG (X : Type*) [Finite X] :
    (idempotentCFG X).language = idempotentLanguage X := by ext w; exact derives_idempotentCFG_iff
/-- Over any finite alphabet `X`, `idempotentLanguage X` is context-free. -/
theorem isContextFree_idempotentLanguage (X : Type*) [Finite X] :
    (idempotentLanguage X).IsContextFree := ⟨idempotentCFG X, language_idempotentCFG X⟩

/-- Nonterminal encoding of `a : X × Bool` in `Fin (Finite.exists_equiv_fin X).choose × Bool`. -/
noncomputable def avoidingNT {X : Type*} [Finite X] (a : X × Bool) :
    Fin (Finite.exists_equiv_fin X).choose × Bool :=
  ((Finite.exists_equiv_fin X).choose_spec.some a.1, a.2)
theorem avoidingNT_def {X : Type*} [Finite X] (a : X × Bool) :
    avoidingNT a = ((Finite.exists_equiv_fin X).choose_spec.some a.1, a.2) := rfl
/-- `avoidingNT` is injective on `X × Bool`. -/
theorem avoidingNT_injective {X : Type*} [Finite X] :
    Function.Injective (avoidingNT (X := X)) := by
  rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
  simp only [avoidingNT, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h; exact Prod.ext h.1 h.2
@[simp, grind =] theorem avoidingNT_inj {X : Type*} [Finite X] {a b : X × Bool} :
    avoidingNT a = avoidingNT b ↔ a = b := avoidingNT_injective.eq_iff
private noncomputable def avoidingNTSym {X : Type*} [Finite X]
    (q : Fin (Finite.exists_equiv_fin X).choose × Bool) : X × Bool :=
  ((Finite.exists_equiv_fin X).choose_spec.some.symm q.1, q.2)
private lemma avoidingNTSym_avoidingNT {X : Type*} [Finite X] (a : X × Bool) :
    avoidingNTSym (avoidingNT a) = a := by rcases a with ⟨x, b⟩; simp [avoidingNT, avoidingNTSym]

/-- Context-free grammar with nonterminals `Z_a`, start symbol `Z_x = avoidingNT x`, and rules
`Z_a → Z_a Z_a | y Z_{y⁻¹} y⁻¹ | ε` for `y ≠ a`. -/
noncomputable def avoidingIdempotentCFG {X : Type*} [Finite X] (x : X × Bool) :
    ContextFreeGrammar (X × Bool) where
  NT := Fin (Finite.exists_equiv_fin X).choose × Bool
  initial := avoidingNT x
  rules :=
    let _ := Classical.typeDecidableEq
      (ContextFreeRule (X × Bool) (Fin (Finite.exists_equiv_fin X).choose × Bool))
    let eX := (Finite.exists_equiv_fin X).choose_spec.some
    let allSigned := (List.finRange (Finite.exists_equiv_fin X).choose).flatMap fun i ↦
      [(eX.symm i, true), (eX.symm i, false)]
    (allSigned.flatMap fun a ↦
      ⟨avoidingNT a, []⟩ ::
        ⟨avoidingNT a, [.nonterminal (avoidingNT a), .nonterminal (avoidingNT a)]⟩ ::
        (allSigned.filter fun y ↦ decide (avoidingNT y ≠ avoidingNT a)).map fun y ↦
          ⟨avoidingNT a, [.terminal y, .nonterminal (avoidingNT (y.1, !y.2)),
            .terminal (y.1, !y.2)]⟩).toFinset
theorem avoidingIdempotentCFG_def {X : Type*} [Finite X] (x : X × Bool) :
    avoidingIdempotentCFG x =
      { NT := Fin (Finite.exists_equiv_fin X).choose × Bool, initial := avoidingNT x
        rules := (avoidingIdempotentCFG x).rules } := rfl

@[simp, grind =] theorem mem_rules_avoidingIdempotentCFG_iff {X : Type*} [Finite X] {x : X × Bool}
    {r : ContextFreeRule (X × Bool) (avoidingIdempotentCFG x).NT} :
    r ∈ (avoidingIdempotentCFG x).rules ↔ ∃ a : X × Bool,
      r = ⟨avoidingNT a, []⟩ ∨
      r = ⟨avoidingNT a, [.nonterminal (avoidingNT a), .nonterminal (avoidingNT a)]⟩ ∨
      ∃ y : X × Bool, y ≠ a ∧ r = ⟨avoidingNT a,
        [.terminal y, .nonterminal (avoidingNT (y.1, !y.2)), .terminal (y.1, !y.2)]⟩ := by
  let r₀ : ContextFreeRule (X × Bool) (Fin (Finite.exists_equiv_fin X).choose × Bool) := r
  change r₀ ∈ @List.toFinset _ (Classical.typeDecidableEq _) _ ↔ _
  rw [@List.mem_toFinset _ (Classical.typeDecidableEq _), List.mem_flatMap]; refine ⟨?_, ?_⟩
  · rintro ⟨a, -, hmem⟩; rw [List.mem_cons, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | rfl | ⟨y, hy, h⟩
    · exact ⟨a, Or.inl rfl⟩
    · exact ⟨a, Or.inr (Or.inl rfl)⟩
    · rw [List.mem_filter, decide_eq_true_eq, ne_eq, avoidingNT_inj] at hy
      exact ⟨a, Or.inr (Or.inr ⟨y, hy.2, h.symm⟩)⟩
  · rintro ⟨a, rfl | rfl | ⟨y, hya, rfl⟩⟩
    · exact ⟨a, mem_enumSigned a, List.mem_cons_self⟩
    · exact ⟨a, mem_enumSigned a, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · refine ⟨a, mem_enumSigned a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)⟩
      refine List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨mem_enumSigned y, ?_⟩, rfl⟩
      rwa [decide_eq_true_eq, ne_eq, avoidingNT_inj]

/-- From any nonterminal `avoidingNT a`, `avoidingIdempotentCFG x` derives `w` if and only if
`w ∈ avoidingIdempotentLanguage a`. -/
@[simp, grind =] theorem derives_avoidingIdempotentCFG_iff {X : Type*} [Finite X] {x a : X × Bool}
    {w : List (X × Bool)} :
    (avoidingIdempotentCFG x).Derives [.nonterminal (avoidingNT a)] (w.map Symbol.terminal) ↔
      w ∈ avoidingIdempotentLanguage a := by
  rw [mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem]; refine ⟨fun hder ↦ ?_, ?_⟩
  · have hind := derives_nonterminal_ind (g := avoidingIdempotentCFG x)
      (P := fun q u ↦ FreeGroup.mk u = 1 ∧
        FreeGroup.mk [avoidingNTSym (X := X) q] ∉ munnVertsWord u)
      (fun r hr ps hps ↦ ?_) hder
    · rwa [avoidingNTSym_avoidingNT] at hind
    · rw [mem_rules_avoidingIdempotentCFG_iff] at hr
      rcases hr with ⟨b, rfl | rfl | ⟨y, hyb, rfl⟩⟩
      · cases hps; refine ⟨FreeGroup.one_eq_mk.symm, ?_⟩
        rw [List.flatten_nil, munnVertsWord_nil, Finset.mem_singleton]
        exact mk_singleton_ne_one_local _
      · obtain ⟨u₁, u₂, hfl, hu₁, hu₂⟩ := forall₂_symInv_two hps
        rw [avoidingNTSym_avoidingNT] at hu₁ hu₂ ⊢
        rw [hfl]; refine ⟨by rw [← FreeGroup.mul_mk, hu₁.1, hu₂.1, mul_one], ?_⟩
        rw [mem_munnVertsWord_append, hu₁.1, inv_one, one_mul, not_or]; exact ⟨hu₁.2, hu₂.2⟩
      · obtain ⟨v, hfl, hv⟩ := forall₂_symInv_conj hps
        rw [avoidingNTSym_avoidingNT] at hv ⊢
        rw [hfl]; refine ⟨?_, notMem_munnVertsWord_conj hv.1 hv.2 hyb⟩
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hv.1, mul_one,
          ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
  · suffices hgen : ∀ n : ℕ, ∀ (b : X × Bool) (u : List (X × Bool)), u.length = n →
        FreeGroup.mk u = 1 → FreeGroup.mk [b] ∉ munnVertsWord u →
        (avoidingIdempotentCFG x).Derives [.nonterminal (avoidingNT b)]
          (u.map Symbol.terminal) from fun ⟨hw, hnot⟩ ↦ hgen w.length a w rfl hw hnot
    intro n; induction n using Nat.strongRecOn with | ind n ih =>
      intro b u hlen hu hnot; by_cases hne : u = []
      · subst hne; exact ContextFreeGrammar.Produces.single
          ⟨⟨avoidingNT b, []⟩, mem_rules_avoidingIdempotentCFG_iff.mpr ⟨b, Or.inl rfl⟩,
            ContextFreeRule.Rewrites.input_output⟩
      · rcases idempotent_word_dichotomy hne hu with
          ⟨u₁, u₂, rfl, hu₁_ne, hu₂_ne, hu₁, hu₂⟩ | ⟨y, v, rfl, hv_one, hv_not⟩
        · have hl₁ : 0 < u₁.length := List.length_pos_of_ne_nil hu₁_ne
          have hl₂ : 0 < u₂.length := List.length_pos_of_ne_nil hu₂_ne
          rw [List.length_append] at hlen
          rw [mem_munnVertsWord_append, hu₁, inv_one, one_mul, not_or] at hnot
          exact derives_rule_two_nt (g := avoidingIdempotentCFG x)
            (mem_rules_avoidingIdempotentCFG_iff.mpr ⟨b, Or.inr (Or.inl rfl)⟩)
            (ih u₁.length (by omega) b u₁ rfl hu₁ hnot.1)
            (ih u₂.length (by omega) b u₂ rfl hu₂ hnot.2)
        · have hyb : y ≠ b := by
            rintro rfl; apply hnot; rw [List.append_assoc, mem_munnVertsWord_append]
            exact Or.inl (mem_munnVertsWord_singleton.mpr (Or.inr rfl))
          simp only [List.length_append, List.length_singleton] at hlen
          exact derives_rule_conj (g := avoidingIdempotentCFG x)
            (mem_rules_avoidingIdempotentCFG_iff.mpr ⟨b, Or.inr (Or.inr ⟨y, hyb, rfl⟩)⟩)
            (ih v.length (by omega) (y.1, !y.2) v rfl hv_one hv_not)

/-- `avoidingIdempotentCFG x` generates `avoidingIdempotentLanguage x` for `[Finite X]`. -/
theorem language_avoidingIdempotentCFG {X : Type*} [Finite X] (x : X × Bool) :
    (avoidingIdempotentCFG x).language = avoidingIdempotentLanguage x := by
  ext w; exact derives_avoidingIdempotentCFG_iff
/-- Over any finite alphabet `X`, `avoidingIdempotentLanguage x` is context-free. -/
theorem isContextFree_avoidingIdempotentLanguage {X : Type*} [Finite X] (x : X × Bool) :
    (avoidingIdempotentLanguage x).IsContextFree :=
  ⟨avoidingIdempotentCFG x, language_avoidingIdempotentCFG x⟩
end Grammars

/-! ### 4. Concrete Rank-2 Witnesses on `Fin 2` -/
section Witnesses
private lemma mk_pair_inv_self {X : Type*} (y : X × Bool) : FreeGroup.mk [y, (y.1, !y.2)] = 1 := by
  rw [show [y, (y.1, !y.2)] = [y] ++ [(y.1, !y.2)] from rfl, ← FreeGroup.mul_mk,
    ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
/-- On `Fin 2`, `[(0, false), (0, true)]` represents an idempotent avoiding `(0, true)`. -/
theorem mem_avoidingIdempotentLanguage_fin2_inv_pair :
    ([(0, false), (0, true)] : List (Fin 2 × Bool)) ∈
      avoidingIdempotentLanguage ((0 : Fin 2), true) :=
  mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem.mpr
    ⟨mk_pair_inv_self ((0 : Fin 2), false),
      notMem_munnVertsWord_conj (y := (0, false)) (v := []) FreeGroup.one_eq_mk.symm
        (by rw [munnVertsWord_nil, Finset.mem_singleton]; exact mk_singleton_ne_one_local _)
        (by decide)⟩
/-- On `Fin 2`, `[(1, true), (0, true), (0, false), (1, false)]` avoids `(0, true)`. -/
theorem mem_avoidingIdempotentLanguage_fin2_conj :
    ([(1, true), (0, true), (0, false), (1, false)] : List (Fin 2 × Bool)) ∈
      avoidingIdempotentLanguage ((0 : Fin 2), true) := by
  have hv : FreeGroup.mk ([(0, true), (0, false)] : List (Fin 2 × Bool)) = 1 :=
    mk_pair_inv_self ((0 : Fin 2), true)
  have hv_not : FreeGroup.mk ([(1, false)] : List (Fin 2 × Bool)) ∉
      munnVertsWord ([(0, true), (0, false)] : List (Fin 2 × Bool)) :=
    notMem_munnVertsWord_conj (y := (0, true)) (v := []) FreeGroup.one_eq_mk.symm
      (by rw [munnVertsWord_nil, Finset.mem_singleton]; exact mk_singleton_ne_one_local _)
      (by decide)
  rw [mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem]
  rw [show ([(1, true), (0, true), (0, false), (1, false)] : List (Fin 2 × Bool)) =
    [(1, true)] ++ [(0, true), (0, false)] ++ [(1, false)] from rfl]
  refine ⟨?_, notMem_munnVertsWord_conj (y := (1, true)) hv hv_not (by decide)⟩
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hv, mul_one]
  exact mk_pair_inv_self ((1 : Fin 2), true)

/-- On `Fin 2`, `[(0, true), (0, false)]` does not avoid `(0, true)`. -/
theorem notMem_avoidingIdempotentLanguage_fin2_direct :
    ([(0, true), (0, false)] : List (Fin 2 × Bool)) ∉
      avoidingIdempotentLanguage ((0 : Fin 2), true) := by
  rw [mem_avoidingIdempotentLanguage_iff_mk_eq_one_and_notMem, not_and]
  exact fun _ hnot ↦ hnot
    (mem_munnVertsWord_iff_prefix.mpr ⟨[(0, true)], ⟨[(0, false)], rfl⟩, rfl⟩)
end Witnesses
end Papers.arxiv_2511_00566
