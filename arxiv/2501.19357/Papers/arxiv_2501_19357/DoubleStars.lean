module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Forest
public import Papers.arxiv_2501_19357.LeafyAndStars

/-!
# Well-Failed Generalized Stars, Pendent Generalized Stars, and Double Generalized Stars

Formalization of Section 3 (Part 1b) of Bonnie C. Jacob, *Well-failed graphs*
(`arXiv:2501.19357v1`):

1. **Well-failed generalized stars**: `isGeneralizedStar_subdividedClaw`,
   `isWellFailed_subdividedClaw`, and `IsGeneralizedStar.isWellFailed_iff`.
2. **Pendent generalized stars and double generalized stars**: `IsPendentGenStar`,
   `IsTree.exists_two_isPendentGenStar`, `IsDoubleGenStar`, `doubleAdjustedWhiteSet`,
   `IsDoubleGenStar.isMinimalFort_doubleAdjustedWhiteSet`, and
   `IsDoubleGenStar.isWellFailed_iff_isLeafy`.

All results are proved under standard Lean axioms.

## Source correspondence

`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, Section 3, lines 340–418):
- Lemmas 3.5–3.6 (`\label{lem:specialgenstar}`, lines 361–379):
  `isWellFailed_subdividedClaw`, `IsGeneralizedStar.isWellFailed_iff`.
- Pendent & double generalized stars, Lemmas 3.7–3.9 (`\label{lem:twopgs}`, lines 381–417):
  `IsPendentGenStar`,
  `IsTree.exists_two_isPendentGenStar`, `IsDoubleGenStar`,
  `IsDoubleGenStar.isMinimalFort_doubleAdjustedWhiteSet`,
  `IsDoubleGenStar.isWellFailed_iff_isLeafy`.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

section SpecialAndDoubleStars

variable {V W : Type*}

private lemma subdividedClaw_nbr_cases (x y : Fin 7) (h : subdividedClaw.Adj x y) :
    (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨
    (x = 1 ∧ (y = 0 ∨ y = 4)) ∨ (x = 2 ∧ (y = 0 ∨ y = 5)) ∨ (x = 3 ∧ (y = 0 ∨ y = 6)) ∨
    (x = 4 ∧ y = 1) ∨ (x = 5 ∧ y = 2) ∨ (x = 6 ∧ y = 3) := by
  fin_cases x <;> fin_cases y <;> revert h <;> decide
private lemma isFort_sc_base0 : IsFort subdividedClaw {0, 4, 5, 6} := by
  refine ⟨⟨0, by simp⟩, fun x hx ⟨w, ⟨hxw, _⟩, hu⟩ ↦ ?_⟩; fin_cases x <;> simp at hx
  · exact absurd ((hu 0 ⟨by decide, by simp⟩).trans (hu 4 ⟨by decide, by simp⟩).symm) (by decide)
  · exact absurd ((hu 0 ⟨by decide, by simp⟩).trans (hu 5 ⟨by decide, by simp⟩).symm) (by decide)
  · exact absurd ((hu 0 ⟨by decide, by simp⟩).trans (hu 6 ⟨by decide, by simp⟩).symm) (by decide)
private lemma isFort_sc_pair {s₁ s₂ l₁ l₂ : Fin 7}
    (h : (s₁ = 1 ∧ s₂ = 2 ∧ l₁ = 4 ∧ l₂ = 5) ∨ (s₁ = 1 ∧ s₂ = 3 ∧ l₁ = 4 ∧ l₂ = 6) ∨
      (s₁ = 2 ∧ s₂ = 3 ∧ l₁ = 5 ∧ l₂ = 6)) : IsFort subdividedClaw {s₁, s₂, l₁, l₂} := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨⟨1, by simp⟩, fun x hx ⟨w, ⟨hxw, hw⟩, hu⟩ ↦ ?_⟩; fin_cases x <;> simp at hx
    · exact absurd ((hu 1 ⟨by decide, by simp⟩).trans (hu 2 ⟨by decide, by simp⟩).symm) (by decide)
    all_goals fin_cases w <;> simp at hw <;> revert hxw <;> decide
  · refine ⟨⟨1, by simp⟩, fun x hx ⟨w, ⟨hxw, hw⟩, hu⟩ ↦ ?_⟩; fin_cases x <;> simp at hx
    · exact absurd ((hu 1 ⟨by decide, by simp⟩).trans (hu 3 ⟨by decide, by simp⟩).symm) (by decide)
    all_goals fin_cases w <;> simp at hw <;> revert hxw <;> decide
  · refine ⟨⟨2, by simp⟩, fun x hx ⟨w, ⟨hxw, hw⟩, hu⟩ ↦ ?_⟩; fin_cases x <;> simp at hx
    · exact absurd ((hu 2 ⟨by decide, by simp⟩).trans (hu 3 ⟨by decide, by simp⟩).symm) (by decide)
    all_goals fin_cases w <;> simp at hw <;> revert hxw <;> decide
private lemma subdividedClaw_not_highDegree {c : Fin 7} (hc : c ≠ 0) :
    ¬ IsHighDegree subdividedClaw c := by
  rintro ⟨a, b, d, hab, had, hbd, hca, hcb, hcd⟩
  have h2 : ∀ x y : Fin 7, subdividedClaw.Adj c x → subdividedClaw.Adj c y → x ≠ y →
      x = 0 ∨ y = 0 := by
    intro x y hx hy hxy; fin_cases c <;> fin_cases x <;> fin_cases y <;>
      first | exact absurd rfl hc | exact absurd rfl hxy | (revert hx hy; decide)
  rcases h2 a b hca hcb hab with rfl | rfl
  · rcases h2 0 d hca hcd had with _ | rfl
    · rcases h2 b d hcb hcd hbd with rfl | rfl <;> contradiction
    · exact had rfl
  · rcases h2 a d hca hcd had with rfl | rfl <;> contradiction

/-- The 7-vertex subdivided claw `S(K_{1,3})` is a generalized star with unique high-degree
center `0`. -/
theorem isGeneralizedStar_subdividedClaw : IsGeneralizedStar subdividedClaw :=
  ⟨isTree_subdividedClaw, 0,
    ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    fun c hc ↦ by_contra fun hc0 ↦ subdividedClaw_not_highDegree hc0 hc⟩

/-- **Lemma 3.5 (`lem:specialgenstar`)**: The 7-vertex subdivided claw `S(K_{1,3})` is well-failed,
with every minimal fort having cardinality `4`. -/
theorem isWellFailed_subdividedClaw : IsWellFailed subdividedClaw := by
  have h4 : ∀ W : Set (Fin 7), IsMinimalFort subdividedClaw W → W.ncard = 4 := by
    intro W hW
    have heq_of : ∀ F : Set (Fin 7), IsFort subdividedClaw F → F ⊆ W → W = F := fun F hF hsub ↦
      by_contra fun hne ↦ hW.2 F (ssubset_of_subset_of_ne hsub (Ne.symm hne)) hF
    have hleg : ∀ s l : Fin 7, (s = 1 ∧ l = 4 ∨ s = 2 ∧ l = 5 ∨ s = 3 ∧ l = 6) →
        ∀ y, subdividedClaw.Adj s y ↔ y = 0 ∨ y = l := by
      rintro s l (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) y <;> fin_cases y <;> decide
    have hleaf : ∀ s l : Fin 7, (s = 1 ∧ l = 4 ∨ s = 2 ∧ l = 5 ∨ s = 3 ∧ l = 6) →
        s ∈ W → l ∈ W := fun s l hsl hs ↦ by_contra fun hnl ↦ hW.1.2 l hnl ⟨s, ⟨by
          rcases hsl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, hs⟩, fun y hy ↦ by
            have hy' := hy.1; rcases hsl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (fin_cases y <;> revert hy' <;> decide)⟩
    have hcard4 : ∀ a b c d : Fin 7, ({a, b, c, d} : Finset (Fin 7)).card = 4 →
        W = {a, b, c, d} → W.ncard = 4 := fun a b c d hc hWeq ↦ by
      simpa [hWeq, ← Set.ncard_coe_finset] using hc
    by_cases h0 : 0 ∈ W
    · have hstem : ∀ s l, (s = 1 ∧ l = 4 ∨ s = 2 ∧ l = 5 ∨ s = 3 ∧ l = 6) → s ∉ W → l ∈ W :=
        fun s l h hns ↦ by_contra fun hnl ↦ hW.1.2 s hns ⟨0, ⟨by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, h0⟩,
          fun y hy ↦ ((hleg s l h y).mp hy.1).resolve_right fun hy0 ↦ hnl (hy0 ▸ hy.2)⟩
      exact hcard4 0 4 5 6 (by decide) (heq_of _ isFort_sc_base0 (by
        rintro x (rfl | rfl | rfl | rfl)
        · exact h0
        · by_cases h1 : 1 ∈ W; exacts [hleaf 1 4 (Or.inl ⟨rfl, rfl⟩) h1,
            hstem 1 4 (Or.inl ⟨rfl, rfl⟩) h1]
        · by_cases h2 : 2 ∈ W; exacts [hleaf 2 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2,
            hstem 2 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2]
        · by_cases h3 : 3 ∈ W; exacts [hleaf 3 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3,
            hstem 3 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3]))
    · have hrev : ∀ s l, (s = 1 ∧ l = 4 ∨ s = 2 ∧ l = 5 ∨ s = 3 ∧ l = 6) → l ∈ W → s ∈ W :=
        fun s l h hl ↦ by_contra fun hns ↦ hW.1.2 s hns ⟨l, ⟨by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, hl⟩,
          fun y hy ↦ ((hleg s l h y).mp hy.1).resolve_left fun hy0 ↦ h0 (hy0 ▸ hy.2)⟩
      have h123 : 1 ∈ W ∨ 2 ∈ W ∨ 3 ∈ W := by
        obtain ⟨w, hw⟩ := hW.1.1; fin_cases w
        exacts [absurd hw h0, Or.inl hw, Or.inr (Or.inl hw), Or.inr (Or.inr hw),
          Or.inl (hrev 1 4 (Or.inl ⟨rfl, rfl⟩) hw),
          Or.inr (Or.inl (hrev 2 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hw)),
          Or.inr (Or.inr (hrev 3 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hw))]
      have htwo : (1 ∈ W ∧ 2 ∈ W) ∨ (1 ∈ W ∧ 3 ∈ W) ∨ (2 ∈ W ∧ 3 ∈ W) := by
        by_contra hnot; push Not at hnot; have hfail : ∀ s : Fin 7, s ∈ W → subdividedClaw.Adj 0 s →
            (∀ y, subdividedClaw.Adj 0 y → y ∈ W → y = s) → False := fun s hs hadj huniq ↦
          hW.1.2 0 h0 ⟨s, ⟨hadj, hs⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
        rcases h123 with h1 | h2 | h3
        · exact hfail 1 h1 (by decide) fun y hy hyW ↦ by
            have hy' := subdividedClaw_nbr_cases 0 y hy
            simp only [Fin.reduceEq, false_and, or_false, true_and] at hy'
            rcases hy' with rfl | rfl | rfl
            exacts [rfl, absurd hyW (hnot.1 h1), absurd hyW (hnot.2.1 h1)]
        · exact hfail 2 h2 (by decide) fun y hy hyW ↦ by
            have hy' := subdividedClaw_nbr_cases 0 y hy
            simp only [Fin.reduceEq, false_and, or_false, true_and] at hy'
            rcases hy' with rfl | rfl | rfl
            exacts [absurd h2 (hnot.1 hyW), rfl, absurd hyW (hnot.2.2 h2)]
        · exact hfail 3 h3 (by decide) fun y hy hyW ↦ by
            have hy' := subdividedClaw_nbr_cases 0 y hy
            simp only [Fin.reduceEq, false_and, or_false, true_and] at hy'
            rcases hy' with rfl | rfl | rfl
            exacts [absurd h3 (hnot.2.1 hyW), absurd h3 (hnot.2.2 hyW), rfl]
      rcases htwo with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · exact hcard4 1 2 4 5 (by decide) (heq_of _ (isFort_sc_pair (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
          (by rintro x (rfl | rfl | rfl | rfl); exacts [h1, h2,
            hleaf 1 4 (Or.inl ⟨rfl, rfl⟩) h1, hleaf 2 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2]))
      · exact hcard4 1 3 4 6 (by decide) (heq_of _
          (isFort_sc_pair (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
          (by rintro x (rfl | rfl | rfl | rfl); exacts [h1, h3,
            hleaf 1 4 (Or.inl ⟨rfl, rfl⟩) h1, hleaf 3 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3]))
      · exact hcard4 2 3 5 6 (by decide) (heq_of _
          (isFort_sc_pair (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
          (by rintro x (rfl | rfl | rfl | rfl); exacts [h2, h3,
            hleaf 2 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2, hleaf 3 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3]))
  rw [isWellFailed_iff_forall_isMinimalFort_ncard_eq]
  exact fun W₁ W₂ h1 h2 ↦ (h4 W₁ h1).trans (h4 W₂ h2).symm
private lemma exists_isPendentPath_of_convex_hull [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {U : Set V}
    (hconv : ∀ a b, a ∈ U → b ∈ U → ∀ p : T.Walk a b, p.IsPath → ∀ x ∈ p.support, x ∈ U)
    (hhd : ∀ z, IsHighDegree T z → z ∈ U) {v u : V} (hv : v ∈ U) (hvu : T.Adj v u) (hu : u ∉ U) :
    ∃ L, IsPendentPath T v L ∧ (∃ (hL : 0 < L.length), L[0] = u) ∧ Disjoint {x | x ∈ L} U := by
  classical
  obtain ⟨L, hL, hlen, h0⟩ := exists_isPendentPath_of_no_highDegree hT hvu
    fun z ⟨p, hp, hu_mem⟩ hz ↦ hu (hconv v z hv (hhd z hz) p hp u hu_mem)
  refine ⟨L, hL, ⟨hlen, h0⟩, Set.disjoint_left.mpr fun x hxL hxU ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
  have h0_in : ∀ k (hk : k < L.length), ∃ q : T.Walk v L[k], q.IsPath ∧ L[0] ∈ q.support := by
    intro k; induction k with
    | zero => intro _; exact ⟨.cons hL.2.2.2.1 .nil, isPath_cons_nil hL.2.2.2.1, by simp⟩
    | succ m ihm =>
      intro hm; obtain ⟨q, hq, h0q⟩ := ihm (by omega)
      have hnot : L[m + 1] ∉ q.support := fun hmem ↦ by
        have hd1 := T.dist_le (q.takeUntil L[m + 1] hmem)
        have hd2 := Walk.length_takeUntil_le_length q hmem
        obtain ⟨pm, hpm, hlen_m, _⟩ := hL.exists_isPath m (by omega)
        have hq_len : q.length = m + 1 := by
          rw [(hT.existsUnique_path v L[m]).unique hq hpm, hlen_m]
        have hd4 := hL.dist_eq hT hm; omega
      exact ⟨q.concat (hL.2.2.2.2.1 m hm), hq.concat hnot (hL.2.2.2.2.1 m hm),
        by simp [Walk.support_concat, h0q]⟩
  obtain ⟨q, hq, h0q⟩ := h0_in k hk; exact hu (hconv v L[k] hv hxU q hq u (h0 ▸ h0q))
private lemma starGraph_isLeafy {n : ℕ} (hn : 3 ≤ n) : IsLeafy (starGraph (0 : Fin (n + 1))) := by
  have hleaf : ∀ x : Fin (n + 1), x ≠ 0 → (starGraph (0 : Fin (n + 1))).IsLeaf x := fun x hx ↦
    ⟨0, by simp [hx], fun w hw ↦ by
      dsimp only at hw; rw [starGraph_adj] at hw
      rcases hw with ⟨_, rfl | rfl⟩; exacts [absurd rfl hx, rfl]⟩
  intro v hnv; have hv0 : v = 0 := by_contra fun hne ↦ hnv (hleaf v hne); subst hv0
  let a : Fin (n + 1) := ⟨1, by omega⟩; let b : Fin (n + 1) := ⟨2, by omega⟩
  have ha0 : a ≠ 0 := by simp [a, Fin.ext_iff]
  have hb0 : b ≠ 0 := by simp [b, Fin.ext_iff]
  exact ⟨a, b, by simp [a, b, Fin.ext_iff], ⟨by simp [ha0.symm], hleaf a ha0⟩,
    ⟨by simp [hb0.symm], hleaf b hb0⟩⟩
private lemma adjustedGenStarWhiteSet_inter_leg_ncard {T : SimpleGraph V} (hT : T.IsTree)
    {c : V} {L : List V} (hL : IsPendentPath T c L) (hl2 : 2 ≤ L.length) :
    ({x | x ∈ L} ∩ adjustedGenStarWhiteSet T c).ncard = (L.length + 1) / 2 := by
  rw [← legStandardWhiteSet_tail_eq hT hL hl2,
    ncard_legStandardWhiteSet (hL.2.1.sublist (List.tail_sublist L)) (by simp; omega)]
  simp only [List.length_tail]; omega
private lemma ncard_standardTwoLegWhiteSet {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {L₁ L₂ : List V} (hL₁ : IsPendentPath T v L₁) (hL₂ : IsPendentPath T v L₂) (hne : L₁ ≠ L₂) :
    (standardTwoLegWhiteSet L₁ L₂).ncard = (L₁.length / 2 + 1) + (L₂.length / 2 + 1) := by
  have hd := hL₁.disjoint_of_ne hT hL₂ hne; have hf1 : Finite (legStandardWhiteSet L₁) :=
    Set.Finite.to_subtype (Set.Finite.subset (List.finite_toSet L₁)
      (fun _ ↦ legStandardWhiteSet_subset_mem))
  have hf2 : Finite (legStandardWhiteSet L₂) :=
    Set.Finite.to_subtype (Set.Finite.subset (List.finite_toSet L₂)
      (fun _ ↦ legStandardWhiteSet_subset_mem))
  rw [standardTwoLegWhiteSet_def, Set.ncard_union_eq
      (hd.mono (fun _ ↦ legStandardWhiteSet_subset_mem) (fun _ ↦ legStandardWhiteSet_subset_mem))
      (Set.toFinite _) (Set.toFinite _),
    ncard_legStandardWhiteSet hL₁.2.1 hL₁.1, ncard_legStandardWhiteSet hL₂.2.1 hL₂.1]
private lemma iso_starGraph_of_all_adj [Finite V] {T : SimpleGraph V} (c : V)
    (hadj : ∀ x, x ≠ c → T.Adj c x) (hleaf : ∀ x, x ≠ c → T.IsLeaf x) :
    Nonempty (T ≃g starGraph (0 : Fin ((T.neighborSet c).ncard + 1))) := by
  classical
  have : Fintype V := Fintype.ofFinite V; let N : Set V := T.neighborSet c
  let eN : N ≃ Fin N.ncard := Fintype.equivFinOfCardEq (by simp [Set.ncard_eq_toFinset_card'])
  refine ⟨Iso.symm ⟨⟨Fin.cases c fun i ↦ (eN.symm i).1,
    fun x ↦ if hx : x = c then 0 else (eN ⟨x, hadj x hx⟩).succ,
    fun i ↦ Fin.cases (by simp) (fun i ↦ by simp [T.ne_of_adj (eN.symm i).2 |>.symm]) i,
    fun x ↦ by by_cases hx : x = c <;> simp [hx]⟩, ?_⟩⟩
  intro a b; refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp
  · exact iff_of_true (eN.symm j).2 (by simp [(Fin.succ_ne_zero j).symm])
  · simp [(eN.symm i).2.symm]
  · simp only [starGraph_adj, Fin.succ_ne_zero, false_or, and_false, iff_false]
    exact fun h ↦ (T.ne_of_adj (eN.symm j).2).symm
      ((hleaf (eN.symm i).1 (T.ne_of_adj (eN.symm i).2).symm).eq_of_adj h (eN.symm i).2.symm)
private lemma iso_subdividedClaw_of_three_legs {T : SimpleGraph V} (hT : T.IsTree) {c : V}
    (L₀ L₁ L₂ : List V) (hL₀ : IsPendentPath T c L₀) (hL₁ : IsPendentPath T c L₁)
    (hL₂ : IsPendentPath T c L₂) (h01 : L₀ ≠ L₁) (h02 : L₀ ≠ L₂) (h12 : L₁ ≠ L₂)
    (hl0 : L₀.length = 2) (hl1 : L₁.length = 2) (hl2 : L₂.length = 2)
    (hcov : ∀ x, x = c ∨ x ∈ L₀ ∨ x ∈ L₁ ∨ x ∈ L₂) : Nonempty (T ≃g subdividedClaw) := by
  let f : Fin 7 → V := ![c, (L₀[0]'(by omega)), (L₁[0]'(by omega)), (L₂[0]'(by omega)),
    (L₀[1]'(by omega)), (L₁[1]'(by omega)), (L₂[1]'(by omega))]
  have hdisj : ∀ {A B : List V}, IsPendentPath T c A → IsPendentPath T c B → A ≠ B →
      ∀ (p q : ℕ) (hp : p < A.length) (hq : q < B.length), A[p] ≠ B[q] :=
    fun hA hB hne p q hp hq h ↦ Set.disjoint_left.mp (hA.disjoint_of_ne hT hB hne)
      (List.getElem_mem hp) (h ▸ List.getElem_mem hq)
  have hnod : ∀ {A : List V}, IsPendentPath T c A → ∀ (p q : ℕ) (hp : p < A.length)
      (hq : q < A.length), p ≠ q → A[p] ≠ A[q] := fun hA p q hp hq hpq h ↦
    hpq (Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hA.2.1)
      (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h))
  have hfinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> first
      | rfl
      | exact absurd hij (fun h ↦ hL₀.2.2.1 (h ▸ List.getElem_mem _))
      | exact absurd hij (fun h ↦ hL₁.2.2.1 (h ▸ List.getElem_mem _))
      | exact absurd hij (fun h ↦ hL₂.2.2.1 (h ▸ List.getElem_mem _))
      | exact absurd hij (hnod hL₀ 0 1 (by omega) (by omega) (by decide))
      | exact absurd hij (hnod hL₀ 1 0 (by omega) (by omega) (by decide))
      | exact absurd hij (hnod hL₁ 0 1 (by omega) (by omega) (by decide))
      | exact absurd hij (hnod hL₁ 1 0 (by omega) (by omega) (by decide))
      | exact absurd hij (hnod hL₂ 0 1 (by omega) (by omega) (by decide))
      | exact absurd hij (hnod hL₂ 1 0 (by omega) (by omega) (by decide))
      | exact absurd hij (hdisj hL₀ hL₁ h01 _ _ (by omega) (by omega))
      | exact absurd hij (hdisj hL₁ hL₀ h01.symm _ _ (by omega) (by omega))
      | exact absurd hij (hdisj hL₀ hL₂ h02 _ _ (by omega) (by omega))
      | exact absurd hij (hdisj hL₂ hL₀ h02.symm _ _ (by omega) (by omega))
      | exact absurd hij (hdisj hL₁ hL₂ h12 _ _ (by omega) (by omega))
      | exact absurd hij (hdisj hL₂ hL₁ h12.symm _ _ (by omega) (by omega))
  have hfsurj : Function.Surjective f := by
    intro x
    have hmem2 : ∀ {A : List V} (hA : A.length = 2), x ∈ A → x = A[0] ∨ x = A[1] := fun hA hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
    rcases hcov x with rfl | hx | hx | hx
    · exact ⟨0, rfl⟩
    · rcases hmem2 hl0 hx with rfl | rfl; exacts [⟨1, rfl⟩, ⟨4, rfl⟩]
    · rcases hmem2 hl1 hx with rfl | rfl; exacts [⟨2, rfl⟩, ⟨5, rfl⟩]
    · rcases hmem2 hl2 hx with rfl | rfl; exacts [⟨3, rfl⟩, ⟨6, rfl⟩]
  let φ : Fin 7 ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hadj_f : ∀ i : Fin 7, ∀ w, T.Adj (f i) w → ∃ j, subdividedClaw.Adj i j ∧ f j = w := by
    intro i w hw; have h1_eq : ∀ {A : List V} (hA : IsPendentPath T c A) (hl : A.length = 2),
        T.Adj (A[1]'(by omega)) w → w = A[0]'(by omega) := fun hA hl h ↦ by
      rcases hA.adj_succ_or le_rfl (by omega) h with rfl | ⟨hlt, _⟩; exacts [rfl, by omega]
    fin_cases i
    · dsimp [f] at hw
      have hnot2 : ∀ {A : List V} (hA : IsPendentPath T c A) (hl : A.length = 2),
          w = A[1]'(by omega) → False := fun hA hl h ↦ by
        have hd := hA.dist_eq hT (hl ▸ Nat.one_lt_two)
        have hd1 := dist_eq_length_of_isPath hT (isPath_cons_nil (h ▸ hw))
        simp only [Walk.length_cons, Walk.length_nil] at hd1; omega
      rcases hcov w with rfl | hx | hx | hx
      · exact absurd hw (T.loopless.irrefl w)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl; exacts [⟨1, by decide, rfl⟩, absurd rfl (hnot2 hL₀ hl0)]
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl; exacts [⟨2, by decide, rfl⟩, absurd rfl (hnot2 hL₁ hl1)]
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl; exacts [⟨3, by decide, rfl⟩, absurd rfl (hnot2 hL₂ hl2)]
    · rcases hL₀.adj_zero_or hw with rfl | ⟨_, rfl⟩
      exacts [⟨0, by decide, rfl⟩, ⟨4, by decide, rfl⟩]
    · rcases hL₁.adj_zero_or hw with rfl | ⟨_, rfl⟩
      exacts [⟨0, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
    · rcases hL₂.adj_zero_or hw with rfl | ⟨_, rfl⟩
      exacts [⟨0, by decide, rfl⟩, ⟨6, by decide, rfl⟩]
    · exact ⟨1, by decide, (h1_eq hL₀ hl0 hw).symm⟩
    · exact ⟨2, by decide, (h1_eq hL₁ hl1 hw).symm⟩
    · exact ⟨3, by decide, (h1_eq hL₂ hl2 hw).symm⟩
  refine ⟨⟨φ.symm, ?_⟩⟩
  suffices hadj : ∀ i j : Fin 7, subdividedClaw.Adj i j ↔ T.Adj (φ i) (φ j) by
    intro x y; simpa using hadj (φ.symm x) (φ.symm y)
  intro i j; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | (dsimp [φ, f]; exact hL₀.2.2.2.1) | (dsimp [φ, f]; exact hL₀.2.2.2.1.symm)
      | (dsimp [φ, f]; exact hL₁.2.2.2.1) | (dsimp [φ, f]; exact hL₁.2.2.2.1.symm)
      | (dsimp [φ, f]; exact hL₂.2.2.2.1) | (dsimp [φ, f]; exact hL₂.2.2.2.1.symm)
      | (dsimp [φ, f]; exact hL₀.2.2.2.2.1 0 (by omega))
      | (dsimp [φ, f]; exact (hL₀.2.2.2.2.1 0 (by omega)).symm)
      | (dsimp [φ, f]; exact hL₁.2.2.2.2.1 0 (by omega))
      | (dsimp [φ, f]; exact (hL₁.2.2.2.2.1 0 (by omega)).symm)
      | (dsimp [φ, f]; exact hL₂.2.2.2.2.1 0 (by omega))
      | (dsimp [φ, f]; exact (hL₂.2.2.2.2.1 0 (by omega)).symm)
  · obtain ⟨j', hsc, hfj'⟩ := hadj_f i (f j) h; exact hfinj hfj' ▸ hsc

/-- **Lemma 3.6 (`lem:genstar_wellfailed`)**: A finite generalized star `T` is well-failed if and
only if it is isomorphic to a star $K_{1,n}$ ($n \ge 3$) or to $\mathrm{star}_{2,2,2}$. -/
theorem IsGeneralizedStar.isWellFailed_iff [Finite V] {T : SimpleGraph V}
    (hT : IsGeneralizedStar T) :
      IsWellFailed T ↔
      (∃ n ≥ 3, Nonempty (T ≃g starGraph (0 : Fin (n + 1)))) ∨ Nonempty (T ≃g subdividedClaw) := by
  classical
  have : Fintype V := Fintype.ofFinite V; refine ⟨fun hWF ↦ ?_, ?_⟩
  · obtain ⟨hTree, c, hc_hd, hc_uniq⟩ := hT
    let N : Set V := T.neighborSet c
    have hN3 : 3 ≤ N.ncard := (isHighDegree_iff_three_le_ncard_neighborSet T c).mp hc_hd
    have hcardN3 : 3 ≤ Fintype.card N := by
      simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hN3
    have hleg_ex : ∀ u : N, ∃ L, IsPendentPath T c L ∧ ∃ (hL : 0 < L.length), L[0] = u.1 := fun u ↦
      exists_isPendentPath_of_no_highDegree hTree u.2 fun z ⟨p, hp, hu⟩ hhz ↦ by
        have hzc : z = c := hc_uniq z hhz; subst hzc; cases p with
        | nil => simp at hu; exact T.ne_of_adj u.2 hu.symm
        | @cons _ _ _ hzb q => exact (Walk.cons_isPath_iff hzb q |>.mp hp).2 q.end_mem_support
    choose L hL hlen h0 using hleg_ex
    have hL_ne : ∀ {u w : N}, u ≠ w → L u ≠ L w := fun {u w} huw heq ↦ huw (Subtype.ext
      ((h0 u).symm.trans (by simp [heq, h0 w])))
    have hmem_leg : ∀ x, x ≠ c → ∃ u : N, x ∈ L u := by
      intro x hxc; obtain ⟨w, hcw, q, hq, hc_not⟩ := exists_first_step_of_ne hTree hxc
      let u : N := ⟨w, hcw⟩; obtain ⟨q', hq', hc_not'⟩ :
          ∃ q' : T.Walk ((L u)[0]'(hlen u)) x, q'.IsPath ∧ c ∉ q'.support := by
        rw [h0 u]; exact ⟨q, hq, hc_not⟩
      exact ⟨u, mem_isPendentPath_of_walk (hL u) (hlen u) q' hq' hc_not' (by omega)⟩
    by_cases hall1 : ∀ u : N, (L u).length = 1
    · left; refine ⟨N.ncard, hN3, iso_starGraph_of_all_adj c (fun x hxc ↦ ?_) (fun x hxc ↦ ?_)⟩
      · obtain ⟨u, hxu⟩ := hmem_leg x hxc; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
        have hi0 : i = 0 := by have := hall1 u; omega
        subst hi0; rw [h0 u]; exact u.2
      · obtain ⟨u, hxu⟩ := hmem_leg x hxc; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
        have hi0 : i = 0 := by have := hall1 u; omega
        have hidx : (L u).length - 1 = i := by have := hall1 u; omega
        exact hidx ▸ (hL u).isLeaf_last
    · right; push Not at hall1; obtain ⟨u₁, hu₁_ne1⟩ := hall1
      have hu₁_ge2 : 2 ≤ (L u₁).length := by have := hlen u₁; omega
      have hall2 : ∀ u : N, 2 ≤ (L u).length := by
        intro u; by_contra hlt2; have hlen1 : (L u).length = 1 := by have := hlen u; omega
        have hu_ne_u₁ : u ≠ u₁ := fun h ↦ by subst h; omega
        have hcard3' : 3 ≤ (Finset.univ : Finset N).card := by rw [Finset.card_univ]; exact hcardN3
        obtain ⟨u₃, hu₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by have := Finset.card_insert_le u {u₁}
              simp [Finset.card_univ] at hcard3' this ⊢; omega :
            ({u, u₁} : Finset N).card < Fintype.card N)
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
          not_or] at hu₃_not
        have hwf_eq := (isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF)
          (standardTwoLegWhiteSet (L u) (L u₃)) (standardTwoLegWhiteSet (L u₁) (L u₃))
          (isMinimalFort_standardTwoLegWhiteSet hTree (hL u) (hL u₃) (hL_ne (Ne.symm hu₃_not.1)))
          (isMinimalFort_standardTwoLegWhiteSet hTree (hL u₁) (hL u₃) (hL_ne (Ne.symm hu₃_not.2)))
        rw [ncard_standardTwoLegWhiteSet hTree (hL u) (hL u₃) (hL_ne (Ne.symm hu₃_not.1)),
          ncard_standardTwoLegWhiteSet hTree (hL u₁) (hL u₃) (hL_ne (Ne.symm hu₃_not.2)),
          hlen1] at hwf_eq; omega
      have hnoleaf : ∀ w, T.Adj c w → ¬ T.IsLeaf w := fun w hcw hlw ↦ by
        let u : N := ⟨w, hcw⟩; have hl2 := hall2 u
        have hc_ne_1 : c ≠ (L u)[1] := fun h ↦ (hL u).2.2.1 (h ▸ List.getElem_mem hl2)
        exact hc_ne_1 (hlw.eq_of_adj hcw.symm (by simpa [h0 u] using (hL u).2.2.2.2.1 0 hl2))
      have hadj_mf := IsGeneralizedStar.isMinimalFort_adjustedGenStarWhiteSet
        ⟨hTree, c, hc_hd, hc_uniq⟩ hc_hd hnoleaf
      have hpart_adj : adjustedGenStarWhiteSet T c =
          insert c (⋃ u : N, {x | x ∈ L u} ∩ adjustedGenStarWhiteSet T c) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · by_cases hxc : x = c
          · exact Or.inl hxc
          · obtain ⟨u, hxu⟩ := hmem_leg x hxc; exact Or.inr ⟨u, hxu, hx⟩
        · rintro (rfl | ⟨_, _, hx⟩)
          · exact Or.inl (by simp)
          · exact hx
      have hadj_ncard : (adjustedGenStarWhiteSet T c).ncard =
          1 + ∑ u : N, ((L u).length + 1) / 2 := by
        rw [hpart_adj, Set.ncard_insert_of_notMem (by
            simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, not_exists, not_and]
            exact fun u hcu _ ↦ (hL u).2.2.1 hcu), add_comm]
        congr 1; have hcoe : (⋃ u : N, {x | x ∈ L u} ∩ adjustedGenStarWhiteSet T c) =
            ((Finset.univ : Finset N).biUnion fun u ↦
              ({x | x ∈ L u} ∩ adjustedGenStarWhiteSet T c).toFinset : Finset V) := by ext x; simp
        rw [hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
          exact adjustedGenStarWhiteSet_inter_leg_ncard hTree (hL u) (hall2 u)
        · exact fun u _ w _ huw ↦ Set.disjoint_toFinset.mpr
            (((hL u).disjoint_of_ne hTree (hL w) (hL_ne huw)).mono
              Set.inter_subset_left Set.inter_subset_left)
      have hstd_eq : ∀ {u w : N}, u ≠ w → 1 + ∑ z : N, ((L z).length + 1) / 2 =
            ((L u).length / 2 + 1) + ((L w).length / 2 + 1) := by
        intro u w huw; have hwf_eq := (isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF)
          (adjustedGenStarWhiteSet T c) (standardTwoLegWhiteSet (L u) (L w)) hadj_mf
          (isMinimalFort_standardTwoLegWhiteSet hTree (hL u) (hL w) (hL_ne huw))
        rw [hadj_ncard, ncard_standardTwoLegWhiteSet hTree (hL u) (hL w) (hL_ne huw)] at hwf_eq
        exact hwf_eq
      have hcardN_eq3 : Fintype.card N = 3 := by
        by_contra hne3; have hcard4 : 4 ≤ (Finset.univ : Finset N).card := by
          rw [Finset.card_univ]; omega
        obtain ⟨u₂, hu₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by simp [Finset.card_univ] at hcard4 ⊢; omega : ({u₁} : Finset N).card < Fintype.card N)
        simp only [Finset.mem_univ, Finset.mem_singleton, true_and] at hu₂
        have hrem : 2 ≤ (Finset.univ \ ({u₁, u₂} : Finset N)).card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u₁, u₂} : Finset N))
          have hpair : ({u₁, u₂} : Finset N).card ≤ 2 := Finset.card_insert_le u₁ {u₂}
          rw [Finset.card_univ] at this; omega
        have hgt1 : 1 < (Finset.univ \ ({u₁, u₂} : Finset N)).card := by omega
        obtain ⟨u₃, hu₃, u₄, hu₄, hu₃₄⟩ := Finset.one_lt_card.mp hgt1
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hu₃ hu₄
        have hsum_ge : ∑ z ∈ ({u₁, u₂, u₃, u₄} : Finset N), ((L z).length + 1) / 2 ≤
            ∑ z : N, ((L z).length + 1) / 2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_insert (by simp [Ne.symm hu₂, Ne.symm hu₃.1, Ne.symm hu₄.1]),
          Finset.sum_insert (by simp [Ne.symm hu₃.2, Ne.symm hu₄.2]),
          Finset.sum_insert (by simp [hu₃₄]), Finset.sum_singleton] at hsum_ge
        have h1 := hstd_eq (Ne.symm hu₂); have h3 := hall2 u₃; have h4 := hall2 u₄; omega
      let eN : N ≃ Fin 3 := Fintype.equivFinOfCardEq hcardN_eq3
      let u₀ := eN.symm 0; let u₁' := eN.symm 1; let u₂' := eN.symm 2
      have h01 : u₀ ≠ u₁' := eN.symm.injective.ne (by decide)
      have h02 : u₀ ≠ u₂' := eN.symm.injective.ne (by decide)
      have h12 : u₁' ≠ u₂' := eN.symm.injective.ne (by decide)
      have huniv3 : (Finset.univ : Finset N) = {u₀, u₁', u₂'} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hz := eN.symm_apply_apply z
        generalize hk : eN z = k at hz; fin_cases k <;> simp [u₀, u₁', u₂', ← hz]
      have hsum3 : ∑ z : N, ((L z).length + 1) / 2 =
          ((L u₀).length + 1) / 2 + ((L u₁').length + 1) / 2 + ((L u₂').length + 1) / 2 := by
        rw [huniv3, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]; omega
      have heq01 := hstd_eq h01; have heq02 := hstd_eq h02; have heq12 := hstd_eq h12
      rw [hsum3] at heq01 heq02 heq12
      have hl0_ge := hall2 u₀; have hl1_ge := hall2 u₁'; have hl2_ge := hall2 u₂'
      exact iso_subdividedClaw_of_three_legs hTree (L u₀) (L u₁') (L u₂')
        (hL u₀) (hL u₁') (hL u₂') (hL_ne h01) (hL_ne h02) (hL_ne h12)
        (by omega) (by omega) (by omega) fun x ↦ by
          by_cases hxc : x = c
          · exact Or.inl hxc
          · obtain ⟨u, hxu⟩ := hmem_leg x hxc
            have hu_mem : u ∈ ({u₀, u₁', u₂'} : Finset N) := huniv3 ▸ Finset.mem_univ u
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
            rcases hu_mem with rfl | rfl | rfl
            exacts [Or.inr (Or.inl hxu), Or.inr (Or.inr (Or.inl hxu)), Or.inr (Or.inr (Or.inr hxu))]
  · rintro (⟨n, hn, ⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact (isWellFailed_iff_of_iso e).mpr (starGraph_isLeafy hn).isWellFailed
    · exact (isWellFailed_iff_of_iso e).mpr isWellFailed_subdividedClaw


/-! ### 3. Pendent Generalized Stars and Double Generalized Stars -/

section PendentAndDoubleStars

variable {V W : Type*}

/-- A subset `R : Set V` induces a **pendent generalized star** in `G` with center `v` if `v` is
the unique high-degree vertex of `G` in `R`, `R` is `v` together with `k ≥ 2` disjoint pendent
paths (legs) from `v`, and `Set.univ \ R` is nonempty, connected in `G - v`, has no edges to the
legs of `R`, and is not itself a pendent path of `v`. -/
def IsPendentGenStar (G : SimpleGraph V) (R : Set V) : Prop :=
  ∃ (v : V) (k : ℕ) (L : Fin k → List V),
    2 ≤ k ∧ IsHighDegree G v ∧ Function.Injective L ∧ (∀ i, IsPendentPath G v (L i)) ∧
    R = insert v (⋃ i, {x | x ∈ L i}) ∧ (Set.univ \ R).Nonempty ∧
    (∀ a ∈ Set.univ \ R, ∀ b ∈ Set.univ \ R, ∃ p : G.Walk a b, v ∉ p.support) ∧
    (∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ G.Adj x y) ∧
    ¬ ∃ L' : List V, IsPendentPath G v L' ∧ {x | x ∈ L'} = Set.univ \ R

lemma isPendentGenStar_def (G : SimpleGraph V) (R : Set V) :
    IsPendentGenStar G R =
      (∃ (v : V) (k : ℕ) (L : Fin k → List V),
        2 ≤ k ∧ IsHighDegree G v ∧ Function.Injective L ∧ (∀ i, IsPendentPath G v (L i)) ∧
        R = insert v (⋃ i, {x | x ∈ L i}) ∧ (Set.univ \ R).Nonempty ∧
        (∀ a ∈ Set.univ \ R, ∀ b ∈ Set.univ \ R, ∃ p : G.Walk a b, v ∉ p.support) ∧
        (∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ G.Adj x y) ∧
        ¬ ∃ L' : List V, IsPendentPath G v L' ∧ {x | x ∈ L'} = Set.univ \ R) := rfl

example : ¬ IsPendentGenStar (starGraph (0 : Fin 4)) ({0, 1, 2} : Set (Fin 4)) := by
  rintro ⟨v, _, _, _, hv_hd, _, _, _, _, _, _, hnot⟩
  have hv0 : v = 0 := by
    by_contra hne
    have hleaf : (starGraph (0 : Fin 4)).IsLeaf v :=
      ⟨0, starGraph_adj.mpr ⟨hne, Or.inr rfl⟩,
        fun _ hz ↦ (starGraph_adj.mp hz).2.resolve_left hne⟩
    exact hv_hd.not_isLeaf hleaf
  subst hv0
  refine hnot ⟨[3], ⟨by decide, List.nodup_singleton 3, by decide, by simp,
    fun _ hi ↦ by simp at hi, fun w hw ↦ Or.inl ?_,
    fun _ _ hi ↦ by simp at hi; omega⟩, ?_⟩
  · simp only [List.getElem_cons_zero, starGraph_adj] at hw
    exact hw.2.resolve_left (by decide)
  · ext x; fin_cases x <;> simp
private lemma liftWalk_induce {G : SimpleGraph V} {U : Set V} :
    ∀ {x y : V} (q : G.Walk x y), (∀ z ∈ q.support, z ∈ U) →
      ∃ (hx : x ∈ U) (hy : y ∈ U), Nonempty ((G.induce U).Walk ⟨x, hx⟩ ⟨y, hy⟩)
  | x, _, .nil, h => ⟨h x (by simp), h x (by simp), ⟨.nil⟩⟩
  | x, _, .cons hadj q, h => by
    obtain ⟨hy, hz, ⟨qU⟩⟩ := liftWalk_induce q fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    exact ⟨h x (by simp), hz,
      ⟨.cons (show (G.induce U).Adj ⟨x, h x (by simp)⟩ ⟨_, hy⟩ from hadj) qU⟩⟩
private lemma walk_first_last_adj {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hne : x ≠ y) :
    (∃ a, G.Adj x a ∧ a ∈ p.support) ∧ (∃ b, G.Adj y b ∧ b ∈ p.support) := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons _ v z huv q ih =>
    refine ⟨⟨v, huv, List.mem_cons_of_mem _ q.start_mem_support⟩, ?_⟩; by_cases hvz : v = z
    · subst hvz; exact ⟨_, huv.symm, List.mem_cons_self⟩
    · obtain ⟨_, ⟨b, hzb, hb⟩⟩ := ih hvz; exact ⟨b, hzb, List.mem_cons_of_mem _ hb⟩

/-- **Lemma 3.7 (`lem:twopgs`)**: Every finite tree with at least two high-degree vertices has at
least two distinct pendent generalized stars. -/
theorem IsTree.exists_two_isPendentGenStar [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (h2 : ∃ u v, u ≠ v ∧ IsHighDegree T u ∧ IsHighDegree T v) :
    ∃ R₁ R₂ : Set V, R₁ ≠ R₂ ∧ IsPendentGenStar T R₁ ∧ IsPendentGenStar T R₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V; obtain ⟨u₀, v₀, huv₀, hu₀, hv₀⟩ := h2
  let U : Set V := {x : V | ∃ z, IsHighDegree T z ∧ ∃ p : T.Walk u₀ z, p.IsPath ∧ x ∈ p.support}
  have hr_mem : ∀ z, IsHighDegree T z → z ∈ U := fun z hz ↦ by
    obtain ⟨p, hp⟩ := (hT.existsUnique_path u₀ z).exists; exact ⟨z, hz, p, hp, p.end_mem_support⟩
  have hconv : ∀ a b, a ∈ U → b ∈ U → ∀ q : T.Walk a b, q.IsPath → ∀ x ∈ q.support, x ∈ U := by
    rintro a b ⟨z₁, hz₁, p₁, hp₁, ha⟩ ⟨z₂, hz₂, p₂, hp₂, hb⟩ q hq x hx
    let w := ((p₁.takeUntil a ha).reverse.append (p₂.takeUntil b hb)).toPath
    rw [(hT.existsUnique_path a b).unique hq w.2] at hx
    have hx' := Walk.support_toPath_subset_support _ hx
    rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hx'
    rcases hx' with hx1 | hx2
    · exact ⟨z₁, hz₁, p₁, hp₁, Walk.support_takeUntil_subset_support p₁ ha hx1⟩
    · exact ⟨z₂, hz₂, p₂, hp₂,
        Walk.support_takeUntil_subset_support p₂ hb (List.mem_of_mem_tail hx2)⟩
  have hneU : Nonempty U := ⟨⟨u₀, hr_mem u₀ hu₀⟩⟩; have hTreeU : (T.induce U).IsTree := by
    refine ⟨⟨fun a b ↦ ?_⟩, fun {a} c hc ↦ hT.isAcyclic
      (c.map (Embedding.induce (G := T) U).toHom) (hc.map (Embedding.induce (G := T) U).injective)⟩
    obtain ⟨q, hq⟩ := (hT.existsUnique_path a.1 b.1).exists
    obtain ⟨_, _, ⟨qU⟩⟩ := liftWalk_induce q (hconv a.1 b.1 a.2 b.2 q hq); exact ⟨qU⟩
  have hntU : Nontrivial U := ⟨⟨u₀, hr_mem u₀ hu₀⟩, ⟨v₀, hr_mem v₀ hv₀⟩, Subtype.coe_ne_coe.mp huv₀⟩
  obtain ⟨u', v', huv', hu'_deg, hv'_deg⟩ := hTreeU.exists_ne_and_degree_eq_one
  have hdeg_leaf : ∀ x : U, (T.induce U).degree x = 1 → (T.induce U).IsLeaf x := by
    intro x hdeg; obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdeg
    exact ⟨y, by dsimp; rw [← mem_neighborFinset (T.induce U) x y, hy]
                 exact Finset.mem_singleton_self y,
      fun z hz ↦ Finset.mem_singleton.mp (hy ▸ (mem_neighborFinset _ _ _).mpr hz)⟩
  have hpgs_of_leaf : ∀ w' : U, (T.induce U).IsLeaf w' →
      ∃ R : Set V, IsPendentGenStar T R ∧ w'.1 ∈ R ∧ ∀ y ∈ U, y ∈ R → y = w'.1 := by
    intro w' hw'_leaf; have hw'_hd : IsHighDegree T w'.1 := by
      by_cases hwr : w'.1 = u₀
      · exact hwr ▸ hu₀
      obtain ⟨z, hz, p, hp, hw'p⟩ := w'.2
      by_cases hwz : w'.1 = z
      · exact hwz ▸ hz
      obtain ⟨a, ha_adj, ha_supp⟩ := (walk_first_last_adj (p.takeUntil w'.1 hw'p) (Ne.symm hwr)).2
      obtain ⟨b, hb_adj, hb_supp⟩ := (walk_first_last_adj (p.dropUntil w'.1 hw'p) hwz).1
      have hab : a ≠ b := by
        intro heq; subst heq
        have hnod := hp.support_nodup; rw [← Walk.take_spec p hw'p, Walk.support_append] at hnod
        have hb_tail : a ∈ (p.dropUntil w'.1 hw'p).support.tail := by
          generalize p.dropUntil w'.1 hw'p = qd at hb_adj hb_supp; cases qd with
          | nil =>
            simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hb_supp
            exact absurd (hb_supp ▸ hb_adj) (T.loopless.irrefl w'.1)
          | @cons _ c _ hadj q₂ =>
            rw [Walk.support_cons, List.mem_cons] at hb_supp; rw [Walk.support_cons, List.tail_cons]
            exact hb_supp.resolve_left (T.ne_of_adj hb_adj).symm
        exact (List.nodup_append.mp hnod).2.2 a ha_supp a hb_tail rfl
      have haU : a ∈ U := ⟨z, hz, p, hp, Walk.support_takeUntil_subset_support p hw'p ha_supp⟩
      have hbU : b ∈ U := ⟨z, hz, p, hp, Walk.support_dropUntil_subset_support p hw'p hb_supp⟩
      have haU' : (T.induce U).Adj w' ⟨a, haU⟩ := ha_adj
      have hbU' : (T.induce U).Adj w' ⟨b, hbU⟩ := hb_adj
      exact absurd (Subtype.ext_iff.mp (hw'_leaf.eq_of_adj haU' hbU')) hab
    obtain ⟨w₀', hw'w₀, huniq_w'⟩ := hw'_leaf; let S : Set V := T.neighborSet w'.1 \ {w₀'.1}
    have hN3 := (isHighDegree_iff_three_le_ncard_neighborSet T w'.1).mp hw'_hd
    have hS_ncard : 2 ≤ S.ncard := by
      have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr (show w₀'.1 ∈ T.neighborSet w'.1
        from hw'w₀)) (Set.toFinite _)
      rw [Set.ncard_singleton] at hs; dsimp only [S]; omega
    let eS : Fin S.ncard ≃ S :=
      (Fintype.equivFinOfCardEq ((Set.toFinset_card S).symm.trans
        (Set.ncard_eq_toFinset_card' S).symm)).symm
    have hS_notU : ∀ i : Fin S.ncard, (eS i).1 ∉ U := fun i hiU ↦
      (eS i).2.2 (Subtype.ext_iff.mp (huniq_w' ⟨(eS i).1, hiU⟩ (eS i).2.1))
    choose L hL h0 hdisjU using fun i : Fin S.ncard ↦
      exists_isPendentPath_of_convex_hull hT hconv hr_mem w'.2 (eS i).2.1 (hS_notU i)
    let R : Set V := insert w'.1 (⋃ i, {x | x ∈ L i})
    have hLinj : Function.Injective L := fun i j hij ↦ eS.injective (Subtype.ext
      ((h0 i).2.symm.trans (by simp [hij, (h0 j).2])))
    have hw₀_notR : w₀'.1 ∉ R := by
      rintro (heq | hmem)
      · exact T.ne_of_adj hw'w₀ heq.symm
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hi⟩ := hmem; exact Set.disjoint_left.mp (hdisjU i) hi w₀'.2
    have hU_R : ∀ y ∈ U, y ∈ R → y = w'.1 := by
      rintro y hyU (rfl | hmem)
      · rfl
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hi⟩ := hmem; exact absurd hyU (Set.disjoint_left.mp (hdisjU i) hi)
    refine ⟨R, ⟨w'.1, S.ncard, L, hS_ncard, hw'_hd, hLinj, hL, rfl,
      ⟨w₀'.1, Set.mem_univ _, hw₀_notR⟩,
      fun a ha b hb ↦ ?_, fun i x hxL y hyR hadj ↦ ?_, ?_⟩, Or.inl rfl, hU_R⟩
    · have hpath_w₀ : ∀ x ∈ Set.univ \ R, ∃ q : T.Walk w₀'.1 x, w'.1 ∉ q.support := by
        intro x hxR; obtain ⟨p, hp⟩ := (hT.existsUnique_path w'.1 x).exists; cases p with
        | nil => exact absurd (Or.inl rfl) hxR.2
        | @cons _ u _ hwu q =>
          rw [Walk.cons_isPath_iff] at hp; by_cases huw₀ : u = w₀'.1
          · subst huw₀
            exact ⟨q, hp.2⟩
          · let idx := eS.symm ⟨u, hwu, huw₀⟩
            have hidx_eq : (L idx)[0]'(h0 idx).1 = u := by
              rw [(h0 idx).2]; exact congrArg Subtype.val (eS.apply_symm_apply ⟨u, hwu, huw₀⟩)
            obtain ⟨q', hq', hw'_not'⟩ :
                ∃ q' : T.Walk ((L idx)[0]'(h0 idx).1) x, q'.IsPath ∧ w'.1 ∉ q'.support := by
              rw [hidx_eq]; exact ⟨q, hp.1, hp.2⟩
            exact absurd (Or.inr (Set.mem_iUnion.mpr ⟨idx,
              mem_isPendentPath_of_walk (hL idx) (h0 idx).1 q' hq' hw'_not' (by omega)⟩)) hxR.2
      obtain ⟨qa, hqa⟩ := hpath_w₀ a ha; obtain ⟨qb, hqb⟩ := hpath_w₀ b hb
      refine ⟨qa.reverse.append qb, fun hmem ↦ ?_⟩
      rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hmem
      exact hmem.elim hqa fun h ↦ hqb (List.mem_of_mem_tail h)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
      cases k with
      | zero =>
        rcases (hL i).adj_zero_or hadj with rfl | ⟨h1, rfl⟩
        exacts [hyR.2 (Or.inl rfl), hyR.2 (Or.inr (Set.mem_iUnion.mpr ⟨i, List.getElem_mem h1⟩))]
      | succ m =>
        rcases (hL i).adj_succ_or (by omega) hk hadj with rfl | ⟨hn, rfl⟩
        exacts [hyR.2 (Or.inr (Set.mem_iUnion.mpr ⟨i, List.getElem_mem (by omega)⟩)),
          hyR.2 (Or.inr (Set.mem_iUnion.mpr ⟨i, List.getElem_mem hn⟩))]
    · rintro ⟨L', hL', hL'eq⟩
      obtain ⟨z, hz_hd, hzw'⟩ : ∃ z, IsHighDegree T z ∧ z ≠ w'.1 := by
        by_cases h : u₀ = w'.1
        · exact ⟨v₀, hv₀, fun hv ↦ huv₀ (h.trans hv.symm)⟩
        · exact ⟨u₀, hu₀, h⟩
      have hz_mem : z ∈ Set.univ \ R :=
        ⟨Set.mem_univ z, fun hzR ↦ hzw' (hU_R z (hr_mem z hz_hd) hzR)⟩
      rw [← hL'eq] at hz_mem
      exact hL'.not_isHighDegree_of_mem hz_mem hz_hd
  obtain ⟨R₁, hR₁, hu'_in, hu'_uniq⟩ := hpgs_of_leaf u' (hdeg_leaf u' hu'_deg)
  obtain ⟨R₂, hR₂, hv'_in, hv'_uniq⟩ := hpgs_of_leaf v' (hdeg_leaf v' hv'_deg)
  exact ⟨R₁, R₂, fun heq ↦ huv' (Subtype.ext (hu'_uniq v'.1 v'.2 (heq ▸ hv'_in)).symm), hR₁, hR₂⟩

/-- A graph `G` is a **double generalized star** if it is a tree with precisely two high-degree
vertices, and they are adjacent. -/
def IsDoubleGenStar (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∃ u v, u ≠ v ∧ IsHighDegree G u ∧ IsHighDegree G v ∧ G.Adj u v ∧
    ∀ w, IsHighDegree G w → w = u ∨ w = v

lemma isDoubleGenStar_def (G : SimpleGraph V) :
    IsDoubleGenStar G =
      (G.IsTree ∧ ∃ u v, u ≠ v ∧ IsHighDegree G u ∧ IsHighDegree G v ∧ G.Adj u v ∧
        ∀ w, IsHighDegree G w → w = u ∨ w = v) := rfl

@[simp, grind =] lemma isDoubleGenStar_iff (G : SimpleGraph V) :
    IsDoubleGenStar G ↔ G.IsTree ∧ ∃ u v, u ≠ v ∧ IsHighDegree G u ∧ IsHighDegree G v ∧ G.Adj u v ∧
      ∀ w, IsHighDegree G w → w = u ∨ w = v := Iff.rfl

/-- Graph isomorphisms preserve the `IsDoubleGenStar` property. -/
theorem isDoubleGenStar_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsDoubleGenStar G ↔ IsDoubleGenStar H := by
  refine and_congr e.isTree_iff ⟨fun ⟨u, v, huv, hu, hv, hadj, huniq⟩ ↦
      ⟨e u, e v, e.injective.ne huv, (isHighDegree_iff_of_iso e u).mp hu,
        (isHighDegree_iff_of_iso e v).mp hv, e.map_adj_iff.mpr hadj, fun w hw ↦ ?_⟩,
    fun ⟨u, v, huv, hu, hv, hadj, huniq⟩ ↦
      ⟨e.symm u, e.symm v, e.symm.injective.ne huv,
        (isHighDegree_iff_of_iso e (e.symm u)).mpr (by simpa using hu),
        (isHighDegree_iff_of_iso e (e.symm v)).mpr (by simpa using hv),
        by simpa using e.symm.map_adj_iff.mpr hadj, fun w hw ↦ ?_⟩⟩
  · rcases huniq (e.symm w) ((isHighDegree_iff_of_iso e (e.symm w)).mpr (by simpa using hw)) with
      h | h <;> simp [← h]
  · rcases huniq (e w) ((isHighDegree_iff_of_iso e w).mp hw) with h | h <;> simp [← h]

/-- The white set of the combined adjusted pgs colorings of a double generalized star `T` with
adjacent high-degree centers `u` and `v`: both centers together with all vertices at even minimum
distance from `{u, v}` and all leaves. -/
def doubleAdjustedWhiteSet (T : SimpleGraph V) (u v : V) : Set V :=
  {x : V | Even (min (T.dist u x) (T.dist v x)) ∨ T.IsLeaf x}

lemma doubleAdjustedWhiteSet_def (T : SimpleGraph V) (u v : V) :
    doubleAdjustedWhiteSet T u v =
      {x : V | Even (min (T.dist u x) (T.dist v x)) ∨ T.IsLeaf x} := rfl
private lemma tree_adj_dist_split {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) (x : V) :
      T.dist v x = T.dist u x + 1 ∨ T.dist u x = T.dist v x + 1 := by
  classical
  obtain ⟨p, hp⟩ := (hT.existsUnique_path u x).exists; by_cases hv : v ∈ p.support
  · have htake : p.takeUntil v hv = Walk.cons hadj Walk.nil :=
      (hT.existsUnique_path u v).unique (hp.takeUntil hv) (isPath_cons_nil hadj)
    have hp_cons : Walk.cons hadj (p.dropUntil v hv) = p := by
      have := Walk.take_spec p hv; rw [htake] at this; exact this
    have hq_path : (p.dropUntil v hv).IsPath := by
      have hp' := hp; rw [← hp_cons, Walk.cons_isPath_iff] at hp'; exact hp'.1
    have hlen_eq : p.length = (p.dropUntil v hv).length + 1 := by
      conv_lhs => rw [← hp_cons]; rw [Walk.length_cons]
    right; rw [dist_eq_length_of_isPath hT hp, dist_eq_length_of_isPath hT hq_path, hlen_eq]
  · left
    rw [dist_eq_length_of_isPath hT (p := Walk.cons hadj.symm p) (hp.cons hv),
      dist_eq_length_of_isPath hT hp, Walk.length_cons]
private lemma doubleGenStar_leg_of_adj [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hadj : T.Adj a b) (hb : IsHighDegree T b)
    (hunq : ∀ z, IsHighDegree T z → z = a ∨ z = b) {w : V} (haw : T.Adj a w) (hwb : w ≠ b) :
    ∃ L, IsPendentPath T a L ∧ (∃ (hL : 0 < L.length), L[0] = w) ∧
      ∀ x ∈ L, T.dist b x = T.dist a x + 1 := by
  have hno : ∀ z, (∃ p : T.Walk a z, p.IsPath ∧ w ∈ p.support) → ¬ IsHighDegree T z := by
    rintro z ⟨p, hp, hw⟩ hhz; rcases hunq z hhz with rfl | rfl
    · cases p with
      | nil => simp at hw; exact T.ne_of_adj haw hw.symm
      | @cons _ _ _ hzb q => exact (Walk.cons_isPath_iff hzb q |>.mp hp).2 q.end_mem_support
    · have htake : p = Walk.cons hadj Walk.nil :=
        (hT.existsUnique_path a z).unique hp (isPath_cons_nil hadj)
      subst htake; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      exact hw.elim (fun h ↦ T.ne_of_adj haw h.symm) hwb
  obtain ⟨L, hL, hlen, h0⟩ := exists_isPendentPath_of_no_highDegree hT haw hno
  refine ⟨L, hL, ⟨hlen, h0⟩, fun x hxL ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL; obtain ⟨p, hp, _, hsupp⟩ := hL.exists_isPath k hk
  have hb_not : b ∉ p.support := fun hbm ↦ by
    rcases hsupp b hbm with rfl | ⟨j, hj, rfl⟩
    · exact T.ne_of_adj hadj rfl
    · exact (hL.not_isHighDegree_of_mem (List.getElem_mem (by omega))) hb
  rw [dist_eq_length_of_isPath hT (p := Walk.cons hadj.symm p) (hp.cons hb_not),
    dist_eq_length_of_isPath hT hp, Walk.length_cons]
private lemma doubleGenStar_mem_leg_of_side [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hadj : T.Adj a b) (hb : IsHighDegree T b)
    (hunq : ∀ z, IsHighDegree T z → z = a ∨ z = b) {x : V} (hxa : x ≠ a)
    (hside : T.dist b x = T.dist a x + 1) :
      ∃ (w : V), T.Adj a w ∧ w ≠ b ∧ ∃ (L : List V),
      IsPendentPath T a L ∧ (∃ (hL : 0 < L.length), L[0] = w) ∧ x ∈ L ∧
      ∀ y ∈ L, T.dist b y = T.dist a y + 1 := by
  obtain ⟨w, haw, q, hq, ha_not⟩ := exists_first_step_of_ne hT hxa; have hwb : w ≠ b := by
    rintro rfl; have h1 := dist_eq_length_of_isPath hT (p := Walk.cons hadj q) (hq.cons ha_not)
    have h2 := dist_eq_length_of_isPath hT hq; simp only [Walk.length_cons] at h1; omega
  obtain ⟨L, hL, ⟨hlen, h0⟩, hsL⟩ := doubleGenStar_leg_of_adj hT hadj hb hunq haw hwb
  obtain ⟨q', hq', ha_not'⟩ : ∃ q' : T.Walk (L[0]'hlen) x, q'.IsPath ∧ a ∉ q'.support := by
    rw [h0]; exact ⟨q, hq, ha_not⟩
  exact ⟨w, haw, hwb, L, hL, ⟨hlen, h0⟩,
    mem_isPendentPath_of_walk hL hlen q' hq' ha_not' (by omega), hsL⟩
private lemma doubleAdjustedWhiteSet_inter_leg_eq {T : SimpleGraph V} {u v a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) {L : List V}
    (hside : ∀ x ∈ L, T.dist b x = T.dist a x + 1) :
    {x | x ∈ L} ∩ doubleAdjustedWhiteSet T u v = {x | x ∈ L} ∩ adjustedGenStarWhiteSet T a := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, doubleAdjustedWhiteSet_def,
    adjustedGenStarWhiteSet_def]
  refine and_congr_right fun hxL ↦ ?_; have hd := hside x hxL
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : min (T.dist a x) (T.dist b x) = T.dist a x := by omega
    rw [this]
  · have : min (T.dist b x) (T.dist a x) = T.dist a x := by omega
    rw [this]

/-- **Lemma 3.8 (`lem:adjustedpgsdouble`)**: If `T` is a finite double generalized star with no
legs of length one, the white vertices of the adjusted pgs colorings of both pendent generalized
stars together form a minimal fort of `T`. -/
theorem IsDoubleGenStar.isMinimalFort_doubleAdjustedWhiteSet [Finite V] {T : SimpleGraph V}
    (hT : IsDoubleGenStar T) {u v : V} (huv : u ≠ v) (hu : IsHighDegree T u)
    (hv : IsHighDegree T v) (hadj : T.Adj u v)
    (hnoleaf : ∀ w, (T.Adj u w ∨ T.Adj v w) → ¬ T.IsLeaf w) :
    IsMinimalFort T (doubleAdjustedWhiteSet T u v) := by
  obtain ⟨hTree, u', v', _, _, _, _, hunq'⟩ := hT
  have hunq : ∀ z, IsHighDegree T z → z = u ∨ z = v := fun z hz ↦ by
    rcases hunq' u hu with rfl | rfl <;> rcases hunq' v hv with rfl | rfl <;>
      first | exact absurd rfl huv | exact hunq' z hz | exact (hunq' z hz).symm
  have hleg_ge2 : ∀ {a b : V} (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) {x : V} (hxa : x ≠ a)
      (hside : T.dist b x = T.dist a x + 1),
      ∃ L, IsPendentPath T a L ∧ 2 ≤ L.length ∧ x ∈ L ∧ ∀ y ∈ L, T.dist b y = T.dist a y + 1 := by
    intro a b hab x hxa hside
    have hadj_ab : T.Adj a b := hab.elim (fun h ↦ h.1 ▸ h.2 ▸ hadj) (fun h ↦ h.1 ▸ h.2 ▸ hadj.symm)
    have hb_hd : IsHighDegree T b := hab.elim (fun h ↦ h.2 ▸ hv) (fun h ↦ h.2 ▸ hu)
    have hunq_ab : ∀ z, IsHighDegree T z → z = a ∨ z = b :=
      hab.elim (fun h ↦ h.1 ▸ h.2 ▸ hunq) (fun h ↦ h.1 ▸ h.2 ▸ fun z hz ↦ (hunq z hz).symm)
    obtain ⟨w, haw, _, L, hL, ⟨_, h0⟩, hxL, hsL⟩ :=
      doubleGenStar_mem_leg_of_side hTree hadj_ab hb_hd hunq_ab hxa hside
    refine ⟨L, hL, ?_, hxL, hsL⟩; by_contra hlt2; have hidx : L.length - 1 = 0 := by omega
    have hlf := hL.isLeaf_last; simp only [hidx, h0] at hlf
    exact hnoleaf w (hab.elim (fun h ↦ Or.inl (h.1 ▸ haw)) (fun h ↦ Or.inr (h.1 ▸ haw))) hlf
  have hfort : IsFort T (doubleAdjustedWhiteSet T u v) := by
    refine ⟨⟨u, Or.inl (by simp)⟩, fun x hxW ⟨w, ⟨hxw, hwW⟩, huniq⟩ ↦ ?_⟩
    have hxu : x ≠ u := fun h ↦ hxW (h ▸ Or.inl (by simp))
    have hxv : x ≠ v := fun h ↦ hxW (h ▸ Or.inl (by simp))
    have hex_leg : ∃ (a b : V) (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (L : List V),
        IsPendentPath T a L ∧ 2 ≤ L.length ∧ x ∈ L ∧ ∀ y ∈ L, T.dist b y = T.dist a y + 1 := by
      rcases tree_adj_dist_split hTree hadj x with hs1 | hs2
      · obtain ⟨L, hL, hl2, hxL, hs⟩ := hleg_ge2 (Or.inl ⟨rfl, rfl⟩) hxu hs1
        exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, L, hL, hl2, hxL, hs⟩
      · obtain ⟨L, hL, hl2, hxL, hs⟩ := hleg_ge2 (Or.inr ⟨rfl, rfl⟩) hxv hs2
        exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, L, hL, hl2, hxL, hs⟩
    obtain ⟨a, b, hab, L, hL, hl2, hxL, hs⟩ := hex_leg
    have heq_set := doubleAdjustedWhiteSet_inter_leg_eq hab hs
    have hx_not_adj : x ∉ adjustedGenStarWhiteSet T a := fun hm ↦
      hxW ((Set.ext_iff.mp heq_set x).mpr ⟨hxL, hm⟩).2
    obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
      hL.exists_two_nbrs_in_adjusted hTree hl2 hxL hx_not_adj
    have hsub_W : insert a ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T a) ⊆
        doubleAdjustedWhiteSet T u v := by
      rintro y (rfl | hy)
      · exact hab.elim (fun h ↦ h.1 ▸ Or.inl (by simp)) (fun h ↦ h.1 ▸ Or.inl (by simp))
      · exact ((Set.ext_iff.mp heq_set y).mpr hy).2
    exact hw12 ((huniq w₁ ⟨hxw1, hsub_W hw1⟩).trans (huniq w₂ ⟨hxw2, hsub_W hw2⟩).symm)
  refine ⟨hfort, fun U hU hUfort ↦ hU.not_subset ?_⟩
  have hpull_push : ∀ {a b : V} (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) {L : List V},
      IsPendentPath T a L → 2 ≤ L.length → (∀ y ∈ L, T.dist b y = T.dist a y + 1) →
      ((∃ x ∈ L, x ∈ U) → a ∈ U) ∧ (a ∈ U → {x | x ∈ L} ∩ doubleAdjustedWhiteSet T u v ⊆ U) := by
    intro a b hab L hL hl2 hs; rw [doubleAdjustedWhiteSet_inter_leg_eq hab hs]
    refine adjusted_leg_pull_and_push hTree hL hl2 hUfort fun x ⟨hxU, hxL⟩ ↦ ?_
    exact (Set.ext_iff.mp (doubleAdjustedWhiteSet_inter_leg_eq hab hs) x).mp ⟨hxL, hU.subset hxU⟩
  have huv_or : u ∈ U ∨ v ∈ U := by
    obtain ⟨x, hxU⟩ := hUfort.nonempty; by_cases hxu : x = u
    · exact Or.inl (hxu ▸ hxU)
    by_cases hxv : x = v
    · exact Or.inr (hxv ▸ hxU)
    rcases tree_adj_dist_split hTree hadj x with hs1 | hs2
    · obtain ⟨L, hL, hl2, hxL, hs⟩ := hleg_ge2 (Or.inl ⟨rfl, rfl⟩) hxu hs1
      exact Or.inl ((hpull_push (Or.inl ⟨rfl, rfl⟩) hL hl2 hs).1 ⟨x, hxL, hxU⟩)
    · obtain ⟨L, hL, hl2, hxL, hs⟩ := hleg_ge2 (Or.inr ⟨rfl, rfl⟩) hxv hs2
      exact Or.inr ((hpull_push (Or.inr ⟨rfl, rfl⟩) hL hl2 hs).1 ⟨x, hxL, hxU⟩)
  have hstep_center : ∀ {a b : V} (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)), a ∈ U → b ∈ U := by
    intro a b hab haU; by_contra hbU
    have hadj_ab : T.Adj a b := hab.elim (fun h ↦ h.1 ▸ h.2 ▸ hadj) (fun h ↦ h.1 ▸ h.2 ▸ hadj.symm)
    have hab_swap : (b = u ∧ a = v) ∨ (b = v ∧ a = u) :=
      hab.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
    obtain ⟨z, hzU, hza, hbz⟩ := hUfort.exists_ne_adj_mem_of_adj hbU haU hadj_ab.symm
    have hba_not : a ∉ (Walk.cons hbz Walk.nil).support := by
      simp [Ne.symm hza, hab.elim (fun h ↦ h.1 ▸ h.2 ▸ huv) (fun h ↦ h.1 ▸ h.2 ▸ huv.symm)]
    have hside_z : T.dist a z = T.dist b z + 1 := by
      rw [dist_eq_length_of_isPath hTree (p := Walk.cons hadj_ab (Walk.cons hbz Walk.nil))
        ((isPath_cons_nil hbz).cons hba_not),
        dist_eq_length_of_isPath hTree (isPath_cons_nil hbz), Walk.length_cons]
    obtain ⟨L, hL, hl2, hzL, hs⟩ := hleg_ge2 hab_swap (T.ne_of_adj hbz).symm hside_z
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzL; have hk0 : k = 0 := by
      have hd1 := hL.dist_eq hTree hk
      have hd2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hbz)
      rw [hd1] at hd2; simp at hd2; omega
    subst hk0
    have h0W := ((Set.ext_iff.mp (doubleAdjustedWhiteSet_inter_leg_eq hab_swap hs) L[0]).mp
      ⟨List.getElem_mem hk, hU.subset hzU⟩).2
    rcases (mem_adjustedGenStarWhiteSet_leg_iff hTree hL hk).mp h0W with h1 | h2
    · simp at h1
    · omega
  have huv_both : u ∈ U ∧ v ∈ U :=
    huv_or.elim (fun huU ↦ ⟨huU, hstep_center (Or.inl ⟨rfl, rfl⟩) huU⟩)
      (fun hvU ↦ ⟨hstep_center (Or.inr ⟨rfl, rfl⟩) hvU, hvU⟩)
  intro x hxW; by_cases hxu : x = u
  · exact hxu ▸ huv_both.1
  by_cases hxv : x = v
  · exact hxv ▸ huv_both.2
  rcases tree_adj_dist_split hTree hadj x with hs1 | hs2
  · obtain ⟨L, hL, hl2, hxL, hs⟩ := hleg_ge2 (Or.inl ⟨rfl, rfl⟩) hxu hs1
    exact (hpull_push (Or.inl ⟨rfl, rfl⟩) hL hl2 hs).2 huv_both.1 ⟨hxL, hxW⟩
  · obtain ⟨L, hL, hl2, hxL, hs⟩ := hleg_ge2 (Or.inr ⟨rfl, rfl⟩) hxv hs2
    exact (hpull_push (Or.inr ⟨rfl, rfl⟩) hL hl2 hs).2 huv_both.2 ⟨hxL, hxW⟩

/-- **Lemma 3.9 (`lem:doublestar`)**: A finite double generalized star is well-failed if and only
if it is leafy. -/
theorem IsDoubleGenStar.isWellFailed_iff_isLeafy [Finite V] {T : SimpleGraph V}
    (hT : IsDoubleGenStar T) : IsWellFailed T ↔ IsLeafy T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hWF ↦ by_contra fun hnotLeafy ↦ ?_, fun hL ↦ hL.isWellFailed⟩
  obtain ⟨hTree, u, v, huv, hu, hv, hadj, hunq⟩ := hT
  have htwo_nbrs : ∀ {a b : V}, IsHighDegree T a → T.Adj a b →
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ T.Adj a w₁ ∧ w₁ ≠ b ∧ T.Adj a w₂ ∧ w₂ ≠ b := by
    intro a b ha hab; have h3 := (isHighDegree_iff_three_le_ncard_neighborSet T a).mp ha
    have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr (show b ∈ T.neighborSet a from hab))
      (Set.toFinite _)
    rw [Set.ncard_singleton] at hs; obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (T.neighborSet a \ {b}).ncard)
    exact ⟨w₁, w₂, hw12, hw₁.1, hw₁.2, hw₂.1, hw₂.2⟩
  have hex_leg2 : ∃ (a b : V) (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (L₀ : List V),
      IsPendentPath T a L₀ ∧ 2 ≤ L₀.length := by
    by_contra hno2; push Not at hno2; refine hnotLeafy fun x hnl ↦ ?_; by_cases hxu : x = u
    · obtain ⟨w₁, w₂, hw12, huw1, hw1v, huw2, hw2v⟩ := htwo_nbrs hu hadj
      obtain ⟨L₁, hL₁, ⟨hl1, h01⟩, _⟩ := doubleGenStar_leg_of_adj hTree hadj hv hunq huw1 hw1v
      obtain ⟨L₂, hL₂, ⟨hl2, h02⟩, _⟩ := doubleGenStar_leg_of_adj hTree hadj hv hunq huw2 hw2v
      have hlen1 : L₁.length = 1 := by have := hno2 u v (Or.inl ⟨rfl, rfl⟩) L₁ hL₁; omega
      have hlen2 : L₂.length = 1 := by have := hno2 u v (Or.inl ⟨rfl, rfl⟩) L₂ hL₂; omega
      have hi1 : L₁.length - 1 = 0 := by omega
      have hi2 : L₂.length - 1 = 0 := by omega
      have hlf1 := hL₁.isLeaf_last; have hlf2 := hL₂.isLeaf_last
      simp only [hi1, h01] at hlf1; simp only [hi2, h02] at hlf2
      exact hxu ▸ ⟨w₁, w₂, hw12, ⟨huw1, hlf1⟩, ⟨huw2, hlf2⟩⟩
    by_cases hxv : x = v
    · obtain ⟨w₁, w₂, hw12, hvw1, hw1u, hvw2, hw2u⟩ := htwo_nbrs hv hadj.symm
      have hunq' : ∀ z, IsHighDegree T z → z = v ∨ z = u := fun z hz ↦ (hunq z hz).symm
      obtain ⟨L₁, hL₁, ⟨hl1, h01⟩, _⟩ := doubleGenStar_leg_of_adj hTree hadj.symm hu hunq' hvw1 hw1u
      obtain ⟨L₂, hL₂, ⟨hl2, h02⟩, _⟩ := doubleGenStar_leg_of_adj hTree hadj.symm hu hunq' hvw2 hw2u
      have hlen1 : L₁.length = 1 := by have := hno2 v u (Or.inr ⟨rfl, rfl⟩) L₁ hL₁; omega
      have hlen2 : L₂.length = 1 := by have := hno2 v u (Or.inr ⟨rfl, rfl⟩) L₂ hL₂; omega
      have hi1 : L₁.length - 1 = 0 := by omega
      have hi2 : L₂.length - 1 = 0 := by omega
      have hlf1 := hL₁.isLeaf_last; have hlf2 := hL₂.isLeaf_last
      simp only [hi1, h01] at hlf1; simp only [hi2, h02] at hlf2
      exact hxv ▸ ⟨w₁, w₂, hw12, ⟨hvw1, hlf1⟩, ⟨hvw2, hlf2⟩⟩
    rcases tree_adj_dist_split hTree hadj x with hs1 | hs2
    · obtain ⟨_, _, _, L, hL, _, hxL, _⟩ := doubleGenStar_mem_leg_of_side hTree hadj hv hunq hxu hs1
      have hlen1 : L.length = 1 := by
        have h1 := hno2 u v (Or.inl ⟨rfl, rfl⟩) L hL; have h2 := hL.1; omega
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL; have hi0 : i = L.length - 1 := by omega
      exact absurd (hi0 ▸ hL.isLeaf_last) hnl
    · have hunq' : ∀ z, IsHighDegree T z → z = v ∨ z = u := fun z hz ↦ (hunq z hz).symm
      obtain ⟨_, _, _, L, hL, _, hxL, _⟩ :=
        doubleGenStar_mem_leg_of_side hTree hadj.symm hu hunq' hxv hs2
      have hlen1 : L.length = 1 := by
        have h1 := hno2 v u (Or.inr ⟨rfl, rfl⟩) L hL; have h2 := hL.1; omega
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL; have hi0 : i = L.length - 1 := by omega
      exact absurd (hi0 ▸ hL.isLeaf_last) hnl
  obtain ⟨a, b, hab, L₀, hL₀, hl0_ge2⟩ := hex_leg2
  have ha_hd : IsHighDegree T a := hab.elim (fun h ↦ h.1 ▸ hu) (fun h ↦ h.1 ▸ hv)
  have hb_hd : IsHighDegree T b := hab.elim (fun h ↦ h.2 ▸ hv) (fun h ↦ h.2 ▸ hu)
  have hadj_ab : T.Adj a b := hab.elim (fun h ↦ h.1 ▸ h.2 ▸ hadj) (fun h ↦ h.1 ▸ h.2 ▸ hadj.symm)
  have hunq_ab : ∀ z, IsHighDegree T z → z = a ∨ z = b :=
    hab.elim (fun h ↦ h.1 ▸ h.2 ▸ hunq) (fun h ↦ h.1 ▸ h.2 ▸ fun z hz ↦ (hunq z hz).symm)
  obtain ⟨w₁, w₂, hw12, haw1, hw1b, haw2, hw2b⟩ := htwo_nbrs ha_hd hadj_ab
  have hex_other : ∃ w, T.Adj a w ∧ w ≠ b ∧ w ≠ L₀[0]'(by omega) := by
    by_cases h1 : w₁ = L₀[0]'(by omega)
    · exact ⟨w₂, haw2, hw2b, fun h2 ↦ hw12 (h1.trans h2.symm)⟩
    · exact ⟨w₁, haw1, hw1b, h1⟩
  obtain ⟨w', haw', hw'b, hw'0⟩ := hex_other
  obtain ⟨L₁, hL₁, ⟨hl1, h01⟩, _⟩ := doubleGenStar_leg_of_adj hTree hadj_ab hb_hd hunq_ab haw' hw'b
  have hL01_ne : L₀ ≠ L₁ := fun heq ↦ hw'0 (h01.symm.trans (by simp [heq]))
  have hmf_std := isMinimalFort_standardTwoLegWhiteSet hTree hL₀ hL₁ hL01_ne
  have hd01 := hL₀.disjoint_of_ne hTree hL₁ hL01_ne
  have hncard_std := ncard_standardTwoLegWhiteSet hTree hL₀ hL₁ hL01_ne
  by_cases hdp : HasDoublePendant T u ∨ HasDoublePendant T v
  · obtain ⟨p, q, hpq, hlp, hlq, c, hcp, hcq⟩ :
        ∃ p q, p ≠ q ∧ T.IsLeaf p ∧ T.IsLeaf q ∧ ∃ c, T.Adj c p ∧ T.Adj c q := by
      rcases hdp with ⟨p, q, hpq, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨p, q, hpq, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exacts [⟨p, q, hpq, h2, h4, u, h1, h3⟩, ⟨p, q, hpq, h2, h4, v, h1, h3⟩]
    have hdp_pq : AreDoublePendants T p q := ⟨hpq, hlp, hlq, ⟨c, hcp, hcq⟩⟩
    have hwf_eq := (isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF)
      ({p, q} : Set V) (standardTwoLegWhiteSet L₀ L₁) hdp_pq.isMinimalFort_pair hmf_std
    rw [Set.ncard_pair hpq, hncard_std] at hwf_eq; omega
  · push Not at hdp
    by_cases hex_leaf : ∃ w, (T.Adj u w ∨ T.Adj v w) ∧ T.IsLeaf w
    · have hleaf_case : ∀ {p q : V} (hpq : p ≠ q) (hp : IsHighDegree T p) (hq : IsHighDegree T q)
          (hadj_pq : T.Adj p q) (hunq_pq : ∀ z, IsHighDegree T z → z = p ∨ z = q)
          (hndp_p : ¬ HasDoublePendant T p) (hndp_q : ¬ HasDoublePendant T q)
          {w : V} (hqw : T.Adj q w) (hlw : T.IsLeaf w), False := by
        intro p q hpq hp hq hadj_pq hunq_pq hndp_p hndp_q w hqw hlw
        have hwp : w ≠ p := fun h ↦ hp.not_isLeaf (h ▸ hlw)
        obtain ⟨y₁, y₂, hy12, hqy1, hy1p, hqy2, hy2p⟩ := htwo_nbrs hq hadj_pq.symm
        have hex_y : ∃ y, T.Adj q y ∧ y ≠ p ∧ y ≠ w := by
          by_cases h1 : y₁ = w
          · exact ⟨y₂, hqy2, hy2p, fun h2 ↦ hy12 (h1.trans h2.symm)⟩
          · exact ⟨y₁, hqy1, hy1p, h1⟩
        obtain ⟨y, hqy, hyp, hyw⟩ := hex_y
        have hny_leaf : ¬ T.IsLeaf y := fun hly ↦ hndp_q ⟨w, y, hyw.symm, ⟨hqw, hlw⟩, ⟨hqy, hly⟩⟩
        have hunq_qp : ∀ z, IsHighDegree T z → z = q ∨ z = p := fun z hz ↦ (hunq_pq z hz).symm
        obtain ⟨Lq, hLq, ⟨hlq_pos, h0q⟩, hside_q⟩ :=
          doubleGenStar_leg_of_adj hTree hadj_pq.symm hp hunq_qp hqy hyp
        have hlq_ge2 : 2 ≤ Lq.length := by
          by_contra hlt2; have hidx : Lq.length - 1 = 0 := by omega
          have hlf := hLq.isLeaf_last; simp only [hidx, h0q] at hlf; exact hny_leaf hlf
        let X : Set V := {x | T.dist q x = T.dist p x + 1} ∩ adjustedGenStarWhiteSet T p
        have hpX : p ∈ X := ⟨by
          simp [dist_eq_length_of_isPath hTree (isPath_cons_nil hadj_pq.symm)], Or.inl (by simp)⟩
        have hX_side : ∀ {x : V}, x ≠ p → T.dist q x = T.dist p x + 1 → (T.Adj p x ∧ T.IsLeaf x) ∨
              ∃ M, IsPendentPath T p M ∧ 2 ≤ M.length ∧ x ∈ M ∧
                ∀ z ∈ M, T.dist q z = T.dist p z + 1 := by
          intro x hxp hside; obtain ⟨m, hpm, hmq, M, hM, ⟨hlenM, h0M⟩, hxM, hsM⟩ :=
            doubleGenStar_mem_leg_of_side hTree hadj_pq hq hunq_pq hxp hside
          by_cases hl2M : 2 ≤ M.length
          · exact Or.inr ⟨M, hM, hl2M, hxM, hsM⟩
          · have hidx : M.length - 1 = 0 := by omega
            have hlm := hM.isLeaf_last; simp only [hidx, h0M] at hlm
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxM; have hk0 : k = 0 := by omega
            subst hk0; rw [h0M]; exact Or.inl ⟨hpm, hlm⟩
        have hX_fort_pts : ∀ {x : V}, x ∉ X → T.dist q x = T.dist p x + 1 →
            ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ X ∧ w₂ ∈ X ∧ T.Adj x w₁ ∧ T.Adj x w₂ := by
          intro x hxX hs; have hxp : x ≠ p := fun h ↦ hxX (h ▸ hpX)
          have hnlx : ¬ T.IsLeaf x := fun hl ↦ hxX ⟨hs, Or.inr hl⟩
          rcases hX_side hxp hs with ⟨_, hlx⟩ | ⟨M, hM, hl2M, hxM, hsM⟩
          · exact absurd hlx hnlx
          · obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
              hM.exists_two_nbrs_in_adjusted hTree hl2M hxM fun hm ↦ hxX ⟨hs, hm⟩
            have hsubX : insert p ({z | z ∈ M} ∩ adjustedGenStarWhiteSet T p) ⊆ X := by
              rintro z (rfl | ⟨hzM, hzA⟩); exacts [hpX, ⟨hsM z hzM, hzA⟩]
            exact ⟨w₁, w₂, hw12, hsubX hw1, hsubX hw2, hxw1, hxw2⟩
        have hX_pull_push : ∀ {W : Set V}, IsFort T W →
            (∀ x ∈ W, T.dist q x = T.dist p x + 1 → x ∈ X) →
            ∀ {M : List V}, IsPendentPath T p M → 2 ≤ M.length →
              (∀ z ∈ M, T.dist q z = T.dist p z + 1) →
              ((∃ x ∈ M, x ∈ W) → p ∈ W) ∧ (p ∈ W → {x | x ∈ M} ∩ X ⊆ W) := by
          intro W hWfort hWX M hM hl2M hsM
          have heqM : {x | x ∈ M} ∩ X = {x | x ∈ M} ∩ adjustedGenStarWhiteSet T p := by
            ext x; simp only [X, Set.mem_inter_iff, Set.mem_ofPred_eq]
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hsM x h.1, h.2⟩⟩
          rw [heqM]; refine adjusted_leg_pull_and_push hTree hM hl2M hWfort fun x ⟨hxW, hxM⟩ ↦
            ⟨hxM, (hWX x hxW (hsM x hxM)).2⟩
        have hX_force : ∀ {W : Set V}, IsFort T W → q ∉ W →
            (∀ x ∈ W, T.dist q x = T.dist p x + 1 → x ∈ X) →
            (p ∈ W → X ⊆ W) ∧ (p ∉ W → Disjoint X W) := by
          intro W hWfort hq_not hWX
          refine ⟨fun hpW x hxX ↦ ?_, fun hp_not ↦ Set.disjoint_left.mpr fun x hxX hxW ↦ ?_⟩
          · by_cases hxp : x = p
            · exact hxp ▸ hpW
            rcases hX_side hxp hxX.1 with ⟨hpx, hlx⟩ | ⟨M, hM, hl2M, hxM, hsM⟩
            · exact mem_of_isLeaf_of_adj_mem_of_isFort hWfort hlx hpx.symm hpW
            · exact (hX_pull_push hWfort hWX hM hl2M hsM).2 hpW ⟨hxM, hxX⟩
          · by_cases hxp : x = p
            · exact hp_not (hxp ▸ hxW)
            rcases hX_side hxp hxX.1 with ⟨hpx, hlx⟩ | ⟨M, hM, hl2M, hxM, hsM⟩
            · refine hWfort.2 p hp_not ⟨x, ⟨hpx, hxW⟩, fun z ⟨hpz, hzW⟩ ↦ ?_⟩
              by_contra hzx; have hzq : z ≠ q := fun h ↦ hq_not (h ▸ hzW)
              have hnlz : ¬ T.IsLeaf z := fun hlz ↦
                hndp_p ⟨x, z, Ne.symm hzx, ⟨hpx, hlx⟩, ⟨hpz, hlz⟩⟩
              obtain ⟨M, hM, ⟨hlp, h0⟩, hsM⟩ :=
                doubleGenStar_leg_of_adj hTree hadj_pq hq hunq_pq hpz hzq
              have hl2M : 2 ≤ M.length := by
                by_contra hlt2; have hidx : M.length - 1 = 0 := by omega
                have hlf := hM.isLeaf_last; simp only [hidx, h0] at hlf; exact hnlz hlf
              exact hp_not ((hX_pull_push hWfort hWX hM hl2M hsM).1
                ⟨z, h0 ▸ List.getElem_mem hlp, hzW⟩)
            · exact hp_not ((hX_pull_push hWfort hWX hM hl2M hsM).1 ⟨x, hxM, hxW⟩)
        have hq_not_X : q ∉ X := fun hqX ↦ by
          have h1 : T.dist q q = T.dist p q + 1 := hqX.1; simp at h1
        have hw_not_X : w ∉ X := fun hwX ↦ by
          have h1 : T.dist q w = T.dist p w + 1 := hwX.1
          have h2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hqw); rw [h1] at h2; simp at h2
          exact h2.elim hwp.symm fun hnr ↦ hnr (hTree.connected p w)
        have hLq_disj_X : Disjoint X {x | x ∈ Lq} := Set.disjoint_left.mpr fun x hxX hxLq ↦ by
          have h1 : T.dist q x = T.dist p x + 1 := hxX.1; have h2 := hside_q x hxLq; omega
        let W₁ : Set V := insert w X; have hW₁_fort : IsFort T W₁ := by
          refine ⟨⟨w, Or.inl rfl⟩, fun x hxW ⟨z, ⟨hxz, hzW⟩, huniq⟩ ↦ ?_⟩
          have hxw : x ≠ w := fun h ↦ hxW (h ▸ Or.inl rfl); by_cases hxq : x = q
          · subst hxq
            exact hwp ((huniq w ⟨hqw, Or.inl rfl⟩).trans (huniq p ⟨hadj_pq.symm, Or.inr hpX⟩).symm)
          rcases tree_adj_dist_split hTree hadj_pq x with hs1 | hs2
          · obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
              hX_fort_pts (fun hm ↦ hxW (Or.inr hm)) hs1
            exact hw12 ((huniq w₁ ⟨hxw1, Or.inr hw1⟩).trans (huniq w₂ ⟨hxw2, Or.inr hw2⟩).symm)
          · obtain ⟨m, hqm, hmp, L, hL, ⟨hlenL, h0L⟩, hxL, hsL⟩ :=
              doubleGenStar_mem_leg_of_side hTree hadj_pq.symm hp hunq_qp hxq hs2
            have hmw : m ≠ w := fun h ↦ by
              subst h; have heqL : L = [m] := hL.eq_of_getElem_zero_eq
                ⟨Nat.zero_lt_one, List.nodup_singleton m, by simp [T.ne_of_adj hqw], hqw,
                  fun _ hi ↦ by simp at hi,
                  fun z hzq ↦ Or.inl (hlw.eq_of_adj hzq hqw.symm),
                  fun _ _ hi2 ↦ by simp at hi2; omega⟩
                (by simp [h0L])
              subst heqL; exact hxw (List.mem_singleton.mp hxL)
            have hz_not_W₁ : z ∉ W₁ := by
              have hz_or : z = q ∨ z ∈ L := by
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL; cases k with
                | zero =>
                  rcases hL.adj_zero_or hxz with rfl | ⟨h1, rfl⟩
                  exacts [Or.inl rfl, Or.inr (List.getElem_mem h1)]
                | succ i =>
                  rcases hL.adj_succ_or (by omega) hk hxz with rfl | ⟨hn, rfl⟩
                  exacts [Or.inr (List.getElem_mem (by omega)), Or.inr (List.getElem_mem hn)]
              rcases hz_or with rfl | hzL
              · rintro (rfl | hqX); exacts [T.ne_of_adj hqw rfl, hq_not_X hqX]
              · rintro (hzw | hzX)
                · rw [hzw] at hzL
                  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hzL; have hd1 := hL.dist_eq hTree hk
                  have hd2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hqw)
                  rw [heq] at hd1; rw [hd1] at hd2; simp at hd2; have hk0 : k = 0 := by omega
                  subst hk0; exact hmw (h0L.symm.trans heq)
                · have h1 : T.dist q z = T.dist p z + 1 := hzX.1
                  have h2 := hsL z hzL; omega
            exact hz_not_W₁ hzW
        have hW₁_mf : IsMinimalFort T W₁ := by
          refine ⟨hW₁_fort, fun U hU hUfort ↦ hU.not_subset ?_⟩
          have hq_not_U : q ∉ U := fun hqU ↦ by
            rcases hU.subset hqU with rfl | hqX; exacts [T.ne_of_adj hqw rfl, hq_not_X hqX]
          have hUX : ∀ x ∈ U, T.dist q x = T.dist p x + 1 → x ∈ X := by
            intro x hxU hs; rcases hU.subset hxU with hxw' | hxX
            · rw [hxw'] at hs
              have h2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hqw)
              rw [hs] at h2; simp at h2
              exact False.elim (h2.elim hwp.symm fun hnr ↦ hnr (hTree.connected p w))
            · exact hxX
          have ⟨hX_in, hX_disj⟩ := hX_force hUfort hq_not_U hUX; have hpU : p ∈ U := by
            by_contra hp_not; obtain ⟨z₀, hz₀U⟩ := hUfort.nonempty
            have hz₀w : z₀ = w := (hU.subset hz₀U).resolve_right fun hm ↦
              Set.disjoint_left.mp (hX_disj hp_not) hm hz₀U
            rw [← hz₀w] at hqw; exact hUfort.2 q hq_not_U ⟨z₀, ⟨hqw, hz₀U⟩, fun z ⟨hqz, hzU⟩ ↦ by
              rcases hU.subset hzU with hzw | hzX
              · exact hzw.trans hz₀w.symm
              · exact absurd hzU (Set.disjoint_left.mp (hX_disj hp_not) hzX)⟩
          have hXU : X ⊆ U := hX_in hpU; have hwU : w ∈ U := by
            by_contra hw_not
            exact hUfort.2 q hq_not_U ⟨p, ⟨hadj_pq.symm, hpU⟩, fun z ⟨hqz, hzU⟩ ↦ by
              rcases hU.subset hzU with rfl | hzX
              · exact absurd hzU hw_not
              · by_contra hzp
                have h1 : T.dist q z = T.dist p z + 1 := hzX.1
                have h2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hqz)
                rw [h1] at h2; simp at h2
                exact h2.elim (Ne.symm hzp) fun hnr ↦ hnr (hTree.connected p z)⟩
          exact Set.insert_subset hwU hXU
        let W₂ : Set V := X ∪ legStandardWhiteSet Lq; have hW₂_fort : IsFort T W₂ := by
          refine ⟨⟨p, Or.inl hpX⟩, fun x hxW ⟨z, ⟨hxz, hzW⟩, huniq⟩ ↦ ?_⟩; by_cases hxq : x = q
          · subst hxq
            have h0Lq : Lq[0]'hlq_pos ∈ W₂ := Or.inr ⟨0, hlq_pos, rfl, Or.inl rfl⟩
            exact (h0q ▸ hyp) ((huniq (Lq[0]'hlq_pos) ⟨hLq.2.2.2.1, h0Lq⟩).trans
              (huniq p ⟨hadj_pq.symm, Or.inl hpX⟩).symm)
          by_cases hxLq : x ∈ Lq
          · obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
              isFort_leg_step hLq Set.subset_union_right hxW hxLq
            exact hw12 ((huniq w₁ ⟨hxw1, hw1⟩).trans (huniq w₂ ⟨hxw2, hw2⟩).symm)
          rcases tree_adj_dist_split hTree hadj_pq x with hs1 | hs2
          · obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
              hX_fort_pts (fun hm ↦ hxW (Or.inl hm)) hs1
            exact hw12 ((huniq w₁ ⟨hxw1, Or.inl hw1⟩).trans (huniq w₂ ⟨hxw2, Or.inl hw2⟩).symm)
          · obtain ⟨m, hqm, hmp, L, hL, ⟨hlenL, h0L⟩, hxL, hsL⟩ :=
              doubleGenStar_mem_leg_of_side hTree hadj_pq.symm hp hunq_qp hxq hs2
            have hL_ne_Lq : L ≠ Lq := fun heq ↦ hxLq (heq ▸ hxL); have hz_not_W₂ : z ∉ W₂ := by
              have hz_or : z = q ∨ z ∈ L := by
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL; cases k with
                | zero =>
                  rcases hL.adj_zero_or hxz with rfl | ⟨h1, rfl⟩
                  exacts [Or.inl rfl, Or.inr (List.getElem_mem h1)]
                | succ i =>
                  rcases hL.adj_succ_or (by omega) hk hxz with rfl | ⟨hn, rfl⟩
                  exacts [Or.inr (List.getElem_mem (by omega)), Or.inr (List.getElem_mem hn)]
              rcases hz_or with rfl | hzL
              · rintro (hqX | hqLq)
                exacts [hq_not_X hqX, hLq.2.2.1 (legStandardWhiteSet_subset_mem hqLq)]
              · rintro (hzX | hzLq)
                · have h1 : T.dist q z = T.dist p z + 1 := hzX.1
                  have h2 := hsL z hzL; omega
                · exact Set.disjoint_left.mp (hL.disjoint_of_ne hTree hLq hL_ne_Lq)
                    hzL (legStandardWhiteSet_subset_mem hzLq)
            exact hz_not_W₂ hzW
        have hW₂_mf : IsMinimalFort T W₂ := by
          refine ⟨hW₂_fort, fun U hU hUfort ↦ hU.not_subset ?_⟩
          have hq_not_U : q ∉ U := fun hqU ↦ by
            rcases hU.subset hqU with hqX | hqLq
            exacts [hq_not_X hqX, hLq.2.2.1 (legStandardWhiteSet_subset_mem hqLq)]
          have hUX : ∀ x ∈ U, T.dist q x = T.dist p x + 1 → x ∈ X := by
            intro x hxU hs; rcases hU.subset hxU with hxX | hxLq
            · exact hxX
            · have h1 := hside_q x (legStandardWhiteSet_subset_mem hxLq); omega
          have ⟨hX_in, hX_disj⟩ := hX_force hUfort hq_not_U hUX
          have hLq_pp := leg_fort_pull_and_push hLq hUfort hq_not_U fun x ⟨hxU, hxLq⟩ ↦
            (hU.subset hxU).resolve_left fun hxX ↦ Set.disjoint_left.mp hLq_disj_X hxX hxLq
          have hpU : p ∈ U := by
            by_contra hp_not; obtain ⟨z₀, hz₀U⟩ := hUfort.nonempty
            have hz₀Lq : z₀ ∈ legStandardWhiteSet Lq := (hU.subset hz₀U).resolve_left fun hm ↦
              Set.disjoint_left.mp (hX_disj hp_not) hm hz₀U
            have h0U : Lq[0]'hlq_pos ∈ U :=
              hLq_pp.1 ⟨z₀, legStandardWhiteSet_subset_mem hz₀Lq, hz₀U⟩
            exact hUfort.2 q hq_not_U ⟨Lq[0]'hlq_pos, ⟨hLq.2.2.2.1, h0U⟩, fun z ⟨hqz, hzU⟩ ↦ by
              have hzLq : z ∈ legStandardWhiteSet Lq := (hU.subset hzU).resolve_left fun hm ↦
                Set.disjoint_left.mp (hX_disj hp_not) hm hzU
              obtain ⟨k, hk, rfl, _⟩ := hzLq; cases k with
              | zero => rfl
              | succ m =>
                have h1 := hLq.dist_eq hTree hk
                have h2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hqz)
                rw [h1] at h2; simp at h2⟩
          have hXU : X ⊆ U := hX_in hpU; have h0U : Lq[0]'hlq_pos ∈ U := by
            by_contra h0_not
            exact hUfort.2 q hq_not_U ⟨p, ⟨hadj_pq.symm, hpU⟩, fun z ⟨hqz, hzU⟩ ↦ by
              rcases hU.subset hzU with hzX | hzLq
              · by_contra hzp
                have h1 : T.dist q z = T.dist p z + 1 := hzX.1
                have h2 := dist_eq_length_of_isPath hTree (isPath_cons_nil hqz)
                rw [h1] at h2; simp at h2
                exact h2.elim (Ne.symm hzp) fun hnr ↦ hnr (hTree.connected p z)
              · exact absurd (hLq_pp.1 ⟨z, legStandardWhiteSet_subset_mem hzLq, hzU⟩) h0_not⟩
          exact Set.union_subset hXU (hLq_pp.2 h0U)
        have hdisj_W₂ : Disjoint X (legStandardWhiteSet Lq) :=
          hLq_disj_X.mono_right (fun _ ↦ legStandardWhiteSet_subset_mem)
        have hwf_eq := (isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF) W₁ W₂ hW₁_mf hW₂_mf
        rw [Set.ncard_insert_of_notMem hw_not_X, Set.ncard_union_eq hdisj_W₂ (Set.toFinite _)
            (Set.Finite.subset (List.finite_toSet Lq) (fun _ ↦ legStandardWhiteSet_subset_mem)),
          ncard_legStandardWhiteSet hLq.2.1 hlq_pos] at hwf_eq
        omega
      rcases hex_leaf with ⟨w, huw | hvw, hlw⟩
      · exact hleaf_case huv.symm hv hu hadj.symm (fun z hz ↦ (hunq z hz).symm)
          hdp.2 hdp.1 huw hlw
      · exact hleaf_case huv hu hv hadj hunq hdp.1 hdp.2 hvw hlw
    · push Not at hex_leaf
      have hnoleaf : ∀ w, (T.Adj u w ∨ T.Adj v w) → ¬ T.IsLeaf w := fun w hor hlw ↦
        hex_leaf w hor hlw
      have hmf_adj := IsDoubleGenStar.isMinimalFort_doubleAdjustedWhiteSet
        ⟨hTree, u, v, huv, hu, hv, hadj, hunq⟩ huv hu hv hadj hnoleaf
      obtain ⟨y₁, y₂, hy12, hby1, hy1a, hby2, hy2a⟩ := htwo_nbrs hb_hd hadj_ab.symm
      have hunq_ba : ∀ z, IsHighDegree T z → z = b ∨ z = a := fun z hz ↦ (hunq_ab z hz).symm
      obtain ⟨M₁, hM₁, ⟨hlm1, h0m1⟩, hsM₁⟩ :=
        doubleGenStar_leg_of_adj hTree hadj_ab.symm ha_hd hunq_ba hby1 hy1a
      obtain ⟨M₂, hM₂, ⟨hlm2, h0m2⟩, hsM₂⟩ :=
        doubleGenStar_leg_of_adj hTree hadj_ab.symm ha_hd hunq_ba hby2 hy2a
      have hM12_ne : M₁ ≠ M₂ := fun heq ↦ hy12 (h0m1.symm.trans (by simp [heq, h0m2]))
      have hlm1_ge2 : 2 ≤ M₁.length := by
        by_contra hlt2; have hidx : M₁.length - 1 = 0 := by omega
        have hlf := hM₁.isLeaf_last; simp only [hidx, h0m1] at hlf
        exact hnoleaf y₁ (hab.elim (fun h ↦ Or.inr (h.2 ▸ hby1)) (fun h ↦ Or.inl (h.2 ▸ hby1))) hlf
      have hlm2_ge2 : 2 ≤ M₂.length := by
        by_contra hlt2; have hidx : M₂.length - 1 = 0 := by omega
        have hlf := hM₂.isLeaf_last; simp only [hidx, h0m2] at hlf
        exact hnoleaf y₂ (hab.elim (fun h ↦ Or.inr (h.2 ▸ hby2)) (fun h ↦ Or.inl (h.2 ▸ hby2))) hlf
      have hleg_side_a : ∀ {L : List V}, IsPendentPath T a L →
          ∀ x ∈ L, T.dist b x = T.dist a x + 1 := by
        intro L hL x hxL; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
        obtain ⟨p, hp, _, hsupp⟩ := hL.exists_isPath k hk
        have hb_not : b ∉ p.support := fun hbm ↦ by
          rcases hsupp b hbm with rfl | ⟨j, hj, rfl⟩
          · exact T.ne_of_adj hadj_ab rfl
          · exact (hL.not_isHighDegree_of_mem (List.getElem_mem (by omega))) hb_hd
        rw [dist_eq_length_of_isPath hTree (p := Walk.cons hadj_ab.symm p) (hp.cons hb_not),
          dist_eq_length_of_isPath hTree hp, Walk.length_cons]
      have hsL₀ := hleg_side_a hL₀; have hsL₁ := hleg_side_a hL₁
      have hab_symm : (b = u ∧ a = v) ∨ (b = v ∧ a = u) :=
        hab.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
      have hS_sub : ({a, b} : Set V) ∪ ({x | x ∈ L₀} ∩ adjustedGenStarWhiteSet T a) ∪
          ({x | x ∈ L₁} ∩ adjustedGenStarWhiteSet T a) ∪
          ({x | x ∈ M₁} ∩ adjustedGenStarWhiteSet T b) ∪
          ({x | x ∈ M₂} ∩ adjustedGenStarWhiteSet T b) ⊆ doubleAdjustedWhiteSet T u v := by
        rintro x (((((rfl | rfl) | hxL0) | hxL1) | hxM1) | hxM2)
        · exact hab.elim (fun h ↦ h.1 ▸ Or.inl (by simp)) (fun h ↦ h.1 ▸ Or.inl (by simp))
        · exact hab.elim (fun h ↦ h.2 ▸ Or.inl (by simp)) (fun h ↦ h.2 ▸ Or.inl (by simp))
        · exact ((Set.ext_iff.mp (doubleAdjustedWhiteSet_inter_leg_eq hab hsL₀) x).mpr hxL0).2
        · exact ((Set.ext_iff.mp (doubleAdjustedWhiteSet_inter_leg_eq hab hsL₁) x).mpr hxL1).2
        · exact ((Set.ext_iff.mp (doubleAdjustedWhiteSet_inter_leg_eq hab_symm hsM₁) x).mpr hxM1).2
        · exact ((Set.ext_iff.mp (doubleAdjustedWhiteSet_inter_leg_eq hab_symm hsM₂) x).mpr hxM2).2
      have hdisj_sides : ∀ {L M : List V}, (∀ x ∈ L, T.dist b x = T.dist a x + 1) →
          (∀ x ∈ M, T.dist a x = T.dist b x + 1) → Disjoint {x | x ∈ L} {x | x ∈ M} := by
        intro L M hsL hsM; rw [Set.disjoint_left]; intro x hxL hxM
        have h1 := hsL x hxL; have h2 := hsM x hxM; omega
      have hwf_eq := (isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF)
        (standardTwoLegWhiteSet L₀ L₁) (doubleAdjustedWhiteSet T u v) hmf_std hmf_adj
      have hle_adj := Set.ncard_le_ncard hS_sub (Set.toFinite _)
      have hhalf_le : ∀ {c : V} {L : List V}, IsPendentPath T c L →
          L.length / 2 ≤ ({x | x ∈ L} ∩ adjustedGenStarWhiteSet T c).ncard := by
        intro c L hL; by_cases hl2 : 2 ≤ L.length
        · have := adjustedGenStarWhiteSet_inter_leg_ncard hTree hL hl2; omega
        · omega
      have hL0_le := hhalf_le hL₀; have hL1_le := hhalf_le hL₁
      have hM1_eq := adjustedGenStarWhiteSet_inter_leg_ncard hTree hM₁ hlm1_ge2
      have hM2_eq := adjustedGenStarWhiteSet_inter_leg_ncard hTree hM₂ hlm2_ge2
      rw [Set.ncard_union_eq (by
            rw [Set.disjoint_left]; rintro x ((((hxa | hxb) | hxL0) | hxL1) | hxM1) ⟨hxM2, _⟩
            · rw [hxa] at hxM2; have h1 := hsM₂ a hxM2; simp at h1
            · exact hM₂.2.2.1 (hxb ▸ hxM2)
            · exact Set.disjoint_left.mp (hdisj_sides hsL₀ hsM₂) hxL0.1 hxM2
            · exact Set.disjoint_left.mp (hdisj_sides hsL₁ hsM₂) hxL1.1 hxM2
            · exact Set.disjoint_left.mp (hM₁.disjoint_of_ne hTree hM₂ hM12_ne) hxM1.1 hxM2)
            (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq (by
            rw [Set.disjoint_left]; rintro x (((hxa | hxb) | hxL0) | hxL1) ⟨hxM1, _⟩
            · rw [hxa] at hxM1; have h1 := hsM₁ a hxM1; simp at h1
            · exact hM₁.2.2.1 (hxb ▸ hxM1)
            · exact Set.disjoint_left.mp (hdisj_sides hsL₀ hsM₁) hxL0.1 hxM1
            · exact Set.disjoint_left.mp (hdisj_sides hsL₁ hsM₁) hxL1.1 hxM1)
            (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq (by
            rw [Set.disjoint_left]; rintro x ((hxa | hxb) | hxL0) ⟨hxL1, _⟩
            · exact hL₁.2.2.1 (hxa ▸ hxL1)
            · rw [hxb] at hxL1; have h1 := hsL₁ b hxL1; simp at h1
            · exact Set.disjoint_left.mp hd01 hxL0.1 hxL1)
            (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq (by
            rw [Set.disjoint_left]; rintro x (hxa | hxb) ⟨hxL0, _⟩
            · exact hL₀.2.2.1 (hxa ▸ hxL0)
            · rw [hxb] at hxL0; have h1 := hsL₀ b hxL0; simp at h1)
            (Set.toFinite _) (Set.toFinite _),
        Set.ncard_pair (hab.elim (fun h ↦ h.1 ▸ h.2 ▸ huv)
          (fun h ↦ h.1 ▸ h.2 ▸ huv.symm))] at hle_adj
      omega

end PendentAndDoubleStars

end SpecialAndDoubleStars

end Papers.arxiv_2501_19357
