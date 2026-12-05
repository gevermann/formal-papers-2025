module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.OrderInvariance
public import Papers.arxiv_2510_03580.PsiShift

/-!
# Recursive Slice Characterizations of Admissible Pinnacle Sets

Recursive characterizations of $\APS_d(m, n)$ via the bottom-exponent slice $\pi_0(P)$ and top
slice $\pi_{m-1}(P)$ with order-preserving standardization onto $[n] \setminus |\pi_0(P)|$ and
$[n] \setminus \bigcup_{j \ne m-1} |\pi_j(P)|$, together with the explicit $\pi_0$-fiber
equivalence `apsFinsetZeroSliceEquiv`, proved under standard Lean axioms.

## Main declarations

- `mem_apsFinset_iff_zeroSlice`, `mem_apsFinset_iff_zeroSlice_of_le`, `apsFinsetZeroSliceEquiv`,
  `apsFinsetZeroSliceEquiv_apply`, `card_apsFinset_zeroSlice_eq`.
- `mem_apsFinset_iff_topSlice`, `mem_apsFinset_iff_topSlice_of_le`.

## Source correspondence

Corresponds to Section 2.1 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 656–725, 751–760; `\label{thm: pinCharacter}`, `\label{cor:pinCharacter}`).
Both `\label{thm: pinCharacter}` and `\label{cor:pinCharacter}` require `#P ≤ d ∧ #P ≤ (n-1)/2`
(when `d` is unconstrained), pairwise norm disjointness across all slices `Fin m` including `i = 0`,
explicit order-preserving standardization onto the complementary coordinate set, and `2 ≤ m` in
`\label{thm: pinCharacter}`; counterexamples are proved in `SliceCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section RecursiveCharacterizations

private lemma card_wNormSet_eq_of_pairwise_disjoint {m n : ℕ} {P : Finset (WreathElem m n)}
    (hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) :
    (wNormSet P).card = P.card := by
  have hunion : wNormSet P = Finset.univ.biUnion fun i : Fin m ↦ wNormSet (piSlice i P) := by
    ext x; simp only [mem_wNormSet_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_piSlice_iff]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z.expOf, z, ⟨hz, rfl⟩, h⟩, fun ⟨_, z, ⟨hz, _⟩, h⟩ ↦ ⟨z, hz, h⟩⟩
  rw [hunion, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij), card_eq_sum_card_piSlice]
  exact Finset.sum_congr rfl fun i _ ↦ card_wNormSet_piSlice i P

private lemma injOn_coordOf_of_card_wNormSet_eq {m n : ℕ} {P : Finset (WreathElem m n)}
    (hcard : (wNormSet P).card = P.card) :
    Set.InjOn WreathElem.coordOf (P : Set (WreathElem m n)) := by
  rw [wNormSet_def] at hcard; exact Finset.card_image_iff.mp hcard

/-- Cardinality of `wNormSet (P \ piSlice i P)` when all slices have pairwise disjoint norm
sets. -/
theorem card_wNormSet_piSlice_rest_eq {m n : ℕ} (i : Fin m)
    {P : Finset (WreathElem m n)}
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (wNormSet (piSlice a P)) (wNormSet (piSlice b P))) :
    (wNormSet (P \ piSlice i P)).card = ∑ j ∈ Finset.univ.erase i, (piSlice j P).card := by
  have hunion : wNormSet (P \ piSlice i P) =
      (Finset.univ.erase i).biUnion fun j : Fin m ↦ wNormSet (piSlice j P) := by
    ext x; simp only [mem_wNormSet_iff, Finset.mem_sdiff, mem_piSlice_iff, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, not_and]
    exact ⟨fun ⟨z, ⟨hzP, hne⟩, h⟩ ↦ ⟨z.expOf, fun heq ↦ hne hzP heq, z, ⟨hzP, rfl⟩, h⟩,
      fun ⟨j, hj, z, ⟨hzP, he⟩, h⟩ ↦ ⟨z, ⟨hzP, fun _ heq ↦ hj (he.symm.trans heq)⟩, h⟩⟩
  rw [hunion, Finset.card_biUnion fun a _ b _ hab ↦ hdisj a b hab]
  exact Finset.sum_congr rfl fun j _ ↦ card_wNormSet_piSlice j P

private lemma standardizeElem_mk {m n : ℕ} (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (a : Fin m) (x : Fin n) (hx : (WreathElem.mk a x).coordOf ∉ S) (hx' : x ∉ S) :
    standardizeElem m n S k hk (WreathElem.mk a x) hx =
      WreathElem.mk a (subFinOrderIso n S k hk ⟨x, hx'⟩) := by
  have hm : 0 < m := a.pos
  rw [← WreathElem.mk_expOf_coordOf hm (standardizeElem m n S k hk (WreathElem.mk a x) hx),
    expOf_standardizeElem, coordOf_standardizeElem, WreathElem.expOf_mk hm]
  congr 1; exact congrArg (subFinOrderIso n S k hk) (Subtype.ext (WreathElem.coordOf_mk hm a x))

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    (i : Fin s.card) : (s.filter (· < s.orderEmbOfFin rfl i)).card = i.val := by
  have himg : s.filter (· < s.orderEmbOfFin rfl i) =
      (Finset.Iio i).image (s.orderEmbOfFin rfl) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]; constructor
    · rintro ⟨hz, hlt⟩; rcases (Finset.range_orderEmbOfFin s rfl).symm.subset hz with ⟨r, rfl⟩
      exact ⟨r, (s.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s rfl r, (s.orderEmbOfFin rfl).lt_iff_lt.mpr hr⟩
  rw [himg, Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective, Fin.card_Iio]

private lemma orderEmbOfFin_cast_apply {α : Type*} [LinearOrder α] {s : Finset α}
    {c₁ c₂ : ℕ} (hc₁ : s.card = c₁) (hc₂ : s.card = c₂) (a : Fin c₁) (b : Fin c₂)
    (hab : a.val = b.val) : s.orderEmbOfFin hc₁ a = s.orderEmbOfFin hc₂ b := by
  obtain rfl : c₁ = c₂ := hc₁.symm.trans hc₂; exact congrArg _ (Fin.ext hab)

private lemma orderEmbOfFin_sub_iso {α β : Type*} [LinearOrder α] [LinearOrder β]
    {P : α → Prop} (φ : {x : α // P x} ≃o β) (s : Finset α) (t : Finset β)
    {c : ℕ} (hs : s.card = c) (ht_card : t.card = c) (hP : ∀ x ∈ s, P x)
    (ht : ∀ i : Fin c,
      φ ⟨s.orderEmbOfFin hs i, hP _ (Finset.orderEmbOfFin_mem s hs i)⟩ ∈ t)
    (i : Fin c) :
    t.orderEmbOfFin ht_card i =
      φ ⟨s.orderEmbOfFin hs i, hP _ (Finset.orderEmbOfFin_mem s hs i)⟩ := by
  let e : Fin c ↪o β :=
    { toFun := fun j ↦ φ ⟨s.orderEmbOfFin hs j, hP _ (Finset.orderEmbOfFin_mem s hs j)⟩
      inj' := fun a b h ↦ (s.orderEmbOfFin hs).injective (by
        simpa using Subtype.ext_iff.mp (φ.injective h))
      map_rel_iff' := fun {a b} ↦ by
        change φ ⟨s.orderEmbOfFin hs a, _⟩ ≤ φ ⟨s.orderEmbOfFin hs b, _⟩ ↔ a ≤ b
        rw [φ.le_iff_le]; exact (s.orderEmbOfFin hs).le_iff_le }
  exact DFunLike.congr_fun (Finset.orderEmbOfFin_unique' (s := t) (f := e) ht_card ht).symm i

/-- Unified order/valley transport along standardization of a downward-closed subset `P₁ ⊆ P`
when `P = P₁ ∪ P₂` and every element of `P₁` lies strictly below every element of `P₂`. -/
private lemma standardize_partition_properties {m n : ℕ} {P P₁ P₂ : Finset (WreathElem m n)}
    (hunion : P₁ ∪ P₂ = P) (hdisj : Disjoint P₁ P₂) (hP_card : (wNormSet P).card = P.card)
    (hlt : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₂, z₁ < z₂)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (hS : S = wNormSet P₂) :
    let Q := standardizeFinset m n S k hk P₁
    Q.card = P₁.card ∧ (wNormSet Q).card = Q.card ∧ k = P₂.card ∧
    (∀ (i : Fin P.card), i.val < Q.card → P.orderEmbOfFin rfl i ∈ P₁) ∧
    (∀ (i : Fin P.card) (hi : i.val < Q.card) (hnot : (P.orderEmbOfFin rfl i).coordOf ∉ S),
      Q.orderEmbOfFin rfl ⟨i.val, hi⟩ =
        standardizeElem m n S k hk (P.orderEmbOfFin rfl i) hnot) ∧
    (∀ (j : Fin (n - P.card)) (j' : Fin ((n - k) - Q.card)) (_hj : j.val = j'.val)
       (hQ_card : (wNormSet Q).card = Q.card) (hnot : valleyCoord P hP_card j ∉ S),
      valleyCoord Q hQ_card j' = subFinOrderIso n S k hk ⟨valleyCoord P hP_card j, hnot⟩) := by
  have hsub₁ : P₁ ⊆ P := hunion ▸ Finset.subset_union_left
  have hsub₂ : P₂ ⊆ P := hunion ▸ Finset.subset_union_right
  have hinjP := injOn_coordOf_of_card_wNormSet_eq hP_card
  have hdisj_norm : Disjoint (wNormSet P₁) S := by
    rw [hS]; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases mem_wNormSet_iff.mp hx₁ with ⟨z₁, hz₁, rfl⟩
    rcases mem_wNormSet_iff.mp hx₂ with ⟨z₂, hz₂, heq⟩
    exact Finset.disjoint_left.mp hdisj hz₁ (hinjP (hsub₁ hz₁) (hsub₂ hz₂) heq.symm ▸ hz₂)
  have hk_eq : k = P₂.card := hk.symm.trans (by
    rw [hS, wNormSet_def, Finset.card_image_of_injOn (hinjP.mono hsub₂)])
  let Q := standardizeFinset m n S k hk P₁
  have hQ_card_eq : Q.card = P₁.card := card_standardizeFinset_of_disjoint hk hdisj_norm
  have hnot₁ : ∀ z ∈ P₁, z.coordOf ∉ S := fun z hz ↦
    Finset.disjoint_left.mp hdisj_norm (mem_wNormSet_iff.mpr ⟨z, hz, rfl⟩)
  have hQ_wNorm : (wNormSet Q).card = Q.card := by
    rw [wNormSet_def, Finset.card_image_of_injOn]; intro y₁ hy₁ y₂ hy₂ hcoord
    rcases (mem_standardizeFinset_iff hk).mp hy₁ with ⟨z₁, _, hz₁P, rfl⟩
    rcases (mem_standardizeFinset_iff hk).mp hy₂ with ⟨z₂, _, hz₂P, rfl⟩
    rw [coordOf_standardizeElem, coordOf_standardizeElem] at hcoord
    have hzeq := hinjP (hsub₁ hz₁P) (hsub₁ hz₂P)
      (congrArg Subtype.val ((subFinOrderIso n S k hk).injective hcoord))
    subst hzeq; rfl
  have horder_P : ∀ (i : Fin P.card) (hi : i.val < P₁.card),
      P.orderEmbOfFin rfl i = P₁.orderEmbOfFin rfl ⟨i.val, hi⟩ := fun i hi ↦ by
    let p := P₁.orderEmbOfFin rfl ⟨i.val, hi⟩
    rcases (Finset.range_orderEmbOfFin P rfl).symm.subset
      (hsub₁ (Finset.orderEmbOfFin_mem P₁ rfl ⟨i.val, hi⟩)) with ⟨r, hr⟩
    have hfilt_eq : P.filter (· < p) = P₁.filter (· < p) := by
      ext z; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hzP, hzp⟩; rcases Finset.mem_union.mp (hunion.symm ▸ hzP) with hz₁ | hz₂
        · exact ⟨hz₁, hzp⟩
        · exact absurd hzp (not_lt_of_gt (hlt p (Finset.orderEmbOfFin_mem P₁ rfl _) z hz₂))
      · rintro ⟨hz₁, hzp⟩; exact ⟨hsub₁ hz₁, hzp⟩
    have hr_val : r.val = i.val := by
      have h1 := card_filter_lt_orderEmbOfFin P r
      have h2 := card_filter_lt_orderEmbOfFin P₁ ⟨i.val, hi⟩
      rw [hr] at h1; rw [← h1, hfilt_eq, h2]
    obtain rfl : r = i := Fin.ext hr_val; exact hr
  have hmem_P₁ : ∀ (i : Fin P.card), i.val < Q.card → P.orderEmbOfFin rfl i ∈ P₁ := fun i hi ↦ by
    rw [horder_P i (hQ_card_eq ▸ hi)]; exact Finset.orderEmbOfFin_mem P₁ rfl _
  have horder_Q : ∀ (i : Fin P.card) (hi : i.val < Q.card)
      (hnot : (P.orderEmbOfFin rfl i).coordOf ∉ S), Q.orderEmbOfFin rfl ⟨i.val, hi⟩ =
        standardizeElem m n S k hk (P.orderEmbOfFin rfl i) hnot := fun i hi hnot ↦ by
    have hi₁ : i.val < P₁.card := hQ_card_eq ▸ hi
    rw [orderEmbOfFin_cast_apply rfl hQ_card_eq ⟨i.val, hi⟩ ⟨i.val, hi₁⟩ rfl,
      orderEmbOfFin_sub_iso (subAlphabetOrderIso m n S k hk) P₁ Q rfl hQ_card_eq hnot₁
        (fun t ↦ (mem_standardizeFinset_iff hk).mpr ⟨P₁.orderEmbOfFin rfl t,
          hnot₁ _ (Finset.orderEmbOfFin_mem P₁ rfl t), Finset.orderEmbOfFin_mem P₁ rfl t, rfl⟩)]
    exact congrArg (subAlphabetOrderIso m n S k hk) (Subtype.ext (horder_P i hi₁).symm)
  have hvalley : ∀ (j : Fin (n - P.card)) (j' : Fin ((n - k) - Q.card)) (_hj : j.val = j'.val)
      (hQ_card : (wNormSet Q).card = Q.card) (hnot : valleyCoord P hP_card j ∉ S),
      valleyCoord Q hQ_card j' = subFinOrderIso n S k hk ⟨valleyCoord P hP_card j, hnot⟩ := by
    intro j j' _hj hQ_card hnot
    have hP_card_eq : P.card = P₁.card + P₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hP_le_n : P.card ≤ n :=
      hP_card ▸ (Finset.card_le_univ (wNormSet P)).trans_eq (Fintype.card_fin n)
    have hdiff_eq : (n - k) - Q.card = n - P.card := by omega
    let V := Finset.univ \ wNormSet P; let VQ := Finset.univ \ wNormSet Q
    have hV_card : V.card = n - P.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hP_card]
    have hVQ_card : VQ.card = (n - k) - Q.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hQ_card]
    have hV_notS : ∀ x ∈ V, x ∉ S := fun x hx hxS ↦ by
      rw [hS] at hxS; rcases mem_wNormSet_iff.mp hxS with ⟨z, hz, rfl⟩
      exact (Finset.mem_sdiff.mp hx).2 (mem_wNormSet_iff.mpr ⟨z, hsub₂ hz, rfl⟩)
    have hj_rev : j.rev.val = j'.rev.val := by simp only [Fin.val_rev]; omega
    rw [valleyCoord_def, orderEmbOfFin_cast_apply hVQ_card (hVQ_card.trans hdiff_eq) j'.rev
        ⟨j.rev.val, by omega⟩ hj_rev.symm,
      orderEmbOfFin_sub_iso (subFinOrderIso n S k hk) V VQ hV_card (hVQ_card.trans hdiff_eq)
        hV_notS fun r ↦ by
          simp only [VQ, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [mem_wNormSet_standardizeFinset_iff hk]; rintro ⟨z, _, hzP, heq⟩
          exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem V hV_card r)).2
            (mem_wNormSet_iff.mpr ⟨z, hsub₁ hzP,
              Subtype.ext_iff.mp ((subFinOrderIso n S k hk).injective heq)⟩)]
    refine congrArg (subFinOrderIso n S k hk) (Subtype.ext ?_); dsimp only; rw [valleyCoord_def]
  exact ⟨hQ_card_eq, hQ_wNorm, hk_eq, hmem_P₁, horder_Q, hvalley⟩

private lemma standardize_valley_lt_peak_iff {m n : ℕ} (hm : 0 < m)
    {P P₁ P₂ : Finset (WreathElem m n)} (hunion : P₁ ∪ P₂ = P) (hdisj : Disjoint P₁ P₂)
    (hP_card : (wNormSet P).card = P.card) (hlt : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₂, z₁ < z₂)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (hS : S = wNormSet P₂)
    (hQ_card : (wNormSet (standardizeFinset m n S k hk P₁)).card =
      (standardizeFinset m n S k hk P₁).card)
    (i : Fin P.card) (hi : i.val < (standardizeFinset m n S k hk P₁).card)
    (hi1 : i.val + 1 < n - P.card)
    (hi1' : i.val + 1 < (n - k) - (standardizeFinset m n S k hk P₁).card) :
    WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord P hP_card ⟨i.val + 1, hi1⟩) < P.orderEmbOfFin rfl i ↔
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord (standardizeFinset m n S k hk P₁) hQ_card ⟨i.val + 1, hi1'⟩) <
        (standardizeFinset m n S k hk P₁).orderEmbOfFin rfl ⟨i.val, hi⟩ := by
  have hsub₂ : P₂ ⊆ P := hunion ▸ Finset.subset_union_right
  have hinjP := injOn_coordOf_of_card_wNormSet_eq hP_card
  rcases standardize_partition_properties hunion hdisj hP_card hlt S k hk hS with
    ⟨_, _, _, hmem_P₁, horder_Q, hvalley⟩
  have hv_notS : valleyCoord P hP_card ⟨i.val + 1, hi1⟩ ∉ S := by
    rw [hS]; rintro hmem; rcases mem_wNormSet_iff.mp hmem with ⟨z, hz, heq⟩
    exact valleyCoord_notMem_wNormSet P hP_card ⟨i.val + 1, hi1⟩
      (heq ▸ mem_wNormSet_iff.mpr ⟨z, hsub₂ hz, rfl⟩)
  have hp_notS : (P.orderEmbOfFin rfl i).coordOf ∉ S := by
    rw [hS]; rintro hmem; rcases mem_wNormSet_iff.mp hmem with ⟨z, hz, heq⟩
    exact Finset.disjoint_left.mp hdisj (hmem_P₁ i hi)
      ((hinjP (Finset.orderEmbOfFin_mem P rfl i) (hsub₂ hz) heq.symm) ▸ hz)
  have hmk_notS : (WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      (valleyCoord P hP_card ⟨i.val + 1, hi1⟩)).coordOf ∉ S := by
    rw [WreathElem.coordOf_mk hm]; exact hv_notS
  rw [← standardizeElem_lt_iff S k hk hmk_notS hp_notS,
    standardizeElem_mk S k hk _ _ hmk_notS hv_notS,
    ← hvalley ⟨i.val + 1, hi1⟩ ⟨i.val + 1, hi1'⟩ rfl hQ_card hv_notS, ← horder_Q i hi hp_notS]

private lemma standardize_mem_apsFinset_of_mem {m n d : ℕ} (hm : 0 < m)
    {P P₁ P₂ : Finset (WreathElem m n)} (hunion : P₁ ∪ P₂ = P) (hdisj : Disjoint P₁ P₂)
    (hlt : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₂, z₁ < z₂) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (hS : S = wNormSet P₂) (hP : P ∈ apsFinset m n d) :
    standardizeFinset m n S k hk P₁ ∈ apsFinset m (n - k) P₁.card := by
  let Q := standardizeFinset m n S k hk P₁; have hP_all := apsFinset_subset_apsAllFinset m n d hP
  have hP_card := card_wNormSet_of_mem_apsAllFinset hP_all
  rcases standardize_partition_properties hunion hdisj hP_card hlt S k hk hS with
    ⟨hQ_card_eq, hQ_wNorm, hk_eq, _, _, _⟩
  have hQc : Q.card = P₁.card := hQ_card_eq
  have hP_eq : P.card = P₁.card + P₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  by_cases hn : 0 < n - k
  · have h2P := two_mul_card_le_of_mem_apsAllFinset hP_all
    have hP1_le : 2 * P.card + 1 ≤ n := by have := card_le_of_mem_apsAllFinset hP_all; omega
    refine mem_apsFinset_iff.mpr ⟨hm, hQ_card_eq.le, interleavePerm hm Q hQ_wNorm (by omega),
      pin_interleavePerm_eq hm Q hQ_wNorm (by omega) fun i hi1 ↦ ?_⟩
    have hiP : i.val < P.card := by have : i.val < Q.card := i.isLt; omega
    have hi1_P : i.val + 1 < n - P.card := by omega
    have heq_lt := standardize_valley_lt_peak_iff hm hunion hdisj hP_card hlt S k hk hS
      hQ_wNorm ⟨i.val, hiP⟩ i.isLt hi1_P hi1
    rw [show (⟨(⟨i.val, hiP⟩ : Fin P.card).val, i.isLt⟩ : Fin Q.card) = i from Fin.ext rfl]
      at heq_lt
    exact heq_lt.mp (canonicalWitness_valley_lt_peak hm P hP_all ⟨i.val, hiP⟩ hi1_P)
  · have hn0 : n - k = 0 := Nat.eq_zero_of_not_pos hn
    have hQ0 : Q = ∅ := by ext y; rw [hn0] at y; exact Fin.elim0 y.coordOf
    change Q ∈ apsFinset m (n - k) P₁.card; rw [hQ0]; exact empty_mem_apsFinset hm

private lemma mem_apsFinset_of_standardize_mem {m n d : ℕ} (hm : 0 < m)
    {P P₁ P₂ : Finset (WreathElem m n)} (hunion : P₁ ∪ P₂ = P) (hdisj : Disjoint P₁ P₂)
    (hlt : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₂, z₁ < z₂)
    (hP₂_exp : ∀ z ∈ P₂, z.expOf < ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (hS : S = wNormSet P₂)
    (hcard_d : P.card ≤ d) (hcard_half : P.card ≤ (n - 1) / 2)
    (hdisj_all : ∀ i j : Fin m, i ≠ j →
      Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P)))
    (hQ_aps : standardizeFinset m n S k hk P₁ ∈ apsFinset m (n - k) P₁.card) :
    P ∈ apsFinset m n d := by
  let Q := standardizeFinset m n S k hk P₁
  have hQ_all := apsFinset_subset_apsAllFinset m (n - k) P₁.card hQ_aps
  have hP_card := card_wNormSet_eq_of_pairwise_disjoint hdisj_all
  rcases standardize_partition_properties hunion hdisj hP_card hlt S k hk hS with
    ⟨hQ_card_eq, hQ_wNorm, hk_eq, _, _, _⟩
  have hQc : Q.card = P₁.card := hQ_card_eq
  have hP_eq : P.card = P₁.card + P₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  by_cases hn : 0 < n
  · have h2P : 2 * P.card + 1 ≤ n := by omega
    refine mem_apsFinset_iff.mpr ⟨hm, hcard_d, interleavePerm hm P hP_card (by omega),
      pin_interleavePerm_eq hm P hP_card h2P fun i hi1 ↦ ?_⟩
    by_cases hi_Q : i.val < Q.card
    · have hi1' : i.val + 1 < (n - k) - Q.card := by omega
      exact (standardize_valley_lt_peak_iff hm hunion hdisj hP_card hlt S k hk hS hQ_wNorm
        i hi_Q hi1 hi1').mpr (canonicalWitness_valley_lt_peak hm Q hQ_all ⟨i.val, hi_Q⟩ hi1')
    · have hp_in_P₂ : P.orderEmbOfFin rfl i ∈ P₂ := by
        by_contra hp_not
        have hp_in_P₁ : P.orderEmbOfFin rfl i ∈ P₁ :=
          (Finset.mem_union.mp (hunion.symm ▸ Finset.orderEmbOfFin_mem P rfl i)).resolve_right
            hp_not
        have hsub : P.filter (· ≤ P.orderEmbOfFin rfl i) ⊆ P₁ := fun z hz ↦ by
          rcases Finset.mem_filter.mp hz with ⟨hzP, hle⟩
          rcases Finset.mem_union.mp (hunion.symm ▸ hzP) with hz₁ | hz₂
          · exact hz₁
          · exact absurd (lt_of_lt_of_le (hlt _ hp_in_P₁ z hz₂) hle) (lt_irrefl _)
        have himg_le : P.filter (· ≤ P.orderEmbOfFin rfl i) =
            (Finset.Iic i).image (P.orderEmbOfFin rfl) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]; constructor
          · rintro ⟨hzP, hle⟩
            rcases (Finset.range_orderEmbOfFin P rfl).symm.subset hzP with ⟨r, rfl⟩
            exact ⟨r, (P.orderEmbOfFin rfl).le_iff_le.mp hle, rfl⟩
          · rintro ⟨r, hri, rfl⟩
            exact ⟨Finset.orderEmbOfFin_mem P rfl r, (P.orderEmbOfFin rfl).le_iff_le.mpr hri⟩
        have hle_card := Finset.card_le_card hsub
        rw [himg_le, Finset.card_image_of_injective _ (P.orderEmbOfFin rfl).injective,
          Fin.card_Iic] at hle_card; omega
      conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm (P.orderEmbOfFin rfl i)]
      rw [WreathElem.mk_lt_mk_iff hm]; exact Or.inl (hP₂_exp _ hp_in_P₂)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
    have hP0 : P = ∅ := by ext z; exact Fin.elim0 z.coordOf
    rw [hP0]; exact empty_mem_apsFinset hm

/-- Recursive $\pi_0$-slice characterization (`\label{thm: pinCharacter}`, `Arxiv.tex` lines
656–690):
characterization of $\APS_d(m, n)$ for `2 ≤ m` via slice $\pi_0(P)$ and order-preserving
standardization of $P \setminus \pi_0(P)$ onto $[n] \setminus |\pi_0(P)|$. -/
theorem mem_apsFinset_iff_zeroSlice {m n d : ℕ} (hm2 : 2 ≤ m) (P : Finset (WreathElem m n)) :
    P ∈ apsFinset m n d ↔
      P.card ≤ d ∧ P.card ≤ (n - 1) / 2 ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
      standardizeFinset m n (wNormSet (piSlice ⟨0, by omega⟩ P))
          (piSlice ⟨0, by omega⟩ P).card (card_wNormSet_piSlice _ P)
          (P \ piSlice ⟨0, by omega⟩ P) ∈
        (apsFinset (m - 1) (n - (piSlice ⟨0, by omega⟩ P).card)
          (d - (piSlice ⟨0, by omega⟩ P).card)).image
            (psiFinsetLe (by omega : m - 1 ≤ m)) := by
  have hm : 0 < m := by omega
  have hm1 : 0 < m - 1 := by omega
  let i₀ : Fin m := ⟨0, hm⟩; let P₀ := piSlice i₀ P; let P₁ := P \ P₀
  let S := wNormSet P₀; let hk : S.card = P₀.card := card_wNormSet_piSlice i₀ P
  have hunion : P₁ ∪ P₀ = P := by
    ext z; simp only [P₁, P₀, Finset.mem_union, Finset.mem_sdiff, mem_piSlice_iff]; tauto
  have hlt : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₀, z₁ < z₂ := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [Finset.mem_sdiff, mem_piSlice_iff] at hz₁
    have hne : z₁.expOf.val ≠ 0 := fun h ↦ hz₁.2 ⟨hz₁.1, Fin.ext (by simpa [i₀] using h)⟩
    rw [WreathElem.lt_iff]
    exact Or.inl (Fin.lt_def.mpr (by rw [(mem_piSlice_iff.mp hz₂).2]; simp [i₀]; omega))
  have hQ_exp : ∀ y ∈ standardizeFinset m n S P₀.card hk P₁, m - (m - 1) ≤ y.expOf.val :=
    fun y hy ↦ by
      rcases (mem_standardizeFinset_iff hk).mp hy with ⟨z, _, hz₁, rfl⟩
      rw [expOf_standardizeElem]
      have hne : z.expOf.val ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hz₁).2
        (mem_piSlice_iff.mpr ⟨(Finset.mem_sdiff.mp hz₁).1, Fin.ext (by simpa [i₀] using h)⟩)
      omega
  have hP₀_exp : ∀ z ∈ P₀, z.expOf < ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := fun z hz ↦ by
    rw [(mem_piSlice_iff.mp hz).2]; exact Fin.mk_lt_mk.mpr (by omega)
  have hP_eq : P.card = P₁.card + P₀.card := by
    rw [← hunion, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
  constructor
  · intro hP; have hP_all := apsFinset_subset_apsAllFinset m n d hP
    have hcard_d : P.card ≤ d := (mem_apsFinset_iff.mp hP).2.1
    refine ⟨hcard_d, card_le_of_mem_apsAllFinset hP_all,
      fun _ _ hij ↦ disjoint_wNormSet_piSlice_of_mem_apsAllFinset hP_all hij, ?_⟩
    rw [image_apsFinset_psiFinsetLe hm1 (by omega : m - 1 ≤ m), Finset.mem_filter]
    exact ⟨apsFinset_mono (by omega : P₁.card ≤ d - P₀.card)
      (standardize_mem_apsFinset_of_mem hm hunion Finset.sdiff_disjoint hlt S P₀.card hk rfl hP),
      hQ_exp⟩
  · rintro ⟨hcard_d, hcard_half, hdisj_all, hQ_mem⟩
    rw [image_apsFinset_psiFinsetLe hm1 (by omega : m - 1 ≤ m), Finset.mem_filter] at hQ_mem
    have hP_card := card_wNormSet_eq_of_pairwise_disjoint hdisj_all
    have hQc_eq : (standardizeFinset m n S P₀.card hk P₁).card = P₁.card :=
      (standardize_partition_properties hunion Finset.sdiff_disjoint hP_card hlt S P₀.card hk
        rfl).1
    rcases mem_apsFinset_iff.mp hQ_mem.1 with ⟨hm', _, w, hw⟩
    exact mem_apsFinset_of_standardize_mem hm hunion Finset.sdiff_disjoint hlt hP₀_exp S P₀.card
      hk rfl hcard_d hcard_half hdisj_all (mem_apsFinset_iff.mpr ⟨hm', hQc_eq.le, w, hw⟩)

/-- Recursive $\pi_0$-slice characterization (`\label{thm: pinCharacter}`) assuming
`hd : d ≤ (n - 1) / 2`, where
`P.card ≤ (n - 1) / 2` follows automatically from `P.card ≤ d`. -/
theorem mem_apsFinset_iff_zeroSlice_of_le {m n d : ℕ} (hm2 : 2 ≤ m) (hd : d ≤ (n - 1) / 2)
    (P : Finset (WreathElem m n)) :
    P ∈ apsFinset m n d ↔
      P.card ≤ d ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
      standardizeFinset m n (wNormSet (piSlice ⟨0, by omega⟩ P))
          (piSlice ⟨0, by omega⟩ P).card (card_wNormSet_piSlice _ P)
          (P \ piSlice ⟨0, by omega⟩ P) ∈
        (apsFinset (m - 1) (n - (piSlice ⟨0, by omega⟩ P).card)
          (d - (piSlice ⟨0, by omega⟩ P).card)).image
            (psiFinsetLe (by omega : m - 1 ≤ m)) := by
  rw [mem_apsFinset_iff_zeroSlice hm2 P]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, h1.trans hd, h3, h4⟩⟩

private lemma standardizeFinset_mem_image_congr {m n d : ℕ} (hm2 : 2 ≤ m)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : S₁.card = k₁) (h₂ : S₂.card = k₂) (A : Finset (WreathElem m n))
    (hmem : standardizeFinset m n S₁ k₁ h₁ A ∈
      (apsFinset (m - 1) (n - k₁) (d - k₁)).image (psiFinsetLe (by omega : m - 1 ≤ m))) :
    standardizeFinset m n S₂ k₂ h₂ A ∈
      (apsFinset (m - 1) (n - k₂) (d - k₂)).image (psiFinsetLe (by omega : m - 1 ≤ m)) := by
  subst hS; subst hk; exact hmem

private lemma apsFinsetZeroSlice_toFun_mem {m n d : ℕ} (hm2 : 2 ≤ m)
    (S : Finset (Fin n)) {P : Finset (WreathElem m n)} (hP : P ∈ apsFinset m n d)
    (hSw : wNormSet (piSlice ⟨0, by omega⟩ P) = S) :
    psiPreimageLe (by omega : m - 1 ≤ m)
        (standardizeFinset m n S S.card rfl (P \ piSlice ⟨0, by omega⟩ P)) ∈
      apsFinset (m - 1) (n - S.card) (d - S.card) := by
  have hmem := ((mem_apsFinset_iff_zeroSlice hm2 P).mp hP).2.2.2
  have hck : (piSlice ⟨0, by omega⟩ P).card = S.card := by rw [← hSw, card_wNormSet_piSlice]
  rcases Finset.mem_image.mp (standardizeFinset_mem_image_congr (d := d) hm2 hSw hck
    (card_wNormSet_piSlice _ P) rfl (P \ piSlice ⟨0, by omega⟩ P) hmem) with ⟨R, hR, heq⟩
  rw [← heq, psiPreimageLe_psiFinsetLe]; exact hR

private lemma zeroSlice_inv_parts {m n : ℕ} (hm : 0 < m) (hle : m - 1 ≤ m)
    (S : Finset (Fin n)) (R : Finset (WreathElem (m - 1) (n - S.card))) :
    let P₀ : Finset (WreathElem m n) := S.image (WreathElem.mk ⟨0, hm⟩)
    let Q := psiFinsetLe hle R
    let P₁ : Finset (WreathElem m n) :=
      Q.image fun y ↦ ((subAlphabetOrderIso m n S S.card rfl).symm y).1
    piSlice ⟨0, hm⟩ (P₀ ∪ P₁) = P₀ ∧ Disjoint P₀ P₁ ∧
    wNormSet P₀ = S ∧ (∀ z ∈ P₁, z.coordOf ∉ S) ∧
    standardizeFinset m n S S.card rfl P₁ = Q ∧ P₀.card = S.card ∧ P₁.card = Q.card := by
  let P₀ : Finset (WreathElem m n) := S.image (WreathElem.mk ⟨0, hm⟩)
  let Q := psiFinsetLe hle R
  let P₁ : Finset (WreathElem m n) :=
    Q.image fun y ↦ ((subAlphabetOrderIso m n S S.card rfl).symm y).1
  have hP₁_notS : ∀ z ∈ P₁, z.coordOf ∉ S := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
    exact ((subAlphabetOrderIso m n S S.card rfl).symm y).2
  have hdisj : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun z hz₀ hz₁ ↦ by
    rcases Finset.mem_image.mp hz₀ with ⟨x, hx, rfl⟩
    exact hP₁_notS _ hz₁ (by rw [WreathElem.coordOf_mk hm]; exact hx)
  have hpi₀ : piSlice ⟨0, hm⟩ (P₀ ∪ P₁) = P₀ := by
    ext z; simp only [mem_piSlice_iff, Finset.mem_union]
    refine ⟨fun ⟨hz, hexp⟩ ↦ hz.resolve_right fun hz₁ ↦ ?_, fun hz₀ ↦ ⟨Or.inl hz₀, ?_⟩⟩
    · rcases Finset.mem_image.mp hz₁ with ⟨y, hy, rfl⟩
      rcases mem_psiFinsetLe_iff.mp hy with ⟨u, _, rfl⟩
      have hstd : (standardizeElem m n S S.card rfl
          ((subAlphabetOrderIso m n S S.card rfl).symm (WreathElem.psiEmbLe hle u)).1
          ((subAlphabetOrderIso m n S S.card rfl).symm (WreathElem.psiEmbLe hle u)).2).expOf =
          (WreathElem.psiEmbLe hle u).expOf := by
        rw [standardizeElem_def]; exact congrArg WreathElem.expOf
          ((subAlphabetOrderIso m n S S.card rfl).apply_symm_apply (WreathElem.psiEmbLe hle u))
      rw [expOf_standardizeElem, WreathElem.expOf_psiEmbLe, hexp] at hstd
      have hv := congrArg Fin.val hstd; dsimp only at hv; omega
    · rcases Finset.mem_image.mp hz₀ with ⟨x, _, rfl⟩; exact WreathElem.expOf_mk hm _ _
  have hw₀ : wNormSet P₀ = S := by
    ext x; simp only [mem_wNormSet_iff, P₀, Finset.mem_image]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [WreathElem.coordOf_mk hm]
    · intro hx; exact ⟨WreathElem.mk ⟨0, hm⟩ x, ⟨x, hx, rfl⟩, WreathElem.coordOf_mk hm _ _⟩
  have hstd : standardizeFinset m n S S.card rfl P₁ = Q := by
    ext y; rw [mem_standardizeFinset_iff rfl]; constructor
    · rintro ⟨z, hz, hz₁, rfl⟩
      rcases Finset.mem_image.mp hz₁ with ⟨w, hw, hzw⟩
      have hs : (⟨z, hz⟩ : {u : WreathElem m n // u.coordOf ∉ S}) =
          (subAlphabetOrderIso m n S S.card rfl).symm w := Subtype.ext hzw.symm
      rwa [standardizeElem_def, hs, (subAlphabetOrderIso m n S S.card rfl).apply_symm_apply]
    · intro hy; let u := (subAlphabetOrderIso m n S S.card rfl).symm y
      exact ⟨u.1, u.2, Finset.mem_image.mpr ⟨y, hy, rfl⟩, by
        rw [standardizeElem_def]; exact (subAlphabetOrderIso m n S S.card rfl).apply_symm_apply y⟩
  exact ⟨hpi₀, hdisj, hw₀, hP₁_notS, hstd,
    Finset.card_image_of_injective S fun _ _ h ↦ (WreathElem.mk_eq_mk_iff.mp h).2,
    Finset.card_image_of_injective Q fun _ _ h ↦
      (subAlphabetOrderIso m n S S.card rfl).symm.injective (Subtype.ext h)⟩

private lemma apsFinsetZeroSliceInv_mem {m n d : ℕ} (hm2 : 2 ≤ m) (hd : 2 * d + 1 ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ d)
    {R : Finset (WreathElem (m - 1) (n - S.card))}
    (hR : R ∈ apsFinset (m - 1) (n - S.card) (d - S.card)) :
    let P₀ : Finset (WreathElem m n) := S.image (WreathElem.mk ⟨0, by omega⟩)
    let Q := psiFinsetLe (by omega : m - 1 ≤ m) R
    let P₁ : Finset (WreathElem m n) :=
      Q.image fun y ↦ ((subAlphabetOrderIso m n S S.card rfl).symm y).1
    (P₀ ∪ P₁) ∈ apsFinset m n d ∧ wNormSet (piSlice ⟨0, by omega⟩ (P₀ ∪ P₁)) = S := by
  have hm : 0 < m := by omega
  let P₀ : Finset (WreathElem m n) := S.image (WreathElem.mk ⟨0, hm⟩)
  let Q := psiFinsetLe (by omega : m - 1 ≤ m) R
  let P₁ : Finset (WreathElem m n) :=
    Q.image fun y ↦ ((subAlphabetOrderIso m n S S.card rfl).symm y).1
  let P := P₀ ∪ P₁
  rcases zeroSlice_inv_parts hm (by omega : m - 1 ≤ m) S R with
    ⟨hpi₀, hdisj_P₀₁, hw₀, hP₁_notS, hstd_P₁, hP₀_card, hP₁_card⟩
  have hcard_P : P.card ≤ d := by
    have hR_le : R.card ≤ d - S.card := (mem_apsFinset_iff.mp hR).2.1
    rw [Finset.card_union_of_disjoint hdisj_P₀₁, hP₀_card, hP₁_card, card_psiFinsetLe]; omega
  have hQ_all := apsFinset_subset_apsAllFinset m (n - S.card) (d - S.card)
    (psiFinsetLe_mem_apsFinset (by omega : m - 1 ≤ m) hR)
  have hsdiff_P : P \ piSlice ⟨0, hm⟩ P = P₁ := by
    rw [hpi₀]; exact Finset.union_sdiff_cancel_left hdisj_P₀₁
  have hstd_P : standardizeFinset m n S S.card rfl (P \ piSlice ⟨0, hm⟩ P) = Q := by
    rw [hsdiff_P, hstd_P₁]
  have hdisj_slices : ∀ i j : Fin m, i ≠ j →
      Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P)) := by
    intro i j hij
    have hnot_zero : ∀ k : Fin m, k ≠ ⟨0, hm⟩ →
        Disjoint (wNormSet (piSlice ⟨0, hm⟩ P)) (wNormSet (piSlice k P)) := fun k hk0 ↦ by
      rw [hpi₀, hw₀]; refine Finset.disjoint_left.mpr fun x hxS hxk ↦ ?_
      rcases mem_wNormSet_iff.mp hxk with ⟨z, hz, rfl⟩
      rcases mem_piSlice_iff.mp hz with ⟨hzP, hez⟩
      rcases Finset.mem_union.mp hzP with hz₀ | hz₁
      · rcases Finset.mem_image.mp hz₀ with ⟨u, _, rfl⟩
        exact hk0 (Fin.ext (by rw [← hez, WreathElem.expOf_mk hm]))
      · exact hP₁_notS z hz₁ hxS
    by_cases hi0 : i = ⟨0, hm⟩
    · subst hi0; exact hnot_zero j hij.symm
    · by_cases hj0 : j = ⟨0, hm⟩
      · subst hj0; exact (hnot_zero i hi0).symm
      · have hpi_eq : ∀ k : Fin m, k ≠ ⟨0, hm⟩ →
            piSlice k P = piSlice k (P \ piSlice ⟨0, hm⟩ P) := fun k hk0 ↦ by
          ext z; simp only [mem_piSlice_iff, Finset.mem_sdiff]; constructor
          · rintro ⟨hzP, hez⟩; exact ⟨⟨hzP, fun hm' ↦ hk0 (hez.symm.trans hm'.2)⟩, hez⟩
          · rintro ⟨⟨hzP, _⟩, hez⟩; exact ⟨hzP, hez⟩
        have hdisj_Q := disjoint_wNormSet_piSlice_of_mem_apsAllFinset hQ_all hij
        refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
        rw [hpi_eq i hi0] at hxi; rw [hpi_eq j hj0] at hxj
        rcases mem_wNormSet_iff.mp hxi with ⟨z₁, hz₁, rfl⟩
        rcases mem_wNormSet_iff.mp hxj with ⟨z₂, hz₂, hcoord⟩
        have hnot₁ : z₁.coordOf ∉ S := hP₁_notS z₁ <| by
          have hz₁s := (mem_piSlice_iff.mp hz₁).1; rwa [hsdiff_P] at hz₁s
        have hy₁ : subFinOrderIso n S S.card rfl ⟨z₁.coordOf, hnot₁⟩ ∈ wNormSet (piSlice i Q) := by
          rw [← hstd_P, piSlice_standardizeFinset, mem_wNormSet_standardizeFinset_iff rfl]
          exact ⟨z₁, hnot₁, hz₁, rfl⟩
        have hy₂ : subFinOrderIso n S S.card rfl ⟨z₁.coordOf, hnot₁⟩ ∈ wNormSet (piSlice j Q) := by
          rw [← hstd_P, piSlice_standardizeFinset, mem_wNormSet_standardizeFinset_iff rfl]
          exact ⟨z₂, hcoord ▸ hnot₁, hz₂,
            congrArg (subFinOrderIso n S S.card rfl) (Subtype.ext hcoord)⟩
        exact Finset.disjoint_left.mp hdisj_Q hy₁ hy₂
  have hck : (piSlice ⟨0, hm⟩ P).card = S.card := by rw [hpi₀, hP₀_card]
  have hmem_std := standardizeFinset_mem_image_congr (d := d) hm2 (by rw [hpi₀, hw₀]) hck.symm rfl
    (card_wNormSet_piSlice _ P) (P \ piSlice ⟨0, hm⟩ P)
    (by rw [hstd_P]; exact Finset.mem_image.mpr ⟨R, hR, rfl⟩)
  exact ⟨(mem_apsFinset_iff_zeroSlice hm2 P).mpr
    ⟨hcard_P, by omega, hdisj_slices, hmem_std⟩, by rw [hpi₀, hw₀]⟩

/-- Explicit fiber bijection for the $\pi_0$-recursion (`Arxiv.tex` lines 656–690, 751–760):
for `2 ≤ m`, `2 * d + 1 ≤ n`, and `S : Finset (Fin n)` with `S.card ≤ d`, the admissible pinnacle
sets $P \in \APS_d(m, n)$ with $|\pi_0(P)| = S$ are in canonical bijection with
$\APS_{d - \#S}(m - 1, n - \#S)$. -/
noncomputable def apsFinsetZeroSliceEquiv {m n d : ℕ} (hm2 : 2 ≤ m) (hd : 2 * d + 1 ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ d) :
    {P : Finset (WreathElem m n) // P ∈ apsFinset m n d ∧ wNormSet (piSlice ⟨0, by omega⟩ P) = S} ≃
      apsFinset (m - 1) (n - S.card) (d - S.card) where
  toFun P :=
    ⟨psiPreimageLe (by omega : m - 1 ≤ m)
        (standardizeFinset m n S S.card rfl (P.1 \ piSlice ⟨0, by omega⟩ P.1)),
      by exact apsFinsetZeroSlice_toFun_mem hm2 S P.2.1 P.2.2⟩
  invFun R :=
    ⟨S.image (WreathElem.mk ⟨0, by omega⟩) ∪
        (psiFinsetLe (by omega : m - 1 ≤ m) R.1).image
          fun y ↦ ((subAlphabetOrderIso m n S S.card rfl).symm y).1,
      by exact apsFinsetZeroSliceInv_mem hm2 hd S hS R.2⟩
  left_inv P := by
    have hm : 0 < m := by omega
    rcases P with ⟨P, hP, hSw⟩; apply Subtype.ext; dsimp only
    let P₀ := piSlice ⟨0, hm⟩ P; have hP_all := apsFinset_subset_apsAllFinset m n d hP
    have hnotS : ∀ z ∈ P \ P₀, z.coordOf ∉ S := fun z hz hzx ↦ by
      rw [← hSw] at hzx; rcases mem_wNormSet_iff.mp hzx with ⟨z₂, hz₂, heq⟩
      exact (Finset.mem_sdiff.mp hz).2 ((injOn_coordOf_of_mem_apsAllFinset hP_all
        (Finset.mem_sdiff.mp hz).1 (mem_piSlice_iff.mp hz₂).1 heq.symm) ▸ hz₂)
    have hexp_ge : ∀ y ∈ standardizeFinset m n S S.card rfl (P \ P₀),
        m - (m - 1) ≤ y.expOf.val := fun y hy ↦ by
      rcases (mem_standardizeFinset_iff rfl).mp hy with ⟨z, _, hz, rfl⟩
      rw [expOf_standardizeElem]
      have hne : z.expOf ≠ ⟨0, hm⟩ := fun heq ↦ (Finset.mem_sdiff.mp hz).2
        (mem_piSlice_iff.mpr ⟨(Finset.mem_sdiff.mp hz).1, heq⟩)
      have hv : z.expOf.val ≠ 0 := fun h ↦ hne (Fin.ext h); omega
    rw [psiFinsetLe_psiPreimageLe_eq (by omega) hexp_ge]
    have hleft : S.image (WreathElem.mk ⟨0, hm⟩) = P₀ := by
      ext z; simp only [Finset.mem_image]; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hSw] at hx; rcases mem_wNormSet_iff.mp hx with ⟨w, hw, hwx⟩
        have hweq : w = WreathElem.mk ⟨0, hm⟩ x := by
          rw [← WreathElem.mk_expOf_coordOf hm w, (mem_piSlice_iff.mp hw).2, hwx]
        rwa [← hweq]
      · intro hz; refine ⟨z.coordOf, ?_, ?_⟩
        · rw [← hSw]; exact mem_wNormSet_iff.mpr ⟨z, hz, rfl⟩
        · rw [← (mem_piSlice_iff.mp hz).2, WreathElem.mk_expOf_coordOf hm z]
    have hright : (standardizeFinset m n S S.card rfl (P \ P₀)).image
        (fun y ↦ ((subAlphabetOrderIso m n S S.card rfl).symm y).1) = P \ P₀ := by
      ext z; simp only [Finset.mem_image, mem_standardizeFinset_iff rfl]; constructor
      · rintro ⟨_, ⟨w, hw, hwP, rfl⟩, hzw⟩
        rw [standardizeElem_def, (subAlphabetOrderIso m n S S.card rfl).symm_apply_apply] at hzw
        rwa [← hzw]
      · intro hz; refine ⟨standardizeElem m n S S.card rfl z (hnotS z hz),
          ⟨z, hnotS z hz, hz, rfl⟩, ?_⟩
        rw [standardizeElem_def, (subAlphabetOrderIso m n S S.card rfl).symm_apply_apply]
    rw [hleft, hright]; exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  right_inv R := by
    have hm : 0 < m := by omega
    apply Subtype.ext; dsimp only
    rcases zeroSlice_inv_parts hm (by omega : m - 1 ≤ m) S R.1 with
      ⟨hpi₀, hdisj, _, _, hstd, _, _⟩
    rw [hpi₀, Finset.union_sdiff_cancel_left hdisj, hstd, psiPreimageLe_psiFinsetLe]

@[simp] theorem apsFinsetZeroSliceEquiv_apply {m n d : ℕ} (hm2 : 2 ≤ m) (hd : 2 * d + 1 ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ d)
    (P : {P : Finset (WreathElem m n) //
      P ∈ apsFinset m n d ∧ wNormSet (piSlice ⟨0, by omega⟩ P) = S}) :
    (apsFinsetZeroSliceEquiv hm2 hd S hS P).1 =
      psiPreimageLe (by omega : m - 1 ≤ m)
        (standardizeFinset m n S S.card rfl (P.1 \ piSlice ⟨0, by omega⟩ P.1)) := rfl

/-- Cardinality of the $\pi_0$-fiber of $\APS_d(m, n)$ at norm set $S$ equals
`#(apsFinset (m - 1) (n - S.card) (d - S.card))`. -/
theorem card_apsFinset_zeroSlice_eq {m n d : ℕ} (hm2 : 2 ≤ m) (hd : 2 * d + 1 ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ d) :
    Fintype.card {P : Finset (WreathElem m n) //
        P ∈ apsFinset m n d ∧ wNormSet (piSlice ⟨0, by omega⟩ P) = S} =
      (apsFinset (m - 1) (n - S.card) (d - S.card)).card := by
  rw [← Fintype.card_coe (apsFinset (m - 1) (n - S.card) (d - S.card))]
  exact Fintype.card_congr (apsFinsetZeroSliceEquiv hm2 hd S hS)

/-- Recursive $\pi_{m-1}$-slice characterization (`\label{cor:pinCharacter}`, `Arxiv.tex` lines
694–725):
characterization of $\APS_d(m, n)$ for `0 < m` via slice $\pi_{m-1}(P)$ and order-preserving
standardization onto $[n] \setminus \bigcup_{j \ne m-1} |\pi_j(P)|$. -/
theorem mem_apsFinset_iff_topSlice {m n d : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n)) :
    P ∈ apsFinset m n d ↔
      P.card ≤ d ∧ P.card ≤ (n - 1) / 2 ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
      ∃ hk : (wNormSet (P \ piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P)).card =
          ∑ j ∈ Finset.univ.erase ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, (piSlice j P).card,
        standardizeFinset m n (wNormSet (P \ piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P))
            _ hk (piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P) ∈
          (apsFinset 1 (n - ∑ j ∈ Finset.univ.erase ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
            (piSlice j P).card) (piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P).card).image
              (psiFinsetLe hm) := by
  let iTop : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let P₁ := piSlice iTop P; let P₂ := P \ P₁
  let S := wNormSet P₂; let kRest := ∑ j ∈ Finset.univ.erase iTop, (piSlice j P).card
  have hunion : P₁ ∪ P₂ = P := by
    ext z; simp only [P₁, P₂, Finset.mem_union, Finset.mem_sdiff, mem_piSlice_iff]; tauto
  have hP₂_exp : ∀ z ∈ P₂, z.expOf < iTop := fun z hz ↦ by
    have hne : z.expOf ≠ iTop := fun heq ↦
      (Finset.mem_sdiff.mp hz).2 (mem_piSlice_iff.mpr ⟨(Finset.mem_sdiff.mp hz).1, heq⟩)
    have hlt := z.expOf.isLt; have hv : z.expOf.val ≠ m - 1 := fun h ↦ hne (Fin.ext h)
    exact Fin.lt_def.mpr (by dsimp only [iTop]; omega)
  have hlt : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₂, z₁ < z₂ := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [WreathElem.lt_iff]; exact Or.inl ((mem_piSlice_iff.mp hz₁).2 ▸ hP₂_exp z₂ hz₂)
  constructor
  · intro hP
    have hP_all := apsFinset_subset_apsAllFinset m n d hP
    have hdisj_all : ∀ i j : Fin m, i ≠ j →
        Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P)) :=
      fun _ _ hij ↦ disjoint_wNormSet_piSlice_of_mem_apsAllFinset hP_all hij
    have hk := card_wNormSet_piSlice_rest_eq iTop hdisj_all
    refine ⟨(mem_apsFinset_iff.mp hP).2.1, card_le_of_mem_apsAllFinset hP_all, hdisj_all, hk, ?_⟩
    rw [image_apsFinset_psiFinsetLe Nat.one_pos hm, Finset.mem_filter]
    refine ⟨standardize_mem_apsFinset_of_mem hm hunion disjoint_sdiff_self_right hlt S kRest
        hk rfl hP, fun y hy ↦ ?_⟩
    rcases (mem_standardizeFinset_iff hk).mp hy with ⟨z, _, hz₁, rfl⟩
    rw [expOf_standardizeElem, (mem_piSlice_iff.mp hz₁).2]
  · rintro ⟨hcard_d, hcard_half, hdisj_all, hk, hQ_mem⟩
    rw [image_apsFinset_psiFinsetLe Nat.one_pos hm, Finset.mem_filter] at hQ_mem
    exact mem_apsFinset_of_standardize_mem hm hunion disjoint_sdiff_self_right hlt hP₂_exp S
      kRest hk rfl hcard_d hcard_half hdisj_all hQ_mem.1

/-- Recursive $\pi_{m-1}$-slice characterization (`\label{cor:pinCharacter}`) assuming
`hd : d ≤ (n - 1) / 2`. -/
theorem mem_apsFinset_iff_topSlice_of_le {m n d : ℕ} (hm : 0 < m) (hd : d ≤ (n - 1) / 2)
    (P : Finset (WreathElem m n)) :
    P ∈ apsFinset m n d ↔
      P.card ≤ d ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
      ∃ hk : (wNormSet (P \ piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P)).card =
          ∑ j ∈ Finset.univ.erase ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, (piSlice j P).card,
        standardizeFinset m n (wNormSet (P \ piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P))
            _ hk (piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P) ∈
          (apsFinset 1 (n - ∑ j ∈ Finset.univ.erase ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
            (piSlice j P).card) (piSlice ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ P).card).image
              (psiFinsetLe hm) := by
  rw [mem_apsFinset_iff_topSlice hm P]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, h1.trans hd, h3, h4⟩⟩

end RecursiveCharacterizations

end Papers.arxiv_2510_03580
