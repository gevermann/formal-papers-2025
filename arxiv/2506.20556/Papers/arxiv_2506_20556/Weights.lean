module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice
public import Papers.arxiv_2506_20556.Defs

/-!
# Maximal-Weight Characterizations and Technical Weight Bounds

Weight characterizations for maximal independent sets of 2-flag opposition graphs and
inclusion-exclusion lower-weight bounds for independent sets of `twoFlagGraph V 1 (n - 3)`
(Philipp Heering, arXiv:2506.20556v1):

1. **Combinatorial helpers**: finite-set characterization of `Maximal G.IsIndepSet` on a
   `SimpleGraph` and the triangle-or-star dichotomy for `2`-uniform intersecting set families
   (`card_le_three_or_isStar_of_sized_two_intersecting`).
2. **Upper-set weights under maximality**: criterion for `upperWeight ℱ B = b.choose a` in a
   maximal independent set `ℱ` of `twoFlagGraph V a b`, the weight-gap bound
   `upperWeight ℱ B ≤ b.choose a - (Fintype.card V - b).choose a` below maximum weight, and the
   `n - 3` or `≤ n - 6` dichotomy for `(a, b) = (1, n - 3)`.
3. **Lower-set weights for `(1, n - 3)`**: exact count `(Fintype.card V - 4).choose 2` of
   2-flags with a fixed singleton lower set `A` adjacent to a given `f'` with `Disjoint A f'.upper`,
   characterization of maximum lower weight `(Fintype.card V - 1).choose 3`, and the weight-gap
   bound below maximum weight.
4. **Technical lower-weight bounds for `(1, n - 3)`**: inclusion-exclusion bounds on missing
   2-flags over a singleton lower set `A` from two flags sharing their lower set, from a single
   upper set of arbitrary weight `upperWeight ℱ B₁`, from one or two upper sets of maximum weight
   `n - 3`, and from a star of upper sets of maximum weight `n - 3`.

## Main declarations

- **Graph & set-family helpers**: `maximal_isIndepSet_iff`,
  `mem_of_maximal_isIndepSet`,
  `card_le_three_or_isStar_of_sized_two_intersecting`.
- **Upper-set weights under maximality**:
  `TwoFlag.upperWeight_eq_choose_iff_not_disjoint_or_union_ne`,
  `TwoFlag.upperWeight_eq_choose_iff_not_areOppositeSets`,
  `TwoFlag.upperWeight_le_choose_sub_of_lt`,
  `TwoFlag.upperWeight_eq_or_le_sub_six`.
- **Lower-set weights for `(1, n - 3)`**:
  `TwoFlag.lowerWeight_add_card_notMem_three`,
  `TwoFlag.lowerWeight_eq_choose_three_iff`,
  `TwoFlag.card_filter_lower_eq_and_adj`,
  `TwoFlag.lowerWeight_eq_choose_three_iff_forall_subset`,
  `TwoFlag.le_card_notMem_of_lowerWeight_lt`,
  `TwoFlag.lowerWeight_le_choose_three_sub_of_lt`.
- **Technical lower-weight bounds for `(1, n - 3)`**:
  `TwoFlag.le_card_notMem_of_eq_lower_card_compl_two`,
  `TwoFlag.lowerWeight_le_of_eq_lower_card_compl_two`,
  `TwoFlag.le_card_notMem_of_disjoint_lower_upper`,
  `TwoFlag.le_card_notMem_of_max_upperWeight`,
  `TwoFlag.lowerWeight_le_of_max_upperWeight`,
  `TwoFlag.le_card_notMem_of_two_max_upperWeight`,
  `TwoFlag.lowerWeight_le_of_two_max_upperWeight`,
  `TwoFlag.le_card_notMem_of_star_max_upperWeight_of_three_le`,
  `TwoFlag.le_card_notMem_of_star_max_upperWeight`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 2.1, `\label{L: weight}` (Lemma 2.4, lines 210–222):
  `TwoFlag.upperWeight_eq_choose_iff_not_areOppositeSets` and
  `TwoFlag.upperWeight_eq_choose_iff_not_disjoint_or_union_ne`.
- Section 2.1, `\label{L: weight B gap}` (Lemma 2.5, lines 227–243) and line 247:
  `TwoFlag.upperWeight_le_choose_sub_of_lt` and
  `TwoFlag.upperWeight_eq_or_le_sub_six`.
- Section 2.1, `\label{L: weight-A}` (Lemma 2.7, lines 258–268):
  `TwoFlag.card_filter_lower_eq_and_adj`,
  `TwoFlag.lowerWeight_eq_choose_three_iff_forall_subset`,
  `TwoFlag.le_card_notMem_of_lowerWeight_lt`, and
  `TwoFlag.lowerWeight_le_choose_three_sub_of_lt`.
- Section 5, `\label{L: technical weight}` (Lemma 5.1, lines 473–486):
  `TwoFlag.le_card_notMem_of_eq_lower_card_compl_two` and
  `TwoFlag.lowerWeight_le_of_eq_lower_card_compl_two`.
- Section 5, `\label{L: technical weight 2}` (Lemma 5.2, lines 491–510) and lines 608–612:
  `TwoFlag.le_card_notMem_of_disjoint_lower_upper`,
  `TwoFlag.le_card_notMem_of_max_upperWeight`,
  `TwoFlag.lowerWeight_le_of_max_upperWeight`,
  `TwoFlag.le_card_notMem_of_two_max_upperWeight`, and
  `TwoFlag.lowerWeight_le_of_two_max_upperWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

open Finset SimpleGraph

/-! ### 1. Maximal Independent Sets and 2-Uniform Intersecting Families -/

section MaximalIndepSet

variable {α : Type*}

/-- A finite vertex set `ℱ` is a maximal independent set of `G` if and only if `ℱ` is independent
and every vertex outside `ℱ` is adjacent to at least one vertex in `ℱ`. -/
theorem maximal_isIndepSet_iff (G : SimpleGraph α) (ℱ : Finset α) :
    Maximal G.IsIndepSet (ℱ : Set α) ↔
      G.IsIndepSet (ℱ : Set α) ∧ ∀ w ∉ ℱ, ∃ u ∈ ℱ, G.Adj u w := by
  constructor
  · intro hmax
    refine ⟨hmax.prop, fun w hw ↦ ?_⟩
    by_contra! hno
    have hind' : G.IsIndepSet (insert w (ℱ : Set α)) := by
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxℱ <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyℱ
      · exact False.elim (hxy rfl)
      · exact fun hadj ↦ hno y hyℱ hadj.symm
      · exact hno x hxℱ
      · exact hmax.prop hxℱ hyℱ hxy
    exact hw (hmax.2 hind' (Set.subset_insert w _) (Set.mem_insert w _))
  · rintro ⟨hind, hdom⟩
    refine ⟨hind, fun T hT hsub w hwT ↦ ?_⟩
    by_contra hwℱ
    obtain ⟨u, huℱ, hadj⟩ := hdom w hwℱ
    exact hT (hsub huℱ) hwT (G.ne_of_adj hadj) hadj

/-- In a maximal independent set `ℱ`, any vertex `w` non-adjacent to all vertices of `ℱ` belongs
to `ℱ`. -/
theorem mem_of_maximal_isIndepSet {G : SimpleGraph α} {ℱ : Finset α}
    (hmax : Maximal G.IsIndepSet (ℱ : Set α)) {w : α} (h : ∀ u ∈ ℱ, ¬ G.Adj u w) : w ∈ ℱ := by
  by_contra hw
  obtain ⟨u, hu, hadj⟩ := ((maximal_isIndepSet_iff G ℱ).mp hmax).2 w hw
  exact h u hu hadj

end MaximalIndepSet

section SizedTwoIntersecting

private lemma mem_other_of_not_disjoint_pair {α : Type*} [DecidableEq α] {E : Finset α} {c y : α}
    (hc : c ∉ E) (hnd : ¬ Disjoint E {c, y}) : y ∈ E := by
  obtain ⟨z, hzE, hzc⟩ := Finset.not_disjoint_iff.mp hnd
  rcases Finset.mem_insert.mp hzc with rfl | hzy
  · exact False.elim (hc hzE)
  · rwa [Finset.mem_singleton.mp hzy] at hzE

/-- Any `2`-uniform intersecting finite family of finite sets either has cardinality at most `3`
or is a star (all members contain a common element). -/
theorem card_le_three_or_isStar_of_sized_two_intersecting {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hsz : (ℰ : Set (Finset α)).Sized 2)
    (hint : (ℰ : Set (Finset α)).Intersecting) :
    #ℰ ≤ 3 ∨ ∃ c : α, ∀ E ∈ ℰ, c ∈ E := by
  by_cases hle : #ℰ ≤ 3
  · exact Or.inl hle
  · right
    obtain ⟨E₁, hE₁⟩ := Finset.card_pos.mp (by omega : 0 < #ℰ)
    have herase_pos : 0 < #(ℰ.erase E₁) := by
      have h1 := Finset.card_erase_of_mem hE₁; omega
    obtain ⟨E₂, hE₂_er⟩ := Finset.card_pos.mp herase_pos
    have hE₂_ne : E₂ ≠ E₁ := Finset.ne_of_mem_erase hE₂_er
    have hE₂ : E₂ ∈ ℰ := Finset.mem_of_mem_erase hE₂_er
    obtain ⟨u, v, huv, hE₁_eq⟩ := Finset.card_eq_two.mp (hsz hE₁)
    obtain ⟨c, hc₁, hc₂⟩ := Finset.not_disjoint_iff.mp (hint hE₁ hE₂)
    have hd_ex : ∃ d, c ≠ d ∧ E₁ = {c, d} := by
      rw [hE₁_eq] at hc₁ ⊢
      rcases Finset.mem_insert.mp hc₁ with rfl | hcv
      · exact ⟨v, huv, rfl⟩
      · rw [Finset.mem_singleton.mp hcv]
        exact ⟨u, huv.symm, Finset.pair_comm u v⟩
    obtain ⟨d, hcd, hE₁_cd⟩ := hd_ex
    have hc₂_er : #(E₂.erase c) = 1 := by
      rw [Finset.card_erase_of_mem hc₂, hsz hE₂]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc₂_er
    have hcx : c ≠ x := fun h ↦ by
      have hx_mem : x ∈ E₂.erase c := hx_eq ▸ Finset.mem_singleton_self x
      exact Finset.notMem_erase c E₂ (h ▸ hx_mem)
    have hE₂_cx : E₂ = {c, x} := by
      rw [← Finset.insert_erase hc₂, hx_eq]
    have hdx : d ≠ x := fun h ↦ hE₂_ne (by rw [hE₂_cx, ← h, hE₁_cd])
    refine ⟨c, fun E₃ hE₃ ↦ ?_⟩
    by_contra hc₃
    have heq_dx : ∀ {E : Finset α}, E ∈ ℰ → c ∉ E → E = {d, x} := fun {E} hE hcE ↦ by
      have hdE : d ∈ E := mem_other_of_not_disjoint_pair hcE (hE₁_cd ▸ hint hE hE₁)
      have hxE : x ∈ E := mem_other_of_not_disjoint_pair hcE (hE₂_cx ▸ hint hE hE₂)
      have hsub : ({d, x} : Finset α) ⊆ E :=
        Finset.insert_subset_iff.mpr ⟨hdE, Finset.singleton_subset_iff.mpr hxE⟩
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hsz hE, Finset.card_pair hdx])).symm
    have hE₃_dx : E₃ = {d, x} := heq_dx hE₃ hc₃
    have hsub_three : ℰ ⊆ ({E₁, E₂, E₃} : Finset (Finset α)) := fun E hE ↦ by
      by_cases hcE : c ∈ E
      · obtain ⟨y, hyE, hy₃⟩ := Finset.not_disjoint_iff.mp (hE₃_dx ▸ hint hE hE₃)
        rcases Finset.mem_insert.mp hy₃ with hyd | hyx
        · rw [hyd] at hyE
          have hsub : ({c, d} : Finset α) ⊆ E :=
            Finset.insert_subset_iff.mpr ⟨hcE, Finset.singleton_subset_iff.mpr hyE⟩
          have hEq : E = E₁ :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hsz hE, Finset.card_pair hcd])).symm.trans
              hE₁_cd.symm
          simp [hEq]
        · rw [Finset.mem_singleton.mp hyx] at hyE
          have hsub : ({c, x} : Finset α) ⊆ E :=
            Finset.insert_subset_iff.mpr ⟨hcE, Finset.singleton_subset_iff.mpr hyE⟩
          have hEq : E = E₂ :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hsz hE, Finset.card_pair hcx])).symm.trans
              hE₂_cx.symm
          simp [hEq]
      · simp [heq_dx hE hcE, hE₃_dx]
    have hcard_le : #ℰ ≤ 3 :=
      (Finset.card_le_card hsub_three).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1))
    omega

end SizedTwoIntersecting

/-! ### 2. Upper-Set Weights under Maximality -/

namespace TwoFlag

section UpperWeightsMaximal

variable {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}

/-- In a maximal independent set `ℱ` of `twoFlagGraph V a b` under `a + b < Fintype.card V` and
`Fintype.card V < 2 * b`, a `b`-subset `B` has `upperWeight ℱ B = b.choose a` if and only if every
flag `f' ∈ ℱ` satisfies `¬ Disjoint f'.lower B` or `B ∪ f'.upper ≠ Finset.univ`. -/
theorem upperWeight_eq_choose_iff_not_disjoint_or_union_ne
    {ℱ : Finset (TwoFlag V a b)} {B : Finset V}
    (habn : a + b < Fintype.card V) (hb : Fintype.card V < 2 * b)
    (hmax : Maximal (twoFlagGraph V a b).IsIndepSet (ℱ : Set (TwoFlag V a b)))
    (hB : B.card = b) :
    upperWeight ℱ B = b.choose a ↔
      ∀ f' ∈ ℱ, ¬ Disjoint f'.lower B ∨ B ∪ f'.upper ≠ Finset.univ := by
  rw [upperWeight_eq_choose_iff ℱ hB]
  constructor
  · intro hall f' hf'
    by_contra! hbad
    obtain ⟨hdisj, hunion⟩ := hbad
    have hsdiff_card : #(B \ f'.upper) = Fintype.card V - b := by
      have hu : (B \ f'.upper) ∪ f'.upper = Finset.univ := by
        rw [Finset.sdiff_union_self_eq_union, hunion]
      have hd : Disjoint (B \ f'.upper) f'.upper := disjoint_sdiff_self_left
      have hcard := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, f'.card_upper] at hcard
      omega
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ :=
      Finset.exists_subset_card_eq (by rw [hsdiff_card]; omega : a ≤ #(B \ f'.upper))
    let f₀ : TwoFlag V a b := ⟨A₀, B, hA₀_card, hB, hA₀_sub.trans Finset.sdiff_subset⟩
    have hf₀ : f₀ ∈ ℱ := hall f₀ rfl
    have hadj : (twoFlagGraph V a b).Adj f₀ f' :=
      (twoFlagGraph_adj_iff_of_standing habn hb f₀ f').mpr
        ⟨hunion, (Finset.subset_sdiff.mp hA₀_sub).2, hdisj⟩
    exact hmax.prop hf₀ hf' ((twoFlagGraph V a b).ne_of_adj hadj) hadj
  · intro hcond f hfB
    refine mem_of_maximal_isIndepSet hmax fun f' hf' hadj ↦ ?_
    obtain ⟨hunion, _, hdisj⟩ :=
      (twoFlagGraph_adj_iff_of_standing habn hb f f').mp hadj.symm
    rw [hfB] at hunion hdisj
    exact (hcond f' hf').elim (fun h ↦ h hdisj) (fun h ↦ h hunion)

/-- Subset-opposition form of the maximum-`upperWeight` criterion: under `a + b < Fintype.card V`,
`Fintype.card V < 2 * b`, and maximality of `ℱ`, a `b`-subset `B` has `upperWeight ℱ B = b.choose a`
if and only if every `f' ∈ ℱ` satisfies `¬ AreOppositeSets V B f'.lower` or
`¬ AreOppositeSets V B f'.upper`. -/
theorem upperWeight_eq_choose_iff_not_areOppositeSets
    {ℱ : Finset (TwoFlag V a b)} {B : Finset V}
    (habn : a + b < Fintype.card V) (hb : Fintype.card V < 2 * b)
    (hmax : Maximal (twoFlagGraph V a b).IsIndepSet (ℱ : Set (TwoFlag V a b)))
    (hB : B.card = b) :
    upperWeight ℱ B = b.choose a ↔
      ∀ f' ∈ ℱ, ¬ AreOppositeSets V B f'.lower ∨ ¬ AreOppositeSets V B f'.upper := by
  rw [upperWeight_eq_choose_iff_not_disjoint_or_union_ne habn hb hmax hB]
  refine forall₂_congr fun f' _ ↦ or_congr (not_congr ?_) (not_congr ?_)
  · rw [areOppositeSets_comm]
    exact (areOppositeSets_iff_disjoint_of_card_add_lt
      (by rw [f'.card_lower, hB]; omega)).symm
  · exact (areOppositeSets_iff_union_eq_univ_of_lt_card_add
      (by rw [hB, f'.card_upper]; omega)).symm

/-- Weight-gap bound for `upperWeight`: in a maximal independent set `ℱ` of `twoFlagGraph V a b`
under `a + b < Fintype.card V` and `Fintype.card V < 2 * b`, any `b`-subset `B` with
`upperWeight ℱ B < b.choose a` satisfies
`upperWeight ℱ B ≤ b.choose a - (Fintype.card V - b).choose a`. -/
theorem upperWeight_le_choose_sub_of_lt
    {ℱ : Finset (TwoFlag V a b)} {B : Finset V}
    (habn : a + b < Fintype.card V) (hb : Fintype.card V < 2 * b)
    (hmax : Maximal (twoFlagGraph V a b).IsIndepSet (ℱ : Set (TwoFlag V a b)))
    (hB : B.card = b) (hlt : upperWeight ℱ B < b.choose a) :
    upperWeight ℱ B ≤ b.choose a - (Fintype.card V - b).choose a := by
  have hne : upperWeight ℱ B ≠ b.choose a := hlt.ne
  rw [Ne, upperWeight_eq_choose_iff_not_disjoint_or_union_ne habn hb hmax hB] at hne
  push Not at hne
  obtain ⟨f', hf', hdisj, hunion⟩ := hne
  let M : Finset (TwoFlag V a b) :=
    Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B ∧ f ∉ ℱ
  have hinj : Set.InjOn TwoFlag.lower (M : Set (TwoFlag V a b)) := fun f₁ hf₁ f₂ hf₂ hlow ↦
    TwoFlag.ext hlow ((Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm)
  have hsub : (B \ f'.upper).powersetCard a ⊆ M.image TwoFlag.lower := fun A hA ↦ by
    obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
    let f₀ : TwoFlag V a b := ⟨A, B, hA_card, hB, hA_sub.trans Finset.sdiff_subset⟩
    have hadj : (twoFlagGraph V a b).Adj f₀ f' :=
      (twoFlagGraph_adj_iff_of_standing habn hb f₀ f').mpr
        ⟨hunion, (Finset.subset_sdiff.mp hA_sub).2, hdisj⟩
    have hf₀_notMem : f₀ ∉ ℱ := fun hf₀ ↦
      hmax.prop hf₀ hf' ((twoFlagGraph V a b).ne_of_adj hadj) hadj
    exact Finset.mem_image.mpr
      ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hf₀_notMem⟩, rfl⟩
  have hsdiff_card : #(B \ f'.upper) = Fintype.card V - b := by
    have hu : (B \ f'.upper) ∪ f'.upper = Finset.univ := by
      rw [Finset.sdiff_union_self_eq_union, hunion]
    have hcard := Finset.card_union_of_disjoint
      (disjoint_sdiff_self_left : Disjoint (B \ f'.upper) f'.upper)
    rw [hu, Finset.card_univ, f'.card_upper] at hcard
    omega
  have hM_ge : (Fintype.card V - b).choose a ≤ #M := by
    calc (Fintype.card V - b).choose a
      _ = #((B \ f'.upper).powersetCard a) := by rw [Finset.card_powersetCard, hsdiff_card]
      _ ≤ #(M.image TwoFlag.lower) := Finset.card_le_card hsub
      _ = #M := Finset.card_image_of_injOn hinj
  dsimp only [M] at hM_ge
  have hadd := upperWeight_add_card_notMem ℱ hB
  omega

/-- Upper-weight dichotomy for `(1, n - 3)` when `7 ≤ Fintype.card V`: in a maximal independent set
`ℱ` of `twoFlagGraph V 1 (Fintype.card V - 3)`, every `(Fintype.card V - 3)`-subset `B` has
`upperWeight ℱ B = Fintype.card V - 3` or `upperWeight ℱ B ≤ Fintype.card V - 6`. -/
theorem upperWeight_eq_or_le_sub_six
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hmax : Maximal (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hB : B.card = Fintype.card V - 3) :
    upperWeight ℱ B = Fintype.card V - 3 ∨ upperWeight ℱ B ≤ Fintype.card V - 6 := by
  have hle : upperWeight ℱ B ≤ Fintype.card V - 3 := by
    simpa [Nat.choose_one_right] using upperWeight_le_choose ℱ B
  rcases hle.eq_or_lt with heq | hlt
  · exact Or.inl heq
  · right
    have hgap := upperWeight_le_choose_sub_of_lt (by omega) (by omega) hmax hB
      (by simpa [Nat.choose_one_right] using hlt)
    have hsub : Fintype.card V - (Fintype.card V - 3) = 3 := by omega
    rw [Nat.choose_one_right, hsub, Nat.choose_one_right] at hgap
    omega

end UpperWeightsMaximal

/-! ### 3. Lower-Set Weights for Type `(1, n - 3)` -/

section StandingCardArithmetic

private lemma standing_add_lt {V : Type*} [Fintype V] (h7 : 7 ≤ Fintype.card V) :
    1 + (Fintype.card V - 3) < Fintype.card V := by omega

private lemma standing_lt_two_mul {V : Type*} [Fintype V] (h7 : 7 ≤ Fintype.card V) :
    Fintype.card V < 2 * (Fintype.card V - 3) := by omega

private lemma choose_sub_four_eq_choose_three {V : Type*} [Fintype V] (h4 : 4 ≤ Fintype.card V) :
    (Fintype.card V - 1).choose (Fintype.card V - 3 - 1) = (Fintype.card V - 1).choose 3 := by
  have h1 : Fintype.card V - 3 - 1 = Fintype.card V - 4 := by omega
  rw [h1, ← Nat.choose_symm (by omega : Fintype.card V - 4 ≤ Fintype.card V - 1)]
  exact congrArg ((Fintype.card V - 1).choose ·) (by omega)

private lemma singleton_subset_iff_not_disjoint {V : Type*} {A U : Finset V} (hA : A.card = 1) :
    A ⊆ U ↔ ¬ Disjoint A U := by
  classical
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
  simp

private lemma card_powersetCard_three_filter_subset {V : Type*} [DecidableEq V] {A₁ U : Finset V}
    (hA₁ : A₁.card = 1) (hsub : A₁ ⊆ U) :
    #((U.powersetCard 3).filter (A₁ ⊆ ·)) = (U.card - 1).choose 2 := by
  have hbij : #((U.powersetCard 3).filter (A₁ ⊆ ·)) = #((U \ A₁).powersetCard 2) := by
    refine Finset.card_nbij' (fun C ↦ C \ A₁) (fun D ↦ A₁ ∪ D) ?_ ?_ ?_ ?_
    · intro C hC
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hC
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hC.1.1 Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hC.2, hC.1.2, hA₁]⟩
    · intro D hD
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hD
      have hd : Disjoint A₁ D := (Finset.subset_sdiff.mp hD.1).2.symm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.union_subset hsub (hD.1.trans Finset.sdiff_subset),
        by rw [Finset.card_union_of_disjoint hd, hA₁, hD.2]⟩, Finset.subset_union_left⟩
    · intro C hC
      rw [Finset.mem_coe, Finset.mem_filter] at hC
      exact Finset.union_sdiff_of_subset hC.2
    · intro D hD
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hD
      exact Finset.union_sdiff_cancel_left (Finset.subset_sdiff.mp hD.1).2.symm
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub, hA₁]

end StandingCardArithmetic

section LowerWeightsTypeOneSubThree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complement-count decomposition for `lowerWeight` at `(1, n - 3)`: when `4 ≤ Fintype.card V` and
`A.card = 1`, `lowerWeight ℱ A` plus the number of missing flags with lower set `A` equals
`(Fintype.card V - 1).choose 3`. -/
theorem lowerWeight_add_card_notMem_three (h4 : 4 ≤ Fintype.card V)
    (ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))) {A : Finset V} (hA : A.card = 1) :
    lowerWeight ℱ A +
        #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) =
      (Fintype.card V - 1).choose 3 := by
  rw [lowerWeight_add_card_notMem ℱ hA (by omega), choose_sub_four_eq_choose_three h4]

/-- Maximum-`lowerWeight` fiber criterion at `(1, n - 3)`: when `4 ≤ Fintype.card V` and
`A.card = 1`, `lowerWeight ℱ A = (Fintype.card V - 1).choose 3` if and only if every 2-flag with
lower set `A` belongs to `ℱ`. -/
theorem lowerWeight_eq_choose_three_iff (h4 : 4 ≤ Fintype.card V)
    (ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))) {A : Finset V} (hA : A.card = 1) :
    lowerWeight ℱ A = (Fintype.card V - 1).choose 3 ↔
      ∀ f : TwoFlag V 1 (Fintype.card V - 3), f.lower = A → f ∈ ℱ := by
  rw [← choose_sub_four_eq_choose_three h4]
  exact lowerWeight_eq_choose_iff ℱ hA (by omega)

/-- Exact opposite-flag count over a singleton lower set `A`: when `7 ≤ Fintype.card V`, `A` has
cardinality `1`, and `f' : TwoFlag V 1 (Fintype.card V - 3)` satisfies `Disjoint A f'.upper`,
there are `(Fintype.card V - 4).choose 2` flags `f` with `f.lower = A` adjacent to `f'` in
`twoFlagGraph V 1 (Fintype.card V - 3)`. -/
theorem card_filter_lower_eq_and_adj (h7 : 7 ≤ Fintype.card V) {A : Finset V} (hA : A.card = 1)
    {f' : TwoFlag V 1 (Fintype.card V - 3)} (hdisj : Disjoint A f'.upper) :
    #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦
        f.lower = A ∧ (twoFlagGraph V 1 (Fintype.card V - 3)).Adj f f') =
      (Fintype.card V - 4).choose 2 := by
  let S := Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦
    f.lower = A ∧ (twoFlagGraph V 1 (Fintype.card V - 3)).Adj f f'
  have hinj : Set.InjOn (fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.upperᶜ) (S : Set _) :=
    fun f₁ hf₁ f₂ hf₂ hc ↦ TwoFlag.ext
      ((Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm)
      (compl_inj_iff.mp hc)
  have himg : S.image (fun f ↦ f.upperᶜ) =
      (f'.upper.powersetCard 3).filter (f'.lower ⊆ ·) := by
    ext C
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard,
      twoFlagGraph_adj_iff_of_standing (standing_add_lt h7) (standing_lt_two_mul h7)]
    constructor
    · rintro ⟨f, ⟨_, hunion, _, hdisj'⟩, rfl⟩
      refine ⟨⟨fun x hx ↦ ?_, by rw [Finset.card_compl, f.card_upper]; omega⟩,
        fun x hx ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj' hx)⟩
      have hmem : x ∈ f.upper ∪ f'.upper := hunion ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hmem).resolve_left (Finset.mem_compl.mp hx)
    · rintro ⟨⟨hC_sub, hC_card⟩, hlow_sub⟩
      have hAC : Disjoint A C := hdisj.mono_right hC_sub
      let f₀ : TwoFlag V 1 (Fintype.card V - 3) :=
        ⟨A, Cᶜ, hA, by rw [Finset.card_compl, hC_card],
          fun x hx ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hAC hx)⟩
      have hunion : Cᶜ ∪ f'.upper = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        by_cases hx : x ∈ C
        · exact Finset.mem_union_right _ (hC_sub hx)
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hx)
      have hd_low : Disjoint f'.lower Cᶜ :=
        Finset.disjoint_right.mpr fun x hxc hx ↦ Finset.mem_compl.mp hxc (hlow_sub hx)
      exact ⟨f₀, ⟨rfl, hunion, hdisj, hd_low⟩, compl_compl C⟩
  calc #S
    _ = #(S.image fun f ↦ f.upperᶜ) := (Finset.card_image_of_injOn hinj).symm
    _ = #((f'.upper.powersetCard 3).filter (f'.lower ⊆ ·)) := congrArg Finset.card himg
    _ = (f'.upper.card - 1).choose 2 :=
        card_powersetCard_three_filter_subset f'.card_lower f'.lower_subset_upper
    _ = (Fintype.card V - 4).choose 2 :=
        congrArg (fun k : ℕ ↦ k.choose 2) (by rw [f'.card_upper]; omega)

/-- In a maximal independent set `ℱ` of `twoFlagGraph V 1 (Fintype.card V - 3)` with
`7 ≤ Fintype.card V`, a singleton subset `A` has `lowerWeight ℱ A = (Fintype.card V - 1).choose 3`
if and only if `A ⊆ f'.upper` for every `f' ∈ ℱ`. -/
theorem lowerWeight_eq_choose_three_iff_forall_subset
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hmax : Maximal (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hA : A.card = 1) :
    lowerWeight ℱ A = (Fintype.card V - 1).choose 3 ↔ ∀ f' ∈ ℱ, A ⊆ f'.upper := by
  rw [lowerWeight_eq_choose_three_iff (by omega) ℱ hA]
  constructor
  · intro hall f' hf'
    rw [singleton_subset_iff_not_disjoint hA]
    intro hdisj
    have hpos : 0 < (Fintype.card V - 4).choose 2 := Nat.choose_pos (by omega)
    rw [← card_filter_lower_eq_and_adj h7 hA hdisj, Finset.card_pos] at hpos
    obtain ⟨f, hf⟩ := hpos
    obtain ⟨hf_low, hadj⟩ := (Finset.mem_filter.mp hf).2
    exact hmax.prop (hall f hf_low) hf'
      ((twoFlagGraph V 1 (Fintype.card V - 3)).ne_of_adj hadj) hadj
  · intro hsub f hf_low
    refine mem_of_maximal_isIndepSet hmax fun f' hf' hadj ↦ ?_
    obtain ⟨_, hdisj, _⟩ :=
      (twoFlagGraph_adj_iff_of_standing (standing_add_lt h7) (standing_lt_two_mul h7) f f').mp
        hadj.symm
    rw [hf_low] at hdisj
    exact (singleton_subset_iff_not_disjoint hA).mp (hsub f' hf') hdisj

/-- In a maximal independent set `ℱ` of `twoFlagGraph V 1 (Fintype.card V - 3)` with
`7 ≤ Fintype.card V`, if a singleton `A` has `lowerWeight ℱ A < (Fintype.card V - 1).choose 3`,
at least `(Fintype.card V - 4).choose 2` flags with lower set `A` lie outside `ℱ`. -/
theorem le_card_notMem_of_lowerWeight_lt
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {A : Finset V} (h7 : 7 ≤ Fintype.card V)
    (hmax : Maximal (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hA : A.card = 1) (hlt : lowerWeight ℱ A < (Fintype.card V - 1).choose 3) :
    (Fintype.card V - 4).choose 2 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
  have hne : lowerWeight ℱ A ≠ (Fintype.card V - 1).choose 3 := hlt.ne
  rw [Ne, lowerWeight_eq_choose_three_iff_forall_subset h7 hmax hA] at hne
  push Not at hne
  obtain ⟨f', hf', hnsub⟩ := hne
  have hdisj : Disjoint A f'.upper := by
    rwa [singleton_subset_iff_not_disjoint hA, not_not] at hnsub
  rw [← card_filter_lower_eq_and_adj h7 hA hdisj]
  refine Finset.card_le_card fun f hf ↦ ?_
  obtain ⟨hf_low, hadj⟩ := (Finset.mem_filter.mp hf).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_low, fun hfℱ ↦
    hmax.prop hfℱ hf' ((twoFlagGraph V 1 (Fintype.card V - 3)).ne_of_adj hadj) hadj⟩

/-- Weight-gap bound for `lowerWeight` at `(1, n - 3)`: in a maximal independent set `ℱ` of
`twoFlagGraph V 1 (Fintype.card V - 3)` with `7 ≤ Fintype.card V`, any singleton `A` with
`lowerWeight ℱ A < (Fintype.card V - 1).choose 3` satisfies
`lowerWeight ℱ A ≤ (Fintype.card V - 1).choose 3 - (Fintype.card V - 4).choose 2`. -/
theorem lowerWeight_le_choose_three_sub_of_lt
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {A : Finset V} (h7 : 7 ≤ Fintype.card V)
    (hmax : Maximal (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hA : A.card = 1) (hlt : lowerWeight ℱ A < (Fintype.card V - 1).choose 3) :
    lowerWeight ℱ A ≤ (Fintype.card V - 1).choose 3 - (Fintype.card V - 4).choose 2 := by
  have hmiss := le_card_notMem_of_lowerWeight_lt h7 hmax hA hlt
  have hadd := lowerWeight_add_card_notMem_three (by omega) ℱ hA
  omega

end LowerWeightsTypeOneSubThree

/-! ### 4. Technical Lower-Weight Bounds for Type `(1, n - 3)` -/

section TechnicalArithmetic

private lemma two_mul_choose_two_succ (m : ℕ) : 2 * (m + 1).choose 2 = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    calc 2 * (k + 1 + 1).choose 2
      _ = 2 * ((k + 1).choose 1 + (k + 1).choose 2) := by rw [Nat.choose_succ_succ]
      _ = 2 * (k + 1) + k * (k + 1) := by rw [Nat.choose_one_right, Nat.mul_add, ih]
      _ = (2 + k) * (k + 1) := (Nat.add_mul 2 k (k + 1)).symm
      _ = (k + 1) * (k + 1 + 1) := by rw [Nat.mul_comm, show 2 + k = k + 1 + 1 by omega]

end TechnicalArithmetic

section TechnicalWeightBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_le_card_notMem_of_compl_subset (h7 : 7 ≤ Fintype.card V)
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))}
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    {A : Finset V} (hA : A.card = 1) {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C ∈ 𝒞, C.card = 3 ∧ Disjoint A C ∧
      ∃ g ∈ ℱ, C ⊆ g.upper ∧ Disjoint A g.upper ∧ g.lower ⊆ C) :
    #𝒞 ≤ #(Finset.univ.filter
      fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
  let M := Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ
  have hinj : Set.InjOn (fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.upperᶜ) (M : Set _) :=
    fun f₁ hf₁ f₂ hf₂ hc ↦ TwoFlag.ext
      ((Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm)
      (compl_inj_iff.mp hc)
  have hsub : 𝒞 ⊆ M.image (fun f ↦ f.upperᶜ) := fun C hC ↦ by
    obtain ⟨hC3, hAC, g, hgℱ, hCg, hAg, hglC⟩ := h𝒞 C hC
    let f₀ : TwoFlag V 1 (Fintype.card V - 3) :=
      ⟨A, Cᶜ, hA, by rw [Finset.card_compl, hC3],
        fun x hx ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hAC hx)⟩
    have hunion : Cᶜ ∪ g.upper = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
      by_cases hx : x ∈ C
      · exact Finset.mem_union_right _ (hCg hx)
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hx)
    have hd_low : Disjoint g.lower Cᶜ :=
      Finset.disjoint_right.mpr fun x hxc hx ↦ Finset.mem_compl.mp hxc (hglC hx)
    have hadj : (twoFlagGraph V 1 (Fintype.card V - 3)).Adj f₀ g :=
      (twoFlagGraph_adj_iff_of_standing (standing_add_lt h7) (standing_lt_two_mul h7) f₀ g).mpr
        ⟨hunion, hAg, hd_low⟩
    have hf₀_notMem : f₀ ∉ ℱ := fun hf₀ ↦
      hind hf₀ hgℱ ((twoFlagGraph V 1 (Fintype.card V - 3)).ne_of_adj hadj) hadj
    exact Finset.mem_image.mpr
      ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hf₀_notMem⟩, compl_compl C⟩
  calc #𝒞
    _ ≤ #(M.image fun f ↦ f.upperᶜ) := Finset.card_le_card hsub
    _ = #M := Finset.card_image_of_injOn hinj

private lemma card_inter_eq_sub_four {B₁ B₂ : Finset V}
    (hB₁ : B₁.card = Fintype.card V - 3) (hB₂ : B₂.card = Fintype.card V - 3)
    (hcompl : #(Finset.univ \ (B₁ ∪ B₂)) = 2) :
    #(B₁ ∩ B₂) = Fintype.card V - 4 := by
  have hunion : #(B₁ ∪ B₂) = Fintype.card V - 2 := by
    have hs := Finset.card_sdiff_of_subset (Finset.subset_univ (B₁ ∪ B₂))
    rw [Finset.card_univ, hcompl] at hs
    have hle : #(B₁ ∪ B₂) ≤ Fintype.card V := (B₁ ∪ B₂).card_le_univ
    omega
  have hsum := Finset.card_union_add_card_inter B₁ B₂
  rw [hunion, hB₁, hB₂] at hsum
  omega

/-- Inclusion-exclusion missing-flag bound for two flags `f₁, f₂ ∈ ℱ` sharing their lower set
(`f₁.lower = f₂.lower`) with `#(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2` (which forces
`f₁.upper ≠ f₂.upper` when `7 ≤ Fintype.card V`): any singleton `A` contained in
`Finset.univ \ (f₁.upper ∪ f₂.upper)` misses at least
`(Fintype.card V - 5) * (Fintype.card V - 4) - (Fintype.card V - 5).choose 2` flags in `ℱ`. -/
theorem le_card_notMem_of_eq_lower_card_compl_two
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))}
    {f₁ f₂ : TwoFlag V 1 (Fintype.card V - 3)} {A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) (hlow : f₁.lower = f₂.lower)
    (hcompl : #(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2)
    (hAsub : A ⊆ Finset.univ \ (f₁.upper ∪ f₂.upper)) (hA : A.card = 1) :
    (Fintype.card V - 5) * (Fintype.card V - 4) - (Fintype.card V - 5).choose 2 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
  let 𝒞₁ := (f₁.upper.powersetCard 3).filter (f₁.lower ⊆ ·)
  let 𝒞₂ := (f₂.upper.powersetCard 3).filter (f₁.lower ⊆ ·)
  have hdisj_u : Disjoint A (f₁.upper ∪ f₂.upper) := (Finset.subset_sdiff.mp hAsub).2
  have hA₁ : Disjoint A f₁.upper := hdisj_u.mono_right Finset.subset_union_left
  have hA₂ : Disjoint A f₂.upper := hdisj_u.mono_right Finset.subset_union_right
  have hle : #(𝒞₁ ∪ 𝒞₂) ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
    refine card_le_card_notMem_of_compl_subset h7 hind hA fun C hC ↦ ?_
    rcases Finset.mem_union.mp hC with hC₁ | hC₂
    · obtain ⟨hCp, hsub⟩ := Finset.mem_filter.mp hC₁
      obtain ⟨hCu, hC3⟩ := Finset.mem_powersetCard.mp hCp
      exact ⟨hC3, hA₁.mono_right hCu, f₁, hf₁, hCu, hA₁, hsub⟩
    · obtain ⟨hCp, hsub⟩ := Finset.mem_filter.mp hC₂
      obtain ⟨hCu, hC3⟩ := Finset.mem_powersetCard.mp hCp
      exact ⟨hC3, hA₂.mono_right hCu, f₂, hf₂, hCu, hA₂, hlow ▸ hsub⟩
  have hinter_eq : 𝒞₁ ∩ 𝒞₂ = ((f₁.upper ∩ f₂.upper).powersetCard 3).filter (f₁.lower ⊆ ·) := by
    ext C
    simp only [𝒞₁, 𝒞₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_inter_iff]
    tauto
  have hcard₁ : #𝒞₁ = (Fintype.card V - 4).choose 2 := by
    rw [card_powersetCard_three_filter_subset f₁.card_lower f₁.lower_subset_upper]
    exact congrArg (fun k : ℕ ↦ k.choose 2) (by rw [f₁.card_upper]; omega)
  have hcard₂ : #𝒞₂ = (Fintype.card V - 4).choose 2 := by
    have hlow₂ : f₁.lower ⊆ f₂.upper := hlow ▸ f₂.lower_subset_upper
    rw [card_powersetCard_three_filter_subset f₁.card_lower hlow₂]
    exact congrArg (fun k : ℕ ↦ k.choose 2) (by rw [f₂.card_upper]; omega)
  have hcard_int : #(𝒞₁ ∩ 𝒞₂) = (Fintype.card V - 5).choose 2 := by
    have hlow_int : f₁.lower ⊆ f₁.upper ∩ f₂.upper :=
      Finset.subset_inter f₁.lower_subset_upper (hlow ▸ f₂.lower_subset_upper)
    rw [hinter_eq, card_powersetCard_three_filter_subset f₁.card_lower hlow_int]
    exact congrArg (fun k : ℕ ↦ k.choose 2)
      (by rw [card_inter_eq_sub_four f₁.card_upper f₂.card_upper hcompl]; omega)
  have hsum := Finset.card_union_add_card_inter 𝒞₁ 𝒞₂
  rw [hcard₁, hcard₂, hcard_int] at hsum
  have h2mul : 2 * (Fintype.card V - 4).choose 2 = (Fintype.card V - 5) * (Fintype.card V - 4) := by
    have hm := two_mul_choose_two_succ (Fintype.card V - 5)
    rwa [show Fintype.card V - 5 + 1 = Fintype.card V - 4 by omega] at hm
  omega

/-- Upper bound on `lowerWeight ℱ A` when `f₁, f₂ ∈ ℱ` satisfy `f₁.lower = f₂.lower`,
`#(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2`, and `A` is a singleton contained in
`Finset.univ \ (f₁.upper ∪ f₂.upper)`. -/
theorem lowerWeight_le_of_eq_lower_card_compl_two
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))}
    {f₁ f₂ : TwoFlag V 1 (Fintype.card V - 3)} {A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hf₁ : f₁ ∈ ℱ) (hf₂ : f₂ ∈ ℱ) (hlow : f₁.lower = f₂.lower)
    (hcompl : #(Finset.univ \ (f₁.upper ∪ f₂.upper)) = 2)
    (hAsub : A ⊆ Finset.univ \ (f₁.upper ∪ f₂.upper)) (hA : A.card = 1) :
    lowerWeight ℱ A ≤
      (Fintype.card V - 1).choose 3 - (Fintype.card V - 5) * (Fintype.card V - 4) +
        (Fintype.card V - 5).choose 2 := by
  have hmiss :=
    le_card_notMem_of_eq_lower_card_compl_two h7 hind hf₁ hf₂ hlow hcompl hAsub hA
  have hadd := lowerWeight_add_card_notMem_three (by omega) ℱ hA
  have hchoose_le :
      (Fintype.card V - 5).choose 2 ≤ (Fintype.card V - 5) * (Fintype.card V - 4) := by
    have h1 : (Fintype.card V - 5).choose 2 ≤ (Fintype.card V - 4).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    have h2 : 2 * (Fintype.card V - 4).choose 2 = (Fintype.card V - 5) * (Fintype.card V - 4) := by
      have hm := two_mul_choose_two_succ (Fintype.card V - 5)
      rwa [show Fintype.card V - 5 + 1 = Fintype.card V - 4 by omega] at hm
    omega
  omega

/-- General single-upper-set missing-flag bound: for an `(Fintype.card V - 3)`-subset `B₁` and a
singleton `A ⊆ Finset.univ \ B₁`, at least
`(Fintype.card V - 3).choose 3 - (Fintype.card V - upperWeight ℱ B₁ - 3).choose 3` flags with
lower set `A` lie outside `ℱ`. -/
theorem le_card_notMem_of_disjoint_lower_upper
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B₁ A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hB₁ : B₁.card = Fintype.card V - 3)
    (hAsub : A ⊆ Finset.univ \ B₁) (hA : A.card = 1) :
    (Fintype.card V - 3).choose 3 - (Fintype.card V - upperWeight ℱ B₁ - 3).choose 3 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
  let ℱ₁ := ℱ.filter fun f ↦ f.upper = B₁
  let W := ℱ₁.biUnion TwoFlag.lower
  have hW_sub : W ⊆ B₁ := Finset.biUnion_subset.mpr fun g hg ↦
    g.lower_subset_upper.trans (Finset.mem_filter.mp hg).2.subset
  have hpw : (ℱ₁ : Set (TwoFlag V 1 (Fintype.card V - 3))).PairwiseDisjoint TwoFlag.lower := by
    intro g₁ hg₁ g₂ hg₂ hne
    have hlow_ne : g₁.lower ≠ g₂.lower := fun hlow ↦ hne <| TwoFlag.ext hlow
      ((Finset.mem_filter.mp hg₁).2.trans (Finset.mem_filter.mp hg₂).2.symm)
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp g₁.card_lower
    obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp g₂.card_lower
    change Disjoint g₁.lower g₂.lower
    rw [hx₁, hx₂] at hlow_ne ⊢
    exact Finset.disjoint_singleton.mpr fun h ↦ hlow_ne (congrArg _ h)
  have hW_card : #W = upperWeight ℱ B₁ := by
    rw [Finset.card_biUnion hpw, upperWeight_def]
    calc ∑ g ∈ ℱ₁, #g.lower
      _ = ∑ _g ∈ ℱ₁, 1 := Finset.sum_congr rfl fun g _ ↦ g.card_lower
      _ = #ℱ₁ := by simp
  have hAB₁ : Disjoint A B₁ := (Finset.subset_sdiff.mp hAsub).2
  let 𝒞 := B₁.powersetCard 3 \ (B₁ \ W).powersetCard 3
  have hle : #𝒞 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
    refine card_le_card_notMem_of_compl_subset h7 hind hA fun C hC ↦ ?_
    obtain ⟨hCp, hCnot⟩ := Finset.mem_sdiff.mp hC
    obtain ⟨hCB₁, hC3⟩ := Finset.mem_powersetCard.mp hCp
    have hnot_sub : ¬ C ⊆ B₁ \ W := fun hsub ↦
      hCnot (Finset.mem_powersetCard.mpr ⟨hsub, hC3⟩)
    have hnd : ¬ Disjoint C W := fun hd ↦ hnot_sub (Finset.subset_sdiff.mpr ⟨hCB₁, hd⟩)
    obtain ⟨x, hxC, hxW⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨g, hgℱ₁, hxg⟩ := Finset.mem_biUnion.mp hxW
    obtain ⟨hgℱ, hgB₁⟩ := Finset.mem_filter.mp hgℱ₁
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp g.card_lower
    have hglC : g.lower ⊆ C := by
      rw [hy] at hxg ⊢; rw [Finset.mem_singleton.mp hxg] at hxC
      exact Finset.singleton_subset_iff.mpr hxC
    exact ⟨hC3, hAB₁.mono_right hCB₁, g, hgℱ, hgB₁ ▸ hCB₁, hgB₁ ▸ hAB₁, hglC⟩
  have h𝒞_card : #𝒞 =
      (Fintype.card V - 3).choose 3 - (Fintype.card V - upperWeight ℱ B₁ - 3).choose 3 := by
    have hsub_p : (B₁ \ W).powersetCard 3 ⊆ B₁.powersetCard 3 :=
      Finset.powersetCard_mono Finset.sdiff_subset
    rw [Finset.card_sdiff_of_subset hsub_p, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hW_sub, hB₁, hW_card, Nat.sub_right_comm]
  rwa [h𝒞_card] at hle

/-- If an `(Fintype.card V - 3)`-subset `B₁` attains maximum weight `upperWeight ℱ B₁ = n - 3`,
any singleton `A ⊆ Finset.univ \ B₁` misses at least `(Fintype.card V - 3).choose 3` flags in
`ℱ`. -/
theorem le_card_notMem_of_max_upperWeight
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B₁ A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hB₁ : B₁.card = Fintype.card V - 3)
    (hw₁ : upperWeight ℱ B₁ = Fintype.card V - 3)
    (hAsub : A ⊆ Finset.univ \ B₁) (hA : A.card = 1) :
    (Fintype.card V - 3).choose 3 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
  have h := le_card_notMem_of_disjoint_lower_upper h7 hind hB₁ hAsub hA
  have hzero : Fintype.card V - upperWeight ℱ B₁ - 3 = 0 := by omega
  simpa [hzero] using h

/-- Upper bound on `lowerWeight ℱ A` when an `(Fintype.card V - 3)`-subset `B₁` has maximum weight
`upperWeight ℱ B₁ = Fintype.card V - 3` and `A` is a singleton contained in `Finset.univ \ B₁`. -/
theorem lowerWeight_le_of_max_upperWeight
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B₁ A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hB₁ : B₁.card = Fintype.card V - 3)
    (hw₁ : upperWeight ℱ B₁ = Fintype.card V - 3)
    (hAsub : A ⊆ Finset.univ \ B₁) (hA : A.card = 1) :
    lowerWeight ℱ A ≤ (Fintype.card V - 1).choose 3 - (Fintype.card V - 3).choose 3 := by
  have hmiss := le_card_notMem_of_max_upperWeight h7 hind hB₁ hw₁ hAsub hA
  have hadd := lowerWeight_add_card_notMem_three (by omega) ℱ hA
  omega

private lemma exists_mem_of_max_upperWeight
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B C : Finset V}
    (hB : B.card = Fintype.card V - 3)
    (hw : upperWeight ℱ B = Fintype.card V - 3)
    (hCB : C ⊆ B) (hC3 : C.card = 3) :
    ∃ g ∈ ℱ, g.upper = B ∧ g.lower ⊆ C := by
  obtain ⟨y, hyC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let g : TwoFlag V 1 (Fintype.card V - 3) :=
    ⟨{y}, B, Finset.card_singleton y, hB, Finset.singleton_subset_iff.mpr (hCB hyC)⟩
  have hw' : upperWeight ℱ B = (Fintype.card V - 3).choose 1 := by rwa [Nat.choose_one_right]
  exact ⟨g, (upperWeight_eq_choose_iff ℱ hB).mp hw' g rfl, rfl,
    Finset.singleton_subset_iff.mpr hyC⟩

/-- Inclusion-exclusion missing-flag bound for two `(Fintype.card V - 3)`-subsets `B₁, B₂` of
maximum weight `upperWeight ℱ B_i = Fintype.card V - 3` with `#(Finset.univ \ (B₁ ∪ B₂)) = 2`
(which forces `B₁ ≠ B₂`): any singleton `A ⊆ Finset.univ \ (B₁ ∪ B₂)` misses at least
`2 * (Fintype.card V - 3).choose 3 - (Fintype.card V - 4).choose 3` flags in `ℱ`. -/
theorem le_card_notMem_of_two_max_upperWeight
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B₁ B₂ A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hB₁ : B₁.card = Fintype.card V - 3) (hB₂ : B₂.card = Fintype.card V - 3)
    (hw₁ : upperWeight ℱ B₁ = Fintype.card V - 3)
    (hw₂ : upperWeight ℱ B₂ = Fintype.card V - 3)
    (hcompl : #(Finset.univ \ (B₁ ∪ B₂)) = 2)
    (hAsub : A ⊆ Finset.univ \ (B₁ ∪ B₂)) (hA : A.card = 1) :
    2 * (Fintype.card V - 3).choose 3 - (Fintype.card V - 4).choose 3 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
  have hdisj_u : Disjoint A (B₁ ∪ B₂) := (Finset.subset_sdiff.mp hAsub).2
  have hA₁ : Disjoint A B₁ := hdisj_u.mono_right Finset.subset_union_left
  have hA₂ : Disjoint A B₂ := hdisj_u.mono_right Finset.subset_union_right
  have hle : #(B₁.powersetCard 3 ∪ B₂.powersetCard 3) ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = A ∧ f ∉ ℱ) := by
    refine card_le_card_notMem_of_compl_subset h7 hind hA fun C hC ↦ ?_
    rcases Finset.mem_union.mp hC with hC₁ | hC₂
    · obtain ⟨hCB₁, hC3⟩ := Finset.mem_powersetCard.mp hC₁
      obtain ⟨g, hgℱ, hgB, hgl⟩ := exists_mem_of_max_upperWeight hB₁ hw₁ hCB₁ hC3
      exact ⟨hC3, hA₁.mono_right hCB₁, g, hgℱ, hgB ▸ hCB₁, hgB ▸ hA₁, hgl⟩
    · obtain ⟨hCB₂, hC3⟩ := Finset.mem_powersetCard.mp hC₂
      obtain ⟨g, hgℱ, hgB, hgl⟩ := exists_mem_of_max_upperWeight hB₂ hw₂ hCB₂ hC3
      exact ⟨hC3, hA₂.mono_right hCB₂, g, hgℱ, hgB ▸ hCB₂, hgB ▸ hA₂, hgl⟩
  have hinter : B₁.powersetCard 3 ∩ B₂.powersetCard 3 = (B₁ ∩ B₂).powersetCard 3 := by
    ext C
    simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  have hsum := Finset.card_union_add_card_inter (B₁.powersetCard 3) (B₂.powersetCard 3)
  rw [hinter, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    hB₁, hB₂, card_inter_eq_sub_four hB₁ hB₂ hcompl] at hsum
  omega

/-- Upper bound on `lowerWeight ℱ A` when two `(Fintype.card V - 3)`-subsets `B₁, B₂` both have
maximum weight `Fintype.card V - 3`, `#(Finset.univ \ (B₁ ∪ B₂)) = 2`, and `A` is a singleton
contained in `Finset.univ \ (B₁ ∪ B₂)`. -/
theorem lowerWeight_le_of_two_max_upperWeight
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {B₁ B₂ A : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hB₁ : B₁.card = Fintype.card V - 3) (hB₂ : B₂.card = Fintype.card V - 3)
    (hw₁ : upperWeight ℱ B₁ = Fintype.card V - 3)
    (hw₂ : upperWeight ℱ B₂ = Fintype.card V - 3)
    (hcompl : #(Finset.univ \ (B₁ ∪ B₂)) = 2)
    (hAsub : A ⊆ Finset.univ \ (B₁ ∪ B₂)) (hA : A.card = 1) :
    lowerWeight ℱ A ≤
      (Fintype.card V - 1).choose 3 -
        (2 * (Fintype.card V - 3).choose 3 - (Fintype.card V - 4).choose 3) := by
  have hmiss :=
    le_card_notMem_of_two_max_upperWeight h7 hind hB₁ hB₂ hw₁ hw₂ hcompl hAsub hA
  have hadd := lowerWeight_add_card_notMem_three (by omega) ℱ hA
  omega

private lemma star_compl_witness
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {x₀ c : V} {X C : Finset V}
    (hne : x₀ ≠ c) (hx₀ : x₀ ∉ X) (hc : c ∉ X)
    (hw : ∀ x ∈ X, upperWeight ℱ (Finset.univ \ {x₀, c, x}) = Fintype.card V - 3)
    (hC_sub : C ⊆ Finset.univ \ {x₀, c}) (hC3 : C.card = 3) (hnotX : ¬ X ⊆ C) :
    C.card = 3 ∧ Disjoint {x₀} C ∧
      ∃ g ∈ ℱ, C ⊆ g.upper ∧ Disjoint {x₀} g.upper ∧ g.lower ⊆ C := by
  obtain ⟨x, hxX, hxC⟩ := Finset.not_subset.mp hnotX
  let B := Finset.univ \ {x₀, c, x}
  have hx₀x : x₀ ≠ x := fun h ↦ hx₀ (h ▸ hxX)
  have hcx : c ≠ x := fun h ↦ hc (h ▸ hxX)
  have htriple : #({x₀, c, x} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hx₀x]), Finset.card_pair hcx]
  have hB_card : B.card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, htriple]
  have hC_disj : Disjoint C {x₀, c} := (Finset.subset_sdiff.mp hC_sub).2
  have hx₀C : x₀ ∉ C := Finset.disjoint_right.mp hC_disj (by simp)
  have hcC : c ∉ C := Finset.disjoint_right.mp hC_disj (by simp)
  have hCB : C ⊆ B := Finset.subset_sdiff.mpr ⟨Finset.subset_univ C,
    Finset.disjoint_right.mpr fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzcx
      · exact hx₀C
      · rcases Finset.mem_insert.mp hzcx with rfl | hzx
        · exact hcC
        · rw [Finset.mem_singleton.mp hzx]; exact hxC⟩
  have hdisjB : Disjoint {x₀} B :=
    Finset.disjoint_singleton_left.mpr fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 (by simp)
  obtain ⟨g, hgℱ, hgB, hgl⟩ := exists_mem_of_max_upperWeight hB_card (hw x hxX) hCB hC3
  exact ⟨hC3, Finset.disjoint_singleton_left.mpr hx₀C, g, hgℱ, hgB ▸ hCB, hgB ▸ hdisjB, hgl⟩

/-- Star-of-maximal-weights missing-flag bound for `3 ≤ #X`: if `x₀ ≠ c`, `x₀ ∉ X`, `c ∉ X`, and
every `x ∈ X` gives a maximum-weight upper set `Finset.univ \ {x₀, c, x}` in `ℱ`, then for
`3 ≤ #X` at least `(Fintype.card V - 2).choose 3 - 1` flags with lower set `{x₀}` lie outside
`ℱ`. -/
theorem le_card_notMem_of_star_max_upperWeight_of_three_le
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {x₀ c : V} {X : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hne : x₀ ≠ c) (hx₀ : x₀ ∉ X) (hc : c ∉ X)
    (hw : ∀ x ∈ X, upperWeight ℱ (Finset.univ \ {x₀, c, x}) = Fintype.card V - 3)
    (hX : 3 ≤ #X) :
    (Fintype.card V - 2).choose 3 - 1 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = {x₀} ∧ f ∉ ℱ) := by
  let 𝒮 := (Finset.univ \ {x₀, c}).powersetCard 3
  have h𝒮_card : #𝒮 = (Fintype.card V - 2).choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_pair hne]
  have hle : #(𝒮.erase X) ≤
      #(Finset.univ.filter
        fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = {x₀} ∧ f ∉ ℱ) := by
    refine card_le_card_notMem_of_compl_subset h7 hind (Finset.card_singleton x₀) fun C hC ↦ ?_
    have hCX : C ≠ X := Finset.ne_of_mem_erase hC
    obtain ⟨hC_sub, hC3⟩ := Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hC)
    have hnotX : ¬ X ⊆ C := fun hsub ↦
      hCX (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact star_compl_witness hne hx₀ hc hw hC_sub hC3 hnotX
  have herase : #𝒮 - 1 ≤ #(𝒮.erase X) := Finset.pred_card_le_card_erase
  rw [h𝒮_card] at herase
  exact herase.trans hle

/-- Star-of-maximal-weights missing-flag bound for `4 ≤ #X`: if `x₀ ≠ c`, `x₀ ∉ X`, `c ∉ X`, and
every `x ∈ X` gives a maximum-weight upper set `Finset.univ \ {x₀, c, x}` in `ℱ`, then for
`4 ≤ #X` at least `(Fintype.card V - 2).choose 3` flags with lower set `{x₀}` lie outside `ℱ`. -/
theorem le_card_notMem_of_star_max_upperWeight
    {ℱ : Finset (TwoFlag V 1 (Fintype.card V - 3))} {x₀ c : V} {X : Finset V}
    (h7 : 7 ≤ Fintype.card V)
    (hind : (twoFlagGraph V 1 (Fintype.card V - 3)).IsIndepSet
      (ℱ : Set (TwoFlag V 1 (Fintype.card V - 3))))
    (hne : x₀ ≠ c) (hx₀ : x₀ ∉ X) (hc : c ∉ X)
    (hw : ∀ x ∈ X, upperWeight ℱ (Finset.univ \ {x₀, c, x}) = Fintype.card V - 3)
    (hX : 4 ≤ #X) :
    (Fintype.card V - 2).choose 3 ≤
      #(Finset.univ.filter fun f : TwoFlag V 1 (Fintype.card V - 3) ↦ f.lower = {x₀} ∧ f ∉ ℱ) := by
  let 𝒮 := (Finset.univ \ {x₀, c}).powersetCard 3
  have h𝒮_card : #𝒮 = (Fintype.card V - 2).choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_pair hne]
  rw [← h𝒮_card]
  refine card_le_card_notMem_of_compl_subset h7 hind (Finset.card_singleton x₀) fun C hC ↦ ?_
  obtain ⟨hC_sub, hC3⟩ := Finset.mem_powersetCard.mp hC
  have hnotX : ¬ X ⊆ C := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub; omega
  exact star_compl_witness hne hx₀ hc hw hC_sub hC3 hnotX

end TechnicalWeightBounds

end TwoFlag

end Papers.arxiv_2506_20556
