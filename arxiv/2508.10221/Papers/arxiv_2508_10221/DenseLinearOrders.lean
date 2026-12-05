module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Ginsburg and Bill Sands,
   "Cutsets in ${\mathcal P}(X)$", arXiv:2508.10221 (v1), https://arxiv.org/abs/2508.10221v1.
   Original paper copyright (c) 2025 John Ginsburg and Bill Sands, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_10221.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Chains in Power Sets and Dense Subsets of Dense Linear Orders

This module formalizes the bidirectional relationship between large chains in power sets
$\mathcal{P}(X)$ and dense subsets of densely ordered linear orders from the Section 2 Remark and
Section 3 countable-case sharpening of John Ginsburg and Bill Sands, *Cutsets in $\mathcal{P}(X)$*
(`arXiv:2508.10221v1`), inside `namespace Papers.arxiv_2508_10221` under standard Lean axioms.

## Main declarations

- Chains from dense subsets of dense linear orders and Dedekind-cut chain in `Set ℕ`:
  - `exists_isChain_card_ge_of_denselyOrdered_dense`
  - `exists_isChain_nat_card_two_pow_aleph0_and_card_sdiff_eq`
- Rational jump-filling of maximal chains in `Set (X × ℚ)` and Remark equivalences:
  - `prod_univ_mem_jumpFilledChain`
  - `jumpFilledStep_mem_jumpFilledChain`
  - `isChain_jumpFilledChain`
  - `denselyOrdered_jumpFilledChain`
  - `exists_denselyOrdered_dense_of_exists_isChain_card_ge`
  - `forall_exists_isChain_card_ge_iff_exists_denselyOrdered_dense`
  - `exists_isChain_card_ge_iff_exists_denselyOrdered_dense`
  - `remark_nonempty_witness`
- Concrete discrepancy witness on `Set ℕ`:
  - `exists_isMaxChain_nat_card_two_pow_not_denselyOrdered_and_not_dense_atoms`

## Source correspondence

- `cutsetsfinal.tex` (`arXiv:2508.10221v1`):
  - Section 2, Remark (lines 125–142): equivalence between the existence of chains of cardinality
    $\ge \lambda$ in $\mathcal{P}(X)$ for $|X| = \kappa$ and the existence of a densely ordered
    linear order of cardinality $\ge \lambda$ with a dense subset of cardinality $\kappa$, stated
    in the source for $\kappa < \lambda \le 2^{\kappa}$
    (`exists_isChain_card_ge_iff_exists_denselyOrdered_dense`, `remark_nonempty_witness`), together
    with the general infinite-$\kappa$ versions
    (`exists_isChain_card_ge_of_denselyOrdered_dense`,
    `exists_denselyOrdered_dense_of_exists_isChain_card_ge`,
    `forall_exists_isChain_card_ge_iff_exists_denselyOrdered_dense`), rational jump-filling
    (`jumpFilledStep`, `jumpFilledChain`), and concrete maximal-chain discrepancy witness on
    `Set ℕ` (`exists_isMaxChain_nat_card_two_pow_not_denselyOrdered_and_not_dense_atoms`).
  - Section 3, Theorem 2 proof (line 169): Dedekind-cut chain in `Set ℕ` of cardinality
    $2^{\aleph_0}$ from $(\mathbb{Q}, \mathbb{R})$ with infinite pairwise differences
    (`exists_isChain_nat_card_two_pow_aleph0_and_card_sdiff_eq`).

## Formalization notes

- In the Section 2 Remark proof sketch of `(i) → (ii)` (lines 140–141), extending a chain in
  $\mathcal{P}(X)$ to a maximal chain $M$ does not make $M$ itself densely ordered when
  $X \neq \emptyset$ (`Set.not_denselyOrdered_of_isMaxChain`), nor is $\{M(x) : x \in X\}$
  necessarily dense in the order topology on $M$
  (`exists_isMaxChain_nat_card_two_pow_not_denselyOrdered_and_not_dense_atoms`). Replacing each
  covering jump $(U(x), M(x))$ of $M$ by a rational interval inside
  $\mathcal{P}(X \times \mathbb{Q})$ (`jumpFilledChain`) yields a densely ordered linear order
  of cardinality $\ge |M| \ge \lambda$ with a dense subset of cardinality
  $|X \times \mathbb{Q}| = \kappa$, establishing the equivalence in full.
-/

public section

namespace Papers.arxiv_2508_10221

universe u

open Cardinal Set

/-! ### 1. Chains from Dense Subsets of Dense Linear Orders and Dedekind Cuts -/

/-- If `L` is a densely ordered linear order equipped with the order topology with `lam ≤ #L`, and
`D : Set L` is topologically dense in `L` with `#D = κ`, then for every type `X` in the same
universe with `#X = κ`, `Set X` contains a chain under inclusion of cardinality at least `lam`. -/
theorem exists_isChain_card_ge_of_denselyOrdered_dense
    {L : Type u} [LinearOrder L] [TopologicalSpace L] [OrderTopology L] [DenselyOrdered L]
    {κ lam : Cardinal.{u}} (hl : lam ≤ #L) {D : Set L} (hD : Dense D) (hDcard : #D = κ)
    {X : Type u} (hX : #X = κ) :
    ∃ C : Set (Set X), IsChain (· ⊆ ·) C ∧ lam ≤ #C := by
  let cut : L → Set D := fun x ↦ {d : D | d.1 < x}
  have hmono : Monotone cut := fun _ _ hxy _ hd ↦ lt_of_lt_of_le hd hxy
  have hinj : Function.Injective cut := by
    intro x y hxy
    have hle : ∀ a b : L, cut a ⊆ cut b → a ≤ b := by
      intro a b hsub
      by_contra hnot
      have hba : b < a := lt_of_not_ge hnot
      obtain ⟨d, hdD, hbd, hda⟩ := hD.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hba)
      have hdb : d < b := hsub (show (⟨d, hdD⟩ : D) ∈ cut a from hda)
      exact lt_asymm hbd hdb
    exact le_antisymm (hle x y hxy.le) (hle y x hxy.ge)
  obtain ⟨e⟩ := Cardinal.eq.mp (hDcard.trans hX.symm)
  let F : L → Set X := fun x ↦ e '' cut x
  have hF_mono : Monotone F := fun _ _ hxy ↦ Set.image_mono (hmono hxy)
  have hF_inj : Function.Injective F :=
    fun _ _ h ↦ hinj ((Set.image_eq_image e.injective).mp h)
  refine ⟨Set.range F, hF_mono.isChain_range, ?_⟩
  rwa [Cardinal.mk_range_eq F hF_inj]

private lemma infinite_rat_cut_sdiff {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ({q : ℚ | (q : ℝ) < r₂} \ {q : ℚ | (q : ℝ) < r₁}).Infinite := by
  let S : Set ℚ := {q : ℚ | r₁ < (q : ℝ) ∧ (q : ℝ) < r₂}
  have hsub : S ⊆ {q : ℚ | (q : ℝ) < r₂} \ {q : ℚ | (q : ℝ) < r₁} :=
    fun _ hq ↦ ⟨hq.2, not_lt.mpr hq.1.le⟩
  have hS_inf : S.Infinite := by
    intro hfin
    obtain ⟨q₀, hq₀_left, hq₀_right⟩ := exists_rat_btwn hr
    obtain ⟨q_min, hq_min⟩ := hfin.exists_minimal ⟨q₀, hq₀_left, hq₀_right⟩
    obtain ⟨q', hq'_left, hq'_right⟩ := exists_rat_btwn hq_min.prop.1
    have hq'_mem : q' ∈ S := ⟨hq'_left, hq'_right.trans hq_min.prop.2⟩
    have hlt : q' < q_min := Rat.cast_lt.mp hq'_right
    exact hlt.not_ge (hq_min.le_of_le hq'_mem hlt.le)
  exact hS_inf.mono hsub

/-- There exists a chain `A` in `Set ℕ` under inclusion of cardinality `2 ^ ℵ₀` such that every
strict pair `Y ⊂ X` of members of `A` has set difference `X \ Y` of cardinality `ℵ₀`. -/
theorem exists_isChain_nat_card_two_pow_aleph0_and_card_sdiff_eq :
    ∃ A : Set (Set ℕ),
      IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀ ∧
        ∀ ⦃X Y : Set ℕ⦄, X ∈ A → Y ∈ A → Y ⊂ X → #↥(X \ Y) = ℵ₀ := by
  let cut : ℝ → Set ℚ := fun r ↦ {q : ℚ | (q : ℝ) < r}
  have hcut_strict : StrictMono cut := by
    intro r₁ r₂ hr
    refine ssubset_iff_subset_ne.mpr ⟨fun _ hq ↦ hq.trans hr, fun heq ↦ ?_⟩
    obtain ⟨q, hq₂, hq₁⟩ := (infinite_rat_cut_sdiff hr).nonempty
    have hq₁_mem : q ∈ cut r₁ := heq.symm ▸ hq₂
    exact hq₁ hq₁_mem
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mkRat.trans Cardinal.mk_nat.symm)
  let F : ℝ → Set ℕ := fun r ↦ e '' cut r
  have hF_strict : StrictMono F := fun r₁ r₂ hr ↦
    (e.toOrderIsoSet.lt_iff_lt).mpr (hcut_strict hr)
  refine ⟨Set.range F, hF_strict.monotone.isChain_range, ?_, ?_⟩
  · rw [Cardinal.mk_range_eq F hF_strict.injective, Cardinal.mk_real,
      Cardinal.two_power_aleph0]
  · rintro _ _ ⟨r₂, rfl⟩ ⟨r₁, rfl⟩ hYX
    have hr : r₁ < r₂ := hF_strict.lt_iff_lt.mp hYX
    have hdiff_eq : F r₂ \ F r₁ = e '' (cut r₂ \ cut r₁) :=
      (Set.image_sdiff e.injective (cut r₂) (cut r₁)).symm
    rw [hdiff_eq, Cardinal.mk_image_eq e.injective]
    have hinf_coe : Infinite ↥(cut r₂ \ cut r₁) :=
      (cut r₂ \ cut r₁).infinite_coe_iff.mpr (infinite_rat_cut_sdiff hr)
    have hge : ℵ₀ ≤ #↥(cut r₂ \ cut r₁) := Cardinal.aleph0_le_mk _
    have hle : #↥(cut r₂ \ cut r₁) ≤ ℵ₀ :=
      (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mkRat
    exact le_antisymm hle hge

/-! ### 2. Rational Jump-Filling of Maximal Chains in `Set (X × ℚ)` -/

section JumpFilledChain

variable {X : Type u}

/-- For every `A ∈ M`, the cylinder `A ×ˢ Set.univ` belongs to `jumpFilledChain M`. -/
theorem prod_univ_mem_jumpFilledChain {M : Set (Set X)} {A : Set X} (hA : A ∈ M) :
    A ×ˢ (Set.univ : Set ℚ) ∈ jumpFilledChain M :=
  mem_jumpFilledChain_iff.mpr (Or.inl ⟨A, hA, rfl⟩)

/-- Every rational interpolation step `jumpFilledStep M x q` belongs to `jumpFilledChain M`. -/
theorem jumpFilledStep_mem_jumpFilledChain (M : Set (Set X)) (x : X) (q : ℚ) :
    jumpFilledStep M x q ∈ jumpFilledChain M :=
  mem_jumpFilledChain_iff.mpr (Or.inr ⟨x, q, rfl⟩)

private lemma prod_univ_rat_subset_iff {A B : Set X} :
    A ×ˢ (Set.univ : Set ℚ) ⊆ B ×ˢ (Set.univ : Set ℚ) ↔ A ⊆ B :=
  ⟨fun h a ha ↦ (@h (a, 0) ⟨ha, trivial⟩).1, fun h _ hp ↦ ⟨h hp.1, trivial⟩⟩

private lemma jumpFilledStep_ssubset_prod_univ {M : Set (Set X)} (hM : IsMaxChain (· ⊆ ·) M)
    {A : Set X} (hA : A ∈ M) {x : X} (hx : x ∈ A) (q : ℚ) :
    jumpFilledStep M x q ⊂ A ×ˢ (Set.univ : Set ℚ) := by
  have hpred_sub : maxChainPred M x ⊆ A :=
    (maxChainPred_ssubset_maxChainAtom hM x).subset.trans ((maxChainAtom_subset_iff hA).mpr hx)
  refine ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
  · rcases mem_jumpFilledStep_iff.mp hp with hp1 | ⟨rfl, _⟩
    · exact ⟨hpred_sub hp1, trivial⟩
    · exact ⟨hx, trivial⟩
  · have hmem : (x, q) ∈ jumpFilledStep M x q := heq.symm ▸ ⟨hx, trivial⟩
    rcases mem_jumpFilledStep_iff.mp hmem with hx_pred | ⟨_, hqq⟩
    · exact notMem_maxChainPred_self M x hx_pred
    · exact lt_irrefl q hqq

private lemma prod_univ_ssubset_jumpFilledStep {M : Set (Set X)} {A : Set X} (hA : A ∈ M)
    {x : X} (hx : x ∉ A) (q : ℚ) :
    A ×ˢ (Set.univ : Set ℚ) ⊂ jumpFilledStep M x q := by
  have hA_sub : A ⊆ maxChainPred M x := (subset_maxChainPred_iff hA).mpr hx
  refine ssubset_iff_subset_ne.mpr
    ⟨fun p hp ↦ mem_jumpFilledStep_iff.mpr (Or.inl (hA_sub hp.1)), fun heq ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_lt q
  have hmem : (x, r) ∈ A ×ˢ (Set.univ : Set ℚ) :=
    heq ▸ mem_jumpFilledStep_iff.mpr (Or.inr ⟨rfl, hr⟩)
  exact hx hmem.1

private lemma jumpFilledStep_strictMono_right (M : Set (Set X)) (x : X) :
    StrictMono (jumpFilledStep M x) := by
  intro q r hqr
  refine ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
  · rcases mem_jumpFilledStep_iff.mp hp with hp1 | ⟨hp1, hp2⟩
    · exact mem_jumpFilledStep_iff.mpr (Or.inl hp1)
    · exact mem_jumpFilledStep_iff.mpr (Or.inr ⟨hp1, hp2.trans hqr⟩)
  · have hmem : (x, q) ∈ jumpFilledStep M x q :=
      heq.symm ▸ mem_jumpFilledStep_iff.mpr (Or.inr ⟨rfl, hqr⟩)
    rcases mem_jumpFilledStep_iff.mp hmem with hx_pred | ⟨_, hqq⟩
    · exact notMem_maxChainPred_self M x hx_pred
    · exact lt_irrefl q hqq

private lemma jumpFilledStep_ssubset_of_maxChainAtom_ssubset {M : Set (Set X)}
    (hM : IsMaxChain (· ⊆ ·) M) {x y : X} (hxy : maxChainAtom M x ⊂ maxChainAtom M y)
    (q r : ℚ) :
    jumpFilledStep M x q ⊂ jumpFilledStep M y r := by
  have hy_not : y ∉ maxChainAtom M x :=
    fun hy ↦ hxy.not_ge ((maxChainAtom_subset_iff (maxChainAtom_mem hM x)).mpr hy)
  exact (jumpFilledStep_ssubset_prod_univ hM (maxChainAtom_mem hM x)
    (mem_maxChainAtom_self M x) q).trans
    (prod_univ_ssubset_jumpFilledStep (maxChainAtom_mem hM x) hy_not r)

private lemma maxChainAtom_ssubset_or_ssubset_of_ne {M : Set (Set X)}
    (hM : IsMaxChain (· ⊆ ·) M) {x y : X} (hne : x ≠ y) :
    maxChainAtom M x ⊂ maxChainAtom M y ∨ maxChainAtom M y ⊂ maxChainAtom M x := by
  have hatom_ne : maxChainAtom M x ≠ maxChainAtom M y :=
    fun h ↦ hne (maxChainAtom_injective hM h)
  rcases hM.isChain.total (maxChainAtom_mem hM x) (maxChainAtom_mem hM y) with hsub | hsup
  · exact Or.inl (ssubset_iff_subset_ne.mpr ⟨hsub, hatom_ne⟩)
  · exact Or.inr (ssubset_iff_subset_ne.mpr ⟨hsup, hatom_ne.symm⟩)

private lemma jumpFilledStep_injective {M : Set (Set X)} (hM : IsMaxChain (· ⊆ ·) M) :
    Function.Injective (fun p : X × ℚ ↦ jumpFilledStep M p.1 p.2) := by
  rintro ⟨x, q⟩ ⟨y, r⟩ heq
  by_cases hxy : x = y
  · subst hxy
    exact Prod.ext rfl ((jumpFilledStep_strictMono_right M x).injective heq)
  · rcases maxChainAtom_ssubset_or_ssubset_of_ne hM hxy with hlt | hgt
    · exact ((jumpFilledStep_ssubset_of_maxChainAtom_ssubset hM hlt q r).ne heq).elim
    · exact ((jumpFilledStep_ssubset_of_maxChainAtom_ssubset hM hgt r q).ne heq.symm).elim

/-- For any maximal chain `M` in `Set X`, `jumpFilledChain M` is a chain in `Set (X × ℚ)`
under inclusion. -/
theorem isChain_jumpFilledChain {M : Set (Set X)} (hM : IsMaxChain (· ⊆ ·) M) :
    IsChain (· ⊆ ·) (jumpFilledChain M) := by
  intro S₁ h₁ S₂ h₂ _
  rcases mem_jumpFilledChain_iff.mp h₁ with ⟨A, hA, rfl⟩ | ⟨x, q, rfl⟩
  · rcases mem_jumpFilledChain_iff.mp h₂ with ⟨B, hB, rfl⟩ | ⟨y, r, rfl⟩
    · rcases hM.isChain.total hA hB with hAB | hBA
      · exact Or.inl (prod_univ_rat_subset_iff.mpr hAB)
      · exact Or.inr (prod_univ_rat_subset_iff.mpr hBA)
    · by_cases hy : y ∈ A
      · exact Or.inr (jumpFilledStep_ssubset_prod_univ hM hA hy r).subset
      · exact Or.inl (prod_univ_ssubset_jumpFilledStep hA hy r).subset
  · rcases mem_jumpFilledChain_iff.mp h₂ with ⟨B, hB, rfl⟩ | ⟨y, r, rfl⟩
    · by_cases hx : x ∈ B
      · exact Or.inl (jumpFilledStep_ssubset_prod_univ hM hB hx q).subset
      · exact Or.inr (prod_univ_ssubset_jumpFilledStep hB hx q).subset
    · by_cases hxy : x = y
      · subst hxy
        rcases le_total q r with hqr | hrq
        · exact Or.inl ((jumpFilledStep_strictMono_right M x).monotone hqr)
        · exact Or.inr ((jumpFilledStep_strictMono_right M x).monotone hrq)
      · rcases maxChainAtom_ssubset_or_ssubset_of_ne hM hxy with hlt | hgt
        · exact Or.inl (jumpFilledStep_ssubset_of_maxChainAtom_ssubset hM hlt q r).subset
        · exact Or.inr (jumpFilledStep_ssubset_of_maxChainAtom_ssubset hM hgt r q).subset

private lemma exists_jumpFilledStep_between {M : Set (Set X)} (hM : IsMaxChain (· ⊆ ·) M)
    {s₁ s₂ : ↥(jumpFilledChain M)} (h : s₁ < s₂) :
    ∃ (x : X) (q : ℚ),
      s₁ < ⟨jumpFilledStep M x q, jumpFilledStep_mem_jumpFilledChain M x q⟩ ∧
        ⟨jumpFilledStep M x q, jumpFilledStep_mem_jumpFilledChain M x q⟩ < s₂ := by
  rcases s₁ with ⟨S₁, h₁⟩
  rcases s₂ with ⟨S₂, h₂⟩
  change S₁ ⊂ S₂ at h
  rcases mem_jumpFilledChain_iff.mp h₁ with ⟨A, hA, rfl⟩ | ⟨x, q, rfl⟩
  · rcases mem_jumpFilledChain_iff.mp h₂ with ⟨B, hB, rfl⟩ | ⟨y, r, rfl⟩
    · have hAB : A ⊂ B := ssubset_iff_subset_ne.mpr
        ⟨prod_univ_rat_subset_iff.mp h.subset, fun heq ↦ h.ne (heq ▸ rfl)⟩
      obtain ⟨x, hxB, hxA⟩ := exists_of_ssubset hAB
      exact ⟨x, 0, prod_univ_ssubset_jumpFilledStep hA hxA 0,
        jumpFilledStep_ssubset_prod_univ hM hB hxB 0⟩
    · have hyA : y ∉ A :=
        fun hy ↦ lt_asymm h (jumpFilledStep_ssubset_prod_univ hM hA hy r)
      obtain ⟨t, htr⟩ := exists_lt r
      exact ⟨y, t, prod_univ_ssubset_jumpFilledStep hA hyA t,
        jumpFilledStep_strictMono_right M y htr⟩
  · rcases mem_jumpFilledChain_iff.mp h₂ with ⟨B, hB, rfl⟩ | ⟨y, r, rfl⟩
    · have hxB : x ∈ B := by
        by_contra hxB
        exact lt_asymm h (prod_univ_ssubset_jumpFilledStep hB hxB q)
      obtain ⟨t, hqt⟩ := exists_gt q
      exact ⟨x, t, jumpFilledStep_strictMono_right M x hqt,
        jumpFilledStep_ssubset_prod_univ hM hB hxB t⟩
    · by_cases hxy : x = y
      · subst hxy
        have hqr : q < r := (jumpFilledStep_strictMono_right M x).lt_iff_lt.mp h
        obtain ⟨t, hqt, htr⟩ := exists_between hqr
        exact ⟨x, t, jumpFilledStep_strictMono_right M x hqt,
          jumpFilledStep_strictMono_right M x htr⟩
      · rcases maxChainAtom_ssubset_or_ssubset_of_ne hM hxy with hlt | hgt
        · obtain ⟨t, hqt⟩ := exists_gt q
          exact ⟨x, t, jumpFilledStep_strictMono_right M x hqt,
            jumpFilledStep_ssubset_of_maxChainAtom_ssubset hM hlt t r⟩
        · exact (lt_asymm h
            (jumpFilledStep_ssubset_of_maxChainAtom_ssubset hM hgt r q)).elim

/-- For any maximal chain `M` in `Set X`, the subtype `↥(jumpFilledChain M)` is densely ordered
under inclusion. -/
theorem denselyOrdered_jumpFilledChain {M : Set (Set X)} (hM : IsMaxChain (· ⊆ ·) M) :
    DenselyOrdered ↥(jumpFilledChain M) :=
  ⟨fun _ _ h ↦
    let ⟨x, q, h₁, h₂⟩ := exists_jumpFilledStep_between hM h
    ⟨⟨jumpFilledStep M x q, jumpFilledStep_mem_jumpFilledChain M x q⟩, h₁, h₂⟩⟩

end JumpFilledChain

@[instance_reducible]
private noncomputable def linearOrderOfIsChain {α : Type u} [PartialOrder α] {s : Set α}
    (hs : IsChain (· ≤ ·) s) : LinearOrder s where
  le_total a b := hs.total a.2 b.2
  toDecidableLE := Classical.decRel _

/-- If `κ` is an infinite cardinal and a set `X : Type u` of cardinality `κ` admits a chain in
`Set X` of cardinality at least `lam`, then there exists a densely ordered linear order `L : Type u`
equipped with the order topology of cardinality at least `lam` possessing a topologically dense
subset `D : Set L` of cardinality `κ`. -/
theorem exists_denselyOrdered_dense_of_exists_isChain_card_ge
    {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X : Type u} (hX : #X = κ)
    (hex : ∃ C : Set (Set X), IsChain (· ⊆ ·) C ∧ lam ≤ #C) :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L)
      (_ : OrderTopology L) (_ : DenselyOrdered L) (D : Set L),
      lam ≤ #L ∧ Dense D ∧ #D = κ := by
  obtain ⟨C₀, hC₀_chain, hC₀_card⟩ := hex
  obtain ⟨M, hM, hC₀M⟩ := hC₀_chain.exists_maxChain
  let L : Type u := ↥(jumpFilledChain M)
  let linL : LinearOrder L := linearOrderOfIsChain (isChain_jumpFilledChain hM)
  let topL : TopologicalSpace L := @Preorder.topology L linL.toPreorder
  have hordL : @OrderTopology L topL linL.toPreorder :=
    @OrderTopology.mk L topL linL.toPreorder rfl
  have hdenseOrdL : @DenselyOrdered L linL.toLT := denselyOrdered_jumpFilledChain hM
  let psi : X × ℚ → L := fun p ↦
    ⟨jumpFilledStep M p.1 p.2, jumpFilledStep_mem_jumpFilledChain M p.1 p.2⟩
  let D : Set L := Set.range psi
  have hX_ne : Nonempty X :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hX]; exact (aleph0_pos.trans_le hκ).ne')
  obtain ⟨x₀⟩ := hX_ne
  have hnontrivL : Nontrivial L :=
    ⟨psi (x₀, 0), psi (x₀, 1), fun h ↦ by
      have hinj := jumpFilledStep_injective hM (congrArg Subtype.val h)
      exact zero_ne_one (congrArg Prod.snd hinj)⟩
  have hD_dense : @Dense L topL D :=
    @dense_of_exists_between L topL linL hordL hnontrivL D fun _ _ hab ↦ by
      obtain ⟨x, q, h₁, h₂⟩ := exists_jumpFilledStep_between hM hab
      exact ⟨psi (x, q), ⟨(x, q), rfl⟩, h₁, h₂⟩
  have hphi_inj : Function.Injective
      (fun A : M ↦ (⟨A.1 ×ˢ (Set.univ : Set ℚ), prod_univ_mem_jumpFilledChain A.2⟩ : L)) := by
    intro A B h
    exact Subtype.ext (Set.Subset.antisymm
      (prod_univ_rat_subset_iff.mp (congrArg Subtype.val h).le)
      (prod_univ_rat_subset_iff.mp (congrArg Subtype.val h).ge))
  have hlam_L : lam ≤ #L :=
    (hC₀_card.trans (Cardinal.mk_le_mk_of_subset hC₀M)).trans (Cardinal.mk_le_of_injective hphi_inj)
  have hpsi_inj : Function.Injective psi :=
    fun _ _ h ↦ jumpFilledStep_injective hM (congrArg Subtype.val h)
  have hD_card : #D = κ := by
    rw [Cardinal.mk_range_eq psi hpsi_inj, Cardinal.mk_prod, Cardinal.lift_uzero,
      Cardinal.mkRat, Cardinal.lift_aleph0, hX]
    exact Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
  exact ⟨L, linL, topL, hordL, hdenseOrdL, D, hlam_L, hD_dense, hD_card⟩

/-- For every infinite cardinal `κ` and every cardinal `lam` in the same universe, every set `X`
of cardinality `κ` admits a chain in `Set X` of cardinality at least `lam` if and only if there
exists a densely ordered linear order `L` equipped with the order topology of cardinality at least
`lam` possessing a topologically dense subset `D` of cardinality `κ`. -/
theorem forall_exists_isChain_card_ge_iff_exists_denselyOrdered_dense
    {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (∀ (X : Type u), #X = κ → ∃ C : Set (Set X), IsChain (· ⊆ ·) C ∧ lam ≤ #C) ↔
      ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L)
        (_ : OrderTopology L) (_ : DenselyOrdered L) (D : Set L),
        lam ≤ #L ∧ Dense D ∧ #D = κ := by
  refine ⟨fun h ↦ exists_denselyOrdered_dense_of_exists_isChain_card_ge hκ
    (Cardinal.mk_ord_toType κ) (h κ.ord.ToType (Cardinal.mk_ord_toType κ)), ?_⟩
  rintro ⟨L, linL, topL, hordL, hdenseOrdL, D, hl, hD, hDcard⟩ X hX
  exact @exists_isChain_card_ge_of_denselyOrdered_dense L linL topL hordL hdenseOrdL κ lam
    hl D hD hDcard X hX

/-- Section 2 Remark of Ginsburg–Sands: for every infinite cardinal `κ`, every cardinal `lam`,
and any set `X : Type u` of cardinality `κ`, `Set X` contains a chain under inclusion of cardinality
at least `lam` if and only if there exists a densely ordered linear order `L : Type u` equipped with
the order topology of cardinality at least `lam` possessing a topologically dense subset `D : Set L`
of cardinality `κ` (generalizing the paper's stated range `κ < lam ≤ 2 ^ κ`). -/
theorem exists_isChain_card_ge_iff_exists_denselyOrdered_dense
    {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X : Type u} (hX : #X = κ) :
    (∃ C : Set (Set X), IsChain (· ⊆ ·) C ∧ lam ≤ #C) ↔
      ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L)
        (_ : OrderTopology L) (_ : DenselyOrdered L) (D : Set L),
        lam ≤ #L ∧ Dense D ∧ #D = κ :=
  ⟨exists_denselyOrdered_dense_of_exists_isChain_card_ge hκ hX,
    fun ⟨L, linL, topL, hordL, hdenseOrdL, D, hl, hD, hDcard⟩ ↦
      @exists_isChain_card_ge_of_denselyOrdered_dense L linL topL hordL hdenseOrdL κ lam
        hl D hD hDcard X hX⟩

/-- Joint non-vacuity witness for the Section 2 Remark at `κ = ℵ₀` and `lam = 2 ^ ℵ₀` on
`ULift.{u} ℕ`: verifies `ℵ₀ ≤ κ ∧ κ < lam ∧ lam ≤ 2 ^ κ`, `#(ULift.{u} ℕ) = κ`, and both sides
of `exists_isChain_card_ge_iff_exists_denselyOrdered_dense`. -/
theorem remark_nonempty_witness :
    (ℵ₀ ≤ (ℵ₀ : Cardinal.{u}) ∧
      (ℵ₀ : Cardinal.{u}) < (2 : Cardinal.{u}) ^ ℵ₀ ∧
      (2 : Cardinal.{u}) ^ ℵ₀ ≤ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})) ∧
      #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) ∧
      (∃ C : Set (Set (ULift.{u} ℕ)),
        IsChain (· ⊆ ·) C ∧ (2 : Cardinal.{u}) ^ ℵ₀ ≤ #C) ∧
      (∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L)
        (_ : OrderTopology L) (_ : DenselyOrdered L) (D : Set L),
        (2 : Cardinal.{u}) ^ ℵ₀ ≤ #L ∧ Dense D ∧ #D = (ℵ₀ : Cardinal.{u})) := by
  have hcard : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  obtain ⟨A₀, hA₀_chain, hA₀_mk, -⟩ :=
    exists_isChain_nat_card_two_pow_aleph0_and_card_sdiff_eq
  let Ψ : Set ℕ ≃o Set (ULift.{u} ℕ) := (Equiv.ulift.symm : ℕ ≃ ULift.{u} ℕ).toOrderIsoSet
  have hC : ∃ C : Set (Set (ULift.{u} ℕ)),
      IsChain (· ⊆ ·) C ∧ (2 : Cardinal.{u}) ^ ℵ₀ ≤ #C := by
    refine ⟨Ψ '' A₀, hA₀_chain.image_of_map_rel _ _ _ fun _ _ h ↦ Ψ.monotone h, ?_⟩
    have heqv : ↥(Ψ '' A₀) ≃ ↥A₀ := (Ψ.toEquiv.image A₀).symm
    have hlift : Cardinal.lift.{0} #(Ψ '' A₀) = Cardinal.lift.{u} #A₀ :=
      Cardinal.lift_mk_eq'.mpr ⟨heqv⟩
    rw [Cardinal.lift_uzero, hA₀_mk, Cardinal.lift_power, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0] at hlift
    exact hlift.ge
  have hL :=
    (exists_isChain_card_ge_iff_exists_denselyOrdered_dense
      (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀)
      hcard).mp hC
  exact ⟨⟨le_rfl, Cardinal.cantor _, le_rfl⟩, hcard, hC, hL⟩

/-! ### 3. Concrete Discrepancy Witness on `Set ℕ` -/

private lemma insert_zero_image_succ_subset_iff {S T : Set ℕ} :
    insert 0 (Nat.succ '' S) ⊆ insert 0 (Nat.succ '' T) ↔ S ⊆ T := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ insert_subset_insert (image_mono h)⟩
  have hmem : n + 1 ∈ insert 0 (Nat.succ '' T) := h (mem_insert_of_mem 0 ⟨n, hn, rfl⟩)
  rcases mem_insert_iff.mp hmem with hzero | ⟨m, hm, hsucc⟩
  · exact (Nat.succ_ne_zero n hzero).elim
  · exact Nat.succ.inj hsucc ▸ hm

/-- There exists a maximal chain `M` in `Set ℕ` of cardinality `2 ^ ℵ₀` such that `M` is neither
densely ordered under inclusion nor has `{A : M | A.1 ∈ Set.range (maxChainAtom M)}`
topologically dense in `Preorder.topology M`. -/
theorem exists_isMaxChain_nat_card_two_pow_not_denselyOrdered_and_not_dense_atoms :
    ∃ M : Set (Set ℕ),
      IsMaxChain (· ⊆ ·) M ∧ #M = 2 ^ ℵ₀ ∧ ¬ DenselyOrdered M ∧
        ¬ @Dense M (Preorder.topology M) {A : M | A.1 ∈ Set.range (maxChainAtom M)} := by
  obtain ⟨A₀, hA₀_chain, hA₀_card, -⟩ :=
    exists_isChain_nat_card_two_pow_aleph0_and_card_sdiff_eq
  obtain ⟨M', hM', hA₀M'⟩ := hA₀_chain.exists_maxChain
  let shift : Set ℕ → Set ℕ := fun S ↦ insert 0 (Nat.succ '' S)
  have hshift_inj : Function.Injective shift := fun S T h ↦
    Subset.antisymm (insert_zero_image_succ_subset_iff.mp h.le)
      (insert_zero_image_succ_subset_iff.mp h.ge)
  let M : Set (Set ℕ) := insert ∅ (shift '' M')
  have hchain_shift : IsChain (· ⊆ ·) (shift '' M') :=
    hM'.isChain.image_of_map_rel _ _ _ fun _ _ h ↦ insert_zero_image_succ_subset_iff.mpr h
  have hchainM : IsChain (· ⊆ ·) M :=
    hchain_shift.insert fun _ _ _ ↦ Or.inl (empty_subset _)
  have hempty_M' : (∅ : Set ℕ) ∈ M' := hM'.bot_mem
  have hzero_M : ({0} : Set ℕ) ∈ M := by
    have hshift_empty : shift ∅ = {0} := by simp [shift]
    exact mem_insert_of_mem ∅ ⟨∅, hempty_M', hshift_empty⟩
  have hmaxM : IsMaxChain (· ⊆ ·) M := by
    refine ⟨hchainM, fun N hN hMN ↦ Subset.antisymm hMN fun U hUN ↦ ?_⟩
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact mem_insert ∅ _
    · have h0U : 0 ∈ U := by
        rcases hN.total hUN (hMN hzero_M) with hU0 | h0_sub
        · obtain ⟨x, hxU⟩ := hUne
          exact (mem_singleton_iff.mp (hU0 hxU)) ▸ hxU
        · exact h0_sub (mem_singleton 0)
      let S : Set ℕ := Nat.succ ⁻¹' U
      have hU_eq : U = shift S := by
        ext k
        cases k with
        | zero => simp [shift, h0U]
        | succ n => simp [shift, S]
      have hS_chain : IsChain (· ⊆ ·) (insert S M') := by
        refine hM'.isChain.insert fun T hTM' _ ↦ ?_
        have hTN : shift T ∈ N := hMN (mem_insert_of_mem ∅ ⟨T, hTM', rfl⟩)
        rcases hN.total (hU_eq ▸ hUN) hTN with hST | hTS
        · exact Or.inl (insert_zero_image_succ_subset_iff.mp hST)
        · exact Or.inr (insert_zero_image_succ_subset_iff.mp hTS)
      have hSM' : S ∈ M' := (hM'.2 hS_chain (subset_insert S M')).symm ▸ mem_insert S M'
      exact mem_insert_of_mem ∅ ⟨S, hSM', hU_eq.symm⟩
  have hcardM : #M = 2 ^ ℵ₀ := by
    have hge : 2 ^ ℵ₀ ≤ #M := calc
      2 ^ ℵ₀ = #A₀ := hA₀_card.symm
      _ ≤ #M' := Cardinal.mk_le_mk_of_subset hA₀M'
      _ = #(shift '' M') := (Cardinal.mk_image_eq hshift_inj).symm
      _ ≤ #M := Cardinal.mk_le_mk_of_subset (subset_insert ∅ _)
    have hle : #M ≤ 2 ^ ℵ₀ :=
      (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq
        (by rw [Cardinal.mk_set, Cardinal.mk_nat])
    exact le_antisymm hle hge
  have hnot_dense_ord : ¬ DenselyOrdered M := Set.not_denselyOrdered_of_isMaxChain hmaxM
  have hnot_dense_top :
      ¬ @Dense M (Preorder.topology M) {A : M | A.1 ∈ Set.range (maxChainAtom M)} := by
    let topM : TopologicalSpace M := Preorder.topology M
    have hordM : @OrderTopology M topM _ := @OrderTopology.mk M topM _ rfl
    intro hdense
    let u₀ : M := ⟨∅, mem_insert ∅ _⟩
    let u₁ : M := ⟨{0}, hzero_M⟩
    have hu₀₁ : u₀ < u₁ := show (∅ : Set ℕ) ⊂ {0} from ssubset_iff_subset_ne.mpr
      ⟨empty_subset _, fun h ↦ notMem_empty 0 (h.symm ▸ mem_singleton 0)⟩
    have hopen : @IsOpen M topM (Set.Iio u₁) := @isOpen_Iio' M topM _ hordM u₁
    obtain ⟨v, ⟨n, hn⟩, hv_lt⟩ := hdense.exists_mem_open hopen ⟨u₀, hu₀₁⟩
    have hv_empty : v.1 = ∅ := ssubset_singleton_iff.mp hv_lt
    have hn_mem : n ∈ v.1 := hn ▸ Set.mem_maxChainAtom_self M n
    exact notMem_empty n (hv_empty ▸ hn_mem)
  exact ⟨M, hmaxM, hcardM, hnot_dense_ord, hnot_dense_top⟩

end Papers.arxiv_2508_10221
