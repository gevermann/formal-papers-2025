module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.SetCompositions
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decorated Set Compositions and the Second D.I.E. Proof

Formalizes the decorated set compositions, involution $\iota_2$, and Stirling-number alternating
sum identity `\eqref{eq2}` from Section 2.1 of Konvalinka and Petersen, *The Eulerian numbers can
D.I.E.* (`arXiv:2511.19076`, `sec:topology`):
- Decorated set compositions `DecoratedSetComp n k` with `k + 1` highlighted elements (including all
  `i` block-maximal elements) and `k + 1 - i` remarkable (non-maximal highlighted) elements.
- Observation `obs5`: slice bijection `decoratedSetCompWithBlocksEquiv` and enumeration
  $|C_{n, k}^i| = \binom{n - i}{k + 1 - i} \genfrac{\{}{\}}{0pt}{}{n}{i} i!$
  (`card_decoratedSetCompWithBlocks`).
- The leftmost non-anchor toggle involution `iota2` and Equation `\eqref{eq2}`
  (`eulerianNumber_eq_stirling_sum`).

## Main declarations

- `Papers.«arxiv-2511.19076».DecoratedSetComp`,
  `Papers.«arxiv-2511.19076».blockMaxPositions`,
  `Papers.«arxiv-2511.19076».DecoratedSetComp.remarkableCount`,
  `Papers.«arxiv-2511.19076».DecoratedSetComp.sign`: decorated set compositions and sign.
- `Papers.«arxiv-2511.19076».DecoratedSetCompWithBlocks`,
  `Papers.«arxiv-2511.19076».decoratedSetCompWithBlocksEquiv`,
  `Papers.«arxiv-2511.19076».card_decoratedSetCompWithBlocks`: Observation `obs5`.
- `Papers.«arxiv-2511.19076».iota2`,
  `Papers.«arxiv-2511.19076».iota2_involutive`,
  `Papers.«arxiv-2511.19076».iota2_fixed_iff`,
  `Papers.«arxiv-2511.19076».iota2_sign_of_ne`,
  `Papers.«arxiv-2511.19076».eulerianNumber_eq_stirling_sum`: the involution $\iota_2$ and
  Equation `\eqref{eq2}`.

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`):
- Observation `obs5` (Section 2.1, lines 418–420): `DecoratedSetCompWithBlocks`,
  `decoratedSetCompWithBlocksEquiv`, `card_decoratedSetCompWithBlocks`,
  `sign_eq_of_mem_decoratedSetCompWithBlocks`.
- Involution $\iota_2$ and Equation `\eqref{eq2}` (Section 2.1, lines 424–447): `iota2`,
  `iota2_involutive`, `iota2_sign_of_ne`, `iota2_fixed_iff`, `eulerianNumber_eq_stirling_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-- A decorated set composition of `Fin n` with `k + 1` highlighted elements, encoded by its
underlying permutation `perm : Equiv.Perm (Fin n)`, bar positions `bars : Finset (Fin (n - 1))`,
and highlighted positions `highlighted : Finset (Fin n)` such that every descent is separated by a
bar, the rightmost element of every block is highlighted (`bars_highlighted` and
`last_highlighted`), and `highlighted.card = k + 1`. -/
@[ext]
structure DecoratedSetComp (n k : ℕ) where
  /-- The underlying permutation obtained by listing each block in increasing order. -/
  perm : Equiv.Perm (Fin n)
  /-- The set of adjacent gap positions separating consecutive blocks. -/
  bars : Finset (Fin (n - 1))
  /-- The set of highlighted positions in `0, 1, ..., n - 1` (with `k + 1` elements). -/
  highlighted : Finset (Fin n)
  /-- Every descent of `perm` must be separated by a bar. -/
  descents_subset : descents perm ⊆ bars
  /-- Every block-ending position `posLeft r` (`r ∈ bars`) is highlighted. -/
  bars_highlighted : ∀ r ∈ bars, posLeft r ∈ highlighted
  /-- When `0 < n`, the rightmost position `n - 1` (maximal in the final block) is highlighted. -/
  last_highlighted : ∀ hn : 0 < n, ⟨n - 1, by omega⟩ ∈ highlighted
  /-- The total number of highlighted elements is `k + 1`. -/
  highlighted_card : highlighted.card = k + 1

noncomputable instance instFintypeDecoratedSetComp (n k : ℕ) : Fintype (DecoratedSetComp n k) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _)
    { toFun := fun p :
          {p : Equiv.Perm (Fin n) × Finset (Fin (n - 1)) × Finset (Fin n) //
            descents p.1 ⊆ p.2.1 ∧
              (∀ r ∈ p.2.1, posLeft r ∈ p.2.2) ∧
              (∀ hn : 0 < n, ⟨n - 1, by omega⟩ ∈ p.2.2) ∧
              p.2.2.card = k + 1} ↦
        { perm := p.1.1
          bars := p.1.2.1
          highlighted := p.1.2.2
          descents_subset := p.2.1
          bars_highlighted := p.2.2.1
          last_highlighted := p.2.2.2.1
          highlighted_card := p.2.2.2.2 }
      invFun := fun γ ↦ ⟨(γ.perm, γ.bars, γ.highlighted),
        γ.descents_subset, γ.bars_highlighted, γ.last_highlighted, γ.highlighted_card⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun γ ↦ by ext <;> rfl }

/-- The set of block-maximal (rightmost-in-block) positions of a set composition with bars
`bars`. -/
def blockMaxPositions (n : ℕ) (bars : Finset (Fin (n - 1))) : Finset (Fin n) :=
  bars.image posLeft ∪ if hn : 0 < n then {⟨n - 1, by omega⟩} else ∅

private lemma card_blockMaxPositions {n : ℕ} (hn : 1 ≤ n) (bars : Finset (Fin (n - 1))) :
    (blockMaxPositions n bars).card = bars.card + 1 := by
  dsimp only [blockMaxPositions]
  rw [dite_eq_left (by omega : 0 < n)]
  have hdisj : Disjoint (bars.image posLeft) ({⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨r, _, hr⟩
    have := congrArg Fin.val hr
    rw [val_posLeft] at this
    dsimp only at this
    have := r.isLt
    omega
  have hinj : Function.Injective (posLeft (n := n)) := fun r₁ r₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; exact this)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_singleton]

private lemma blockMaxPositions_subset_highlighted {n k : ℕ} (γ : DecoratedSetComp n k) :
    blockMaxPositions n γ.bars ⊆ γ.highlighted := by
  intro a ha
  dsimp only [blockMaxPositions] at ha
  rcases Finset.mem_union.mp ha with hb | hlast
  · rcases Finset.mem_image.mp hb with ⟨r, hr, rfl⟩
    exact γ.bars_highlighted r hr
  · split_ifs at hlast with hn
    · rw [Finset.mem_singleton.mp hlast]
      exact γ.last_highlighted hn
    · simp at hlast

/-- The number of remarkable (non-maximal highlighted) elements in `γ : DecoratedSetComp n k`. -/
def DecoratedSetComp.remarkableCount {n k : ℕ} (γ : DecoratedSetComp n k) : ℕ :=
  (γ.highlighted \ blockMaxPositions n γ.bars).card

/-- The sign `(-1) ^ (# remarkable elements)` of `γ : DecoratedSetComp n k`. -/
def DecoratedSetComp.sign {n k : ℕ} (γ : DecoratedSetComp n k) : ℤ :=
  (-1 : ℤ) ^ γ.remarkableCount

private lemma remarkableCount_eq_sub {n k : ℕ} (hn : 1 ≤ n) (γ : DecoratedSetComp n k) :
    γ.remarkableCount = k - γ.bars.card := by
  dsimp only [DecoratedSetComp.remarkableCount]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (blockMaxPositions_subset_highlighted γ),
    γ.highlighted_card, card_blockMaxPositions hn γ.bars]
  omega

/-- Decorated set compositions of `Fin n` with `k + 1` highlighted elements and `i` blocks
(`C_{n, k}^i`). -/
abbrev DecoratedSetCompWithBlocks (n k i : ℕ) :=
  {γ : DecoratedSetComp n k // γ.bars.card + 1 = i}

/-- Observation `obs5` (bijective decomposition): for `1 ≤ i ≤ k + 1 ≤ n`, `C_{n, k}^i` decomposes
as a set composition `γ : SetComposition n i` together with a `(k + 1 - i)`-subset of the `n - i`
non-maximal positions `Finset.univ \ blockMaxPositions n γ.bars`. -/
def decoratedSetCompWithBlocksEquiv {n k i : ℕ} (hn : 1 ≤ n) (_hi : 1 ≤ i) (hik : i ≤ k + 1) :
    DecoratedSetCompWithBlocks n k i ≃
      (sc : SetComposition n i) ×
        {R : Finset (Fin n) // R ⊆ Finset.univ \ blockMaxPositions n sc.bars ∧
          R.card = k + 1 - i} where
  toFun γ :=
    let sc : SetComposition n i :=
      { perm := γ.1.perm
        bars := γ.1.bars
        descents_subset := γ.1.descents_subset
        blocks_eq := γ.2 }
    ⟨sc, ⟨γ.1.highlighted \ blockMaxPositions n γ.1.bars,
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (blockMaxPositions_subset_highlighted γ.1),
          γ.1.highlighted_card, card_blockMaxPositions hn γ.1.bars, γ.2]⟩⟩
  invFun p :=
    ⟨{ perm := p.1.perm
       bars := p.1.bars
       highlighted := blockMaxPositions n p.1.bars ∪ p.2.1
       descents_subset := p.1.descents_subset
       bars_highlighted := fun r hr ↦ Finset.mem_union_left _ (by
         dsimp only [blockMaxPositions]
         exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩))
       last_highlighted := fun _hn0 ↦ by
         have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ blockMaxPositions n p.1.bars := by
           dsimp only [blockMaxPositions]
           exact Finset.mem_union_right _ (by split_ifs; exact Finset.mem_singleton_self _)
         exact Finset.mem_union_left _ hlast_mem
       highlighted_card := by
         have hdisj : Disjoint (blockMaxPositions n p.1.bars) p.2.1 :=
           Finset.disjoint_left.mpr fun x hx hR ↦
             (Finset.mem_sdiff.mp (p.2.2.1 hR)).2 hx
         rw [Finset.card_union_of_disjoint hdisj, card_blockMaxPositions hn p.1.bars,
           p.1.blocks_eq, p.2.2.2]
         omega }, p.1.blocks_eq⟩
  left_inv γ := by
    ext
    · rfl
    · rfl
    · rename_i a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hm ↦ blockMaxPositions_subset_highlighted γ.1 hm) (fun h' ↦ h'.1),
        fun ha ↦ by by_cases hm : a ∈ blockMaxPositions n γ.1.bars <;> simp [hm, ha]⟩
  right_inv p := by
    ext
    · rfl
    · rfl
    · rename_i a
      have hdisj : Disjoint (blockMaxPositions n p.1.bars) p.2.1 :=
        Finset.disjoint_left.mpr fun x hx hR ↦ (Finset.mem_sdiff.mp (p.2.2.1 hR)).2 hx
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
        fun ha ↦ ⟨Or.inr ha, Finset.disjoint_right.mp hdisj ha⟩⟩

/-- Observation `obs5`: for `1 ≤ i ≤ k + 1 ≤ n`,
$|C_{n, k}^i| = \binom{n - i}{k + 1 - i} \genfrac{\{}{\}}{0pt}{}{n}{i} i!$. -/
theorem card_decoratedSetCompWithBlocks {n k i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) (hik : i ≤ k + 1) :
    Fintype.card (DecoratedSetCompWithBlocks n k i) =
      (n - i).choose (k + 1 - i) * (Nat.stirlingSecond n i * i.factorial) := by
  rw [Fintype.card_congr (decoratedSetCompWithBlocksEquiv hn hi hik), Fintype.card_sigma]
  have hfiber : ∀ sc : SetComposition n i,
      Fintype.card {R : Finset (Fin n) //
        R ⊆ Finset.univ \ blockMaxPositions n sc.bars ∧ R.card = k + 1 - i} =
        (n - i).choose (k + 1 - i) := by
    intro sc
    let S := Finset.univ \ blockMaxPositions n sc.bars
    let equivPow :
        {R : Finset (Fin n) // R ⊆ S ∧ R.card = k + 1 - i} ≃
        {R : Finset {x : Fin n // x ∈ S} // R.card = k + 1 - i} :=
      { toFun := fun R ↦ ⟨R.1.subtype _, by
          rw [Finset.card_subtype]
          have hfilt : R.1.filter (· ∈ S) = R.1 :=
            Finset.filter_true_of_mem fun x hx ↦ R.2.1 hx
          rw [hfilt, R.2.2]⟩
        invFun := fun R ↦ ⟨R.1.map ⟨Subtype.val, Subtype.val_injective⟩,
          ⟨fun x hx ↦ by
            rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
            exact y.2,
           by rw [Finset.card_map, R.2]⟩⟩
        left_inv := fun R ↦ by
          ext x
          simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hxR⟩ ↦ hxR, fun hxR ↦ ⟨R.2.1 hxR, hxR⟩⟩
        right_inv := fun R ↦ by
          ext x
          simp }
    rw [Fintype.card_congr equivPow, Fintype.card_finset_len, Fintype.card_coe]
    dsimp only [S]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, card_blockMaxPositions hn sc.bars, sc.blocks_eq]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, card_setComposition hn i, nsmul_eq_mul,
    Nat.cast_id, mul_comm]

/-- Every element of `C_{n, k}^i` (`1 ≤ n`, `1 ≤ i ≤ k + 1`) has sign `(-1) ^ (k + 1 - i)`. -/
theorem sign_eq_of_mem_decoratedSetCompWithBlocks {n k i : ℕ} (hn : 1 ≤ n) (_hi : 1 ≤ i)
    (hik : i ≤ k + 1) (γ : DecoratedSetCompWithBlocks n k i) :
    γ.1.sign = (-1 : ℤ) ^ (k + 1 - i) := by
  rw [DecoratedSetComp.sign, remarkableCount_eq_sub hn γ.1]
  have := γ.2
  congr 1
  omega

/-- The set of toggle positions `r : Fin (n - 1)` of `γ : DecoratedSetComp n k`: highlighted
positions `posLeft r` (excluding the rightmost position `n - 1`) that do not have an anchor bar
immediately to their right (`r ∉ descents γ.perm`). -/
def DecoratedSetComp.togglePositions {n k : ℕ} (γ : DecoratedSetComp n k) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun r : Fin (n - 1) ↦ posLeft r ∈ γ.highlighted ∧ r ∉ descents γ.perm

/-- The sign-reversing involution `ι₂ : DecoratedSetComp n k → DecoratedSetComp n k` that adds or
removes the bar immediately to the right of the leftmost toggle element, fixing configurations
with no toggle element. -/
def iota2 {n k : ℕ} (γ : DecoratedSetComp n k) : DecoratedSetComp n k :=
  if hne : γ.togglePositions.Nonempty then
    let r := γ.togglePositions.min' hne
    have hr_prop : posLeft r ∈ γ.highlighted ∧ r ∉ descents γ.perm :=
      (Finset.mem_filter.mp (Finset.min'_mem γ.togglePositions hne)).2
    { perm := γ.perm
      bars := if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars
      highlighted := γ.highlighted
      descents_subset := by
        intro s hs
        by_cases hsr : s = r
        · subst hsr; exact absurd hs hr_prop.2
        · split_ifs
          · exact Finset.mem_erase.mpr ⟨hsr, γ.descents_subset hs⟩
          · exact Finset.mem_insert_of_mem (γ.descents_subset hs)
      bars_highlighted := by
        intro s hs
        split_ifs at hs
        · exact γ.bars_highlighted s (Finset.mem_of_mem_erase hs)
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact hr_prop.1
          · exact γ.bars_highlighted s hs'
      last_highlighted := γ.last_highlighted
      highlighted_card := γ.highlighted_card }
  else
    γ

@[simp, grind =]
private lemma iota2_perm {n k : ℕ} (γ : DecoratedSetComp n k) : (iota2 γ).perm = γ.perm := by
  dsimp only [iota2]
  split_ifs <;> rfl

@[simp, grind =]
private lemma iota2_highlighted {n k : ℕ} (γ : DecoratedSetComp n k) :
    (iota2 γ).highlighted = γ.highlighted := by
  dsimp only [iota2]
  split_ifs <;> rfl

private lemma iota2_of_not_nonempty {n k : ℕ} {γ : DecoratedSetComp n k}
    (hne : ¬ γ.togglePositions.Nonempty) : iota2 γ = γ := by
  dsimp only [iota2]
  exact dite_eq_right hne

private lemma iota2_bars_of_nonempty {n k : ℕ} {γ : DecoratedSetComp n k}
    (hne : γ.togglePositions.Nonempty) :
    (iota2 γ).bars =
      if γ.togglePositions.min' hne ∈ γ.bars then
        γ.bars.erase (γ.togglePositions.min' hne)
      else
        insert (γ.togglePositions.min' hne) γ.bars := by
  dsimp only [iota2]
  rw [dite_eq_left hne]

private lemma iota2_togglePositions {n k : ℕ} (γ : DecoratedSetComp n k) :
    (iota2 γ).togglePositions = γ.togglePositions := by
  dsimp only [DecoratedSetComp.togglePositions]
  rw [iota2_perm, iota2_highlighted]

/-- `iota2` is an involution on `DecoratedSetComp n k`. -/
theorem iota2_involutive (n k : ℕ) : Function.Involutive (iota2 (n := n) (k := k)) := by
  intro γ
  by_cases hne : γ.togglePositions.Nonempty
  · have hne' : (iota2 γ).togglePositions.Nonempty := (iota2_togglePositions γ).symm ▸ hne
    have hmin_eq : (iota2 γ).togglePositions.min' hne' = γ.togglePositions.min' hne := by
      congr 1
      exact iota2_togglePositions γ
    set r := γ.togglePositions.min' hne
    refine DecoratedSetComp.ext (by simp) ?_ (by simp)
    rw [iota2_bars_of_nonempty hne', iota2_bars_of_nonempty hne, hmin_eq]
    change (if r ∈ (if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars) then
        (if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars).erase r
      else insert r (if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars)) = γ.bars
    by_cases hrb : r ∈ γ.bars
    · rw [ite_eq_left hrb, ite_eq_right (Finset.notMem_erase r γ.bars)]
      exact Finset.insert_erase hrb
    · rw [ite_eq_right hrb, ite_eq_left (Finset.mem_insert_self r γ.bars)]
      exact Finset.erase_insert hrb
  · rw [iota2_of_not_nonempty hne, iota2_of_not_nonempty hne]

/-- Characterization of the fixed points (exceptions) of `iota2`: `iota2 γ = γ` if and only if
`γ` has no toggle positions (`γ.togglePositions = ∅`), which forces `γ.bars = descents γ.perm`
and `γ.highlighted = blockMaxPositions n (descents γ.perm)`. -/
theorem iota2_fixed_iff {n k : ℕ} (γ : DecoratedSetComp n k) :
    iota2 γ = γ ↔ γ.togglePositions = ∅ := by
  constructor
  · intro hfix
    by_contra hne_emp
    have hne : γ.togglePositions.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
    set r := γ.togglePositions.min' hne
    by_cases hrb : r ∈ γ.bars
    · have hnot : r ∉ (iota2 γ).bars := by
        rw [iota2_bars_of_nonempty hne]
        change r ∉ if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars
        rw [ite_eq_left hrb]
        exact Finset.notMem_erase r γ.bars
      rw [hfix] at hnot
      exact hnot hrb
    · have hmem : r ∈ (iota2 γ).bars := by
        rw [iota2_bars_of_nonempty hne]
        change r ∈ if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars
        rw [ite_eq_right hrb]
        exact Finset.mem_insert_self r γ.bars
      rw [hfix] at hmem
      exact hrb hmem
  · intro hemp
    exact iota2_of_not_nonempty (Finset.not_nonempty_iff_eq_empty.mpr hemp)

/-- On every non-fixed decorated set composition (`1 ≤ n`), `iota2` changes the block count by `±1`
and therefore reverses the sign. -/
theorem iota2_sign_of_ne {n k : ℕ} (hn : 1 ≤ n) (γ : DecoratedSetComp n k) (hne_fix : iota2 γ ≠ γ) :
    (iota2 γ).sign = -γ.sign := by
  have hne : γ.togglePositions.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne_fix ((iota2_fixed_iff γ).mpr hemp)
  set r := γ.togglePositions.min' hne
  have hrem_γ := remarkableCount_eq_sub hn γ
  have hrem_ι := remarkableCount_eq_sub hn (iota2 γ)
  have hbars_bound : γ.bars.card ≤ k := by
    have h1 := card_blockMaxPositions hn γ.bars
    have h2 := Finset.card_le_card (blockMaxPositions_subset_highlighted γ)
    have h3 := γ.highlighted_card
    omega
  by_cases hrb : r ∈ γ.bars
  · have hcard : (iota2 γ).bars.card + 1 = γ.bars.card := by
      rw [iota2_bars_of_nonempty hne]
      change (if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars).card + 1 = γ.bars.card
      rw [ite_eq_left hrb]
      exact Finset.card_erase_add_one hrb
    have hrem_step : (iota2 γ).remarkableCount = γ.remarkableCount + 1 := by omega
    rw [DecoratedSetComp.sign, DecoratedSetComp.sign, hrem_step, pow_succ]
    ring
  · have hcard : (iota2 γ).bars.card = γ.bars.card + 1 := by
      rw [iota2_bars_of_nonempty hne]
      change (if r ∈ γ.bars then γ.bars.erase r else insert r γ.bars).card = γ.bars.card + 1
      rw [ite_eq_right hrb]
      exact Finset.card_insert_of_notMem hrb
    have hbars_bound' : (iota2 γ).bars.card ≤ k := by
      have h1 := card_blockMaxPositions hn (iota2 γ).bars
      have h2 := Finset.card_le_card (blockMaxPositions_subset_highlighted (iota2 γ))
      have h3 := (iota2 γ).highlighted_card
      omega
    have hrem_step : (iota2 γ).remarkableCount + 1 = γ.remarkableCount := by omega
    rw [DecoratedSetComp.sign, DecoratedSetComp.sign, ← hrem_step, pow_succ]
    ring

private lemma fixed_bars_and_highlighted {n k : ℕ} (hn : 1 ≤ n) (γ : DecoratedSetComp n k)
    (hemp : γ.togglePositions = ∅) :
    γ.bars = descents γ.perm ∧ γ.highlighted = blockMaxPositions n (descents γ.perm) := by
  have hbars_eq : γ.bars = descents γ.perm := by
    ext r
    refine ⟨fun hr ↦ ?_, fun hr ↦ γ.descents_subset hr⟩
    by_contra hnot_des
    have hmem : r ∈ γ.togglePositions :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.bars_highlighted r hr, hnot_des⟩
    rw [hemp] at hmem
    simp at hmem
  have hhigh_eq : γ.highlighted = blockMaxPositions n (descents γ.perm) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      by_cases hlast : a = ⟨n - 1, by omega⟩
      · dsimp only [blockMaxPositions]
        rw [dite_eq_left (by omega : 0 < n)]
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hlast)
      · have ha_lt : (a : ℕ) < n - 1 := by
          by_contra hge
          exact hlast (Fin.ext (by dsimp; omega))
        let r : Fin (n - 1) := ⟨a, ha_lt⟩
        have hr_des : r ∈ descents γ.perm := by
          by_contra hnot_des
          have hmem : r ∈ γ.togglePositions :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hnot_des⟩
          rw [hemp] at hmem
          simp at hmem
        dsimp only [blockMaxPositions]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr_des, rfl⟩)
    · rw [← hbars_eq]
      exact Finset.card_le_card (blockMaxPositions_subset_highlighted γ)
  exact ⟨hbars_eq, hhigh_eq⟩

private def decoratedSetCompFixedEquiv {n k : ℕ} (hn : 1 ≤ n) :
    {γ : DecoratedSetComp n k // iota2 γ = γ} ≃ {π : Equiv.Perm (Fin n) // des π = k} where
  toFun γ :=
    have hbh := fixed_bars_and_highlighted hn γ.1 ((iota2_fixed_iff γ.1).mp γ.2)
    ⟨γ.1.perm, by
      have h1 := γ.1.highlighted_card
      rw [hbh.2, card_blockMaxPositions hn (descents γ.1.perm), ← des_def] at h1
      omega⟩
  invFun π :=
    ⟨{ perm := π.1
       bars := descents π.1
       highlighted := blockMaxPositions n (descents π.1)
       descents_subset := Finset.Subset.rfl
       bars_highlighted := fun r hr ↦ by
         dsimp only [blockMaxPositions]
         exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
       last_highlighted := fun hn0 ↦ by
         dsimp only [blockMaxPositions]
         rw [dite_eq_left hn0]
         exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
       highlighted_card := by
         rw [card_blockMaxPositions hn (descents π.1), ← des_def, π.2] },
     (iota2_fixed_iff _).mpr (by
       ext r
       simp only [DecoratedSetComp.togglePositions, Finset.mem_filter, Finset.mem_univ, true_and,
         Finset.notMem_empty, iff_false, not_and, not_not]
       intro hmem
       dsimp only [blockMaxPositions] at hmem
       rw [dite_eq_left (by omega : 0 < n)] at hmem
       rcases Finset.mem_union.mp hmem with hb | hlast
       · rcases Finset.mem_image.mp hb with ⟨s, hs, hsr⟩
         have : s = r := Fin.ext (by have := congrArg Fin.val hsr; exact this)
         exact this ▸ hs
       · have := congrArg Fin.val (Finset.mem_singleton.mp hlast)
         rw [val_posLeft] at this
         dsimp only at this
         have := r.isLt
         omega)⟩
  left_inv γ := by
    have hbh := fixed_bars_and_highlighted hn γ.1 ((iota2_fixed_iff γ.1).mp γ.2)
    ext
    · rfl
    · simp [hbh.1]
    · simp [hbh.2]
  right_inv π := by ext; rfl

/-- **Equation `\eqref{eq2}`**: second D.I.E. alternating sum identity for Eulerian numbers:
for `1 ≤ n` and any `k : ℕ` (in particular `1 ≤ k + 1 ≤ n`),
$$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle =
  \sum_{i = 1}^{k + 1} (-1)^{k + 1 - i} \binom{n - i}{k + 1 - i}
    \genfrac{\{}{\}}{0pt}{}{n}{i} i!.$$ -/
theorem eulerianNumber_eq_stirling_sum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (eulerianNumber n k : ℤ) =
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + 1 - i) * ((n - i).choose (k + 1 - i) : ℤ) *
          ((Nat.stirlingSecond n i * i.factorial : ℕ) : ℤ) := by
  classical
  have hslice :
      (∑ γ : DecoratedSetComp n k, γ.sign) =
        ∑ i ∈ Finset.Icc 1 (k + 1),
          (-1 : ℤ) ^ (k + 1 - i) * ((n - i).choose (k + 1 - i) : ℤ) *
            ((Nat.stirlingSecond n i * i.factorial : ℕ) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (k + 1))
      (g := fun γ : DecoratedSetComp n k ↦ γ.bars.card + 1)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      have hconst : ∀ γ ∈ Finset.univ.filter (fun γ : DecoratedSetComp n k ↦ γ.bars.card + 1 = i),
          γ.sign = (-1 : ℤ) ^ (k + 1 - i) := fun γ hγ ↦ by
        rw [DecoratedSetComp.sign, remarkableCount_eq_sub hn γ]
        have := (Finset.mem_filter.mp hγ).2
        congr 1
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype, card_decoratedSetCompWithBlocks hn hi1 hik]
      push_cast
      ring
    · intro γ _
      rw [Finset.mem_Icc]
      have h1 := card_blockMaxPositions hn γ.bars
      have h2 := Finset.card_le_card (blockMaxPositions_subset_highlighted γ)
      have h3 := γ.highlighted_card
      omega
  have hdie : (∑ γ : DecoratedSetComp n k, γ.sign) = (eulerianNumber n k : ℤ) := by
    rw [die_sum_eq_fixed DecoratedSetComp.sign iota2 (iota2_involutive n k)
      (iota2_sign_of_ne hn)]
    have hconst : ∀ γ ∈ Finset.univ.filter (fun γ : DecoratedSetComp n k ↦ iota2 γ = γ),
        γ.sign = 1 := fun γ hγ ↦ by
      have hbh :=
        fixed_bars_and_highlighted hn γ ((iota2_fixed_iff γ).mp (Finset.mem_filter.mp hγ).2)
      simp [DecoratedSetComp.sign, DecoratedSetComp.remarkableCount, hbh.1, hbh.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, Fintype.card_congr (decoratedSetCompFixedEquiv hn),
      eulerianNumber_def, Fintype.card_subtype]
  exact hdie.symm.trans hslice

end Papers.arxiv_2511_19076
