module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2509_17170.Defs
public import Papers.arxiv_2509_17170.Basic
public import Papers.arxiv_2509_17170.MinBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Right-to-Left Column Lowering Invariants and Optimal Move Sequence

Topmost-move sequences, lowering invariants for `\widehat{D}_c` (Lemma 4.4), minimality of
`\widehat{D}_{c_1}` (`rightLoweredAll`), and optimality properties of the algorithm move sequence
`minPuzzleSeq` for the minimum Kohnert move puzzle of Koss, Mayers, and Moon.

## Main declarations

- **Topmost move sequences**: `Papers.arxiv_2509_17170.IsTopmostSeq`,
  `Papers.arxiv_2509_17170.IsTopmostSeq.isValidKohnertSeq`,
  `Papers.arxiv_2509_17170.IsTopmostSeq.append`,
  `Papers.arxiv_2509_17170.topRowNat_kohnertMove_eq_sub_one_of_topmost`.
- **Lowering invariants (Lemma 4.4)**: `Papers.arxiv_2509_17170.mem_rightLowered_iff_of_lt`,
  `Papers.arxiv_2509_17170.mem_of_kohnertLe_rightLowered_iff_of_ge`,
  `Papers.arxiv_2509_17170.topRowNat_rightLowered_eq_minMaxTopRow`.
- **Minimality and optimal sequence**:
  `Papers.arxiv_2509_17170.rightLoweredAll_mem_minimalDiagrams`,
  `Papers.arxiv_2509_17170.topRowNat_rightLoweredAll_eq_minMaxTopRow`,
  `Papers.arxiv_2509_17170.applyMoves_minPuzzleSeq`,
  `Papers.arxiv_2509_17170.isTopmostSeq_minPuzzleSeq`,
  `Papers.arxiv_2509_17170.isValidKohnertSeq_minPuzzleSeq`,
  `Papers.arxiv_2509_17170.length_minPuzzleSeq`.

## Source correspondence

- `Paper.tex` (Section `\label{sec:min}`):
  - Lowering invariants (`\label{lem:minprophelp2}`, lines 717–750):
    `mem_rightLowered_iff_of_lt`, `mem_of_kohnertLe_rightLowered_iff_of_ge`,
    `topRowNat_rightLowered_eq_minMaxTopRow`.
  - Minimum Kohnert move puzzle algorithm (lines 903–919): `applyMoves_minPuzzleSeq`,
    `isTopmostSeq_minPuzzleSeq`, `isValidKohnertSeq_minPuzzleSeq`, `length_minPuzzleSeq`.

## Source notes

- In Lemma 4.4 Case 1 (line 737), `h(\widehat{D}_{j-1}, j-1)` is written in place of `h(D, j-1)`,
  and Case 3 (line 745) ends with "property `(iii)`" in place of "property `(ii)`".
- In Lemma 4.4, our statements lift the restriction `1 ≤ j ≤ maxCol D` to all `j : ℕ+` (with
  `maxColCountFrom D j = 0` when `j > maxCol D`).
-/

public section

namespace Papers.arxiv_2509_17170

private theorem mem_image_succPNat_range_iff {m : ℕ} {r : ℕ+} :
    r ∈ (Finset.range m).image Nat.succPNat ↔ (r : ℕ) ≤ m := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨_, hk, hEq⟩ ↦ hEq ▸ hk, fun hr ↦ ⟨r.natPred, ?_, PNat.succPNat_natPred r⟩⟩
  have hpos := r.pos
  change (r : ℕ) - 1 < m
  omega

private theorem card_image_succPNat_range (m : ℕ) :
    ((Finset.range m).image Nat.succPNat).card = m := by
  rw [Finset.card_image_of_injective _ Nat.succPNat_strictMono.injective, Finset.card_range]

/-- A move sequence `seq` starting from `D` is a topmost sequence if every move in the sequence is
nontrivial and moves the topmost cell of its column. -/
@[expose] def IsTopmostSeq : Diagram → List ℕ+ → Prop
  | _, [] => True
  | D, r :: rs =>
    (∃ c : ℕ+, IsRightmostInRow D r c ∧ (r : ℕ) = topRowNat D c) ∧
      kohnertMove D r ≠ D ∧ IsTopmostSeq (kohnertMove D r) rs

@[simp, grind =] theorem isTopmostSeq_nil (D : Diagram) : IsTopmostSeq D [] ↔ True := Iff.rfl

@[simp, grind =] theorem isTopmostSeq_cons (D : Diagram) (r : ℕ+) (rs : List ℕ+) :
    IsTopmostSeq D (r :: rs) ↔
      (∃ c : ℕ+, IsRightmostInRow D r c ∧ (r : ℕ) = topRowNat D c) ∧
        kohnertMove D r ≠ D ∧ IsTopmostSeq (kohnertMove D r) rs := Iff.rfl

/-- Every topmost sequence from `D` is a valid Kohnert sequence ending at `applyMoves D seq`. -/
theorem IsTopmostSeq.isValidKohnertSeq {D : Diagram} {seq : List ℕ+}
    (h : IsTopmostSeq D seq) : IsValidKohnertSeq D (applyMoves D seq) seq := by
  induction seq generalizing D with
  | nil => simp only [applyMoves_nil, isValidKohnertSeq_nil]
  | cons r rs ih =>
    rw [isTopmostSeq_cons] at h
    rw [applyMoves_cons, isValidKohnertSeq_cons]
    exact ⟨h.2.1, ih h.2.2⟩

/-- Concatenation of compatible topmost sequences is a topmost sequence. -/
theorem IsTopmostSeq.append {D : Diagram} {s₁ s₂ : List ℕ+}
    (h₁ : IsTopmostSeq D s₁) (h₂ : IsTopmostSeq (applyMoves D s₁) s₂) :
    IsTopmostSeq D (s₁ ++ s₂) := by
  induction s₁ generalizing D with
  | nil => simpa only [List.nil_append, applyMoves_nil] using h₂
  | cons r rs ih =>
    rw [List.cons_append, isTopmostSeq_cons]
    rw [isTopmostSeq_cons] at h₁
    rw [applyMoves_cons] at h₂
    exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

private def IsFrozenFrom (E : Diagram) (c : ℕ+) : Prop :=
  ∀ r c' : ℕ+, c ≤ c' → (r, c') ∈ E → kohnertMove E r = E

private theorem mem_of_kohnertStep_of_isFrozenFrom {E E' : Diagram} {c : ℕ+}
    (hfr : IsFrozenFrom E c) (hstep : KohnertStep E E') :
    (∀ r c' : ℕ+, c ≤ c' → ((r, c') ∈ E' ↔ (r, c') ∈ E)) ∧ IsFrozenFrom E' c := by
  obtain ⟨r₀, c₀, r', hrm, htgt, hEq⟩ := hstep.exists_isRightmostInRow_isKohnertTarget
  have hc₀ : c₀ < c := by
    by_contra hle
    have hfix := hfr r₀ c₀ (not_lt.mp hle) hrm.mem
    rw [kohnertMove_eq_insert_erase_of_isRightmostInRow_of_isKohnertTarget hrm htgt, ← hEq]
      at hfix
    exact hstep.ne hfix
  have hmem : ∀ r c' : ℕ+, c ≤ c' → ((r, c') ∈ E' ↔ (r, c') ∈ E) := by
    intro r c' hcc'
    have hne : c' ≠ c₀ := ne_of_gt (lt_of_lt_of_le hc₀ hcc')
    rw [hEq, Finset.mem_insert, Finset.mem_erase]
    simp only [Prod.mk.injEq, hne, and_false, false_or, ne_eq, not_false_eq_true, true_and]
  refine ⟨hmem, fun r₁ c₁ hc₁ hr₁c₁ ↦ ?_⟩
  have hmemE : (r₁, c₁) ∈ E := (hmem r₁ c₁ hc₁).mp hr₁c₁
  have hfixE : kohnertMove E r₁ = E := hfr r₁ c₁ hc₁ hmemE
  obtain ⟨k, hrmk, _⟩ := existsUnique_isRightmostInRow_of_mem hmemE
  have hck : c ≤ k := le_trans hc₁ (hrmk.le_of_mem hmemE)
  have hrmk' : IsRightmostInRow E' r₁ k := by
    refine ⟨(hmem r₁ k hck).mpr hrmk.mem, fun k' hk' ↦ ?_⟩
    rw [hEq, Finset.mem_insert, Finset.mem_erase] at hk'
    rcases hk' with hPair | ⟨_, hk'E⟩
    · exact le_of_lt ((Prod.mk.inj hPair).2 ▸ lt_of_lt_of_le hc₀ hck)
    · exact hrmk.le_of_mem hk'E
  refine kohnertMove_eq_self_iff_forall.mpr fun k' hrmk'' s hs ↦ ?_
  have hkEq : k' = k := hrmk''.unique hrmk'
  rw [hkEq]
  exact (hmem s k hck).mpr (kohnertMove_eq_self_iff_forall.mp hfixE k hrmk s hs)

private theorem mem_of_kohnertLe_of_isFrozenFrom {E D' : Diagram} {c : ℕ+}
    (hfr : IsFrozenFrom E c) (hle : KohnertLe D' E) :
    ∀ r c' : ℕ+, c ≤ c' → ((r, c') ∈ D' ↔ (r, c') ∈ E) := by
  have hPair : (∀ r c' : ℕ+, c ≤ c' → ((r, c') ∈ D' ↔ (r, c') ∈ E)) ∧ IsFrozenFrom D' c := by
    induction hle with
    | refl => exact ⟨fun _ _ _ ↦ Iff.rfl, hfr⟩
    | tail _ hstep ih =>
      obtain ⟨hmem, hfrMid⟩ := ih
      obtain ⟨hmem', hfr'⟩ := mem_of_kohnertStep_of_isFrozenFrom hfrMid hstep
      exact ⟨fun r c' hcc' ↦ (hmem' r c' hcc').trans (hmem r c' hcc'), hfr'⟩
  exact hPair.1

/-- Moving the topmost cell of column `c` lowers `topRowNat` in column `c` by `1`. -/
theorem topRowNat_kohnertMove_eq_sub_one_of_topmost {D : Diagram} {r c r' : ℕ+}
    (htgt : IsKohnertTarget D r r' c)
    (hEq : kohnertMove D r = insert (r', c) (D.erase (r, c)))
    (hTop : (r : ℕ) = topRowNat D c) :
    topRowNat (kohnertMove D r) c = topRowNat D c - 1 := by
  have hrGe2 : 2 ≤ (r : ℕ) := by
    have := (PNat.coe_lt_coe _ _).mpr htgt.lt; have := r'.pos; omega
  let r₁ : ℕ+ := ((r : ℕ) - 2).succPNat
  have hr₁Coe : (r₁ : ℕ) = (r : ℕ) - 1 := by change (r : ℕ) - 2 + 1 = (r : ℕ) - 1; omega
  have hr₁Lt : r₁ < r := (PNat.coe_lt_coe _ _).mp (by omega)
  have hr₁Mem : (r₁, c) ∈ kohnertMove D r := by
    rw [hEq, Finset.mem_insert, Finset.mem_erase]
    by_cases hE : (r₁, c) ∈ D
    · exact Or.inr ⟨fun hPair ↦ ne_of_lt hr₁Lt (Prod.mk.inj hPair).1, hE⟩
    · have htgt₁ : IsKohnertTarget D r r₁ c :=
        ⟨hr₁Lt, hE, fun s hs₁ hs ↦ absurd ((PNat.coe_lt_coe _ _).mpr hs₁)
          (not_lt_of_ge (by have := (PNat.coe_lt_coe _ _).mpr hs; omega))⟩
      exact Or.inl (by rw [htgt.unique htgt₁])
  apply le_antisymm
  · rw [topRowNat_le_iff]
    intro s hs
    rw [hEq, Finset.mem_insert, Finset.mem_erase] at hs
    rcases hs with hPair | ⟨hne, hsD⟩
    · have := (PNat.coe_lt_coe _ _).mpr ((Prod.mk.inj hPair).1 ▸ htgt.lt); omega
    · have hsLe := hTop ▸ le_topRowNat_of_mem hsD
      have hsCoeNe : (s : ℕ) ≠ (r : ℕ) := fun h ↦ hne (Prod.ext (PNat.eq h) rfl)
      omega
  · rw [← hTop, ← hr₁Coe]; exact le_topRowNat_of_mem hr₁Mem

private theorem applyMoves_descendingRowsDownTo {c : ℕ+} {M lo s : ℕ} :
    ∀ {E : Diagram}, c ∈ nonemptyCols E →
      (∀ r c' : ℕ+, c < c' → (r, c') ∈ E → (r : ℕ) ≤ M) →
      max (colCount E c) M ≤ lo → lo ≤ s → topRowNat E c = s →
      (∀ r c' : ℕ+, c' ≠ c → ((r, c') ∈ applyMoves E (descendingRowsDownTo s lo) ↔ (r, c') ∈ E)) ∧
        topRowNat (applyMoves E (descendingRowsDownTo s lo)) c = lo ∧
        IsTopmostSeq E (descendingRowsDownTo s lo) := by
  induction s with
  | zero =>
    intro E _ _ _ hs htop
    have hlo : lo = 0 := Nat.eq_zero_of_le_zero hs
    subst hlo
    rw [descendingRowsDownTo_zero, applyMoves_nil]
    exact ⟨fun _ _ _ ↦ Iff.rfl, htop, trivial⟩
  | succ n ih =>
    intro E hc hRight hlo hs htop
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rw [descendingRowsDownTo_of_le le_rfl, applyMoves_nil]
      exact ⟨fun _ _ _ ↦ Iff.rfl, htop, trivial⟩
    · have hlon : lo ≤ n := Nat.lt_succ_iff.mp hlt
      have hcntLt : colCount E c < n + 1 := lt_of_le_of_lt (le_trans (le_max_left _ _) hlo) hlt
      have hMLt : M < n + 1 := lt_of_le_of_lt (le_trans (le_max_right _ _) hlo) hlt
      let r₀ : ℕ+ := n.succPNat
      have hr₀Coe : (r₀ : ℕ) = n + 1 := rfl
      have hr₀Mem : (r₀, c) ∈ E := by
        obtain ⟨r', hr'Mem, hr'Eq⟩ := exists_mem_topRowNat_of_mem_nonemptyCols hc
        exact (PNat.eq (hr'Eq.trans (htop.trans hr₀Coe.symm))) ▸ hr'Mem
      have hrm : IsRightmostInRow E r₀ c := by
        refine ⟨hr₀Mem, fun c' hc' ↦ ?_⟩
        by_contra hnot
        have hleM := hRight r₀ c' (lt_of_not_ge hnot) hc'
        rw [hr₀Coe] at hleM
        omega
      have hexEmpty : ∃ r' < r₀, (r', c) ∉ E := by
        have hCard : (colCells E c).card < ((Finset.range (n + 1)).image Nat.succPNat).card := by
          rw [card_image_succPNat_range, ← colCount_def]; exact hcntLt
        obtain ⟨r', hr'Img, hr'Not⟩ :=
          Finset.not_subset.mp (fun hSub ↦ not_lt_of_ge (Finset.card_le_card hSub) hCard)
        rw [mem_image_succPNat_range_iff] at hr'Img
        rw [mem_colCells_iff] at hr'Not
        refine ⟨r', (PNat.coe_lt_coe _ _).mp ?_, hr'Not⟩
        have hneCoe : (r' : ℕ) ≠ n + 1 :=
          fun hEq ↦ hr'Not ((PNat.eq (hEq.trans hr₀Coe.symm)) ▸ hr₀Mem)
        omega
      have hmove : kohnertMove E r₀ ≠ E :=
        kohnertMove_ne_self_iff_exists_empty.mpr ⟨c, hrm, hexEmpty⟩
      obtain ⟨c₂, r', hrm₂, htgt, hEq⟩ :=
        exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hmove
      rw [hrm₂.unique hrm] at htgt hEq
      let E₁ := kohnertMove E r₀
      have hE₁Mem : ∀ r c' : ℕ+, c' ≠ c → ((r, c') ∈ E₁ ↔ (r, c') ∈ E) := by
        intro r c' hne
        change (r, c') ∈ kohnertMove E r₀ ↔ (r, c') ∈ E
        rw [hEq, Finset.mem_insert, Finset.mem_erase]
        simp only [Prod.mk.injEq, hne, and_false, false_or, ne_eq, not_false_eq_true, true_and]
      have hc₁ : c ∈ nonemptyCols E₁ := by
        change c ∈ nonemptyCols (kohnertMove E r₀)
        rw [nonemptyCols_kohnertMove]; exact hc
      have hRight₁ : ∀ r c' : ℕ+, c < c' → (r, c') ∈ E₁ → (r : ℕ) ≤ M :=
        fun r c' hcc' hr ↦ hRight r c' hcc' ((hE₁Mem r c' (ne_of_gt hcc')).mp hr)
      have hlo₁ : max (colCount E₁ c) M ≤ lo := by
        change max (colCount (kohnertMove E r₀) c) M ≤ lo
        rw [colCount_kohnertMove]; exact hlo
      have htop₁ : topRowNat E₁ c = n := by
        change topRowNat (kohnertMove E r₀) c = n
        rw [topRowNat_kohnertMove_eq_sub_one_of_topmost htgt hEq (hr₀Coe.trans htop.symm), htop]
        omega
      obtain ⟨ihMem, ihTop, ihSeq⟩ := ih hc₁ hRight₁ hlo₁ hlon htop₁
      rw [descendingRowsDownTo_succ_of_le hlon, applyMoves_cons, isTopmostSeq_cons]
      refine ⟨fun r c' hne ↦ (ihMem r c' hne).trans (hE₁Mem r c' hne), ihTop,
        ⟨c, hrm, htop.symm⟩, hmove, ihSeq⟩

private def minPuzzleSeqFrom (D : Diagram) (c : ℕ+) : List ℕ+ :=
  (colsFrom D c).flatMap fun c' ↦
    descendingRowsDownTo (topRowNat D c') (max (colCount D c') (maxColCountRight D c'))

private theorem rightLowered_col_step {D D_prev : Diagram} {c : ℕ+}
    (hcCol : c ∈ nonemptyCols D) (hPrevKohnert : KohnertLe D_prev D)
    (hPrevLeft : ∀ r c' : ℕ+, c' ≤ c → ((r, c') ∈ D_prev ↔ (r, c') ∈ D))
    (hPrevRight : ∀ r c' : ℕ+, c < c' → (r, c') ∈ D_prev → (r : ℕ) ≤ maxColCountRight D c)
    (hPrevFix : ∀ r : ℕ+, (r : ℕ) ≤ maxColCountRight D c →
      (∃ k' : ℕ+, c < k' ∧ (r, k') ∈ D_prev) ∧ kohnertMove D_prev r = D_prev) :
    let lo := max (colCount D c) (maxColCountRight D c)
    let D_mid := applyMoves D_prev (descendingRowsDownTo (topRowNat D c) lo)
    applyMoves D_prev (descendingRowsFrom (topRowNat D c)) = D_mid ∧
      (∀ r c' : ℕ+, c' < c → ((r, c') ∈ D_mid ↔ (r, c') ∈ D)) ∧
      IsFrozenFrom D_mid c ∧
      topRowNat D_mid c = minMaxTopRow D c ∧
      IsTopmostSeq D_prev (descendingRowsDownTo (topRowNat D c) lo) := by
  intro lo D_mid
  have hPrevTop : topRowNat D_prev c = topRowNat D c := by
    simp only [topRowNat_def]
    congr 1; ext r; rw [mem_colCells_iff, mem_colCells_iff]; exact hPrevLeft r c le_rfl
  have hPrevCol : colCount D_prev c = colCount D c := hPrevKohnert.colCount_eq c
  have hcPrev : c ∈ nonemptyCols D_prev := by rw [hPrevKohnert.nonemptyCols_eq]; exact hcCol
  have hMidProp :
      (∀ r c' : ℕ+, c' ≠ c → ((r, c') ∈ D_mid ↔ (r, c') ∈ D_prev)) ∧
      topRowNat D_mid c = minMaxTopRow D c ∧
      IsTopmostSeq D_prev (descendingRowsDownTo (topRowNat D c) lo) := by
    by_cases hle : lo ≤ topRowNat D c
    · obtain ⟨hm, ht, hs⟩ := applyMoves_descendingRowsDownTo hcPrev hPrevRight
        (hPrevCol ▸ le_rfl) hle hPrevTop
      exact ⟨hm, ht.trans (min_eq_right hle).symm, hs⟩
    · have hlt' : topRowNat D c ≤ lo := le_of_not_ge hle
      have hNil : descendingRowsDownTo (topRowNat D c) lo = [] := descendingRowsDownTo_of_le hlt'
      have hMidEq : D_mid = D_prev := by dsimp only [D_mid]; rw [hNil, applyMoves_nil]
      rw [hMidEq, hNil, isTopmostSeq_nil, hPrevTop, minMaxTopRow_def, min_eq_left hlt']
      exact ⟨fun _ _ _ ↦ Iff.rfl, rfl, trivial⟩
  have hMidKohnert : KohnertLe D_mid D_prev := kohnertLe_applyMoves _ _
  have hMidCol : colCount D_mid c = colCount D c := (hMidKohnert.colCount_eq c).trans hPrevCol
  have hMidRight : ∀ r c' : ℕ+, c < c' → (r, c') ∈ D_mid → (r : ℕ) ≤ maxColCountRight D c :=
    fun r c' hcc' hr ↦ hPrevRight r c' hcc' ((hMidProp.1 r c' (ne_of_gt hcc')).mp hr)
  have hFixLeM : ∀ r : ℕ+, (r : ℕ) ≤ maxColCountRight D c → kohnertMove D_mid r = D_mid := by
    intro r hrM
    obtain ⟨⟨k', hk', hrk'Prev⟩, hfixPrev⟩ := hPrevFix r hrM
    have hrk'Mid : (r, k') ∈ D_mid := (hMidProp.1 r k' (ne_of_gt hk')).mpr hrk'Prev
    obtain ⟨kMax, hrmMid, _⟩ := existsUnique_isRightmostInRow_of_mem hrk'Mid
    have hckMax : c < kMax := lt_of_lt_of_le hk' (hrmMid.le_of_mem hrk'Mid)
    have hrmPrev : IsRightmostInRow D_prev r kMax := by
      refine ⟨(hMidProp.1 r kMax (ne_of_gt hckMax)).mp hrmMid.mem, fun k'' hk'' ↦ ?_⟩
      by_cases hc'' : k'' = c
      · subst hc''; exact le_of_lt hckMax
      · exact hrmMid.le_of_mem ((hMidProp.1 r k'' hc'').mpr hk'')
    refine kohnertMove_eq_self_iff_forall.mpr fun k'' hrm'' s hs ↦ ?_
    have hkEq : k'' = kMax := hrm''.unique hrmMid
    rw [hkEq]
    exact (hMidProp.1 s kMax (ne_of_gt hckMax)).mpr
      (kohnertMove_eq_self_iff_forall.mp hfixPrev kMax hrmPrev s hs)
  have hMidFixLe : ∀ r : ℕ+, (r : ℕ) ≤ minMaxTopRow D c → kohnertMove D_mid r = D_mid := by
    intro r hr
    by_cases hrM : (r : ℕ) ≤ maxColCountRight D c
    · exact hFixLeM r hrM
    · have hrGtM : maxColCountRight D c < (r : ℕ) := lt_of_not_ge hrM
      have hMltH : maxColCountRight D c < minMaxTopRow D c := lt_of_lt_of_le hrGtM hr
      have hHleLo : minMaxTopRow D c ≤ lo := by rw [minMaxTopRow_def]; exact min_le_right _ _
      have hMLtCnt : maxColCountRight D c < colCount D c := by
        rcases max_choice (colCount D c) (maxColCountRight D c) with hMax | hMax
        · omega
        · dsimp only [lo] at hHleLo; rw [hMax] at hHleLo; omega
      have hHEqCnt : minMaxTopRow D c = colCount D c :=
        minMaxTopRow_eq_colCount_of_le (le_of_lt hMLtCnt)
      have hSub : colCells D_mid c ⊆ (Finset.range (colCount D c)).image Nat.succPNat := by
        intro s hs
        rw [mem_image_succPNat_range_iff]
        have hsLe := le_topRowNat_of_mem (mem_colCells_iff.mp hs)
        rw [hMidProp.2.1, hHEqCnt] at hsLe
        exact hsLe
      have hCard : ((Finset.range (colCount D c)).image Nat.succPNat).card ≤
          (colCells D_mid c).card := by
        rw [card_image_succPNat_range, ← colCount_def, hMidCol]
      have hColEq : colCells D_mid c = (Finset.range (colCount D c)).image Nat.succPNat :=
        Finset.eq_of_subset_of_card_le hSub hCard
      have hMemCol : ∀ s : ℕ+, (s : ℕ) ≤ colCount D c → (s, c) ∈ D_mid := by
        intro s hs
        rw [← mem_colCells_iff, hColEq, mem_image_succPNat_range_iff]
        exact hs
      have hrMem : (r, c) ∈ D_mid := hMemCol r (hHEqCnt ▸ hr)
      have hrm : IsRightmostInRow D_mid r c := by
        refine ⟨hrMem, fun c' hc' ↦ ?_⟩
        by_contra hnot
        have hleM := hMidRight r c' (lt_of_not_ge hnot) hc'
        omega
      refine kohnertMove_eq_self_iff_forall.mpr fun c' hrm' s hs ↦ ?_
      have hcEq : c' = c := hrm'.unique hrm
      subst hcEq
      exact hMemCol s (le_trans (le_of_lt ((PNat.coe_lt_coe _ _).mpr hs)) (hHEqCnt ▸ hr))
  have hApplyFrom : applyMoves D_prev (descendingRowsFrom (topRowNat D c)) = D_mid := by
    have hHle : minMaxTopRow D c ≤ topRowNat D c := minMaxTopRow_le_topRowNat D c
    have hEqSeq : descendingRowsFrom (topRowNat D c) =
        descendingRowsDownTo (topRowNat D c) lo ++ descendingRowsFrom (minMaxTopRow D c) := by
      by_cases hle : lo ≤ topRowNat D c
      · have hEq : minMaxTopRow D c = lo := min_eq_right hle
        rw [hEq, descendingRowsDownTo_append_descendingRowsFrom hle]
      · have hlt' : topRowNat D c ≤ lo := le_of_not_ge hle
        have hEq : minMaxTopRow D c = topRowNat D c := min_eq_left hlt'
        rw [descendingRowsDownTo_of_le hlt', List.nil_append, hEq]
    rw [hEqSeq, applyMoves_append]
    change applyMoves D_mid (descendingRowsFrom (minMaxTopRow D c)) = D_mid
    suffices hFixGen : ∀ n : ℕ, n ≤ minMaxTopRow D c →
        applyMoves D_mid (descendingRowsFrom n) = D_mid from hFixGen _ le_rfl
    intro n hn
    induction n with
    | zero => rw [descendingRowsFrom_zero, applyMoves_nil]
    | succ m ih =>
      rw [descendingRowsFrom_succ, applyMoves_cons, hMidFixLe m.succPNat hn]
      exact ih (Nat.le_of_succ_le hn)
  have hMidLeft : ∀ r c' : ℕ+, c' < c → ((r, c') ∈ D_mid ↔ (r, c') ∈ D) :=
    fun r c' hlt' ↦ (hMidProp.1 r c' (ne_of_lt hlt')).trans (hPrevLeft r c' (le_of_lt hlt'))
  have hMidFrozen : IsFrozenFrom D_mid c := by
    intro r c' hcc' hr
    rcases eq_or_lt_of_le hcc' with rfl | hlt'
    · exact hMidFixLe r (hMidProp.2.1 ▸ le_topRowNat_of_mem hr)
    · exact hFixLeM r (hMidRight r c' hlt' hr)
  exact ⟨hApplyFrom, hMidLeft, hMidFrozen, hMidProp.2.1, hMidProp.2.2⟩

private theorem rightLowered_inv (D : Diagram) :
    ∀ k : ℕ, ∀ c : ℕ+, ((nonemptyCols D).filter (c < ·)).card = k →
      (∀ r c' : ℕ+, c' < c → ((r, c') ∈ rightLowered D c ↔ (r, c') ∈ D)) ∧
        IsFrozenFrom (rightLowered D c) c ∧
        topRowNat (rightLowered D c) c = minMaxTopRow D c ∧
        applyMoves D (minPuzzleSeqFrom D c) = rightLowered D c ∧
        IsTopmostSeq D (minPuzzleSeqFrom D c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hkCard
    by_cases hGt : ((nonemptyCols D).filter (c < ·)).Nonempty
    · set cMin := ((nonemptyCols D).filter (c < ·)).min' hGt
      have hcStarMem : cMin ∈ (nonemptyCols D).filter (c < ·) :=
        Finset.min'_mem ((nonemptyCols D).filter (c < ·)) hGt
      obtain ⟨_, hcLtStar⟩ := Finset.mem_filter.mp hcStarMem
      have hkLt : ((nonemptyCols D).filter (cMin < ·)).card < k := by
        rw [← hkCard]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, lt_trans hcLtStar hx.2⟩
        · exact lt_irrefl cMin (Finset.mem_filter.mp (hSub hcStarMem)).2
      obtain ⟨ihLeft, ihFrozen, _, ihApply, ihSeq⟩ := ih _ hkLt cMin rfl
      have hFiltEq : (nonemptyCols D).filter (c < ·) = (nonemptyCols D).filter (cMin ≤ ·) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)⟩,
          fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_lt_of_le hcLtStar hle⟩⟩
      by_cases hcCol : c ∈ nonemptyCols D
      · let D_prev := rightLowered D cMin
        have hPrevKohnert : KohnertLe D_prev D := kohnertLe_rightLowered D cMin
        have hPrevLeft : ∀ r c' : ℕ+, c' ≤ c → ((r, c') ∈ D_prev ↔ (r, c') ∈ D) :=
          fun r c' hle ↦ ihLeft r c' (lt_of_le_of_lt hle hcLtStar)
        have hMEq : maxColCountRight D c = maxColCountFrom D cMin := by
          simp only [maxColCountRight_def, maxColCountFrom_def, hFiltEq]
        obtain ⟨D_min, hD_min, _⟩ := exists_isValidKohnertSeq_minimal D_prev
        obtain ⟨hMinLePrev, hMinIsMin⟩ := mem_minimalDiagrams_iff.mp hD_min
        have hMinMem : D_min ∈ minimalDiagrams D :=
          mem_minimalDiagrams_iff.mpr ⟨hMinLePrev.trans hPrevKohnert, hMinIsMin⟩
        have hPrevRight : ∀ r c' : ℕ+, c < c' → (r, c') ∈ D_prev →
            (r : ℕ) ≤ maxColCountRight D c := by
          intro r c' hlt hr
          have hc'Col : c' ∈ nonemptyCols D := by
            rw [← hPrevKohnert.nonemptyCols_eq]; exact mem_nonemptyCols_iff.mpr ⟨r, hr⟩
          have hcStarLe : cMin ≤ c' := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc'Col, hlt⟩)
          have hrMin : (r, c') ∈ D_min :=
            (mem_of_kohnertLe_of_isFrozenFrom ihFrozen hMinLePrev r c' hcStarLe).mpr hr
          rw [hMEq]
          exact le_maxColCountFrom_of_mem_minimalDiagrams hMinMem hcStarLe hrMin
        have hPrevFix : ∀ r : ℕ+, (r : ℕ) ≤ maxColCountRight D c →
            (∃ k' : ℕ+, c < k' ∧ (r, k') ∈ D_prev) ∧ kohnertMove D_prev r = D_prev := by
          intro r hrM
          rw [hMEq] at hrM
          obtain ⟨k', hk'Le, hrk'Min⟩ := exists_mem_col_ge_of_mem_minimalDiagrams hMinMem hrM
          have hrk'Prev : (r, k') ∈ D_prev :=
            (mem_of_kohnertLe_of_isFrozenFrom ihFrozen hMinLePrev r k' hk'Le).mp hrk'Min
          refine ⟨⟨k', lt_of_lt_of_le hcLtStar hk'Le, hrk'Prev⟩, ?_⟩
          by_contra hne
          obtain ⟨kMax, r', hrm, htgt, hEq⟩ :=
            exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
          have hkLeMax : cMin ≤ kMax := le_trans hk'Le (hrm.le_of_mem hrk'Prev)
          have hSame :=
            (mem_of_kohnertStep_of_isFrozenFrom ihFrozen ⟨r, rfl, hne⟩).1 r kMax hkLeMax
          have hIn : (r, kMax) ∈ insert (r', kMax) (D_prev.erase (r, kMax)) := by
            rw [← hEq]; exact hSame.mpr hrm.mem
          rw [Finset.mem_insert, Finset.mem_erase] at hIn
          rcases hIn with hPair | ⟨hnePair, _⟩
          · exact ne_of_gt htgt.lt (Prod.mk.inj hPair).1
          · exact hnePair rfl
        have hColsEq : colsFrom D c = colsFrom D cMin ++ [c] := by
          rw [colsFrom_eq_gt_append_singleton hcCol, hFiltEq, ← colsFrom_def]
        have hRightLowEq :
            rightLowered D c = applyMoves D_prev (descendingRowsFrom (topRowNat D c)) := by
          rw [rightLowered_def, rightLoweredSeq_def, hColsEq, List.flatMap_append,
            List.flatMap_singleton, applyMoves_append]; rfl
        have hMinSeqEq : minPuzzleSeqFrom D c =
            minPuzzleSeqFrom D cMin ++
              descendingRowsDownTo (topRowNat D c) (max (colCount D c) (maxColCountRight D c)) :=
          by rw [minPuzzleSeqFrom, hColsEq, List.flatMap_append, List.flatMap_singleton]; rfl
        obtain ⟨hApp, hLeft, hFroz, hTop, hSeqStep⟩ :=
          rightLowered_col_step hcCol hPrevKohnert hPrevLeft hPrevRight hPrevFix
        rw [hRightLowEq, hApp, hMinSeqEq, applyMoves_append, ihApply]
        exact ⟨hLeft, hFroz, hTop, rfl, ihSeq.append (ihApply.symm ▸ hSeqStep)⟩
      · have hColsEq : colsFrom D c = colsFrom D cMin := by
          rw [colsFrom_eq_gt_of_notMem hcCol, hFiltEq, ← colsFrom_def]
        have hRLEq : rightLowered D c = rightLowered D cMin := by
          rw [rightLowered_def, rightLowered_def, rightLoweredSeq_def, rightLoweredSeq_def, hColsEq]
        have hMSeqEq : minPuzzleSeqFrom D c = minPuzzleSeqFrom D cMin := by
          rw [minPuzzleSeqFrom, minPuzzleSeqFrom, hColsEq]
        have hEmptyTop : topRowNat (rightLowered D cMin) c = 0 := by
          apply topRowNat_eq_zero_of_notMem
          rw [(kohnertLe_rightLowered D cMin).nonemptyCols_eq]
          exact hcCol
        have hMinTopZero : minMaxTopRow D c = 0 := by
          rw [minMaxTopRow_def, topRowNat_eq_zero_of_notMem hcCol, Nat.zero_min]
        refine ⟨fun r c' hlt' ↦ by rw [hRLEq]; exact ihLeft r c' (lt_trans hlt' hcLtStar), ?_,
          hRLEq ▸ hEmptyTop.trans hMinTopZero.symm, hRLEq ▸ hMSeqEq ▸ ihApply, hMSeqEq ▸ ihSeq⟩
        intro r c' hcc' hr
        rw [hRLEq] at hr ⊢
        have hc'Col : c' ∈ nonemptyCols D := by
          rw [← (kohnertLe_rightLowered D cMin).nonemptyCols_eq]
          exact mem_nonemptyCols_iff.mpr ⟨r, hr⟩
        have hcMinLe : cMin ≤ c' := Finset.min'_le _ _
          (Finset.mem_filter.mpr ⟨hc'Col, lt_of_le_of_ne hcc' fun hEq ↦ hcCol (hEq ▸ hc'Col)⟩)
        exact ihFrozen r c' hcMinLe hr
    · rw [Finset.not_nonempty_iff_eq_empty] at hGt
      have hNoGt : ∀ r c' : ℕ+, c < c' → (r, c') ∈ D → False := by
        intro r c' hlt hr
        have hMem : c' ∈ (nonemptyCols D).filter (c < ·) :=
          Finset.mem_filter.mpr ⟨mem_nonemptyCols_iff.mpr ⟨r, hr⟩, hlt⟩
        rw [hGt] at hMem
        exact Finset.notMem_empty _ hMem
      have hMZero : maxColCountRight D c = 0 := by
        rw [maxColCountRight_def, hGt, Finset.sup_empty, Nat.bot_eq_zero]
      by_cases hcCol : c ∈ nonemptyCols D
      · have hColsEq : colsFrom D c = [c] := by
          rw [colsFrom_eq_gt_append_singleton hcCol, hGt, Finset.sort_empty, List.nil_append]
        have hRightLowEq :
            rightLowered D c = applyMoves D (descendingRowsFrom (topRowNat D c)) := by
          rw [rightLowered_def, rightLoweredSeq_def, hColsEq, List.flatMap_singleton]
        have hMinSeqEq : minPuzzleSeqFrom D c =
            descendingRowsDownTo (topRowNat D c) (max (colCount D c) (maxColCountRight D c)) := by
          rw [minPuzzleSeqFrom, hColsEq, List.flatMap_singleton]
        obtain ⟨hApp, hLeft, hFroz, hTop, hSeqStep⟩ :=
          rightLowered_col_step hcCol (kohnertLe_refl D) (fun _ _ _ ↦ Iff.rfl)
            (fun r c' hlt hr ↦ absurd hr (hNoGt r c' hlt))
            (fun r hrM ↦ absurd hrM (by rw [hMZero]; exact Nat.not_le_of_gt r.pos))
        rw [hRightLowEq, hApp, hMinSeqEq]
        exact ⟨hLeft, hFroz, hTop, rfl, hSeqStep⟩
      · have hColsEq : colsFrom D c = [] := by
          rw [colsFrom_eq_gt_of_notMem hcCol, hGt, Finset.sort_empty]
        have hRLEq : rightLowered D c = D := by
          rw [rightLowered_def, rightLoweredSeq_def, hColsEq, List.flatMap_nil, applyMoves_nil]
        have hMSeqEq : minPuzzleSeqFrom D c = [] := by
          rw [minPuzzleSeqFrom, hColsEq, List.flatMap_nil]
        have hFrozen : IsFrozenFrom D c := by
          intro r c' hcc' hr
          rcases eq_or_lt_of_le hcc' with rfl | hlt'
          · exact absurd (mem_nonemptyCols_iff.mpr ⟨r, hr⟩) hcCol
          · exact absurd hr (hNoGt r c' hlt')
        rw [hRLEq, hMSeqEq, applyMoves_nil, isTopmostSeq_nil, topRowNat_eq_zero_of_notMem hcCol,
          minMaxTopRow_def, topRowNat_eq_zero_of_notMem hcCol, Nat.zero_min]
        exact ⟨fun _ _ _ ↦ Iff.rfl, hFrozen, rfl, rfl, trivial⟩

/-- Part (i) of the lowering invariant: `\widehat{D}_c` and `D` match in all columns strictly
to the left of `c`. -/
theorem mem_rightLowered_iff_of_lt (D : Diagram) (c r c' : ℕ+) (hc' : c' < c) :
    (r, c') ∈ rightLowered D c ↔ (r, c') ∈ D :=
  (rightLowered_inv D _ c rfl).1 r c' hc'

/-- Part (ii) of the lowering invariant: every diagram `D' ⪯ \widehat{D}_c` matches
`\widehat{D}_c` in all columns weakly to the right of `c`. -/
theorem mem_of_kohnertLe_rightLowered_iff_of_ge {D D' : Diagram} {c : ℕ+}
    (hle : KohnertLe D' (rightLowered D c)) {r c' : ℕ+} (hc' : c ≤ c') :
    (r, c') ∈ D' ↔ (r, c') ∈ rightLowered D c :=
  mem_of_kohnertLe_of_isFrozenFrom (rightLowered_inv D _ c rfl).2.1 hle r c' hc'

/-- Part (iii) of the lowering invariant: the topmost row in column `c` of `\widehat{D}_c` equals
`minMaxTopRow D c` (`h(D, c)`). -/
theorem topRowNat_rightLowered_eq_minMaxTopRow (D : Diagram) (c : ℕ+) :
    topRowNat (rightLowered D c) c = minMaxTopRow D c :=
  (rightLowered_inv D _ c rfl).2.2.1

/-- `rightLoweredAll D` belongs to `minimalDiagrams D`. -/
theorem rightLoweredAll_mem_minimalDiagrams (D : Diagram) :
    rightLoweredAll D ∈ minimalDiagrams D := by
  rw [mem_minimalDiagrams_iff]
  refine ⟨kohnertLe_rightLoweredAll D, ?_⟩
  by_cases hne : (nonemptyCols D).Nonempty
  · set c₁ := (nonemptyCols D).min' hne
    rw [rightLoweredAll_eq_rightLowered_min hne, isMinimalDiagram_iff_forall_nonemptyRows]
    intro r hr
    obtain ⟨c', hc'⟩ := mem_nonemptyRows_iff.mp hr
    have hc'Col : c' ∈ nonemptyCols D := by
      rw [← (kohnertLe_rightLowered D c₁).nonemptyCols_eq]
      exact mem_nonemptyCols_iff.mpr ⟨r, hc'⟩
    exact (rightLowered_inv D _ c₁ rfl).2.1 r c' (Finset.min'_le _ _ hc'Col) hc'
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hEq : rightLoweredAll D = D := by
      rw [rightLoweredAll_def, hne, Finset.sort_empty, List.flatMap_nil, applyMoves_nil]
    rw [hEq, isMinimalDiagram_iff_forall_nonemptyRows]
    intro r hr
    obtain ⟨c', hc'⟩ := mem_nonemptyRows_iff.mp hr
    have hMem : c' ∈ nonemptyCols D := mem_nonemptyCols_iff.mpr ⟨r, hc'⟩
    rw [hne] at hMem
    exact absurd hMem (Finset.notMem_empty _)

/-- In `rightLoweredAll D`, the topmost row of every column `c` equals `minMaxTopRow D c`. -/
theorem topRowNat_rightLoweredAll_eq_minMaxTopRow (D : Diagram) (c : ℕ+) :
    topRowNat (rightLoweredAll D) c = minMaxTopRow D c := by
  by_cases hne : (nonemptyCols D).Nonempty
  · set c₁ := (nonemptyCols D).min' hne
    by_cases hc : c ∈ nonemptyCols D
    · have hc₁le : c₁ ≤ c := Finset.min'_le _ _ hc
      have hSame : ∀ r : ℕ+, (r, c) ∈ rightLoweredAll D ↔ (r, c) ∈ rightLowered D c := by
        intro r
        rw [rightLoweredAll_eq_rightLowered_min hne]
        exact mem_of_kohnertLe_rightLowered_iff_of_ge (kohnertLe_rightLowered_of_le hc₁le) le_rfl
      rw [← topRowNat_rightLowered_eq_minMaxTopRow D c]
      simp only [topRowNat_def]
      congr 1; ext r; rw [mem_colCells_iff, mem_colCells_iff]; exact hSame r
    · have hcNot : c ∉ nonemptyCols (rightLoweredAll D) := by
        rw [(kohnertLe_rightLoweredAll D).nonemptyCols_eq]; exact hc
      rw [topRowNat_eq_zero_of_notMem hcNot, minMaxTopRow_def,
        topRowNat_eq_zero_of_notMem hc, Nat.zero_min]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hc : c ∉ nonemptyCols D := fun h ↦ by rw [hne] at h; exact Finset.notMem_empty _ h
    have hcNot : c ∉ nonemptyCols (rightLoweredAll D) := by
      rw [(kohnertLe_rightLoweredAll D).nonemptyCols_eq]; exact hc
    rw [topRowNat_eq_zero_of_notMem hcNot, minMaxTopRow_def,
      topRowNat_eq_zero_of_notMem hc, Nat.zero_min]

/-- Applying `minPuzzleSeq D` to `D` produces `rightLoweredAll D`. -/
theorem applyMoves_minPuzzleSeq (D : Diagram) :
    applyMoves D (minPuzzleSeq D) = rightLoweredAll D := by
  by_cases hne : (nonemptyCols D).Nonempty
  · set c₁ := (nonemptyCols D).min' hne
    have hFilt : (nonemptyCols D).filter (c₁ ≤ ·) = nonemptyCols D := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hx ↦ Finset.min'_le _ _ hx
    have hSeqEq : minPuzzleSeq D = minPuzzleSeqFrom D c₁ := by
      rw [minPuzzleSeq_def, minPuzzleSeqFrom, colsFrom_def, hFilt]
    rw [hSeqEq, rightLoweredAll_eq_rightLowered_min hne]
    exact (rightLowered_inv D _ c₁ rfl).2.2.2.1
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [minPuzzleSeq_def, rightLoweredAll_def, hne, Finset.sort_empty,
      List.flatMap_nil, List.flatMap_nil]

/-- `minPuzzleSeq D` is a topmost move sequence from `D`. -/
theorem isTopmostSeq_minPuzzleSeq (D : Diagram) :
    IsTopmostSeq D (minPuzzleSeq D) := by
  by_cases hne : (nonemptyCols D).Nonempty
  · set c₁ := (nonemptyCols D).min' hne
    have hFilt : (nonemptyCols D).filter (c₁ ≤ ·) = nonemptyCols D := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hx ↦ Finset.min'_le _ _ hx
    have hSeqEq : minPuzzleSeq D = minPuzzleSeqFrom D c₁ := by
      rw [minPuzzleSeq_def, minPuzzleSeqFrom, colsFrom_def, hFilt]
    rw [hSeqEq]
    exact (rightLowered_inv D _ c₁ rfl).2.2.2.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [minPuzzleSeq_def, hne, Finset.sort_empty, List.flatMap_nil, isTopmostSeq_nil]
    trivial

/-- `minPuzzleSeq D` is a valid Kohnert sequence from `D` to `rightLoweredAll D`. -/
theorem isValidKohnertSeq_minPuzzleSeq (D : Diagram) :
    IsValidKohnertSeq D (rightLoweredAll D) (minPuzzleSeq D) := by
  rw [← applyMoves_minPuzzleSeq D]
  exact (isTopmostSeq_minPuzzleSeq D).isValidKohnertSeq

/-- The length of `minPuzzleSeq D` equals
`∑ c ∈ nonemptyCols D, (topRowNat D c - minMaxTopRow D c)`. -/
theorem length_minPuzzleSeq (D : Diagram) :
    (minPuzzleSeq D).length = ∑ c ∈ nonemptyCols D, (topRowNat D c - minMaxTopRow D c) := by
  rw [minPuzzleSeq_def, List.length_flatMap]
  have hMap : ((nonemptyCols D).sort (· ≥ ·)).map (fun x ↦
      (descendingRowsDownTo (topRowNat D x) (max (colCount D x) (maxColCountRight D x))).length) =
      ((nonemptyCols D).sort (· ≥ ·)).map (fun x ↦ topRowNat D x - minMaxTopRow D x) := by
    refine List.map_congr_left fun c _ ↦ ?_
    rw [length_descendingRowsDownTo, minMaxTopRow_def]
    omega
  change List.sum _ = _
  rw [hMap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

end Papers.arxiv_2509_17170
