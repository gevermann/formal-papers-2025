module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, "Classical Fibonacci
   compositions", arXiv:2509.04493 (v1), https://arxiv.org/abs/2509.04493v1, DOI:
   https://doi.org/10.1080/00150517.2025.2556149. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04493.Compositions

/-!
# Cut/Join Sequences, MacMahon Conjugation, and Boundary Duality

Formalizes MacMahon's cut/join binary sequence representation (`CutJoin`, `cutJoinSeq`,
`cutJoinEquiv`, `cutJoinFunEquiv`), the combinatorial cut/join proof of `c(n) = 2^{n - 1}`,
MacMahon's conjugate composition `cᶜ`, boundary-duality theorems connecting `C_{\hat{1}}(n)` and
`C_{12}(n)` with endpoints `1`, and the concrete checks for Figures `\ref{311}` and `\ref{conj}`
in *Classical Fibonacci compositions* (Brian Hopkins, `arXiv:2509.04493v1`).

## Main declarations

* `CutJoin`, `CutJoin.swap`, `cutJoinSeq`, `compOfCutJoin`, `cutJoinEquiv`, `cutJoinFunEquiv`:
  MacMahon's cut/join sequence bijection and `compCount_eq_two_pow_via_cutJoin`.
* `conjugate`, `conjugate_conjugate`, `cutJoinSeq_conjugate`: MacMahon conjugation `cᶜ`.
* `head?_eq_one_iff_one_mem_boundaries`, `getLast?_eq_one_iff_pred_mem_boundaries`,
  `isAtLeastTwoComposition_iff_boundaries`, `isOneTwoComposition_iff_boundaries`,
  `isOneTwoComposition_conjugate_of_isAtLeastTwo`,
  `isAtLeastTwoComposition_conjugate_of_isOneTwo`: boundary characterization and endpoint duality.
* `cutJoinSeq_three_one_one`, `cutJoinSeq_two_two_one`, `cutJoinSeq_five`,
  `conjugate_three_one_one`, `conjugate_two_three`: concrete Section 1 and Figures `\ref{311}`,
  `\ref{conj}` checks.

## Source correspondence

* Section 1 (`CFCx2.tex:88-104`, Figure `\ref{311}`): `CutJoin`, `cutJoinSeq`, `cutJoinEquiv`,
  `cutJoinFunEquiv`, `compCount_eq_two_pow_via_cutJoin`, `cutJoinSeq_three_one_one`,
  `cutJoinSeq_two_two_one`, `cutJoinSeq_five`.
* Section 4 (`CFCx2.tex:298-308,344`, Figure `\ref{conj}`): `conjugate`,
  `cutJoinSeq_conjugate`, `conjugate_three_one_one`, `conjugate_two_three`, boundary and endpoint
  duality lemmas.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_04493

public section

/-! ### MacMahon's cut/join sequence representation and `c(n) = 2^{n - 1}` -/

/-- Binary choice at each internal inter-cell gap: `cut` (`C`) separates parts, while `join` (`J`)
joins adjacent cells into the same part. -/
inductive CutJoin : Type
  | cut
  | join
  deriving DecidableEq

/-- Canonical equivalence `CutJoin ≃ Bool`. -/
def CutJoin.equivBool : CutJoin ≃ Bool where
  toFun x := match x with | .cut => true | .join => false
  invFun b := if b then .cut else .join
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite type instance on `CutJoin`. -/
instance instFintypeCutJoin : Fintype CutJoin :=
  Fintype.ofEquiv Bool CutJoin.equivBool.symm

/-- `CutJoin` has cardinality `2`. -/
@[simp]
theorem card_cutJoin : Fintype.card CutJoin = 2 := by
  rw [Fintype.card_congr CutJoin.equivBool, Fintype.card_bool]

/-- Swapping `cut` and `join` choices (`C ↔ J`). -/
def CutJoin.swap : CutJoin → CutJoin
  | .cut => .join
  | .join => .cut

/-- Definitional unfolding of `CutJoin.swap`. -/
theorem CutJoin.swap_def (x : CutJoin) :
    x.swap = match x with | .cut => .join | .join => .cut := by
  rfl

@[simp, grind =]
theorem CutJoin.swap_cut : CutJoin.cut.swap = .join := by
  rfl

@[simp, grind =]
theorem CutJoin.swap_join : CutJoin.join.swap = .cut := by
  rfl

@[simp, grind =]
theorem CutJoin.swap_swap (x : CutJoin) : x.swap.swap = x := by
  cases x <;> rfl

/-- `CutJoin.swap` is an involution. -/
theorem CutJoin.swap_involutive : Function.Involutive CutJoin.swap :=
  CutJoin.swap_swap

/-- The length-`(n - 1)` cut/join sequence of `c : Composition n`: position `i : Fin (n - 1)`
is `cut` iff `(i + 1 : Fin (n + 1))` belongs to `c.boundaries`. -/
def cutJoinSeq {n : ℕ} (c : Composition n) : List CutJoin :=
  List.ofFn fun i : Fin (n - 1) ↦
    if (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries then .cut else .join

/-- Definitional unfolding of `cutJoinSeq`. -/
theorem cutJoinSeq_def {n : ℕ} (c : Composition n) :
    cutJoinSeq c = List.ofFn fun i : Fin (n - 1) ↦
      if (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries then .cut else .join := by
  rfl

/-- Length of `cutJoinSeq c` equals `n - 1`. -/
@[simp, grind =]
theorem length_cutJoinSeq {n : ℕ} (c : Composition n) : (cutJoinSeq c).length = n - 1 := by
  simp [cutJoinSeq_def]

/-- Reconstruct a composition of `n` from a cut/join sequence of length `n - 1`. -/
def compOfCutJoin (n : ℕ) (w : List CutJoin) (hw : w.length = n - 1) : Composition n :=
  let s : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i : Fin (n - 1) ↦ w[i.1]'(by omega) = .cut
  ((compositionAsSetEquiv n).symm s).toComposition

private lemma mem_boundaries_compOfCutJoin_iff {n : ℕ} {w : List CutJoin}
    (hw : w.length = n - 1) (i : Fin (n - 1)) :
    (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ∈ (compOfCutJoin n w hw).boundaries ↔
      w[i.1]'(by omega) = .cut := by
  dsimp only [compOfCutJoin]
  rw [CompositionAsSet.toComposition_boundaries]
  have h1 : (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) =
      ⟨1 + (i : ℕ), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1]
  have hmem : ∀ s : Finset (Fin (n - 1)),
      (⟨1 + (i : ℕ), by omega⟩ : Fin (n + 1)) ∈ ((compositionAsSetEquiv n).symm s).boundaries ↔
        i ∈ s := by
    intro s
    have hs := (compositionAsSetEquiv n).apply_symm_apply s
    have hiff : i ∈ compositionAsSetEquiv n ((compositionAsSetEquiv n).symm s) ↔ i ∈ s := by
      rw [hs]
    simpa [compositionAsSetEquiv] using hiff
  rw [hmem]
  simp

/-- Canonical equivalence `Composition n ≃ {w : List CutJoin // w.length = n - 1}` via MacMahon's
cut/join sequences. -/
def cutJoinEquiv (n : ℕ) : Composition n ≃ { w : List CutJoin // w.length = n - 1 } where
  toFun c := ⟨cutJoinSeq c, length_cutJoinSeq c⟩
  invFun w := compOfCutJoin n w.1 w.2
  left_inv c := by
    apply Composition.boundaries_injective n
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp
    by_cases hxlast : x = Fin.last n
    · subst hxlast; simp
    have hx_ge : 1 ≤ (x : ℕ) := by
      by_contra hlt
      exact hx0 (Fin.ext (by rw [Fin.val_zero]; omega))
    have hx_lt : (x : ℕ) < n := by
      by_contra hge
      have hx_le : (x : ℕ) ≤ n := Nat.le_of_lt_succ x.2
      exact hxlast (Fin.ext (by rw [Fin.val_last]; omega))
    let i : Fin (n - 1) := ⟨(x : ℕ) - 1, by omega⟩
    have hx_eq : x = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hx_eq, mem_boundaries_compOfCutJoin_iff]
    simp [cutJoinSeq_def]
  right_inv w := by
    apply Subtype.ext
    refine List.ext_getElem (by simp [w.2]) fun k hk1 hk2 ↦ ?_
    have hk' : k < n - 1 := by simpa using hk1
    simp only [cutJoinSeq_def, List.getElem_ofFn, mem_boundaries_compOfCutJoin_iff w.2 ⟨k, hk'⟩]
    cases hw : w.1[k]'hk2 <;> simp

/-- Forward application of `cutJoinEquiv`. -/
@[simp]
theorem cutJoinEquiv_apply {n : ℕ} (c : Composition n) :
    (cutJoinEquiv n c).1 = cutJoinSeq c := by
  rfl

/-- Equivalence between `Composition n` and `(n - 1)`-tuples of `CutJoin` choices. -/
def cutJoinFunEquiv (n : ℕ) : Composition n ≃ (Fin (n - 1) → CutJoin) :=
  (cutJoinEquiv n).trans
    { toFun := fun w i ↦ w.1[i.1]'(by rw [w.2]; exact i.2)
      invFun := fun f ↦ ⟨List.ofFn f, by simp⟩
      left_inv := fun w ↦ by
        apply Subtype.ext
        refine List.ext_getElem (by simp [w.2]) fun k hk1 hk2 ↦ ?_
        simp
      right_inv := fun f ↦ by
        funext i
        simp }

/-- Combinatorial proof of MacMahon's formula `c(n) = 2^{n - 1}` via the cut/join bijection
`cutJoinFunEquiv`. -/
theorem compCount_eq_two_pow_via_cutJoin (n : ℕ) : compCount n = 2 ^ (n - 1) := by
  rw [compCount_def, Fintype.card_congr (cutJoinFunEquiv n), Fintype.card_fun, card_cutJoin,
    Fintype.card_fin]

/-! ### MacMahon's conjugate composition and boundary duality -/

/-- MacMahon's conjugate composition `cᶜ` (Boolean complement in the refinement lattice of
`Composition n`, swapping every internal `cut` and `join` choice). -/
def conjugate {n : ℕ} (c : Composition n) : Composition n :=
  cᶜ

/-- Definitional unfolding of `conjugate`. -/
theorem conjugate_def {n : ℕ} (c : Composition n) : conjugate c = cᶜ := by
  rfl

/-- Conjugation is an involution: `(conjugate c).conjugate = c`. -/
@[simp, grind =]
theorem conjugate_conjugate {n : ℕ} (c : Composition n) : conjugate (conjugate c) = c := by
  simp [conjugate_def]

/-- `conjugate` is an involution. -/
theorem conjugate_involutive (n : ℕ) : Function.Involutive (@conjugate n) :=
  conjugate_conjugate

/-- `conjugate` is a bijection on `Composition n`. -/
theorem conjugate_bijective (n : ℕ) : Function.Bijective (@conjugate n) :=
  (conjugate_involutive n).bijective

/-- Conjugation swaps every cut and join choice in MacMahon's cut/join sequence. -/
theorem cutJoinSeq_conjugate {n : ℕ} (c : Composition n) :
    cutJoinSeq (conjugate c) = (cutJoinSeq c).map CutJoin.swap := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  have hk' : k < n - 1 := by simpa using hk1
  have h0 : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
  have hlast : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n :=
    Fin.ext_iff.not.mpr (by simp; omega)
  simp only [cutJoinSeq_def, List.getElem_map, List.getElem_ofFn, conjugate_def,
    Composition.boundaries_compl, Finset.mem_union, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, h0, hlast, or_self, or_false]
  by_cases hmem : (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries <;> simp [hmem]

/-- For `1 ≤ n`, a composition of `n` begins with part `1` iff `1` is a boundary point. -/
theorem head?_eq_one_iff_one_mem_boundaries {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    c.blocks.head? = some 1 ↔ (⟨1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
  have hne : c.blocks ≠ [] := blocks_ne_nil_of_pos hn c
  have hlen : 0 < c.length := List.length_pos_of_ne_nil hne
  constructor
  · intro hhead
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
    have ha : a = 1 := by
      rw [ht, List.head?_cons, Option.some.injEq] at hhead
      exact hhead
    subst ha
    refine Finset.mem_map.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp [Composition.boundary, Composition.sizeUpTo, ht]
  · intro hmem
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hval : c.sizeUpTo i = 1 := by simpa [Composition.boundary] using congrArg Fin.val hi
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      simp at hval
    | 1 =>
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
      have ha : a = 1 := by
        simpa [Composition.sizeUpTo, ht] using hval
      simp [ht, ha]
    | j + 2 =>
      have hlen2 : 2 ≤ c.length := by omega
      have h01 : c.sizeUpTo 0 < c.sizeUpTo 1 := c.sizeUpTo_strict_mono (by omega)
      have h12 : c.sizeUpTo 1 < c.sizeUpTo 2 := c.sizeUpTo_strict_mono (by omega)
      have h2i : c.sizeUpTo 2 ≤ c.sizeUpTo (j + 2) := c.monotone_sizeUpTo (by omega)
      rw [Composition.sizeUpTo_zero] at h01
      dsimp at hval
      omega

/-- For `1 ≤ n`, a composition of `n` ends with part `1` iff `n - 1` is a boundary point. -/
theorem getLast?_eq_one_iff_pred_mem_boundaries {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    c.blocks.getLast? = some 1 ↔ (⟨n - 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
  have hrev : (⟨1, by omega⟩ : Fin (n + 1)).rev = ⟨n - 1, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [← List.head?_reverse, ← Composition.reverse_blocks,
    head?_eq_one_iff_one_mem_boundaries hn c.reverse, Composition.mem_boundaries_reverse_iff, hrev]

/-- A composition has all parts `≥ 2` iff no two consecutive positions in `{0, ..., n}` are
both boundaries. -/
theorem isAtLeastTwoComposition_iff_boundaries {n : ℕ} (c : Composition n) :
    IsAtLeastTwoComposition c ↔
      ∀ i : Fin n, ¬ (i.castSucc ∈ c.boundaries ∧ i.succ ∈ c.boundaries) := by
  rw [isAtLeastTwoComposition_iff]
  constructor
  · intro hc i ⟨h1, h2⟩
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    have hpv : c.sizeUpTo p = i := by simpa [Composition.boundary] using congrArg Fin.val hp
    have hqv : c.sizeUpTo q = (i : ℕ) + 1 := by
      simpa [Composition.boundary] using congrArg Fin.val hq
    have hpq : (p : ℕ) < q := by
      by_contra hle
      have hle' : (q : ℕ) ≤ p := Nat.le_of_not_lt hle
      have hmono := c.monotone_sizeUpTo hle'
      omega
    have hp_lt : (p : ℕ) < c.length := by omega
    have hstep := c.sizeUpTo_succ hp_lt
    have hge2 : 2 ≤ c.blocks[p.1] := hc _ (List.getElem_mem hp_lt)
    have hmono : c.sizeUpTo ((p : ℕ) + 1) ≤ c.sizeUpTo q := c.monotone_sizeUpTo hpq
    omega
  · intro hno b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hb
    have hpos := c.blocks_pos' p hp
    have hp_lt : p < c.length := by simpa [Composition.length] using hp
    by_contra hlt
    have hb1 : c.blocks[p] = 1 := by omega
    have hstep := c.sizeUpTo_succ hp_lt
    rw [hb1] at hstep
    have hle_n : c.sizeUpTo (p + 1) ≤ n := c.sizeUpTo_le (p + 1)
    let i : Fin n := ⟨c.sizeUpTo p, by omega⟩
    refine hno i ⟨?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨⟨p, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [Composition.boundary, i]
    · refine Finset.mem_map.mpr ⟨⟨p + 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [Composition.boundary, i, hstep]

/-- A composition has all parts in `{1, 2}` iff among any two consecutive positions in
`{0, ..., n}`, at least one is a boundary. -/
theorem isOneTwoComposition_iff_boundaries {n : ℕ} (c : Composition n) :
    IsOneTwoComposition c ↔
      ∀ i : Fin n, i.castSucc ∈ c.boundaries ∨ i.succ ∈ c.boundaries := by
  rw [isOneTwoComposition_iff]
  constructor
  · intro hc i
    let idx := c.index i
    have hle : c.sizeUpTo idx ≤ i := c.sizeUpTo_index_le i
    have hlt : (i : ℕ) < c.sizeUpTo ((idx : ℕ) + 1) := c.lt_sizeUpTo_index_succ i
    have hsucc : c.sizeUpTo ((idx : ℕ) + 1) = c.sizeUpTo idx + c.blocksFun idx :=
      c.sizeUpTo_succ' idx
    have hmem : c.blocksFun idx = 1 ∨ c.blocksFun idx = 2 := hc _ (c.blocksFun_mem_blocks idx)
    by_cases hleft : (i : ℕ) = c.sizeUpTo idx
    · left
      refine Finset.mem_map.mpr ⟨⟨idx.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [Composition.boundary, hleft]
    · right
      have hright : (i : ℕ) + 1 = c.sizeUpTo ((idx : ℕ) + 1) := by omega
      refine Finset.mem_map.mpr ⟨⟨idx.1 + 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [Composition.boundary, hright]
  · intro hcov b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hb
    have hpos := c.blocks_pos' p hp
    have hp_lt : p < c.length := by simpa [Composition.length] using hp
    by_contra hnot
    have hge3 : 3 ≤ c.blocks[p] := by omega
    have hstep := c.sizeUpTo_succ hp_lt
    have hle_n : c.sizeUpTo (p + 1) ≤ n := c.sizeUpTo_le (p + 1)
    let i : Fin n := ⟨c.sizeUpTo p + 1, by omega⟩
    have hcases := hcov i
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and] at hcases
    rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hqv : c.sizeUpTo q = c.sizeUpTo p + 1 := by
        simpa [Composition.boundary, i] using congrArg Fin.val hq
      have hpq : p < q := by
        by_contra hle
        have := c.monotone_sizeUpTo (Nat.le_of_not_lt hle)
        omega
      have hqp : (q : ℕ) < p + 1 := by
        by_contra hle
        have := c.monotone_sizeUpTo (Nat.le_of_not_lt hle)
        omega
      omega
    · have hqv : c.sizeUpTo q = c.sizeUpTo p + 2 := by
        simpa [Composition.boundary, i] using congrArg Fin.val hq
      have hpq : p < q := by
        by_contra hle
        have := c.monotone_sizeUpTo (Nat.le_of_not_lt hle)
        omega
      have hqp : (q : ℕ) < p + 1 := by
        by_contra hle
        have := c.monotone_sizeUpTo (Nat.le_of_not_lt hle)
        omega
      omega

/-- Conjugating a composition in `C_{\hat{1}}(n)` (`n ≥ 2`) produces a composition in `C_{12}(n)`
whose first and last parts are both `1`. -/
theorem isOneTwoComposition_conjugate_of_isAtLeastTwo {n : ℕ} (hn : 2 ≤ n)
    {c : Composition n} (hc : IsAtLeastTwoComposition c) :
    IsOneTwoComposition (conjugate c) ∧
      (conjugate c).blocks.head? = some 1 ∧ (conjugate c).blocks.getLast? = some 1 := by
  have hno := (isAtLeastTwoComposition_iff_boundaries c).mp hc
  have h12 : IsOneTwoComposition (conjugate c) := by
    rw [isOneTwoComposition_iff_boundaries]
    intro i
    simp only [conjugate_def, Composition.boundaries_compl, Finset.mem_union, Finset.mem_compl]
    have hnot := not_and_or.mp (hno i)
    rcases hnot with hleft | hright
    · exact Or.inl (Or.inl hleft)
    · exact Or.inr (Or.inl hright)
  have h01 : (⟨1, by omega⟩ : Fin (n + 1)) ∉ c.boundaries := by
    intro hmem
    exact hno ⟨0, by omega⟩ ⟨c.zero_mem_boundaries, hmem⟩
  have hn1 : (⟨n - 1, by omega⟩ : Fin (n + 1)) ∉ c.boundaries := by
    intro hmem
    have hlast : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
    exact hno ⟨n - 1, by omega⟩ ⟨hcast ▸ hmem, hlast ▸ c.last_mem_boundaries⟩
  have hhead : (conjugate c).blocks.head? = some 1 := by
    rw [head?_eq_one_iff_one_mem_boundaries (by omega), conjugate_def,
      Composition.boundaries_compl, Finset.mem_union, Finset.mem_compl]
    exact Or.inl h01
  have hlast : (conjugate c).blocks.getLast? = some 1 := by
    rw [getLast?_eq_one_iff_pred_mem_boundaries (by omega), conjugate_def,
      Composition.boundaries_compl, Finset.mem_union, Finset.mem_compl]
    exact Or.inl hn1
  exact ⟨h12, hhead, hlast⟩

/-- Conversely, conjugating a composition in `C_{12}(n)` (`n ≥ 2`) whose first and last parts are
both `1` produces a composition in `C_{\hat{1}}(n)`. -/
theorem isAtLeastTwoComposition_conjugate_of_isOneTwo {n : ℕ} (hn : 2 ≤ n)
    {c : Composition n} (hc : IsOneTwoComposition c)
    (hhead : c.blocks.head? = some 1) (hlast : c.blocks.getLast? = some 1) :
    IsAtLeastTwoComposition (conjugate c) := by
  have hcov := (isOneTwoComposition_iff_boundaries c).mp hc
  have h1mem : (⟨1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries :=
    (head?_eq_one_iff_one_mem_boundaries (by omega) c).mp hhead
  have hn1mem : (⟨n - 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries :=
    (getLast?_eq_one_iff_pred_mem_boundaries (by omega) c).mp hlast
  rw [isAtLeastTwoComposition_iff_boundaries]
  intro i ⟨hi1, hi2⟩
  simp only [conjugate_def, Composition.boundaries_compl, Finset.mem_union, Finset.mem_compl,
    Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
  by_cases hi0 : i.1 = 0
  · have hsucc : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
    rw [hsucc] at hi2
    rcases hi2 with hnot | h0 | hlastn
    · exact hnot h1mem
    · have hval : (1 : ℕ) = 0 := by simpa using congrArg Fin.val h0
      omega
    · have hval : (1 : ℕ) = n := by simpa using congrArg Fin.val hlastn
      omega
  · by_cases hilast : i.1 = n - 1
    · have hcast : i.castSucc = ⟨n - 1, by omega⟩ := Fin.ext (by simp [hilast])
      rw [hcast] at hi1
      rcases hi1 with hnot | h0 | hlastn
      · exact hnot hn1mem
      · have hval : n - 1 = 0 := by simpa using congrArg Fin.val h0
        omega
      · have hval : n - 1 = n := by simpa using congrArg Fin.val hlastn
        omega
    · have hc1 : i.castSucc ∉ c.boundaries := by
        rcases hi1 with hnot | h0 | hlastn
        · exact hnot
        · exfalso
          have hval : i.1 = 0 := by simpa using congrArg Fin.val h0
          exact hi0 hval
        · exfalso
          have hval : i.1 = n := by simpa using congrArg Fin.val hlastn
          omega
      have hc2 : i.succ ∉ c.boundaries := by
        rcases hi2 with hnot | h0 | hlastn
        · exact hnot
        · exfalso
          have hval : i.1 + 1 = 0 := by simpa using congrArg Fin.val h0
          omega
        · exfalso
          have hval : i.1 + 1 = n := by simpa using congrArg Fin.val hlastn
          exact hilast (by omega)
      rcases hcov i with h | h
      · exact hc1 h
      · exact hc2 h

/-! ### Concrete Section 1 and Figure `\ref{311}`, `\ref{conj}` checks -/

/-- Figure `\ref{311}`: `(3, 1, 1)` has cut/join sequence `J J C C`. -/
theorem cutJoinSeq_three_one_one :
    cutJoinSeq (compOfBlocks (n := 5) [3, 1, 1] (by decide) (by decide)) =
      [.join, .join, .cut, .cut] := by
  rw [compOfBlocks_def]
  decide

/-- Section 1 text (`CFCx2.tex:88`): `(2, 2, 1)` has cut/join sequence `J C J C`. -/
theorem cutJoinSeq_two_two_one :
    cutJoinSeq (compOfBlocks (n := 5) [2, 2, 1] (by decide) (by decide)) =
      [.join, .cut, .join, .cut] := by
  rw [compOfBlocks_def]
  decide

/-- Section 1 text (`CFCx2.tex:88`): `(5)` has cut/join sequence `J J J J`. -/
theorem cutJoinSeq_five :
    cutJoinSeq (Composition.single 5 (by decide)) = [.join, .join, .join, .join] := by
  decide

/-- Figure `\ref{conj}`: the conjugate of `(3, 1, 1)` is `(1, 1, 3)` (which equals its reversal),
with cut/join sequence `C C J J`. -/
theorem conjugate_three_one_one :
    conjugate (compOfBlocks (n := 5) [3, 1, 1] (by decide) (by decide)) =
        compOfBlocks (n := 5) [1, 1, 3] (by decide) (by decide) ∧
      (compOfBlocks (n := 5) [3, 1, 1] (by decide) (by decide)).reverse =
        compOfBlocks (n := 5) [1, 1, 3] (by decide) (by decide) ∧
      cutJoinSeq (conjugate (compOfBlocks (n := 5) [3, 1, 1] (by decide) (by decide))) =
        [.cut, .cut, .join, .join] := by
  refine ⟨?_, ?_, ?_⟩
  · apply Composition.boundaries_injective 5
    rw [conjugate_def, Composition.boundaries_compl, compOfBlocks_def, compOfBlocks_def]
    decide
  · ext1
    simp
  · rw [cutJoinSeq_conjugate, compOfBlocks_def]
    decide

/-- Figure `\ref{conj}`: `(2, 3)` has cut/join sequence `J C J J`, and its conjugate is
`(1, 2, 1, 1)` with cut/join sequence `C J C C`. -/
theorem conjugate_two_three :
    cutJoinSeq (compOfBlocks (n := 5) [2, 3] (by decide) (by decide)) =
        [.join, .cut, .join, .join] ∧
      conjugate (compOfBlocks (n := 5) [2, 3] (by decide) (by decide)) =
        compOfBlocks (n := 5) [1, 2, 1, 1] (by decide) (by decide) ∧
      cutJoinSeq (conjugate (compOfBlocks (n := 5) [2, 3] (by decide) (by decide))) =
        [.cut, .join, .cut, .cut] := by
  refine ⟨by rw [compOfBlocks_def]; decide, ?_, ?_⟩
  · apply Composition.boundaries_injective 5
    rw [conjugate_def, Composition.boundaries_compl, compOfBlocks_def, compOfBlocks_def]
    decide
  · rw [cutJoinSeq_conjugate, compOfBlocks_def]
    decide

end

end Papers.arxiv_2509_04493
