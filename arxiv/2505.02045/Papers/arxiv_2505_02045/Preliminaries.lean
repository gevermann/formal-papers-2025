module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On two conjectures about
   pattern avoidance of cyclic permutations", arXiv:2505.02045,
   https://arxiv.org/abs/2505.02045. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Preliminaries on Pattern Avoidance of Cyclic Permutations

This module develops the foundational carriers, value-interval partitions, and group-inversion
symmetries for simultaneous one-line and standard-cycle pattern avoidance of cyclic permutations in
standard Lean axioms, formalizing Section 1 and the first part of Section 2 of Junyao Pan,
*On two conjectures about pattern avoidance of cyclic permutations* (`arXiv:2505.02045`).

Given `π : Equiv.Perm (Fin n)` (modeling $S_n$ on $[n] = \{1, \dots, n\}$ via $x \mapsto x + 1$),
`IsCyclicPerm π` expresses that `π` forms a single cycle across all of `Fin n`. Its standard cycle
form `(1, c_2, ..., c_n)` is modeled as the permutation `stdCyclePerm π : Equiv.Perm (Fin n)`
sending `k` to `(π ^ k.val) 0` (so `0` maps to `0`, matching $c_1 = 1$). Conjugation of the
canonical cycle `finRotate n` via `permOfStdCycle c = c * finRotate n * c⁻¹` gives an exact
bijection between cyclic permutations of `Fin n` and permutations fixing `0`.

## Main declarations

- `Papers.arxiv_2505_02045.perm4321`, `perm4312`, `perm1324`, `perm1342`, `IsEndingWith21`:
  length-4 patterns and the predicate for patterns $\tau = \tau_1 \cdots \tau_{k-2} 2 1$
  ($k \ge 4$), with `.size`, `.inv`, and 4-index avoidance characterizations.
- `Papers.arxiv_2505_02045.IsCyclicPerm`, `stdCycleTuple`, `stdCyclePerm`, `permOfStdCycle`,
  `cyclicPermEquivStdCycle`: cyclic permutations, computable `Decidable` instance, connections to
  `TauCeti.orbitCount` and `Equiv.Perm.IsCycle`, standard cycle form, and conjugation equivalence.
- `Papers.arxiv_2505_02045.cyclicAvoidsFinset`, `cyclicAvoidsCount`, `cyclicAvoidsSlice`,
  `cyclicAvoidsCount_eq_sum_slice`: joint one-line and standard-cycle avoidance sets, counts
  $a_n(\sigma_1, \dots, \sigma_k; \tau)$, position-of-$2$ slices, and slice partition sum.
- `Papers.arxiv_2505_02045.val_stdCyclePerm_lt_of_mem_slice_perm213`,
  `image_stdCyclePerm_before_two_eq`, `image_stdCyclePerm_after_two_eq`: value intervals before and
  after $2$ in the standard cycle form of a $213$-cycle-avoiding permutation.
- `Papers.arxiv_2505_02045.cyclicAvoidsInvEquiv`, `cyclicAvoidsCount_perm213_eq_perm312`:
  group-inversion bijection between $\mathcal{A}_n(S; 213)$ and $\mathcal{A}_n(S^{-1}; 312)$.

## Source correspondence

- Section 1 (`main.tex`, lines 156–177): `IsCyclicPerm`,
  `stdCyclePerm`, `cyclicAvoidsFinset`, `cyclicAvoidsCount`, `IsEndingWith21`.
- Fact `\label{pan2-0}`: `val_stdCyclePerm_before_two_mem`, `val_stdCyclePerm_after_two_mem`,
  `image_stdCyclePerm_before_two_eq`, `image_stdCyclePerm_after_two_eq`.
- Equation `\label{eq1}`: `cyclicAvoidsSlice`, `cyclicAvoidsCount_eq_sum_slice`.
- Remark `\label{pan2-1}`: `cyclicAvoidsInvEquiv`, `cyclicAvoidsCount_perm213_eq_perm312`,
  `cyclicAvoidsCount_pair_perm213_eq_perm312`.

## Formalization Notes

None in Section 1 or the initial part of Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2505_02045

section Helpers

/-- Computable reconstruction of a permutation on `Fin n` from an injective `f : Fin n → Fin n`. -/
def permOfInj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) :=
  have hpos : ∀ y : Fin n,
      0 < ((List.finRange n).filter (fun i ↦ decide (f i = y))).length := fun y ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf y
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)
  { toFun := f
    invFun := fun y ↦ ((List.finRange n).filter (fun i ↦ decide (f i = y)))[0]'(hpos y)
    left_inv := fun i ↦
      hf <| of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hpos (f i)))).2
    right_inv := fun y ↦
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hpos y))).2 }

@[simp, grind =] theorem permOfInj_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    (i : Fin n) : permOfInj f hf i = f i := rfl

/-- Step of `finRotate n` at a non-last index `i.val + 1 < n`. -/
theorem finRotate_of_val_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    finRotate n i = ⟨i.val + 1, hi⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rcases i with ⟨iv, hiv⟩
  exact finRotate_of_lt (by dsimp at hi; omega)

/-- Wrap-around step of `finRotate n` at the last index `i.val + 1 = n`. -/
theorem finRotate_of_val_last {n : ℕ} {i : Fin n} (hi : i.val + 1 = n) :
    finRotate n i = ⟨0, i.pos⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  have hlast : i = Fin.last m := Fin.ext (by dsimp; omega)
  rw [hlast, finRotate_last]; rfl

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

end Helpers

section Patterns

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
      π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
      π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [PatternPerm.le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ π.perm (pos4 i j k l (p.symm x))) :=
        (strictMono_fin4_iff _).mpr
          ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩⟩
      simpa only [OrderEmbedding.coe_ofStrictMono, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p u) (b := p v)

private lemma containsPattern_lift_exists {n : ℕ} {ω : Equiv.Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [Equiv.Perm.containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

/-- The decreasing permutation `4321` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0`). -/
def perm4321 : PatternPerm := PatternPerm.decreasingPerm 4 (by decide)
/-- The permutation `4312` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 0, 3 ↦ 1`). -/
def perm4312 : PatternPerm := PatternPerm.ofList [4, 3, 1, 2] (by decide) (by decide) (by decide)
/-- The permutation `1324` of size `4` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def perm1324 : PatternPerm := PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)
/-- The permutation `1342` of size `4` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`). -/
def perm1342 : PatternPerm := PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)

/-- Explicit list representation of `perm4321` as `[4, 3, 2, 1]`. -/
theorem perm4321_eq_ofList :
    perm4321 = PatternPerm.ofList [4, 3, 2, 1] (by decide) (by decide) (by decide) := by decide

@[simp, grind =] theorem size_perm4321 : perm4321.size = 4 := rfl
@[simp, grind =] theorem size_perm4312 : perm4312.size = 4 := rfl
@[simp, grind =] theorem size_perm1324 : perm1324.size = 4 := rfl
@[simp, grind =] theorem size_perm1342 : perm1342.size = 4 := rfl

@[simp, grind =] theorem inv_perm4321 : perm4321.inv = perm4321 := by decide
@[simp, grind =] theorem inv_perm3421 : PatternPerm.perm3421.inv = perm4312 := by decide
@[simp, grind =] theorem inv_perm4312 : perm4312.inv = PatternPerm.perm3421 := by decide
@[simp, grind =] theorem inv_perm1324 : perm1324.inv = perm1324 := by decide
@[simp, grind =] theorem inv_perm1423 : PatternPerm.perm1423.inv = perm1342 := by decide
@[simp, grind =] theorem inv_perm1342 : perm1342.inv = PatternPerm.perm1423 := by decide

theorem perm4321_le_iff (π : PatternPerm) :
    perm4321 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm l < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm i :=
  le_iff_quad size_perm4321 3 2 1 0 rfl rfl rfl rfl

theorem perm4312_le_iff (π : PatternPerm) :
    perm4312 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm k < π.perm l ∧ π.perm l < π.perm j ∧ π.perm j < π.perm i :=
  le_iff_quad size_perm4312 2 3 1 0 rfl rfl rfl rfl

theorem perm1324_le_iff (π : PatternPerm) :
    perm1324 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm l :=
  le_iff_quad size_perm1324 0 2 1 3 rfl rfl rfl rfl

theorem perm1342_le_iff (π : PatternPerm) :
    perm1342 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm l ∧ π.perm l < π.perm j ∧ π.perm j < π.perm k :=
  le_iff_quad size_perm1342 0 3 1 2 rfl rfl rfl rfl

theorem containsPattern_perm4321_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm4321 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω k ∧ ω k < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4321_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm4321_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm4321 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω k ∧ ω k < ω j ∧ ω j < ω i) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm4321_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm4312_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm4312 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω l ∧ ω l < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4312_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm4312_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm4312 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω l ∧ ω l < ω j ∧ ω j < ω i) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm4312_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1324_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm1324 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω k ∧ ω k < ω j ∧ ω j < ω l :=
  containsPattern_lift_exists fun hn ↦ perm1324_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm1324_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm1324 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω k ∧ ω k < ω j ∧ ω j < ω l) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm1324_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1342_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm1342 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω l ∧ ω l < ω j ∧ ω j < ω k :=
  containsPattern_lift_exists fun hn ↦ perm1342_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm1342_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm1342 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω l ∧ ω l < ω j ∧ ω j < ω k) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm1342_iff ω).not.trans not_exists_quad)

/-- `ω` contains `1324` or `1423` iff there exist `i < j < k < l` with
`ω i < ω k`, `ω k < ω j`, and `ω k < ω l`. -/
theorem containsPattern_perm1324_or_perm1423_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm1324 ∨ ω.ContainsPattern PatternPerm.perm1423 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω k ∧ ω k < ω j ∧ ω k < ω l := by
  rw [containsPattern_perm1324_iff, Equiv.Perm.containsPattern_perm1423_iff]
  constructor
  · rintro (⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hjl⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, hik, hkl', hlj⟩)
    · exact ⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hkj.trans hjl⟩
    · exact ⟨i, j, k, l, hij, hjk, hkl, hik, hkl'.trans hlj, hkl'⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hkl'⟩
    rcases lt_or_gt_of_ne (fun h ↦ (hjk.trans hkl).ne (ω.injective h)) with hlt | hgt
    · exact Or.inl ⟨i, j, k, l, hij, hjk, hkl, hik, hkj, hlt⟩
    · exact Or.inr ⟨i, j, k, l, hij, hjk, hkl, hik, hkl', hgt⟩

/-- `ω` avoids both `1324` and `1423` iff no quadruple `i < j < k < l` satisfies
`ω i < ω k`, `ω k < ω j`, and `ω k < ω l`. -/
theorem avoidsPattern_perm1324_and_perm1423_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (ω.AvoidsPattern perm1324 ∧ ω.AvoidsPattern PatternPerm.perm1423) ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω k ∧ ω k < ω j ∧ ω k < ω l) := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, ← not_or,
    containsPattern_perm1324_or_perm1423_iff]
  exact not_exists_quad

/-- Predicate expressing that `τ` has length `k ≥ 4` and ends in `2, 1`, i.e.
$\tau = \tau_1 \cdots \tau_{k-2} 2 1$ (in 0-based `Fin k`, `τ(k - 2) = 1` and `τ(k - 1) = 0`). -/
def IsEndingWith21 (τ : PatternPerm) : Prop :=
  ∃ h : 4 ≤ τ.size,
    (τ.perm ⟨τ.size - 2, by omega⟩).val = 1 ∧ (τ.perm ⟨τ.size - 1, by omega⟩).val = 0

theorem isEndingWith21_def (τ : PatternPerm) :
    IsEndingWith21 τ ↔ ∃ h : 4 ≤ τ.size,
      (τ.perm ⟨τ.size - 2, by omega⟩).val = 1 ∧ (τ.perm ⟨τ.size - 1, by omega⟩).val = 0 :=
  Iff.rfl

/-- Computable decidability of `IsEndingWith21`. -/
instance instDecidableIsEndingWith21 (τ : PatternPerm) : Decidable (IsEndingWith21 τ) :=
  inferInstanceAs (Decidable (∃ h : 4 ≤ τ.size,
    (τ.perm ⟨τ.size - 2, by omega⟩).val = 1 ∧ (τ.perm ⟨τ.size - 1, by omega⟩).val = 0))

@[simp] theorem isEndingWith21_perm3421 : IsEndingWith21 PatternPerm.perm3421 := by decide
@[simp] theorem isEndingWith21_perm4321 : IsEndingWith21 perm4321 := by decide

/-- Any pattern satisfying `IsEndingWith21` has length at least `4`. -/
theorem IsEndingWith21.four_le_size {τ : PatternPerm} (hτ : IsEndingWith21 τ) : 4 ≤ τ.size :=
  hτ.1

/-- In a pattern ending in `2, 1`, every entry before the penultimate position exceeds `2`. -/
theorem IsEndingWith21.lt_of_lt_sub_two {τ : PatternPerm} (hτ : IsEndingWith21 τ)
    {s : Fin τ.size} (hs : s.val < τ.size - 2) :
    τ.perm ⟨τ.size - 2, by have := hτ.1; omega⟩ < τ.perm s := by
  have h4 : 4 ≤ τ.size := hτ.1
  have h2 : (τ.perm ⟨τ.size - 2, by omega⟩).val = 1 := hτ.2.1
  have h1 : (τ.perm ⟨τ.size - 1, by omega⟩).val = 0 := hτ.2.2
  have hne2 : s ≠ ⟨τ.size - 2, by omega⟩ := fun heq ↦ by
    have hv : s.val = τ.size - 2 := congrArg Fin.val heq; omega
  have hne1 : s ≠ ⟨τ.size - 1, by omega⟩ := fun heq ↦ by
    have hv : s.val = τ.size - 1 := congrArg Fin.val heq; omega
  have hv2 : (τ.perm s).val ≠ 1 := fun hv ↦ hne2 (τ.perm.injective (Fin.ext (hv.trans h2.symm)))
  have hv1 : (τ.perm s).val ≠ 0 := fun hv ↦ hne1 (τ.perm.injective (Fin.ext (hv.trans h1.symm)))
  change (τ.perm ⟨τ.size - 2, by omega⟩).val < (τ.perm s).val; omega

/-- In a pattern ending in `2, 1`, the final value `1` is strictly less than `2`. -/
theorem IsEndingWith21.last_lt_penult {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    τ.perm ⟨τ.size - 1, by have := hτ.1; omega⟩ <
      τ.perm ⟨τ.size - 2, by have := hτ.1; omega⟩ := by
  have h2 : (τ.perm ⟨τ.size - 2, by have := hτ.1; omega⟩).val = 1 := hτ.2.1
  have h1 : (τ.perm ⟨τ.size - 1, by have := hτ.1; omega⟩).val = 0 := hτ.2.2
  change (τ.perm ⟨τ.size - 1, by have := hτ.1; omega⟩).val <
    (τ.perm ⟨τ.size - 2, by have := hτ.1; omega⟩).val; omega

end Patterns

section CyclicPermAndStdCycle

/-- A permutation `π : Equiv.Perm (Fin n)` is a cyclic permutation when all elements of `Fin n`
lie in the same cycle of `π` (i.e. `π` consists of a single `n`-cycle when `n ≥ 1`). -/
def IsCyclicPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, π.SameCycle x y

theorem isCyclicPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsCyclicPerm π ↔ ∀ x y : Fin n, π.SameCycle x y := Iff.rfl

/-- The orbit map sending `k : Fin n` to `(π ^ k.val) 0`. -/
def stdCycleTuple {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) : Fin n :=
  (π ^ k.val) ⟨0, k.pos⟩

@[simp, grind =] theorem stdCycleTuple_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    stdCycleTuple π k = (π ^ k.val) ⟨0, k.pos⟩ := rfl

/-- The `0`-th entry of `stdCycleTuple π` is `0`. -/
theorem stdCycleTuple_zero {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    stdCycleTuple π ⟨0, hn⟩ = ⟨0, hn⟩ := by simp [stdCycleTuple]

private lemma exists_pow_lt_of_sameCycle {n : ℕ} {π : Equiv.Perm (Fin n)}
    {x y : Fin n} (hxy : π.SameCycle x y) :
    ∃ k : ℕ, k < n ∧ (π ^ k) x = y := by
  have hn : 0 < n := x.pos
  obtain ⟨m, rfl⟩ := hxy
  have hord_pos : 0 < orderOf π := orderOf_pos π
  let r : ℕ := (m % (orderOf π : ℤ)).toNat
  have hr_nonneg : 0 ≤ m % (orderOf π : ℤ) := Int.emod_nonneg m (by positivity)
  have hpow : (π ^ r) x = (π ^ m) x := by
    have hz : (r : ℤ) = m % (orderOf π : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hdiv := Int.emod_add_mul_ediv m (orderOf π : ℤ)
    rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one,
      ← hz, zpow_natCast]
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun k ↦ (π ^ k) x = (π ^ m) x
  have hS_ne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpow⟩⟩
  let k₀ := S.min' hS_ne
  have hk₀_mem := S.min'_mem hS_ne
  have hk₀_eq : (π ^ k₀) x = (π ^ m) x := (Finset.mem_filter.mp hk₀_mem).2
  refine ⟨k₀, ?_, hk₀_eq⟩
  by_contra hge
  have hn_le : n ≤ k₀ := not_lt.mp hge
  let f : Fin (n + 1) → Fin n := fun t ↦ (π ^ t.val) x
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle; omega
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨a, b, hfab, hab_ne⟩ := hnot_inj
  wlog hab : a.val < b.val generalizing a b
  · exact this b a hfab.symm hab_ne.symm
      (lt_of_le_of_ne (not_lt.mp hab) (Fin.val_ne_of_ne hab_ne.symm))
  have hd_lt : b.val - a.val ≤ k₀ := by dsimp [k₀] at hn_le ⊢; have := b.isLt; omega
  have hshift : (π ^ (b.val - a.val)) x = x :=
    (π ^ a.val).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]; exact hfab.symm)
  let k₁ := k₀ - (b.val - a.val)
  have hk₁_lt : k₁ < k₀ := by dsimp [k₁, k₀] at hd_lt hn_le ⊢; omega
  have hk₁_eq : (π ^ k₁) x = (π ^ m) x := by
    calc (π ^ k₁) x = (π ^ k₁) ((π ^ (b.val - a.val)) x) := by rw [hshift]
      _ = (π ^ (k₁ + (b.val - a.val))) x := by rw [← Equiv.Perm.mul_apply, ← pow_add]
      _ = (π ^ m) x := by rw [Nat.sub_add_cancel hd_lt, hk₀_eq]
  have hk₁_mem : k₁ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1; dsimp [k₁]; omega), hk₁_eq⟩
  exact not_le_of_gt hk₁_lt (S.min'_le k₁ hk₁_mem)

/-- `π` is cyclic iff `stdCycleTuple π` is injective (hence bijective on `Fin n`). -/
theorem isCyclicPerm_iff_injective_stdCycleTuple {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsCyclicPerm π ↔ Function.Injective (stdCycleTuple π) := by
  by_cases hn : 0 < n
  · refine ⟨fun hπ ↦ (Finite.injective_iff_surjective (f := stdCycleTuple π)).mpr fun y ↦ ?_,
      fun hinj x y ↦ ?_⟩
    · obtain ⟨k, hk, heq⟩ := exists_pow_lt_of_sameCycle (hπ ⟨0, hn⟩ y); exact ⟨⟨k, hk⟩, heq⟩
    · obtain ⟨kx, rfl⟩ := Finite.surjective_of_injective hinj x
      obtain ⟨ky, rfl⟩ := Finite.surjective_of_injective hinj y
      have h0x : π.SameCycle ⟨0, hn⟩ (stdCycleTuple π kx) := ⟨kx.val, by simp [stdCycleTuple]⟩
      have h0y : π.SameCycle ⟨0, hn⟩ (stdCycleTuple π ky) := ⟨ky.val, by simp [stdCycleTuple]⟩
      exact h0x.symm.trans h0y
  · have hn0 : n = 0 := by omega
    subst hn0; exact ⟨fun _ i ↦ Fin.elim0 i, fun _ x ↦ Fin.elim0 x⟩

/-- Computable decidability of `IsCyclicPerm`. -/
instance instDecidablePredIsCyclicPerm (n : ℕ) : DecidablePred (@IsCyclicPerm n) := fun π ↦
  decidable_of_iff (Function.Injective (stdCycleTuple π))
    (isCyclicPerm_iff_injective_stdCycleTuple π).symm

/-- For `n > 0`, `IsCyclicPerm π` holds iff `TauCeti.orbitCount π = 1`. -/
theorem isCyclicPerm_iff_orbitCount_eq_one {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    IsCyclicPerm π ↔ TauCeti.orbitCount π = 1 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : 0 < TauCeti.orbitCount π := π.orbitCount_pos
  rw [isCyclicPerm_def, ← TauCeti.orbitCount_le_one_iff]; omega

/-- For `n ≥ 2`, `IsCyclicPerm π` holds iff `π.IsCycle` and `π.support = Finset.univ`. -/
theorem isCyclicPerm_iff_isCycle_and_support {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    IsCyclicPerm π ↔ π.IsCycle ∧ π.support = Finset.univ := by
  constructor
  · intro hπ
    have hsupp : π.support = Finset.univ := by
      ext x; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro hfix
      have heq0 : x = ⟨0, by omega⟩ := (hπ x ⟨0, by omega⟩).eq_of_left hfix
      have heq1 : x = ⟨1, by omega⟩ := (hπ x ⟨1, by omega⟩).eq_of_left hfix
      have : (0 : ℕ) = 1 := congrArg Fin.val (heq0.symm.trans heq1); omega
    exact ⟨⟨⟨0, by omega⟩, Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ _),
      fun y _ ↦ hπ ⟨0, by omega⟩ y⟩, hsupp⟩
  · rintro ⟨hcyc, hsupp⟩ x y
    exact hcyc.sameCycle (Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ _))
      (Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ _))

@[simp] theorem isCyclicPerm_finRotate (n : ℕ) : IsCyclicPerm (finRotate n) := by
  rcases n with _ | _ | m
  · intro x; exact Fin.elim0 x
  · intro x y; rw [Fin.ext (show x.val = y.val by have := x.isLt; have := y.isLt; omega)]
  · exact (isCyclicPerm_iff_isCycle_and_support (by omega) _).mpr
      ⟨isCycle_finRotate, support_finRotate⟩

/-- The inverse of a cyclic permutation is cyclic. -/
theorem IsCyclicPerm.inv {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsCyclicPerm π) :
    IsCyclicPerm π⁻¹ := fun x y ↦ Equiv.Perm.sameCycle_inv.mpr (hπ x y)

@[simp] theorem isCyclicPerm_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsCyclicPerm π⁻¹ ↔ IsCyclicPerm π :=
  ⟨fun h ↦ inv_inv π ▸ h.inv, IsCyclicPerm.inv⟩

/-- Conjugation preserves the cyclic-permutation property `IsCyclicPerm`. -/
theorem IsCyclicPerm.conj {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsCyclicPerm π)
    (g : Equiv.Perm (Fin n)) : IsCyclicPerm (g * π * g⁻¹) := by
  intro x y
  obtain ⟨m, hm⟩ := hπ (g⁻¹ x) (g⁻¹ y)
  refine ⟨m, ?_⟩
  have hpow : (g * π * g⁻¹) ^ m = g * π ^ m * g⁻¹ := by
    have := (map_zpow (MulAut.conj g) π m).symm
    simpa only [MulAut.conj_apply] using this
  rw [hpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hm]; simp

/-- The standard cycle form `(1, c_2, ..., c_n)` of a permutation `π : Equiv.Perm (Fin n)`,
sending `k : Fin n` to `(π ^ k.val) 0` whenever `π` is cyclic (and defaulting to `1` otherwise). -/
def stdCyclePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if h : Function.Injective (stdCycleTuple π) then permOfInj (stdCycleTuple π) h else 1

@[simp, grind =] theorem stdCyclePerm_apply_of_isCyclicPerm {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsCyclicPerm π) (k : Fin n) :
    stdCyclePerm π k = (π ^ k.val) ⟨0, k.pos⟩ := by
  have hinj := (isCyclicPerm_iff_injective_stdCycleTuple π).mp hπ
  unfold stdCyclePerm; rw [dite_eq_left hinj]; rfl

@[simp] theorem stdCyclePerm_zero_apply {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    stdCyclePerm π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  unfold stdCyclePerm
  by_cases hinj : Function.Injective (stdCycleTuple π)
  · rw [dite_eq_left hinj]; rfl
  · rw [dite_eq_right hinj]; rfl

/-- When `π` is not cyclic, `stdCyclePerm π` defaults to `1`. -/
theorem stdCyclePerm_eq_one_of_not_isCyclicPerm {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : ¬ IsCyclicPerm π) : stdCyclePerm π = 1 := by
  unfold stdCyclePerm
  rw [dite_eq_right]
  exact fun hinj ↦ hπ ((isCyclicPerm_iff_injective_stdCycleTuple π).mpr hinj)

theorem stdCyclePerm_one_apply {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsCyclicPerm π)
    (hn : 1 < n) : stdCyclePerm π ⟨1, hn⟩ = π ⟨0, by omega⟩ := by
  rw [stdCyclePerm_apply_of_isCyclicPerm hπ, pow_one]

/-- Every cyclic permutation satisfies `(π ^ n) = 1`. -/
theorem IsCyclicPerm.pow_self_eq_one {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsCyclicPerm π) :
    π ^ n = 1 := by
  apply Equiv.Perm.ext; intro x
  have hn : 0 < n := x.pos
  obtain ⟨k, hk⟩ := (stdCyclePerm π).surjective x
  have hxk : (π ^ k.val) ⟨0, hn⟩ = x := by simpa [stdCyclePerm_apply_of_isCyclicPerm hπ] using hk
  suffices h0 : (π ^ n) ⟨0, hn⟩ = ⟨0, hn⟩ by
    change (π ^ n) x = x
    calc (π ^ n) x = (π ^ n) ((π ^ k.val) ⟨0, hn⟩) := by rw [← hxk]
      _ = (π ^ (n + k.val)) ⟨0, hn⟩ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
      _ = (π ^ k.val) ((π ^ n) ⟨0, hn⟩) := by rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply]
      _ = x := by rw [h0, hxk]
  obtain ⟨m, hm⟩ := (stdCyclePerm π).surjective ((π ^ n) ⟨0, hn⟩)
  have hm_eq : (π ^ m.val) ⟨0, hn⟩ = (π ^ n) ⟨0, hn⟩ := by
    simpa [stdCyclePerm_apply_of_isCyclicPerm hπ] using hm
  by_cases hm0 : m.val = 0
  · simpa [hm0] using hm_eq.symm
  · have hprev : (π ^ (n - m.val)) ⟨0, hn⟩ = ⟨0, hn⟩ :=
      (π ^ m.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le m.isLt.le, hm_eq])
    have hinj := (isCyclicPerm_iff_injective_stdCycleTuple π).mp hπ
    have heq : (⟨n - m.val, by omega⟩ : Fin n) = ⟨0, hn⟩ := hinj (by simp [stdCycleTuple, hprev])
    have : n - m.val = 0 := congrArg Fin.val heq; have := m.isLt; omega

/-- In a cyclic permutation `π`, applying `π` to `stdCyclePerm π i` steps to `finRotate n i`. -/
theorem apply_stdCyclePerm {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsCyclicPerm π)
    (i : Fin n) : π (stdCyclePerm π i) = stdCyclePerm π (finRotate n i) := by
  have hn : 0 < n := i.pos
  by_cases hi : i.val + 1 < n
  · rw [finRotate_of_val_lt hi, stdCyclePerm_apply_of_isCyclicPerm hπ,
      stdCyclePerm_apply_of_isCyclicPerm hπ, pow_succ', Equiv.Perm.mul_apply]
  · have hlast : i.val + 1 = n := by have := i.isLt; omega
    rw [finRotate_of_val_last hlast, stdCyclePerm_zero_apply,
      stdCyclePerm_apply_of_isCyclicPerm hπ, ← Equiv.Perm.mul_apply, ← pow_succ', hlast,
      hπ.pow_self_eq_one, Equiv.Perm.one_apply]

/-- Construct the cyclic permutation `c * finRotate n * c⁻¹` from a standard cycle form `c`. -/
def permOfStdCycle {n : ℕ} (c : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  c * finRotate n * c⁻¹

theorem permOfStdCycle_def {n : ℕ} (c : Equiv.Perm (Fin n)) :
    permOfStdCycle c = c * finRotate n * c⁻¹ := rfl

@[simp] theorem isCyclicPerm_permOfStdCycle {n : ℕ} (c : Equiv.Perm (Fin n)) :
    IsCyclicPerm (permOfStdCycle c) := (isCyclicPerm_finRotate n).conj c

@[simp] theorem permOfStdCycle_apply_self {n : ℕ} (c : Equiv.Perm (Fin n)) (i : Fin n) :
    permOfStdCycle c (c i) = c (finRotate n i) := by simp [permOfStdCycle]

private lemma finRotate_pow_zero_eq {n : ℕ} (k : Fin n) :
    (finRotate n ^ k.val) ⟨0, k.pos⟩ = k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), finRotate_of_val_lt hk]

@[simp] theorem stdCyclePerm_permOfStdCycle {n : ℕ} (c : Equiv.Perm (Fin n))
    (hc0 : ∀ hn : 0 < n, c ⟨0, hn⟩ = ⟨0, hn⟩) :
    stdCyclePerm (permOfStdCycle c) = c := by
  ext k
  have hn : 0 < n := k.pos
  rw [stdCyclePerm_apply_of_isCyclicPerm (isCyclicPerm_permOfStdCycle c)]
  have hpow : ∀ m : ℕ, (permOfStdCycle c ^ m) ⟨0, hn⟩ = c ((finRotate n ^ m) ⟨0, hn⟩) := fun m ↦ by
    induction m with
    | zero => simp [hc0 hn]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, permOfStdCycle_apply_self,
        pow_succ', Equiv.Perm.mul_apply]
  rw [hpow k.val, finRotate_pow_zero_eq k]

@[simp] theorem permOfStdCycle_stdCyclePerm {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsCyclicPerm π) : permOfStdCycle (stdCyclePerm π) = π := by
  ext x; obtain ⟨i, rfl⟩ := (stdCyclePerm π).surjective x
  rw [permOfStdCycle_apply_self, apply_stdCyclePerm hπ]

/-- Canonical bijection between cyclic permutations of `Fin n` and permutations fixing `0`. -/
def cyclicPermEquivStdCycle (n : ℕ) :
    {π : Equiv.Perm (Fin n) // IsCyclicPerm π} ≃
      {c : Equiv.Perm (Fin n) // ∀ hn : 0 < n, c ⟨0, hn⟩ = ⟨0, hn⟩} where
  toFun π := ⟨stdCyclePerm π.1, fun hn ↦ stdCyclePerm_zero_apply hn π.1⟩
  invFun c := ⟨permOfStdCycle c.1, isCyclicPerm_permOfStdCycle c.1⟩
  left_inv π := Subtype.ext (permOfStdCycle_stdCyclePerm π.2)
  right_inv c := Subtype.ext (stdCyclePerm_permOfStdCycle c.1 c.2)

@[simp] theorem cyclicPermEquivStdCycle_apply {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // IsCyclicPerm π}) :
    ((cyclicPermEquivStdCycle n π : Equiv.Perm (Fin n))) = stdCyclePerm π.1 := rfl

@[simp] theorem cyclicPermEquivStdCycle_symm_apply {n : ℕ}
    (c : {c : Equiv.Perm (Fin n) // ∀ hn : 0 < n, c ⟨0, hn⟩ = ⟨0, hn⟩}) :
    (((cyclicPermEquivStdCycle n).symm c : Equiv.Perm (Fin n))) = permOfStdCycle c.1 := rfl

/-- Standard cycle form of the group inverse `π⁻¹`: fixes `0` and reverses `(c_2, ..., c_n)`. -/
theorem stdCyclePerm_inv_apply {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsCyclicPerm π)
    (k : Fin n) :
    stdCyclePerm π⁻¹ k =
      if hk : k.val = 0 then ⟨0, k.pos⟩
      else stdCyclePerm π ⟨n - k.val, by have := k.pos; omega⟩ := by
  have hn : 0 < n := k.pos
  rw [stdCyclePerm_apply_of_isCyclicPerm hπ.inv]
  split_ifs with hk0
  · simp [hk0]
  · rw [stdCyclePerm_apply_of_isCyclicPerm hπ]
    apply (π ^ k.val).injective
    have h1 : (π ^ k.val) ((π⁻¹ ^ k.val) ⟨0, hn⟩) = ⟨0, hn⟩ := by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
    have h2 : (π ^ k.val) ((π ^ (n - k.val)) ⟨0, hn⟩) = ⟨0, hn⟩ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le k.isLt.le,
        hπ.pow_self_eq_one, Equiv.Perm.one_apply]
    exact h1.trans h2.symm

end CyclicPermAndStdCycle

section AvoidanceAndSlices

/-- The finset $\mathcal{A}_n(S; \tau)$ of cyclic permutations `π : Equiv.Perm (Fin n)` avoiding
every `σ ∈ S` in one-line form and avoiding `τ` in standard cycle form. -/
def cyclicAvoidsFinset (n : ℕ) (S : Finset PatternPerm) (τ : PatternPerm) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦
    IsCyclicPerm π ∧ (∀ σ ∈ S, π.AvoidsPattern σ) ∧ (stdCyclePerm π).AvoidsPattern τ

theorem cyclicAvoidsFinset_def (n : ℕ) (S : Finset PatternPerm) (τ : PatternPerm) :
    cyclicAvoidsFinset n S τ =
      Finset.univ.filter fun π ↦
        IsCyclicPerm π ∧ (∀ σ ∈ S, π.AvoidsPattern σ) ∧ (stdCyclePerm π).AvoidsPattern τ :=
  rfl

@[simp, grind =] theorem mem_cyclicAvoidsFinset {n : ℕ} {S : Finset PatternPerm} {τ : PatternPerm}
    {π : Equiv.Perm (Fin n)} :
    π ∈ cyclicAvoidsFinset n S τ ↔
      IsCyclicPerm π ∧ (∀ σ ∈ S, π.AvoidsPattern σ) ∧ (stdCyclePerm π).AvoidsPattern τ := by
  simp [cyclicAvoidsFinset]

/-- The count $a_n(S; \tau) = |\mathcal{A}_n(S; \tau)|$. -/
def cyclicAvoidsCount (n : ℕ) (S : Finset PatternPerm) (τ : PatternPerm) : ℕ :=
  (cyclicAvoidsFinset n S τ).card

theorem cyclicAvoidsCount_def (n : ℕ) (S : Finset PatternPerm) (τ : PatternPerm) :
    cyclicAvoidsCount n S τ = (cyclicAvoidsFinset n S τ).card := rfl

/-- Position-of-$2$ slice $\mathcal{A}_n(S; \tau)\big|_2^j$ (`2 ≤ j ≤ n`), where `stdCyclePerm π`
has value `1` (1-based $2$) at 0-based index `j - 1`. -/
def cyclicAvoidsSlice (n : ℕ) (S : Finset PatternPerm) (τ : PatternPerm) (j : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  (cyclicAvoidsFinset n S τ).filter fun π ↦
    ∃ (_ : 2 ≤ j) (_ : j ≤ n), (stdCyclePerm π ⟨j - 1, by omega⟩).val = 1

theorem cyclicAvoidsSlice_def (n : ℕ) (S : Finset PatternPerm) (τ : PatternPerm) (j : ℕ) :
    cyclicAvoidsSlice n S τ j =
      (cyclicAvoidsFinset n S τ).filter fun π ↦
        ∃ (_ : 2 ≤ j) (_ : j ≤ n), (stdCyclePerm π ⟨j - 1, by omega⟩).val = 1 :=
  rfl

@[simp, grind =] theorem mem_cyclicAvoidsSlice {n : ℕ} {S : Finset PatternPerm} {τ : PatternPerm}
    {j : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ cyclicAvoidsSlice n S τ j ↔
      π ∈ cyclicAvoidsFinset n S τ ∧
        ∃ (_ : 2 ≤ j) (_ : j ≤ n), (stdCyclePerm π ⟨j - 1, by omega⟩).val = 1 := by
  simp [cyclicAvoidsSlice]

/-- Slice membership simplification when `2 ≤ j ≤ n`. -/
theorem mem_cyclicAvoidsSlice_of_bounds {n : ℕ} {S : Finset PatternPerm} {τ : PatternPerm}
    {j : ℕ} (hj1 : 2 ≤ j) (hjn : j ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ cyclicAvoidsSlice n S τ j ↔
      π ∈ cyclicAvoidsFinset n S τ ∧ (stdCyclePerm π ⟨j - 1, by omega⟩).val = 1 := by
  rw [mem_cyclicAvoidsSlice]
  exact ⟨fun ⟨h1, _, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hj1, hjn, h2⟩⟩

/-- Partition of `cyclicAvoidsCount n S τ` into position-of-$2$ slices over `j ∈ Icc 2 n`
for `n ≥ 2`. -/
theorem cyclicAvoidsCount_eq_sum_slice {n : ℕ} (hn : 2 ≤ n) (S : Finset PatternPerm)
    (τ : PatternPerm) :
    cyclicAvoidsCount n S τ = ∑ j ∈ Finset.Icc 2 n, (cyclicAvoidsSlice n S τ j).card := by
  have hpos : 0 < n := by omega
  let posOfTwo : Equiv.Perm (Fin n) → ℕ := fun π ↦ ((stdCyclePerm π).symm ⟨1, by omega⟩).val + 1
  have hmem_Icc : ∀ π ∈ cyclicAvoidsFinset n S τ, posOfTwo π ∈ Finset.Icc 2 n := by
    intro π _
    let idx := (stdCyclePerm π).symm ⟨1, by omega⟩
    have hne0 : idx.val ≠ 0 := fun h0 ↦ by
      have hidx : idx = ⟨0, hpos⟩ := Fin.ext h0
      have hval : stdCyclePerm π idx = ⟨1, by omega⟩ := (stdCyclePerm π).apply_symm_apply _
      rw [hidx, stdCyclePerm_zero_apply] at hval
      have : (0 : ℕ) = 1 := congrArg Fin.val hval; omega
    have := idx.isLt
    exact Finset.mem_Icc.mpr ⟨by dsimp [posOfTwo, idx]; omega, by dsimp [posOfTwo, idx]; omega⟩
  have hslice_eq : ∀ j ∈ Finset.Icc 2 n,
      cyclicAvoidsSlice n S τ j = (cyclicAvoidsFinset n S τ).filter (fun π ↦ posOfTwo π = j) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    ext π
    rw [mem_cyclicAvoidsSlice_of_bounds hj1 hjn, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun hval ↦ ?_, fun hpos2 ↦ ?_⟩
    · have hs : (stdCyclePerm π).symm ⟨1, by omega⟩ = ⟨j - 1, by omega⟩ :=
        ((stdCyclePerm π).symm_apply_eq).mpr (Fin.ext hval).symm
      dsimp [posOfTwo]; rw [hs]; dsimp; omega
    · have hs : ((stdCyclePerm π).symm ⟨1, by omega⟩).val = j - 1 := by
        dsimp [posOfTwo] at hpos2; omega
      have hf : (stdCyclePerm π).symm ⟨1, by omega⟩ = ⟨j - 1, by omega⟩ := Fin.ext hs
      exact congrArg Fin.val (show stdCyclePerm π ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ by
        rw [← hf, Equiv.apply_symm_apply])
  rw [cyclicAvoidsCount_def, Finset.card_eq_sum_card_fiberwise hmem_Icc]
  exact Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card (hslice_eq j hj).symm

/-- In a `213`-cycle-avoiding cyclic permutation whose value `1` (1-based $2$) sits at `r - 1`,
every entry strictly before `r - 1` (after index `0`) exceeds every entry strictly after `r - 1`. -/
theorem val_stdCyclePerm_lt_of_mem_slice_perm213 {n : ℕ} {S : Finset PatternPerm} {r : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ cyclicAvoidsSlice n S PatternPerm.perm213 r)
    {p q : Fin n} (hp0 : 0 < p.val) (hpr : p.val < r - 1) (hrq : r - 1 < q.val) :
    stdCyclePerm π q < stdCyclePerm π p := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, hr1, hrn, hrval⟩
  have h213 := (mem_cyclicAvoidsFinset.mp hfin).2.2
  let mid : Fin n := ⟨r - 1, by omega⟩
  have hpm : p < mid := Fin.lt_def.mpr hpr
  have hmq : mid < q := Fin.lt_def.mpr hrq
  have hp_ne0 : (stdCyclePerm π p).val ≠ 0 := fun h0 ↦ by
    have hp_eq := (stdCyclePerm π).injective
      (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply p.pos π)).symm))
    have : p.val = 0 := congrArg Fin.val hp_eq; omega
  have hp_ne1 : (stdCyclePerm π p).val ≠ 1 := fun h1 ↦
    hpm.ne ((stdCyclePerm π).injective (Fin.ext (h1.trans hrval.symm)))
  have hmp_val : stdCyclePerm π mid < stdCyclePerm π p := by
    change (stdCyclePerm π mid).val < (stdCyclePerm π p).val; rw [hrval]; omega
  have hnot := (Equiv.Perm.avoidsPattern_perm213_iff (stdCyclePerm π)).mp h213 p mid q hpm hmq
  exact lt_of_le_of_ne (le_of_not_gt fun hpq ↦ hnot ⟨hmp_val, hpq⟩)
    fun heq ↦ (hpm.trans hmq).ne ((stdCyclePerm π).injective heq.symm)

/-- Value bounds before $2$ in the standard cycle form: for `1 ≤ p.val < r - 1`,
`n - r + 2 ≤ (stdCyclePerm π p).val` and `(stdCyclePerm π p).val ≤ n - 1`. -/
theorem val_stdCyclePerm_before_two_mem {n : ℕ} {S : Finset PatternPerm} {r : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ cyclicAvoidsSlice n S PatternPerm.perm213 r)
    {p : Fin n} (hp0 : 0 < p.val) (hpr : p.val < r - 1) :
    n - r + 2 ≤ (stdCyclePerm π p).val ∧ (stdCyclePerm π p).val ≤ n - 1 := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨_, hr1, hrn, hrval⟩
  refine ⟨?_, by have := (stdCyclePerm π p).isLt; omega⟩
  have hp_ne0 : (stdCyclePerm π p).val ≠ 0 := fun h0 ↦ by
    have hp_eq := (stdCyclePerm π).injective
      (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply p.pos π)).symm))
    have : p.val = 0 := congrArg Fin.val hp_eq; omega
  have hp_ne1 : (stdCyclePerm π p).val ≠ 1 := fun h1 ↦ by
    have hp_eq : p = ⟨r - 1, by omega⟩ := (stdCyclePerm π).injective (Fin.ext (h1.trans hrval.symm))
    have : p.val = r - 1 := congrArg Fin.val hp_eq; omega
  let idxOf : Fin (n - r + 2) → Fin n := fun t ↦
    if t.val = 0 then ⟨0, by omega⟩ else ⟨r - 2 + t.val, by have := t.isLt; omega⟩
  have hidx_inj : Function.Injective idxOf := fun a b hab ↦ by
    have hv := congrArg Fin.val hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · dsimp [idxOf] at hv; rw [ite_eq_left ha0, ite_eq_right hb0] at hv; dsimp at hv; omega
    · dsimp [idxOf] at hv; rw [ite_eq_right ha0, ite_eq_left hb0] at hv; dsimp at hv; omega
    · dsimp [idxOf] at hv; rw [ite_eq_right ha0, ite_eq_right hb0] at hv; dsimp at hv
      exact Fin.ext (by omega)
  let f : Fin (n - r + 2) → Fin (stdCyclePerm π p).val := fun t ↦
    ⟨(stdCyclePerm π (idxOf t)).val, by
      by_cases ht0 : t.val = 0
      · dsimp [idxOf]; rw [ite_eq_left ht0, stdCyclePerm_zero_apply]; dsimp; omega
      · by_cases ht1 : t.val = 1
        · dsimp [idxOf]; rw [ite_eq_right ht0]
          have hmid : (⟨r - 2 + t.val, by have := t.isLt; omega⟩ : Fin n) = ⟨r - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hmid, hrval]; omega
        · dsimp [idxOf]; rw [ite_eq_right ht0]
          exact val_stdCyclePerm_lt_of_mem_slice_perm213 hπ hp0 hpr (by dsimp; omega)⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    have hv : (f a).val = (f b).val := congrArg Fin.val hab
    exact hidx_inj ((stdCyclePerm π).injective (Fin.ext hv))
  simpa using Fintype.card_le_of_injective f hf

/-- Value bounds after $2$ in the standard cycle form: for `r - 1 < q.val`,
`2 ≤ (stdCyclePerm π q).val` and `(stdCyclePerm π q).val ≤ n - r + 1`. -/
theorem val_stdCyclePerm_after_two_mem {n : ℕ} {S : Finset PatternPerm} {r : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ cyclicAvoidsSlice n S PatternPerm.perm213 r)
    {q : Fin n} (hrq : r - 1 < q.val) :
    2 ≤ (stdCyclePerm π q).val ∧ (stdCyclePerm π q).val ≤ n - r + 1 := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨_, hr1, hrn, hrval⟩
  have hq0 : (stdCyclePerm π q).val ≠ 0 := fun h0 ↦ by
    have hq_eq := (stdCyclePerm π).injective
      (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply q.pos π)).symm))
    have : q.val = 0 := congrArg Fin.val hq_eq; omega
  have hq1 : (stdCyclePerm π q).val ≠ 1 := fun h1 ↦ by
    have hq_eq : q = ⟨r - 1, by omega⟩ := (stdCyclePerm π).injective (Fin.ext (h1.trans hrval.symm))
    have : q.val = r - 1 := congrArg Fin.val hq_eq; omega
  refine ⟨by omega, ?_⟩
  let f : Fin (r - 2) → Fin (n - 1 - (stdCyclePerm π q).val) := fun t ↦
    ⟨n - 1 - (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).val, by
      have hlt : (stdCyclePerm π q).val <
          (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).val :=
        val_stdCyclePerm_lt_of_mem_slice_perm213 hπ (by dsimp; omega)
          (by dsimp; have := t.isLt; omega) hrq
      have := (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).isLt; omega⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    have hval := congrArg Fin.val hab; dsimp [f] at hval
    have ha_lt := (stdCyclePerm π ⟨a.val + 1, by have := a.isLt; omega⟩).isLt
    have hb_lt := (stdCyclePerm π ⟨b.val + 1, by have := b.isLt; omega⟩).isLt
    have heq_val : (stdCyclePerm π ⟨a.val + 1, by have := a.isLt; omega⟩).val =
        (stdCyclePerm π ⟨b.val + 1, by have := b.isLt; omega⟩).val := by omega
    have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext heq_val))
    dsimp at hinj; exact Fin.ext (by omega)
  have hcard : r - 2 ≤ n - 1 - (stdCyclePerm π q).val := by
    simpa using Fintype.card_le_of_injective f hf
  have := (stdCyclePerm π q).isLt; omega

/-- Exact finset identity before $2$ in the standard cycle form: for
`π ∈ cyclicAvoidsSlice n S perm213 r`, `{c_2, ..., c_{r-1}} = Icc (n - r + 2) (n - 1)`. -/
theorem image_stdCyclePerm_before_two_eq {n : ℕ} {S : Finset PatternPerm} {r : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ cyclicAvoidsSlice n S PatternPerm.perm213 r) :
    ((Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < r - 1).image
      (fun i ↦ (stdCyclePerm π i).val)) = Finset.Icc (n - r + 2) (n - 1) := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨_, hr1, hrn, _⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hir⟩
    exact Finset.mem_Icc.mpr (val_stdCyclePerm_before_two_mem hπ (by omega) hir)
  · have hinj : Set.InjOn (fun i : Fin n ↦ (stdCyclePerm π i).val)
        ↑(Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < r - 1) :=
      fun a _ b _ hab ↦ (stdCyclePerm π).injective (Fin.ext hab)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    have hmap : ((Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < r - 1).image Fin.val) =
        Finset.Ico 1 (r - 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun ⟨hk1, hkr⟩ ↦ ⟨⟨k, by omega⟩, ⟨hk1, hkr⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap, Nat.card_Ico]; omega

/-- Exact finset identity after $2$ in the standard cycle form: for
`π ∈ cyclicAvoidsSlice n S perm213 r`, `{c_{r+1}, ..., c_n} = Icc 2 (n - r + 1)`. -/
theorem image_stdCyclePerm_after_two_eq {n : ℕ} {S : Finset PatternPerm} {r : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ cyclicAvoidsSlice n S PatternPerm.perm213 r) :
    ((Finset.univ.filter fun i : Fin n ↦ r - 1 < i.val).image
      (fun i ↦ (stdCyclePerm π i).val)) = Finset.Icc 2 (n - r + 1) := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨_, hr1, hrn, _⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr (val_stdCyclePerm_after_two_mem hπ (Finset.mem_filter.mp hi).2)
  · have hinj : Set.InjOn (fun i : Fin n ↦ (stdCyclePerm π i).val)
        ↑(Finset.univ.filter fun i : Fin n ↦ r - 1 < i.val) :=
      fun a _ b _ hab ↦ (stdCyclePerm π).injective (Fin.ext hab)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    have hmap : ((Finset.univ.filter fun i : Fin n ↦ r - 1 < i.val).image Fin.val) =
        Finset.Ico r n := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨by omega, heq ▸ i.isLt⟩,
        fun ⟨hkr, hkn⟩ ↦ ⟨⟨k, hkn⟩, by dsimp; omega, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap, Nat.card_Ico]; omega

private lemma avoidsPattern_perm312_stdCyclePerm_inv {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsCyclicPerm π) (h213 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm213) :
    (stdCyclePerm π⁻¹).AvoidsPattern PatternPerm.perm312 := by
  rw [Equiv.Perm.avoidsPattern_perm312_iff]
  intro i j k hij hjk ⟨hjk_val, hki_val⟩
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [hi_eq, stdCyclePerm_zero_apply] at hki_val
    have : (stdCyclePerm π⁻¹ k).val < 0 := hki_val; omega
  · have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
    have hk0 : k.val ≠ 0 := by have : i.val < j.val := hij; have : j.val < k.val := hjk; omega
    rw [stdCyclePerm_inv_apply hπ j, dite_eq_right hj0,
      stdCyclePerm_inv_apply hπ k, dite_eq_right hk0] at hjk_val
    rw [stdCyclePerm_inv_apply hπ k, dite_eq_right hk0,
      stdCyclePerm_inv_apply hπ i, dite_eq_right hi0] at hki_val
    exact (Equiv.Perm.avoidsPattern_perm213_iff (stdCyclePerm π)).mp h213 _ _ _
      (Fin.lt_def.mpr (by dsimp; have : j.val < k.val := hjk; have := k.isLt; omega))
      (Fin.lt_def.mpr (by dsimp; have : i.val < j.val := hij; have := j.isLt; omega))
      ⟨hjk_val, hki_val⟩

private lemma avoidsPattern_perm213_stdCyclePerm_inv {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsCyclicPerm π) (h312 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm312) :
    (stdCyclePerm π⁻¹).AvoidsPattern PatternPerm.perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]
  intro i j k hij hjk ⟨hji_val, hik_val⟩
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [hi_eq, stdCyclePerm_zero_apply] at hji_val
    have : (stdCyclePerm π⁻¹ j).val < 0 := hji_val; omega
  · have hj0 : j.val ≠ 0 := by have : i.val < j.val := hij; omega
    have hk0 : k.val ≠ 0 := by have : i.val < j.val := hij; have : j.val < k.val := hjk; omega
    rw [stdCyclePerm_inv_apply hπ j, dite_eq_right hj0,
      stdCyclePerm_inv_apply hπ i, dite_eq_right hi0] at hji_val
    rw [stdCyclePerm_inv_apply hπ i, dite_eq_right hi0,
      stdCyclePerm_inv_apply hπ k, dite_eq_right hk0] at hik_val
    exact (Equiv.Perm.avoidsPattern_perm312_iff (stdCyclePerm π)).mp h312 _ _ _
      (Fin.lt_def.mpr (by dsimp; have : j.val < k.val := hjk; have := k.isLt; omega))
      (Fin.lt_def.mpr (by dsimp; have : i.val < j.val := hij; have := j.isLt; omega))
      ⟨hji_val, hik_val⟩

/-- Group inversion `π ↦ π⁻¹` restricts to a bijection between $\mathcal{A}_n(S; 213)$ and
$\mathcal{A}_n(S^{-1}; 312)$. -/
def cyclicAvoidsInvEquiv (n : ℕ) (S : Finset PatternPerm) :
    cyclicAvoidsFinset n S PatternPerm.perm213 ≃
      cyclicAvoidsFinset n (S.image PatternPerm.inv) PatternPerm.perm312 where
  toFun x := ⟨x.1⁻¹, by
    rcases mem_cyclicAvoidsFinset.mp x.2 with ⟨hcyc, havS, h213⟩
    refine mem_cyclicAvoidsFinset.mpr
      ⟨hcyc.inv, ?_, avoidsPattern_perm312_stdCyclePerm_inv hcyc h213⟩
    intro σ' hσ'; rcases Finset.mem_image.mp hσ' with ⟨σ, hσS, rfl⟩
    rw [Equiv.Perm.avoidsPattern_inv_iff, PatternPerm.inv_inv]; exact havS σ hσS⟩
  invFun y := ⟨y.1⁻¹, by
    rcases mem_cyclicAvoidsFinset.mp y.2 with ⟨hcyc, havS, h312⟩
    refine mem_cyclicAvoidsFinset.mpr
      ⟨hcyc.inv, ?_, avoidsPattern_perm213_stdCyclePerm_inv hcyc h312⟩
    intro σ hσS; rw [Equiv.Perm.avoidsPattern_inv_iff]
    exact havS σ.inv (Finset.mem_image_of_mem PatternPerm.inv hσS)⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv y := Subtype.ext (inv_inv y.1)

@[simp] theorem cyclicAvoidsInvEquiv_apply (n : ℕ) (S : Finset PatternPerm)
    (x : cyclicAvoidsFinset n S PatternPerm.perm213) :
    ((cyclicAvoidsInvEquiv n S x : Equiv.Perm (Fin n))) = x.1⁻¹ := rfl

/-- Inverse symmetry of counts: $a_n(S; 213) = a_n(S^{-1}; 312)$ for all `n : ℕ`. -/
theorem cyclicAvoidsCount_perm213_eq_perm312 (n : ℕ) (S : Finset PatternPerm) :
    cyclicAvoidsCount n S PatternPerm.perm213 =
      cyclicAvoidsCount n (S.image PatternPerm.inv) PatternPerm.perm312 := by
  simpa only [cyclicAvoidsCount_def, Fintype.card_coe] using
    Fintype.card_congr (cyclicAvoidsInvEquiv n S)

/-- Singleton-pattern specialization of inverse symmetry: `a_n(σ; 213) = a_n(σ⁻¹; 312)`. -/
theorem cyclicAvoidsCount_singleton_perm213_eq_perm312 (n : ℕ) (σ : PatternPerm) :
    cyclicAvoidsCount n {σ} PatternPerm.perm213 =
      cyclicAvoidsCount n {σ.inv} PatternPerm.perm312 := by
  simpa using cyclicAvoidsCount_perm213_eq_perm312 n {σ}

/-- Two-pattern specialization of inverse symmetry: `a_n(σ₁, σ₂; 213) = a_n(σ₁⁻¹, σ₂⁻¹; 312)`. -/
theorem cyclicAvoidsCount_pair_perm213_eq_perm312 (n : ℕ) (σ₁ σ₂ : PatternPerm) :
    cyclicAvoidsCount n {σ₁, σ₂} PatternPerm.perm213 =
      cyclicAvoidsCount n {σ₁.inv, σ₂.inv} PatternPerm.perm312 := by
  simpa [Finset.image_insert] using cyclicAvoidsCount_perm213_eq_perm312 n {σ₁, σ₂}

end AvoidanceAndSlices

end Papers.arxiv_2505_02045
