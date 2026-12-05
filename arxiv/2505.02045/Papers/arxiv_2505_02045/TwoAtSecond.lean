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

public import Papers.arxiv_2505_02045.Contractions

/-!
# Cycle Contraction at Position 2 (`r = 2`) and Archer et al. Prerequisite

This module proves Corollary `\label{pan2-4}` and Remark `\label{pan2-4-1}` (the `r = 2`
specialization contracting $(1, 2, c_3, \dots, c_n)$ to $(1, c_3 - 1, \dots, c_n - 1)$), together
with the Archer–Borsh–Bridges–Graves–Jeske identity $a_m(132; 213) = m - 1$
(`\cite[Theorem 3.8]{AB}`) cited in Lemma `\label{pan4-2}`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02045.HasTwoAtSecond`, `contractAtTwo`, `expandAtTwo`, `contractAtTwoEquiv`,
  `oneLine_contractAtTwo_iff`, `avoidsPattern_perm213_stdCyclePerm_contractAtTwo_iff`,
  `avoidsPattern_contractAtTwo_iff_of_isEndingWith21`:
  specialization $(1, 2, c_3, \dots, c_n) \mapsto (1, c_3 - 1, \dots, c_n - 1)$ at $r = 2$.
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_perm132_perm213`:
  $a_m(132; 213) = m - 1$ for every $m \ge 2$ (`\cite[Theorem 3.8]{AB}`).

## Source correspondence

- Corollary `\label{pan2-4}`: `contractAtTwoEquiv`, `oneLine_contractAtTwo_iff`.
- Remark `\label{pan2-4-1}`: `avoidsPattern_contractAtTwo_iff_of_isEndingWith21`,
  `avoidsPattern_pair_contractAtTwo_iff`.
- Cited theorem (`\cite[Theorem 3.8]{AB}`): `cyclicAvoidsCount_perm132_perm213`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02045

section TwoAtSecond

/-- Predicate expressing that `π : Equiv.Perm (Fin n)` is cyclic and has value `1` (1-based $2$)
at 0-based position `1` (i.e. `π = (1, 2, c_3, ..., c_n)`). -/
def HasTwoAtSecond {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  IsCyclicPerm π ∧ ∃ hn : 2 ≤ n, (stdCyclePerm π ⟨1, by omega⟩).val = 1

theorem hasTwoAtSecond_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    HasTwoAtSecond π ↔ IsCyclicPerm π ∧ ∃ hn : 2 ≤ n, (stdCyclePerm π ⟨1, by omega⟩).val = 1 :=
  Iff.rfl

/-- Every permutation satisfying `HasTwoAtSecond π` is cyclic. -/
theorem HasTwoAtSecond.isCyclicPerm {n : ℕ} {π : Equiv.Perm (Fin n)} (h : HasTwoAtSecond π) :
    IsCyclicPerm π := h.1

/-- Every permutation satisfying `HasTwoAtSecond π` acts on `Fin n` with `2 ≤ n`. -/
theorem HasTwoAtSecond.two_le {n : ℕ} {π : Equiv.Perm (Fin n)} (h : HasTwoAtSecond π) :
    2 ≤ n := h.2.1

/-- Under `HasTwoAtSecond π`, the second standard-cycle entry (index `1`) equals `1`. -/
theorem HasTwoAtSecond.stdCyclePerm_one_val {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasTwoAtSecond π) : (stdCyclePerm π ⟨1, by have := h.two_le; omega⟩).val = 1 := h.2.2

/-- Under `HasTwoAtSecond π`, every standard-cycle entry after index `1` is at least `2`. -/
theorem HasTwoAtSecond.val_after {n : ℕ} {π : Equiv.Perm (Fin n)} (h : HasTwoAtSecond π)
    {i : Fin n} (hi1 : 1 < i.val) : 2 ≤ (stdCyclePerm π i).val := by
  have h0 : (stdCyclePerm π i).val ≠ 0 := fun hv0 ↦ by
    have heq := (stdCyclePerm π).injective
      (Fin.ext (hv0.trans (congrArg Fin.val (stdCyclePerm_zero_apply i.pos π)).symm))
    have : i.val = 0 := congrArg Fin.val heq; omega
  have h1 : (stdCyclePerm π i).val ≠ 1 := fun hv1 ↦ by
    have heq := (stdCyclePerm π).injective (Fin.ext (hv1.trans h.stdCyclePerm_one_val.symm))
    have : i.val = 1 := congrArg Fin.val heq; omega
  omega

private lemma stdCyclePerm_permOfStdCycle_permOfInj {n : ℕ} (f : Fin n → Fin n)
    (hf : Function.Injective f) (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = ⟨0, hn⟩) (i : Fin n) :
    stdCyclePerm (permOfStdCycle (permOfInj f hf)) i = f i := by
  rw [stdCyclePerm_permOfStdCycle _ (fun hn ↦ by rw [permOfInj_apply]; exact hf0 hn),
    permOfInj_apply]

/-- Contract `(1, 2, c_3, ..., c_n)` into `(1, c_3 - 1, ..., c_n - 1)` on `Fin (n - 1)`. -/
def contractAtTwo {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π) :
    Equiv.Perm (Fin (n - 1)) :=
  have hn2 : 2 ≤ n := hπ.two_le
  let toF : Fin (n - 1) → Fin (n - 1) := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else ⟨(stdCyclePerm π ⟨i.val + 1, by have := i.isLt; omega⟩).val - 1, by
      have ha := hπ.val_after (i := ⟨i.val + 1, by have := i.isLt; omega⟩) (by dsimp; omega)
      have := (stdCyclePerm π ⟨i.val + 1, by have := i.isLt; omega⟩).isLt; omega⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have hv := congrArg Fin.val hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · have hb_ge := hπ.val_after (i := ⟨b.val + 1, by have := b.isLt; omega⟩) (by dsimp; omega)
      dsimp [toF] at hv; rw [dite_eq_left ha0, dite_eq_right hb0] at hv
      dsimp at hv; omega
    · have ha_ge := hπ.val_after (i := ⟨a.val + 1, by have := a.isLt; omega⟩) (by dsimp; omega)
      dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_left hb0] at hv
      dsimp at hv; omega
    · have ha_ge := hπ.val_after (i := ⟨a.val + 1, by have := a.isLt; omega⟩) (by dsimp; omega)
      have hb_ge := hπ.val_after (i := ⟨b.val + 1, by have := b.isLt; omega⟩) (by dsimp; omega)
      dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_right hb0] at hv; dsimp at hv
      have heq_val : (stdCyclePerm π ⟨a.val + 1, by have := a.isLt; omega⟩).val =
          (stdCyclePerm π ⟨b.val + 1, by have := b.isLt; omega⟩).val := by omega
      have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext heq_val))
      dsimp at hinj; exact Fin.ext (by omega)
  permOfStdCycle (permOfInj toF htoF_inj)

@[simp] theorem isCyclicPerm_contractAtTwo {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasTwoAtSecond π) : IsCyclicPerm (contractAtTwo hπ) :=
  isCyclicPerm_permOfStdCycle _

/-- Standard cycle entries of `contractAtTwo hπ` at positive indices `i.val > 0`. -/
theorem val_stdCyclePerm_contractAtTwo_pos {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasTwoAtSecond π) {i : Fin (n - 1)} (hi0 : 0 < i.val) :
    (stdCyclePerm (contractAtTwo hπ) i).val =
      (stdCyclePerm π ⟨i.val + 1, by have := hπ.two_le; have := i.isLt; omega⟩).val - 1 := by
  have hn2 : 2 ≤ n := hπ.two_le
  have hne : i.val ≠ 0 := by omega
  unfold contractAtTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
  exact congrArg Fin.val (dite_eq_right hne)

/-- Expand `π' : Equiv.Perm (Fin (n - 1))` into `(1, 2, c'_2 + 1, ..., c'_{n-1} + 1)` on `Fin n`. -/
def expandAtTwo (n : ℕ) (hn2 : 2 ≤ n) (π' : Equiv.Perm (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  let toF : Fin n → Fin n := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else if hi1 : i.val = 1 then ⟨1, by omega⟩
    else ⟨(stdCyclePerm π' ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1, by
      have := (stdCyclePerm π' ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have hv : (toF a).val = (toF b).val := congrArg Fin.val hab
    have htoF_val : ∀ x : Fin n, x.val ≠ 0 → x.val ≠ 1 →
        (toF x).val = (stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).val + 1 :=
      fun x hx0 hx1 ↦ by
        change (if hi0 : x.val = 0 then (⟨0, by omega⟩ : Fin n)
          else if hi1 : x.val = 1 then ⟨1, by omega⟩
          else ⟨(stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).val + 1, by
            have := (stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).isLt; omega⟩).val = _
        rw [dite_eq_right hx0, dite_eq_right hx1]
    have htoF_zero : ∀ x : Fin n, x.val = 0 → (toF x).val = 0 := fun x hx0 ↦ by
      change (if hi0 : x.val = 0 then (⟨0, by omega⟩ : Fin n)
        else if hi1 : x.val = 1 then ⟨1, by omega⟩
        else ⟨(stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).val + 1, by
          have := (stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).isLt; omega⟩).val = 0
      rw [dite_eq_left hx0]
    have htoF_one : ∀ x : Fin n, x.val = 1 → (toF x).val = 1 := fun x hx1 ↦ by
      have hx0 : x.val ≠ 0 := by omega
      change (if hi0 : x.val = 0 then (⟨0, by omega⟩ : Fin n)
        else if hi1 : x.val = 1 then ⟨1, by omega⟩
        else ⟨(stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).val + 1, by
          have := (stdCyclePerm π' ⟨x.val - 1, by have := x.isLt; omega⟩).isLt; omega⟩).val = 1
      rw [dite_eq_right hx0, dite_eq_left hx1]
    have hge : ∀ u : Fin n, u.val ≠ 0 → u.val ≠ 1 →
        1 ≤ (stdCyclePerm π' ⟨u.val - 1, by have := u.isLt; omega⟩).val := fun u hu0 hu1 ↦ by
      have hne0 : (stdCyclePerm π' ⟨u.val - 1, by have := u.isLt; omega⟩).val ≠ 0 := fun h0 ↦ by
        have heq := (stdCyclePerm π').injective
          (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply (by omega) π')).symm))
        have : u.val - 1 = 0 := congrArg Fin.val heq; omega
      omega
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · rw [htoF_zero a ha0] at hv
      by_cases hb1 : b.val = 1
      · rw [htoF_one b hb1] at hv; omega
      · rw [htoF_val b hb0 hb1] at hv; omega
    · rw [htoF_zero b hb0] at hv
      by_cases ha1 : a.val = 1
      · rw [htoF_one a ha1] at hv; omega
      · rw [htoF_val a ha0 ha1] at hv; omega
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (ha1.trans hb1.symm)
      · have := hge b hb0 hb1
        rw [htoF_one a ha1, htoF_val b hb0 hb1] at hv; omega
      · have := hge a ha0 ha1
        rw [htoF_val a ha0 ha1, htoF_one b hb1] at hv; omega
      · rw [htoF_val a ha0 ha1, htoF_val b hb0 hb1] at hv
        have heq_val : (stdCyclePerm π' ⟨a.val - 1, by have := a.isLt; omega⟩).val =
            (stdCyclePerm π' ⟨b.val - 1, by have := b.isLt; omega⟩).val := by omega
        have hinj := congrArg Fin.val ((stdCyclePerm π').injective (Fin.ext heq_val))
        dsimp at hinj; exact Fin.ext (by omega)
  permOfStdCycle (permOfInj toF htoF_inj)

/-- Expanding any `π'` via `expandAtTwo` satisfies `HasTwoAtSecond`. -/
theorem hasTwoAtSecond_expandAtTwo {n : ℕ} (hn2 : 2 ≤ n) (π' : Equiv.Perm (Fin (n - 1))) :
    HasTwoAtSecond (expandAtTwo n hn2 π') := by
  refine ⟨isCyclicPerm_permOfStdCycle _, hn2, ?_⟩
  unfold expandAtTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
  dsimp only
  rw [dite_eq_right (by decide : (1 : ℕ) ≠ 0), dite_eq_left rfl]

@[simp] theorem val_stdCyclePerm_expandAtTwo_gt_one {n : ℕ} (hn2 : 2 ≤ n)
    (π' : Equiv.Perm (Fin (n - 1))) {i : Fin n} (hi1 : 1 < i.val) :
    (stdCyclePerm (expandAtTwo n hn2 π') i).val =
      (stdCyclePerm π' ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1 := by
  have hne0 : i.val ≠ 0 := by omega
  have hne1 : i.val ≠ 1 := by omega
  unfold expandAtTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
  rw [dite_eq_right hne0, dite_eq_right hne1]

/-- Canonical bijection between cyclic permutations of `Fin n` with `c_2 = 2` (`2 ≤ n`) and
cyclic permutations of `Fin (n - 1)`. -/
def contractAtTwoEquiv (n : ℕ) (hn2 : 2 ≤ n) :
    {π : Equiv.Perm (Fin n) // HasTwoAtSecond π} ≃
      {π' : Equiv.Perm (Fin (n - 1)) // IsCyclicPerm π'} where
  toFun π := ⟨contractAtTwo π.2, isCyclicPerm_contractAtTwo π.2⟩
  invFun π' := ⟨expandAtTwo n hn2 π'.1, hasTwoAtSecond_expandAtTwo hn2 π'.1⟩
  left_inv π := Subtype.ext <| by
    dsimp only
    have hcyc1 := (hasTwoAtSecond_expandAtTwo hn2 (contractAtTwo π.2)).1
    have hcyc2 := π.2.1
    suffices hstd : stdCyclePerm (expandAtTwo n hn2 (contractAtTwo π.2)) = stdCyclePerm π.1 by
      exact (permOfStdCycle_stdCyclePerm hcyc1).symm.trans
        (congrArg permOfStdCycle hstd |>.trans (permOfStdCycle_stdCyclePerm hcyc2))
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq, (hasTwoAtSecond_expandAtTwo hn2 (contractAtTwo π.2)).stdCyclePerm_one_val,
          π.2.stdCyclePerm_one_val]
      · have hi_gt : 1 < i.val := by omega
        rw [val_stdCyclePerm_expandAtTwo_gt_one hn2 _ hi_gt,
          val_stdCyclePerm_contractAtTwo_pos π.2 (by dsimp; omega)]
        have heq_idx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        have hge := π.2.val_after hi_gt
        rw [heq_idx]; omega
  right_inv π' := Subtype.ext <| by
    dsimp only
    have hcyc1 := isCyclicPerm_contractAtTwo (hasTwoAtSecond_expandAtTwo hn2 π'.1)
    suffices hstd : stdCyclePerm (contractAtTwo (hasTwoAtSecond_expandAtTwo hn2 π'.1)) =
        stdCyclePerm π'.1 by
      exact (permOfStdCycle_stdCyclePerm hcyc1).symm.trans
        (congrArg permOfStdCycle hstd |>.trans (permOfStdCycle_stdCyclePerm π'.2))
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
    · have hi_gt : 1 < (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n).val := by dsimp; omega
      have h1 := val_stdCyclePerm_contractAtTwo_pos (hasTwoAtSecond_expandAtTwo hn2 π'.1)
        (Nat.pos_of_ne_zero hi0)
      have h2 := val_stdCyclePerm_expandAtTwo_gt_one hn2 π'.1 hi_gt
      have h3 : (stdCyclePerm π'.1 ⟨(⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n).val - 1,
          by have := i.isLt; omega⟩).val = (stdCyclePerm π'.1 i).val :=
        congrArg (fun x ↦ (stdCyclePerm π'.1 x).val) (Fin.ext (Nat.add_sub_cancel i.val 1))
      omega

@[simp] theorem contractAtTwoEquiv_apply (n : ℕ) (hn2 : 2 ≤ n)
    (π : {π : Equiv.Perm (Fin n) // HasTwoAtSecond π}) :
    ((contractAtTwoEquiv n hn2 π : Equiv.Perm (Fin (n - 1)))) = contractAtTwo π.2 := rfl

@[simp] theorem contractAtTwoEquiv_symm_apply (n : ℕ) (hn2 : 2 ≤ n)
    (π' : {π' : Equiv.Perm (Fin (n - 1)) // IsCyclicPerm π'}) :
    (((contractAtTwoEquiv n hn2).symm π' : Equiv.Perm (Fin n))) = expandAtTwo n hn2 π'.1 := rfl

/-- `stdCyclePerm π` avoids `213` iff `stdCyclePerm (contractAtTwo hπ)` avoids `213`. -/
theorem avoidsPattern_perm213_stdCyclePerm_contractAtTwo_iff {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π) :
    (stdCyclePerm (contractAtTwo hπ)).AvoidsPattern PatternPerm.perm213 ↔
      (stdCyclePerm π).AvoidsPattern PatternPerm.perm213 := by
  have hn2 := hπ.two_le
  rw [Equiv.Perm.avoidsPattern_perm213_iff, Equiv.Perm.avoidsPattern_perm213_iff]
  constructor
  · intro h a b c hab hbc ⟨hba, hac⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, a.pos⟩ := Fin.ext ha0
      rw [ha_eq, stdCyclePerm_zero_apply] at hba
      have : (stdCyclePerm π b).val < 0 := hba; omega
    · by_cases ha1 : a.val = 1
      · have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
        have hba_val : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba
        rw [ha_eq, hπ.stdCyclePerm_one_val] at hba_val
        have hb_ge := hπ.val_after (i := b) (by have : a.val < b.val := hab; omega)
        omega
      · have ha_gt : 1 < a.val := by omega
        have hb_gt : 1 < b.val := by have : a.val < b.val := hab; omega
        have hc_gt : 1 < c.val := by have : b.val < c.val := hbc; omega
        refine h ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨b.val - 1, by have := b.isLt; omega⟩
          ⟨c.val - 1, by have := c.isLt; omega⟩
          (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
          (Fin.lt_def.mpr (by dsimp; have : b.val < c.val := hbc; omega)) ⟨?_, ?_⟩
        · rw [Fin.lt_def, val_stdCyclePerm_contractAtTwo_pos hπ (by dsimp; omega),
            val_stdCyclePerm_contractAtTwo_pos hπ (by dsimp; omega)]
          have ha_eq : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin n) = a :=
            Fin.ext (by dsimp; omega)
          have hb_eq : (⟨b.val - 1 + 1, by have := b.isLt; omega⟩ : Fin n) = b :=
            Fin.ext (by dsimp; omega)
          rw [ha_eq, hb_eq]
          have := hπ.val_after ha_gt; have := hπ.val_after hb_gt
          have : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba; omega
        · rw [Fin.lt_def, val_stdCyclePerm_contractAtTwo_pos hπ (by dsimp; omega),
            val_stdCyclePerm_contractAtTwo_pos hπ (by dsimp; omega)]
          have ha_eq : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin n) = a :=
            Fin.ext (by dsimp; omega)
          have hc_eq : (⟨c.val - 1 + 1, by have := c.isLt; omega⟩ : Fin n) = c :=
            Fin.ext (by dsimp; omega)
          rw [ha_eq, hc_eq]
          have := hπ.val_after ha_gt; have := hπ.val_after hc_gt
          have : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac; omega
  · intro h a b c hab hbc ⟨hba, hac⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, a.pos⟩ := Fin.ext ha0
      rw [ha_eq, stdCyclePerm_zero_apply] at hba
      have : (stdCyclePerm (contractAtTwo hπ) b).val < 0 := hba; omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have hb_pos : 0 < b.val := by have : a.val < b.val := hab; omega
      have hc_pos : 0 < c.val := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
      rw [Fin.lt_def, val_stdCyclePerm_contractAtTwo_pos hπ hb_pos,
        val_stdCyclePerm_contractAtTwo_pos hπ ha_pos] at hba
      rw [Fin.lt_def, val_stdCyclePerm_contractAtTwo_pos hπ ha_pos,
        val_stdCyclePerm_contractAtTwo_pos hπ hc_pos] at hac
      refine h ⟨a.val + 1, by have := a.isLt; omega⟩ ⟨b.val + 1, by have := b.isLt; omega⟩
        ⟨c.val + 1, by have := c.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
        (Fin.lt_def.mpr (by dsimp; have : b.val < c.val := hbc; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Explicit one-line entries when `HasTwoAtSecond π`: `(π 0).val = 1`,
`(π (stdCyclePerm π ⟨n - 1, _⟩)).val = 0`, and `contractAtTwo hπ` matches `(π (u + 1)).val - 1`
(with `0` at `c_n - 1`). -/
theorem oneLine_of_hasTwoAtSecond {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasTwoAtSecond π) :
    let π' := contractAtTwo hπ
    (π ⟨0, by have := hπ.two_le; omega⟩).val = 1 ∧
    (π (stdCyclePerm π ⟨n - 1, by have := hπ.two_le; omega⟩)).val = 0 ∧
    (∀ (u : ℕ) (hu : u < n - 1),
      (π' ⟨u, hu⟩).val =
        if u + 1 = (stdCyclePerm π ⟨n - 1, by have := hπ.two_le; omega⟩).val then 0
        else (π ⟨u + 1, by omega⟩).val - 1) := by
  intro π'
  have hn2 : 2 ≤ n := hπ.two_le
  have hcyc : IsCyclicPerm π := hπ.1
  have hcyc' : IsCyclicPerm π' := isCyclicPerm_contractAtTwo hπ
  have h0_val : (π ⟨0, by omega⟩).val = 1 := by
    rw [← stdCyclePerm_one_apply hcyc (by omega), hπ.stdCyclePerm_one_val]
  have hcn_val : (π (stdCyclePerm π ⟨n - 1, by omega⟩)).val = 0 := by
    rw [apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega), stdCyclePerm_zero_apply]
  refine ⟨h0_val, hcn_val, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hu0 : u = 0 := by omega
    subst hu0
    have hc1 : (stdCyclePerm π ⟨2 - 1, by omega⟩).val = 1 := hπ.stdCyclePerm_one_val
    rw [ite_eq_left (by omega)]
    have hlt : (π' ⟨0, hu⟩).val < 1 := (π' ⟨0, hu⟩).isLt
    omega
  · by_cases hu0 : u = 0
    · subst hu0
      have hcn_gt1 : 1 < (stdCyclePerm π ⟨n - 1, by omega⟩).val :=
        hπ.val_after (i := ⟨n - 1, by omega⟩) (by dsimp; omega)
      have hne : 0 + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val := by omega
      rw [ite_eq_right hne, ← stdCyclePerm_one_apply hcyc' (by omega),
        val_stdCyclePerm_contractAtTwo_pos hπ (by dsimp; omega)]
      have hidx : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
      have h1 : stdCyclePerm π ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hπ.stdCyclePerm_one_val
      have hπ1 : π ⟨1, by omega⟩ = stdCyclePerm π ⟨2, by omega⟩ := by
        rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
      rw [hidx, ← hπ1]
    · obtain ⟨k, hk⟩ := (stdCyclePerm π').surjective ⟨u, hu⟩
      have hk_ne0 : k.val ≠ 0 := fun hk0 ↦ by
        have hk_eq : k = ⟨0, k.pos⟩ := Fin.ext hk0
        rw [hk_eq, stdCyclePerm_zero_apply] at hk
        have : 0 = u := congrArg Fin.val hk; omega
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk_ne0
      have hku_val : (stdCyclePerm π ⟨k.val + 1, by have := k.isLt; omega⟩).val = u + 1 := by
        have h1 := val_stdCyclePerm_contractAtTwo_pos hπ hk_pos
        have h2 : (stdCyclePerm π' k).val = u := congrArg Fin.val hk
        have hge := hπ.val_after (i := ⟨k.val + 1, by have := k.isLt; omega⟩) (by dsimp; omega)
        dsimp [π'] at h1 h2; omega
      have hku : stdCyclePerm π ⟨k.val + 1, by have := k.isLt; omega⟩ = ⟨u + 1, by omega⟩ :=
        Fin.ext hku_val
      rw [← hk, apply_stdCyclePerm hcyc']
      by_cases hklast : k.val = n - 2
      · have hk_eq_last : (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hum_eq : u + 1 = (stdCyclePerm π ⟨n - 1, by omega⟩).val := by
          rw [← hk_eq_last, hku_val]
        rw [ite_eq_left hum_eq, finRotate_of_val_last (by have := k.isLt; omega),
          stdCyclePerm_zero_apply]
      · have hum_ne : u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val := fun heq ↦ by
          have hinj := (stdCyclePerm π).injective (Fin.ext (hku_val.trans heq))
          have : k.val + 1 = n - 1 := congrArg Fin.val hinj
          have := k.isLt; omega
        rw [ite_eq_right hum_ne, finRotate_of_val_lt (by have := k.isLt; omega),
          val_stdCyclePerm_contractAtTwo_pos hπ (by dsimp; omega),
          ← hku, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]

/-- Full one-line equivalence characterizing cyclic permutations with `2` at the second cycle
position (`HasTwoAtSecond π`). -/
theorem oneLine_contractAtTwo_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasTwoAtSecond π) (ω : Equiv.Perm (Fin n)) :
    let π' := contractAtTwo hπ
    (ω = π) ↔
      ((ω ⟨0, by have := hπ.two_le; omega⟩).val = 1 ∧
       (ω (stdCyclePerm π ⟨n - 1, by have := hπ.two_le; omega⟩)).val = 0 ∧
       (∀ (u : ℕ) (hu : u < n - 1),
         (π' ⟨u, hu⟩).val =
           if u + 1 = (stdCyclePerm π ⟨n - 1, by have := hπ.two_le; omega⟩).val then 0
           else (ω ⟨u + 1, by omega⟩).val - 1)) := by
  intro π'
  have hn2 : 2 ≤ n := hπ.two_le
  have hfwd := oneLine_of_hasTwoAtSecond hπ
  refine ⟨fun h ↦ by subst h; exact hfwd, ?_⟩
  dsimp only at hfwd
  rintro ⟨hω0, hω_cn, hω_u⟩
  rcases hfwd with ⟨hπ0, hπ_cn, hπ_u⟩
  have htaken_of : ∀ (τp : Equiv.Perm (Fin n)),
      (τp ⟨0, by omega⟩).val = 1 →
      (τp (stdCyclePerm π ⟨n - 1, by omega⟩)).val = 0 →
      ∀ (u : ℕ) (hu : u < n - 1), u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val →
        2 ≤ (τp ⟨u + 1, by omega⟩).val := fun τp h0 hcn u hu hne ↦ by
    have hne0 : (τp ⟨u + 1, by omega⟩).val ≠ 0 := fun hv0 ↦
      hne (congrArg Fin.val (τp.injective (Fin.ext (hv0.trans hcn.symm))))
    have hne1 : (τp ⟨u + 1, by omega⟩).val ≠ 1 := fun hv1 ↦ by
      have : u + 1 = 0 := congrArg Fin.val (τp.injective (Fin.ext (hv1.trans h0.symm))); omega
    omega
  ext x
  by_cases hx0 : x.val = 0
  · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx_eq, hω0, hπ0]
  · by_cases hxcn : x.val = (stdCyclePerm π ⟨n - 1, by omega⟩).val
    · have hx_eq : x = stdCyclePerm π ⟨n - 1, by omega⟩ := Fin.ext hxcn
      rw [hx_eq, hω_cn, hπ_cn]
    · let u := x.val - 1
      have hu : u < n - 1 := by dsimp [u]; have := x.isLt; omega
      have hne : u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val := by dsimp [u]; omega
      have hge1 := htaken_of ω hω0 hω_cn u hu hne
      have hge2 := htaken_of π hπ0 hπ_cn u hu hne
      have huω := hω_u u hu; have huπ := hπ_u u hu
      rw [ite_eq_right hne] at huω huπ
      have hxu : (⟨u + 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp [u]; omega)
      rw [hxu] at huω huπ hge1 hge2
      dsimp [π'] at huω huπ; omega

/-- For any pattern `σ` with `IsEndingWith21 σ`,
`(contractAtTwo hπ).AvoidsPattern σ ↔ π.AvoidsPattern σ`. -/
theorem avoidsPattern_contractAtTwo_iff_of_isEndingWith21 {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π) {σ : PatternPerm} (hσ : IsEndingWith21 σ) :
    (contractAtTwo hπ).AvoidsPattern σ ↔ π.AvoidsPattern σ := by
  rcases eq_or_lt_of_le hπ.two_le with rfl | hn3
  · have hav : ∀ {k : ℕ} (_ : k < σ.size) (ω : Equiv.Perm (Fin k)), ω.AvoidsPattern σ :=
      fun hk ω ↦ by
        rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
        rintro ⟨e, _⟩
        have hle := Fintype.card_le_of_injective e e.injective
        simp only [Fintype.card_fin] at hle; omega
    have h4 : 4 ≤ σ.size := hσ.four_le_size
    exact ⟨fun _ ↦ hav (by omega) _, fun _ ↦ hav (by omega) _⟩
  · let π' := contractAtTwo hπ
    rcases oneLine_of_hasTwoAtSecond hπ with ⟨h0, hcn, hu⟩
    let cj := (stdCyclePerm π ⟨n - 1, by omega⟩).val
    have hcj_pos : 0 < cj := by
      have := hπ.val_after (i := ⟨n - 1, by omega⟩) (by dsimp; omega); dsimp [cj]; omega
    have hcj_lt : cj < n := (stdCyclePerm π ⟨n - 1, by omega⟩).isLt
    have hrel : ∀ u : Fin (n - 1),
        (π ⟨u.val + 1, by have := u.isLt; omega⟩).val =
          if (π' u).val = 0 then 0 else (π' u).val + 1 := fun u ↦ by
      have hu_eq := hu u.val u.isLt
      have hu_cast : (⟨u.val, u.isLt⟩ : Fin (n - 1)) = u := rfl
      rw [hu_cast] at hu_eq
      by_cases heq_cj : u.val + 1 = cj
      · rw [ite_eq_left heq_cj] at hu_eq
        have hpt : (⟨u.val + 1, by have := u.isLt; omega⟩ : Fin n) =
            stdCyclePerm π ⟨n - 1, by omega⟩ := Fin.ext heq_cj
        rw [ite_eq_left hu_eq, hpt, hcn]
      · rw [ite_eq_right heq_cj] at hu_eq
        have hne0 : (π ⟨u.val + 1, by have := u.isLt; omega⟩).val ≠ 0 := fun hv0 ↦ by
          have heq := congrArg Fin.val (π.injective (Fin.ext (hv0.trans hcn.symm)))
          exact heq_cj (by dsimp [cj]; exact heq)
        have hne1 : (π ⟨u.val + 1, by have := u.isLt; omega⟩).val ≠ 1 := fun hv1 ↦ by
          have : u.val + 1 = 0 := congrArg Fin.val (π.injective (Fin.ext (hv1.trans h0.symm)))
          omega
        have hpi_ge : 2 ≤ (π ⟨u.val + 1, by have := u.isLt; omega⟩).val := by omega
        have hu_eq' : (π' u).val = (π ⟨u.val + 1, by have := u.isLt; omega⟩).val - 1 := hu_eq
        have hne0' : (π' u).val ≠ 0 := by omega
        rw [ite_eq_right hne0']; omega
    let embPos : Fin (n - 1) ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun u ↦ ⟨u.val + 1, by have := u.isLt; omega⟩)
      (fun a b hab ↦ Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
    have hiso_emb : IsOrderIsomorphic (fun u ↦ π (embPos u)) π' := fun a b ↦ by
      change π ⟨a.val + 1, by have := a.isLt; omega⟩ < π ⟨b.val + 1, by have := b.isLt; omega⟩ ↔
        π' a < π' b
      rw [Fin.lt_def, Fin.lt_def, hrel a, hrel b]
      by_cases ha0 : (π' a).val = 0 <;> by_cases hb0 : (π' b).val = 0
      · rw [ite_eq_left ha0, ite_eq_left hb0]; omega
      · rw [ite_eq_left ha0, ite_eq_right hb0]; omega
      · rw [ite_eq_right ha0, ite_eq_left hb0]; omega
      · rw [ite_eq_right ha0, ite_eq_right hb0]; omega
    rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, not_iff_not,
      Equiv.Perm.containsPattern_iff_exists_orderEmbedding,
      Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨e.trans embPos, fun s t ↦ (hiso_emb (e s) (e t)).trans (he s t)⟩, ?_⟩
    rintro ⟨e, he⟩
    have h4 : 4 ≤ σ.size := hσ.four_le_size
    let k2 : Fin σ.size := ⟨σ.size - 2, by omega⟩
    let k1 : Fin σ.size := ⟨σ.size - 1, by omega⟩
    have hk21 : k2 < k1 := Fin.lt_def.mpr (by dsimp [k2, k1]; omega)
    have hval_k1_lt_k2 : π (e k1) < π (e k2) := (he k1 k2).mpr hσ.last_lt_penult
    have hval_k2_lt : ∀ s : Fin σ.size, s.val < σ.size - 2 → π (e k2) < π (e s) :=
      fun s hs ↦ (he k2 s).mpr (hσ.lt_of_lt_sub_two hs)
    have hno_zero : ∀ s : Fin σ.size, (e s).val ≠ 0 := fun s hs0 ↦ by
      have hes0 : e s = ⟨0, by omega⟩ := Fin.ext hs0
      have hv0 : (π (e s)).val = 1 := by rw [hes0, h0]
      by_cases hs_lt : s.val < σ.size - 2
      · have hlt1 : (π (e k2)).val < (π (e s)).val := hval_k2_lt s hs_lt
        have hlt2 : (π (e k1)).val < (π (e k2)).val := hval_k1_lt_k2
        omega
      · have hs0_eq : (⟨0, by omega⟩ : Fin σ.size) < s :=
          Fin.lt_def.mpr (by dsimp; omega)
        have : (e ⟨0, by omega⟩).val < (e s).val := e.strictMono hs0_eq
        omega
    let e' : Fin σ.size → Fin (n - 1) := fun s ↦ ⟨(e s).val - 1, by have := (e s).isLt; omega⟩
    have he'_comp : ∀ s : Fin σ.size, embPos (e' s) = e s := fun s ↦ by
      have := hno_zero s
      exact Fin.ext (by change (e s).val - 1 + 1 = (e s).val; omega)
    have he'_sm : StrictMono e' := fun a b hab ↦ by
      have ha := hno_zero a; have hb := hno_zero b
      have hab' : (e a).val < (e b).val := e.strictMono hab
      exact Fin.lt_def.mpr (by dsimp [e']; omega)
    refine ⟨OrderEmbedding.ofStrictMono e' he'_sm, fun a b ↦ ?_⟩
    refine (hiso_emb (e' a) (e' b)).symm.trans ?_
    change π (embPos (e' a)) < π (embPos (e' b)) ↔ σ.perm a < σ.perm b
    rw [he'_comp a, he'_comp b]; exact he a b

/-- Contraction-at-two avoidance equivalence for `{τ, perm4321}` when `IsEndingWith21 τ`. -/
theorem avoidsPattern_pair_contractAtTwo_iff {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π)
    {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    ((contractAtTwo hπ).AvoidsPattern τ ∧ (contractAtTwo hπ).AvoidsPattern perm4321) ↔
      (π.AvoidsPattern τ ∧ π.AvoidsPattern perm4321) :=
  and_congr (avoidsPattern_contractAtTwo_iff_of_isEndingWith21 hπ hτ)
    (avoidsPattern_contractAtTwo_iff_of_isEndingWith21 hπ isEndingWith21_perm4321)

end TwoAtSecond

section ArcherBorshBridgesGravesJeske

private def canon132_213Fun (m r : ℕ) (hr2 : 2 ≤ r) (hrm : r ≤ m) (i : Fin m) : Fin m :=
  if hi0 : i.val = 0 then ⟨0, by omega⟩
  else if i.val < r - 1 then ⟨m - i.val, by have := Nat.pos_of_ne_zero hi0; omega⟩
  else if i.val = r - 1 then ⟨1, by omega⟩
  else ⟨i.val - (r - 2), by have := i.isLt; omega⟩

private lemma canon132_213Fun_inj (m r : ℕ) (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    Function.Injective (canon132_213Fun m r hr2 hrm) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · exact Fin.ext (ha0.trans hb0.symm)
  · dsimp [canon132_213Fun] at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  · dsimp [canon132_213Fun] at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  · dsimp [canon132_213Fun] at hv
    split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)

private def canon132_213Perm (m r : ℕ) (hr2 : 2 ≤ r) (hrm : r ≤ m) : Equiv.Perm (Fin m) :=
  permOfStdCycle (permOfInj (canon132_213Fun m r hr2 hrm)
    (canon132_213Fun_inj m r hr2 hrm))

private lemma val_stdCyclePerm_canon132_213Perm (m r : ℕ) (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (i : Fin m) :
    (stdCyclePerm (canon132_213Perm m r hr2 hrm) i).val =
      if i.val = 0 then 0
      else if i.val < r - 1 then m - i.val
      else if i.val = r - 1 then 1
      else i.val - (r - 2) := by
  unfold canon132_213Perm
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _
    (fun _ ↦ by simp [canon132_213Fun])]
  dsimp [canon132_213Fun]
  split_ifs <;> rfl

private lemma canon132_213Perm_apply_eq {m r : ℕ} (hm3 : 3 ≤ m) (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    let π := canon132_213Perm m r hr2 hrm
    (r = 2 → (∀ x : Fin m, x.val < m - 1 → (π x).val = x.val + 1) ∧
      (π ⟨m - 1, by omega⟩).val = 0) ∧
    (∀ (_hr2_gt : 2 < r), (π ⟨0, by omega⟩).val = m - 1 ∧
      (∀ (x : ℕ) (_ : 1 ≤ x) (_ : x < m - r + 1), (π ⟨x, by omega⟩).val = x + 1) ∧
      (π ⟨m - r + 1, by omega⟩).val = 0 ∧
      (π ⟨m - r + 2, by omega⟩).val = 1 ∧
      (∀ (x : ℕ) (_ : m - r + 3 ≤ x) (_ : x < m), (π ⟨x, by omega⟩).val = x - 1)) := by
  intro π
  have hcyc : IsCyclicPerm π := isCyclicPerm_permOfStdCycle _
  have hc : ∀ i : Fin m, (stdCyclePerm π i).val =
      if i.val = 0 then 0
      else if i.val < r - 1 then m - i.val
      else if i.val = r - 1 then 1
      else i.val - (r - 2) := val_stdCyclePerm_canon132_213Perm m r hr2 hrm
  constructor
  · intro hr2_eq
    subst hr2_eq
    have hstep : ∀ i : Fin m, stdCyclePerm π i = i := fun i ↦ Fin.ext (by
      rw [hc i]; split_ifs <;> omega)
    have hfin : π = finRotate m := by
      ext x
      have h1 : (π x).val = (finRotate m x).val := by
        have hx : stdCyclePerm π x = x := hstep x
        have hstep_π := apply_stdCyclePerm hcyc x
        rw [hx] at hstep_π
        rw [hstep_π, hstep]
      exact h1
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [hfin, finRotate_of_val_lt (by omega)]
    · rw [hfin, finRotate_of_val_last (by dsimp; omega)]
  · intro hr2_gt
    have hc_val : ∀ k (hk : k < m), stdCyclePerm π ⟨k, hk⟩ =
        ⟨if k = 0 then 0 else if k < r - 1 then m - k else if k = r - 1 then 1 else k - (r - 2),
          by split_ifs <;> omega⟩ := fun k hk ↦ Fin.ext (by rw [hc ⟨k, hk⟩])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 : stdCyclePerm π ⟨0, by omega⟩ = ⟨0, by omega⟩ := stdCyclePerm_zero_apply _ π
      have h1 : stdCyclePerm π ⟨1, by omega⟩ = ⟨m - 1, by omega⟩ := by
        apply Fin.ext
        rw [hc ⟨1, by omega⟩]
        change (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) < r - 1 then m - 1
          else if (1 : ℕ) = r - 1 then 1 else 1 - (r - 2)) = m - 1
        rw [ite_eq_right Nat.one_ne_zero, ite_eq_left (by omega : (1 : ℕ) < r - 1)]
      have hlt0 : (⟨0, by omega⟩ : Fin m).val + 1 < m := by change 0 + 1 < m; omega
      rw [← h0, apply_stdCyclePerm hcyc, finRotate_of_val_lt hlt0, h1]
    · intro x hx1 hxm
      let k := r - 2 + x
      have hk_lt : k < m := by dsimp [k]; omega
      have h1 : stdCyclePerm π ⟨k, hk_lt⟩ = ⟨x, by omega⟩ := by
        rw [hc_val k hk_lt]; ext
        change (if k = 0 then 0 else if k < r - 1 then m - k else if k = r - 1 then 1
          else k - (r - 2)) = x
        split_ifs <;> dsimp [k] at * <;> omega
      have h2 : stdCyclePerm π ⟨k + 1, by omega⟩ = ⟨x + 1, by omega⟩ := by
        rw [hc_val (k + 1) (by omega)]; ext
        change (if k + 1 = 0 then 0 else if k + 1 < r - 1 then m - (k + 1)
          else if k + 1 = r - 1 then 1 else k + 1 - (r - 2)) = x + 1
        split_ifs <;> dsimp [k] at * <;> omega
      rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega), h2]
    · rcases eq_or_lt_of_le hrm with hrm_eq | hrm_lt
      · have h1 : stdCyclePerm π ⟨m - 1, by omega⟩ = ⟨1, by omega⟩ := by
          rw [hc_val (m - 1) (by omega)]; ext
          change (if m - 1 = 0 then 0 else if m - 1 < r - 1 then m - (m - 1)
            else if m - 1 = r - 1 then 1 else m - 1 - (r - 2)) = 1
          split_ifs <;> omega
        have hmr_eq : (⟨m - r + 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hmr_eq, ← h1, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
          stdCyclePerm_zero_apply]
      · have h1 : stdCyclePerm π ⟨m - 1, by omega⟩ = ⟨m - r + 1, by omega⟩ := by
          rw [hc_val (m - 1) (by omega)]; ext
          change (if m - 1 = 0 then 0 else if m - 1 < r - 1 then m - (m - 1)
            else if m - 1 = r - 1 then 1 else m - 1 - (r - 2)) = m - r + 1
          split_ifs <;> omega
        rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
          stdCyclePerm_zero_apply]
    · have h1 : stdCyclePerm π ⟨r - 2, by omega⟩ = ⟨m - r + 2, by omega⟩ := by
        rw [hc_val (r - 2) (by omega)]; ext
        change (if r - 2 = 0 then 0 else if r - 2 < r - 1 then m - (r - 2)
          else if r - 2 = r - 1 then 1 else r - 2 - (r - 2)) = m - r + 2
        split_ifs <;> omega
      have h2 : stdCyclePerm π ⟨r - 1, by omega⟩ = ⟨1, by omega⟩ := by
        rw [hc_val (r - 1) (by omega)]; ext
        change (if r - 1 = 0 then 0 else if r - 1 < r - 1 then m - (r - 1)
          else if r - 1 = r - 1 then 1 else r - 1 - (r - 2)) = 1
        split_ifs <;> omega
      rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
      have heq_idx : (⟨r - 2 + 1, by omega⟩ : Fin m) = ⟨r - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq_idx, h2]
    · intro x hx1 hx2
      let k := m - x
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hk2 : k < r - 2 := by dsimp [k]; omega
      have h1 : stdCyclePerm π ⟨k, by omega⟩ = ⟨x, by omega⟩ := by
        rw [hc_val k (by omega)]; ext
        change (if k = 0 then 0 else if k < r - 1 then m - k else if k = r - 1 then 1
          else k - (r - 2)) = x
        split_ifs <;> dsimp [k] at * <;> omega
      have h2 : stdCyclePerm π ⟨k + 1, by omega⟩ = ⟨x - 1, by omega⟩ := by
        rw [hc_val (k + 1) (by omega)]; ext
        change (if k + 1 = 0 then 0 else if k + 1 < r - 1 then m - (k + 1)
          else if k + 1 = r - 1 then 1 else k + 1 - (r - 2)) = x - 1
        split_ifs <;> dsimp [k] at * <;> omega
      rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega), h2]

private lemma mem_cyclicAvoidsSlice_canon132_213Perm {m r : ℕ} (hm3 : 3 ≤ m)
    (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    canon132_213Perm m r hr2 hrm ∈
      cyclicAvoidsSlice m {PatternPerm.perm132} PatternPerm.perm213 r := by
  let π := canon132_213Perm m r hr2 hrm
  have hcyc : IsCyclicPerm π := isCyclicPerm_permOfStdCycle _
  have hstd : ∀ i : Fin m, (stdCyclePerm π i).val =
      if i.val = 0 then 0
      else if i.val < r - 1 then m - i.val
      else if i.val = r - 1 then 1
      else i.val - (r - 2) := val_stdCyclePerm_canon132_213Perm m r hr2 hrm
  have h213 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm213 := by
    rw [Equiv.Perm.avoidsPattern_perm213_iff]
    intro a b c hab hbc ⟨hba, hac⟩
    have ha' : a.val < b.val := hab
    have hb' : b.val < c.val := hbc
    have h1 : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba
    have h2 : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac
    have ha_eq := hstd a
    have hb_eq := hstd b
    have hc_eq := hstd c
    rw [hb_eq, ha_eq] at h1
    rw [ha_eq, hc_eq] at h2
    split_ifs at h1 h2 <;> omega
  have h132 : π.AvoidsPattern PatternPerm.perm132 := by
    rw [Equiv.Perm.avoidsPattern_perm132_iff]
    intro i j k hij hjk ⟨hik, hkj⟩
    have hi' : i.val < j.val := hij
    have hj' : j.val < k.val := hjk
    have h1 : (π i).val < (π k).val := hik
    have h2 : (π k).val < (π j).val := hkj
    rcases eq_or_lt_of_le hr2 with rfl | hr2_gt
    · have hval := (canon132_213Perm_apply_eq hm3 le_rfl hrm).1 rfl
      by_cases hk_last : k.val = m - 1
      · have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hk_last
        rw [hk_eq, hval.2] at h1; omega
      · have hj_lt : j.val < m - 1 := by have := k.isLt; omega
        have hk_lt : k.val < m - 1 := by have := k.isLt; omega
        rw [hval.1 j hj_lt, hval.1 k hk_lt] at h2; omega
    · have hval := (canon132_213Perm_apply_eq hm3 hr2 hrm).2 hr2_gt
      have hi_ne0 : i.val ≠ 0 := fun hi0 ↦ by
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1' : (canon132_213Perm m r hr2 hrm i).val < (canon132_213Perm m r hr2 hrm k).val := h1
        have hv0 := hval.1
        rw [hi_eq, hv0] at h1'
        have hlt_m := (canon132_213Perm m r hr2 hrm k).isLt
        omega
      have hk_ne_last : k.val ≠ m - r + 1 := fun hk0 ↦ by
        have hk_eq : k = ⟨m - r + 1, by omega⟩ := Fin.ext hk0
        have h1' : (canon132_213Perm m r hr2 hrm i).val < (canon132_213Perm m r hr2 hrm k).val := h1
        have hvk := hval.2.2.1
        rw [hk_eq, hvk] at h1'; omega
      rcases lt_or_ge j.val (m - r + 1) with hj_lt | hj_ge
      · have hj_val : (π j).val = j.val + 1 := by
          have hjeq : j = ⟨j.val, j.isLt⟩ := rfl
          change (canon132_213Perm m r hr2 hrm j).val = j.val + 1
          rw [hjeq, hval.2.1 j.val (by omega) hj_lt]
        rcases lt_or_ge k.val (m - r + 1) with hkl | hkg
        · have hk_val : (π k).val = k.val + 1 := by
            have hkeq : k = ⟨k.val, k.isLt⟩ := rfl
            change (canon132_213Perm m r hr2 hrm k).val = k.val + 1
            rw [hkeq, hval.2.1 k.val (by omega) hkl]
          omega
        · have hk_gt : m - r + 1 < k.val := by omega
          rcases eq_or_lt_of_le (show m - r + 2 ≤ k.val by omega) with hk2 | hk3
          · have hk_eq : k = ⟨m - r + 2, by omega⟩ := Fin.ext hk2.symm
            have hvk : (π k).val = 1 := by
              rw [hk_eq]; exact hval.2.2.2.1
            have hi_lt : i.val < m - r + 1 := by omega
            have hi_val : (π i).val = i.val + 1 := by
              have hieq : i = ⟨i.val, i.isLt⟩ := rfl
              change (canon132_213Perm m r hr2 hrm i).val = i.val + 1
              rw [hieq, hval.2.1 i.val (by omega) hi_lt]
            omega
          · have hk_val : (π k).val = k.val - 1 := by
              have hkeq : k = ⟨k.val, k.isLt⟩ := rfl
              change (canon132_213Perm m r hr2 hrm k).val = k.val - 1
              rw [hkeq, hval.2.2.2.2 k.val (by omega) k.isLt]
            omega
      · have hjk' : j.val < k.val := hjk
        have hk_gt : m - r + 2 ≤ k.val := by omega
        rcases eq_or_lt_of_le hk_gt with hk2 | hk3
        · have hj_val_eq : j.val = m - r + 1 := by omega
          have hj_eq : j = ⟨m - r + 1, by omega⟩ := Fin.ext hj_val_eq
          have hvj : (π j).val = 0 := by
            rw [hj_eq]; exact hval.2.2.1
          change (π k).val < (π j).val at h2
          rw [hvj] at h2
          exact (Nat.not_lt_zero _ h2).elim
        · have hk_val : (π k).val = k.val - 1 := by
            have hkeq : k = ⟨k.val, k.isLt⟩ := rfl
            change (canon132_213Perm m r hr2 hrm k).val = k.val - 1
            rw [hkeq, hval.2.2.2.2 k.val (by omega) k.isLt]
          rcases eq_or_lt_of_le hj_ge with hj1 | hj1_gt
          · have hj_eq : j = ⟨m - r + 1, by omega⟩ := Fin.ext hj1.symm
            have hvj : (π j).val = 0 := by
              rw [hj_eq]; exact hval.2.2.1
            omega
          · rcases eq_or_lt_of_le (show m - r + 2 ≤ j.val by omega) with hj2 | hj3
            · have hj_eq : j = ⟨m - r + 2, by omega⟩ := Fin.ext hj2.symm
              have hvj : (π j).val = 1 := by
                rw [hj_eq]; exact hval.2.2.2.1
              omega
            · have hj_val : (π j).val = j.val - 1 := by
                have hjeq : j = ⟨j.val, j.isLt⟩ := rfl
                change (canon132_213Perm m r hr2 hrm j).val = j.val - 1
                rw [hjeq, hval.2.2.2.2 j.val (by omega) j.isLt]
              omega
  refine (mem_cyclicAvoidsSlice_of_bounds hr2 hrm).mpr ⟨mem_cyclicAvoidsFinset.mpr ?_, ?_⟩
  · refine ⟨hcyc, fun σ hσ ↦ ?_, h213⟩
    rw [Finset.mem_singleton.mp hσ]; exact h132
  · rw [hstd ⟨r - 1, by omega⟩]; simp [show ¬ r - 1 = 0 by omega]

private lemma eq_canon132_213Perm_of_mem_slice {m r : ℕ} (hm3 : 3 ≤ m)
    (hr2 : 2 ≤ r) (hrm : r ≤ m) {π : Equiv.Perm (Fin m)}
    (hπ : π ∈ cyclicAvoidsSlice m {PatternPerm.perm132} PatternPerm.perm213 r) :
    π = canon132_213Perm m r hr2 hrm := by
  have hmem := (mem_cyclicAvoidsSlice_of_bounds hr2 hrm).mp hπ
  have hfin := mem_cyclicAvoidsFinset.mp hmem.1
  have hcyc : IsCyclicPerm π := hfin.1
  have h132 : π.AvoidsPattern PatternPerm.perm132 := hfin.2.1 _ (Finset.mem_singleton_self _)
  have h213 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm213 := hfin.2.2
  have hrval : (stdCyclePerm π ⟨r - 1, by omega⟩).val = 1 := hmem.2
  have hcyc_canon : IsCyclicPerm (canon132_213Perm m r hr2 hrm) := isCyclicPerm_permOfStdCycle _
  suffices hstd : stdCyclePerm π = stdCyclePerm (canon132_213Perm m r hr2 hrm) from
    (permOfStdCycle_stdCyclePerm hcyc).symm.trans
      ((congrArg permOfStdCycle hstd).trans (permOfStdCycle_stdCyclePerm hcyc_canon))
  have hlast_max : ∀ q : Fin m, r - 1 < q.val →
      (stdCyclePerm π q).val ≤ (stdCyclePerm π ⟨m - 1, by omega⟩).val := by
    intro q hqr
    by_contra hgt
    let cm := stdCyclePerm π ⟨m - 1, by omega⟩
    have hcm_eq : π cm = ⟨0, by omega⟩ := by
      dsimp [cm]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
        stdCyclePerm_zero_apply]
    have hcm_bounds : 2 ≤ cm.val ∧ cm.val ≤ m - r + 1 :=
      val_stdCyclePerm_after_two_mem hπ (by dsimp; omega)
    rcases eq_or_lt_of_le hr2 with hr2_eq | hr2_gt
    · subst hr2_eq
      have h0_val : (π ⟨0, by omega⟩).val = 1 := by
        rw [← stdCyclePerm_one_apply hcyc (by omega), hrval]
      have hm1_ne_cm : (⟨m - 1, by omega⟩ : Fin m) ≠ cm := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hm1_val_ge2 : 2 ≤ (π ⟨m - 1, by omega⟩).val := by
        have hne0 : (π ⟨m - 1, by omega⟩).val ≠ 0 := fun hv0 ↦
          hm1_ne_cm (π.injective (Fin.ext (hv0.trans (congrArg Fin.val hcm_eq).symm)))
        have hne1 : (π ⟨m - 1, by omega⟩).val ≠ 1 := fun hv1 ↦ by
          have := congrArg Fin.val (π.injective (Fin.ext (hv1.trans h0_val.symm)))
          dsimp at this; omega
        omega
      have hm1_val_lt : (π ⟨m - 1, by omega⟩).val < m - 1 := by
        have hne : (π ⟨m - 1, by omega⟩).val ≠ m - 1 := fun hm1 ↦ by
          have hfix : π ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext hm1
          have h0_eq : (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
            (hcyc ⟨m - 1, by omega⟩ ⟨0, by omega⟩).eq_of_left hfix
          have : m - 1 = 0 := congrArg Fin.val h0_eq; omega
        have hlt_m := (π ⟨m - 1, by omega⟩).isLt
        change (π ⟨m - 1, by omega⟩).val < m at hlt_m; omega
      obtain ⟨u, hu⟩ := π.surjective ⟨m - 1, by omega⟩
      have hu_pos : 0 < u.val := by
        by_contra hu0
        have hu_eq0 : u.val = 0 := Nat.eq_zero_of_not_pos hu0
        have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu_eq0
        rw [hu_eq] at hu
        have hv : (π ⟨0, by omega⟩).val = m - 1 := congrArg Fin.val hu
        rw [h0_val] at hv; omega
      have hu_lt : u.val < m - 1 := by
        have hne : u ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
          rw [h] at hu
          have hv : (π ⟨m - 1, by omega⟩).val = m - 1 := congrArg Fin.val hu
          omega
        have : u.val ≠ m - 1 := fun heq ↦ hne (Fin.ext heq)
        have := u.isLt; omega
      exact (Equiv.Perm.avoidsPattern_perm132_iff π).mp h132 ⟨0, by omega⟩ u ⟨m - 1, by omega⟩
        (Fin.lt_def.mpr hu_pos) (Fin.lt_def.mpr hu_lt)
        ⟨Fin.lt_def.mpr (by rw [h0_val]; exact hm1_val_ge2),
         Fin.lt_def.mpr (by rw [hu]; exact hm1_val_lt)⟩
    · have hcm_lt_top : cm.val < m - r + 1 := by
        have hbounds_q := val_stdCyclePerm_after_two_mem hπ hqr
        dsimp [cm]; omega
      have hmr_lt : m - r + 1 < m := by omega
      have hmr_ne_cm : (⟨m - r + 1, hmr_lt⟩ : Fin m) ≠ cm := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hmr_ne_r2 : (⟨m - r + 1, hmr_lt⟩ : Fin m) ≠ stdCyclePerm π ⟨r - 2, by omega⟩ :=
        fun h ↦ by
          have := (val_stdCyclePerm_before_two_mem hπ (p := ⟨r - 2, by omega⟩)
            (by dsimp; omega) (by dsimp; omega)).1
          have hv := congrArg Fin.val h; dsimp at hv; omega
      have hπ_r2 : (π (stdCyclePerm π ⟨r - 2, by omega⟩)).val = 1 := by
        rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        have heq : (⟨r - 2 + 1, by omega⟩ : Fin m) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hrval]
      have hπ_mr_ge2 : 2 ≤ (π ⟨m - r + 1, hmr_lt⟩).val := by
        have hne0 : (π ⟨m - r + 1, hmr_lt⟩).val ≠ 0 := fun hv0 ↦
          hmr_ne_cm (π.injective (Fin.ext (hv0.trans (congrArg Fin.val hcm_eq).symm)))
        have hne1 : (π ⟨m - r + 1, hmr_lt⟩).val ≠ 1 := fun hv1 ↦
          hmr_ne_r2 (π.injective (Fin.ext (hv1.trans hπ_r2.symm)))
        omega
      have hmr_lt_r2 : m - r + 1 < (stdCyclePerm π ⟨r - 2, by omega⟩).val := by
        have := (val_stdCyclePerm_before_two_mem hπ (p := ⟨r - 2, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)).1
        omega
      exact (Equiv.Perm.avoidsPattern_perm132_iff π).mp h132 cm ⟨m - r + 1, hmr_lt⟩
        (stdCyclePerm π ⟨r - 2, by omega⟩)
        (Fin.lt_def.mpr hcm_lt_top) (Fin.lt_def.mpr hmr_lt_r2)
        ⟨Fin.lt_def.mpr (by rw [hcm_eq, hπ_r2]; exact zero_lt_one),
         Fin.lt_def.mpr (by rw [hπ_r2]; exact hπ_mr_ge2)⟩
  have hafter_mono : ∀ i j : Fin m, r - 1 < i.val → i < j →
      stdCyclePerm π i < stdCyclePerm π j := by
    intro i j hir hij
    rcases eq_or_lt_of_le (show j.val ≤ m - 1 by have := j.isLt; omega) with hjm | hjm_lt
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext hjm
      rw [hj_eq]
      have hle := hlast_max i hir
      exact lt_of_le_of_ne hle fun heq ↦ hij.ne (((stdCyclePerm π).injective heq).trans hj_eq.symm)
    · by_contra hge
      have hgt : stdCyclePerm π j < stdCyclePerm π i :=
        lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hij.ne ((stdCyclePerm π).injective heq.symm)
      have hi_lt_m : stdCyclePerm π i < stdCyclePerm π ⟨m - 1, by omega⟩ :=
        lt_of_le_of_ne (hlast_max i hir) fun heq ↦ by
          have := congrArg Fin.val ((stdCyclePerm π).injective heq); dsimp at this; omega
      exact (Equiv.Perm.avoidsPattern_perm213_iff (stdCyclePerm π)).mp h213 i j ⟨m - 1, by omega⟩
        hij (Fin.lt_def.mpr (by dsimp; omega)) ⟨hgt, hi_lt_m⟩
  have hafter_val : ∀ i : Fin m, r - 1 < i.val →
      (stdCyclePerm π i).val = i.val - (r - 2) := by
    intro i hir
    have hm1_val : (stdCyclePerm π ⟨m - 1, by omega⟩).val = m - r + 1 := by
      have hle := (val_stdCyclePerm_after_two_mem hπ (q := ⟨m - 1, by omega⟩) (by dsimp; omega)).2
      have : m - r + 1 ≤ (stdCyclePerm π ⟨m - 1, by omega⟩).val := by
        by_contra hlt_m
        have hv_mem : m - r + 1 ∈ Finset.Icc 2 (m - r + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have him := image_stdCyclePerm_after_two_eq hπ
        rw [← him] at hv_mem
        rcases Finset.mem_image.mp hv_mem with ⟨q, hq, hqval⟩
        have hle := hlast_max q (Finset.mem_filter.mp hq).2
        omega
      omega
    have hlow : i.val - (r - 2) ≤ (stdCyclePerm π i).val := by
      have hilt := i.isLt
      let f : Fin (i.val - r + 2) → Fin (stdCyclePerm π i).val := fun t ↦
        if ht0 : t.val = 0 then ⟨0, (val_stdCyclePerm_after_two_mem hπ hir).1.trans_lt' (by omega)⟩
        else if ht1 : t.val = 1 then ⟨1, (val_stdCyclePerm_after_two_mem hπ hir).1⟩
        else ⟨(stdCyclePerm π ⟨r - 2 + t.val, by have ht := t.isLt; omega⟩).val,
          hafter_mono ⟨r - 2 + t.val, by have ht := t.isLt; omega⟩ i
            (by dsimp; omega)
            (Fin.lt_def.mpr (by have ht := t.isLt; dsimp; omega))⟩
      have hf : Function.Injective f := fun a b hab ↦ by
        have hv := congrArg Fin.val hab
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · by_cases hb1 : b.val = 1
          · dsimp [f] at hv; rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_left hb1] at hv
            dsimp at hv; omega
          · have := (val_stdCyclePerm_after_two_mem hπ
              (q := ⟨r - 2 + b.val, by have := b.isLt; omega⟩)
              (by dsimp; omega)).1
            dsimp [f] at hv; rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_right hb1] at hv
            dsimp at hv; omega
        · by_cases ha1 : a.val = 1
          · dsimp [f] at hv; rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_left hb0] at hv
            dsimp at hv; omega
          · have := (val_stdCyclePerm_after_two_mem hπ
              (q := ⟨r - 2 + a.val, by have := a.isLt; omega⟩)
              (by dsimp; omega)).1
            dsimp [f] at hv; rw [dite_eq_right ha0, dite_eq_right ha1, dite_eq_left hb0] at hv
            dsimp at hv; omega
        · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
          · exact Fin.ext (ha1.trans hb1.symm)
          · have := (val_stdCyclePerm_after_two_mem hπ
              (q := ⟨r - 2 + b.val, by have := b.isLt; omega⟩)
              (by dsimp; omega)).1
            dsimp [f] at hv; rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_right hb0,
              dite_eq_right hb1] at hv; dsimp at hv; omega
          · have := (val_stdCyclePerm_after_two_mem hπ
              (q := ⟨r - 2 + a.val, by have := a.isLt; omega⟩)
              (by dsimp; omega)).1
            dsimp [f] at hv; rw [dite_eq_right ha0, dite_eq_right ha1, dite_eq_right hb0,
              dite_eq_left hb1] at hv; dsimp at hv; omega
          · dsimp [f] at hv; rw [dite_eq_right ha0, dite_eq_right ha1, dite_eq_right hb0,
              dite_eq_right hb1] at hv; dsimp at hv
            have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext hv))
            dsimp at hinj; exact Fin.ext (by omega)
      have hcard := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hcard; omega
    have hhi : (stdCyclePerm π i).val ≤ i.val - (r - 2) := by
      rcases eq_or_lt_of_le (show i.val ≤ m - 1 by have := i.isLt; omega) with him | him
      · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext him
        rw [hi_eq, hm1_val]; omega
      · let f : Fin (m - 1 - i.val) → Fin (m - r + 1 - (stdCyclePerm π i).val) := fun t ↦
          ⟨m - r + 1 - (stdCyclePerm π ⟨i.val + 1 + t.val, by have := t.isLt; omega⟩).val, by
            have hlt : (stdCyclePerm π i).val <
                (stdCyclePerm π ⟨i.val + 1 + t.val, by have := t.isLt; omega⟩).val :=
              hafter_mono i _ hir (Fin.lt_def.mpr (by dsimp; omega))
            have hle := (val_stdCyclePerm_after_two_mem hπ
              (q := ⟨i.val + 1 + t.val, by have := t.isLt; omega⟩) (by dsimp; omega)).2
            omega⟩
        have hf : Function.Injective f := fun a b hab ↦ by
          have hv := congrArg Fin.val hab; dsimp [f] at hv
          have ha_le := (val_stdCyclePerm_after_two_mem hπ
            (q := ⟨i.val + 1 + a.val, by have := a.isLt; omega⟩) (by dsimp; omega)).2
          have hb_le := (val_stdCyclePerm_after_two_mem hπ
            (q := ⟨i.val + 1 + b.val, by have := b.isLt; omega⟩) (by dsimp; omega)).2
          have heq_val : (stdCyclePerm π ⟨i.val + 1 + a.val, by have := a.isLt; omega⟩).val =
              (stdCyclePerm π ⟨i.val + 1 + b.val, by have := b.isLt; omega⟩).val := by omega
          have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext heq_val))
          dsimp at hinj; exact Fin.ext (by omega)
        have hcard := Fintype.card_le_of_injective f hf
        simp only [Fintype.card_fin] at hcard; omega
    omega
  have hbefore_val : ∀ i : Fin m, 0 < i.val → i.val < r - 1 →
      (stdCyclePerm π i).val = m - i.val := by
    intro i hi0 hir
    have hcm_eq : (stdCyclePerm π ⟨m - 1, by omega⟩).val = m - r + 1 := by
      rcases eq_or_lt_of_le hrm with rfl | hrm_lt
      · rw [hrval]; omega
      · have := hafter_val ⟨m - 1, by omega⟩ (by dsimp; omega); dsimp at this; omega
    have hcm_pos : (π ⟨m - r + 1, by omega⟩).val = 0 := by
      have h1 : stdCyclePerm π ⟨m - 1, by omega⟩ = ⟨m - r + 1, by omega⟩ := Fin.ext hcm_eq
      rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
        stdCyclePerm_zero_apply]
    have hmono_B : ∀ x y : Fin m, m - r + 2 ≤ x.val → x < y → π x < π y := by
      intro x y hxb hxy
      by_contra hge
      have hlt : π y < π x := lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hxy.ne (π.injective heq.symm)
      have hpy_pos : 0 < (π y).val := Nat.pos_of_ne_zero fun h0 ↦ by
        have hy_eq : π y = π ⟨m - r + 1, by omega⟩ := Fin.ext (h0.trans hcm_pos.symm)
        have heq_y : y.val = m - r + 1 := congrArg Fin.val (π.injective hy_eq)
        have hxy' : x.val < y.val := hxy
        omega
      exact (Equiv.Perm.avoidsPattern_perm132_iff π).mp h132 ⟨m - r + 1, by omega⟩ x y
        (Fin.lt_def.mpr (by dsimp; omega)) hxy
        ⟨Fin.lt_def.mpr (by rw [hcm_pos]; exact hpy_pos), hlt⟩
    have hcj2_eq : (stdCyclePerm π ⟨r - 2, by omega⟩).val = m - r + 2 := by
      have hge := (val_stdCyclePerm_before_two_mem hπ (p := ⟨r - 2, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)).1
      by_contra hne
      have hgt : m - r + 2 < (stdCyclePerm π ⟨r - 2, by omega⟩).val := by omega
      have hπ_r2 : (π (stdCyclePerm π ⟨r - 2, by omega⟩)).val = 1 := by
        rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        have heq : (⟨r - 2 + 1, by omega⟩ : Fin m) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hrval]
      have hmem : m - r + 2 ∈ Finset.Icc (m - r + 2) (m - 1) :=
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have him := image_stdCyclePerm_before_two_eq hπ
      rw [← him] at hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkval⟩
      rcases (Finset.mem_filter.mp hk).2 with ⟨hk1, hkr⟩
      have hk_ne : k.val ≠ r - 2 := fun h ↦ by
        have hk_eq : k = ⟨r - 2, by omega⟩ := Fin.ext h
        rw [hk_eq] at hkval; omega
      have hπ_k : (π (stdCyclePerm π k)).val = (stdCyclePerm π ⟨k.val + 1, by omega⟩).val := by
        rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by omega)]
      have hπ_k_ge : m - r + 2 ≤ (π (stdCyclePerm π k)).val := by
        rw [hπ_k]
        exact (val_stdCyclePerm_before_two_mem hπ (p := ⟨k.val + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)).1
      have hlt_π := hmono_B ⟨m - r + 2, by omega⟩ (stdCyclePerm π ⟨r - 2, by omega⟩)
        le_rfl (Fin.lt_def.mpr (by dsimp; omega))
      have heq_k : stdCyclePerm π k = ⟨m - r + 2, by omega⟩ := Fin.ext hkval
      rw [← heq_k] at hlt_π
      have : (π (stdCyclePerm π k)).val < (π (stdCyclePerm π ⟨r - 2, by omega⟩)).val := hlt_π
      omega
    have h_next : ∀ x : Fin m, m - r + 3 ≤ x.val → (π x).val = x.val - 1 := by
      have hc2_eq : (stdCyclePerm π ⟨1, by omega⟩).val = m - 1 := by
        have hc2_le := (val_stdCyclePerm_before_two_mem hπ (p := ⟨1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)).2
        by_contra hne
        have hc2_lt : (stdCyclePerm π ⟨1, by omega⟩).val < m - 1 := by omega
        have hm1_mem : m - 1 ∈ Finset.Icc (m - r + 2) (m - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have him := image_stdCyclePerm_before_two_eq hπ
        rw [← him] at hm1_mem
        rcases Finset.mem_image.mp hm1_mem with ⟨k, hk, hkval⟩
        rcases (Finset.mem_filter.mp hk).2 with ⟨hk1, hkr⟩
        have hk_gt1 : 1 < k.val := by
          rcases eq_or_lt_of_le hk1 with h1 | hgt1
          · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext h1.symm
            rw [hk_eq] at hkval; omega
          · exact hgt1
        let z := stdCyclePerm π ⟨k.val - 1, by omega⟩
        have hz_bounds := val_stdCyclePerm_before_two_mem hπ (p := ⟨k.val - 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
        have hπ_z : (π z).val = m - 1 := by
          dsimp [z]
          rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq_k : (⟨k.val - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
          rw [heq_k, hkval]
        have hz_ne_last : z ≠ ⟨m - 1, by omega⟩ := fun hz_eq ↦ by
          have hfix : π ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
            rw [← hz_eq]; exact Fin.ext (hπ_z.trans (congrArg Fin.val hz_eq.symm))
          have h0_eq : (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
            (hcyc ⟨m - 1, by omega⟩ ⟨0, by omega⟩).eq_of_left hfix
          have : m - 1 = 0 := congrArg Fin.val h0_eq; omega
        have hz_lt : z < ⟨m - 1, by omega⟩ :=
          lt_of_le_of_ne (Fin.le_def.mpr (by dsimp; omega)) hz_ne_last
        have hmono_z := hmono_B z ⟨m - 1, by omega⟩ hz_bounds.1 hz_lt
        have hlt_m := (π ⟨m - 1, by omega⟩).isLt
        have : (π z).val < (π ⟨m - 1, by omega⟩).val := hmono_z
        omega
      intro x hx
      have h_im_eq : ∀ z : ℕ, m - r + 3 ≤ z → ∀ hz : z < m,
          m - r + 2 ≤ (π ⟨z, hz⟩).val ∧ (π ⟨z, hz⟩).val ≤ m - 2 := by
        intro z hzm hz
        have hz_mem : z ∈ Finset.Icc (m - r + 2) (m - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have him := image_stdCyclePerm_before_two_eq hπ
        rw [← him] at hz_mem
        rcases Finset.mem_image.mp hz_mem with ⟨k, hk, hkval⟩
        rcases (Finset.mem_filter.mp hk).2 with ⟨hk1, hkr⟩
        have hk_ne : k.val ≠ r - 2 := fun h ↦ by
          have hk_eq : k = ⟨r - 2, by omega⟩ := Fin.ext h
          rw [hk_eq, hcj2_eq] at hkval; omega
        have hkz : stdCyclePerm π k = ⟨z, hz⟩ := Fin.ext hkval
        have hπ_z : π ⟨z, hz⟩ = stdCyclePerm π ⟨k.val + 1, by omega⟩ := by
          rw [← hkz, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by omega)]
        refine ⟨?_, ?_⟩
        · rw [hπ_z]
          exact (val_stdCyclePerm_before_two_mem hπ (p := ⟨k.val + 1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega)).1
        · have hne0 : (π ⟨z, hz⟩).val ≠ m - 1 := fun hm1 ↦ by
            have h0_eq : (π ⟨z, hz⟩).val = (stdCyclePerm π ⟨1, by omega⟩).val :=
              hm1.trans hc2_eq.symm
            rw [hπ_z] at h0_eq
            have := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext h0_eq))
            dsimp at this; omega
          have := (π ⟨z, hz⟩).isLt; omega
      let f1 : Fin (x.val - (m - r + 3)) → Fin ((π x).val - (m - r + 2)) := fun t ↦
        ⟨(π ⟨m - r + 3 + t.val, by have ht := t.isLt; have hxlt := x.isLt; omega⟩).val -
            (m - r + 2), by
          have hlt := hmono_B ⟨m - r + 3 + t.val, by have ht := t.isLt; have hxlt := x.isLt; omega⟩
            x (by dsimp; omega) (Fin.lt_def.mpr (by have ht := t.isLt; dsimp; omega))
          have hge := (h_im_eq (m - r + 3 + t.val) (by omega)
            (by have ht := t.isLt; have hxlt := x.isLt; omega)).1
          have hlt' : (π ⟨m - r + 3 + t.val,
              by have ht := t.isLt; have hxlt := x.isLt; omega⟩).val < (π x).val := hlt
          have hge' : m - r + 2 ≤ (π ⟨m - r + 3 + t.val,
              by have ht := t.isLt; have hxlt := x.isLt; omega⟩).val := hge
          omega⟩
      have hf1 : Function.Injective f1 := fun a b hab ↦ by
        have hv := congrArg Fin.val hab; dsimp [f1] at hv
        have ha := (h_im_eq (m - r + 3 + a.val) (by omega)
          (by have := a.isLt; have := x.isLt; omega)).1
        have hb := (h_im_eq (m - r + 3 + b.val) (by omega)
          (by have := b.isLt; have := x.isLt; omega)).1
        have heq_val : (π ⟨m - r + 3 + a.val, by have := a.isLt; have := x.isLt; omega⟩).val =
            (π ⟨m - r + 3 + b.val, by have := b.isLt; have := x.isLt; omega⟩).val := by omega
        have hinj := congrArg Fin.val (π.injective (Fin.ext heq_val))
        dsimp at hinj; exact Fin.ext (by omega)
      have hc1 := Fintype.card_le_of_injective f1 hf1
      simp only [Fintype.card_fin] at hc1
      let f2 : Fin (m - 1 - x.val) → Fin (m - 2 - (π x).val) := fun t ↦
        ⟨m - 2 - (π ⟨x.val + 1 + t.val, by have ht := t.isLt; omega⟩).val, by
          have hlt := hmono_B x ⟨x.val + 1 + t.val, by have ht := t.isLt; omega⟩
            (by omega) (Fin.lt_def.mpr (by dsimp; omega))
          have hle := (h_im_eq (x.val + 1 + t.val) (by omega)
            (by have ht := t.isLt; omega)).2
          have hlt' : (π x).val < (π ⟨x.val + 1 + t.val, by have ht := t.isLt; omega⟩).val := hlt
          omega⟩
      have hf2 : Function.Injective f2 := fun a b hab ↦ by
        have hv := congrArg Fin.val hab; dsimp [f2] at hv
        have ha := (h_im_eq (x.val + 1 + a.val) (by omega) (by have := a.isLt; omega)).2
        have hb := (h_im_eq (x.val + 1 + b.val) (by omega) (by have := b.isLt; omega)).2
        have heq_val : (π ⟨x.val + 1 + a.val, by have := a.isLt; omega⟩).val =
            (π ⟨x.val + 1 + b.val, by have := b.isLt; omega⟩).val := by omega
        have hinj := congrArg Fin.val (π.injective (Fin.ext heq_val))
        dsimp at hinj; exact Fin.ext (by omega)
      have hc2 := Fintype.card_le_of_injective f2 hf2
      simp only [Fintype.card_fin] at hc2
      have hxim := h_im_eq x.val hx x.isLt
      have hxeq : (⟨x.val, x.isLt⟩ : Fin m) = x := rfl
      rw [hxeq] at hxim
      omega
    have hind : ∀ d : ℕ, r - 2 - d ≥ 1 → r - 2 - d < r - 1 →
        (stdCyclePerm π ⟨r - 2 - d, by omega⟩).val = m - (r - 2 - d) := by
      intro d
      induction d with
      | zero =>
        intro _ _; simp only [Nat.sub_zero] at *; rw [hcj2_eq]; omega
      | succ d ih =>
        intro h1 h2
        have ih' := ih (by omega) (by omega)
        have h_next_val : m - r + 3 ≤ m - (r - 2 - (d + 1)) := by omega
        have hstep := h_next ⟨m - (r - 2 - (d + 1)), by omega⟩ h_next_val
        have hπ_prev : π (stdCyclePerm π ⟨r - 2 - (d + 1), by omega⟩) =
            stdCyclePerm π ⟨r - 2 - d, by omega⟩ := by
          rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq : (⟨r - 2 - (d + 1) + 1, by omega⟩ : Fin m) = ⟨r - 2 - d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]
        have heq_in : π (stdCyclePerm π ⟨r - 2 - (d + 1), by omega⟩) =
            π ⟨m - (r - 2 - (d + 1)), by omega⟩ := by
          rw [hπ_prev]
          exact Fin.ext (by rw [ih', hstep]; dsimp; omega)
        exact congrArg Fin.val (π.injective heq_in)
    have hid : i.val = r - 2 - (r - 2 - i.val) := by omega
    have hr := hind (r - 2 - i.val) (by omega) (by omega)
    have heq_idx : (⟨r - 2 - (r - 2 - i.val), by omega⟩ : Fin m) = i := Fin.ext hid.symm
    rw [heq_idx] at hr
    omega
  ext i
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
  · by_cases hir_lt : i.val < r - 1
    · rw [hbefore_val i (Nat.pos_of_ne_zero hi0) hir_lt, val_stdCyclePerm_canon132_213Perm,
        ite_eq_right hi0, ite_eq_left hir_lt]
    · by_cases hir_eq : i.val = r - 1
      · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext hir_eq
        rw [hi_eq, hrval, val_stdCyclePerm_canon132_213Perm,
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_left rfl]
      · have hir_gt : r - 1 < i.val := by omega
        rw [hafter_val i hir_gt, val_stdCyclePerm_canon132_213Perm,
          ite_eq_right hi0, ite_eq_right hir_lt, ite_eq_right hir_eq]

/-- For `m ≥ 3` and `2 ≤ r ≤ m`, `cyclicAvoidsSlice m {perm132} perm213 r` is the singleton
`{canon132_213Perm m r hr2 hrm}` and therefore has cardinality `1`. -/
private lemma cyclicAvoidsSlice_perm132_perm213_card {m r : ℕ} (hm3 : 3 ≤ m)
    (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    (cyclicAvoidsSlice m {PatternPerm.perm132} PatternPerm.perm213 r).card = 1 := by
  have hsing : cyclicAvoidsSlice m {PatternPerm.perm132} PatternPerm.perm213 r =
      {canon132_213Perm m r hr2 hrm} := by
    ext π
    rw [Finset.mem_singleton]
    exact ⟨eq_canon132_213Perm_of_mem_slice hm3 hr2 hrm,
      fun h ↦ h ▸ mem_cyclicAvoidsSlice_canon132_213Perm hm3 hr2 hrm⟩
  rw [hsing, Finset.card_singleton]

/-- For all `m ≥ 2`, `a_m(132; 213) = m - 1` (each position-of-`2` slice contributes one cyclic
permutation). -/
theorem cyclicAvoidsCount_perm132_perm213 {m : ℕ} (hm : 2 ≤ m) :
    cyclicAvoidsCount m {PatternPerm.perm132} PatternPerm.perm213 = m - 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · decide
  · rw [cyclicAvoidsCount_eq_sum_slice (by omega)]
    calc ∑ r ∈ Finset.Icc 2 m,
          (cyclicAvoidsSlice m {PatternPerm.perm132} PatternPerm.perm213 r).card
        = ∑ r ∈ Finset.Icc 2 m, 1 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rcases Finset.mem_Icc.mp hr with ⟨hr2, hrm⟩
          exact cyclicAvoidsSlice_perm132_perm213_card hm3 hr2 hrm
      _ = m - 1 := by simp [Nat.card_Icc]

end ArcherBorshBridgesGravesJeske

end Papers.arxiv_2505_02045
