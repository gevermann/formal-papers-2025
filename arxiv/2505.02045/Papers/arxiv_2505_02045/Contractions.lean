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

public import Papers.arxiv_2505_02045.Preliminaries

/-!
# Tail and Prefix Cycle Contraction Bijections

This module proves the tail-contraction and prefix-contraction bijections and their
one-line/pattern-avoidance characterizations under standard Lean axioms, formalizing
Lemmas `\label{pan2-2}` and `\label{pan2-3}` and Remark `\label{pan2-2-1}` of Junyao Pan,
*On two conjectures about pattern avoidance of cyclic permutations* (`arXiv:2505.02045`).

## Main declarations

- `Papers.arxiv_2505_02045.HasIncreasingTailAfterTwo`, `contractTailAfterTwo`,
  `expandTailAfterTwo`, `tailAfterTwoEquiv`, `oneLine_contractTailAfterTwo_iff`,
  `avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff`,
  `avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21`:
  tail contraction $(1, c_2, \dots, c_{j-1}, 2, 3, \dots, m+1) \mapsto (1, c_2 - m, \dots,
  c_{j-1} - m)$ for $2 < j \le n$ and $m = n - j + 1$.
- `Papers.arxiv_2505_02045.HasIncreasingPrefixBeforeTwo`, `contractPrefixBeforeTwo`,
  `expandPrefixBeforeTwo`, `prefixBeforeTwoEquiv`, `oneLine_contractPrefixBeforeTwo_iff`,
  `avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff`,
  `avoidsPattern_perm1324_1423_contractPrefixBeforeTwo_iff`:
  prefix contraction $(1, m+2, \dots, n, 2, c_{r+1}, \dots, c_n) \mapsto (1, c_{r+1} - 1, \dots,
  c_n - 1)$ for $3 \le r < n$ and $m = n - r + 1$, including exact equivalence for avoiding
  both `1324` and `1423` iff the contracted permutation avoids `132` (used in `\label{pan4-2}`).

## Source correspondence

- Lemma `\label{pan2-2}`: `tailAfterTwoEquiv`, `oneLine_contractTailAfterTwo_iff`.
- Remark `\label{pan2-2-1}`: `avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21`,
  `avoidsPattern_pair_contractTailAfterTwo_iff`.
- Lemma `\label{pan2-3}`: `prefixBeforeTwoEquiv`, `oneLine_contractPrefixBeforeTwo_iff`,
  `avoidsPattern_perm1324_1423_contractPrefixBeforeTwo_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02045

section ContractionCore

/-- Shared pattern-avoidance invariance lemma for cycle contractions: suppose
`π : Equiv.Perm (Fin n)` (`1 ≤ m`, `m + 2 ≤ n`) has step block `2, ..., m, 0` at `1 .. m`, value `1`
at `cj > m`, and `π' : Equiv.Perm (Fin (n - m))` satisfies `(π' 0).val = (π 0).val - m` and
`(π' u).val = 0` at `u + m = cj` and `(π (u + m)).val - m` otherwise. Then for every `σ` with
`IsEndingWith21 σ`, `π'.AvoidsPattern σ ↔ π.AvoidsPattern σ`. -/
private lemma avoidsPattern_of_stepBlock_and_isEndingWith21 {n m cj : ℕ}
    (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n) (hcj_gt : m < cj) (hcj_lt : cj < n)
    {π : Equiv.Perm (Fin n)} {π' : Equiv.Perm (Fin (n - m))}
    (hstep : ∀ (x : ℕ) (_ : 1 ≤ x) (_ : x < m), (π ⟨x, by omega⟩).val = x + 1)
    (hlast : (π ⟨m, by omega⟩).val = 0)
    (hcj : (π ⟨cj, hcj_lt⟩).val = 1)
    (h0 : (π' ⟨0, by omega⟩).val = (π ⟨0, by omega⟩).val - m)
    (hu : ∀ (u : ℕ) (_ : 1 ≤ u) (huj : u < n - m),
      (π' ⟨u, huj⟩).val = if u + m = cj then 0 else (π ⟨u + m, by omega⟩).val - m)
    {σ : PatternPerm} (hσ : IsEndingWith21 σ) :
    π'.AvoidsPattern σ ↔ π.AvoidsPattern σ := by
  have htaken : ∀ x : Fin n, (x.val = 0 ∨ (m < x.val ∧ x.val ≠ cj)) → m + 1 ≤ (π x).val := by
    intro x hx; by_contra hlt
    rcases eq_or_lt_of_le (Nat.zero_le (π x).val) with hv0 | hpos
    · have : x.val = m := congrArg Fin.val (π.injective (Fin.ext (hv0.symm.trans hlast.symm)))
      rcases hx with hx0 | ⟨hxm, _⟩ <;> omega
    · by_cases hv1 : (π x).val = 1
      · have : x.val = cj := congrArg Fin.val (π.injective (Fin.ext (hv1.trans hcj.symm)))
        rcases hx with hx0 | ⟨_, hne⟩ <;> omega
      · have hy : (π ⟨(π x).val - 1, by omega⟩).val = (π x).val := by
          rw [hstep ((π x).val - 1) (by omega) (by omega)]; omega
        have : x.val = (π x).val - 1 := congrArg Fin.val (π.injective (Fin.ext hy.symm))
        rcases hx with hx0 | ⟨hxm, _⟩ <;> omega
  let embF : Fin (n - m) → Fin n := fun u ↦
    if u.val = 0 then ⟨0, by omega⟩ else ⟨u.val + m, by have := u.isLt; omega⟩
  have hemb_sm : StrictMono embF := fun a b hab ↦ by
    have hab' : a.val < b.val := hab
    have hb0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · rw [Fin.lt_def]; dsimp [embF]; rw [ite_eq_left ha0, ite_eq_right hb0]; dsimp; omega
    · rw [Fin.lt_def]; dsimp [embF]; rw [ite_eq_right ha0, ite_eq_right hb0]; dsimp; omega
  let embPos : Fin (n - m) ↪o Fin n := OrderEmbedding.ofStrictMono embF hemb_sm
  have hiso_emb : IsOrderIsomorphic (fun u ↦ π (embPos u)) π' := by
    have hrel : ∀ u : Fin (n - m),
        (π (embPos u)).val = if (π' u).val = 0 then 1 else (π' u).val + m := fun u ↦ by
      change (π (embF u)).val = _
      by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hlt_emb : embF u = ⟨0, by omega⟩ := ite_eq_left hu0
        have hge := htaken ⟨0, by omega⟩ (Or.inl rfl)
        have h0_eq : (π' u).val = (π ⟨0, by omega⟩).val - m :=
          (congrArg Fin.val (congrArg π' hu_eq)).trans h0
        rw [hlt_emb, ite_eq_right (by omega)]; omega
      · have hemb : embF u = ⟨u.val + m, by have := u.isLt; omega⟩ := ite_eq_right hu0
        have hu_π := hu u.val (by omega) u.isLt
        rw [hemb]
        by_cases heq_cj : u.val + m = cj
        · rw [ite_eq_left heq_cj] at hu_π
          have hpt : (⟨u.val + m, by have := u.isLt; omega⟩ : Fin n) = ⟨cj, hcj_lt⟩ :=
            Fin.ext heq_cj
          have hu_eq : (⟨u.val, u.isLt⟩ : Fin (n - m)) = u := rfl
          rw [hu_eq] at hu_π
          rw [ite_eq_left hu_π, hpt, hcj]
        · rw [ite_eq_right heq_cj] at hu_π
          have hge := htaken ⟨u.val + m, by have := u.isLt; omega⟩
            (Or.inr ⟨by change m < u.val + m; omega, heq_cj⟩)
          have hu_eq : (⟨u.val, u.isLt⟩ : Fin (n - m)) = u := rfl
          rw [hu_eq] at hu_π
          have hu_ne0 : (π' u).val ≠ 0 := by omega
          rw [ite_eq_right hu_ne0]; omega
    intro a b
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
  let s0 : Fin σ.size := ⟨0, by omega⟩
  let s1 : Fin σ.size := ⟨1, by omega⟩
  let k2 : Fin σ.size := ⟨σ.size - 2, by omega⟩
  let k1 : Fin σ.size := ⟨σ.size - 1, by omega⟩
  have hk21 : k2 < k1 := Fin.lt_def.mpr (by dsimp [k2, k1]; omega)
  have hval_k1_lt_k2 : π (e k1) < π (e k2) := (he k1 k2).mpr hσ.last_lt_penult
  have hval_k2_lt : ∀ s : Fin σ.size, s.val < σ.size - 2 → π (e k2) < π (e s) :=
    fun s hs ↦ (he k2 s).mpr (hσ.lt_of_lt_sub_two hs)
  have hs01 : (e s0).val < (e s1).val := e.strictMono (Fin.lt_def.mpr (by dsimp [s0, s1]; omega))
  have hs1k2 : (e s1).val < (e k2).val := e.strictMono (Fin.lt_def.mpr (by dsimp [s1, k2]; omega))
  have hk2_not_le_m : m < (e k2).val := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq_m | hlt_m
    · have hk2_m : e k2 = ⟨m, by omega⟩ := Fin.ext heq_m
      have hv0 : (π (e k2)).val = 0 := by rw [hk2_m, hlast]
      have : (π (e k1)).val < (π (e k2)).val := hval_k1_lt_k2; omega
    · have hv_s1 : (π (e s1)).val = (e s1).val + 1 := by
        have heq1 : e s1 = ⟨(e s1).val, by omega⟩ := rfl
        rw [heq1, hstep (e s1).val (by omega) (by omega)]
      have hv_k2 : (π (e k2)).val = (e k2).val + 1 := by
        have heq2 : e k2 = ⟨(e k2).val, by omega⟩ := rfl
        rw [heq2, hstep (e k2).val (by omega) hlt_m]
      have : (π (e k2)).val < (π (e s1)).val := hval_k2_lt s1 (by dsimp [s1]; omega)
      omega
  have hk1_gt_m : m < (e k1).val := lt_trans hk2_not_le_m (e.strictMono hk21)
  have hv_k2_ge : m + 1 ≤ (π (e k2)).val := by
    by_cases heq_cj : (e k2).val = cj
    · have hk2_cj : e k2 = ⟨cj, hcj_lt⟩ := Fin.ext heq_cj
      have hv2 : (π (e k2)).val = 1 := by rw [hk2_cj, hcj]
      have hlt2 : (π (e k1)).val < 1 := by
        have : (π (e k1)).val < (π (e k2)).val := hval_k1_lt_k2; omega
      have hk1_eq_m : e k1 = ⟨m, by omega⟩ := π.injective (Fin.ext (by rw [hlast]; omega))
      have : (e k1).val = m := congrArg Fin.val hk1_eq_m; omega
    · exact htaken (e k2) (Or.inr ⟨hk2_not_le_m, heq_cj⟩)
  have hno_mid : ∀ s : Fin σ.size, (e s).val = 0 ∨ m < (e s).val := fun s ↦ by
    rcases lt_or_ge s.val (σ.size - 2) with hs_lt | hs_ge
    · have hgt : m + 1 < (π (e s)).val := lt_of_le_of_lt hv_k2_ge (hval_k2_lt s hs_lt)
      by_cases hs0 : (e s).val = 0
      · exact Or.inl hs0
      · refine Or.inr ?_; by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq_m | hlt_m
        · have hs_m : e s = ⟨m, by omega⟩ := Fin.ext heq_m
          rw [hs_m, hlast] at hgt; omega
        · have hv_s : (π (e s)).val = (e s).val + 1 := by
            have heqs : e s = ⟨(e s).val, by omega⟩ := rfl
            rw [heqs, hstep (e s).val (by omega) hlt_m]
          omega
    · rcases eq_or_lt_of_le hs_ge with heq2 | hgt2
      · have hs_eq : s = k2 := Fin.ext heq2.symm; rw [hs_eq]; exact Or.inr hk2_not_le_m
      · have hs_eq : s = k1 := Fin.ext (by have := s.isLt; dsimp [k1]; omega)
        rw [hs_eq]; exact Or.inr hk1_gt_m
  let e' : Fin σ.size → Fin (n - m) := fun s ↦
    if (e s).val = 0 then ⟨0, by omega⟩ else ⟨(e s).val - m, by have := (e s).isLt; omega⟩
  have he'_comp : ∀ s : Fin σ.size, embPos (e' s) = e s := fun s ↦ by
    change embF (e' s) = e s
    rcases hno_mid s with hs0 | hsm
    · have hs_e : e' s = ⟨0, by omega⟩ := ite_eq_left hs0
      rw [hs_e]; change (if (⟨0, by omega⟩ : Fin (n - m)).val = 0 then ⟨0, by omega⟩ else _) = e s
      rw [ite_eq_left rfl]; exact Fin.ext hs0.symm
    · have hne0 : (e s).val ≠ 0 := by omega
      have hsub_ne0 : (e s).val - m ≠ 0 := by omega
      have hs_e : e' s = ⟨(e s).val - m, by have := (e s).isLt; omega⟩ := ite_eq_right hne0
      rw [hs_e]
      change (if (⟨(e s).val - m, _⟩ : Fin (n - m)).val = 0 then _ else _) = e s
      rw [ite_eq_right hsub_ne0]; exact Fin.ext (by dsimp; omega)
  have he'_sm : StrictMono e' := fun a b hab ↦ by
    by_contra hge
    have hemb_le : embPos (e' b) ≤ embPos (e' a) := embPos.monotone (not_lt.mp hge)
    rw [he'_comp b, he'_comp a] at hemb_le
    exact not_lt_of_ge hemb_le (e.strictMono hab)
  refine ⟨OrderEmbedding.ofStrictMono e' he'_sm, fun a b ↦ ?_⟩
  refine (hiso_emb (e' a) (e' b)).symm.trans ?_
  change π (embPos (e' a)) < π (embPos (e' b)) ↔ σ.perm a < σ.perm b
  rw [he'_comp a, he'_comp b]; exact he a b

end ContractionCore

section TailContraction

/-- Predicate expressing that `π : Equiv.Perm (Fin n)` is cyclic and its standard cycle form ends
with the consecutive increasing block `2, 3, ..., n - j + 2` at 0-based positions `j - 1 .. n - 1`
(i.e. `(stdCyclePerm π ⟨j - 1 + t, ht⟩).val = t + 1`, where `m = n - j + 1`). -/
def HasIncreasingTailAfterTwo {n : ℕ} (j : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  IsCyclicPerm π ∧ ∀ (t : ℕ) (ht : j - 1 + t < n), (stdCyclePerm π ⟨j - 1 + t, ht⟩).val = t + 1

theorem hasIncreasingTailAfterTwo_def {n : ℕ} (j : ℕ) (π : Equiv.Perm (Fin n)) :
    HasIncreasingTailAfterTwo j π ↔
      IsCyclicPerm π ∧
        ∀ (t : ℕ) (ht : j - 1 + t < n), (stdCyclePerm π ⟨j - 1 + t, ht⟩).val = t + 1 :=
  Iff.rfl

/-- Every permutation satisfying `HasIncreasingTailAfterTwo j π` is cyclic. -/
theorem HasIncreasingTailAfterTwo.isCyclicPerm {n : ℕ} {j : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasIncreasingTailAfterTwo j π) : IsCyclicPerm π := h.1

/-- Cycle entries strictly between `0` and `j - 1` under `HasIncreasingTailAfterTwo j π` are at
least `n - j + 2`. -/
theorem HasIncreasingTailAfterTwo.val_before {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (h : HasIncreasingTailAfterTwo j π)
    {i : Fin n} (hi0 : 0 < i.val) (hij : i.val < j - 1) :
    n - j + 2 ≤ (stdCyclePerm π i).val := by
  by_contra hlt
  rcases eq_or_lt_of_le (Nat.zero_le (stdCyclePerm π i).val) with h0 | hpos
  · have hi_eq := (stdCyclePerm π).injective
      (Fin.ext (h0.symm.trans (congrArg Fin.val (stdCyclePerm_zero_apply i.pos π)).symm))
    have : i.val = 0 := congrArg Fin.val hi_eq; omega
  · let t := (stdCyclePerm π i).val - 1
    have ht : j - 1 + t < n := by dsimp [t]; omega
    have hv : (stdCyclePerm π ⟨j - 1 + t, ht⟩).val = (stdCyclePerm π i).val := by
      rw [h.2 t ht]; dsimp [t]; omega
    have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext hv))
    dsimp at hinj; omega

private lemma stdCyclePerm_permOfStdCycle_permOfInj {n : ℕ} (f : Fin n → Fin n)
    (hf : Function.Injective f) (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = ⟨0, hn⟩) (i : Fin n) :
    stdCyclePerm (permOfStdCycle (permOfInj f hf)) i = f i := by
  rw [stdCyclePerm_permOfStdCycle _ (fun hn ↦ by rw [permOfInj_apply]; exact hf0 hn),
    permOfInj_apply]

/-- Contract the increasing tail `(2, 3, ..., m + 1)` (`m = n - j + 1`, `2 < j ≤ n`) of
`π = (1, c_2, ..., c_{j-1}, 2, 3, ..., m + 1)` into `π' = (1, c_2 - m, ..., c_{j-1} - m)`
on `Fin (j - 1)`. -/
def contractTailAfterTwo {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π) : Equiv.Perm (Fin (j - 1)) :=
  let toF : Fin (j - 1) → Fin (j - 1) := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else ⟨(stdCyclePerm π ⟨i.val, by have := i.isLt; omega⟩).val - (n - j + 1), by
      have := hπ.val_before hj hjn (i := ⟨i.val, by have := i.isLt; omega⟩) (by dsimp; omega) i.isLt
      have := (stdCyclePerm π ⟨i.val, by have := i.isLt; omega⟩).isLt; omega⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have hv := congrArg Fin.val hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · have hb_ge := hπ.val_before hj hjn (i := ⟨b.val, by have := b.isLt; omega⟩)
        (by dsimp; omega) b.isLt
      dsimp [toF] at hv; rw [dite_eq_left ha0, dite_eq_right hb0] at hv; dsimp at hv; omega
    · have ha_ge := hπ.val_before hj hjn (i := ⟨a.val, by have := a.isLt; omega⟩)
        (by dsimp; omega) a.isLt
      dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_left hb0] at hv; dsimp at hv; omega
    · have ha_ge := hπ.val_before hj hjn (i := ⟨a.val, by have := a.isLt; omega⟩)
        (by dsimp; omega) a.isLt
      have hb_ge := hπ.val_before hj hjn (i := ⟨b.val, by have := b.isLt; omega⟩)
        (by dsimp; omega) b.isLt
      dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_right hb0] at hv; dsimp at hv
      have heq_val : (stdCyclePerm π ⟨a.val, by have := a.isLt; omega⟩).val =
          (stdCyclePerm π ⟨b.val, by have := b.isLt; omega⟩).val := by omega
      have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext heq_val))
      exact Fin.ext hinj
  permOfStdCycle (permOfInj toF htoF_inj)

@[simp] theorem isCyclicPerm_contractTailAfterTwo {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π) :
    IsCyclicPerm (contractTailAfterTwo hj hjn hπ) :=
  isCyclicPerm_permOfStdCycle _

/-- Standard cycle entries of `contractTailAfterTwo hj hjn hπ` at positive indices `i.val > 0`. -/
theorem val_stdCyclePerm_contractTailAfterTwo_pos {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π)
    {i : Fin (j - 1)} (hi0 : 0 < i.val) :
    (stdCyclePerm (contractTailAfterTwo hj hjn hπ) i).val =
      (stdCyclePerm π ⟨i.val, by have := i.isLt; omega⟩).val - (n - j + 1) := by
  have hne : i.val ≠ 0 := by omega
  unfold contractTailAfterTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
  exact congrArg Fin.val (dite_eq_right hne)

/-- Expand `π' : Equiv.Perm (Fin (j - 1))` into
`π = (1, c'_2 + m, ..., c'_{j-1} + m, 2, 3, ..., m + 1)` on `Fin n` (`m = n - j + 1`). -/
def expandTailAfterTwo {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    (π' : Equiv.Perm (Fin (j - 1))) : Equiv.Perm (Fin n) :=
  let toF : Fin n → Fin n := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else if hij : i.val < j - 1 then
      ⟨(stdCyclePerm π' ⟨i.val, hij⟩).val + (n - j + 1), by
        have := (stdCyclePerm π' ⟨i.val, hij⟩).isLt; omega⟩
    else ⟨i.val - (j - 1) + 1, by have := i.isLt; omega⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have hv := congrArg Fin.val hab
    have hge : ∀ u : Fin n, u.val ≠ 0 → (hu : u.val < j - 1) →
        1 ≤ (stdCyclePerm π' ⟨u.val, hu⟩).val := fun u hu0 hu ↦ by
      have hne0 : (stdCyclePerm π' ⟨u.val, hu⟩).val ≠ 0 := fun h0 ↦ by
        have heq := (stdCyclePerm π').injective
          (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply (by omega) π')).symm))
        have : u.val = 0 := congrArg Fin.val heq; omega
      omega
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · by_cases hbj : b.val < j - 1
      · have := hge b hb0 hbj
        dsimp [toF] at hv; rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_left hbj] at hv
        dsimp at hv; omega
      · dsimp [toF] at hv; rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_right hbj] at hv
        dsimp at hv; omega
    · by_cases haj : a.val < j - 1
      · have := hge a ha0 haj
        dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_left haj, dite_eq_left hb0] at hv
        dsimp at hv; omega
      · dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_right haj, dite_eq_left hb0] at hv
        dsimp at hv; omega
    · by_cases haj : a.val < j - 1 <;> by_cases hbj : b.val < j - 1
      · dsimp [toF] at hv
        rw [dite_eq_right ha0, dite_eq_left haj, dite_eq_right hb0, dite_eq_left hbj] at hv
        dsimp at hv
        have heq_val : (stdCyclePerm π' ⟨a.val, haj⟩).val =
            (stdCyclePerm π' ⟨b.val, hbj⟩).val := by omega
        have hinj := congrArg Fin.val ((stdCyclePerm π').injective (Fin.ext heq_val))
        exact Fin.ext hinj
      · have := hge a ha0 haj
        dsimp [toF] at hv
        rw [dite_eq_right ha0, dite_eq_left haj, dite_eq_right hb0, dite_eq_right hbj] at hv
        dsimp at hv; have := b.isLt; omega
      · have := hge b hb0 hbj
        dsimp [toF] at hv
        rw [dite_eq_right ha0, dite_eq_right haj, dite_eq_right hb0, dite_eq_left hbj] at hv
        dsimp at hv; have := a.isLt; omega
      · dsimp [toF] at hv
        rw [dite_eq_right ha0, dite_eq_right haj, dite_eq_right hb0, dite_eq_right hbj] at hv
        dsimp at hv; exact Fin.ext (by omega)
  permOfStdCycle (permOfInj toF htoF_inj)

/-- Expanding any `π'` via `expandTailAfterTwo` satisfies `HasIncreasingTailAfterTwo j`. -/
theorem hasIncreasingTailAfterTwo_expandTailAfterTwo {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    (π' : Equiv.Perm (Fin (j - 1))) :
    HasIncreasingTailAfterTwo j (expandTailAfterTwo hj hjn π') := by
  refine ⟨isCyclicPerm_permOfStdCycle _, fun t ht ↦ ?_⟩
  unfold expandTailAfterTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
  have hne0 : j - 1 + t ≠ 0 := by omega
  have hnge : ¬ j - 1 + t < j - 1 := by omega
  rw [dite_eq_right hne0, dite_eq_right hnge]; dsimp; omega

@[simp] theorem val_stdCyclePerm_expandTailAfterTwo_before {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    (π' : Equiv.Perm (Fin (j - 1))) {i : Fin n} (hi0 : 0 < i.val) (hij : i.val < j - 1) :
    (stdCyclePerm (expandTailAfterTwo hj hjn π') i).val =
      (stdCyclePerm π' ⟨i.val, hij⟩).val + (n - j + 1) := by
  have hne0 : i.val ≠ 0 := by omega
  unfold expandTailAfterTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl),
    dite_eq_right hne0, dite_eq_left hij]

/-- Canonical bijection between cyclic permutations of `Fin n` with tail `(2, 3, ..., m + 1)`
(`m = n - j + 1`, `2 < j ≤ n`) and cyclic permutations of `Fin (j - 1)`. -/
def tailAfterTwoEquiv {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n) :
    {π : Equiv.Perm (Fin n) // HasIncreasingTailAfterTwo j π} ≃
      {π' : Equiv.Perm (Fin (j - 1)) // IsCyclicPerm π'} where
  toFun π := ⟨contractTailAfterTwo hj hjn π.2, isCyclicPerm_contractTailAfterTwo hj hjn π.2⟩
  invFun π' :=
    ⟨expandTailAfterTwo hj hjn π'.1, hasIncreasingTailAfterTwo_expandTailAfterTwo hj hjn π'.1⟩
  left_inv π := Subtype.ext <| by
    dsimp only
    have hcyc1 := (hasIncreasingTailAfterTwo_expandTailAfterTwo hj hjn
      (contractTailAfterTwo hj hjn π.2)).1
    have hcyc2 := π.2.1
    suffices hstd : stdCyclePerm (expandTailAfterTwo hj hjn (contractTailAfterTwo hj hjn π.2)) =
        stdCyclePerm π.1 by
      exact (permOfStdCycle_stdCyclePerm hcyc1).symm.trans
        (congrArg permOfStdCycle hstd |>.trans (permOfStdCycle_stdCyclePerm hcyc2))
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
    · by_cases hij : i.val < j - 1
      · rw [val_stdCyclePerm_expandTailAfterTwo_before hj hjn _ (Nat.pos_of_ne_zero hi0) hij,
          val_stdCyclePerm_contractTailAfterTwo_pos hj hjn π.2 (by dsimp; omega)]
        have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := rfl
        rw [hi_eq]
        have hge := π.2.val_before hj hjn (Nat.pos_of_ne_zero hi0) hij
        omega
      · have heq_idx : i = ⟨j - 1 + (i.val - (j - 1)), by have := i.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx,
          (hasIncreasingTailAfterTwo_expandTailAfterTwo hj hjn _).2 (i.val - (j - 1)) _,
          π.2.2 (i.val - (j - 1)) _]
  right_inv π' := Subtype.ext <| by
    dsimp only
    have hcyc1 := isCyclicPerm_contractTailAfterTwo hj hjn
      (hasIncreasingTailAfterTwo_expandTailAfterTwo hj hjn π'.1)
    suffices hstd : stdCyclePerm (contractTailAfterTwo hj hjn
        (hasIncreasingTailAfterTwo_expandTailAfterTwo hj hjn π'.1)) = stdCyclePerm π'.1 by
      exact (permOfStdCycle_stdCyclePerm hcyc1).symm.trans
        (congrArg permOfStdCycle hstd |>.trans (permOfStdCycle_stdCyclePerm π'.2))
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
    · rw [val_stdCyclePerm_contractTailAfterTwo_pos hj hjn _ (Nat.pos_of_ne_zero hi0),
        val_stdCyclePerm_expandTailAfterTwo_before hj hjn π'.1
          (i := ⟨i.val, by have := i.isLt; omega⟩) (Nat.pos_of_ne_zero hi0) i.isLt]
      have hi_eq : (⟨i.val, i.isLt⟩ : Fin (j - 1)) = i := rfl
      rw [hi_eq]; omega

@[simp] theorem tailAfterTwoEquiv_apply {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    (π : {π : Equiv.Perm (Fin n) // HasIncreasingTailAfterTwo j π}) :
    ((tailAfterTwoEquiv hj hjn π : Equiv.Perm (Fin (j - 1)))) =
      contractTailAfterTwo hj hjn π.2 := rfl

@[simp] theorem tailAfterTwoEquiv_symm_apply {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    (π' : {π' : Equiv.Perm (Fin (j - 1)) // IsCyclicPerm π'}) :
    (((tailAfterTwoEquiv hj hjn).symm π' : Equiv.Perm (Fin n))) =
      expandTailAfterTwo hj hjn π'.1 := rfl

/-- `stdCyclePerm π` avoids `213` iff `stdCyclePerm (contractTailAfterTwo hj hjn hπ)`
avoids `213`. -/
theorem avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff {n j : ℕ}
    (hj : 2 < j) (hjn : j ≤ n) {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π) :
    (stdCyclePerm (contractTailAfterTwo hj hjn hπ)).AvoidsPattern PatternPerm.perm213 ↔
      (stdCyclePerm π).AvoidsPattern PatternPerm.perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff, Equiv.Perm.avoidsPattern_perm213_iff]
  constructor
  · intro h a b c hab hbc ⟨hba, hac⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, a.pos⟩ := Fin.ext ha0
      rw [ha_eq, stdCyclePerm_zero_apply] at hba
      have : (stdCyclePerm π b).val < 0 := hba; omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      by_cases haj : a.val < j - 1
      · by_cases hcj : c.val < j - 1
        · have hbj : b.val < j - 1 := by have : b.val < c.val := hbc; omega
          have hb_pos : 0 < b.val := by have : a.val < b.val := hab; omega
          have hc_pos : 0 < c.val := by have : b.val < c.val := hbc; omega
          refine h ⟨a.val, haj⟩ ⟨b.val, hbj⟩ ⟨c.val, hcj⟩ hab hbc ⟨?_, ?_⟩
          · rw [Fin.lt_def, val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ (by dsimp; omega),
              val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ (by dsimp; omega)]
            have ha_eq : (⟨a.val, by omega⟩ : Fin n) = a := rfl
            have hb_eq : (⟨b.val, by omega⟩ : Fin n) = b := rfl
            rw [ha_eq, hb_eq]
            have := hπ.val_before hj hjn ha_pos haj
            have := hπ.val_before hj hjn hb_pos hbj
            have : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba; omega
          · rw [Fin.lt_def, val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ (by dsimp; omega),
              val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ (by dsimp; omega)]
            have ha_eq : (⟨a.val, by omega⟩ : Fin n) = a := rfl
            have hc_eq : (⟨c.val, by omega⟩ : Fin n) = c := rfl
            rw [ha_eq, hc_eq]
            have := hπ.val_before hj hjn ha_pos haj
            have := hπ.val_before hj hjn hc_pos hcj
            have : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac; omega
        · have ha_ge := hπ.val_before hj hjn ha_pos haj
          have hc_lt : j - 1 + (c.val - (j - 1)) < n := by have := c.isLt; omega
          have hc_eq : c = ⟨j - 1 + (c.val - (j - 1)), hc_lt⟩ := Fin.ext (by dsimp; omega)
          have hc_val : (stdCyclePerm π c).val = c.val - (j - 1) + 1 := by
            have h := hπ.2 (c.val - (j - 1)) hc_lt
            simpa only [Fin.val_mk] using (congrArg (fun x ↦ (stdCyclePerm π x).val) hc_eq).trans h
          have : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac
          have := c.isLt; omega
      · have ha_lt : j - 1 + (a.val - (j - 1)) < n := by have := a.isLt; omega
        have hb_lt : j - 1 + (b.val - (j - 1)) < n := by have := b.isLt; omega
        have ha_eq : a = ⟨j - 1 + (a.val - (j - 1)), ha_lt⟩ := Fin.ext (by dsimp; omega)
        have hb_eq : b = ⟨j - 1 + (b.val - (j - 1)), hb_lt⟩ :=
          Fin.ext (by have : a.val < b.val := hab; dsimp; omega)
        have ha_val : (stdCyclePerm π a).val = a.val - (j - 1) + 1 := by
          have h := hπ.2 (a.val - (j - 1)) ha_lt
          simpa only [Fin.val_mk] using (congrArg (fun x ↦ (stdCyclePerm π x).val) ha_eq).trans h
        have hb_val : (stdCyclePerm π b).val = b.val - (j - 1) + 1 := by
          have h := hπ.2 (b.val - (j - 1)) hb_lt
          simpa only [Fin.val_mk] using (congrArg (fun x ↦ (stdCyclePerm π x).val) hb_eq).trans h
        have : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba
        have : a.val < b.val := hab; omega
  · intro h a b c hab hbc ⟨hba, hac⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, a.pos⟩ := Fin.ext ha0
      rw [ha_eq, stdCyclePerm_zero_apply] at hba
      have : (stdCyclePerm (contractTailAfterTwo hj hjn hπ) b).val < 0 := hba; omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have hb_pos : 0 < b.val := by have : a.val < b.val := hab; omega
      have hc_pos : 0 < c.val := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
      rw [Fin.lt_def, val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ hb_pos,
        val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ ha_pos] at hba
      rw [Fin.lt_def, val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ ha_pos,
        val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ hc_pos] at hac
      refine h ⟨a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩
        ⟨c.val, by have := c.isLt; omega⟩ hab hbc
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Explicit one-line entries of `π` when `HasIncreasingTailAfterTwo j π` (`m = n - j + 1`). -/
theorem oneLine_of_hasIncreasingTailAfterTwo {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π) :
    let m := n - j + 1
    let π' := contractTailAfterTwo hj hjn hπ
    (∀ (x : ℕ) (_ : 1 ≤ x) (_ : x < m), (π ⟨x, by omega⟩).val = x + 1) ∧
    (π ⟨m, by omega⟩).val = 0 ∧
    (π (stdCyclePerm π ⟨j - 2, by omega⟩)).val = 1 ∧
    (π' ⟨0, by omega⟩).val = (π ⟨0, by omega⟩).val - m ∧
    (∀ (u : ℕ) (_ : 1 ≤ u) (huj : u < j - 1),
      (π' ⟨u, huj⟩).val =
        if u + m = (stdCyclePerm π ⟨j - 2, by omega⟩).val then 0
        else (π ⟨u + m, by omega⟩).val - m) := by
  intro m π'
  have hcyc : IsCyclicPerm π := hπ.1
  have hcyc' : IsCyclicPerm π' := isCyclicPerm_contractTailAfterTwo hj hjn hπ
  have htail_step : ∀ (x : ℕ) (_ : 1 ≤ x) (_ : x < m), (π ⟨x, by omega⟩).val = x + 1 := by
    intro x hx1 hxm
    have h1 : stdCyclePerm π ⟨j - 1 + (x - 1), by omega⟩ = ⟨x, by omega⟩ :=
      Fin.ext (by rw [hπ.2 (x - 1) (by omega)]; dsimp; omega)
    rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp [m] at hxm ⊢; omega)]
    have heq_idx : (⟨j - 1 + (x - 1) + 1, by omega⟩ : Fin n) = ⟨j - 1 + x, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq_idx, hπ.2 x (by omega)]
  have htail_last : (π ⟨m, by omega⟩).val = 0 := by
    have h1 : stdCyclePerm π ⟨j - 1 + (m - 1), by omega⟩ = ⟨m, by omega⟩ :=
      Fin.ext (by rw [hπ.2 (m - 1) (by dsimp [m]; omega)]; dsimp [m])
    rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp [m]; omega),
      stdCyclePerm_zero_apply]
  have hcj2 : (π (stdCyclePerm π ⟨j - 2, by omega⟩)).val = 1 := by
    rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
    have heq_idx : (⟨j - 2 + 1, by omega⟩ : Fin n) = ⟨j - 1 + 0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq_idx, hπ.2 0 (by omega)]
  have h0_eq : (π' ⟨0, by omega⟩).val = (π ⟨0, by omega⟩).val - m := by
    rw [← stdCyclePerm_one_apply hcyc (by omega), ← stdCyclePerm_one_apply hcyc' (by omega)]
    exact val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ (by dsimp; omega)
  refine ⟨htail_step, htail_last, hcj2, h0_eq, fun u hu1 huj ↦ ?_⟩
  obtain ⟨k, hk⟩ := (stdCyclePerm π').surjective ⟨u, huj⟩
  have hk_ne0 : k.val ≠ 0 := fun hk0 ↦ by
    have hk_eq : k = ⟨0, k.pos⟩ := Fin.ext hk0
    rw [hk_eq, stdCyclePerm_zero_apply] at hk
    have : 0 = u := congrArg Fin.val hk; omega
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk_ne0
  have hku_val : (stdCyclePerm π ⟨k.val, by have := k.isLt; omega⟩).val = u + m := by
    have h1 := val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ hk_pos
    have h2 : (stdCyclePerm π' k).val = u := congrArg Fin.val hk
    have hge := hπ.val_before hj hjn (i := ⟨k.val, by have := k.isLt; omega⟩)
      (by dsimp; omega) k.isLt
    dsimp [π', m] at h1 h2 ⊢; omega
  have hku : stdCyclePerm π ⟨k.val, by have := k.isLt; omega⟩ = ⟨u + m, by dsimp [m]; omega⟩ :=
    Fin.ext hku_val
  rw [← hk, apply_stdCyclePerm hcyc']
  by_cases hklast : k.val = j - 2
  · have hk_eq_j2 : (⟨k.val, by have := k.isLt; omega⟩ : Fin n) = ⟨j - 2, by omega⟩ :=
      Fin.ext hklast
    have hum_eq : u + m = (stdCyclePerm π ⟨j - 2, by omega⟩).val := by rw [← hk_eq_j2, hku_val]
    rw [ite_eq_left hum_eq, finRotate_of_val_last (by omega), stdCyclePerm_zero_apply]
  · have hk_lt : k.val < j - 2 := by have := k.isLt; omega
    have hum_ne : u + m ≠ (stdCyclePerm π ⟨j - 2, by omega⟩).val := fun heq ↦ by
      have hinj := (stdCyclePerm π).injective (Fin.ext (hku_val.trans heq))
      have : k.val = j - 2 := congrArg Fin.val hinj; omega
    rw [ite_eq_right hum_ne, finRotate_of_val_lt (by omega),
      val_stdCyclePerm_contractTailAfterTwo_pos hj hjn hπ (by dsimp; omega),
      ← hku, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]

/-- Full one-line equivalence characterizing permutations with an increasing tail after `2`. -/
theorem oneLine_contractTailAfterTwo_iff {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π) (ω : Equiv.Perm (Fin n)) :
    let m := n - j + 1
    let π' := contractTailAfterTwo hj hjn hπ
    (ω = π) ↔
      ((∀ (x : ℕ) (_ : 1 ≤ x) (_ : x < m), (ω ⟨x, by omega⟩).val = x + 1) ∧
       (ω ⟨m, by omega⟩).val = 0 ∧
       (ω (stdCyclePerm π ⟨j - 2, by omega⟩)).val = 1 ∧
       (π' ⟨0, by omega⟩).val = (ω ⟨0, by omega⟩).val - m ∧
       (∀ (u : ℕ) (_ : 1 ≤ u) (huj : u < j - 1),
         (π' ⟨u, huj⟩).val =
           if u + m = (stdCyclePerm π ⟨j - 2, by omega⟩).val then 0
           else (ω ⟨u + m, by omega⟩).val - m)) := by
  intro m π'
  have hfwd := oneLine_of_hasIncreasingTailAfterTwo hj hjn hπ
  refine ⟨fun h ↦ by subst h; exact hfwd, ?_⟩
  dsimp only at hfwd
  rintro ⟨hω_step, hω_last, hω_cj2, hω_0, hω_u⟩
  rcases hfwd with ⟨hπ_step, hπ_last, hπ_cj2, hπ_0, hπ_u⟩
  have hcj2_ge := hπ.val_before hj hjn (i := ⟨j - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have htaken_of : ∀ (τp : Equiv.Perm (Fin n)),
      (∀ (x : ℕ) (_ : 1 ≤ x) (_ : x < m), (τp ⟨x, by omega⟩).val = x + 1) →
      (τp ⟨m, by omega⟩).val = 0 →
      (τp (stdCyclePerm π ⟨j - 2, by omega⟩)).val = 1 →
      ∀ x : Fin n, (x.val = 0 ∨ (m < x.val ∧ x.val ≠ (stdCyclePerm π ⟨j - 2, by omega⟩).val)) →
        m + 1 ≤ (τp x).val := by
    intro τp hs hl hcj x hx; by_contra hlt
    rcases eq_or_lt_of_le (Nat.zero_le (τp x).val) with h0 | hpos
    · have : x.val = m := congrArg Fin.val (τp.injective (Fin.ext (h0.symm.trans hl.symm)))
      rcases hx with hx0 | ⟨hxm, _⟩ <;> omega
    · by_cases hv1 : (τp x).val = 1
      · have : x.val = (stdCyclePerm π ⟨j - 2, by omega⟩).val :=
          congrArg Fin.val (τp.injective (Fin.ext (hv1.trans hcj.symm)))
        rcases hx with hx0 | ⟨_, hne⟩
        · dsimp [m] at *; omega
        · exact hne this
      · have hy : (τp ⟨(τp x).val - 1, by omega⟩).val = (τp x).val := by
          rw [hs ((τp x).val - 1) (by omega) (by omega)]; omega
        have : x.val = (τp x).val - 1 := congrArg Fin.val (τp.injective (Fin.ext hy.symm))
        rcases hx with hx0 | ⟨hxm, _⟩ <;> omega
  ext x
  by_cases hx0 : x.val = 0
  · have hge1 := htaken_of ω hω_step hω_last hω_cj2 ⟨0, by omega⟩ (Or.inl rfl)
    have hge2 := htaken_of π hπ_step hπ_last hπ_cj2 ⟨0, by omega⟩ (Or.inl rfl)
    have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx_eq]
    dsimp [π', m] at hω_0 hπ_0 hge1 hge2; omega
  · by_cases hxm : x.val < m
    · have hx_eq : x = ⟨x.val, x.isLt⟩ := rfl
      rw [hx_eq, hω_step x.val (by omega) hxm, hπ_step x.val (by omega) hxm]
    · by_cases hxeq_m : x.val = m
      · have hx_eq : x = ⟨m, by omega⟩ := Fin.ext hxeq_m
        rw [hx_eq, hω_last, hπ_last]
      · by_cases hxcj : x.val = (stdCyclePerm π ⟨j - 2, by omega⟩).val
        · have hx_eq : x = stdCyclePerm π ⟨j - 2, by omega⟩ := Fin.ext hxcj
          rw [hx_eq, hω_cj2, hπ_cj2]
        · let u := x.val - m
          have hu1 : 1 ≤ u := by dsimp [u]; omega
          have huj : u < j - 1 := by dsimp [u, m]; have := x.isLt; omega
          have hum_ne : u + m ≠ (stdCyclePerm π ⟨j - 2, by omega⟩).val := by dsimp [u]; omega
          have hum_ne' : u + (n - j + 1) ≠ (stdCyclePerm π ⟨j - 2, by omega⟩).val := hum_ne
          have hu_ω := hω_u u hu1 huj
          have hu_π := hπ_u u hu1 huj
          rw [ite_eq_right hum_ne] at hu_ω
          rw [ite_eq_right hum_ne'] at hu_π
          have hx_eq : (⟨u + m, by omega⟩ : Fin n) = x := Fin.ext (by dsimp [u]; omega)
          have hx_eq' : (⟨u + (n - j + 1), by omega⟩ : Fin n) = x := hx_eq
          rw [hx_eq] at hu_ω; rw [hx_eq'] at hu_π
          have hge1 := htaken_of ω hω_step hω_last hω_cj2 x (Or.inr ⟨by omega, hxcj⟩)
          have hge2 := htaken_of π hπ_step hπ_last hπ_cj2 x (Or.inr ⟨by omega, hxcj⟩)
          dsimp [π', m] at hu_ω hu_π hge1 hge2; omega

/-- For any pattern `σ` with `IsEndingWith21 σ`,
`(contractTailAfterTwo hj hjn hπ).AvoidsPattern σ ↔ π.AvoidsPattern σ`. -/
theorem avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21 {n j : ℕ}
    (hj : 2 < j) (hjn : j ≤ n) {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π)
    {σ : PatternPerm} (hσ : IsEndingWith21 σ) :
    (contractTailAfterTwo hj hjn hπ).AvoidsPattern σ ↔ π.AvoidsPattern σ := by
  have heq_len : n - (n - j + 1) = j - 1 := by omega
  rcases oneLine_of_hasIncreasingTailAfterTwo hj hjn hπ with
    ⟨hstep, hlast, hcj2, h0, hu⟩
  let cj := (stdCyclePerm π ⟨j - 2, by omega⟩).val
  have hcj_gt : n - j + 1 < cj := by
    have := hπ.val_before hj hjn (i := ⟨j - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    dsimp [cj]; omega
  have hcj_lt : cj < n := (stdCyclePerm π ⟨j - 2, by omega⟩).isLt
  let embCongr : Fin (n - (n - j + 1)) ≃ Fin (j - 1) := finCongr heq_len
  let π'_cast : Equiv.Perm (Fin (n - (n - j + 1))) :=
    Equiv.permCongr embCongr.symm (contractTailAfterTwo hj hjn hπ)
  have hcast_avoids :
      π'_cast.AvoidsPattern σ ↔ (contractTailAfterTwo hj hjn hπ).AvoidsPattern σ := by
    rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, not_iff_not,
      Equiv.Perm.containsPattern_iff_exists_orderEmbedding,
      Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    let eFin : Fin (n - (n - j + 1)) ↪o Fin (j - 1) := OrderEmbedding.ofStrictMono embCongr
      (fun a b hab ↦ Fin.lt_def.mpr (by dsimp [embCongr]; exact hab))
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans eFin, fun a b ↦ ?_⟩
      change (contractTailAfterTwo hj hjn hπ) (embCongr (e a)) <
        (contractTailAfterTwo hj hjn hπ) (embCongr (e b)) ↔ σ.perm a < σ.perm b
      have h1 := he a b
      dsimp [π'_cast] at h1
      change embCongr.symm ((contractTailAfterTwo hj hjn hπ) (embCongr (e a))) <
        embCongr.symm ((contractTailAfterTwo hj hjn hπ) (embCongr (e b))) ↔
        σ.perm a < σ.perm b at h1
      rw [Fin.lt_def, Fin.lt_def] at h1 ⊢
      exact h1
    · rintro ⟨e, he⟩
      let e' : Fin σ.size ↪o Fin (n - (n - j + 1)) := OrderEmbedding.ofStrictMono
        (fun s ↦ embCongr.symm (e s))
        (fun a b hab ↦ Fin.lt_def.mpr (by dsimp [embCongr]; exact e.strictMono hab))
      refine ⟨e', fun a b ↦ ?_⟩
      have h1 := he a b
      dsimp [π'_cast, e']
      change embCongr.symm ((contractTailAfterTwo hj hjn hπ) (embCongr (embCongr.symm (e a)))) <
        embCongr.symm ((contractTailAfterTwo hj hjn hπ) (embCongr (embCongr.symm (e b)))) ↔
        σ.perm a < σ.perm b
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.lt_def, Fin.lt_def]
      exact h1
  rw [← hcast_avoids]
  refine avoidsPattern_of_stepBlock_and_isEndingWith21 (m := n - j + 1) (cj := cj)
    (by omega) (by omega) hcj_gt hcj_lt hstep hlast hcj2 ?_ ?_ hσ
  · dsimp [π'_cast, embCongr]; exact h0
  · intro u hu1 huj
    dsimp [π'_cast, embCongr]
    exact hu u hu1 (by omega)

/-- Tail-contraction avoidance equivalence for `{τ, perm4321}` when `IsEndingWith21 τ`. -/
theorem avoidsPattern_pair_contractTailAfterTwo_iff {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π)
    {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    ((contractTailAfterTwo hj hjn hπ).AvoidsPattern τ ∧
      (contractTailAfterTwo hj hjn hπ).AvoidsPattern perm4321) ↔
      (π.AvoidsPattern τ ∧ π.AvoidsPattern perm4321) :=
  and_congr (avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21 hj hjn hπ hτ)
    (avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21 hj hjn hπ isEndingWith21_perm4321)

end TailContraction

section PrefixContraction

/-- Predicate expressing that `π : Equiv.Perm (Fin n)` (`3 ≤ r ≤ n`) is cyclic, has value `1`
(1-based $2$) at 0-based cycle position `r - 1`, and has the consecutive increasing prefix
`m + 2, ..., n` (0-based `m + 1 .. n - 1`, where `m = n - r + 1`) at positions `1 .. r - 2`:
`(stdCyclePerm π ⟨k, hk⟩).val = m + k`. -/
def HasIncreasingPrefixBeforeTwo {n : ℕ} (r : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  IsCyclicPerm π ∧ ∃ (_ : 3 ≤ r) (_ : r ≤ n),
    (stdCyclePerm π ⟨r - 1, by omega⟩).val = 1 ∧
    ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k < r - 1),
      (stdCyclePerm π ⟨k, by omega⟩).val = n - r + 1 + k

theorem hasIncreasingPrefixBeforeTwo_def {n : ℕ} (r : ℕ) (π : Equiv.Perm (Fin n)) :
    HasIncreasingPrefixBeforeTwo r π ↔
      IsCyclicPerm π ∧ ∃ (_ : 3 ≤ r) (_ : r ≤ n),
        (stdCyclePerm π ⟨r - 1, by omega⟩).val = 1 ∧
        ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k < r - 1),
          (stdCyclePerm π ⟨k, by omega⟩).val = n - r + 1 + k :=
  Iff.rfl

/-- Every permutation satisfying `HasIncreasingPrefixBeforeTwo r π` is cyclic. -/
theorem HasIncreasingPrefixBeforeTwo.isCyclicPerm {n r : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasIncreasingPrefixBeforeTwo r π) : IsCyclicPerm π := h.1

/-- Cycle entries after position `r - 1` under `HasIncreasingPrefixBeforeTwo r π` lie in
`2 .. n - r + 1`. -/
theorem HasIncreasingPrefixBeforeTwo.val_after {n r : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasIncreasingPrefixBeforeTwo r π) {i : Fin n} (hir : r - 1 < i.val) :
    2 ≤ (stdCyclePerm π i).val ∧ (stdCyclePerm π i).val ≤ n - r + 1 := by
  rcases h with ⟨_, hr3, hrn, hrval, hpref⟩
  have hne0 : (stdCyclePerm π i).val ≠ 0 := fun h0 ↦ by
    have heq := (stdCyclePerm π).injective
      (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply i.pos π)).symm))
    have : i.val = 0 := congrArg Fin.val heq; omega
  have hne1 : (stdCyclePerm π i).val ≠ 1 := fun h1 ↦ by
    have heq := (stdCyclePerm π).injective (Fin.ext (h1.trans hrval.symm))
    have : i.val = r - 1 := congrArg Fin.val heq; omega
  refine ⟨by omega, ?_⟩
  by_contra hgt
  let k := (stdCyclePerm π i).val - (n - r + 1)
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkr : k < r - 1 := by dsimp [k]; have := (stdCyclePerm π i).isLt; omega
  have hv : (stdCyclePerm π ⟨k, by omega⟩).val = (stdCyclePerm π i).val := by
    rw [hpref k hk1 hkr]; dsimp [k]; omega
  have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext hv))
  dsimp at hinj; omega

/-- Contract the increasing prefix `(m + 2, ..., n, 2)` (`m = n - r + 1`, `3 ≤ r ≤ n`) of
`π = (1, m + 2, ..., n, 2, c_{r+1}, ..., c_n)` into `π' = (1, c_{r+1} - 1, ..., c_n - 1)` on
`Fin m`. Note this works for `3 ≤ r < n` (`m ≥ 2`), and at `r = n` gives `1` on `Fin 1`. -/
def contractPrefixBeforeTwo {n r : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasIncreasingPrefixBeforeTwo r π) : Equiv.Perm (Fin (n - r + 1)) :=
  have hr3 : 3 ≤ r := hπ.2.1
  have hrn : r ≤ n := hπ.2.2.1
  let toF : Fin (n - r + 1) → Fin (n - r + 1) := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else ⟨(stdCyclePerm π ⟨r - 1 + i.val, by have := i.isLt; omega⟩).val - 1, by
      have := hπ.val_after (i := ⟨r - 1 + i.val, by have := i.isLt; omega⟩) (by dsimp; omega)
      omega⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have hv := congrArg Fin.val hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · have hb_ge := hπ.val_after (i := ⟨r - 1 + b.val, by have := b.isLt; omega⟩) (by dsimp; omega)
      dsimp [toF] at hv; rw [dite_eq_left ha0, dite_eq_right hb0] at hv
      dsimp at hv; omega
    · have ha_ge := hπ.val_after (i := ⟨r - 1 + a.val, by have := a.isLt; omega⟩) (by dsimp; omega)
      dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_left hb0] at hv
      dsimp at hv; omega
    · have ha_ge := hπ.val_after (i := ⟨r - 1 + a.val, by have := a.isLt; omega⟩) (by dsimp; omega)
      have hb_ge := hπ.val_after (i := ⟨r - 1 + b.val, by have := b.isLt; omega⟩) (by dsimp; omega)
      dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_right hb0] at hv
      dsimp at hv
      have heq_val :
          (stdCyclePerm π ⟨r - 1 + a.val, by have := a.isLt; omega⟩).val =
          (stdCyclePerm π ⟨r - 1 + b.val, by have := b.isLt; omega⟩).val := by omega
      have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext heq_val))
      dsimp at hinj; exact Fin.ext (by omega)
  permOfStdCycle (permOfInj toF htoF_inj)

@[simp] theorem isCyclicPerm_contractPrefixBeforeTwo {n r : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasIncreasingPrefixBeforeTwo r π) : IsCyclicPerm (contractPrefixBeforeTwo hπ) :=
  isCyclicPerm_permOfStdCycle _

/-- Standard cycle entries of `contractPrefixBeforeTwo hπ` at positive indices `i.val > 0`. -/
theorem val_stdCyclePerm_contractPrefixBeforeTwo_pos {n r : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : HasIncreasingPrefixBeforeTwo r π) {i : Fin (n - r + 1)} (hi0 : 0 < i.val) :
    (stdCyclePerm (contractPrefixBeforeTwo hπ) i).val =
      (stdCyclePerm π ⟨r - 1 + i.val, by
        have := hπ.2.1; have := hπ.2.2.1; have := i.isLt; omega⟩).val - 1 := by
  have hr3 : 3 ≤ r := hπ.2.1
  have hrn : r ≤ n := hπ.2.2.1
  have hne : i.val ≠ 0 := by omega
  unfold contractPrefixBeforeTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
  exact congrArg Fin.val (dite_eq_right hne)

/-- Inverse construction expanding `π' : Equiv.Perm (Fin (n - r + 1))` into
`π = (1, m + 2, ..., n, 2, c'_2 + 1, ..., c'_m + 1)` (`m = n - r + 1`, `3 ≤ r ≤ n`). -/
def expandPrefixBeforeTwo (n r : ℕ) (hr3 : 3 ≤ r) (hrn : r ≤ n)
    (π' : Equiv.Perm (Fin (n - r + 1))) : Equiv.Perm (Fin n) :=
  let toF : Fin n → Fin n := fun i ↦
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else if hir : i.val < r - 1 then ⟨n - r + 1 + i.val, by omega⟩
    else if hi2 : i.val = r - 1 then ⟨1, by omega⟩
    else ⟨(stdCyclePerm π' ⟨i.val - (r - 1), by have := i.isLt; omega⟩).val + 1, by
      have := (stdCyclePerm π' ⟨i.val - (r - 1), by have := i.isLt; omega⟩).isLt; omega⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    have hv := congrArg Fin.val hab
    have hge : ∀ u : Fin n, u.val ≠ 0 → ¬ u.val < r - 1 → u.val ≠ r - 1 →
        1 ≤ (stdCyclePerm π' ⟨u.val - (r - 1), by have := u.isLt; omega⟩).val := fun u _ _ hu2 ↦ by
      have hne0 : (stdCyclePerm π' ⟨u.val - (r - 1),
          by have := u.isLt; omega⟩).val ≠ 0 := fun h0 ↦ by
        have heq := (stdCyclePerm π').injective
          (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply (by omega) π')).symm))
        have : u.val - (r - 1) = 0 := congrArg Fin.val heq; omega
      omega
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · by_cases hbr : b.val < r - 1
      · dsimp [toF] at hv; rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_left hbr] at hv
        dsimp at hv; omega
      · by_cases hb2 : b.val = r - 1
        · dsimp [toF] at hv
          rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_right hbr, dite_eq_left hb2] at hv
          dsimp at hv; omega
        · dsimp [toF] at hv
          rw [dite_eq_left ha0, dite_eq_right hb0, dite_eq_right hbr, dite_eq_right hb2] at hv
          dsimp at hv; omega
    · by_cases har : a.val < r - 1
      · dsimp [toF] at hv; rw [dite_eq_right ha0, dite_eq_left har, dite_eq_left hb0] at hv
        dsimp at hv; omega
      · by_cases ha2 : a.val = r - 1
        · dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_left ha2, dite_eq_left hb0] at hv
          dsimp at hv; omega
        · dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_right ha2, dite_eq_left hb0] at hv
          dsimp at hv; omega
    · by_cases har : a.val < r - 1 <;> by_cases hbr : b.val < r - 1
      · dsimp [toF] at hv
        rw [dite_eq_right ha0, dite_eq_left har, dite_eq_right hb0, dite_eq_left hbr] at hv
        dsimp at hv; exact Fin.ext (by omega)
      · by_cases hb2 : b.val = r - 1
        · dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_left har, dite_eq_right hb0, dite_eq_right hbr,
            dite_eq_left hb2] at hv
          dsimp at hv; omega
        · have := (stdCyclePerm π' ⟨b.val - (r - 1), by have := b.isLt; omega⟩).isLt
          dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_left har, dite_eq_right hb0, dite_eq_right hbr,
            dite_eq_right hb2] at hv
          dsimp at hv; omega
      · by_cases ha2 : a.val = r - 1
        · dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_left ha2, dite_eq_right hb0,
            dite_eq_left hbr] at hv
          dsimp at hv; omega
        · have := (stdCyclePerm π' ⟨a.val - (r - 1), by have := a.isLt; omega⟩).isLt
          dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_right ha2, dite_eq_right hb0,
            dite_eq_left hbr] at hv
          dsimp at hv; omega
      · by_cases ha2 : a.val = r - 1 <;> by_cases hb2 : b.val = r - 1
        · exact Fin.ext (ha2.trans hb2.symm)
        · have := hge b hb0 hbr hb2
          dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_left ha2, dite_eq_right hb0,
            dite_eq_right hbr, dite_eq_right hb2] at hv
          dsimp at hv; omega
        · have := hge a ha0 har ha2
          dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_right ha2, dite_eq_right hb0,
            dite_eq_right hbr, dite_eq_left hb2] at hv
          dsimp at hv; omega
        · dsimp [toF] at hv
          rw [dite_eq_right ha0, dite_eq_right har, dite_eq_right ha2, dite_eq_right hb0,
            dite_eq_right hbr, dite_eq_right hb2] at hv
          dsimp at hv
          have heq_val : (stdCyclePerm π' ⟨a.val - (r - 1), by have := a.isLt; omega⟩).val =
              (stdCyclePerm π' ⟨b.val - (r - 1), by have := b.isLt; omega⟩).val := by omega
          have hinj := congrArg Fin.val ((stdCyclePerm π').injective (Fin.ext heq_val))
          dsimp at hinj; exact Fin.ext (by omega)
  permOfStdCycle (permOfInj toF htoF_inj)

/-- Expanding any `π'` via `expandPrefixBeforeTwo` satisfies `HasIncreasingPrefixBeforeTwo r`. -/
theorem hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r ≤ n)
    (π' : Equiv.Perm (Fin (n - r + 1))) :
    HasIncreasingPrefixBeforeTwo r (expandPrefixBeforeTwo n r hr3 hrn π') := by
  refine ⟨isCyclicPerm_permOfStdCycle _, hr3, hrn, ?_, fun k hk1 hkr ↦ ?_⟩
  · unfold expandPrefixBeforeTwo
    rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
    have h1 : r - 1 ≠ 0 := by omega
    have h2 : ¬ r - 1 < r - 1 := by omega
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left rfl]
  · unfold expandPrefixBeforeTwo
    rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl)]
    have hk0 : k ≠ 0 := by omega
    rw [dite_eq_right hk0, dite_eq_left hkr]

@[simp] theorem val_stdCyclePerm_expandPrefixBeforeTwo_after {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r ≤ n)
    (π' : Equiv.Perm (Fin (n - r + 1))) {i : Fin n} (hir : r - 1 < i.val) :
    (stdCyclePerm (expandPrefixBeforeTwo n r hr3 hrn π') i).val =
      (stdCyclePerm π' ⟨i.val - (r - 1), by have := i.isLt; omega⟩).val + 1 := by
  have hne0 : i.val ≠ 0 := by omega
  have hnr : ¬ i.val < r - 1 := by omega
  have hne2 : i.val ≠ r - 1 := by omega
  unfold expandPrefixBeforeTwo
  rw [stdCyclePerm_permOfStdCycle_permOfInj _ _ (fun _ ↦ dite_eq_left rfl),
    dite_eq_right hne0, dite_eq_right hnr, dite_eq_right hne2]

/-- Canonical bijection between cyclic permutations of `Fin n` with prefix `(1, m + 2, ..., n, 2)`
(`m = n - r + 1`, `3 ≤ r ≤ n`) and cyclic permutations of `Fin m`. -/
def prefixBeforeTwoEquiv (n r : ℕ) (hr3 : 3 ≤ r) (hrn : r ≤ n) :
    {π : Equiv.Perm (Fin n) // HasIncreasingPrefixBeforeTwo r π} ≃
      {π' : Equiv.Perm (Fin (n - r + 1)) // IsCyclicPerm π'} where
  toFun π := ⟨contractPrefixBeforeTwo π.2, isCyclicPerm_contractPrefixBeforeTwo π.2⟩
  invFun π' := ⟨expandPrefixBeforeTwo n r hr3 hrn π'.1,
    hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn π'.1⟩
  left_inv π := Subtype.ext <| by
    dsimp only
    have hcyc1 := (hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn
      (contractPrefixBeforeTwo π.2)).1
    have hcyc2 := π.2.1
    suffices hstd : stdCyclePerm (expandPrefixBeforeTwo n r hr3 hrn (contractPrefixBeforeTwo π.2)) =
        stdCyclePerm π.1 by
      exact (permOfStdCycle_stdCyclePerm hcyc1).symm.trans
        (congrArg permOfStdCycle hstd |>.trans (permOfStdCycle_stdCyclePerm hcyc2))
    ext i
    rcases π.2 with ⟨_, _, _, hrval, hpref⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
    · by_cases hir : i.val < r - 1
      · have hi_eq : i = ⟨i.val, i.isLt⟩ := rfl
        rw [hi_eq, (hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn _).2.2.2.2
          i.val (by omega) hir, hpref i.val (by omega) hir]
      · by_cases hi2 : i.val = r - 1
        · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext hi2
          rw [hi_eq, (hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn _).2.2.2.1, hrval]
        · have hir_gt : r - 1 < i.val := by omega
          rw [val_stdCyclePerm_expandPrefixBeforeTwo_after hr3 hrn _ hir_gt,
            val_stdCyclePerm_contractPrefixBeforeTwo_pos π.2 (by dsimp; omega)]
          have hge := π.2.val_after hir_gt
          have heq_idx : (⟨r - 1 + (i.val - (r - 1)), by have := i.isLt; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rw [heq_idx]; omega
  right_inv π' := Subtype.ext <| by
    dsimp only
    have hcyc1 := isCyclicPerm_contractPrefixBeforeTwo
      (hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn π'.1)
    suffices hstd : stdCyclePerm (contractPrefixBeforeTwo
        (hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn π'.1)) =
        stdCyclePerm π'.1 by
      exact (permOfStdCycle_stdCyclePerm hcyc1).symm.trans
        (congrArg permOfStdCycle hstd |>.trans (permOfStdCycle_stdCyclePerm π'.2))
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi_eq, stdCyclePerm_zero_apply, stdCyclePerm_zero_apply]
    · rw [val_stdCyclePerm_contractPrefixBeforeTwo_pos _ (Nat.pos_of_ne_zero hi0),
        val_stdCyclePerm_expandPrefixBeforeTwo_after hr3 hrn π'.1 (by dsimp; omega)]
      have hi_eq : (⟨r - 1 + i.val - (r - 1), by have := i.isLt; omega⟩ : Fin (n - r + 1)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hi_eq]; omega

@[simp] theorem prefixBeforeTwoEquiv_apply {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r ≤ n)
    (π : {π : Equiv.Perm (Fin n) // HasIncreasingPrefixBeforeTwo r π}) :
    ((prefixBeforeTwoEquiv n r hr3 hrn π : Equiv.Perm (Fin (n - r + 1)))) =
      contractPrefixBeforeTwo π.2 := rfl

@[simp] theorem prefixBeforeTwoEquiv_symm_apply {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r ≤ n)
    (π' : {π' : Equiv.Perm (Fin (n - r + 1)) // IsCyclicPerm π'}) :
    (((prefixBeforeTwoEquiv n r hr3 hrn).symm π' : Equiv.Perm (Fin n))) =
      expandPrefixBeforeTwo n r hr3 hrn π'.1 := rfl

/-- `stdCyclePerm π` avoids `213` iff `stdCyclePerm (contractPrefixBeforeTwo hπ)` avoids `213`. -/
theorem avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff {n r : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingPrefixBeforeTwo r π) :
    (stdCyclePerm (contractPrefixBeforeTwo hπ)).AvoidsPattern PatternPerm.perm213 ↔
      (stdCyclePerm π).AvoidsPattern PatternPerm.perm213 := by
  rcases hπ with ⟨hcyc, hr3, hrn, hrval, hpref⟩
  have hπ' : HasIncreasingPrefixBeforeTwo r π := ⟨hcyc, hr3, hrn, hrval, hpref⟩
  rw [Equiv.Perm.avoidsPattern_perm213_iff, Equiv.Perm.avoidsPattern_perm213_iff]
  constructor
  · intro h a b c hab hbc ⟨hba, hac⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, a.pos⟩ := Fin.ext ha0
      rw [ha_eq, stdCyclePerm_zero_apply] at hba
      have : (stdCyclePerm π b).val < 0 := hba; omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      by_cases har : a.val < r - 1
      · have ha_eq : a = ⟨a.val, a.isLt⟩ := rfl
        have ha_val : (stdCyclePerm π a).val = n - r + 1 + a.val := by
          rw [ha_eq]; exact hpref a.val ha_pos har
        by_cases hbr : b.val < r - 1
        · have hb_eq : b = ⟨b.val, b.isLt⟩ := rfl
          have hb_val : (stdCyclePerm π b).val = n - r + 1 + b.val := by
            rw [hb_eq]; exact hpref b.val (by have : a.val < b.val := hab; omega) hbr
          have : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba
          have : a.val < b.val := hab; omega
        · by_cases hcr : c.val < r - 1
          · have : b.val < c.val := hbc; omega
          · by_cases hc2 : c.val = r - 1
            · have hc_eq : c = ⟨r - 1, by omega⟩ := Fin.ext hc2
              have hc_val : (stdCyclePerm π c).val = 1 := by rw [hc_eq, hrval]
              have : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac; omega
            · have hc_lt := (hπ'.val_after (i := c) (by omega)).2
              have : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac; omega
      · by_cases ha2 : a.val = r - 1
        · have ha_eq : a = ⟨r - 1, by omega⟩ := Fin.ext ha2
          have ha_val : (stdCyclePerm π a).val = 1 := by rw [ha_eq, hrval]
          have hb_ge := (hπ'.val_after (i := b) (by have : a.val < b.val := hab; omega)).1
          have : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba; omega
        · have ha_gt : r - 1 < a.val := by omega
          have hb_gt : r - 1 < b.val := by have : a.val < b.val := hab; omega
          have hc_gt : r - 1 < c.val := by have : b.val < c.val := hbc; omega
          refine h ⟨a.val - (r - 1), by have := a.isLt; omega⟩
            ⟨b.val - (r - 1), by have := b.isLt; omega⟩
            ⟨c.val - (r - 1), by have := c.isLt; omega⟩
            (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
            (Fin.lt_def.mpr (by dsimp; have : b.val < c.val := hbc; omega)) ⟨?_, ?_⟩
          · rw [Fin.lt_def, val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' (by dsimp; omega),
              val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' (by dsimp; omega)]
            have ha_eq : (⟨r - 1 + (a.val - (r - 1)), by have := a.isLt; omega⟩ : Fin n) = a :=
              Fin.ext (by dsimp; omega)
            have hb_eq : (⟨r - 1 + (b.val - (r - 1)), by have := b.isLt; omega⟩ : Fin n) = b :=
              Fin.ext (by dsimp; omega)
            rw [ha_eq, hb_eq]
            have := (hπ'.val_after ha_gt).1; have := (hπ'.val_after hb_gt).1
            have : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba; omega
          · rw [Fin.lt_def, val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' (by dsimp; omega),
              val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' (by dsimp; omega)]
            have ha_eq : (⟨r - 1 + (a.val - (r - 1)), by have := a.isLt; omega⟩ : Fin n) = a :=
              Fin.ext (by dsimp; omega)
            have hc_eq : (⟨r - 1 + (c.val - (r - 1)), by have := c.isLt; omega⟩ : Fin n) = c :=
              Fin.ext (by dsimp; omega)
            rw [ha_eq, hc_eq]
            have := (hπ'.val_after ha_gt).1; have := (hπ'.val_after hc_gt).1
            have : (stdCyclePerm π a).val < (stdCyclePerm π c).val := hac; omega
  · intro h a b c hab hbc ⟨hba, hac⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, a.pos⟩ := Fin.ext ha0
      rw [ha_eq, stdCyclePerm_zero_apply] at hba
      have : (stdCyclePerm (contractPrefixBeforeTwo hπ') b).val < 0 := hba; omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have hb_pos : 0 < b.val := by have : a.val < b.val := hab; omega
      have hc_pos : 0 < c.val := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
      rw [Fin.lt_def, val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' hb_pos,
        val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' ha_pos] at hba
      rw [Fin.lt_def, val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' ha_pos,
        val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' hc_pos] at hac
      have ha_lt : r - 1 + a.val < n := by have := a.isLt; omega
      have hb_lt : r - 1 + b.val < n := by have := b.isLt; omega
      have hc_lt : r - 1 + c.val < n := by have := c.isLt; omega
      refine h ⟨r - 1 + a.val, ha_lt⟩ ⟨r - 1 + b.val, hb_lt⟩ ⟨r - 1 + c.val, hc_lt⟩
        (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
        (Fin.lt_def.mpr (by dsimp; have : b.val < c.val := hbc; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Explicit one-line entries of `π` when `HasIncreasingPrefixBeforeTwo r π` (`3 ≤ r < n`,
`m = n - r + 1 ≥ 2`): `(π 0).val = m + 1`, `(π ⟨x, _⟩).val = x + 1` for `m + 1 ≤ x < n - 1`,
`(π ⟨n - 1, _⟩).val = 1`, `(π (stdCyclePerm π ⟨n - 1, _⟩)).val = 0`, and
`contractPrefixBeforeTwo hπ` matches `(π (x + 1)).val - 1` on `0 .. m - 1` (with `0` at `c_n - 1`).
-/
theorem oneLine_of_hasIncreasingPrefixBeforeTwo {n r : ℕ} (hrn : r < n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingPrefixBeforeTwo r π) :
    let m := n - r + 1
    let π' := contractPrefixBeforeTwo hπ
    (π ⟨0, by have := hπ.2.1; omega⟩).val = m + 1 ∧
    (∀ (x : ℕ) (_ : m + 1 ≤ x) (_ : x < n - 1), (π ⟨x, by omega⟩).val = x + 1) ∧
    (π ⟨n - 1, by have := hπ.2.1; omega⟩).val = 1 ∧
    (π (stdCyclePerm π ⟨n - 1, by have := hπ.2.1; omega⟩)).val = 0 ∧
    (∀ (u : ℕ) (hum : u < m),
      (π' ⟨u, hum⟩).val =
        if u + 1 = (stdCyclePerm π ⟨n - 1, by have := hπ.2.1; omega⟩).val then 0
        else (π ⟨u + 1, by have := hπ.2.1; omega⟩).val - 1) := by
  intro m π'
  rcases hπ with ⟨hcyc, hr3, hrn_le, hrval, hpref⟩
  have hπ' : HasIncreasingPrefixBeforeTwo r π := ⟨hcyc, hr3, hrn_le, hrval, hpref⟩
  have hcyc' : IsCyclicPerm π' := isCyclicPerm_contractPrefixBeforeTwo hπ'
  have h0_val : (π ⟨0, by omega⟩).val = m + 1 := by
    rw [← stdCyclePerm_one_apply hcyc (by omega), hpref 1 (by omega) (by omega)]
  have hstep : ∀ (x : ℕ) (_ : m + 1 ≤ x) (_ : x < n - 1), (π ⟨x, by omega⟩).val = x + 1 := by
    intro x hxm hxn
    let k := x - m
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hkr2 : k < r - 2 := by dsimp [k, m]; omega
    have hk_lt : k < n := by omega
    have h1 : stdCyclePerm π ⟨k, hk_lt⟩ = ⟨x, by omega⟩ :=
      Fin.ext (by rw [hpref k hk1 (by omega)]; dsimp [k, m]; omega)
    have hsucc_lt : k + 1 < n := by omega
    have hpref' := hpref (k + 1) (by omega) (by omega)
    have hrot_k : finRotate n ⟨k, hk_lt⟩ = ⟨k + 1, hsucc_lt⟩ :=
      finRotate_of_val_lt (by change k + 1 < n; dsimp [k, m]; omega)
    rw [← h1, apply_stdCyclePerm hcyc, hrot_k, hpref']
    dsimp [k, m]; omega
  have hn1_val : (π ⟨n - 1, by omega⟩).val = 1 := by
    have hr2_lt : r - 2 < n := by omega
    have h1 : stdCyclePerm π ⟨r - 2, hr2_lt⟩ = ⟨n - 1, by omega⟩ :=
      Fin.ext (by rw [hpref (r - 2) (by omega) (by omega)]; dsimp; omega)
    rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
    have heq_idx : (⟨r - 2 + 1, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq_idx, hrval]
  have hcn_val : (π (stdCyclePerm π ⟨n - 1, by omega⟩)).val = 0 := by
    rw [apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega), stdCyclePerm_zero_apply]
  refine ⟨h0_val, hstep, hn1_val, hcn_val, fun u hum ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    have hcn_gt1 : 1 < (stdCyclePerm π ⟨n - 1, by omega⟩).val :=
      (hπ'.val_after (i := ⟨n - 1, by omega⟩) (by dsimp; omega)).1
    have hne : 0 + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val := by omega
    rw [ite_eq_right hne, ← stdCyclePerm_one_apply hcyc' (by omega),
      val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' (by dsimp; omega)]
    have hidx : (⟨r - 1 + 1, by omega⟩ : Fin n) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
    have h1 : stdCyclePerm π ⟨r - 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hrval
    have hrot : finRotate n ⟨r - 1, by omega⟩ = ⟨r, by omega⟩ := by
      rw [finRotate_of_val_lt (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
    have hπ1 : π ⟨1, by omega⟩ = stdCyclePerm π ⟨r, by omega⟩ := by
      rw [← h1, apply_stdCyclePerm hcyc, hrot]
    rw [hidx, ← hπ1]
  · obtain ⟨k, hk⟩ := (stdCyclePerm π').surjective ⟨u, hum⟩
    have hk_ne0 : k.val ≠ 0 := fun hk0 ↦ by
      have hk_eq : k = ⟨0, k.pos⟩ := Fin.ext hk0
      rw [hk_eq, stdCyclePerm_zero_apply] at hk
      have : 0 = u := congrArg Fin.val hk; omega
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk_ne0
    have hku_val : (stdCyclePerm π ⟨r - 1 + k.val, by have := k.isLt; dsimp [m] at *; omega⟩).val =
        u + 1 := by
      have h1 := val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' hk_pos
      have h2 : (stdCyclePerm π' k).val = u := congrArg Fin.val hk
      have hge := (hπ'.val_after (i := ⟨r - 1 + k.val, by have := k.isLt; dsimp [m] at *; omega⟩)
        (by dsimp; omega)).1
      dsimp [π'] at h1 h2; omega
    have hku : stdCyclePerm π ⟨r - 1 + k.val, by have := k.isLt; dsimp [m] at *; omega⟩ =
        ⟨u + 1, by dsimp [m] at hum; omega⟩ := Fin.ext hku_val
    rw [← hk, apply_stdCyclePerm hcyc']
    by_cases hklast : k.val = m - 1
    · have hk_eq_last : (⟨r - 1 + k.val, by have := k.isLt; dsimp [m] at *; omega⟩ : Fin n) =
          ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [m] at *; omega)
      have hum_eq : u + 1 = (stdCyclePerm π ⟨n - 1, by omega⟩).val := by rw [← hk_eq_last, hku_val]
      rw [ite_eq_left hum_eq, finRotate_of_val_last (by dsimp [m] at *; omega),
        stdCyclePerm_zero_apply]
    · have hum_ne : u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val := fun heq ↦ by
        have hinj := (stdCyclePerm π).injective (Fin.ext (hku_val.trans heq))
        have : r - 1 + k.val = n - 1 := congrArg Fin.val hinj
        have := k.isLt; dsimp [m] at *; omega
      rw [ite_eq_right hum_ne, finRotate_of_val_lt (by dsimp [m] at *; have := k.isLt; omega),
        val_stdCyclePerm_contractPrefixBeforeTwo_pos hπ' (by dsimp; omega),
        ← hku, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
      have heq_idx : (⟨r - 1 + (k.val + 1), by have := k.isLt; dsimp [m] at *; omega⟩ : Fin n) =
          ⟨r - 1 + k.val + 1, by have := k.isLt; dsimp [m] at *; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq_idx]

/-- Full one-line equivalence characterizing permutations with an increasing prefix before `2`. -/
theorem oneLine_contractPrefixBeforeTwo_iff {n r : ℕ} (hrn : r < n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingPrefixBeforeTwo r π) (ω : Equiv.Perm (Fin n)) :
    let m := n - r + 1
    let π' := contractPrefixBeforeTwo hπ
    (ω = π) ↔
      ((ω ⟨0, by have := hπ.2.1; omega⟩).val = m + 1 ∧
       (∀ (x : ℕ) (_ : m + 1 ≤ x) (_ : x < n - 1), (ω ⟨x, by omega⟩).val = x + 1) ∧
       (ω ⟨n - 1, by have := hπ.2.1; omega⟩).val = 1 ∧
       (ω (stdCyclePerm π ⟨n - 1, by have := hπ.2.1; omega⟩)).val = 0 ∧
       (∀ (u : ℕ) (hum : u < m),
         (π' ⟨u, hum⟩).val =
           if u + 1 = (stdCyclePerm π ⟨n - 1, by have := hπ.2.1; omega⟩).val then 0
           else (ω ⟨u + 1, by have := hπ.2.1; omega⟩).val - 1)) := by
  intro m π'
  have hr3 : 3 ≤ r := hπ.2.1
  have hfwd := oneLine_of_hasIncreasingPrefixBeforeTwo hrn hπ
  refine ⟨fun h ↦ by subst h; exact hfwd, ?_⟩
  dsimp only at hfwd
  rintro ⟨hω0, hω_step, hω_n1, hω_cn, hω_u⟩
  rcases hfwd with ⟨hπ0, hπ_step, hπ_n1, hπ_cn, hπ_u⟩
  have hcn_bounds := hπ.val_after (i := ⟨n - 1, by omega⟩) (by dsimp; omega)
  have htaken_of : ∀ (τp : Equiv.Perm (Fin n)),
      (τp ⟨0, by omega⟩).val = m + 1 →
      (∀ (x : ℕ) (_ : m + 1 ≤ x) (_ : x < n - 1), (τp ⟨x, by omega⟩).val = x + 1) →
      (τp ⟨n - 1, by omega⟩).val = 1 →
      (τp (stdCyclePerm π ⟨n - 1, by omega⟩)).val = 0 →
      ∀ (u : ℕ) (hum : u < m), u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val →
        2 ≤ (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val ∧
          (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≤ m := by
    intro τp h0 hs hn1 hcn u hum hne
    have hne0 : (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≠ 0 := fun hv0 ↦ by
      have heq := τp.injective (Fin.ext (hv0.trans hcn.symm))
      have : u + 1 = (stdCyclePerm π ⟨n - 1, by omega⟩).val := congrArg Fin.val heq
      exact hne this
    have hne1 : (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≠ 1 := fun hv1 ↦ by
      have heq := τp.injective (Fin.ext (hv1.trans hn1.symm))
      have : u + 1 = n - 1 := congrArg Fin.val heq; dsimp [m] at *; omega
    refine ⟨by omega, ?_⟩
    by_contra hgt
    rcases eq_or_lt_of_le (show m + 1 ≤ (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val by omega) with
      heq | hlt
    · have heq' := τp.injective (Fin.ext (heq.symm.trans h0.symm))
      have : u + 1 = 0 := congrArg Fin.val heq'; omega
    · have hy : (τp ⟨(τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val - 1, by
          have := (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).isLt; omega⟩).val =
          (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val := by
        rw [hs ((τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val - 1) (by omega)
          (by have := (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).isLt; omega)]; omega
      have heq' := τp.injective (Fin.ext hy.symm)
      have : u + 1 = (τp ⟨u + 1, by dsimp [m] at hum; omega⟩).val - 1 := congrArg Fin.val heq'
      dsimp [m] at *; omega
  ext x
  by_cases hx0 : x.val = 0
  · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx_eq, hω0, hπ0]
  · by_cases hxm : x.val ≤ m
    · let u := x.val - 1
      have hum : u < m := by dsimp [u]; omega
      have hxu : x = ⟨u + 1, by dsimp [m] at hum; omega⟩ := Fin.ext (by dsimp [u]; omega)
      by_cases hxcn : x.val = (stdCyclePerm π ⟨n - 1, by omega⟩).val
      · have hx_eq : x = stdCyclePerm π ⟨n - 1, by omega⟩ := Fin.ext hxcn
        rw [hx_eq, hω_cn, hπ_cn]
      · have hne : u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val := by dsimp [u]; omega
        have hb1 := htaken_of ω hω0 hω_step hω_n1 hω_cn u hum hne
        have hb2 := htaken_of π hπ0 hπ_step hπ_n1 hπ_cn u hum hne
        have huω := hω_u u hum; have huπ := hπ_u u hum
        rw [ite_eq_right hne] at huω huπ
        rw [hxu]; dsimp [π', m] at huω huπ hb1 hb2; omega
    · by_cases hxn : x.val < n - 1
      · have hx_eq : x = ⟨x.val, x.isLt⟩ := rfl
        rw [hx_eq, hω_step x.val (by omega) hxn, hπ_step x.val (by omega) hxn]
      · have hxn1 : x.val = n - 1 := by have := x.isLt; omega
        have hx_eq : x = ⟨n - 1, by omega⟩ := Fin.ext hxn1
        rw [hx_eq, hω_n1, hπ_n1]

/-- For `4 ≤ r < n` and `π` with `HasIncreasingPrefixBeforeTwo r π`, `π` avoids both `1324` and
`1423` in one-line form iff `contractPrefixBeforeTwo hπ` avoids `132`. -/
theorem avoidsPattern_perm1324_1423_contractPrefixBeforeTwo_iff
    {n r : ℕ} (hr4 : 4 ≤ r) (hrn : r < n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingPrefixBeforeTwo r π) :
    (contractPrefixBeforeTwo hπ).AvoidsPattern PatternPerm.perm132 ↔
      (π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423) := by
  let m := n - r + 1
  let π' := contractPrefixBeforeTwo hπ
  have hr3 : 3 ≤ r := by omega
  rcases oneLine_of_hasIncreasingPrefixBeforeTwo hrn hπ with
    ⟨h0, hstep, hn1, hcn, hu⟩
  have hcn_bounds := hπ.val_after (i := ⟨n - 1, by omega⟩) (by dsimp; omega)
  have hbounds : ∀ (u : ℕ) (hum : u < m), u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val →
      2 ≤ (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val ∧
        (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≤ m := fun u hum hne ↦ by
    have hne0 : (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≠ 0 := fun hv0 ↦ by
      have heq := π.injective (Fin.ext (hv0.trans hcn.symm))
      exact hne (congrArg Fin.val heq)
    have hne1 : (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≠ 1 := fun hv1 ↦ by
      have heq := π.injective (Fin.ext (hv1.trans hn1.symm))
      have : u + 1 = n - 1 := congrArg Fin.val heq; dsimp [m] at *; omega
    refine ⟨by omega, ?_⟩
    by_contra hgt
    rcases eq_or_lt_of_le (show m + 1 ≤ (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val by omega) with
      heq | hlt
    · have heq' := π.injective (Fin.ext (heq.symm.trans h0.symm))
      have : u + 1 = 0 := congrArg Fin.val heq'; omega
    · have hy : (π ⟨(π ⟨u + 1, by dsimp [m] at hum; omega⟩).val - 1, by
          have := (π ⟨u + 1, by dsimp [m] at hum; omega⟩).isLt; omega⟩).val =
          (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val := by
        rw [hstep ((π ⟨u + 1, by dsimp [m] at hum; omega⟩).val - 1) (by omega)
          (by have := (π ⟨u + 1, by dsimp [m] at hum; omega⟩).isLt; omega)]; omega
      have : u + 1 = (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val - 1 :=
        congrArg Fin.val (π.injective (Fin.ext hy.symm))
      dsimp [m] at *; omega
  have hrel : ∀ u : Fin m,
      (π ⟨u.val + 1, by have := u.isLt; dsimp [m] at *; omega⟩).val =
        if (π' u).val = 0 then 0 else (π' u).val + 1 := fun u ↦ by
    have hu_eq := hu u.val u.isLt
    have hu_cast : (⟨u.val, u.isLt⟩ : Fin m) = u := rfl
    rw [hu_cast] at hu_eq
    by_cases hcn_eq : u.val + 1 = (stdCyclePerm π ⟨n - 1, by omega⟩).val
    · rw [ite_eq_left hcn_eq] at hu_eq
      have hpt : (⟨u.val + 1, by have := u.isLt; dsimp [m] at *; omega⟩ : Fin n) =
          stdCyclePerm π ⟨n - 1, by omega⟩ := Fin.ext hcn_eq
      rw [ite_eq_left hu_eq, hpt, hcn]
    · rw [ite_eq_right hcn_eq] at hu_eq
      have hb := hbounds u.val u.isLt hcn_eq
      have hu_eq' : (π' u).val = (π ⟨u.val + 1, by dsimp [m] at *; omega⟩).val - 1 := hu_eq
      have hne0 : (π' u).val ≠ 0 := by omega
      rw [ite_eq_right hne0]; omega
  rw [Equiv.Perm.avoidsPattern_perm132_iff, avoidsPattern_perm1324_and_perm1423_iff]
  constructor
  · intro h132 i j k l hij hjk hkl ⟨hik, hkj, hkl'⟩
    have hj_le_m : j.val ≤ m := by
      by_contra hgt
      have hjm : m + 1 ≤ j.val := by omega
      rcases lt_or_ge k.val (n - 1) with hk_lt | hk_ge
      · have hj_lt : j.val < n - 1 := by have : j.val < k.val := hjk; omega
        have hj_val : (π j).val = j.val + 1 := by
          have hjeq : j = ⟨j.val, j.isLt⟩ := rfl
          rw [hjeq, hstep j.val hjm hj_lt]
        have hk_val : (π k).val = k.val + 1 := by
          have hkeq : k = ⟨k.val, k.isLt⟩ := rfl
          rw [hkeq, hstep k.val (by omega) hk_lt]
        have hjk_val : (π k).val < (π j).val := hkj
        have : j.val < k.val := hjk; omega
      · have hkn1 : k.val = n - 1 := by have := k.isLt; omega
        have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hkn1
        have hk_val : (π k).val = 1 := by rw [hk_eq, hn1]
        have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext (by
          have : k.val < l.val := hkl; have := l.isLt; omega)
        have hl_val : (π l).val = 1 := by rw [hl_eq, hn1]
        have hkl_lt : (π k).val < (π l).val := hkl'; omega
    have hk_le_m : k.val ≤ m := by
      by_contra hk_gt
      have hkm : m + 1 ≤ k.val := by omega
      rcases lt_or_ge k.val (n - 1) with hk_lt | hk_ge
      · have hk_val : (π k).val = k.val + 1 := by
          have hkeq : k = ⟨k.val, k.isLt⟩ := rfl
          rw [hkeq, hstep k.val hkm hk_lt]
        by_cases hj0 : j.val = 0
        · have : i.val < j.val := hij; omega
        · let uj : Fin m := ⟨j.val - 1, by omega⟩
          have hj_eq : j = ⟨uj.val + 1, by have := uj.isLt; dsimp [m] at *; omega⟩ :=
            Fin.ext (by dsimp [uj]; omega)
          have hj_le : (π j).val ≤ m := by
            rw [hj_eq, hrel uj]
            have := (π' uj).isLt
            split_ifs <;> dsimp [m] at * <;> omega
          have : (π k).val < (π j).val := hkj; omega
      · have hkn1 : k.val = n - 1 := by have := k.isLt; omega
        have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hkn1
        have hk_val : (π k).val = 1 := by rw [hk_eq, hn1]
        have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext (by
          have : k.val < l.val := hkl; have := l.isLt; omega)
        have hl_val : (π l).val = 1 := by rw [hl_eq, hn1]
        have : (π k).val < (π l).val := hkl'; omega
    have hi_pos : 0 < i.val := by
      by_contra hi0
      have hi_eq0 : i.val = 0 := Nat.eq_zero_of_not_pos hi0
      have heq0 : i = ⟨0, by omega⟩ := Fin.ext hi_eq0
      have hv0 : (π i).val = m + 1 := by rw [heq0, h0]
      have hij' : i.val < j.val := hij
      have hjk' : j.val < k.val := hjk
      have hk_gt0 : 0 < k.val := by omega
      have hk_sub_lt : k.val - 1 < m := by dsimp [m] at hk_le_m ⊢; omega
      let uk : Fin m := ⟨k.val - 1, hk_sub_lt⟩
      have hk_eq : k = ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩ :=
        Fin.ext (by dsimp [uk]; omega)
      have hk_le : (π k).val ≤ m := by
        rw [hk_eq, hrel uk]; have := (π' uk).isLt
        split_ifs <;> dsimp [m] at * <;> omega
      have hlt_ik : (π i).val < (π k).val := hik
      dsimp [m] at hv0 hk_le; omega
    let ui : Fin m := ⟨i.val - 1, by have : i.val < j.val := hij; omega⟩
    let uj : Fin m := ⟨j.val - 1, by omega⟩
    let uk : Fin m := ⟨k.val - 1, by have : j.val < k.val := hjk; omega⟩
    have hi_eq : i = ⟨ui.val + 1, by have := ui.isLt; dsimp [m] at *; omega⟩ :=
      Fin.ext (by dsimp [ui]; omega)
    have hj_eq : j = ⟨uj.val + 1, by have := uj.isLt; dsimp [m] at *; omega⟩ :=
      Fin.ext (by dsimp [uj]; omega)
    have hk_eq : k = ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩ :=
      Fin.ext (by dsimp [uk]; omega)
    have huij : ui < uj := Fin.lt_def.mpr (by dsimp [ui, uj]; have : i.val < j.val := hij; omega)
    have hujk : uj < uk := Fin.lt_def.mpr (by dsimp [uj, uk]; have : j.val < k.val := hjk; omega)
    have hik_v : (π ⟨ui.val + 1, by have := ui.isLt; dsimp [m] at *; omega⟩).val <
        (π ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩).val :=
      (congrArg (fun x ↦ (π x).val) hi_eq).symm ▸
        ((congrArg (fun x ↦ (π x).val) hk_eq).symm ▸ hik)
    have hkj_v : (π ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩).val <
        (π ⟨uj.val + 1, by have := uj.isLt; dsimp [m] at *; omega⟩).val :=
      (congrArg (fun x ↦ (π x).val) hk_eq).symm ▸
        ((congrArg (fun x ↦ (π x).val) hj_eq).symm ▸ hkj)
    rw [hrel ui, hrel uk] at hik_v
    rw [hrel uk, hrel uj] at hkj_v
    refine h132 ui uj uk huij hujk ⟨?_, ?_⟩
    · change (π' ui).val < (π' uk).val
      by_cases hi0 : (π' ui).val = 0 <;> by_cases hk0 : (π' uk).val = 0
      · rw [ite_eq_left hi0, ite_eq_left hk0] at hik_v; omega
      · rw [ite_eq_left hi0, ite_eq_right hk0] at hik_v; omega
      · rw [ite_eq_right hi0, ite_eq_left hk0] at hik_v; omega
      · rw [ite_eq_right hi0, ite_eq_right hk0] at hik_v; omega
    · change (π' uk).val < (π' uj).val
      by_cases hk0 : (π' uk).val = 0 <;> by_cases hj0 : (π' uj).val = 0
      · rw [ite_eq_left hk0, ite_eq_left hj0] at hkj_v; omega
      · rw [ite_eq_left hk0, ite_eq_right hj0] at hkj_v; omega
      · rw [ite_eq_right hk0, ite_eq_left hj0] at hkj_v; omega
      · rw [ite_eq_right hk0, ite_eq_right hj0] at hkj_v; omega
  · intro h1324 a b c hab hbc ⟨hac, hcb⟩
    let i : Fin n := ⟨a.val + 1, by have := a.isLt; dsimp [m] at *; omega⟩
    let j : Fin n := ⟨b.val + 1, by have := b.isLt; dsimp [m] at *; omega⟩
    let k : Fin n := ⟨c.val + 1, by have := c.isLt; dsimp [m] at *; omega⟩
    let l : Fin n := ⟨m + 1, by dsimp [m]; omega⟩
    have hij : i < j := Fin.lt_def.mpr (by dsimp [i, j]; have : a.val < b.val := hab; omega)
    have hjk : j < k := Fin.lt_def.mpr (by dsimp [j, k]; have : b.val < c.val := hbc; omega)
    have hkl : k < l := Fin.lt_def.mpr (by dsimp [k, l]; have := c.isLt; omega)
    refine h1324 i j k l hij hjk hkl ⟨?_, ?_, ?_⟩
    · rw [Fin.lt_def]; dsimp [i, k]; rw [hrel a, hrel c]
      by_cases ha0 : (π' a).val = 0 <;> by_cases hc0 : (π' c).val = 0
      · rw [ite_eq_left ha0, ite_eq_left hc0]; have : (π' a).val < (π' c).val := hac; omega
      · rw [ite_eq_left ha0, ite_eq_right hc0]; omega
      · rw [ite_eq_right ha0, ite_eq_left hc0]; have : (π' a).val < (π' c).val := hac; omega
      · rw [ite_eq_right ha0, ite_eq_right hc0]; have : (π' a).val < (π' c).val := hac; omega
    · rw [Fin.lt_def]; dsimp [k, j]; rw [hrel c, hrel b]
      by_cases hc0 : (π' c).val = 0 <;> by_cases hb0 : (π' b).val = 0
      · rw [ite_eq_left hc0, ite_eq_left hb0]; have : (π' c).val < (π' b).val := hcb; omega
      · rw [ite_eq_left hc0, ite_eq_right hb0]; omega
      · rw [ite_eq_right hc0, ite_eq_left hb0]; have : (π' c).val < (π' b).val := hcb; omega
      · rw [ite_eq_right hc0, ite_eq_right hb0]; have : (π' c).val < (π' b).val := hcb; omega
    · rw [Fin.lt_def]; dsimp [k, l]; rw [hrel c]
      have hl_val : (π ⟨m + 1, by dsimp [m]; omega⟩).val = m + 2 :=
        hstep (m + 1) le_rfl (by dsimp [m]; omega)
      rw [hl_val]
      have := (π' c).isLt
      split_ifs <;> dsimp [m] at * <;> omega

end PrefixContraction

end Papers.arxiv_2505_02045
