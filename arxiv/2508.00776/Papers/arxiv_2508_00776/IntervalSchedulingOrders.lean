module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek, "From Dynamic
   Programs to Greedy Algorithms", arXiv:2508.00776, https://arxiv.org/abs/2508.00776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2508_00776.IntervalScheduling

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2.1 & 2.3: Interval Scheduling Subinstance Ordering Complexity

This file formalizes the DP subinstance cardinality bounds for **Interval Scheduling** under
different component orderings in Dieter van Melkebeek, *From Dynamic Programs to Greedy
Algorithms* (`arXiv:2508.00776`, `main.tex`, Sections 2.1 & 2.3):

- `IsDPSubinstance`: the recursive set of subinstances arising when branching on the first
  remaining component (`main.tex:174`).
- Earliest start time first (ESTF): every subinstance is a suffix (`main.tex:200`), giving at
  most $n + 1$ distinct subinstances (`dpSubinstances_card_le_estf`).
- Arbitrary order lower bound (Figure 1, `fig:is:bad-order`, `main.tex:178-198`): an explicit
  $2m$-interval instance generating at least $2^m$ distinct subinstances
  (`badOrder_dpSubinstances_card_ge`).
- Earliest finish time first (EFTF): every subinstance has 2-parameter form
  $J(\ell, i) = \{j \in \{i, \dots, n\} : s_j \ge f_\ell\}$ (`main.tex:318`), giving at most
  $n(n + 1)/2 + 1$ distinct subinstances (`dpSubinstances_card_le_eftf`), and Figure 2
  (`fig:is:earliest-start`, `main.tex:320-345`) yields at least $\binom{m+1}{2}$ distinct
  subinstances (`eftfLower_dpSubinstances_card_ge`).
-/

public section

namespace Papers.arxiv_2508_00776

/-- Reachable subinstances `J ⊆ [n]` in the top-down memoized dynamic program that always
branches on the first remaining component `i = min J` (`main.tex:174, 198, 200, 318`). -/
inductive IsDPSubinstance {n : ℕ} (s f : Fin n → ℝ) : Finset (Fin n) → Prop where
  | univ : IsDPSubinstance s f Finset.univ
  | exclude {J : Finset (Fin n)} (hJ : J.Nonempty) :
      IsDPSubinstance s f J → IsDPSubinstance s f (J.erase (J.min' hJ))
  | select {J J' : Finset (Fin n)} (hJ : J.Nonempty) :
      IsDPSubinstance s f J →
      (∀ j, j ∈ J' ↔ j ∈ J ∧ j ≠ J.min' hJ ∧
        Disjoint (intervalSet s f (J.min' hJ)) (intervalSet s f j)) →
      IsDPSubinstance s f J'

private theorem two_mul_sum_range_succ (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, (k + 1)) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-! ### Earliest start time first (ESTF): `≤ n + 1` subinstances (`main.tex:200`) -/

/-- Earliest start time first (ESTF) yields only suffix subinstances (`main.tex:200`). -/
theorem isDPSubinstance_estf_is_suffix {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ i, s i < f i) (hs : Monotone s) {J : Finset (Fin n)}
    (hJ : IsDPSubinstance s f J) :
    ∃ i : Fin (n + 1), J = suffixFinset i := by
  induction hJ with
  | univ => exact ⟨0, by simp⟩
  | @exclude J hne _ ih =>
    obtain ⟨i, rfl⟩ := ih
    set m := (suffixFinset i).min' hne
    have hm_mem : m ∈ suffixFinset i := Finset.min'_mem _ hne
    have hm_eq : m.val = i.val := by
      have hle : i.val ≤ m.val := mem_suffixFinset.mp hm_mem
      have hi_lt : i.val < n := lt_of_le_of_lt hle m.isLt
      have hmem : (⟨i.val, hi_lt⟩ : Fin n) ∈ suffixFinset i := by simp
      have hge : m ≤ ⟨i.val, hi_lt⟩ := Finset.min'_le _ _ hmem
      exact le_antisymm hge hle
    refine ⟨m.succ, ?_⟩
    ext j
    simp only [Finset.mem_erase, mem_suffixFinset, Fin.val_succ]
    constructor
    · rintro ⟨hjm, hji⟩
      have hne_val : j.val ≠ m.val := fun h ↦ hjm (Fin.ext h)
      omega
    · intro hj
      exact ⟨fun h ↦ by subst h; omega, by omega⟩
  | @select J J' hne _ hJ' ih =>
    obtain ⟨i, rfl⟩ := ih
    set m := (suffixFinset i).min' hne
    have hm_le : ∀ j ∈ suffixFinset i, m ≤ j := fun j hj ↦ Finset.min'_le _ j hj
    by_cases hne' : J'.Nonempty
    · set k := J'.min' hne'
      have hk_mem : k ∈ J' := Finset.min'_mem _ hne'
      have hk_spec := (hJ' k).mp hk_mem
      have hmk_disj : f m ≤ s k :=
        (intervalSet_disjoint_of_le_start hsf (hs (hm_le k hk_spec.1))).mp hk_spec.2.2
      refine ⟨k.castSucc, ?_⟩
      ext j
      simp only [hJ', mem_suffixFinset, Fin.val_castSucc]
      constructor
      · intro hj
        exact Finset.min'_le J' j ((hJ' j).mpr ⟨mem_suffixFinset.mpr hj.1, hj.2⟩)
      · intro hkj
        have hji : i.val ≤ j.val := le_trans (mem_suffixFinset.mp hk_spec.1) hkj
        have hmj : m ≤ j := hm_le j (mem_suffixFinset.mpr hji)
        have hfm_sj : f m ≤ s j := le_trans hmk_disj (hs hkj)
        have hne_jm : j ≠ m := by
          intro h; subst h; linarith [hsf m]
        exact ⟨hji, hne_jm, (intervalSet_disjoint_of_le_start hsf (hs hmj)).mpr hfm_sj⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne'
      exact ⟨Fin.last n, by simp [hne']⟩

/-- Cardinality bound for ESTF: at most `n + 1` distinct subinstances arise (`main.tex:200`). -/
theorem dpSubinstances_card_le_estf {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ i, s i < f i) (hs : Monotone s) :
    Set.ncard {J : Finset (Fin n) | IsDPSubinstance s f J} ≤ n + 1 := by
  have hsub : {J : Finset (Fin n) | IsDPSubinstance s f J} ⊆ Set.range (@suffixFinset n) := by
    intro J hJ
    obtain ⟨i, rfl⟩ := isDPSubinstance_estf_is_suffix hsf hs hJ
    exact ⟨i, rfl⟩
  calc
    Set.ncard {J : Finset (Fin n) | IsDPSubinstance s f J}
      ≤ Set.ncard (Set.range (@suffixFinset n)) :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Set.ncard (Set.univ : Set (Fin (n + 1))) := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = n + 1 := by simp [Set.ncard_univ]

/-! ### Arbitrary-order exponential lower bound (Figure 1, `main.tex:178-198`) -/

/-- Start times of the Figure 1 (`fig:is:bad-order`, `main.tex:178-198`) instance on `2 * m`
intervals: $I_x = [4x, 4x+2)$ for $x < m$ and $I_{m+x} = [4x+1, 4x+3)$ for $x < m$. -/
def badOrderStart (m : ℕ) (i : Fin (2 * m)) : ℝ :=
  if i.val < m then (4 * (i.val + 1) : ℕ) else (4 * (i.val - m + 1) + 1 : ℕ)

/-- Finish times of the Figure 1 (`fig:is:bad-order`, `main.tex:178-198`) instance. -/
def badOrderFinish (m : ℕ) (i : Fin (2 * m)) : ℝ :=
  badOrderStart m i + 2

theorem badOrder_valid (m : ℕ) (i : Fin (2 * m)) :
    badOrderStart m i < badOrderFinish m i := by
  unfold badOrderFinish; linarith

private theorem badOrder_disjoint_first_half {m : ℕ} {a b : Fin (2 * m)}
    (ha : a.val < m) (hb : b.val < m) (hab : a ≠ b) :
    Disjoint (intervalSet (badOrderStart m) (badOrderFinish m) a)
      (intervalSet (badOrderStart m) (badOrderFinish m) b) := by
  rw [intervalSet_disjoint_iff (badOrder_valid m)]
  unfold badOrderFinish badOrderStart
  simp only [ha, hb, ↓reduceIte]
  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · left; exact_mod_cast (by omega : 4 * (a.val + 1) + 2 ≤ 4 * (b.val + 1))
  · right; exact_mod_cast (by omega : 4 * (b.val + 1) + 2 ≤ 4 * (a.val + 1))

private theorem badOrder_disjoint_cross_iff {m : ℕ} {a b : Fin (2 * m)}
    (ha : a.val < m) (hb : m ≤ b.val) :
    Disjoint (intervalSet (badOrderStart m) (badOrderFinish m) a)
      (intervalSet (badOrderStart m) (badOrderFinish m) b) ↔ b.val ≠ m + a.val := by
  rw [intervalSet_disjoint_iff (badOrder_valid m)]
  unfold badOrderFinish badOrderStart
  have hnb : ¬ b.val < m := not_lt.mpr hb
  simp only [ha, hnb, ↓reduceIte]
  constructor
  · intro h heq
    have hsub : b.val - m = a.val := by omega
    rw [hsub] at h
    rcases h with h | h <;> (push_cast at h; linarith)
  · intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · right; exact_mod_cast (by omega : 4 * (b.val - m + 1) + 1 + 2 ≤ 4 * (a.val + 1))
    · left; exact_mod_cast (by omega : 4 * (a.val + 1) + 2 ≤ 4 * (b.val - m + 1) + 1)

/-- For the Figure 1 instance (`fig:is:bad-order`, `main.tex:178-198`), every subset
$J \subseteq \{m, \dots, 2m - 1\}$ arises as a DP subinstance at level $m$. -/
theorem badOrder_subinstance_mem (m : ℕ) (J : Finset (Fin (2 * m)))
    (hJ : ∀ j ∈ J, m ≤ j.val) :
    IsDPSubinstance (badOrderStart m) (badOrderFinish m) J := by
  suffices h : ∀ k ≤ m, ∀ S : Finset (Fin (2 * m)),
      (∀ j : Fin (2 * m), j.val < m → (j ∈ S ↔ k ≤ j.val)) →
      (∀ j : Fin (2 * m), m ≤ j.val → j.val - m ≥ k → j ∈ S) →
      IsDPSubinstance (badOrderStart m) (badOrderFinish m) S by
    refine h m (le_refl m) J (fun j hj ↦ ?_) (fun j hj hge ↦ by omega)
    constructor
    · intro hmem; exfalso; exact not_le_of_gt hj (hJ j hmem)
    · intro hle; omega
  intro k hk
  induction k with
  | zero =>
    intro S h1 h2
    have hS : S = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      by_cases hj : j.val < m
      · exact (h1 j hj).mpr (Nat.zero_le _)
      · exact h2 j (not_lt.mp hj) (Nat.zero_le _)
    rw [hS]
    exact IsDPSubinstance.univ
  | succ k ih =>
    intro S h1 h2
    have hk_lt : k < 2 * m := by omega
    set idx : Fin (2 * m) := ⟨k, hk_lt⟩
    set partner : Fin (2 * m) := ⟨m + k, by omega⟩
    have hidx_val : idx.val = k := rfl
    have hidx_lt_m : idx.val < m := by omega
    by_cases hp : partner ∈ S
    · -- Exclude `idx` (`y_k = 0`) so `partner` remains in `S`
      set T := insert idx S
      have hT : IsDPSubinstance (badOrderStart m) (badOrderFinish m) T := by
        apply ih (Nat.le_of_succ_le hk) T
        · intro j hj
          simp only [T, Finset.mem_insert, h1 j hj]
          constructor
          · rintro (rfl | h)
            · exact le_refl k
            · exact Nat.le_of_succ_le h
          · intro hkj
            rcases eq_or_lt_of_le hkj with h | h
            · left; exact Fin.ext h.symm
            · right; exact h
        · intro j hj hge
          simp only [T, Finset.mem_insert]
          right
          rcases eq_or_lt_of_le hge with h | h
          · have : j = partner := Fin.ext (by simp [partner]; omega)
            rwa [this]
          · exact h2 j hj h
      have hne : T.Nonempty := ⟨idx, Finset.mem_insert_self _ _⟩
      have hmin : T.min' hne = idx := by
        apply le_antisymm (Finset.min'_le T idx (Finset.mem_insert_self _ _))
        apply Finset.le_min'
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact le_refl _
        · by_cases hjm : j.val < m
          · exact Fin.mk_le_mk.mpr (Nat.le_of_succ_le ((h1 j hjm).mp hjS))
          · exact Fin.mk_le_mk.mpr (by omega)
      have hnotmem : idx ∉ S := by
        intro hmem; have := (h1 idx hidx_lt_m).mp hmem; omega
      have herase : T.erase (T.min' hne) = S := by
        rw [hmin]; exact Finset.erase_insert hnotmem
      rw [← herase]
      exact IsDPSubinstance.exclude hne hT
    · -- Select `idx` (`y_k = 1`) so `partner` is removed while all other elements of `S` stay
      set T := insert idx (insert partner S)
      have hT : IsDPSubinstance (badOrderStart m) (badOrderFinish m) T := by
        apply ih (Nat.le_of_succ_le hk) T
        · intro j hj
          simp only [T, Finset.mem_insert, h1 j hj]
          constructor
          · rintro (rfl | rfl | h)
            · exact le_refl k
            · exfalso; have : partner.val = m + k := rfl; omega
            · exact Nat.le_of_succ_le h
          · intro hkj
            rcases eq_or_lt_of_le hkj with h | h
            · left; exact Fin.ext h.symm
            · right; right; exact h
        · intro j hj hge
          simp only [T, Finset.mem_insert]
          rcases eq_or_lt_of_le hge with h | h
          · right; left; exact Fin.ext (by simp [partner]; omega)
          · right; right; exact h2 j hj h
      have hne : T.Nonempty := ⟨idx, Finset.mem_insert_self _ _⟩
      have hmin : T.min' hne = idx := by
        apply le_antisymm (Finset.min'_le T idx (Finset.mem_insert_self _ _))
        apply Finset.le_min'
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact le_refl _
        · rcases Finset.mem_insert.mp hj' with rfl | hjS
          · have hp_val : partner.val = m + k := rfl
            exact Fin.mk_le_mk.mpr (by omega)
          · by_cases hjm : j.val < m
            · exact Fin.mk_le_mk.mpr (Nat.le_of_succ_le ((h1 j hjm).mp hjS))
            · exact Fin.mk_le_mk.mpr (by omega)
      refine IsDPSubinstance.select hne hT ?_
      intro j
      rw [hmin]
      simp only [T, Finset.mem_insert]
      constructor
      · intro hjS
        have hj_ne_idx : j ≠ idx := by
          intro h; subst h; have := (h1 idx hidx_lt_m).mp hjS; omega
        have hj_ne_p : j ≠ partner := fun h ↦ hp (h ▸ hjS)
        refine ⟨Or.inr (Or.inr hjS), hj_ne_idx, ?_⟩
        by_cases hjm : j.val < m
        · exact badOrder_disjoint_first_half hidx_lt_m hjm hj_ne_idx.symm
        · rw [badOrder_disjoint_cross_iff hidx_lt_m (not_lt.mp hjm)]
          intro heq; exact hj_ne_p (Fin.ext heq)
      · rintro ⟨rfl | rfl | hjS, hne_idx, hdisj⟩
        · exact absurd rfl hne_idx
        · exfalso
          have hp_ge : m ≤ partner.val := by simp [partner]
          have := (badOrder_disjoint_cross_iff hidx_lt_m hp_ge).mp hdisj
          exact this (by simp [idx, partner])
        · exact hjS

/-- Figure 1 (`fig:is:bad-order`, `main.tex:198`): there are at least $2^m$ distinct DP
subinstances on the $2m$-interval bad-order instance. -/
theorem badOrder_dpSubinstances_card_ge (m : ℕ) :
    2 ^ m ≤ Set.ncard {J : Finset (Fin (2 * m)) |
      IsDPSubinstance (badOrderStart m) (badOrderFinish m) J} := by
  let tail : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ m ≤ j.val
  let emb : Fin m → Fin (2 * m) := fun x ↦ ⟨m + x.val, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h
    have hv : (emb x).val = (emb y).val := congrArg Fin.val h
    simp only [emb] at hv
    exact Fin.ext (by omega)
  have htail_card : tail.card = m := by
    have hbij : tail = (Finset.univ : Finset (Fin m)).image emb := by
      ext j
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        refine ⟨⟨j.val - m, by omega⟩, Fin.ext (by simp [emb]; omega)⟩
      · rintro ⟨x, rfl⟩; simp [emb]
    rw [hbij, Finset.card_image_of_injective _ hemb_inj]
    simp
  have hsub : (tail.powerset : Set (Finset (Fin (2 * m)))) ⊆
      {J | IsDPSubinstance (badOrderStart m) (badOrderFinish m) J} := by
    intro J hJ
    rw [Finset.mem_coe, Finset.mem_powerset] at hJ
    exact badOrder_subinstance_mem m J (fun j hj ↦ (Finset.mem_filter.mp (hJ hj)).2)
  calc
    2 ^ m = (tail.powerset).card := by rw [Finset.card_powerset, htail_card]
    _ = Set.ncard (tail.powerset : Set (Finset (Fin (2 * m)))) := by
        rw [Set.ncard_coe_finset]
    _ ≤ Set.ncard {J : Finset (Fin (2 * m)) |
          IsDPSubinstance (badOrderStart m) (badOrderFinish m) J} :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ### Earliest finish time first (EFTF): `Θ(n^2)` subinstances (`main.tex:318-346`) -/

/-- The 2-parameter subinstance family $J(\ell, i) = \{j \in \{i, \dots, n\} : s_j \ge f_\ell\}$
(with $\ell = \mathrm{none}$ representing sentinel $f_0 = -\infty$) arising under earliest
finish time first (`main.tex:318`). -/
noncomputable def eftfParamSubset {n : ℕ} (s f : Fin n → ℝ) (ℓ : Option (Fin n))
    (i : Fin (n + 1)) : Finset (Fin n) := by
  classical
  exact (suffixFinset i).filter fun j ↦ match ℓ with
    | none => True
    | some l => f l ≤ s j

theorem mem_eftfParamSubset {n : ℕ} (s f : Fin n → ℝ) (ℓ : Option (Fin n))
    (i : Fin (n + 1)) (j : Fin n) :
    j ∈ eftfParamSubset s f ℓ i ↔
      i.val ≤ j.val ∧ match ℓ with | none => True | some l => f l ≤ s j := by
  classical
  unfold eftfParamSubset
  rw [Finset.mem_filter, mem_suffixFinset]
  exact Iff.rfl

/-- Earliest finish time first (EFTF) yields only subinstances of the 2-parameter form
$J(\ell, i)$ with $\ell < i$ (where $\ell = \mathrm{none}$ represents the sentinel $0$),
hence at most $n(n + 1)/2 + 1 = O(n^2)$ distinct subinstances (`main.tex:318`). -/
theorem isDPSubinstance_eftf_form {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ i, s i < f i) (hf : Monotone f) {J : Finset (Fin n)}
    (hJ : IsDPSubinstance s f J) :
    J = ∅ ∨ ∃ (ℓ : Option (Fin n)) (i : Fin n),
      (∀ l, ℓ = some l → l < i) ∧ J = eftfParamSubset s f ℓ i.castSucc := by
  induction hJ with
  | univ =>
    by_cases hn : n = 0
    · left; subst hn; simp
    · right
      refine ⟨none, ⟨0, Nat.pos_of_ne_zero hn⟩, (fun _ h ↦ by cases h), ?_⟩
      ext j; simp [mem_eftfParamSubset]
  | @exclude J hne _ ih =>
    rcases ih with rfl | ⟨ℓ, i, hℓi, rfl⟩
    · exact absurd hne Finset.not_nonempty_empty
    · set m := (eftfParamSubset s f ℓ i.castSucc).min' hne
      have hm_mem := Finset.min'_mem _ hne
      have hmi : i ≤ m := (mem_eftfParamSubset s f ℓ i.castSucc m).mp hm_mem |>.1
      by_cases hlast : m.val + 1 < n
      · right
        refine ⟨ℓ, ⟨m.val + 1, hlast⟩, fun l hl ↦ ?_, ?_⟩
        · exact lt_of_lt_of_le (hℓi l hl) (le_trans hmi (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        · ext j
          simp only [Finset.mem_erase, mem_eftfParamSubset, Fin.val_castSucc]
          constructor
          · rintro ⟨hjm, hji, hjl⟩
            have hmj : m ≤ j := Finset.min'_le _ j ((mem_eftfParamSubset _ _ _ _ _).mpr ⟨hji, hjl⟩)
            have hne_val : j.val ≠ m.val := fun h ↦ hjm (Fin.ext h)
            exact ⟨by omega, hjl⟩
          · rintro ⟨hmj, hjl⟩
            exact ⟨fun h ↦ by subst h; omega, by have : i.val ≤ m.val := hmi; omega, hjl⟩
      · left
        ext j
        simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro hjm hjmem
        have hmj : m ≤ j := Finset.min'_le _ j hjmem
        exact hjm (Fin.ext (by omega))
  | @select J J' hne _ hJ' ih =>
    rcases ih with rfl | ⟨ℓ, i, hℓi, rfl⟩
    · exact absurd hne Finset.not_nonempty_empty
    · set m := (eftfParamSubset s f ℓ i.castSucc).min' hne
      have hm_mem := Finset.min'_mem _ hne
      have hmi : i ≤ m := (mem_eftfParamSubset s f ℓ i.castSucc m).mp hm_mem |>.1
      by_cases hlast : m.val + 1 < n
      · right
        refine ⟨some m, ⟨m.val + 1, hlast⟩, fun l hl ↦ ?_, ?_⟩
        · injection hl with heq; subst heq; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
        · ext j
          simp only [hJ', mem_eftfParamSubset, Fin.val_castSucc]
          constructor
          · rintro ⟨hjmem, hjm, hdisj⟩
            have hmj : m ≤ j := Finset.min'_le _ j ((mem_eftfParamSubset _ _ _ _ _).mpr hjmem)
            have hne_val : j.val ≠ m.val := fun h ↦ hjm (Fin.ext h)
            have hfm_sj : f m ≤ s j :=
              (intervalSet_disjoint_of_le_finish hsf (hf hmj)).mp hdisj
            exact ⟨by omega, hfm_sj⟩
          · rintro ⟨hmj, hfm_sj⟩
            have hmj_le : m ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
            have hjl :=
              Option.rec (motive := fun o ↦ (∀ l, o = some l → l < i) →
                  match o with | none => True | some l => f l ≤ s j)
                (fun _ ↦ trivial)
                (fun l hl ↦ le_trans (hf (le_trans (le_of_lt (hl l rfl)) hmi)) hfm_sj)
                ℓ hℓi
            refine ⟨⟨by have : i.val ≤ m.val := hmi; omega, hjl⟩,
              fun h ↦ by subst h; omega,
              (intervalSet_disjoint_of_le_finish hsf (hf hmj_le)).mpr hfm_sj⟩
      · left
        ext j
        simp only [hJ', Finset.notMem_empty, iff_false]
        rintro ⟨hjmem, hjm, _⟩
        have hmj : m ≤ j := Finset.min'_le _ j hjmem
        exact hjm (Fin.ext (by omega))

/-- Cardinality bound for EFTF: at most $n(n + 1)/2 + 1$ distinct subinstances arise
(`main.tex:318`). -/
theorem dpSubinstances_card_le_eftf {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ i, s i < f i) (hf : Monotone f) :
    Set.ncard {J : Finset (Fin n) | IsDPSubinstance s f J} ≤ n * (n + 1) / 2 + 1 := by
  classical
  let P : Finset (Fin (n + 1) × Fin n) :=
    Finset.univ.filter fun p ↦ p.1.val ≤ p.2.val
  let eval : Fin (n + 1) × Fin n → Finset (Fin n) := fun p ↦
    if h : p.1.val = 0 then eftfParamSubset s f none p.2.castSucc
    else eftfParamSubset s f (some ⟨p.1.val - 1, by omega⟩) p.2.castSucc
  let U : Finset (Finset (Fin n)) := insert (∅ : Finset (Fin n)) (P.image eval)
  have hsub : {J : Finset (Fin n) | IsDPSubinstance s f J} ⊆ (U : Set (Finset (Fin n))) := by
    intro J hJ
    rw [Finset.mem_coe]
    simp only [U, Finset.mem_insert, Finset.mem_image]
    rcases isDPSubinstance_eftf_form hsf hf hJ with rfl | ⟨ℓ, i, hℓi, rfl⟩
    · exact Or.inl rfl
    · right
      cases ℓ with
      | none =>
        refine ⟨(0, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, by simp [eval]⟩
      | some l =>
        have hli : l < i := hℓi l rfl
        refine ⟨(l.succ, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩, by simp [eval]⟩
  have hP_card : P.card = n * (n + 1) / 2 := by
    have hsum : P.card = ∑ i : Fin n, (i.val + 1) := by
      have hbi : P = Finset.univ.biUnion fun i : Fin n ↦
          (Finset.Iic i.castSucc).image (·, i) := by
        ext ⟨a, i⟩
        simp [P, Fin.le_iff_val_le_val]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Fin.card_Iic]
        simp
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hij ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k + 1)]
    have h2 := two_mul_sum_range_succ n
    omega
  calc
    Set.ncard {J : Finset (Fin n) | IsDPSubinstance s f J}
      ≤ Set.ncard (U : Set (Finset (Fin n))) :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ (P.image eval).card + 1 := Finset.card_insert_le _ _
    _ ≤ P.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = n * (n + 1) / 2 + 1 := by rw [hP_card]

/-- Start times of the Figure 2 (`fig:is:earliest-start`, `main.tex:320-345`) EFTF instance on
$2m$ intervals: $I_x = [3(x+1), 3(x+1)+2)$ and $I_{m+x} = [3(x+1)+1, 3m+2+(x+1))$. -/
def eftfLowerStart (m : ℕ) (i : Fin (2 * m)) : ℝ :=
  if i.val < m then (3 * (i.val + 1) : ℕ) else (3 * (i.val - m + 1) + 1 : ℕ)

/-- Finish times of the Figure 2 (`fig:is:earliest-start`, `main.tex:320-345`) EFTF instance. -/
def eftfLowerFinish (m : ℕ) (i : Fin (2 * m)) : ℝ :=
  if i.val < m then (3 * (i.val + 1) + 2 : ℕ) else (3 * m + 2 + (i.val - m + 1) : ℕ)

theorem eftfLower_valid (m : ℕ) (i : Fin (2 * m)) :
    eftfLowerStart m i < eftfLowerFinish m i := by
  unfold eftfLowerStart eftfLowerFinish
  split_ifs with h
  · exact_mod_cast (by omega : 3 * (i.val + 1) < 3 * (i.val + 1) + 2)
  · exact_mod_cast (by omega : 3 * (i.val - m + 1) + 1 < 3 * m + 2 + (i.val - m + 1))

theorem eftfLower_monotone_finish (m : ℕ) : Monotone (eftfLowerFinish m) := by
  intro a b hab
  unfold eftfLowerFinish
  have hval : a.val ≤ b.val := hab
  split_ifs with ha hb hb
  · exact_mod_cast (by omega : 3 * (a.val + 1) + 2 ≤ 3 * (b.val + 1) + 2)
  · exact_mod_cast (by omega : 3 * (a.val + 1) + 2 ≤ 3 * m + 2 + (b.val - m + 1))
  · omega
  · exact_mod_cast (by omega : 3 * m + 2 + (a.val - m + 1) ≤ 3 * m + 2 + (b.val - m + 1))

/-- Target subinstance $J(\ell, i) = \{i, \dots, m - 1\} \cup \{m + \ell, \dots, 2m - 1\}$ for
$0 \le \ell \le i < m$ in Figure 2 (`main.tex:345`). -/
def eftfTargetSubset (m : ℕ) (ℓ i : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦
    (i ≤ j.val ∧ j.val < m) ∨ (m + ℓ ≤ j.val)

private theorem eftfTargetSubset_exclude {m ℓ k : ℕ} (hkm : k < m) :
    let prev := eftfTargetSubset m ℓ k
    ∃ hne : prev.Nonempty,
      prev.min' hne = ⟨k, by omega⟩ ∧
      prev.erase (prev.min' hne) = eftfTargetSubset m ℓ (k + 1) := by
  set prev := eftfTargetSubset m ℓ k
  have hk_lt : k < 2 * m := by omega
  have hmem : (⟨k, hk_lt⟩ : Fin (2 * m)) ∈ prev := by
    simp only [prev, eftfTargetSubset, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
    exact Or.inl hkm
  have hne : prev.Nonempty := ⟨⟨k, hk_lt⟩, hmem⟩
  have hmin : prev.min' hne = ⟨k, hk_lt⟩ := by
    apply le_antisymm (Finset.min'_le prev _ hmem)
    apply Finset.le_min'
    intro j hj
    simp only [prev, eftfTargetSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Fin.mk_le_mk.mpr (by omega)
  refine ⟨hne, hmin, ?_⟩
  rw [hmin]
  ext j
  simp only [prev, eftfTargetSubset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hjk, (⟨hkj, hjm⟩ | hmj)⟩
    · have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
      left; omega
    · right; exact hmj
  · rintro (⟨hkj, hjm⟩ | hmj)
    · refine ⟨fun h ↦ ?_, Or.inl ⟨by omega, hjm⟩⟩
      have hv : j.val = k := congrArg Fin.val h
      omega
    · refine ⟨fun h ↦ ?_, Or.inr hmj⟩
      have hv : j.val = k := congrArg Fin.val h
      omega

theorem eftfTargetSubset_reachable (m : ℕ) {ℓ i : ℕ} (hℓi : ℓ ≤ i) (him : i < m) :
    IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m) (eftfTargetSubset m ℓ i) := by
  have hbase : ∀ k ≤ m,
      IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m) (eftfTargetSubset m 0 k) := by
    intro k hk
    induction k with
    | zero =>
      have : eftfTargetSubset m 0 0 = Finset.univ := by
        ext j
        simp only [eftfTargetSubset, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.zero_le, Nat.add_zero, true_and, iff_true]
        omega
      rw [this]; exact IsDPSubinstance.univ
    | succ k ih =>
      obtain ⟨hne, _, herase⟩ := eftfTargetSubset_exclude (ℓ := 0) (by omega : k < m)
      rw [← herase]
      exact IsDPSubinstance.exclude hne (ih (Nat.le_of_succ_le hk))
  have hstep : ∀ l < m,
      IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m)
        (eftfTargetSubset m (l + 1) (l + 1)) := by
    intro l hlm
    have hprev := hbase l (Nat.le_of_lt hlm)
    obtain ⟨hne, hmin, _⟩ := eftfTargetSubset_exclude (ℓ := 0) hlm
    refine IsDPSubinstance.select hne hprev ?_
    intro j
    rw [hmin]
    simp only [eftfTargetSubset, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_zero]
    have hdisj_iff :
        Disjoint (intervalSet (eftfLowerStart m) (eftfLowerFinish m) ⟨l, by omega⟩)
          (intervalSet (eftfLowerStart m) (eftfLowerFinish m) j) ↔
        (l + 1 ≤ j.val ∧ j.val < m) ∨ m + (l + 1) ≤ j.val ∨ j.val < l := by
      rw [intervalSet_disjoint_iff (eftfLower_valid m)]
      unfold eftfLowerStart eftfLowerFinish
      simp only [hlm, ↓reduceIte]
      split_ifs with hjm
      · constructor
        · rintro (h | h)
          · left
            have : 3 * (l + 1) + 2 ≤ 3 * (j.val + 1) := by exact_mod_cast h
            omega
          · right; right
            have : 3 * (j.val + 1) + 2 ≤ 3 * (l + 1) := by exact_mod_cast h
            omega
        · rintro (⟨h1, _⟩ | h2 | h3)
          · left; exact_mod_cast (by omega : 3 * (l + 1) + 2 ≤ 3 * (j.val + 1))
          · omega
          · right; exact_mod_cast (by omega : 3 * (j.val + 1) + 2 ≤ 3 * (l + 1))
      · constructor
        · rintro (h | h)
          · right; left
            have : 3 * (l + 1) + 2 ≤ 3 * (j.val - m + 1) + 1 := by exact_mod_cast h
            omega
          · exfalso
            have : 3 * m + 2 + (j.val - m + 1) ≤ 3 * (l + 1) := by exact_mod_cast h
            omega
        · rintro (⟨_, h1⟩ | h2 | h3)
          · omega
          · left; exact_mod_cast (by omega : 3 * (l + 1) + 2 ≤ 3 * (j.val - m + 1) + 1)
          · omega
    rw [hdisj_iff]
    constructor
    · rintro (⟨h1, h2⟩ | h3)
      · refine ⟨Or.inl ⟨by omega, h2⟩, fun h ↦ ?_, Or.inl ⟨h1, h2⟩⟩
        have hv : j.val = l := congrArg Fin.val h
        omega
      · refine ⟨Or.inr (by omega), fun h ↦ ?_, Or.inr (Or.inl h3)⟩
        have hv : j.val = l := congrArg Fin.val h
        omega
    · rintro ⟨(⟨h1, h2⟩ | h3), hne_l, (⟨h4, h5⟩ | h6 | h7)⟩
      · exact Or.inl ⟨h4, h5⟩
      · exact Or.inr h6
      · omega
      · omega
      · exact Or.inr h6
      · omega
  have hdiag : IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m) (eftfTargetSubset m ℓ ℓ) := by
    cases ℓ with
    | zero => exact hbase 0 (Nat.zero_le m)
    | succ l => exact hstep l (by omega)
  induction i with
  | zero =>
    have : ℓ = 0 := by omega
    subst this; exact hdiag
  | succ k ih =>
    rcases eq_or_lt_of_le hℓi with rfl | hlt
    · exact hdiag
    · obtain ⟨hne, _, herase⟩ := eftfTargetSubset_exclude (ℓ := ℓ) (by omega : k < m)
      rw [← herase]
      exact IsDPSubinstance.exclude hne (ih (by omega) (by omega))

/-- Figure 2 (`fig:is:earliest-start`, `main.tex:345`): under EFTF on the $2m$-interval instance,
at least $\binom{m + 1}{2} = m(m + 1)/2$ distinct DP subinstances arise. -/
theorem eftfLower_dpSubinstances_card_ge (m : ℕ) :
    m * (m + 1) / 2 ≤ Set.ncard {J : Finset (Fin (2 * m)) |
      IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m) J} := by
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let φ : Fin m × Fin m → Finset (Fin (2 * m)) := fun p ↦ eftfTargetSubset m p.1.val p.2.val
  have hinj : Set.InjOn φ (P : Set (Fin m × Fin m)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hi : p₁.2.val = p₂.2.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hmem : (⟨p₁.2.val, by omega⟩ : Fin (2 * m)) ∈ φ p₁ := by
          simp [φ, eftfTargetSubset, p₁.2.isLt]
        rw [heq] at hmem
        simp [φ, eftfTargetSubset] at hmem; omega
      · have hmem : (⟨p₂.2.val, by omega⟩ : Fin (2 * m)) ∈ φ p₂ := by
          simp [φ, eftfTargetSubset, p₂.2.isLt]
        rw [← heq] at hmem
        simp [φ, eftfTargetSubset] at hmem; omega
    have hℓ : p₁.1.val = p₂.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hmem : (⟨m + p₁.1.val, by omega⟩ : Fin (2 * m)) ∈ φ p₁ := by
          simp [φ, eftfTargetSubset]
        rw [heq] at hmem
        simp [φ, eftfTargetSubset] at hmem; omega
      · have hmem : (⟨m + p₂.1.val, by omega⟩ : Fin (2 * m)) ∈ φ p₂ := by
          simp [φ, eftfTargetSubset]
        rw [← heq] at hmem
        simp [φ, eftfTargetSubset] at hmem; omega
    exact Prod.ext (Fin.ext hℓ) (Fin.ext hi)
  have hsub : ((P.image φ) : Set (Finset (Fin (2 * m)))) ⊆
      {J | IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m) J} := by
    intro J hJ
    rw [Finset.mem_coe, Finset.mem_image] at hJ
    rcases hJ with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact eftfTargetSubset_reachable m hp.2 p.2.isLt
  have hP_card : P.card = m * (m + 1) / 2 := by
    have hsum : P.card = ∑ i : Fin m, (i.val + 1) := by
      have hbi : P = Finset.univ.biUnion fun i : Fin m ↦
          (Finset.Iic i).image (·, i) := by
        ext ⟨a, i⟩; simp [P]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Fin.card_Iic]
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hij ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k + 1)]
    have h2 := two_mul_sum_range_succ m
    omega
  calc
    m * (m + 1) / 2 = P.card := hP_card.symm
    _ = (P.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ = Set.ncard ((P.image φ) : Set (Finset (Fin (2 * m)))) := (Set.ncard_coe_finset _).symm
    _ ≤ Set.ncard {J : Finset (Fin (2 * m)) |
          IsDPSubinstance (eftfLowerStart m) (eftfLowerFinish m) J} :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

end Papers.arxiv_2508_00776
