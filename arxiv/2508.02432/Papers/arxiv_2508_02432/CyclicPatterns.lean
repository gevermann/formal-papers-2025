module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pattern Counts on Cyclic Permutations and Coordinate-Marginal Uniformity

This module proves the consecutive-pair, disjoint-pair, and consecutive-triple pattern-counting
identities on cyclic permutations $\mathfrak{C}_{S, n} \subseteq S_n$, together with
coordinate-marginal uniformity on sign-parity fibers (for $D_n$ and $B_n \setminus D_n$) and
$\mathbb{Z}_r$-color fibers (for $S_{n, r}$), under standard Lean axioms. These combinatorial
identities underpin Lemmas 2.11 and 2.12 (`\label{thm:CLLSY}`, `\label{thm:CLLSY2}`) and their
colored-permutation analogs in Appendix B of Kevin Liu, *Descent sets of cyclic permutations in
types B and D* (`arXiv:2508.02432`).

## Main declarations

- `Papers.«arxiv-2508.02432».not_mapsTo_of_isCyclicPerm`: an $n$-cycle admits no nonempty proper
  invariant subset.
- `Papers.«arxiv-2508.02432».HasSameCyclicAvg`: predicate asserting that a real-valued function on
  `Equiv.Perm (Fin n)` has the same uniform average over `cyclicPerms n` as over all of $S_n$.
- `Papers.«arxiv-2508.02432».two_mul_card_cyclicPerms_lt`,
  `Papers.«arxiv-2508.02432».four_mul_card_cyclicPerms_disjoint_gt`,
  `Papers.«arxiv-2508.02432».six_mul_card_cyclicPerms_triple_lt`,
  `Papers.«arxiv-2508.02432».six_mul_card_cyclicPerms_triple_gt`: exact consecutive-pattern counts
  on `cyclicPerms n` matching $S_n$.
- `Papers.«arxiv-2508.02432».evenSignVecs`, `Papers.«arxiv-2508.02432».oddSignVecs`,
  `Papers.«arxiv-2508.02432».colorVecsIn`: parity-constrained sign vectors and total-color fibers,
  with marginal-uniformity theorems for functions supported on fewer than $n$ coordinates.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.2 (`\label{thm:CLLSY}`, `\label{thm:CLLSY2}`), lines 262–275.
  - Appendix B, lines 1262–1274.
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv

section InvariantSubsetsAndDoubleCounting

/-- A cyclic permutation $\omega \in \mathfrak{C}_{S, n}$ cannot map a nonempty proper subset
$S \subsetneq \mathrm{Fin}\, n$ into itself. -/
theorem not_mapsTo_of_isCyclicPerm {n : ℕ} {ω : Equiv.Perm (Fin n)} (hω : IsCyclicPerm ω)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hcard : S.card < n) :
    ¬ ∀ x ∈ S, ω x ∈ S := by
  intro hmaps
  obtain ⟨x, hx⟩ := hS
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
  have hne_univ : S ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard; exact lt_irrefl n hcard
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y ∉ S := by
    by_contra! hall; exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have himg_eq : S.image ω = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
      (by rw [Finset.card_image_of_injective S ω.injective])
  have hinv : ∀ z ∈ S, ω⁻¹ z ∈ S := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ hz); simpa using hw
  have hzpow : ∀ r : ℤ, (ω ^ r) x ∈ S := fun r ↦ by
    induction r using Int.induction_on with
    | zero => simpa using hx
    | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact hmaps _ ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; exact hinv _ ih
  obtain ⟨r, hr⟩ := (isCyclicPerm_iff_forall_sameCycle hn ω).mp hω x y
  exact hy (hr ▸ hzpow r)

/-- For $n \ge 3$ and $u \ne v$, a cyclic permutation $\omega \in \mathfrak{C}_{S, n}$ cannot map
$\{u, v\}$ into $\{u, v\}$. -/
private lemma not_pair_invariant_of_isCyclicPerm {n : ℕ} (hn : 3 ≤ n)
    {ω : Equiv.Perm (Fin n)} (hω : IsCyclicPerm ω) {u v : Fin n} (huv : u ≠ v) :
    ¬ ((ω u = u ∧ ω v = v) ∨ (ω u = v ∧ ω v = u)) := fun hor ↦ by
  refine not_mapsTo_of_isCyclicPerm (S := {u, v}) hω ⟨u, by simp⟩
    (by rw [Finset.card_pair huv]; omega) fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rcases hor with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [hu]
  · rw [Finset.mem_singleton.mp hx']; rcases hor with ⟨_, hv⟩ | ⟨_, hv⟩ <;> simp [hv]

private lemma card_mul_filter_eq_of_fiber_card {α G : Type*} [Fintype G]
    (S : Finset α) (act invAct : G → α → α)
    (hact : ∀ g x, x ∈ S → act g x ∈ S) (hinv : ∀ g x, x ∈ S → invAct g x ∈ S)
    (hleft : ∀ g x, x ∈ S → invAct g (act g x) = x)
    (hright : ∀ g x, x ∈ S → act g (invAct g x) = x)
    (P : α → Prop) [DecidablePred P] (c : ℕ)
    (hfiber : ∀ x ∈ S, (Finset.univ.filter fun g : G ↦ P (act g x)).card = c) :
    Fintype.card G * (S.filter P).card = c * S.card := by
  classical
  have hbij : ∀ g : G, (S.filter P).card = (S.filter fun x ↦ P (act g x)).card := fun g ↦
    Finset.card_bij (fun x _ ↦ invAct g x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨hinv g x (Finset.mem_filter.mp hx).1,
        by rw [hright g x (Finset.mem_filter.mp hx).1]; exact (Finset.mem_filter.mp hx).2⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [← hright g x₁ (Finset.mem_filter.mp hx₁).1,
          ← hright g x₂ (Finset.mem_filter.mp hx₂).1, heq])
      (fun y hy ↦ ⟨act g y,
        Finset.mem_filter.mpr ⟨hact g y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩,
        hleft g y (Finset.mem_filter.mp hy).1⟩)
  calc
    Fintype.card G * (S.filter P).card
      = ∑ g : G, (S.filter fun x ↦ P (act g x)).card := by
          rw [← Finset.sum_congr rfl fun g _ ↦ hbij g]; simp [Finset.sum_const]
    _ = ∑ g : G, ∑ x ∈ S, if P (act g x) then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ x ∈ S, (Finset.univ.filter fun g : G ↦ P (act g x)).card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ = c * S.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ hfiber x hx]; simp [Finset.sum_const, mul_comm]

private lemma card_mul_filter_cyclicPerms_eq {n : ℕ} {G : Type*} [Fintype G]
    (φ : G → Equiv.Perm (Fin n)) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] (c : ℕ)
    (hfiber : ∀ ω ∈ cyclicPerms n,
      (Finset.univ.filter fun g : G ↦ P (φ g * ω * (φ g)⁻¹)).card = c) :
    Fintype.card G * ((cyclicPerms n).filter P).card = c * (cyclicPerms n).card :=
  card_mul_filter_eq_of_fiber_card (cyclicPerms n)
    (fun g ω ↦ φ g * ω * (φ g)⁻¹) (fun g ω ↦ (φ g)⁻¹ * ω * φ g)
    (fun g ω hω ↦ (mem_cyclicPerms_iff _).mpr (((mem_cyclicPerms_iff _).mp hω).conj (φ g)))
    (fun g ω hω ↦ by
      simpa using (mem_cyclicPerms_iff _).mpr (((mem_cyclicPerms_iff _).mp hω).conj (φ g)⁻¹))
    (fun _ _ _ ↦ by group) (fun _ _ _ ↦ by group) P c hfiber

private lemma card_mul_filter_perm_eq {n : ℕ} {G : Type*} [Fintype G]
    (φ : G → Equiv.Perm (Fin n)) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] (c : ℕ)
    (hfiber : ∀ ω : Equiv.Perm (Fin n),
      (Finset.univ.filter fun g : G ↦ P (ω * φ g)).card = c) :
    Fintype.card G * (Finset.univ.filter P).card = c * Fintype.card (Equiv.Perm (Fin n)) := by
  simpa [Finset.card_univ] using card_mul_filter_eq_of_fiber_card
    (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun g ω ↦ ω * φ g) (fun g ω ↦ ω * (φ g)⁻¹)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ ↦ by group) (fun _ _ _ ↦ by group) P c (fun ω _ ↦ hfiber ω)

end InvariantSubsetsAndDoubleCounting

section CyclicAveragePredicate

/-- Predicate asserting that `F : Equiv.Perm (Fin n) → ℝ` has the same uniform average over
`cyclicPerms n` as over all permutations `Equiv.Perm (Fin n)`. -/
def HasSameCyclicAvg (n : ℕ) (F : Equiv.Perm (Fin n) → ℝ) : Prop :=
  (∑ ω ∈ cyclicPerms n, F ω) / ((cyclicPerms n).card : ℝ) =
    (∑ ω : Equiv.Perm (Fin n), F ω) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

lemma hasSameCyclicAvg_def (n : ℕ) (F : Equiv.Perm (Fin n) → ℝ) :
    HasSameCyclicAvg n F =
      ((∑ ω ∈ cyclicPerms n, F ω) / ((cyclicPerms n).card : ℝ) =
        (∑ ω : Equiv.Perm (Fin n), F ω) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by rfl

@[simp] lemma hasSameCyclicAvg_iff (n : ℕ) (F : Equiv.Perm (Fin n) → ℝ) :
    HasSameCyclicAvg n F ↔
      (∑ ω ∈ cyclicPerms n, F ω) / ((cyclicPerms n).card : ℝ) =
        (∑ ω : Equiv.Perm (Fin n), F ω) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by rfl

theorem card_cyclicPerms_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (cyclicPerms n).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [card_cyclicPerms_succ] using Nat.factorial_pos m

theorem HasSameCyclicAvg.const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    HasSameCyclicAvg n (fun _ ↦ c) := by
  rw [hasSameCyclicAvg_iff]
  have hc1 : ((cyclicPerms n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_cyclicPerms_pos hn).ne'
  have hc2 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc1, mul_div_cancel_left₀ _ hc2]

theorem HasSameCyclicAvg.add {n : ℕ} {F G : Equiv.Perm (Fin n) → ℝ}
    (hF : HasSameCyclicAvg n F) (hG : HasSameCyclicAvg n G) :
    HasSameCyclicAvg n (fun ω ↦ F ω + G ω) := by
  rw [hasSameCyclicAvg_iff] at hF hG ⊢
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div, hF, hG]

theorem HasSameCyclicAvg.sub {n : ℕ} {F G : Equiv.Perm (Fin n) → ℝ}
    (hF : HasSameCyclicAvg n F) (hG : HasSameCyclicAvg n G) :
    HasSameCyclicAvg n (fun ω ↦ F ω - G ω) := by
  rw [hasSameCyclicAvg_iff] at hF hG ⊢
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_div, sub_div, hF, hG]

theorem HasSameCyclicAvg.const_mul {n : ℕ} (c : ℝ) {F : Equiv.Perm (Fin n) → ℝ}
    (hF : HasSameCyclicAvg n F) : HasSameCyclicAvg n (fun ω ↦ c * F ω) := by
  rw [hasSameCyclicAvg_iff] at hF ⊢
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc, hF]

theorem HasSameCyclicAvg.mul_const {n : ℕ} {F : Equiv.Perm (Fin n) → ℝ}
    (hF : HasSameCyclicAvg n F) (c : ℝ) : HasSameCyclicAvg n (fun ω ↦ F ω * c) := by
  simpa only [mul_comm _ c] using hF.const_mul c

theorem HasSameCyclicAvg.sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Equiv.Perm (Fin n) → ℝ)
    (hF : ∀ i ∈ s, HasSameCyclicAvg n (F i)) : HasSameCyclicAvg n (fun ω ↦ ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [hasSameCyclicAvg_iff]; simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, F i ω) = fun ω ↦ F a ω + ∑ i ∈ s, F i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma hasSameCyclicAvg_indicator_of_mul_card {n : ℕ} (hn : 1 ≤ n)
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] (k : ℕ)
    (hcyc : k * ((cyclicPerms n).filter P).card = (cyclicPerms n).card)
    (hperm : k * (Finset.univ.filter P).card = Fintype.card (Equiv.Perm (Fin n))) :
    HasSameCyclicAvg n (fun ω ↦ if P ω then (1 : ℝ) else 0) := by
  rw [hasSameCyclicAvg_iff, Finset.sum_boole, Finset.sum_boole]
  have hc1 : ((cyclicPerms n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_cyclicPerms_pos hn).ne'
  have hc2 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hcycR : (k : ℝ) * (((cyclicPerms n).filter P).card : ℝ) = ((cyclicPerms n).card : ℝ) := by
    exact_mod_cast hcyc
  have hpermR : (k : ℝ) * ((Finset.univ.filter P).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hperm
  rw [div_eq_div_iff hc1 hc2, ← hpermR, ← hcycR]; ring

end CyclicAveragePredicate

section ConsecutivePairPatterns

private lemma val_swap_consec {n i : ℕ} (hi : i + 1 < n) (x : Fin n) :
    (Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩ x).val =
      if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
  let u : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let v : Fin n := ⟨i + 1, hi⟩
  change (Equiv.swap u v x).val = _
  by_cases hx0 : x.val = i
  · rw [(Fin.ext hx0 : x = u), Equiv.swap_apply_left]; simp [u, v]
  · by_cases hx1 : x.val = i + 1
    · rw [(Fin.ext hx1 : x = v), Equiv.swap_apply_right]; simp [u, v]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx0 (congrArg Fin.val h))
        (fun h ↦ hx1 (congrArg Fin.val h))]; simp [hx0, hx1]

private lemma swap_consec_lt_iff {n i : ℕ} (hi : i + 1 < n) {x y : Fin n} (hxy : x ≠ y)
    (hnot : ¬ ((x.val = i ∧ y.val = i + 1) ∨ (x.val = i + 1 ∧ y.val = i))) :
    Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩ x <
        Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩ y ↔ x < y := by
  have hval_ne : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
  rw [Fin.lt_def, Fin.lt_def, val_swap_consec hi x, val_swap_consec hi y]
  split_ifs <;> omega

/-- Exactly half of the permutations in $S_n$ satisfy $\omega(i) < \omega(i + 1)$ for
$i + 1 < n$. -/
theorem two_mul_card_perm_lt {n i : ℕ} (hi : i + 1 < n) :
    2 * (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨i, Nat.lt_of_succ_lt hi⟩ < ω ⟨i + 1, hi⟩).card = Fintype.card (Equiv.Perm (Fin n)) := by
  let u : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let v : Fin n := ⟨i + 1, hi⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have h := card_mul_filter_perm_eq (fun b : Bool ↦ if b then Equiv.swap u v else 1)
    (fun ω ↦ ω u < ω v) 1 fun ω ↦ by
      rw [Finset.card_eq_one]
      rcases lt_or_gt_of_ne (ω.injective.ne huv) with hlt | hgt
      · refine ⟨false, ?_⟩; ext b; cases b <;> simp [hlt, not_lt_of_gt hlt]
      · refine ⟨true, ?_⟩; ext b; cases b <;> simp [hgt, not_lt_of_gt hgt]
  simpa using h

/-- Exactly half of the permutations in $S_n$ satisfy $\omega(i + 1) < \omega(i)$ for
$i + 1 < n$. -/
theorem two_mul_card_perm_gt {n i : ℕ} (hi : i + 1 < n) :
    2 * (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨i + 1, hi⟩ < ω ⟨i, Nat.lt_of_succ_lt hi⟩).card = Fintype.card (Equiv.Perm (Fin n)) := by
  let u : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let v : Fin n := ⟨i + 1, hi⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have h := card_mul_filter_perm_eq (fun b : Bool ↦ if b then Equiv.swap u v else 1)
    (fun ω ↦ ω v < ω u) 1 fun ω ↦ by
      rw [Finset.card_eq_one]
      rcases lt_or_gt_of_ne (ω.injective.ne huv) with hlt | hgt
      · refine ⟨true, ?_⟩; ext b; cases b <;> simp [hlt, not_lt_of_gt hlt]
      · refine ⟨false, ?_⟩; ext b; cases b <;> simp [hgt, not_lt_of_gt hgt]
  simpa using h

/-- For $n \ge 3$ and $i + 1 < n$, exactly half of the cyclic permutations $\omega \in
\mathfrak{C}_{S, n}$ satisfy $\omega(i) < \omega(i + 1)$. -/
theorem two_mul_card_cyclicPerms_lt {n i : ℕ} (hn : 3 ≤ n) (hi : i + 1 < n) :
    2 * ((cyclicPerms n).filter fun ω ↦
      ω ⟨i, Nat.lt_of_succ_lt hi⟩ < ω ⟨i + 1, hi⟩).card = (cyclicPerms n).card := by
  let u : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let v : Fin n := ⟨i + 1, hi⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap u v
  have h := card_mul_filter_cyclicPerms_eq (fun b : Bool ↦ if b then τ else 1)
    (fun ω ↦ ω u < ω v) 1 ?_
  · simpa using h
  · intro ω hω
    have hcyc : IsCyclicPerm ω := (mem_cyclicPerms_iff ω).mp hω
    have hpair := not_pair_invariant_of_isCyclicPerm hn hcyc huv
    have hnot' : ¬ (((ω v).val = i ∧ (ω u).val = i + 1) ∨
        ((ω v).val = i + 1 ∧ (ω u).val = i)) := by
      rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
      · exact hpair (Or.inr ⟨Fin.ext hu, Fin.ext hv⟩)
      · exact hpair (Or.inl ⟨Fin.ext hu, Fin.ext hv⟩)
    have hωuv : ω u ≠ ω v := ω.injective.ne huv
    have hconj_lt : (τ * ω * τ⁻¹) u < (τ * ω * τ⁻¹) v ↔ ω v < ω u := by
      rw [Equiv.swap_inv u v, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact swap_consec_lt_iff hi hωuv.symm hnot'
    rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne hωuv with hlt | hgt
    · refine ⟨false, ?_⟩; ext b; cases b
      · simp [hlt]
      · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, hconj_lt,
          Finset.mem_singleton, reduceCtorEq, iff_false]; exact not_lt_of_gt hlt
    · refine ⟨true, ?_⟩; ext b; cases b
      · simp [not_lt_of_gt hgt]
      · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, hconj_lt,
          Finset.mem_singleton, iff_true]; exact hgt

/-- For $n \ge 3$ and $i + 1 < n$, exactly half of the cyclic permutations $\omega \in
\mathfrak{C}_{S, n}$ satisfy $\omega(i + 1) < \omega(i)$. -/
theorem two_mul_card_cyclicPerms_gt {n i : ℕ} (hn : 3 ≤ n) (hi : i + 1 < n) :
    2 * ((cyclicPerms n).filter fun ω ↦
      ω ⟨i + 1, hi⟩ < ω ⟨i, Nat.lt_of_succ_lt hi⟩).card = (cyclicPerms n).card := by
  let u : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let v : Fin n := ⟨i + 1, hi⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hpart : ((cyclicPerms n).filter fun ω ↦ ω u < ω v).card +
      ((cyclicPerms n).filter fun ω ↦ ¬ ω u < ω v).card = (cyclicPerms n).card :=
    Finset.card_filter_add_card_filter_not _
  have hcompl : ((cyclicPerms n).filter fun ω ↦ ¬ ω u < ω v) =
      (cyclicPerms n).filter fun ω ↦ ω v < ω u := by
    refine Finset.filter_congr fun ω _ ↦ ?_
    have hne : ω u ≠ ω v := ω.injective.ne huv
    exact ⟨fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hne.symm, not_lt_of_gt⟩
  rw [hcompl] at hpart
  have hlt := two_mul_card_cyclicPerms_lt hn hi
  dsimp only [u, v] at hpart
  omega

theorem hasSameCyclicAvg_pair_lt {n i : ℕ} (hn : 3 ≤ n) (hi : i + 1 < n) :
    HasSameCyclicAvg n (fun ω ↦
      if ω ⟨i, Nat.lt_of_succ_lt hi⟩ < ω ⟨i + 1, hi⟩ then (1 : ℝ) else 0) :=
  hasSameCyclicAvg_indicator_of_mul_card (by omega) _ 2
    (two_mul_card_cyclicPerms_lt hn hi) (two_mul_card_perm_lt hi)

theorem hasSameCyclicAvg_pair_gt {n i : ℕ} (hn : 3 ≤ n) (hi : i + 1 < n) :
    HasSameCyclicAvg n (fun ω ↦
      if ω ⟨i + 1, hi⟩ < ω ⟨i, Nat.lt_of_succ_lt hi⟩ then (1 : ℝ) else 0) :=
  hasSameCyclicAvg_indicator_of_mul_card (by omega) _ 2
    (two_mul_card_cyclicPerms_gt hn hi) (two_mul_card_perm_gt hi)

end ConsecutivePairPatterns

section DisjointPairPatterns

private lemma f2_pair_unique (p₁ p₂ B₁ A₂ : Bool) (h : (B₁ && A₂) = false) :
    (Finset.univ.filter fun b : Bool × Bool ↦
      Bool.xor p₁ (Bool.xor b.1 (b.2 && B₁)) = true ∧
        Bool.xor p₂ (Bool.xor b.2 (b.1 && A₂)) = true).card = 1 := by
  revert p₁ p₂ B₁ A₂ h
  decide

private def twoSwapAct {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n) (b : Bool × Bool) :
    Equiv.Perm (Fin n) :=
  (if b.1 then Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ else 1) *
    (if b.2 then Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ else 1)

private lemma val_twoSwapAct {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n)
    (b : Bool × Bool) (x : Fin n) :
    (twoSwapAct hij hj b x).val =
      if b.1 && decide (x.val = i) then i + 1
      else if b.1 && decide (x.val = i + 1) then i
      else if b.2 && decide (x.val = j) then j + 1
      else if b.2 && decide (x.val = j + 1) then j
      else x.val := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · simp [twoSwapAct]
  · simp only [twoSwapAct, Bool.false_eq_true, ↓reduceIte, one_mul, Bool.false_and,
      Bool.true_and, decide_eq_true_eq]
    exact val_swap_consec hj x
  · simp only [twoSwapAct, ↓reduceIte, mul_one, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, decide_eq_true_eq]
    exact val_swap_consec (by omega : i + 1 < n) x
  · simp only [twoSwapAct, ↓reduceIte, Equiv.Perm.mul_apply, Bool.true_and, decide_eq_true_eq]
    rw [val_swap_consec (by omega : i + 1 < n) _, val_swap_consec hj x]
    split_ifs <;> omega

private lemma twoSwapAct_inv {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n) (b : Bool × Bool) :
    (twoSwapAct hij hj b)⁻¹ = twoSwapAct hij hj b := by
  refine inv_eq_iff_mul_eq_one.mpr ?_
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, val_twoSwapAct hij hj b _,
    val_twoSwapAct hij hj b x]
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;>
    split_ifs <;> omega

private lemma twoSwapAct_endpoints {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n)
    (b₁ b₂ : Bool) :
    twoSwapAct hij hj (b₁, b₂) ⟨i, by omega⟩ =
        (if b₁ then ⟨i + 1, by omega⟩ else ⟨i, by omega⟩) ∧
      twoSwapAct hij hj (b₁, b₂) ⟨i + 1, by omega⟩ =
        (if b₁ then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩) ∧
      twoSwapAct hij hj (b₁, b₂) ⟨j, Nat.lt_of_succ_lt hj⟩ =
        (if b₂ then ⟨j + 1, hj⟩ else ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      twoSwapAct hij hj (b₁, b₂) ⟨j + 1, hj⟩ =
        (if b₂ then ⟨j, Nat.lt_of_succ_lt hj⟩ else ⟨j + 1, hj⟩) := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    rw [val_twoSwapAct hij hj (b₁, b₂)] <;>
    cases b₁ <;> cases b₂ <;>
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;>
    split_ifs <;> omega

private def isConsecValPair {n : ℕ} (k : ℕ) (x y : Fin n) : Bool :=
  decide ((x.val = k ∧ y.val = k + 1) ∨ (x.val = k + 1 ∧ y.val = k))

private lemma isConsecValPair_comm {n : ℕ} (k : ℕ) (x y : Fin n) :
    isConsecValPair k x y = isConsecValPair k y x := by
  simp only [isConsecValPair]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  tauto

private lemma decide_swap_consec_lt {n k : ℕ} (hk : k + 1 < n) {x y : Fin n} (hxy : x ≠ y) :
    decide (Equiv.swap (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ⟨k + 1, hk⟩ x <
        Equiv.swap (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ⟨k + 1, hk⟩ y) =
      Bool.xor (decide (x < y)) (isConsecValPair k x y) := by
  by_cases h : (x.val = k ∧ y.val = k + 1) ∨ (x.val = k + 1 ∧ y.val = k)
  · have htrue : isConsecValPair k x y = true := decide_eq_true h
    rw [htrue, Bool.xor_true, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Fin.lt_def,
      val_swap_consec hk x, val_swap_consec hk y]
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
  · have hfalse : isConsecValPair k x y = false := decide_eq_false h
    rw [hfalse, Bool.xor_false]
    exact decide_eq_decide.mpr (swap_consec_lt_iff hk hxy h)

private lemma isConsecValPair_swap_disjoint {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n)
    (x y : Fin n) :
    isConsecValPair i
      (Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ x)
      (Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ y) =
      isConsecValPair i x y := by
  have hval : ∀ z : Fin n,
      ((Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ z).val = i ↔ z.val = i) ∧
        ((Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ z).val = i + 1 ↔
          z.val = i + 1) := fun z ↦ by
    rw [val_swap_consec hj z]
    split_ifs <;> omega
  simp only [isConsecValPair, (hval x).1, (hval x).2, (hval y).1, (hval y).2]

private lemma decide_twoSwapAct_lt {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n)
    (b : Bool × Bool) {x y : Fin n} (hxy : x ≠ y) :
    decide (twoSwapAct hij hj b x < twoSwapAct hij hj b y) =
      Bool.xor (decide (x < y))
        (Bool.xor (b.1 && isConsecValPair i x y) (b.2 && isConsecValPair j x y)) := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · simp [twoSwapAct]
  · simp only [twoSwapAct, Bool.false_eq_true, ↓reduceIte, one_mul, Bool.false_and,
      Bool.true_and, Bool.false_xor]
    exact decide_swap_consec_lt hj hxy
  · simp only [twoSwapAct, ↓reduceIte, Bool.false_eq_true, mul_one, Bool.true_and, Bool.false_and,
      Bool.xor_false]
    exact decide_swap_consec_lt (by omega : i + 1 < n) hxy
  · simp only [twoSwapAct, ↓reduceIte, Equiv.Perm.mul_apply, Bool.true_and]
    let τj : Equiv.Perm (Fin n) := Equiv.swap ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩
    change decide (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (τj x) <
      Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (τj y)) = _
    rw [decide_swap_consec_lt (by omega : i + 1 < n) (τj.injective.ne hxy),
      isConsecValPair_swap_disjoint hij hj x y, decide_swap_consec_lt hj hxy]
    generalize decide (x < y) = p, isConsecValPair i x y = q, isConsecValPair j x y = r
    cases p <;> cases q <;> cases r <;> rfl

/-- For $i + 1 < j$ and $j + 1 < n$, exactly one quarter of the permutations in $S_n$ satisfy
$\omega(i + 1) < \omega(i)$ and $\omega(j + 1) < \omega(j)$. -/
theorem four_mul_card_perm_disjoint_gt {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n) :
    4 * (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩ ∧
        ω ⟨j + 1, hj⟩ < ω ⟨j, Nat.lt_of_succ_lt hj⟩).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  let u₁ : Fin n := ⟨i, by omega⟩
  let v₁ : Fin n := ⟨i + 1, by omega⟩
  let u₂ : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let v₂ : Fin n := ⟨j + 1, hj⟩
  have h := card_mul_filter_perm_eq (twoSwapAct hij hj)
    (fun ω ↦ ω v₁ < ω u₁ ∧ ω v₂ < ω u₂) 1 ?_
  · have hcardG : Fintype.card (Bool × Bool) = 4 := by decide
    rwa [hcardG, one_mul] at h
  · intro ω
    have hne1 : ω u₁ ≠ ω v₁ := ω.injective.ne (fun e ↦ by
      have := congrArg Fin.val e; dsimp [u₁, v₁] at this; omega)
    have hne2 : ω u₂ ≠ ω v₂ := ω.injective.ne (fun e ↦ by
      have := congrArg Fin.val e; dsimp [u₂, v₂] at this; omega)
    rw [Finset.card_eq_one]
    refine ⟨(decide (ω u₁ < ω v₁), decide (ω u₂ < ω v₂)), ?_⟩
    ext ⟨b₁, b₂⟩
    rw [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    obtain ⟨hu₁, hv₁, hu₂, hv₂⟩ := twoSwapAct_endpoints hij hj b₁ b₂
    change (ω (twoSwapAct hij hj (b₁, b₂) ⟨i + 1, by omega⟩) <
        ω (twoSwapAct hij hj (b₁, b₂) ⟨i, by omega⟩) ∧
      ω (twoSwapAct hij hj (b₁, b₂) ⟨j + 1, hj⟩) <
        ω (twoSwapAct hij hj (b₁, b₂) ⟨j, Nat.lt_of_succ_lt hj⟩)) ↔ _
    rw [hu₁, hv₁, hu₂, hv₂]
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    all_goals cases b₁ <;> cases b₂ <;> simp [u₁, v₁, u₂, v₂, h1, h2, not_lt_of_gt h1,
      not_lt_of_gt h2]

/-- For $n \ge 5$, $i + 1 < j$, and $j + 1 < n$, exactly one quarter of the cyclic permutations
$\omega \in \mathfrak{C}_{S, n}$ satisfy $\omega(i + 1) < \omega(i)$ and
$\omega(j + 1) < \omega(j)$. -/
theorem four_mul_card_cyclicPerms_disjoint_gt {n i j : ℕ} (hn : 5 ≤ n) (hij : i + 1 < j)
    (hj : j + 1 < n) :
    4 * ((cyclicPerms n).filter fun ω ↦
      ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩ ∧
        ω ⟨j + 1, hj⟩ < ω ⟨j, Nat.lt_of_succ_lt hj⟩).card =
      (cyclicPerms n).card := by
  let u₁ : Fin n := ⟨i, by omega⟩
  let v₁ : Fin n := ⟨i + 1, by omega⟩
  let u₂ : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let v₂ : Fin n := ⟨j + 1, hj⟩
  have huv1 : u₁ ≠ v₁ := fun e ↦ by have := congrArg Fin.val e; dsimp [u₁, v₁] at this; omega
  have huv2 : u₂ ≠ v₂ := fun e ↦ by have := congrArg Fin.val e; dsimp [u₂, v₂] at this; omega
  have h := card_mul_filter_cyclicPerms_eq (twoSwapAct hij hj)
    (fun ω ↦ ω v₁ < ω u₁ ∧ ω v₂ < ω u₂) 1 ?_
  · have hcardG : Fintype.card (Bool × Bool) = 4 := by decide
    rwa [hcardG, one_mul] at h
  · intro ω hω
    have hcyc : IsCyclicPerm ω := (mem_cyclicPerms_iff ω).mp hω
    have hne1 : ω u₁ ≠ ω v₁ := ω.injective.ne huv1
    have hne2 : ω u₂ ≠ ω v₂ := ω.injective.ne huv2
    have hA₁ : isConsecValPair i (ω v₁) (ω u₁) = false := by
      rw [isConsecValPair, decide_eq_false_iff_not]
      rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
      · exact not_pair_invariant_of_isCyclicPerm (by omega) hcyc huv1
          (Or.inr ⟨Fin.ext hu, Fin.ext hv⟩)
      · exact not_pair_invariant_of_isCyclicPerm (by omega) hcyc huv1
          (Or.inl ⟨Fin.ext hu, Fin.ext hv⟩)
    have hB₂ : isConsecValPair j (ω v₂) (ω u₂) = false := by
      rw [isConsecValPair, decide_eq_false_iff_not]
      rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
      · exact not_pair_invariant_of_isCyclicPerm (by omega) hcyc huv2
          (Or.inr ⟨Fin.ext hu, Fin.ext hv⟩)
      · exact not_pair_invariant_of_isCyclicPerm (by omega) hcyc huv2
          (Or.inl ⟨Fin.ext hu, Fin.ext hv⟩)
    let B₁ : Bool := isConsecValPair j (ω v₁) (ω u₁)
    let A₂ : Bool := isConsecValPair i (ω v₂) (ω u₂)
    have hnotBoth : (B₁ && A₂) = false := by
      by_contra hboth
      have hboth' : (B₁ && A₂) = true := Bool.eq_true_of_not_eq_false hboth
      obtain ⟨hB1t, hA2t⟩ := Bool.and_eq_true_iff.mp hboth'
      simp only [B₁, A₂, isConsecValPair, decide_eq_true_eq] at hB1t hA2t
      let S4 : Finset (Fin n) := {u₁, v₁, u₂, v₂}
      have hcard4 : S4.card < n := by
        have := Finset.card_insert_le u₁ {v₁, u₂, v₂}
        have := Finset.card_insert_le v₁ {u₂, v₂}
        have := Finset.card_insert_le u₂ {v₂}
        have : ({v₂} : Finset (Fin n)).card = 1 := Finset.card_singleton _
        dsimp only [S4]; omega
      refine not_mapsTo_of_isCyclicPerm hcyc ⟨u₁, by simp [S4]⟩ hcard4 fun x hx ↦ ?_
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · rcases hB1t with ⟨_, hu⟩ | ⟨_, hu⟩
        · exact Or.inr (Or.inr (Or.inr (Fin.ext hu)))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext hu)))
      · rcases hB1t with ⟨hv, _⟩ | ⟨hv, _⟩
        · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
      · rcases hA2t with ⟨_, hu⟩ | ⟨_, hu⟩
        · exact Or.inr (Or.inl (Fin.ext hu))
        · exact Or.inl (Fin.ext hu)
      · rcases hA2t with ⟨hv, _⟩ | ⟨hv, _⟩
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Or.inl (Fin.ext hv))
    have hfilt : (Finset.univ.filter fun b : Bool × Bool ↦
        (twoSwapAct hij hj b * ω * (twoSwapAct hij hj b)⁻¹) v₁ <
          (twoSwapAct hij hj b * ω * (twoSwapAct hij hj b)⁻¹) u₁ ∧
        (twoSwapAct hij hj b * ω * (twoSwapAct hij hj b)⁻¹) v₂ <
          (twoSwapAct hij hj b * ω * (twoSwapAct hij hj b)⁻¹) u₂) =
        Finset.univ.filter fun b : Bool × Bool ↦
          Bool.xor (decide (ω v₁ < ω u₁)) (Bool.xor b.1 (b.2 && B₁)) = true ∧
          Bool.xor (decide (ω v₂ < ω u₂)) (Bool.xor b.2 (b.1 && A₂)) = true := by
      refine Finset.filter_congr fun ⟨b₁, b₂⟩ _ ↦ ?_
      rw [twoSwapAct_inv hij hj (b₁, b₂)]
      obtain ⟨hu₁, hv₁, hu₂, hv₂⟩ := twoSwapAct_endpoints hij hj b₁ b₂
      simp only [Equiv.Perm.mul_apply]
      change (twoSwapAct hij hj (b₁, b₂) (ω (twoSwapAct hij hj (b₁, b₂) ⟨i + 1, by omega⟩)) <
          twoSwapAct hij hj (b₁, b₂) (ω (twoSwapAct hij hj (b₁, b₂) ⟨i, by omega⟩)) ∧
        twoSwapAct hij hj (b₁, b₂) (ω (twoSwapAct hij hj (b₁, b₂) ⟨j + 1, hj⟩)) <
          twoSwapAct hij hj (b₁, b₂) (ω (twoSwapAct hij hj (b₁, b₂) ⟨j, Nat.lt_of_succ_lt hj⟩))) ↔ _
      rw [hv₁, hu₁, hv₂, hu₂]
      have hc1 : decide (twoSwapAct hij hj (b₁, b₂)
          (ω (if b₁ then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩)) <
          twoSwapAct hij hj (b₁, b₂)
          (ω (if b₁ then ⟨i + 1, by omega⟩ else ⟨i, by omega⟩))) =
          Bool.xor (decide (ω v₁ < ω u₁)) (Bool.xor b₁ (b₂ && B₁)) := by
        cases b₁
        · change decide (twoSwapAct hij hj (false, b₂) (ω v₁) <
            twoSwapAct hij hj (false, b₂) (ω u₁)) = _
          rw [decide_twoSwapAct_lt hij hj (false, b₂) hne1.symm]
          simp [B₁]
        · change decide (twoSwapAct hij hj (true, b₂) (ω u₁) <
            twoSwapAct hij hj (true, b₂) (ω v₁)) = _
          rw [decide_twoSwapAct_lt hij hj (true, b₂) hne1,
            isConsecValPair_comm i (ω u₁) (ω v₁), hA₁,
            isConsecValPair_comm j (ω u₁) (ω v₁)]
          have hlt_flip : decide (ω u₁ < ω v₁) = !decide (ω v₁ < ω u₁) := by
            rcases lt_or_gt_of_ne hne1 with hlt | hgt
            · simp [hlt, not_lt_of_gt hlt]
            · simp [hgt, not_lt_of_gt hgt]
          rw [hlt_flip]
          change Bool.xor (!decide (ω v₁ < ω u₁)) (Bool.xor (true && false) (b₂ && B₁)) = _
          generalize decide (ω v₁ < ω u₁) = p
          cases p <;> cases b₂ <;> cases B₁ <;> rfl
      have hc2 : decide (twoSwapAct hij hj (b₁, b₂)
          (ω (if b₂ then ⟨j, Nat.lt_of_succ_lt hj⟩ else ⟨j + 1, hj⟩)) <
          twoSwapAct hij hj (b₁, b₂)
          (ω (if b₂ then ⟨j + 1, hj⟩ else ⟨j, Nat.lt_of_succ_lt hj⟩))) =
          Bool.xor (decide (ω v₂ < ω u₂)) (Bool.xor b₂ (b₁ && A₂)) := by
        cases b₂
        · change decide (twoSwapAct hij hj (b₁, false) (ω v₂) <
            twoSwapAct hij hj (b₁, false) (ω u₂)) = _
          rw [decide_twoSwapAct_lt hij hj (b₁, false) hne2.symm]
          simp [A₂]
        · change decide (twoSwapAct hij hj (b₁, true) (ω u₂) <
            twoSwapAct hij hj (b₁, true) (ω v₂)) = _
          rw [decide_twoSwapAct_lt hij hj (b₁, true) hne2,
            isConsecValPair_comm i (ω u₂) (ω v₂),
            isConsecValPair_comm j (ω u₂) (ω v₂), hB₂]
          have hlt_flip : decide (ω u₂ < ω v₂) = !decide (ω v₂ < ω u₂) := by
            rcases lt_or_gt_of_ne hne2 with hlt | hgt
            · simp [hlt, not_lt_of_gt hlt]
            · simp [hgt, not_lt_of_gt hgt]
          rw [hlt_flip]
          change Bool.xor (!decide (ω v₂ < ω u₂)) (Bool.xor (b₁ && A₂) (true && false)) = _
          generalize decide (ω v₂ < ω u₂) = p
          cases p <;> cases b₁ <;> cases A₂ <;> rfl
      have hiff1 : twoSwapAct hij hj (b₁, b₂)
          (ω (if b₁ then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩)) <
          twoSwapAct hij hj (b₁, b₂)
          (ω (if b₁ then ⟨i + 1, by omega⟩ else ⟨i, by omega⟩)) ↔
          Bool.xor (decide (ω v₁ < ω u₁)) (Bool.xor b₁ (b₂ && B₁)) = true := by
        rw [← hc1, decide_eq_true_eq]
      have hiff2 : twoSwapAct hij hj (b₁, b₂)
          (ω (if b₂ then ⟨j, Nat.lt_of_succ_lt hj⟩ else ⟨j + 1, hj⟩)) <
          twoSwapAct hij hj (b₁, b₂)
          (ω (if b₂ then ⟨j + 1, hj⟩ else ⟨j, Nat.lt_of_succ_lt hj⟩)) ↔
          Bool.xor (decide (ω v₂ < ω u₂)) (Bool.xor b₂ (b₁ && A₂)) = true := by
        rw [← hc2, decide_eq_true_eq]
      exact and_congr hiff1 hiff2
    rw [hfilt]
    exact f2_pair_unique _ _ B₁ A₂ hnotBoth

theorem hasSameCyclicAvg_disjoint_gt {n i j : ℕ} (hn : 5 ≤ n) (hij : i + 1 < j)
    (hj : j + 1 < n) :
    HasSameCyclicAvg n (fun ω ↦
      if ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩ ∧
        ω ⟨j + 1, hj⟩ < ω ⟨j, Nat.lt_of_succ_lt hj⟩
      then (1 : ℝ) else 0) :=
  hasSameCyclicAvg_indicator_of_mul_card (by omega) _ 4
    (four_mul_card_cyclicPerms_disjoint_gt hn hij hj) (four_mul_card_perm_disjoint_gt hij hj)

end DisjointPairPatterns

section ConsecutiveTriplePatterns

private def embFin3 {n i : ℕ} (hi : i + 2 < n) (k : Fin 3) : Fin n :=
  ⟨i + k.val, by omega⟩

private lemma embFin3_injective {n i : ℕ} (hi : i + 2 < n) :
    Function.Injective (embFin3 hi) :=
  fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [embFin3] at this; omega)

private lemma embFin3_endpoints {n i : ℕ} (hi : i + 2 < n) :
    (⟨i, by omega⟩ : Fin n) = embFin3 hi 0 ∧
      (⟨i + 1, by omega⟩ : Fin n) = embFin3 hi 1 ∧
      (⟨i + 2, hi⟩ : Fin n) = embFin3 hi 2 :=
  ⟨rfl, rfl, rfl⟩

private def liftPerm3 {n i : ℕ} (hi : i + 2 < n) (g : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin n) where
  toFun x :=
    if hx : i ≤ x.val ∧ x.val ≤ i + 2 then
      ⟨i + (g ⟨x.val - i, by omega⟩).val, by have := (g ⟨x.val - i, by omega⟩).isLt; omega⟩
    else x
  invFun x :=
    if hx : i ≤ x.val ∧ x.val ≤ i + 2 then
      ⟨i + (g.symm ⟨x.val - i, by omega⟩).val,
        by have := (g.symm ⟨x.val - i, by omega⟩).isLt; omega⟩
    else x
  left_inv x := by
    by_cases hx : i ≤ x.val ∧ x.val ≤ i + 2
    · have hx' : i ≤ i + (g ⟨x.val - i, by omega⟩).val ∧
          i + (g ⟨x.val - i, by omega⟩).val ≤ i + 2 := by
        have := (g ⟨x.val - i, by omega⟩).isLt; omega
      apply Fin.ext
      simp only [hx, and_self, ↓reduceDIte, hx']
      have hsub : (⟨i + (g ⟨x.val - i, by omega⟩).val - i, by omega⟩ : Fin 3) =
          g ⟨x.val - i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, g.symm_apply_apply]
      dsimp; omega
    · simp [hx]
  right_inv x := by
    by_cases hx : i ≤ x.val ∧ x.val ≤ i + 2
    · have hx' : i ≤ i + (g.symm ⟨x.val - i, by omega⟩).val ∧
          i + (g.symm ⟨x.val - i, by omega⟩).val ≤ i + 2 := by
        have := (g.symm ⟨x.val - i, by omega⟩).isLt; omega
      apply Fin.ext
      simp only [hx, and_self, ↓reduceDIte, hx']
      have hsub : (⟨i + (g.symm ⟨x.val - i, by omega⟩).val - i, by omega⟩ : Fin 3) =
          g.symm ⟨x.val - i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, g.apply_symm_apply]
      dsimp; omega
    · simp [hx]

private lemma liftPerm3_inv {n i : ℕ} (hi : i + 2 < n) (g : Equiv.Perm (Fin 3)) :
    (liftPerm3 hi g)⁻¹ = liftPerm3 hi g⁻¹ := by ext; rfl

private lemma liftPerm3_apply_emb {n i : ℕ} (hi : i + 2 < n) (g : Equiv.Perm (Fin 3))
    (k : Fin 3) :
    liftPerm3 hi g (embFin3 hi k) = embFin3 hi (g k) := by
  have hk : i ≤ i + k.val ∧ i + k.val ≤ i + 2 := ⟨by omega, by omega⟩
  apply Fin.ext
  simp only [embFin3, liftPerm3, Equiv.coe_fn_mk, hk, and_self, ↓reduceDIte]
  have hsub : (⟨i + k.val - i, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
  rw [hsub]

private lemma liftPerm3_apply_of_not_mem {n i : ℕ} (hi : i + 2 < n) (g : Equiv.Perm (Fin 3))
    {x : Fin n} (hx : ¬ (i ≤ x.val ∧ x.val ≤ i + 2)) :
    liftPerm3 hi g x = x := by simp [liftPerm3, hx]

private lemma card_perm_fin3_lt :
    (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦ h 0 < h 1 ∧ h 1 < h 2).card = 1 := by decide

private lemma card_perm_fin3_gt :
    (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦ h 2 < h 1 ∧ h 1 < h 0).card = 1 := by decide

private lemma card_unique_strict_fin3 {α : Type*} [LinearOrder α] {x : Fin 3 → α}
    (hinj : Function.Injective x) :
    (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        x (g 0) < x (g 1) ∧ x (g 1) < x (g 2)).card = 1 ∧
      (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        x (g 2) < x (g 1) ∧ x (g 1) < x (g 0)).card = 1 := by
  let p : Equiv.Perm (Fin 3) := Tuple.sort x
  have hsmono : StrictMono (x ∘ p) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp p.injective)
  have hlt_iff : ∀ a b : Fin 3, x (p a) < x (p b) ↔ a < b := fun a b ↦ hsmono.lt_iff_lt
  have hp : ∀ k, p (p⁻¹ k) = k := p.apply_symm_apply
  constructor
  · rw [← card_perm_fin3_lt]
    refine Finset.card_bij (fun g _ ↦ p⁻¹ * g)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Equiv.Perm.mul_apply, ← hlt_iff, hp]; exact (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ heq ↦ by simpa using congrArg (p * ·) heq)
      (fun h hh ↦ ⟨p * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Equiv.Perm.mul_apply, hlt_iff]; exact (Finset.mem_filter.mp hh).2⟩, by group⟩)
  · rw [← card_perm_fin3_gt]
    refine Finset.card_bij (fun g _ ↦ p⁻¹ * g)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Equiv.Perm.mul_apply, ← hlt_iff, hp]; exact (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ heq ↦ by simpa using congrArg (p * ·) heq)
      (fun h hh ↦ ⟨p * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Equiv.Perm.mul_apply, hlt_iff]; exact (Finset.mem_filter.mp hh).2⟩, by group⟩)

private def chainValLow (h : Equiv.Perm (Fin 3)) (m : Fin 3) : Fin 4 :=
  match (h⁻¹ m).val with
  | 0 => ⟨(h 1).val + 1, by have := (h 1).isLt; omega⟩
  | 1 => ⟨(h 2).val + 1, by have := (h 2).isLt; omega⟩
  | _ => 0

private def chainValHigh (h : Equiv.Perm (Fin 3)) (m : Fin 3) : Fin 4 :=
  match (h⁻¹ m).val with
  | 0 => ⟨(h 1).val, by have := (h 1).isLt; omega⟩
  | 1 => ⟨(h 2).val, by have := (h 2).isLt; omega⟩
  | _ => 3

private lemma card_chainValLow :
    (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦
        chainValLow h 0 < chainValLow h 1 ∧ chainValLow h 1 < chainValLow h 2).card = 1 ∧
      (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦
        chainValLow h 2 < chainValLow h 1 ∧ chainValLow h 1 < chainValLow h 0).card = 1 := by
  decide

private lemma card_chainValHigh :
    (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦
        chainValHigh h 0 < chainValHigh h 1 ∧ chainValHigh h 1 < chainValHigh h 2).card = 1 ∧
      (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦
        chainValHigh h 2 < chainValHigh h 1 ∧ chainValHigh h 1 < chainValHigh h 0).card = 1 := by
  decide

private lemma six_mul_card_perm_triple_aux {n i : ℕ} (hi : i + 2 < n) (a b c : Fin 3)
    (hfiber : ∀ {x : Fin 3 → Fin n}, Function.Injective x →
      (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        x (g a) < x (g b) ∧ x (g b) < x (g c)).card = 1) :
    6 * (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ω (embFin3 hi a) < ω (embFin3 hi b) ∧ ω (embFin3 hi b) < ω (embFin3 hi c)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  have h := card_mul_filter_perm_eq (liftPerm3 hi)
    (fun ω ↦ ω (embFin3 hi a) < ω (embFin3 hi b) ∧ ω (embFin3 hi b) < ω (embFin3 hi c)) 1 fun ω ↦ by
    rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        (ω * liftPerm3 hi g) (embFin3 hi a) < (ω * liftPerm3 hi g) (embFin3 hi b) ∧
          (ω * liftPerm3 hi g) (embFin3 hi b) < (ω * liftPerm3 hi g) (embFin3 hi c)) =
      Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        ω (embFin3 hi (g a)) < ω (embFin3 hi (g b)) ∧
          ω (embFin3 hi (g b)) < ω (embFin3 hi (g c)) from
      Finset.filter_congr fun g _ ↦ by simp only [Equiv.Perm.mul_apply, liftPerm3_apply_emb hi g]]
    exact hfiber (ω.injective.comp (embFin3_injective hi))
  have hcardG : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rwa [hcardG, one_mul] at h

/-- Exactly one sixth of the permutations in $S_n$ satisfy $\omega(i) < \omega(i + 1) <
\omega(i + 2)$ for $i + 2 < n$. -/
theorem six_mul_card_perm_triple_lt {n i : ℕ} (hi : i + 2 < n) :
    6 * (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨i, by omega⟩ < ω ⟨i + 1, by omega⟩ ∧
        ω ⟨i + 1, by omega⟩ < ω ⟨i + 2, hi⟩).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  obtain ⟨he0, he1, he2⟩ := embFin3_endpoints hi
  rw [he0, he1, he2]
  exact six_mul_card_perm_triple_aux hi 0 1 2 fun hx ↦ (card_unique_strict_fin3 hx).1

/-- Exactly one sixth of the permutations in $S_n$ satisfy $\omega(i + 2) < \omega(i + 1) <
\omega(i)$ for $i + 2 < n$. -/
theorem six_mul_card_perm_triple_gt {n i : ℕ} (hi : i + 2 < n) :
    6 * (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨i + 2, hi⟩ < ω ⟨i + 1, by omega⟩ ∧
        ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  obtain ⟨he0, he1, he2⟩ := embFin3_endpoints hi
  rw [he0, he1, he2]
  exact six_mul_card_perm_triple_aux hi 2 1 0 fun hx ↦ (card_unique_strict_fin3 hx).2

private lemma vec3_injective {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h02 : x₀ ≠ x₂) :
    Function.Injective ![x₀, x₁, x₂] := by
  rintro ⟨_ | _ | _ | a, ha⟩ ⟨_ | _ | _ | b, hb⟩ heq
  · rfl
  · exact absurd heq h01
  · exact absurd heq h02
  · omega
  · exact absurd heq h01.symm
  · rfl
  · exact absurd heq h12
  · omega
  · exact absurd heq h02.symm
  · exact absurd heq h12.symm
  · rfl
  all_goals omega

private lemma cyclic_triple_fiber_cards {n i : ℕ} (hn : 4 ≤ n) (hi : i + 2 < n)
    {ω : Equiv.Perm (Fin n)} (hcyc : IsCyclicPerm ω) :
    (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i, by omega⟩ <
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i + 1, by omega⟩ ∧
        (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i + 1, by omega⟩ <
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i + 2, hi⟩).card = 1 ∧
      (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
        (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i + 2, hi⟩ <
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i + 1, by omega⟩ ∧
        (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i + 1, by omega⟩ <
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) ⟨i, by omega⟩).card = 1 := by
  obtain ⟨he0, he1, he2⟩ := embFin3_endpoints hi
  rw [he0, he1, he2]
  let e : Fin 3 → Fin n := embFin3 hi
  have he_inj : Function.Injective e := embFin3_injective hi
  let I : Finset (Fin n) := Finset.univ.image e
  let V : Finset (Fin n) := I.image ω
  have hmemV_iff : ∀ y : Fin n, y ∈ V ↔ ∃ k : Fin 3, ω (e k) = y := fun y ↦ by simp [V, I]
  have hI_mem : ∀ x : Fin n, x ∈ I ↔ i ≤ x.val ∧ x.val ≤ i + 2 := fun x ↦ by
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and, e, embFin3]
    exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; dsimp; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨x.val - i, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  have hI_card : I.card = 3 := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  have hV_card : V.card = 3 := by rw [Finset.card_image_of_injective I ω.injective, hI_card]
  have hVI_le : (V ∩ I).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hI_card
  have hVI_ne3 : (V ∩ I).card ≠ 3 := fun h3 ↦ by
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hV_card, h3])
    refine not_mapsTo_of_isCyclicPerm hcyc ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0)⟩
      (by omega : I.card < n) fun x hx ↦ ?_
    have hxV : ω x ∈ V := Finset.mem_image_of_mem ω hx
    exact (Finset.mem_inter.mp (heq ▸ hxV)).2
  have heval : ∀ (g : Equiv.Perm (Fin 3)) (m : Fin 3),
      (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e m) = liftPerm3 hi g (ω (e (g⁻¹ m))) :=
    fun g m ↦ by
      rw [liftPerm3_inv hi g, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact congrArg (liftPerm3 hi g) (congrArg ω (liftPerm3_apply_emb hi g⁻¹ m))
  by_cases hle1 : (V ∩ I).card ≤ 1
  · have haux : ∀ (g : Equiv.Perm (Fin 3)) {a b : Fin n},
        a ∈ V → b ∈ V → a < b → liftPerm3 hi g a < liftPerm3 hi g b := fun g {a b} ha hb hab ↦ by
      by_cases haI : a ∈ I
      · have hbI : b ∉ I := fun hbI ↦ by
          have hc2 := Finset.card_le_card (show ({a, b} : Finset (Fin n)) ⊆ V ∩ I from fun z hz ↦
            by rcases Finset.mem_insert.mp hz with rfl | hz'
               · exact Finset.mem_inter.mpr ⟨ha, haI⟩
               · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hb, hbI⟩)
          rw [Finset.card_pair hab.ne] at hc2; omega
        rw [liftPerm3_apply_of_not_mem hi g (mt (hI_mem b).mpr hbI)]
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp haI
        rw [liftPerm3_apply_emb hi g k, Fin.lt_def]
        have := mt (hI_mem b).mpr hbI; have : i + k.val < b.val := hab; have := (g k).isLt
        dsimp [embFin3]; omega
      · rw [liftPerm3_apply_of_not_mem hi g (mt (hI_mem a).mpr haI)]
        by_cases hbI : b ∈ I
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hbI
          rw [liftPerm3_apply_emb hi g k, Fin.lt_def]
          have := mt (hI_mem a).mpr haI; have : a.val < i + k.val := hab; have := k.isLt
          dsimp [embFin3]; omega
        · rwa [liftPerm3_apply_of_not_mem hi g (mt (hI_mem b).mpr hbI)]
    have hmonoV : ∀ (g : Equiv.Perm (Fin 3)) {u v : Fin n}, u ∈ V → v ∈ V →
        (liftPerm3 hi g u < liftPerm3 hi g v ↔ u < v) := fun g u v hu hv ↦
      ⟨fun hlt ↦ by
        rcases lt_trichotomy u v with huv | rfl | hvu
        · exact huv
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (haux g hv hu hvu) (not_lt_of_gt hlt), haux g hu hv⟩
    have hpair := card_unique_strict_fin3 (x := fun k : Fin 3 ↦ ω (e k))
      (ω.injective.comp he_inj)
    have hbij_inv : ∀ (P : Equiv.Perm (Fin 3) → Prop) [DecidablePred P],
        (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦ P g⁻¹).card =
          (Finset.univ.filter P).card := fun P _ ↦
      Finset.card_bij (fun g _ ↦ g⁻¹)
        (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ _ _ h ↦ inv_injective h)
        (fun b hb ↦ ⟨b⁻¹, by simpa using hb, inv_inv b⟩)
    have hmemV : ∀ k : Fin 3, ω (e k) ∈ V := fun k ↦ (hmemV_iff _).mpr ⟨k, rfl⟩
    constructor
    · rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 0) <
            (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 1) ∧
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 1) <
            (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 2)) =
          Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
            (fun h : Equiv.Perm (Fin 3) ↦ ω (e (h 0)) < ω (e (h 1)) ∧
              ω (e (h 1)) < ω (e (h 2))) g⁻¹ from
        Finset.filter_congr fun g _ ↦ by simp only [heval, hmonoV g (hmemV _) (hmemV _)]]
      exact (hbij_inv (fun h ↦ ω (e (h 0)) < ω (e (h 1)) ∧ ω (e (h 1)) < ω (e (h 2)))).trans
        hpair.1
    · rw [show (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 2) <
            (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 1) ∧
          (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 1) <
            (liftPerm3 hi g * ω * (liftPerm3 hi g)⁻¹) (e 0)) =
          Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦
            (fun h : Equiv.Perm (Fin 3) ↦ ω (e (h 2)) < ω (e (h 1)) ∧
              ω (e (h 1)) < ω (e (h 0))) g⁻¹ from
        Finset.filter_congr fun g _ ↦ by simp only [heval, hmonoV g (hmemV _) (hmemV _)]]
      exact (hbij_inv (fun h ↦ ω (e (h 2)) < ω (e (h 1)) ∧ ω (e (h 1)) < ω (e (h 0)))).trans
        hpair.2
  · have hVI2 : (V ∩ I).card = 2 := by omega
    have hVdiff_card : (V \ I).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter V I; omega
    have hIdiff_card : (I \ V).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter I V
      rw [Finset.inter_comm] at h; omega
    obtain ⟨z, hz_sdiff⟩ := Finset.card_eq_one.mp hVdiff_card
    obtain ⟨hzV, hz_notI⟩ := Finset.mem_sdiff.mp (hz_sdiff ▸ Finset.mem_singleton_self z)
    obtain ⟨k₂, hk₂z⟩ := (hmemV_iff z).mp hzV
    obtain ⟨w₀, hw₀_sdiff⟩ := Finset.card_eq_one.mp hIdiff_card
    obtain ⟨hw₀I, hw₀_notV⟩ := Finset.mem_sdiff.mp (hw₀_sdiff ▸ Finset.mem_singleton_self w₀)
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hw₀I
    have hinI_of_ne : ∀ k : Fin 3, k ≠ k₂ → ω (e k) ∈ I := fun k hk ↦ by
      by_contra hk_notI
      have hmem : ω (e k) ∈ V \ I := Finset.mem_sdiff.mpr ⟨(hmemV_iff _).mpr ⟨k, rfl⟩, hk_notI⟩
      rw [hz_sdiff, Finset.mem_singleton] at hmem
      exact hk (he_inj (ω.injective (hmem.trans hk₂z.symm)))
    have hk₀_ne_k₂ : k₀ ≠ k₂ := fun heq ↦ by
      subst heq
      let S2 : Finset (Fin n) := I.erase (e k₀)
      have hS2_card : S2.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ k₀)), hI_card]
      obtain ⟨u₀, hu₀⟩ : S2.Nonempty := Finset.card_pos.mp (by omega)
      refine not_mapsTo_of_isCyclicPerm hcyc ⟨u₀, hu₀⟩ (by omega : S2.card < n) fun x hx ↦ ?_
      obtain ⟨hx_ne, hxI⟩ := Finset.mem_erase.mp hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxI
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hw₀_notV ((hmemV_iff _).mpr ⟨k, h⟩), hinI_of_ne k fun h ↦ hx_ne (congrArg e h)⟩
    have huniv_rem : ((Finset.univ.erase k₀).erase k₂ : Finset (Fin 3)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk₀_ne_k₂.symm, Finset.mem_univ k₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
    obtain ⟨k₁, hk₁_eq⟩ := Finset.card_eq_one.mp huniv_rem
    have hk₁_mem : k₁ ∈ (Finset.univ.erase k₀).erase k₂ := hk₁_eq ▸ Finset.mem_singleton_self k₁
    have hk₁_ne_k₂ : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₁_mem).1
    have hk₁_ne_k₀ : k₁ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁_mem).2).1
    have hk_tri : ∀ k : Fin 3, k = k₀ ∨ k = k₁ ∨ k = k₂ := fun k ↦ by
      by_cases h0 : k = k₀
      · exact Or.inl h0
      · by_cases h2 : k = k₂
        · exact Or.inr (Or.inr h2)
        · have hm : k ∈ (Finset.univ.erase k₀).erase k₂ :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ k⟩⟩
          exact Or.inr (Or.inl (Finset.mem_singleton.mp (hk₁_eq ▸ hm)))
    obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (hinI_of_ne k₁ hk₁_ne_k₂)
    have hm₁_ne_k₀ : m₁ ≠ k₀ := fun h ↦
      hw₀_notV ((hmemV_iff _).mpr ⟨k₁, hm₁.symm.trans (congrArg e h)⟩)
    have hm₁_ne_k₁ : m₁ ≠ k₁ := fun h ↦
      not_mapsTo_of_isCyclicPerm hcyc ⟨e k₁, Finset.mem_singleton_self _⟩
        (by rw [Finset.card_singleton]; omega) fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx, hm₁.symm.trans (congrArg e h)]
          exact Finset.mem_singleton_self _
    have hm₁_eq_k₂ : m₁ = k₂ := by
      rcases hk_tri m₁ with rfl | rfl | rfl
      · exact absurd rfl hm₁_ne_k₀
      · exact absurd rfl hm₁_ne_k₁
      · rfl
    have hωk₁ : ω (e k₁) = e k₂ := hm₁.symm.trans (congrArg e hm₁_eq_k₂)
    obtain ⟨m₀, _, hm₀⟩ := Finset.mem_image.mp (hinI_of_ne k₀ hk₀_ne_k₂)
    have hm₀_ne_k₀ : m₀ ≠ k₀ := fun h ↦
      hw₀_notV ((hmemV_iff _).mpr ⟨k₀, hm₀.symm.trans (congrArg e h)⟩)
    have hm₀_ne_k₂ : m₀ ≠ k₂ := fun h ↦
      hk₁_ne_k₀.symm (he_inj (ω.injective ((hm₀.symm.trans (congrArg e h)).trans hωk₁.symm)))
    have hm₀_eq_k₁ : m₀ = k₁ := by
      rcases hk_tri m₀ with rfl | rfl | rfl
      · exact absurd rfl hm₀_ne_k₀
      · rfl
      · exact absurd rfl hm₀_ne_k₂
    have hωk₀ : ω (e k₀) = e k₁ := hm₀.symm.trans (congrArg e hm₀_eq_k₁)
    let π : Equiv.Perm (Fin 3) := Equiv.ofBijective ![k₀, k₁, k₂]
      (Finite.injective_iff_bijective.mp (vec3_injective hk₁_ne_k₀.symm hk₁_ne_k₂ hk₀_ne_k₂))
    have hz_not_bnd : ¬ (i ≤ z.val ∧ z.val ≤ i + 2) := mt (hI_mem z).mpr hz_notI
    have hchain_eval : ∀ (h : Equiv.Perm (Fin 3)) (m : Fin 3),
        (liftPerm3 hi (h * π⁻¹) * ω * (liftPerm3 hi (h * π⁻¹))⁻¹) (e m) =
          match (h⁻¹ m).val with | 0 => e (h 1) | 1 => e (h 2) | _ => z := fun h m ↦ by
      rw [heval (h * π⁻¹) m, show (h * π⁻¹)⁻¹ m = π (h⁻¹ m) by simp [mul_inv_rev]]
      rcases h⁻¹ m with ⟨_ | _ | _ | v, hvlt⟩
      · change liftPerm3 hi (h * π⁻¹) (ω (e k₀)) = e (h 1)
        rw [hωk₀, show k₁ = π 1 from rfl, liftPerm3_apply_emb hi (h * π⁻¹) (π 1)]; simp [e]
      · change liftPerm3 hi (h * π⁻¹) (ω (e k₁)) = e (h 2)
        rw [hωk₁, show k₂ = π 2 from rfl, liftPerm3_apply_emb hi (h * π⁻¹) (π 2)]; simp [e]
      · change liftPerm3 hi (h * π⁻¹) (ω (e k₂)) = z
        rw [hk₂z, liftPerm3_apply_of_not_mem hi (h * π⁻¹) hz_not_bnd]
      · omega
    have hbij_mul : ∀ (P : Equiv.Perm (Fin 3) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (Finset.univ.filter fun h : Equiv.Perm (Fin 3) ↦ P (h * π⁻¹)).card := fun P _ ↦
      Finset.card_bij (fun g _ ↦ g * π)
        (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [mul_assoc] using (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ _ _ heq ↦ by simpa using congrArg (· * π⁻¹) heq)
        (fun h hh ↦ ⟨h * π⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hh).2⟩, by group⟩)
    rcases (by omega : z.val < i ∨ i + 2 < z.val) with hz_lt | hz_gt
    · have hcmp : ∀ (h : Equiv.Perm (Fin 3)) (m₁ m₂ : Fin 3),
          (liftPerm3 hi (h * π⁻¹) * ω * (liftPerm3 hi (h * π⁻¹))⁻¹) (e m₁) <
            (liftPerm3 hi (h * π⁻¹) * ω * (liftPerm3 hi (h * π⁻¹))⁻¹) (e m₂) ↔
          chainValLow h m₁ < chainValLow h m₂ := fun h m₁ m₂ ↦ by
        rw [hchain_eval h m₁, hchain_eval h m₂, Fin.lt_def, Fin.lt_def]
        dsimp only [chainValLow]
        rcases h⁻¹ m₁ with ⟨_ | _ | _ | v₁, hv₁⟩ <;>
          rcases h⁻¹ m₂ with ⟨_ | _ | _ | v₂, hv₂⟩ <;>
          (have := (h 1).isLt; have := (h 2).isLt; simp only [e, embFin3]; omega)
      exact ⟨by rw [hbij_mul, ← card_chainValLow.1]; congr 1
                exact Finset.filter_congr fun h _ ↦ by rw [hcmp h 0 1, hcmp h 1 2],
        by rw [hbij_mul, ← card_chainValLow.2]; congr 1
           exact Finset.filter_congr fun h _ ↦ by rw [hcmp h 2 1, hcmp h 1 0]⟩
    · have hcmp : ∀ (h : Equiv.Perm (Fin 3)) (m₁ m₂ : Fin 3),
          (liftPerm3 hi (h * π⁻¹) * ω * (liftPerm3 hi (h * π⁻¹))⁻¹) (e m₁) <
            (liftPerm3 hi (h * π⁻¹) * ω * (liftPerm3 hi (h * π⁻¹))⁻¹) (e m₂) ↔
          chainValHigh h m₁ < chainValHigh h m₂ := fun h m₁ m₂ ↦ by
        rw [hchain_eval h m₁, hchain_eval h m₂, Fin.lt_def, Fin.lt_def]
        dsimp only [chainValHigh]
        rcases h⁻¹ m₁ with ⟨_ | _ | _ | v₁, hv₁⟩ <;>
          rcases h⁻¹ m₂ with ⟨_ | _ | _ | v₂, hv₂⟩ <;>
          (have := (h 1).isLt; have := (h 2).isLt; simp only [e, embFin3]; omega)
      exact ⟨by rw [hbij_mul, ← card_chainValHigh.1]; congr 1
                exact Finset.filter_congr fun h _ ↦ by rw [hcmp h 0 1, hcmp h 1 2],
        by rw [hbij_mul, ← card_chainValHigh.2]; congr 1
           exact Finset.filter_congr fun h _ ↦ by rw [hcmp h 2 1, hcmp h 1 0]⟩

/-- For $n \ge 4$ and $i + 2 < n$, exactly one sixth of the cyclic permutations $\omega \in
\mathfrak{C}_{S, n}$ satisfy $\omega(i) < \omega(i + 1) < \omega(i + 2)$. -/
theorem six_mul_card_cyclicPerms_triple_lt {n i : ℕ} (hn : 4 ≤ n) (hi : i + 2 < n) :
    6 * ((cyclicPerms n).filter fun ω ↦
      ω ⟨i, by omega⟩ < ω ⟨i + 1, by omega⟩ ∧
        ω ⟨i + 1, by omega⟩ < ω ⟨i + 2, hi⟩).card = (cyclicPerms n).card := by
  have h := card_mul_filter_cyclicPerms_eq (liftPerm3 hi)
    (fun ω ↦ ω ⟨i, by omega⟩ < ω ⟨i + 1, by omega⟩ ∧ ω ⟨i + 1, by omega⟩ < ω ⟨i + 2, hi⟩) 1
    fun ω hω ↦ (cyclic_triple_fiber_cards hn hi ((mem_cyclicPerms_iff ω).mp hω)).1
  have hcardG : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rwa [hcardG, one_mul] at h

/-- For $n \ge 4$ and $i + 2 < n$, exactly one sixth of the cyclic permutations $\omega \in
\mathfrak{C}_{S, n}$ satisfy $\omega(i + 2) < \omega(i + 1) < \omega(i)$. -/
theorem six_mul_card_cyclicPerms_triple_gt {n i : ℕ} (hn : 4 ≤ n) (hi : i + 2 < n) :
    6 * ((cyclicPerms n).filter fun ω ↦
      ω ⟨i + 2, hi⟩ < ω ⟨i + 1, by omega⟩ ∧
        ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩).card = (cyclicPerms n).card := by
  have h := card_mul_filter_cyclicPerms_eq (liftPerm3 hi)
    (fun ω ↦ ω ⟨i + 2, hi⟩ < ω ⟨i + 1, by omega⟩ ∧ ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩) 1
    fun ω hω ↦ (cyclic_triple_fiber_cards hn hi ((mem_cyclicPerms_iff ω).mp hω)).2
  have hcardG : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rwa [hcardG, one_mul] at h

theorem hasSameCyclicAvg_triple_lt {n i : ℕ} (hn : 4 ≤ n) (hi : i + 2 < n) :
    HasSameCyclicAvg n (fun ω ↦
      if ω ⟨i, by omega⟩ < ω ⟨i + 1, by omega⟩ ∧ ω ⟨i + 1, by omega⟩ < ω ⟨i + 2, hi⟩
      then (1 : ℝ) else 0) :=
  hasSameCyclicAvg_indicator_of_mul_card (by omega) _ 6
    (six_mul_card_cyclicPerms_triple_lt hn hi) (six_mul_card_perm_triple_lt hi)

theorem hasSameCyclicAvg_triple_gt {n i : ℕ} (hn : 4 ≤ n) (hi : i + 2 < n) :
    HasSameCyclicAvg n (fun ω ↦
      if ω ⟨i + 2, hi⟩ < ω ⟨i + 1, by omega⟩ ∧ ω ⟨i + 1, by omega⟩ < ω ⟨i, by omega⟩
      then (1 : ℝ) else 0) :=
  hasSameCyclicAvg_indicator_of_mul_card (by omega) _ 6
    (six_mul_card_cyclicPerms_triple_gt hn hi) (six_mul_card_perm_triple_gt hi)

end ConsecutiveTriplePatterns

section CoordinateMarginalUniformity

/-- The number of `true` coordinates in a Boolean sign vector `s : Fin n → Bool`. -/
def signTrueCount {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ s k = true).card

lemma signTrueCount_def {n : ℕ} (s : Fin n → Bool) :
    signTrueCount s = (Finset.univ.filter fun k : Fin n ↦ s k = true).card := by rfl

/-- Sign vectors `s : Fin n → Bool` with an even number of `true` coordinates (Type-$D$ signs). -/
def evenSignVecs (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun s ↦ Even (signTrueCount s)

/-- Sign vectors `s : Fin n → Bool` with an odd number of `true` coordinates. -/
def oddSignVecs (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun s ↦ ¬ Even (signTrueCount s)

@[simp] lemma mem_evenSignVecs_iff {n : ℕ} (s : Fin n → Bool) :
    s ∈ evenSignVecs n ↔ Even (signTrueCount s) := by simp [evenSignVecs]

@[simp] lemma mem_oddSignVecs_iff {n : ℕ} (s : Fin n → Bool) :
    s ∈ oddSignVecs n ↔ ¬ Even (signTrueCount s) := by simp [oddSignVecs]

private lemma exists_notMem_of_card_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) :
    ∃ u : Fin n, u ∉ S := by
  by_contra! hall
  have heq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [heq, Finset.card_univ, Fintype.card_fin] at hS
  exact lt_irrefl n hS

private lemma update_not_involutive {n : ℕ} (s : Fin n → Bool) (u : Fin n) :
    Function.update (Function.update s u (!s u)) u (!(Function.update s u (!s u) u)) = s := by
  ext k; by_cases hku : k = u
  · subst k; simp
  · simp [hku]

private lemma update_not_injective {n : ℕ} (u : Fin n) :
    Function.Injective (fun s : Fin n → Bool ↦ Function.update s u (!s u)) := fun s₁ s₂ heq ↦ by
  dsimp only at heq
  rw [← update_not_involutive s₁ u, ← update_not_involutive s₂ u, heq]

private lemma even_signTrueCount_update_not_iff {n : ℕ} (s : Fin n → Bool) (u : Fin n) :
    Even (signTrueCount (Function.update s u (!s u))) ↔ ¬ Even (signTrueCount s) := by
  cases hsu : s u
  · have hfilt : (Finset.univ.filter fun k : Fin n ↦ Function.update s u true k = true) =
        insert u (Finset.univ.filter fun k : Fin n ↦ s k = true) := by
      ext k; by_cases hku : k = u
      · subst k; simp [hsu]
      · simp [hku]
    have hnot : u ∉ Finset.univ.filter fun k : Fin n ↦ s k = true := by simp [hsu]
    have hcard : signTrueCount (Function.update s u true) = signTrueCount s + 1 := by
      rw [signTrueCount_def, signTrueCount_def, hfilt, Finset.card_insert_of_notMem hnot]
    simp only [Bool.not_false, hcard, Nat.even_add_one]
  · have hfilt : (Finset.univ.filter fun k : Fin n ↦ Function.update s u false k = true) =
        (Finset.univ.filter fun k : Fin n ↦ s k = true).erase u := by
      ext k; by_cases hku : k = u
      · subst k; simp [hsu]
      · simp [hku]
    have hmem : u ∈ Finset.univ.filter fun k : Fin n ↦ s k = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsu⟩
    have hpos : 1 ≤ signTrueCount s := by
      rw [signTrueCount_def]; exact Finset.card_pos.mpr ⟨u, hmem⟩
    have hcard : signTrueCount (Function.update s u false) = signTrueCount s - 1 := by
      rw [signTrueCount_def, signTrueCount_def, hfilt, Finset.card_erase_of_mem hmem]
    simp [Bool.not_true, hcard, Nat.even_sub hpos]

/-- Cardinality of `evenSignVecs n` and `oddSignVecs n` for $n \ge 1$. -/
theorem card_evenSignVecs_and_oddSignVecs {n : ℕ} (hn : 1 ≤ n) :
    2 * (evenSignVecs n).card = 2 ^ n ∧ 2 * (oddSignVecs n).card = 2 ^ n := by
  let u : Fin n := ⟨0, hn⟩
  have hbij : (evenSignVecs n).card = (oddSignVecs n).card :=
    Finset.card_bij (fun s _ ↦ Function.update s u (!s u))
      (fun s hs ↦ by
        rw [mem_oddSignVecs_iff, even_signTrueCount_update_not_iff]
        exact not_not.mpr ((mem_evenSignVecs_iff s).mp hs))
      (fun _ _ _ _ heq ↦ update_not_injective u heq)
      (fun s hs ↦ ⟨Function.update s u (!s u), by
        rw [mem_evenSignVecs_iff, even_signTrueCount_update_not_iff]
        exact (mem_oddSignVecs_iff s).mp hs, update_not_involutive s u⟩)
  have hpart : (evenSignVecs n).card + (oddSignVecs n).card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun s ↦ Even (signTrueCount s))
    simpa [evenSignVecs, oddSignVecs, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
      using h
  omega

/-- Coordinate-marginal uniformity on parity fibers: any function $\varphi : (\mathrm{Fin}\, n \to
\mathrm{Bool}) \to \mathbb{R}$ supported on $S$ with $|S| < n$ has the same average on
`evenSignVecs n` and `oddSignVecs n` as on all of `Fin n → Bool`. -/
theorem avg_signParity_eq_of_supported {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n)
    {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ s₁ s₂ : Fin n → Bool, (∀ k ∈ S, s₁ k = s₂ k) → φ s₁ = φ s₂) :
    (∑ s ∈ evenSignVecs n, φ s) / ((evenSignVecs n).card : ℝ) =
        (∑ s : Fin n → Bool, φ s) / (Fintype.card (Fin n → Bool) : ℝ) ∧
      (∑ s ∈ oddSignVecs n, φ s) / ((oddSignVecs n).card : ℝ) =
        (∑ s : Fin n → Bool, φ s) / (Fintype.card (Fin n → Bool) : ℝ) := by
  obtain ⟨u, hu⟩ := exists_notMem_of_card_lt hS
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hS)
  have hflip_eq : ∀ s : Fin n → Bool, φ (Function.update s u (!s u)) = φ s := fun s ↦
    hφ _ _ fun k hk ↦ by simp [show k ≠ u from fun h ↦ hu (h ▸ hk)]
  have hsum_eq : (∑ s ∈ evenSignVecs n, φ s) = ∑ s ∈ oddSignVecs n, φ s :=
    Finset.sum_bij (fun s _ ↦ Function.update s u (!s u))
      (fun s hs ↦ by
        rw [mem_oddSignVecs_iff, even_signTrueCount_update_not_iff]
        exact not_not.mpr ((mem_evenSignVecs_iff s).mp hs))
      (fun _ _ _ _ heq ↦ update_not_injective u heq)
      (fun s hs ↦ ⟨Function.update s u (!s u), by
        rw [mem_evenSignVecs_iff, even_signTrueCount_update_not_iff]
        exact (mem_oddSignVecs_iff s).mp hs, update_not_involutive s u⟩)
      (fun s _ ↦ (hflip_eq s).symm)
  have hpart_sum : (∑ s ∈ evenSignVecs n, φ s) + (∑ s ∈ oddSignVecs n, φ s) =
      ∑ s : Fin n → Bool, φ s :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ Even (signTrueCount s)) φ
  obtain ⟨hce, hco⟩ := card_evenSignVecs_and_oddSignVecs hn
  have hunivR : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hceR : 2 * ((evenSignVecs n).card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hce
  have hcoR : 2 * ((oddSignVecs n).card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hco
  have hce_ne : ((evenSignVecs n).card : ℝ) ≠ 0 := by linarith
  have hco_ne : ((oddSignVecs n).card : ℝ) ≠ 0 := by linarith
  rw [hunivR]
  exact ⟨by rw [div_eq_div_iff hce_ne h2pow_pos.ne', ← hceR, ← hpart_sum, hsum_eq]; ring,
    by rw [div_eq_div_iff hco_ne h2pow_pos.ne', ← hcoR, ← hpart_sum, hsum_eq]; ring⟩

/-- Color vectors $\tau : \mathrm{Fin}\, n \to \mathbb{Z}_r$ whose coordinate sum lies in $C$. -/
def colorVecsIn (r n : ℕ) [NeZero r] (C : Finset (ZMod r)) : Finset (Fin n → ZMod r) :=
  Finset.univ.filter fun τ ↦ (∑ i : Fin n, τ i) ∈ C

@[simp] lemma mem_colorVecsIn_iff {r n : ℕ} [NeZero r] (C : Finset (ZMod r))
    (τ : Fin n → ZMod r) :
    τ ∈ colorVecsIn r n C ↔ (∑ i : Fin n, τ i) ∈ C := by simp [colorVecsIn]

private def colorFib (r n : ℕ) [NeZero r] (c : ZMod r) : Finset (Fin n → ZMod r) :=
  Finset.univ.filter fun τ ↦ (∑ i : Fin n, τ i) = c

private lemma pairwiseDisjoint_colorFib {r n : ℕ} [NeZero r] (T : Finset (ZMod r)) :
    (T : Set (ZMod r)).PairwiseDisjoint (colorFib r n) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne
    ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma colorVecsIn_eq_biUnion {r n : ℕ} [NeZero r] (C : Finset (ZMod r)) :
    colorVecsIn r n C = C.biUnion (colorFib r n) := by ext; simp [colorVecsIn, colorFib]

private lemma univ_colorVecs_eq_biUnion (r n : ℕ) [NeZero r] :
    (Finset.univ : Finset (Fin n → ZMod r)) = Finset.univ.biUnion (colorFib r n) := by
  ext; simp [colorFib]

private lemma update_add_sub_cancel {r n : ℕ} (τ : Fin n → ZMod r) (u : Fin n) (c : ZMod r) :
    Function.update (Function.update τ u (τ u + c)) u
      ((Function.update τ u (τ u + c)) u - c) = τ := by
  ext k; by_cases hku : k = u
  · subst k; simp
  · simp [hku]

private lemma update_sub_injective {r n : ℕ} (u : Fin n) (c : ZMod r) :
    Function.Injective (fun τ : Fin n → ZMod r ↦ Function.update τ u (τ u - c)) := by
  intro τ₁ τ₂ heq
  dsimp only at heq
  ext k
  by_cases hku : k = u
  · subst k
    have h := congrFun heq u
    rw [Function.update_self, Function.update_self] at h
    exact sub_left_injective h
  · simpa [hku] using congrFun heq k

private lemma sum_update_add_zmod {r n : ℕ} (τ : Fin n → ZMod r) (u : Fin n) (δ : ZMod r) :
    (∑ i : Fin n, Function.update τ u (τ u + δ) i) = (∑ i : Fin n, τ i) + δ := by
  have hrest : ∑ i ∈ Finset.univ.erase u, Function.update τ u (τ u + δ) i =
      ∑ i ∈ Finset.univ.erase u, τ i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), Function.update_self, hrest]
  ring

/-- For $n \ge 1$ and $r \ge 1$, `colorVecsIn r n C` has cardinality $|C| \cdot r^{n - 1}$. -/
theorem card_colorVecsIn {r n : ℕ} [NeZero r] (hn : 1 ≤ n) (C : Finset (ZMod r)) :
    (colorVecsIn r n C).card = C.card * r ^ (n - 1) := by
  let u : Fin n := ⟨0, hn⟩
  have hfib_eq : ∀ c : ZMod r, (colorFib r n c).card = (colorFib r n 0).card := fun c ↦
    Finset.card_bij (fun τ _ ↦ Function.update τ u (τ u - c))
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sub_eq_add_neg, (Finset.mem_filter.mp hτ).2] using sum_update_add_zmod τ u (-c)⟩)
      (fun _ _ _ _ heq ↦ update_sub_injective u c heq)
      (fun τ₀ hτ₀ ↦ ⟨Function.update τ₀ u (τ₀ u + c),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [(Finset.mem_filter.mp hτ₀).2] using sum_update_add_zmod τ₀ u c⟩,
        update_add_sub_cancel τ₀ u c⟩)
  have hfib0 : (colorFib r n 0).card = r ^ (n - 1) := by
    have huniv : (∑ c : ZMod r, (colorFib r n c).card) = r ^ n := by
      have hcard := Finset.card_biUnion (pairwiseDisjoint_colorFib (r := r) (n := n) Finset.univ)
      rw [← univ_colorVecs_eq_biUnion r n, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin] at hcard
      exact hcard.symm
    have hsum : (∑ c : ZMod r, (colorFib r n c).card) = r * (colorFib r n 0).card := by
      rw [Finset.sum_congr rfl fun c _ ↦ hfib_eq c]; simp [Finset.sum_const, ZMod.card]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hsum, pow_succ'] at huniv
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne r)) huniv
  rw [colorVecsIn_eq_biUnion C, Finset.card_biUnion (pairwiseDisjoint_colorFib C),
    Finset.sum_congr rfl fun c _ ↦ (hfib_eq c).trans hfib0]
  simp [Finset.sum_const]

/-- Coordinate-marginal uniformity on $\mathbb{Z}_r$-color fibers: for any nonempty
$C \subseteq \mathbb{Z}_r$ and any $\varphi : (\mathrm{Fin}\, n \to \mathbb{Z}_r) \to \mathbb{R}$
supported on $S$ with $|S| < n$, the average of $\varphi$ over `colorVecsIn r n C` equals its
average over all `Fin n → ZMod r`. -/
theorem avg_colorVecsIn_eq_of_supported {r n : ℕ} [NeZero r] {C : Finset (ZMod r)}
    (hC : C.Nonempty) {S : Finset (Fin n)} (hS : S.card < n)
    {φ : (Fin n → ZMod r) → ℝ}
    (hφ : ∀ τ₁ τ₂ : Fin n → ZMod r, (∀ k ∈ S, τ₁ k = τ₂ k) → φ τ₁ = φ τ₂) :
    (∑ τ ∈ colorVecsIn r n C, φ τ) / ((colorVecsIn r n C).card : ℝ) =
      (∑ τ : Fin n → ZMod r, φ τ) / (Fintype.card (Fin n → ZMod r) : ℝ) := by
  obtain ⟨u, hu⟩ := exists_notMem_of_card_lt hS
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hS)
  have hshift_eq : ∀ (τ : Fin n → ZMod r) (δ : ZMod r),
      φ (Function.update τ u (τ u + δ)) = φ τ := fun τ δ ↦
    hφ _ _ fun k hk ↦ by simp [show k ≠ u from fun h ↦ hu (h ▸ hk)]
  have hfib_sum : ∀ c : ZMod r, (∑ τ ∈ colorFib r n c, φ τ) = ∑ τ ∈ colorFib r n 0, φ τ :=
    fun c ↦ Finset.sum_bij (fun τ _ ↦ Function.update τ u (τ u - c))
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sub_eq_add_neg, (Finset.mem_filter.mp hτ).2] using sum_update_add_zmod τ u (-c)⟩)
      (fun _ _ _ _ heq ↦ update_sub_injective u c heq)
      (fun τ₀ hτ₀ ↦ ⟨Function.update τ₀ u (τ₀ u + c),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [(Finset.mem_filter.mp hτ₀).2] using sum_update_add_zmod τ₀ u c⟩,
        update_add_sub_cancel τ₀ u c⟩)
      (fun τ _ ↦ by simpa [sub_eq_add_neg] using (hshift_eq τ (-c)).symm)
  have hsumC : (∑ τ ∈ colorVecsIn r n C, φ τ) = (C.card : ℝ) * ∑ τ ∈ colorFib r n 0, φ τ := by
    rw [colorVecsIn_eq_biUnion C, Finset.sum_biUnion (pairwiseDisjoint_colorFib C),
      Finset.sum_congr rfl fun c _ ↦ hfib_sum c]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsumUniv : (∑ τ : Fin n → ZMod r, φ τ) = (r : ℝ) * ∑ τ ∈ colorFib r n 0, φ τ := by
    rw [univ_colorVecs_eq_biUnion r n, Finset.sum_biUnion (pairwiseDisjoint_colorFib Finset.univ),
      Finset.sum_congr rfl fun c _ ↦ hfib_sum c]
    simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
  have hcardC := card_colorVecsIn hn C
  have hcardU : Fintype.card (Fin n → ZMod r) = r * r ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [ZMod.card, Fintype.card_fin, pow_succ']
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hC_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hpow_ne : ((r : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ hr_ne
  have hc1_ne : ((colorVecsIn r n C).card : ℝ) ≠ 0 := by
    rw [hcardC, Nat.cast_mul, Nat.cast_pow]; exact mul_ne_zero hC_ne hpow_ne
  have hc2_ne : (Fintype.card (Fin n → ZMod r) : ℝ) ≠ 0 := by
    rw [hcardU, Nat.cast_mul, Nat.cast_pow]; exact mul_ne_zero hr_ne hpow_ne
  rw [hsumC, hsumUniv, div_eq_div_iff hc1_ne hc2_ne, hcardC, hcardU]
  push_cast; ring

private lemma avg_sum_and_sq_eq_of_terms {α ι : Type*} [Fintype α] (T : Finset α) (A : Finset ι)
    (g : ι → α → ℝ)
    (h1 : ∀ a ∈ A, (∑ x ∈ T, g a x) / (T.card : ℝ) = (∑ x : α, g a x) / (Fintype.card α : ℝ))
    (h2 : ∀ a ∈ A, ∀ b ∈ A,
      (∑ x ∈ T, g a x * g b x) / (T.card : ℝ) =
        (∑ x : α, g a x * g b x) / (Fintype.card α : ℝ)) :
    ((∑ x ∈ T, ∑ a ∈ A, g a x) / (T.card : ℝ) =
        (∑ x : α, ∑ a ∈ A, g a x) / (Fintype.card α : ℝ)) ∧
      ((∑ x ∈ T, (∑ a ∈ A, g a x) ^ 2) / (T.card : ℝ) =
        (∑ x : α, (∑ a ∈ A, g a x) ^ 2) / (Fintype.card α : ℝ)) := by
  have hsq : ∀ x : α, (∑ a ∈ A, g a x) ^ 2 = ∑ a ∈ A, ∑ b ∈ A, g a x * g b x :=
    fun _ ↦ by rw [sq, Finset.sum_mul_sum]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_comm, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun a ha ↦ h1 a ha
  · simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun b hb ↦ h2 a ha b hb

/-- First and second moment marginal uniformity on parity fibers for sums of 2-local functions
when $n \ge 5$. -/
theorem avg_linear_and_sq_signParity_eq {n : ℕ} (hn : 5 ≤ n) {ι : Type*} (A : Finset ι)
    (S : ι → Finset (Fin n)) (hS : ∀ a ∈ A, (S a).card ≤ 2)
    (g : ι → (Fin n → Bool) → ℝ)
    (hg : ∀ a ∈ A, ∀ s₁ s₂ : Fin n → Bool, (∀ k ∈ S a, s₁ k = s₂ k) → g a s₁ = g a s₂) :
    ((∑ s ∈ evenSignVecs n, ∑ a ∈ A, g a s) / ((evenSignVecs n).card : ℝ) =
        (∑ s : Fin n → Bool, ∑ a ∈ A, g a s) / (Fintype.card (Fin n → Bool) : ℝ)) ∧
      ((∑ s ∈ oddSignVecs n, ∑ a ∈ A, g a s) / ((oddSignVecs n).card : ℝ) =
        (∑ s : Fin n → Bool, ∑ a ∈ A, g a s) / (Fintype.card (Fin n → Bool) : ℝ)) ∧
      ((∑ s ∈ evenSignVecs n, (∑ a ∈ A, g a s) ^ 2) / ((evenSignVecs n).card : ℝ) =
        (∑ s : Fin n → Bool, (∑ a ∈ A, g a s) ^ 2) / (Fintype.card (Fin n → Bool) : ℝ)) ∧
      ((∑ s ∈ oddSignVecs n, (∑ a ∈ A, g a s) ^ 2) / ((oddSignVecs n).card : ℝ) =
        (∑ s : Fin n → Bool, (∑ a ∈ A, g a s) ^ 2) / (Fintype.card (Fin n → Bool) : ℝ)) := by
  classical
  have h1 := fun a (ha : a ∈ A) ↦
    avg_signParity_eq_of_supported (by have := hS a ha; omega) (hg a ha)
  have h2 := fun a (ha : a ∈ A) b (hb : b ∈ A) ↦
    avg_signParity_eq_of_supported (S := S a ∪ S b) (φ := fun s ↦ g a s * g b s)
      (by have := Finset.card_union_le (S a) (S b); have := hS a ha; have := hS b hb; omega)
      fun s₁ s₂ hs ↦ by
        rw [hg a ha s₁ s₂ fun k hk ↦ hs k (Finset.mem_union_left _ hk),
          hg b hb s₁ s₂ fun k hk ↦ hs k (Finset.mem_union_right _ hk)]
  have he := avg_sum_and_sq_eq_of_terms (evenSignVecs n) A g
    (fun a ha ↦ (h1 a ha).1) (fun a ha b hb ↦ (h2 a ha b hb).1)
  have ho := avg_sum_and_sq_eq_of_terms (oddSignVecs n) A g
    (fun a ha ↦ (h1 a ha).2) (fun a ha b hb ↦ (h2 a ha b hb).2)
  exact ⟨he.1, ho.1, he.2, ho.2⟩

/-- First and second moment marginal uniformity on $\mathbb{Z}_r$-color fibers for sums of 2-local
functions when $n \ge 5$. -/
theorem avg_linear_and_sq_colorVecsIn_eq {r n : ℕ} [NeZero r] (hn : 5 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) {ι : Type*} (A : Finset ι)
    (S : ι → Finset (Fin n)) (hS : ∀ a ∈ A, (S a).card ≤ 2)
    (g : ι → (Fin n → ZMod r) → ℝ)
    (hg : ∀ a ∈ A, ∀ τ₁ τ₂ : Fin n → ZMod r, (∀ k ∈ S a, τ₁ k = τ₂ k) → g a τ₁ = g a τ₂) :
    ((∑ τ ∈ colorVecsIn r n C, ∑ a ∈ A, g a τ) / ((colorVecsIn r n C).card : ℝ) =
        (∑ τ : Fin n → ZMod r, ∑ a ∈ A, g a τ) / (Fintype.card (Fin n → ZMod r) : ℝ)) ∧
      ((∑ τ ∈ colorVecsIn r n C, (∑ a ∈ A, g a τ) ^ 2) / ((colorVecsIn r n C).card : ℝ) =
        (∑ τ : Fin n → ZMod r, (∑ a ∈ A, g a τ) ^ 2) / (Fintype.card (Fin n → ZMod r) : ℝ)) := by
  classical
  exact avg_sum_and_sq_eq_of_terms (colorVecsIn r n C) A g
    (fun a ha ↦ avg_colorVecsIn_eq_of_supported hC (by have := hS a ha; omega) (hg a ha))
    (fun a ha b hb ↦ avg_colorVecsIn_eq_of_supported (S := S a ∪ S b)
      (φ := fun τ ↦ g a τ * g b τ) hC
      (by have := Finset.card_union_le (S a) (S b); have := hS a ha; have := hS b hb; omega)
      fun τ₁ τ₂ hτ ↦ by
        rw [hg a ha τ₁ τ₂ fun k hk ↦ hτ k (Finset.mem_union_left _ hk),
          hg b hb τ₁ τ₂ fun k hk ↦ hτ k (Finset.mem_union_right _ hk)])

end CoordinateMarginalUniformity

end Papers.arxiv_2508_02432
