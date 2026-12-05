module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10868.WeightCapDiagrams
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tally Functions, Continuous Extensions, and Moves

Formalizes Sections 1.3 (EVT Corollary), 2.1, and 2.2 of Ian M. Musson,
*Catalan numbers and a conjecture on the maximum composition length of a Kac module*
(`arXiv:2509.10868`).

## Source correspondence
* Sec 1.3 EVT Corollary: `exists_localExtremum_between_zeros`,
  `exists_localMin_between_localMax`, `exists_localMax_between_localMin`.
* Eq. `(2.1)`: `tallyAt`, `tally`, `tally_succ`,
  `tally_maxCross`, `tallyReal`, `supportInterval`, `IsZigzag`.
* `Example 2.1`: `example21Weight`, `example21_tally_values`,
  `example21_potentialMoves`, `example21_legalMoves`.
* `Lemma 2.2`: `tallyAt_sub_eq_cross_sub_dot`, `cross_sub_dot_Ioo_eq_tally_sub`.
* Eqs `(2.2)`–`(2.5)`: `insertCross`,
  `deleteCross`, `swapCross`, `IsBalanced`, `IsPotentialMove`, `IsLegalMove`, `potentialMoves`,
  `legalMoves`, `potentialMovesStar`, `image_potentialMoves_eq_setOf`.
* `Example 2.3`: `example23Weight`, `example23_tally_three`,
  `example23_not_isLegalMove_zero`, `example23_not_isLegalMove_two`, `example23_potentialMoves`,
  `example23_legalMoves`.

## Formalization Notes
* `Example 2.3`: `FinalCat.tex` prints left endpoints `{0, 2, 6}` and `{6}`
  instead of 1-indexed move sets `PM f = {1, 3, 4}` and `LM f = {1}` (`b = 8 - 2i`).
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Auxiliary `WeightFn` extremal and shift lemmas -/

namespace WeightFn

theorem minCross_le_maxCross (f : WeightFn) (hr : 0 < f.atypicality) :
    f.minCross hr ≤ f.maxCross hr := minCross_le_of_mem_supp hr (f.maxCross_mem_supp hr)
theorem minCross_eq_true (f : WeightFn) (hr : 0 < f.atypicality) :
    f (f.minCross hr) = true := mem_supp.mp (f.minCross_mem_supp hr)
theorem maxCross_eq_true (f : WeightFn) (hr : 0 < f.atypicality) :
    f (f.maxCross hr) = true := mem_supp.mp (f.maxCross_mem_supp hr)
theorem eq_false_of_lt_minCross {f : WeightFn} (hr : 0 < f.atypicality) {x : ℤ}
    (hx : x < f.minCross hr) : f x = false := by
  by_contra h; have := minCross_le_of_mem_supp hr (mem_supp.mpr (Bool.eq_true_of_not_eq_false h))
  omega

theorem minCross_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    (f.shift c).minCross hr' = f.minCross hr + c := by
  refine le_antisymm (minCross_le_of_mem_supp hr' <| mem_supp.mpr <| by
    simpa using minCross_eq_true f hr) ?_
  have := minCross_le_of_mem_supp hr <| mem_supp.mpr <| by
    rw [← shift_apply c f]; exact minCross_eq_true (f.shift c) hr'
  omega

theorem maxCross_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    (f.shift c).maxCross hr' = f.maxCross hr + c := by
  refine le_antisymm ?_ (le_maxCross_of_mem_supp hr' <| mem_supp.mpr <| by
    simpa using maxCross_eq_true f hr)
  have := le_maxCross_of_mem_supp hr <| mem_supp.mpr <| by
    rw [← shift_apply c f]; exact maxCross_eq_true (f.shift c) hr'
  omega

theorem minCross_eq_kthCross (f : WeightFn) (hr : 0 < f.atypicality) :
    f.minCross hr = f.kthCross ⟨0, hr⟩ := by
  refine le_antisymm (minCross_le_of_mem_supp hr (f.kthCross_mem_supp ⟨0, hr⟩)) ?_
  obtain ⟨k, hk⟩ := mem_supp_iff_exists_kthCross.mp (f.minCross_mem_supp hr)
  exact hk ▸ f.kthCross_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le k.1))

theorem maxCross_eq_kthCross (f : WeightFn) (hr : 0 < f.atypicality) :
    f.maxCross hr = f.kthCross ⟨f.atypicality - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  refine le_antisymm ?_ (le_maxCross_of_mem_supp hr (f.kthCross_mem_supp _))
  obtain ⟨k, hk⟩ := mem_supp_iff_exists_kthCross.mp (f.maxCross_mem_supp hr)
  exact hk ▸ f.kthCross_strictMono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

end WeightFn

/-! ### Discrete tally functions and Lemma 2.2 -/

/-- Auxiliary discrete tally anchored at `a : ℤ` (`T(a) = 1`, `+1` on `×`, `-1` on `·`). -/
def tallyAt (a : ℤ) (f : WeightFn) (x : ℤ) : ℤ :=
  1 + (∑ y ∈ Finset.Ioc a x, if f y = true then (1 : ℤ) else -1) -
    (∑ y ∈ Finset.Ioc x a, if f y = true then (1 : ℤ) else -1)
theorem tallyAt_def (a : ℤ) (f : WeightFn) (x : ℤ) :
    tallyAt a f x = 1 + (∑ y ∈ Finset.Ioc a x, if f y = true then (1 : ℤ) else -1) -
      (∑ y ∈ Finset.Ioc x a, if f y = true then (1 : ℤ) else -1) := by rfl
@[simp] theorem tallyAt_self (a : ℤ) (f : WeightFn) : tallyAt a f a = 1 := by simp [tallyAt]

theorem tallyAt_succ (a : ℤ) (f : WeightFn) (b : ℤ) :
    tallyAt a f (b + 1) = if f (b + 1) = true then tallyAt a f b + 1 else tallyAt a f b - 1 := by
  simp only [tallyAt]; by_cases h : a ≤ b
  · have hins : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext y; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [show Finset.Ioc (b + 1) a = ∅ from Finset.Ioc_eq_empty (by omega),
      show Finset.Ioc b a = ∅ from Finset.Ioc_eq_empty (by omega), hins,
      Finset.sum_insert (by simp)]; split_ifs <;> omega
  · have hins : Finset.Ioc b a = insert (b + 1) (Finset.Ioc (b + 1) a) := by
      ext y; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [show Finset.Ioc a (b + 1) = ∅ from Finset.Ioc_eq_empty (by omega),
      show Finset.Ioc a b = ∅ from Finset.Ioc_eq_empty (by omega), hins,
      Finset.sum_insert (by simp)]; split_ifs <;> omega

theorem tallyAt_pred (a : ℤ) (f : WeightFn) (b : ℤ) :
    tallyAt a f (b - 1) = if f b = true then tallyAt a f b - 1 else tallyAt a f b + 1 := by
  have h := tallyAt_succ a f (b - 1); rw [show b - 1 + 1 = b by omega] at h
  split_ifs at h ⊢ <;> omega

theorem tallyAt_sub_eq_sum_Ioc (c : ℤ) (f : WeightFn) {b a : ℤ} (hba : b ≤ a) :
    tallyAt c f a - tallyAt c f b = ∑ y ∈ Finset.Ioc b a, if f y = true then (1 : ℤ) else -1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = b + n := ⟨(a - b).toNat, by omega⟩
  clear hba; induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Ioc b (b + (n : ℤ) + 1) =
        insert (b + (n : ℤ) + 1) (Finset.Ioc b (b + (n : ℤ))) := by
      ext y; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hs := tallyAt_succ c f (b + (n : ℤ))
    rw [show b + ((n + 1 : ℕ) : ℤ) = b + (n : ℤ) + 1 by push_cast; ring,
      hins, Finset.sum_insert (by simp), ← ih, hs]; split_ifs <;> omega

/-- `Lemma 2.2` for `tallyAt`. -/
theorem tallyAt_sub_eq_cross_sub_dot (c : ℤ) (f : WeightFn) {b a : ℤ} (hba : b < a) :
    tallyAt c f (a - 1) - tallyAt c f b =
      (((Finset.Ioo b a).filter (fun x => f x = true)).card : ℤ) -
        (((Finset.Ioo b a).filter (fun x => f x = false)).card : ℤ) := by
  rw [tallyAt_sub_eq_sum_Ioc c f (b := b) (a := a - 1) (by omega),
    show Finset.Ioc b (a - 1) = Finset.Ioo b a by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ioo]; omega,
    Finset.sum_ite, show (Finset.Ioo b a).filter (fun x => ¬f x = true) =
      (Finset.Ioo b a).filter (fun x => f x = false) from
      Finset.filter_congr fun x _ => by cases f x <;> simp]
  simp; omega

theorem tallyAt_shift (c a : ℤ) (f : WeightFn) (x : ℤ) :
    tallyAt (a + c) (f.shift c) (x + c) = tallyAt a f x := by
  have hmap : ∀ u v : ℤ,
      Finset.Ioc (u + c) (v + c) = (Finset.Ioc u v).map ⟨(· + c), add_left_injective c⟩ := by
    intro u v; ext y; simp only [Finset.mem_Ioc, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hy => ⟨y - c, by omega, by omega⟩, by rintro ⟨z, hz, rfl⟩; omega⟩
  simp only [tallyAt, hmap a x, hmap x a, Finset.sum_map]; simp [WeightFn.shift_apply]

/-- Equation `(2.1)`: `T_f : ℤ → ℤ` with `T_f(a_r) = 1`. -/
noncomputable def tally (f : WeightFn) (hr : 0 < f.atypicality) (x : ℤ) : ℤ :=
  tallyAt (f.maxCross hr) f x
theorem tally_def (f : WeightFn) (hr : 0 < f.atypicality) (x : ℤ) :
    tally f hr x = tallyAt (f.maxCross hr) f x := by rfl
@[simp] theorem tally_maxCross (f : WeightFn) (hr : 0 < f.atypicality) :
    tally f hr (f.maxCross hr) = 1 := tallyAt_self (f.maxCross hr) f
theorem tally_succ (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    tally f hr (b + 1) = if f (b + 1) = true then tally f hr b + 1 else tally f hr b - 1 :=
  tallyAt_succ (f.maxCross hr) f b
theorem tally_pred (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    tally f hr (b - 1) = if f b = true then tally f hr b - 1 else tally f hr b + 1 :=
  tallyAt_pred (f.maxCross hr) f b
@[simp] theorem tally_maxCross_sub_one (f : WeightFn) (hr : 0 < f.atypicality) :
    tally f hr (f.maxCross hr - 1) = 0 := by
  rw [tally_pred, WeightFn.maxCross_eq_true f hr]; simp
theorem tally_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr)
    (x : ℤ) : tally (f.shift c) hr' (x + c) = tally f hr x := by
  rw [tally_def, tally_def, WeightFn.maxCross_shift c f hr hr', tallyAt_shift]

/-- `Lemma 2.2`: `×` minus `·` in `(b, a)` equals `T_f(a - 1) - T_f(b)`. -/
theorem cross_sub_dot_Ioo_eq_tally_sub (f : WeightFn) (hr : 0 < f.atypicality)
    {b a : ℤ} (hba : b < a) :
    (((Finset.Ioo b a).filter (fun x => f x = true)).card : ℤ) -
        (((Finset.Ioo b a).filter (fun x => f x = false)).card : ℤ) =
      tally f hr (a - 1) - tally f hr b :=
  (tallyAt_sub_eq_cross_sub_dot (f.maxCross hr) f hba).symm

/-! ### Continuous tally function `tallyReal` and EVT Corollaries -/

/-- Continuous piecewise-linear tally extension `T_f : ℝ → ℝ` with slopes `±1` on `[b, b + 1]`. -/
noncomputable def tallyReal (f : WeightFn) (hr : 0 < f.atypicality) (x : ℝ) : ℝ :=
  1 - (x - f.maxCross hr) - ∑ a ∈ f.supp, 2 * max (0 : ℝ) (min 1 (a - x))
theorem tallyReal_def (f : WeightFn) (hr : 0 < f.atypicality) (x : ℝ) :
    tallyReal f hr x = 1 - (x - f.maxCross hr) - ∑ a ∈ f.supp, 2 * max (0 : ℝ) (min 1 (a - x)) :=
  by rfl

theorem tallyReal_continuous (f : WeightFn) (hr : 0 < f.atypicality) :
    Continuous (tallyReal f hr) := by
  unfold tallyReal
  refine (continuous_const.sub (continuous_id.sub continuous_const)).sub ?_
  induction f.supp using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have ht : Continuous (fun x : ℝ => 2 * max (0 : ℝ) (min 1 ((a : ℝ) - x))) :=
      continuous_const.mul
        (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
    simp only [Finset.sum_insert ha]
    exact continuous_iff_continuousAt.mpr fun x => ht.continuousAt.add ih.continuousAt

private theorem max_min_zero {u : ℝ} (hu : u ≤ 0) : max (0 : ℝ) (min 1 u) = 0 :=
  max_eq_left (min_le_iff.mpr (Or.inr hu))
private theorem max_min_one {u : ℝ} (hu : 1 ≤ u) : max (0 : ℝ) (min 1 u) = 1 := by
  rw [min_eq_left hu]; norm_num

private theorem tallyReal_sub_on_Icc (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ)
    {x : ℝ} (hx : x ∈ Set.Icc (b : ℝ) (b + 1)) :
    tallyReal f hr x - tallyReal f hr b =
      (if f (b + 1) = true then (1 : ℝ) else -1) * (x - b) := by
  have hxb := hx.1; have hxb1 := hx.2
  rw [tallyReal_def, tallyReal_def, show 1 - (x - (f.maxCross hr : ℝ)) -
      (∑ a ∈ f.supp, 2 * max (0 : ℝ) (min 1 ((a : ℝ) - x))) -
      (1 - ((b : ℝ) - (f.maxCross hr : ℝ)) -
      (∑ a ∈ f.supp, 2 * max (0 : ℝ) (min 1 ((a : ℝ) - b)))) = -(x - b) - ∑ a ∈ f.supp,
      (2 * max (0 : ℝ) (min 1 ((a : ℝ) - x)) - 2 * max (0 : ℝ) (min 1 ((a : ℝ) - b))) by
    rw [Finset.sum_sub_distrib]; ring]
  have ht : ∀ a ∈ f.supp, a ≠ b + 1 →
      2 * max (0 : ℝ) (min 1 ((a : ℝ) - x)) - 2 * max (0 : ℝ) (min 1 ((a : ℝ) - b)) = 0 := by
    intro a _ hne
    rcases (by omega : a ≤ b ∨ b + 2 ≤ a) with hle | hge
    · have hab : (a : ℝ) ≤ b := Int.cast_le.mpr hle
      rw [max_min_zero (by linarith), max_min_zero (by linarith)]; ring
    · have hab : (b : ℝ) + 2 ≤ a := by exact_mod_cast hge
      rw [max_min_one (by linarith), max_min_one (by linarith)]; ring
  by_cases hmem : b + 1 ∈ f.supp
  · rw [Finset.sum_eq_single (b + 1) ht fun hn => absurd hmem hn,
      ite_eq_left_iff.mpr (fun h => absurd (WeightFn.mem_supp.mp hmem) h)]
    have hu0 : 0 ≤ (((b + 1 : ℤ) : ℝ) - x) := by push_cast; linarith
    have hu1 : (((b + 1 : ℤ) : ℝ) - x) ≤ 1 := by push_cast; linarith
    rw [min_eq_right hu1, max_eq_right hu0, show (((b + 1 : ℤ) : ℝ) - b) = 1 by push_cast; ring,
      max_min_one le_rfl]; push_cast; ring
  · rw [Finset.sum_eq_zero fun a ha => ht a ha (fun heq => hmem (heq ▸ ha)),
      ite_eq_right_iff.mpr (fun h => absurd (WeightFn.mem_supp.mpr h) hmem)]; ring

@[simp] theorem tallyReal_int (f : WeightFn) (hr : 0 < f.atypicality) (n : ℤ) :
    tallyReal f hr n = (tally f hr n : ℝ) := by
  have hbase : tallyReal f hr (f.maxCross hr) = (tally f hr (f.maxCross hr) : ℝ) := by
    rw [tally_maxCross, tallyReal_def, Finset.sum_eq_zero fun a ha => by
      have hm : (a : ℝ) ≤ f.maxCross hr :=
        Int.cast_le.mpr (WeightFn.le_maxCross_of_mem_supp hr ha)
      rw [max_min_zero (by linarith), mul_zero]]; norm_num
  have hstep : ∀ b : ℤ, tallyReal f hr ((b + 1 : ℤ) : ℝ) - tallyReal f hr b =
      (if f (b + 1) = true then (1 : ℝ) else -1) := fun b => by
    have h := tallyReal_sub_on_Icc f hr b (x := ((b + 1 : ℤ) : ℝ))
      (by push_cast; exact ⟨by linarith, by linarith⟩)
    push_cast at h ⊢; linarith
  have key : ∀ d : ℤ,
      tallyReal f hr ((f.maxCross hr + d : ℤ) : ℝ) = (tally f hr (f.maxCross hr + d) : ℝ) := by
    intro d; induction d using Int.induction_on with
    | zero => simpa using hbase
    | succ k ih =>
      have h1 := hstep (f.maxCross hr + k); have ht := tally_succ f hr (f.maxCross hr + k)
      have h2 : (tally f hr (f.maxCross hr + k + 1) : ℝ) =
          if f (f.maxCross hr + k + 1) = true then (tally f hr (f.maxCross hr + k) : ℝ) + 1
          else (tally f hr (f.maxCross hr + k) : ℝ) - 1 := by
        rw [ht]; split_ifs <;> push_cast <;> rfl
      rw [show f.maxCross hr + ((k : ℤ) + 1) = f.maxCross hr + k + 1 by ring]
      push_cast at h1 ih h2 ⊢; split_ifs at h1 h2 <;> linarith
    | pred k ih =>
      have h1 := hstep (f.maxCross hr + -k - 1); have ht := tally_pred f hr (f.maxCross hr + -k)
      have h2 : (tally f hr (f.maxCross hr + -k - 1) : ℝ) =
          if f (f.maxCross hr + -k) = true then (tally f hr (f.maxCross hr + -k) : ℝ) - 1
          else (tally f hr (f.maxCross hr + -k) : ℝ) + 1 := by
        rw [ht]; split_ifs <;> push_cast <;> rfl
      rw [show f.maxCross hr + -k - 1 + 1 = f.maxCross hr + -k by ring] at h1
      rw [show f.maxCross hr + (-(k : ℤ) - 1) = f.maxCross hr + -k - 1 by ring]
      push_cast at h1 ih h2 ⊢; split_ifs at h1 h2 <;> linarith
  simpa using key (n - f.maxCross hr)

theorem tallyReal_eq_on_Icc (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ)
    {x : ℝ} (hx : x ∈ Set.Icc (b : ℝ) (b + 1)) : tallyReal f hr x =
      (tally f hr b : ℝ) + (if f (b + 1) = true then (1 : ℝ) else -1) * (x - b) := by
  have h := tallyReal_sub_on_Icc f hr b hx; rw [tallyReal_int] at h; linarith

theorem tallyReal_eq_on_Icc_pred (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ)
    {x : ℝ} (hx : x ∈ Set.Icc ((b : ℝ) - 1) b) :
    tallyReal f hr x = (tally f hr b : ℝ) - (if f b = true then (1 : ℝ) else -1) * (b - x) := by
  have h := tallyReal_eq_on_Icc f hr (b - 1) (by push_cast; exact ⟨hx.1, by linarith [hx.2]⟩)
  rw [show b - 1 + 1 = b by ring, tally_pred f hr b] at h
  split_ifs at h ⊢ <;> push_cast at h <;> linarith

theorem tallyReal_hasDerivAt_Ioo (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ)
    {x : ℝ} (hx : x ∈ Set.Ioo (b : ℝ) (b + 1)) :
    HasDerivAt (tallyReal f hr) (if f (b + 1) = true then 1 else -1) x := by
  set k : ℝ := if f (b + 1) = true then 1 else -1
  have hderiv : HasDerivAt (fun y : ℝ => (tally f hr b : ℝ) + k * (y - b)) (k * 1) x :=
    (((hasDerivAt_id x).sub_const (b : ℝ)).const_mul k).const_add (tally f hr b : ℝ)
  rw [mul_one] at hderiv
  exact hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx)
    fun y hy => tallyReal_eq_on_Icc f hr b (Set.Ioo_subset_Icc_self hy))

theorem tallyReal_not_const_on_open (f : WeightFn) (hr : 0 < f.atypicality) :
    ∀ a b : ℝ, a < b →
      ∃ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo a b, tallyReal f hr x ≠ tallyReal f hr y := by
  intro a b hab; set n : ℤ := ⌊a⌋; have hna := Int.floor_le a; have han := Int.lt_floor_add_one a
  set u : ℝ := min b ((n : ℝ) + 1); have hau : a < u := lt_min hab han
  have hub : u ≤ b := min_le_left b _; have hun : u ≤ (n : ℝ) + 1 := min_le_right b _
  refine ⟨(2 * a + u) / 3, ⟨by linarith, by linarith⟩,
    (a + 2 * u) / 3, ⟨by linarith, by linarith⟩, ?_⟩
  rw [tallyReal_eq_on_Icc f hr n ⟨by linarith, by linarith⟩,
    tallyReal_eq_on_Icc f hr n ⟨by linarith, by linarith⟩]
  intro heq; split_ifs at heq <;> linarith

theorem tallyReal_eq_of_le_minCross_sub_one (f : WeightFn) (hr : 0 < f.atypicality)
    {x : ℝ} (hx : x ≤ f.minCross hr - 1) :
    tallyReal f hr x = 1 - (x - f.maxCross hr) - 2 * f.atypicality := by
  rw [tallyReal_def]
  have ht : ∀ a ∈ f.supp, 2 * max (0 : ℝ) (min 1 ((a : ℝ) - x)) = 2 := fun a ha => by
    have hm : (f.minCross hr : ℝ) ≤ a := Int.cast_le.mpr (WeightFn.minCross_le_of_mem_supp hr ha)
    rw [max_min_one (by linarith), mul_one]
  rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, WeightFn.atypicality_def]; ring

theorem tallyReal_eq_of_maxCross_le (f : WeightFn) (hr : 0 < f.atypicality)
    {x : ℝ} (hx : f.maxCross hr ≤ x) : tallyReal f hr x = 1 - (x - f.maxCross hr) := by
  rw [tallyReal_def, Finset.sum_eq_zero fun a ha => by
    have hm : (a : ℝ) ≤ f.maxCross hr := Int.cast_le.mpr (WeightFn.le_maxCross_of_mem_supp hr ha)
    rw [max_min_zero (by linarith), mul_zero], sub_zero]

theorem tallyReal_tendsto_atTop (f : WeightFn) (hr : 0 < f.atypicality) :
    Filter.Tendsto (tallyReal f hr) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]
  refine fun B => Filter.eventually_atTop.mpr ⟨max (f.maxCross hr : ℝ) (1 + f.maxCross hr - B),
    fun x hx => ?_⟩
  rw [tallyReal_eq_of_maxCross_le f hr (le_trans (le_max_left _ _) hx)]
  linarith [le_max_right (f.maxCross hr : ℝ) (1 + f.maxCross hr - B)]

theorem tallyReal_tendsto_atBot (f : WeightFn) (hr : 0 < f.atypicality) :
    Filter.Tendsto (tallyReal f hr) Filter.atBot Filter.atTop := by
  rw [Filter.tendsto_atTop]
  refine fun B => Filter.eventually_atBot.mpr
    ⟨min ((f.minCross hr : ℝ) - 1) (1 + f.maxCross hr - 2 * f.atypicality - B), fun x hx => ?_⟩
  rw [tallyReal_eq_of_le_minCross_sub_one f hr (le_trans hx (min_le_left _ _))]
  linarith [min_le_right ((f.minCross hr : ℝ) - 1) (1 + f.maxCross hr - 2 * f.atypicality - B)]

/-- EVT Corollary (Section 1.3): any two zeros of `T` are separated by a local extremum. -/
theorem exists_localExtremum_between_zeros {T : ℝ → ℝ} (hcont : Continuous T)
    (hnc : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo a b, T x ≠ T y)
    {a b : ℝ} (hab : a < b) (ha : T a = 0) (hb : T b = 0) :
    ∃ c ∈ Set.Ioo a b, IsLocalMax T c ∨ IsLocalMin T c := by
  have hneg : ∀ {S : ℝ → ℝ}, Continuous S → S a = 0 → S b = 0 →
      (∃ z ∈ Set.Ioo a b, S z < 0) → ∃ c ∈ Set.Ioo a b, IsLocalMin S c := by
    intro S hS haS hbS ⟨z, hz, hz_neg⟩
    obtain ⟨c, hm, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hS.continuousOn
    have hSc : S c < 0 := lt_of_le_of_lt (hmin (Set.Ioo_subset_Icc_self hz)) hz_neg
    have hioo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hm.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hm.2 (by rintro rfl; linarith)⟩
    exact ⟨c, hioo, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hioo)
      fun w hw => hmin (Set.Ioo_subset_Icc_self hw)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc a b hab
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Set.Ioo a b, T z ≠ 0 :=
    if hxz : T x = 0 then ⟨y, hy, fun hyz => hxy (hxz.trans hyz.symm)⟩ else ⟨x, hx, hxz⟩
  rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
  · obtain ⟨c, hc, hm⟩ := hneg hcont ha hb ⟨z, hz, hz_neg⟩; exact ⟨c, hc, Or.inr hm⟩
  · obtain ⟨c, hc, hm⟩ := hneg hcont.neg (by simp [ha]) (by simp [hb]) ⟨z, hz, by dsimp; linarith⟩
    exact ⟨c, hc, Or.inl (by simpa using hm.neg)⟩

/-- EVT Corollary (Section 1.3): any two local maxima of `T` are separated by a local minimum. -/
theorem exists_localMin_between_localMax {T : ℝ → ℝ} (hcont : Continuous T)
    (hnc : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo a b, T x ≠ T y)
    {a b : ℝ} (hab : a < b) (ha : IsLocalMax T a) (hb : IsLocalMax T b) :
    ∃ c ∈ Set.Ioo a b, IsLocalMin T c := by
  obtain ⟨c, hm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hcont.continuousOn
  have hca : c ≠ a := by
    rintro rfl; obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp ha
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc c (min b (c + δ)) (lt_min hab (by linarith))
    have eqc : ∀ w ∈ Set.Ioo c (min b (c + δ)), T w = T c := fun w hw => le_antisymm
      (hd (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw.1)]
        linarith [hw.2, min_le_right b (c + δ)]))
      (hmin ⟨hw.1.le, hw.2.le.trans (min_le_left _ _)⟩)
    exact hxy ((eqc x hx).trans (eqc y hy).symm)
  have hcb : c ≠ b := by
    rintro rfl; obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hb
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc (max a (c - δ)) c (max_lt hab (by linarith))
    have eqc : ∀ w ∈ Set.Ioo (max a (c - δ)) c, T w = T c := fun w hw => le_antisymm
      (hd (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw.2)]
        linarith [le_max_right a (c - δ), hw.1]))
      (hmin ⟨(le_max_left _ _).trans hw.1.le, hw.2.le⟩)
    exact hxy ((eqc x hx).trans (eqc y hy).symm)
  have hioo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hm.1 hca.symm, lt_of_le_of_ne hm.2 hcb⟩
  exact ⟨c, hioo, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hioo)
    fun w hw => hmin (Set.Ioo_subset_Icc_self hw)⟩

/-- EVT Corollary (Section 1.3): any two local minima of `T` are separated by a local maximum. -/
theorem exists_localMax_between_localMin {T : ℝ → ℝ} (hcont : Continuous T)
    (hnc : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo a b, T x ≠ T y)
    {a b : ℝ} (hab : a < b) (ha : IsLocalMin T a) (hb : IsLocalMin T b) :
    ∃ c ∈ Set.Ioo a b, IsLocalMax T c := by
  have hnc' : ∀ u v : ℝ, u < v → ∃ x ∈ Set.Ioo u v, ∃ y ∈ Set.Ioo u v, -T x ≠ -T y :=
    fun u v huv => let ⟨x, hx, y, hy, hxy⟩ := hnc u v huv; ⟨x, hx, y, hy, mt neg_inj.mp hxy⟩
  obtain ⟨c, hc, hmin⟩ := exists_localMin_between_localMax hcont.neg hnc' hab ha.neg hb.neg
  exact ⟨c, hc, by simpa using hmin.neg⟩

/-! ### Support interval `𝕀` and zigzag diagrams -/

/-- The support interval `𝕀 = [a_1 - 1, a_r]` on which the lattice path of `f` lives. -/
noncomputable def supportInterval (f : WeightFn) (hr : 0 < f.atypicality) : Finset ℤ :=
  Finset.Icc (f.minCross hr - 1) (f.maxCross hr)
theorem supportInterval_def (f : WeightFn) (hr : 0 < f.atypicality) :
    supportInterval f hr = Finset.Icc (f.minCross hr - 1) (f.maxCross hr) := by rfl
@[simp] theorem mem_supportInterval {f : WeightFn} {hr : 0 < f.atypicality} {x : ℤ} :
    x ∈ supportInterval f hr ↔ f.minCross hr - 1 ≤ x ∧ x ≤ f.maxCross hr := by
  simp [supportInterval]

theorem supportInterval_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    supportInterval (f.shift c) hr' =
      (supportInterval f hr).map ⟨(· + c), add_left_injective c⟩ := by
  ext x; simp only [mem_supportInterval, Finset.mem_map, Function.Embedding.coeFn_mk]
  rw [WeightFn.minCross_shift c f hr hr', WeightFn.maxCross_shift c f hr hr']
  exact ⟨fun hx => ⟨x - c, by omega, by omega⟩, by rintro ⟨y, hy, rfl⟩; omega⟩

/-- A weight function is a zigzag diagram if consecutive `×`-coordinates differ by `2`. -/
def IsZigzag (f : WeightFn) : Prop :=
  0 < f.atypicality → ∀ (k : ℕ) (hk : k + 1 < f.atypicality),
    f.kthCross ⟨k + 1, hk⟩ = f.kthCross ⟨k, Nat.lt_of_succ_lt hk⟩ + 2
theorem isZigzag_iff (f : WeightFn) :
    IsZigzag f ↔ 0 < f.atypicality → ∀ (k : ℕ) (hk : k + 1 < f.atypicality),
      f.kthCross ⟨k + 1, hk⟩ = f.kthCross ⟨k, Nat.lt_of_succ_lt hk⟩ + 2 := Iff.rfl

theorem isZigzag_shift (c : ℤ) (f : WeightFn) : IsZigzag (f.shift c) ↔ IsZigzag f := by
  simp only [isZigzag_iff, WeightFn.atypicality_shift]
  constructor <;> intro h hr k hk
  · have h1 := h hr k hk
    rw [WeightFn.kthCross_shift, WeightFn.kthCross_shift, Fin.cast_mk, Fin.cast_mk] at h1; omega
  · rw [WeightFn.kthCross_shift, WeightFn.kthCross_shift, Fin.cast_mk, Fin.cast_mk, h hr k hk]
    ring

theorem isZigzag_standardWeight (r : ℕ) : IsZigzag (WeightFn.standardWeight r) := fun _ k hk => by
  rw [WeightFn.kthCross_standardWeight, WeightFn.kthCross_standardWeight]; push_cast; ring

private theorem kthCross_of_isZigzag {f : WeightFn} (hz : IsZigzag f) (hr : 0 < f.atypicality)
    {k : ℕ} (hk : k < f.atypicality) : f.kthCross ⟨k, hk⟩ = f.minCross hr + 2 * (k : ℤ) := by
  induction k with
  | zero => rw [WeightFn.minCross_eq_kthCross]; simp
  | succ k ih => rw [hz hr k hk, ih (Nat.lt_of_succ_lt hk)]; push_cast; ring

theorem isZigzag_iff_shiftEq_standardWeight (f : WeightFn) :
    IsZigzag f ↔ WeightFn.ShiftEq f (WeightFn.standardWeight f.atypicality) := by
  constructor
  · intro hz; by_cases hr : 0 < f.atypicality
    · rw [WeightFn.shiftEq_iff_kthCross]
      refine ⟨(WeightFn.atypicality_standardWeight f.atypicality).symm, 2 - f.minCross hr,
        fun k => ?_⟩
      rw [WeightFn.kthCross_standardWeight, kthCross_of_isZigzag hz hr k.2]; dsimp; ring
    · have hr0 : f.atypicality = 0 := Nat.eq_zero_of_not_pos hr
      have hs : f.supp = ∅ := Finset.card_eq_zero.mp (f.atypicality_def ▸ hr0)
      rw [WeightFn.shiftEq_def]; refine ⟨0, ?_⟩
      ext x; rw [WeightFn.shift_zero, Bool.eq_iff_iff, ← WeightFn.mem_supp, ← WeightFn.mem_supp,
        WeightFn.mem_supp_standardWeight, hs]; simp [hr0]
  · intro hsh
    obtain ⟨c, hc⟩ := (WeightFn.shiftEq_def _ _).mp (WeightFn.shiftEq_symm hsh)
    rw [hc, isZigzag_shift]; exact isZigzag_standardWeight f.atypicality

private theorem eq_false_between_kthCross {f : WeightFn} {k : ℕ} (hk : k + 1 < f.atypicality)
    {y : ℤ} (hy1 : f.kthCross ⟨k, Nat.lt_of_succ_lt hk⟩ < y) (hy2 : y < f.kthCross ⟨k + 1, hk⟩) :
    f y = false := by
  by_contra hty
  obtain ⟨m, hm⟩ := WeightFn.mem_supp_iff_exists_kthCross.mp
    (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hty))
  have hm1 : k < m.1 := by
    by_contra hle; have := f.kthCross_strictMono.monotone
      (show m ≤ ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.le_def.mpr (Nat.le_of_not_lt hle)); omega
  have hm2 : m.1 < k + 1 := by
    by_contra hle; have := f.kthCross_strictMono.monotone
      (show ⟨k + 1, hk⟩ ≤ m from Fin.le_def.mpr (Nat.le_of_not_lt hle)); omega
  omega

theorem tally_kthCross_of_isZigzag {f : WeightFn} (hz : IsZigzag f) (hr : 0 < f.atypicality)
    {k : ℕ} (hk : k < f.atypicality) :
    tally f hr (f.kthCross ⟨k, hk⟩) = 1 ∧ tally f hr (f.kthCross ⟨k, hk⟩ - 1) = 0 := by
  have h1 : tally f hr (f.kthCross ⟨k, hk⟩) = 1 := by
    obtain ⟨d, hd⟩ : ∃ d, f.atypicality - 1 - k = d := ⟨_, rfl⟩
    induction d generalizing k with
    | zero =>
      have hk_last : k = f.atypicality - 1 := by omega
      subst hk_last; rw [← WeightFn.maxCross_eq_kthCross]; exact tally_maxCross f hr
    | succ d ih =>
      have hk1 : k + 1 < f.atypicality := by omega
      have hk2 := hz hr k hk1
      have hm := eq_false_between_kthCross hk1 (y := f.kthCross ⟨k, hk⟩ + 1) (by omega) (by omega)
      have hs1 := tally_succ f hr (f.kthCross ⟨k, hk⟩)
      have hs2 := tally_succ f hr (f.kthCross ⟨k, hk⟩ + 1)
      rw [hm] at hs1
      rw [show f.kthCross ⟨k, hk⟩ + 1 + 1 = f.kthCross ⟨k + 1, hk1⟩ by omega,
        WeightFn.mem_supp.mp (f.kthCross_mem_supp ⟨k + 1, hk1⟩)] at hs2
      have := ih hk1 (by omega); simp at hs1 hs2; omega
  refine ⟨h1, ?_⟩
  rw [tally_pred, WeightFn.mem_supp.mp (f.kthCross_mem_supp ⟨k, hk⟩)]; simp [h1]

theorem isZigzag_iff_tally_bounds (f : WeightFn) :
    IsZigzag f ↔ ∀ hr : 0 < f.atypicality, ∀ x ∈ supportInterval f hr,
      0 ≤ tally f hr x ∧ tally f hr x ≤ 1 := by
  constructor
  · intro hz hr x hx; rw [mem_supportInterval] at hx
    by_cases hxmin : x = f.minCross hr - 1
    · subst hxmin; rw [WeightFn.minCross_eq_kthCross, (tally_kthCross_of_isZigzag hz hr hr).2]
      omega
    · have hmax : f.maxCross hr = f.minCross hr + 2 * ((f.atypicality - 1 : ℕ) : ℤ) := by
        rw [WeightFn.maxCross_eq_kthCross, kthCross_of_isZigzag hz hr]
      set d : ℕ := (x - f.minCross hr).toNat
      have hd : (d : ℤ) = x - f.minCross hr := Int.toNat_of_nonneg (by omega)
      have hd_le : d ≤ 2 * (f.atypicality - 1) := by omega
      rcases Nat.even_or_odd' d with ⟨k, hkd | hkd⟩
      · have hk : k < f.atypicality := by omega
        rw [show x = f.kthCross ⟨k, hk⟩ by rw [kthCross_of_isZigzag hz hr hk]; omega,
          (tally_kthCross_of_isZigzag hz hr hk).1]; omega
      · have hk : k + 1 < f.atypicality := by omega
        rw [show x = f.kthCross ⟨k + 1, hk⟩ - 1 by
          rw [kthCross_of_isZigzag hz hr hk]; push_cast; omega,
          (tally_kthCross_of_isZigzag hz hr hk).2]; omega
  · intro h hr k hk
    have hak : ∀ j : ℕ, ∀ hj : j < f.atypicality,
        tally f hr (f.kthCross ⟨j, hj⟩) = 1 ∧ tally f hr (f.kthCross ⟨j, hj⟩ - 1) = 0 := by
      intro j hj
      have h1 := WeightFn.minCross_le_of_mem_supp hr (f.kthCross_mem_supp ⟨j, hj⟩)
      have h2 := WeightFn.le_maxCross_of_mem_supp hr (f.kthCross_mem_supp ⟨j, hj⟩)
      have hb1 := h hr (f.kthCross ⟨j, hj⟩) (mem_supportInterval.mpr ⟨by omega, h2⟩)
      have hb2 := h hr (f.kthCross ⟨j, hj⟩ - 1) (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have hp := tally_pred f hr (f.kthCross ⟨j, hj⟩)
      rw [WeightFn.mem_supp.mp (f.kthCross_mem_supp ⟨j, hj⟩)] at hp; simp at hp; omega
    have hk0 := Nat.lt_of_succ_lt hk
    have hlt := f.kthCross_strictMono (show (⟨k, hk0⟩ : Fin f.atypicality) < ⟨k + 1, hk⟩ from
      Fin.lt_def.mpr (Nat.lt_succ_self k))
    have hne1 : f.kthCross ⟨k + 1, hk⟩ ≠ f.kthCross ⟨k, hk0⟩ + 1 := fun heq => by
      have ha0 := (hak k hk0).1; have ha1 := (hak (k + 1) hk).2
      rw [show f.kthCross ⟨k + 1, hk⟩ - 1 = f.kthCross ⟨k, hk0⟩ by omega] at ha1; omega
    have hle2 : f.kthCross ⟨k + 1, hk⟩ ≤ f.kthCross ⟨k, hk0⟩ + 2 := by
      by_contra hgt
      have hf1 := eq_false_between_kthCross hk (y := f.kthCross ⟨k, hk0⟩ + 1) (by omega) (by omega)
      have hf2 := eq_false_between_kthCross hk (y := f.kthCross ⟨k, hk0⟩ + 2) (by omega) (by omega)
      have hs1 := tally_succ f hr (f.kthCross ⟨k, hk0⟩)
      have hs2 := tally_succ f hr (f.kthCross ⟨k, hk0⟩ + 1)
      rw [hf1] at hs1
      rw [show f.kthCross ⟨k, hk0⟩ + 1 + 1 = f.kthCross ⟨k, hk0⟩ + 2 by ring, hf2] at hs2
      have hmin := WeightFn.minCross_le_of_mem_supp hr (f.kthCross_mem_supp ⟨k, hk0⟩)
      have hmax := WeightFn.le_maxCross_of_mem_supp hr (f.kthCross_mem_supp ⟨k + 1, hk⟩)
      have hb := h hr (f.kthCross ⟨k, hk0⟩ + 2) (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have ha0 := (hak k hk0).1; simp at hs1 hs2; omega
    omega

/-! ### Cross operations, balanced intervals, potential moves, and legal moves -/

/-- `f_b`: add `b` to the `×`-support of `f`. -/
noncomputable def insertCross (f : WeightFn) (b : ℤ) : WeightFn :=
  WeightFn.ofFinset (insert b f.supp)
/-- `f^a`: remove `a` from the `×`-support of `f`. -/
noncomputable def deleteCross (f : WeightFn) (a : ℤ) : WeightFn :=
  WeightFn.ofFinset (f.supp.erase a)
/-- `f_b^a`: delete `a` from and insert `b` into the `×`-support of `f`. -/
noncomputable def swapCross (f : WeightFn) (b a : ℤ) : WeightFn :=
  WeightFn.ofFinset (insert b (f.supp.erase a))
theorem insertCross_def (f : WeightFn) (b : ℤ) :
    insertCross f b = WeightFn.ofFinset (insert b f.supp) := by rfl
theorem deleteCross_def (f : WeightFn) (a : ℤ) :
    deleteCross f a = WeightFn.ofFinset (f.supp.erase a) := by rfl
theorem swapCross_def (f : WeightFn) (b a : ℤ) :
    swapCross f b a = WeightFn.ofFinset (insert b (f.supp.erase a)) := by rfl
@[simp] theorem supp_insertCross (f : WeightFn) (b : ℤ) :
    (insertCross f b).supp = insert b f.supp := by simp [insertCross]
@[simp] theorem supp_deleteCross (f : WeightFn) (a : ℤ) :
    (deleteCross f a).supp = f.supp.erase a := by simp [deleteCross]
@[simp] theorem supp_swapCross (f : WeightFn) (b a : ℤ) :
    (swapCross f b a).supp = insert b (f.supp.erase a) := by simp [swapCross]

@[simp] theorem insertCross_apply (f : WeightFn) (b x : ℤ) :
    insertCross f b x = if x = b then true else f x := by
  simp only [insertCross, WeightFn.ofFinset_apply, Finset.mem_insert, WeightFn.mem_supp]
  by_cases h : x = b <;> cases hx : f x <;> simp [h]
@[simp] theorem deleteCross_apply (f : WeightFn) (a x : ℤ) :
    deleteCross f a x = if x = a then false else f x := by
  simp only [deleteCross, WeightFn.ofFinset_apply, Finset.mem_erase, WeightFn.mem_supp]
  by_cases h : x = a <;> cases hx : f x <;> simp [h]
@[simp] theorem swapCross_apply (f : WeightFn) (b a x : ℤ) :
    swapCross f b a x = if x = b then true else if x = a then false else f x := by
  simp only [swapCross, WeightFn.ofFinset_apply, Finset.mem_insert, Finset.mem_erase,
    WeightFn.mem_supp]
  by_cases hb : x = b <;> by_cases ha : x = a <;> cases hx : f x <;> simp [hb, ha]
theorem swapCross_eq_insertCross_deleteCross (f : WeightFn) (b a : ℤ) :
    swapCross f b a = insertCross (deleteCross f a) b := by ext x; simp
theorem swapCross_comm {f : WeightFn} {b a : ℤ} (hba : b ≠ a) :
    deleteCross (insertCross f b) a = insertCross (deleteCross f a) b := by
  ext x; simp only [deleteCross_apply, insertCross_apply]
  by_cases hx : x = a <;> by_cases hxb : x = b <;> simp [hx, hxb, hba, hba.symm]

theorem atypicality_swapCross {f : WeightFn} {b a : ℤ} (hb : f b = false) (ha : f a = true) :
    (swapCross f b a).atypicality = f.atypicality := by
  have hnot : b ∉ f.supp.erase a := by simp [WeightFn.mem_supp, hb]
  rw [WeightFn.atypicality_def, supp_swapCross, Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (WeightFn.mem_supp.mpr ha), WeightFn.atypicality_def]
  have hpos : 0 < f.supp.card := Finset.card_pos.mpr ⟨a, WeightFn.mem_supp.mpr ha⟩; omega
theorem swapCross_shift (c : ℤ) (f : WeightFn) (b a : ℤ) :
    swapCross (f.shift c) (b + c) (a + c) = (swapCross f b a).shift c := by
  ext x; simp only [swapCross_apply, WeightFn.shift_apply]
  by_cases hb : x = b + c <;> by_cases ha : x = a + c <;>
    simp [hb, ha, show x - c = b ↔ x = b + c by omega, show x - c = a ↔ x = a + c by omega]

/-- An open integer interval `(b, a)` is balanced if it has equally many `×` and `·` symbols. -/
def IsBalanced (f : WeightFn) (b a : ℤ) : Prop :=
  ((Finset.Ioo b a).filter (fun x => f x = true)).card =
    ((Finset.Ioo b a).filter (fun x => f x = false)).card
instance instDecidableIsBalanced (f : WeightFn) (b a : ℤ) : Decidable (IsBalanced f b a) :=
  inferInstanceAs (Decidable (((Finset.Ioo b a).filter (fun x => f x = true)).card =
    ((Finset.Ioo b a).filter (fun x => f x = false)).card))
theorem isBalanced_iff (f : WeightFn) (b a : ℤ) :
    IsBalanced f b a ↔ ((Finset.Ioo b a).filter (fun x => f x = true)).card =
      ((Finset.Ioo b a).filter (fun x => f x = false)).card := Iff.rfl
theorem isBalanced_iff_tallyAt (c : ℤ) (f : WeightFn) {b a : ℤ} (hba : b < a) :
    IsBalanced f b a ↔ tallyAt c f (a - 1) = tallyAt c f b := by
  have h := tallyAt_sub_eq_cross_sub_dot c f hba; rw [isBalanced_iff]; omega
theorem isBalanced_iff_tally (f : WeightFn) (hr : 0 < f.atypicality) {b a : ℤ} (hba : b < a) :
    IsBalanced f b a ↔ tally f hr (a - 1) = tally f hr b :=
  isBalanced_iff_tallyAt (f.maxCross hr) f hba

theorem isBalanced_shift (c : ℤ) (f : WeightFn) (b a : ℤ) :
    IsBalanced (f.shift c) (b + c) (a + c) ↔ IsBalanced f b a := by
  have hc : ∀ t : Bool, (Finset.Ioo (b + c) (a + c)).filter (fun x => f.shift c x = t) =
      ((Finset.Ioo b a).filter (fun x => f x = t)).map ⟨(· + c), add_left_injective c⟩ := by
    intro t; ext x; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_map,
      Function.Embedding.coeFn_mk, WeightFn.shift_apply]
    exact ⟨fun h => ⟨x - c, ⟨⟨by omega, by omega⟩, h.2⟩, by omega⟩,
      fun ⟨y, hy, hye⟩ => ⟨⟨by omega, by omega⟩, by subst hye; simpa using hy.2⟩⟩
  simp only [isBalanced_iff, hc true, hc false, Finset.card_map]

/-- Equation `(2.2)`: if `(b, a)` is balanced with `b < a`, then `a - b = 2i - 1`
for some `i ≥ 1`, where `i - 1` is the number of `×` symbols in `(b, a)`. -/
theorem exists_index_of_isBalanced {f : WeightFn} {b a : ℤ} (hba : b < a)
    (hbal : IsBalanced f b a) :
    ∃ i : ℕ, 1 ≤ i ∧ a - b = 2 * (i : ℤ) - 1 ∧
      ((Finset.Ioo b a).filter (fun x => f x = true)).card = i - 1 := by
  set k := ((Finset.Ioo b a).filter (fun x => f x = true)).card
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Ioo b a) (fun x => f x = true)
  have hfilt : (Finset.Ioo b a).filter (fun x => ¬f x = true) =
      (Finset.Ioo b a).filter (fun x => f x = false) :=
    Finset.filter_congr fun x _ => by cases f x <;> simp
  rw [hfilt, ← hbal] at hpart
  have hcard := Int.card_Ioo b a
  have htoNat : ((a - b - 1).toNat : ℤ) = a - b - 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨k + 1, by omega, ?_, by simp⟩; push_cast; omega

/-- A potential move `f → f_b^a`: `b < a`, `f(b) = ·`, `f(a) = ×`, and `(b, a)` balanced. -/
def IsPotentialMove (f : WeightFn) (b a : ℤ) : Prop :=
  b < a ∧ f b = false ∧ f a = true ∧ IsBalanced f b a
instance instDecidableIsPotentialMove (f : WeightFn) (b a : ℤ) :
    Decidable (IsPotentialMove f b a) :=
  inferInstanceAs (Decidable (b < a ∧ f b = false ∧ f a = true ∧ IsBalanced f b a))
theorem isPotentialMove_iff (f : WeightFn) (b a : ℤ) :
    IsPotentialMove f b a ↔ b < a ∧ f b = false ∧ f a = true ∧ IsBalanced f b a := Iff.rfl
theorem isPotentialMove_shift (c : ℤ) (f : WeightFn) (b a : ℤ) :
    IsPotentialMove (f.shift c) (b + c) (a + c) ↔ IsPotentialMove f b a := by
  simp only [isPotentialMove_iff, WeightFn.shift_apply, add_sub_cancel_right, isBalanced_shift]
  exact and_congr_left' ⟨fun h => by omega, fun h => by omega⟩

theorem exists_index_of_isPotentialMove {f : WeightFn} {b a : ℤ} (hm : IsPotentialMove f b a) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ f.atypicality ∧ a - b = 2 * (i : ℤ) - 1 := by
  obtain ⟨hba, _, ha, hbal⟩ := hm
  obtain ⟨i, hi1, hab_eq, hcard⟩ := exists_index_of_isBalanced hba hbal
  refine ⟨i, hi1, ?_, hab_eq⟩
  have hsub : insert a ((Finset.Ioo b a).filter (fun x => f x = true)) ⊆ f.supp := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo] at hx
    exact hx.elim (fun he => he ▸ WeightFn.mem_supp.mpr ha) (fun h => WeightFn.mem_supp.mpr h.2)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp), hcard, ← WeightFn.atypicality_def] at hle; omega

theorem tally_eq_zero_of_isPotentialMove {f : WeightFn} (hr : 0 < f.atypicality) {b : ℤ}
    (hm : IsPotentialMove f b (f.maxCross hr)) : tally f hr b = 0 := by
  have heq := (isBalanced_iff_tally f hr hm.1).mp hm.2.2.2
  rw [tally_maxCross_sub_one] at heq; exact heq.symm

/-- A legal move `M_b^a f` is a potential move where every prefix `(b, x)` (`x ∈ (b, a]`) has
at least as many `×` as `·` symbols. -/
def IsLegalMove (f : WeightFn) (b a : ℤ) : Prop :=
  IsPotentialMove f b a ∧ ∀ x ∈ Finset.Ioc b a,
    ((Finset.Ioo b x).filter (fun y => f y = false)).card ≤
      ((Finset.Ioo b x).filter (fun y => f y = true)).card
instance instDecidableIsLegalMove (f : WeightFn) (b a : ℤ) : Decidable (IsLegalMove f b a) :=
  inferInstanceAs (Decidable (IsPotentialMove f b a ∧ ∀ x ∈ Finset.Ioc b a,
    ((Finset.Ioo b x).filter (fun y => f y = false)).card ≤
      ((Finset.Ioo b x).filter (fun y => f y = true)).card))
theorem isLegalMove_iff (f : WeightFn) (b a : ℤ) :
    IsLegalMove f b a ↔ IsPotentialMove f b a ∧ ∀ x ∈ Finset.Ioc b a,
      ((Finset.Ioo b x).filter (fun y => f y = false)).card ≤
        ((Finset.Ioo b x).filter (fun y => f y = true)).card := Iff.rfl

theorem isLegalMove_iff_tallyAt (c : ℤ) (f : WeightFn) (b a : ℤ) :
    IsLegalMove f b a ↔
      IsPotentialMove f b a ∧ ∀ x ∈ Finset.Ioc b a, 0 ≤ tallyAt c f (x - 1) - tallyAt c f b := by
  rw [isLegalMove_iff]; refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
  rw [tallyAt_sub_eq_cross_sub_dot c f (Finset.mem_Ioc.mp hx).1]; omega

/-- Equation `(2.4)`: `M_b^a f` is legal iff `T_f(x - 1) - T_f(b) ≥ 0` on
`(b, a]`. -/
theorem isLegalMove_iff_tally (f : WeightFn) (hr : 0 < f.atypicality) (b a : ℤ) :
    IsLegalMove f b a ↔
      IsPotentialMove f b a ∧ ∀ x ∈ Finset.Ioc b a, 0 ≤ tally f hr (x - 1) - tally f hr b :=
  isLegalMove_iff_tallyAt (f.maxCross hr) f b a

theorem isLegalMove_iff_tally_nonneg_maxCross (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    IsLegalMove f b (f.maxCross hr) ↔ IsPotentialMove f b (f.maxCross hr) ∧
      ∀ x ∈ Finset.Ioc b (f.maxCross hr), 0 ≤ tally f hr (x - 1) := by
  rw [isLegalMove_iff_tally f hr]
  refine ⟨fun ⟨hm, h⟩ => ⟨hm, fun x hx => ?_⟩, fun ⟨hm, h⟩ => ⟨hm, fun x hx => ?_⟩⟩ <;>
    have hb0 := tally_eq_zero_of_isPotentialMove hr hm <;> linarith [h x hx]

theorem isLegalMove_shift (c : ℤ) (f : WeightFn) (b a : ℤ) :
    IsLegalMove (f.shift c) (b + c) (a + c) ↔ IsLegalMove f b a := by
  rw [isLegalMove_iff_tallyAt (a + c), isLegalMove_iff_tallyAt a, isPotentialMove_shift]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have h1 := h (x + c) (by simp only [Finset.mem_Ioc] at hx ⊢; omega)
    rwa [show x + c - 1 = x - 1 + c by ring, tallyAt_shift, tallyAt_shift] at h1
  · have h1 := h (x - c) (by simp only [Finset.mem_Ioc] at hx ⊢; omega)
    rwa [← tallyAt_shift c a f (x - c - 1), ← tallyAt_shift c a f b,
      show x - c - 1 + c = x - 1 by ring] at h1

theorem mem_supportInterval_of_isLegalMove {f : WeightFn} (hr : 0 < f.atypicality) {b : ℤ}
    (hb : IsLegalMove f b (f.maxCross hr)) : b ∈ supportInterval f hr := by
  rw [isLegalMove_iff_tally f hr] at hb; rw [mem_supportInterval]; refine ⟨?_, hb.1.1.le⟩
  by_contra! hlt
  have hle := hb.2 (b + 2) (Finset.mem_Ioc.mpr ⟨by omega, by
    have := f.minCross_le_maxCross hr; omega⟩)
  have hf1 := WeightFn.eq_false_of_lt_minCross hr (x := b + 1) (by omega)
  have hs := tally_succ f hr b; rw [hf1] at hs; simp at hs
  rw [show b + 2 - 1 = b + 1 by ring] at hle; omega

/-- Equation `(2.3)`: `PM f`, indices `i ∈ [1, r]` of potential moves from `a_r`. -/
noncomputable def potentialMoves (f : WeightFn) (hr : 0 < f.atypicality) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) f.atypicality).filter
    (fun i : ℕ => IsPotentialMove f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
theorem potentialMoves_def (f : WeightFn) (hr : 0 < f.atypicality) :
    potentialMoves f hr = (Finset.Icc (1 : ℕ) f.atypicality).filter
      (fun i : ℕ => IsPotentialMove f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)) := by
  rfl
@[simp] theorem mem_potentialMoves {f : WeightFn} {hr : 0 < f.atypicality} {i : ℕ} :
    i ∈ potentialMoves f hr ↔
      IsPotentialMove f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr) := by
  simp only [potentialMoves, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hm => ?_⟩
  obtain ⟨j, hj1, hjr, hdiff⟩ := exists_index_of_isPotentialMove hm
  have hij : i = j := by omega
  subst hij; exact ⟨⟨hj1, hjr⟩, hm⟩
theorem one_le_of_mem_potentialMoves {f : WeightFn} {hr : 0 < f.atypicality} {i : ℕ}
    (hi : i ∈ potentialMoves f hr) : 1 ≤ i := by
  have hm := (mem_potentialMoves.mp hi).1; omega
theorem le_atypicality_of_mem_potentialMoves {f : WeightFn} {hr : 0 < f.atypicality} {i : ℕ}
    (hi : i ∈ potentialMoves f hr) : i ≤ f.atypicality := by
  obtain ⟨j, _, hjr, _⟩ := exists_index_of_isPotentialMove (mem_potentialMoves.mp hi); omega

/-- `LM f`: indices `i ∈ [1, r]` giving a legal move `M_{a+1-2i}^a f` from `a = f.maxCross hr`. -/
noncomputable def legalMoves (f : WeightFn) (hr : 0 < f.atypicality) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) f.atypicality).filter
    (fun i : ℕ => IsLegalMove f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
theorem legalMoves_def (f : WeightFn) (hr : 0 < f.atypicality) :
    legalMoves f hr = (Finset.Icc (1 : ℕ) f.atypicality).filter
      (fun i : ℕ => IsLegalMove f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)) := by rfl
@[simp] theorem mem_legalMoves {f : WeightFn} {hr : 0 < f.atypicality} {i : ℕ} :
    i ∈ legalMoves f hr ↔
      IsLegalMove f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr) := by
  simp only [legalMoves, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hm => ?_⟩
  obtain ⟨j, hj1, hjr, hdiff⟩ := exists_index_of_isPotentialMove hm.1
  have hij : i = j := by omega
  subst hij; exact ⟨⟨hj1, hjr⟩, hm⟩
theorem legalMoves_subset_potentialMoves (f : WeightFn) (hr : 0 < f.atypicality) :
    legalMoves f hr ⊆ potentialMoves f hr :=
  fun _ hi => mem_potentialMoves.mpr (mem_legalMoves.mp hi).1

/-- `PM^* f = PM f ∪ {1/2}` (with `{1/2}` when `#f = 0`). -/
noncomputable def potentialMovesStar (f : WeightFn) : Finset ℚ :=
  if hr : 0 < f.atypicality then insert (1 / 2 : ℚ) ((potentialMoves f hr).image Nat.cast)
  else {1 / 2}
theorem potentialMovesStar_def (f : WeightFn) :
    potentialMovesStar f = if hr : 0 < f.atypicality then
      insert (1 / 2 : ℚ) ((potentialMoves f hr).image Nat.cast) else {1 / 2} := by rfl
theorem mem_potentialMovesStar {f : WeightFn} {q : ℚ} :
    q ∈ potentialMovesStar f ↔
      q = 1 / 2 ∨ ∃ hr : 0 < f.atypicality, ∃ i ∈ potentialMoves f hr, (i : ℚ) = q := by
  rw [potentialMovesStar_def]; split_ifs with hr
  · simp only [Finset.mem_insert, Finset.mem_image]
    exact ⟨by rintro (rfl | ⟨i, hi, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨hr, i, hi, rfl⟩],
      by rintro (rfl | ⟨_, i, hi, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨i, hi, rfl⟩]⟩
  · exact ⟨fun h => Or.inl (Finset.mem_singleton.mp h),
      fun h => h.elim (fun he => Finset.mem_singleton.mpr he) fun ⟨hr', _⟩ => absurd hr' hr⟩
theorem card_potentialMovesStar_eq (f : WeightFn) (hr : 0 < f.atypicality) :
    (potentialMovesStar f).card = (potentialMoves f hr).card + 1 := by
  rw [potentialMovesStar_def]; split_ifs
  have hnot : (1 / 2 : ℚ) ∉ (potentialMoves f hr).image Nat.cast := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
    have hnat : 2 * i = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * i = 1)
    omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Nat.cast_injective]

theorem potentialMoves_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    potentialMoves (f.shift c) hr' = potentialMoves f hr := by
  ext i; rw [mem_potentialMoves, mem_potentialMoves, WeightFn.maxCross_shift c f hr hr',
    show f.maxCross hr + c + 1 - 2 * (i : ℤ) = f.maxCross hr + 1 - 2 * (i : ℤ) + c by ring]
  exact isPotentialMove_shift c f _ _
theorem legalMoves_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    legalMoves (f.shift c) hr' = legalMoves f hr := by
  ext i; rw [mem_legalMoves, mem_legalMoves, WeightFn.maxCross_shift c f hr hr',
    show f.maxCross hr + c + 1 - 2 * (i : ℤ) = f.maxCross hr + 1 - 2 * (i : ℤ) + c by ring]
  exact isLegalMove_shift c f _ _
theorem potentialMovesStar_shift (c : ℤ) (f : WeightFn) :
    potentialMovesStar (f.shift c) = potentialMovesStar f := by
  simp only [potentialMovesStar_def, WeightFn.atypicality_shift]
  split_ifs with hr; · simp [potentialMoves_shift c f hr]
  · rfl

/-- Equation `(2.5)`: `a + 1 - 2i` for `i ∈ PM f` are the zeros `b ≤ a` of `T_f`
with `f(b) = ·` and `(b, a)` balanced. -/
theorem image_potentialMoves_eq_setOf (f : WeightFn) (hr : 0 < f.atypicality) :
    ((potentialMoves f hr).image (fun i : ℕ => f.maxCross hr + 1 - 2 * (i : ℤ)) : Set ℤ) =
      {b : ℤ | tally f hr b = 0 ∧ b ≤ f.maxCross hr ∧ f b = false ∧
        IsBalanced f b (f.maxCross hr)} := by
  ext b; simp only [Finset.mem_coe, Finset.mem_image, Set.mem_ofPred_eq, mem_potentialMoves]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨tally_eq_zero_of_isPotentialMove hr hi, hi.1.le, hi.2.1, hi.2.2.2⟩
  · rintro ⟨_, hble, hfb, hbal⟩
    have hlt : b < f.maxCross hr :=
      lt_of_le_of_ne hble fun heq => by rw [heq, WeightFn.maxCross_eq_true f hr] at hfb; cases hfb
    have hm : IsPotentialMove f b (f.maxCross hr) :=
      ⟨hlt, hfb, WeightFn.maxCross_eq_true f hr, hbal⟩
    obtain ⟨i, _, _, hdiff⟩ := exists_index_of_isPotentialMove hm
    have hb_eq : f.maxCross hr + 1 - 2 * (i : ℤ) = b := by omega
    exact ⟨i, by rw [hb_eq]; exact hm, hb_eq⟩

theorem image_potentialMoves_eq_filter (f : WeightFn) (hr : 0 < f.atypicality) :
    (potentialMoves f hr).image (fun i : ℕ => f.maxCross hr + 1 - 2 * (i : ℤ)) =
      (Finset.Icc (f.maxCross hr + 1 - 2 * (f.atypicality : ℤ)) (f.maxCross hr)).filter
        (fun b => tally f hr b = 0 ∧ b ≤ f.maxCross hr ∧ f b = false ∧
          IsBalanced f b (f.maxCross hr)) := by
  ext b; have hset := Set.ext_iff.mp (image_potentialMoves_eq_setOf f hr) b
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Icc] at hset ⊢
  refine ⟨fun hb => ⟨?_, hset.mp hb⟩, fun hb => hset.mpr hb.2⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  have := one_le_of_mem_potentialMoves hi; have := le_atypicality_of_mem_potentialMoves hi; omega

theorem image_legalMoves_eq_filter (f : WeightFn) (hr : 0 < f.atypicality) :
    (legalMoves f hr).image (fun i : ℕ => f.maxCross hr + 1 - 2 * (i : ℤ)) =
      (supportInterval f hr).filter (fun b =>
        tally f hr b = 0 ∧ b ≤ f.maxCross hr ∧ f b = false ∧ IsBalanced f b (f.maxCross hr) ∧
          ∀ x ∈ Finset.Ioc b (f.maxCross hr), 0 ≤ tally f hr (x - 1)) := by
  ext b; simp only [Finset.mem_image, mem_legalMoves, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_supportInterval_of_isLegalMove hr hi, tally_eq_zero_of_isPotentialMove hr hi.1,
      hi.1.1.le, hi.1.2.1, hi.1.2.2.2, ((isLegalMove_iff_tally_nonneg_maxCross f hr _).mp hi).2⟩
  · rintro ⟨_, _, hble, hfb, hbal, hnonneg⟩
    have hlt : b < f.maxCross hr :=
      lt_of_le_of_ne hble fun heq => by rw [heq, WeightFn.maxCross_eq_true f hr] at hfb; cases hfb
    have hm : IsPotentialMove f b (f.maxCross hr) :=
      ⟨hlt, hfb, WeightFn.maxCross_eq_true f hr, hbal⟩
    have hleg := (isLegalMove_iff_tally_nonneg_maxCross f hr b).mpr ⟨hm, hnonneg⟩
    obtain ⟨i, _, _, hdiff⟩ := exists_index_of_isPotentialMove hm
    have hb_eq : f.maxCross hr + 1 - 2 * (i : ℤ) = b := by omega
    exact ⟨i, by rw [hb_eq]; exact hleg, hb_eq⟩

/-! ### Worked examples (`Example 2.1` and `Example 2.3`) -/

/-- `Example 2.1`: `f = (1, 2, 3, 7, 9)`. -/
def example21Weight : WeightFn := WeightFn.ofFinset {1, 2, 3, 7, 9}
theorem example21Weight_def : example21Weight = WeightFn.ofFinset {1, 2, 3, 7, 9} := by rfl
theorem example21Weight_apply (x : ℤ) :
    example21Weight x = decide (x ∈ ({1, 2, 3, 7, 9} : Finset ℤ)) := by
  rw [example21Weight_def, WeightFn.ofFinset_apply]
theorem example21_atypicality : example21Weight.atypicality = 5 := by
  rw [example21Weight_def, WeightFn.atypicality_ofFinset]; decide
theorem example21_maxCross (hr : 0 < example21Weight.atypicality) :
    example21Weight.maxCross hr = 9 := by
  have h := WeightFn.maxCross_eq_true example21Weight hr; rw [example21Weight_apply] at h
  refine le_antisymm (by simp at h; omega) (WeightFn.le_maxCross_of_mem_supp hr ?_)
  rw [WeightFn.mem_supp, example21Weight_apply]; decide
theorem example21_tally_values (hr : 0 < example21Weight.atypicality) :
    (List.range 10).map (fun n : ℕ => tally example21Weight hr n) =
      [0, 1, 2, 3, 2, 1, 0, 1, 0, 1] := by
  simp only [tally_def, example21_maxCross hr, tallyAt_def, example21Weight_apply]; decide
theorem example21_potentialMoves (hr : 0 < example21Weight.atypicality) :
    potentialMoves example21Weight hr = {1, 2, 5} := by
  simp only [potentialMoves_def, example21_atypicality, example21_maxCross hr, isPotentialMove_iff,
    isBalanced_iff, example21Weight_apply]; decide
theorem example21_legalMoves (hr : 0 < example21Weight.atypicality) :
    legalMoves example21Weight hr = {1, 2, 5} := by
  simp only [legalMoves_def, example21_atypicality, example21_maxCross hr, isLegalMove_iff,
    isPotentialMove_iff, isBalanced_iff, example21Weight_apply]; decide

/-- `Example 2.3`: `f = (1, 4, 5, 7)`. -/
def example23Weight : WeightFn := WeightFn.ofFinset {1, 4, 5, 7}
theorem example23Weight_def : example23Weight = WeightFn.ofFinset {1, 4, 5, 7} := by rfl
theorem example23Weight_apply (x : ℤ) :
    example23Weight x = decide (x ∈ ({1, 4, 5, 7} : Finset ℤ)) := by
  rw [example23Weight_def, WeightFn.ofFinset_apply]
theorem example23_atypicality : example23Weight.atypicality = 4 := by
  rw [example23Weight_def, WeightFn.atypicality_ofFinset]; decide
theorem example23_maxCross (hr : 0 < example23Weight.atypicality) :
    example23Weight.maxCross hr = 7 := by
  have h := WeightFn.maxCross_eq_true example23Weight hr; rw [example23Weight_apply] at h
  refine le_antisymm (by simp at h; omega) (WeightFn.le_maxCross_of_mem_supp hr ?_)
  rw [WeightFn.mem_supp, example23Weight_apply]; decide
theorem example23_tally_three (hr : 0 < example23Weight.atypicality) :
    tally example23Weight hr 3 = -1 := by
  simp only [tally_def, example23_maxCross hr, tallyAt_def, example23Weight_apply]; decide
theorem example23_not_isLegalMove_zero : ¬ IsLegalMove example23Weight 0 7 := by
  simp only [isLegalMove_iff, isPotentialMove_iff, isBalanced_iff, example23Weight_apply]; decide
theorem example23_not_isLegalMove_two : ¬ IsLegalMove example23Weight 2 7 := by
  simp only [isLegalMove_iff, isPotentialMove_iff, isBalanced_iff, example23Weight_apply]; decide
theorem example23_potentialMoves (hr : 0 < example23Weight.atypicality) :
    potentialMoves example23Weight hr = {1, 3, 4} := by
  simp only [potentialMoves_def, example23_atypicality, example23_maxCross hr, isPotentialMove_iff,
    isBalanced_iff, example23Weight_apply]; decide
theorem example23_legalMoves (hr : 0 < example23Weight.atypicality) :
    legalMoves example23Weight hr = {1} := by
  simp only [legalMoves_def, example23_atypicality, example23_maxCross hr, isLegalMove_iff,
    isPotentialMove_iff, isBalanced_iff, example23Weight_apply]; decide

end Papers.arxiv_2509_10868
