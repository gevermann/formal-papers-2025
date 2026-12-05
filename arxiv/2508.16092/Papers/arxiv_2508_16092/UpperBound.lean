module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Takuya Mieno, Shunsuke
   Inenaga, "On the number of MUSs crossing a position", arXiv:2508.16092,
   https://arxiv.org/abs/2508.16092. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2508_16092.KeyLemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upper Bound on the Number of MUSs Crossing a Position

This module formalizes Section 3.1 (Lemma 2 and the `O(√n)` upper bound of Theorem 1,
`main.tex:345-406`) of Fujimaru, Mieno, and Inenaga, *On the number of MUSs crossing a position*
(`arXiv:2508.16092`).

## Main definitions

* `Papers.arxiv_2508_16092.markedPos`: the marked position `i_k` inside the non-original
  occurrence `S_k` of `s_k = M_k.tail` corresponding to position `pos` in `M_k`.

## Main results

* `Papers.arxiv_2508_16092.markedPos_injective`: the marked positions `i_1, ..., i_h` are
  pairwise distinct.
* `Papers.arxiv_2508_16092.lem_ik_interval` (`lem:ik_interval`, `main.tex:374-377`):
  for the sorting permutation `f` of the marked positions, `i_{f(x+2)} - i_{f(x)} > h - ω`
  where `ω = max {f(x), f(x+1), f(x+2)}` (in 1-based indexing, `ω + 1` in 0-based `Fin h`).
* `Papers.arxiv_2508_16092.card_musCrossing_sq_le`: `|MUS(T, pos)|² ≤ 15 * |T|`.
* `Papers.arxiv_2508_16092.card_musCrossing_le_four_sqrt`: `|MUS(T, pos)| ≤ 4 * √|T|`.
* `Papers.arxiv_2508_16092.maxMusCrossing_isBigO`: `maxMusCrossing α n = O(√n)`.
-/

public section

namespace Papers.arxiv_2508_16092

universe u

variable {α : Type u}

/-! ### Marked positions on non-original suffix occurrences -/

/-- Given `h + 1` ordered MUSs crossing `pos` with start positions `p : Fin (h + 1) → ℕ` and
non-original occurrences `sStart : Fin h → ℕ` of the first `h` suffixes `s_k`, the marked position
`i_k` inside `S_k` corresponding to `pos` in `M_k` is `sStart k + (pos - (p k.castSucc + 1))`. -/
def markedPos {h : ℕ} (pos : ℕ) (p : Fin (h + 1) → ℕ) (sStart : Fin h → ℕ) (k : Fin h) : ℕ :=
  sStart k + (pos - (p k.castSucc + 1))

/-- A strictly monotone function `p : Fin n → ℕ` increases by at least `b - a` from `a` to `b`. -/
private lemma strictMono_nat_add_le {n : ℕ} {p : Fin n → ℕ} (hp : StrictMono p)
    {a b : Fin n} (hab : a.val ≤ b.val) :
    p a + (b.val - a.val) ≤ p b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : a = b := Fin.ext (by omega)
    subst hba
    simp only [Nat.sub_self, add_zero, le_refl]
  | succ d ih =>
    have hlt : a.val + d < n := by omega
    let b' : Fin n := ⟨a.val + d, hlt⟩
    have hb'_val : b'.val = a.val + d := rfl
    have hih := ih (b := b') (by omega) hb'_val
    have hstep : p b' < p b := hp (show b' < b by simp only [Fin.lt_def, hb'_val]; omega)
    omega

/-- Each marked position `i_k` lies within `[0, T.length)`. -/
theorem markedPos_lt_length {T : List α} {pos h : ℕ}
    {M : Fin (h + 1) → List α} {p : Fin (h + 1) → ℕ}
    (hM : ∀ k, M k ∈ musCrossing T pos)
    (hp : ∀ k, p k ∈ occPositions T (M k))
    (hp_mono : StrictMono p)
    {sStart : Fin h → ℕ}
    (hsStart : ∀ k : Fin h, sStart k ∈ occPositions T (M k.castSucc).tail ∧
      sStart k ≠ p k.castSucc + 1)
    (k : Fin h) :
    markedPos pos p sStart k < T.length := by
  have hlast_le : p (Fin.last h) ≤ pos := (crossing_bounds_of_mem (hM (Fin.last h)) (hp _)).1
  have hpk_lt : p k.castSucc < p (Fin.last h) := hp_mono (Fin.castSucc_lt_last k)
  have hpos_lt : pos < p k.castSucc + (M k.castSucc).length :=
    (crossing_bounds_of_mem (hM k.castSucc) (hp _)).2
  have hs_len := mem_occPositions_le_length (hsStart k).1
  rw [List.length_tail] at hs_len
  unfold markedPos
  omega

/-- Each marked position `i_k` differs from `pos`. -/
theorem markedPos_ne_pos {T : List α} {pos h : ℕ}
    {M : Fin (h + 1) → List α} {p : Fin (h + 1) → ℕ}
    (hM : ∀ k, M k ∈ musCrossing T pos)
    (hp : ∀ k, p k ∈ occPositions T (M k))
    (hp_mono : StrictMono p)
    {sStart : Fin h → ℕ}
    (hsStart : ∀ k : Fin h, sStart k ∈ occPositions T (M k.castSucc).tail ∧
      sStart k ≠ p k.castSucc + 1)
    (k : Fin h) :
    markedPos pos p sStart k ≠ pos := by
  have hlast_le : p (Fin.last h) ≤ pos := (crossing_bounds_of_mem (hM (Fin.last h)) (hp _)).1
  have hpk_lt : p k.castSucc < p (Fin.last h) := hp_mono (Fin.castSucc_lt_last k)
  have hne := (hsStart k).2
  unfold markedPos
  omega

/-- Helper: if `k < l`, then `markedPos k ≠ markedPos l`. -/
private lemma markedPos_ne_of_lt {T : List α} {pos h : ℕ}
    {M : Fin (h + 1) → List α} {p : Fin (h + 1) → ℕ}
    (hM : ∀ k, M k ∈ musCrossing T pos)
    (hp : ∀ k, p k ∈ occPositions T (M k))
    (hp_mono : StrictMono p)
    {sStart : Fin h → ℕ}
    (hsStart : ∀ k : Fin h, sStart k ∈ occPositions T (M k.castSucc).tail ∧
      sStart k ≠ p k.castSucc + 1)
    {k l : Fin h} (hkl : k < l) :
    markedPos pos p sStart k ≠ markedPos pos p sStart l := by
  intro heq
  unfold markedPos at heq
  have hlast_le : p (Fin.last h) ≤ pos := (crossing_bounds_of_mem (hM (Fin.last h)) (hp _)).1
  have hpl_lt : p l.castSucc < p (Fin.last h) := hp_mono (Fin.castSucc_lt_last l)
  have hpkl : p k.castSucc < p l.castSucc := hp_mono (Fin.castSucc_lt_castSucc_iff.mpr hkl)
  have hpos_lt_k : pos < p k.castSucc + (M k.castSucc).length :=
    (crossing_bounds_of_mem (hM k.castSucc) (hp _)).2
  have hshift : sStart l = sStart k + (p l.castSucc - p k.castSucc) := by omega
  have hMUS_l : IsMUS T (M l.castSucc) := isMUS_of_mem_musCrossing (hM l.castSucc)
  have hsk_get := mem_occPositions_iff_getElem?.mp (hsStart k).1
  have hsl_get := mem_occPositions_iff_getElem?.mp (hsStart l).1
  have hpk_get := mem_occPositions_iff_getElem?.mp (hp k.castSucc)
  have hpl_get := mem_occPositions_iff_getElem?.mp (hp l.castSucc)
  rw [List.length_tail] at hsk_get hsl_get
  -- Character at `sStart l - 1` matches `T[p l.castSucc]`, giving another occurrence of `M l`.
  have hprev : T[sStart l - 1]? = T[p l.castSucc]? := by
    set off := p l.castSucc - (p k.castSucc + 1)
    have hoff_lt : off < (M k.castSucc).length - 1 := by omega
    have h1 := hsk_get.2 off hoff_lt
    have hidx1 : sStart k + off = sStart l - 1 := by omega
    rw [hidx1, List.getElem?_tail] at h1
    have h2 := hpk_get.2 (off + 1) (by omega)
    have hidx2 : p k.castSucc + (off + 1) = p l.castSucc := by omega
    rw [hidx2] at h2
    exact h1.trans h2.symm
  have hocc_l : sStart l - 1 ∈ occPositions T (M l.castSucc) := by
    rw [mem_occPositions_iff_getElem?]
    refine ⟨by omega, fun t ht ↦ ?_⟩
    cases t with
    | zero =>
      rw [Nat.add_zero, hprev]
      simpa only [Nat.add_zero] using hpl_get.2 0 hMUS_l.length_pos
    | succ t =>
      have hidx : sStart l - 1 + (t + 1) = sStart l + t := by omega
      rw [hidx, hsl_get.2 t (by omega), List.getElem?_tail]
  have hEq1 := eq_uniqueStartPos hMUS_l.isUnique hocc_l
  have hEq2 := eq_uniqueStartPos hMUS_l.isUnique (hp l.castSucc)
  exact (hsStart l).2 (by omega)

/-- The marked positions `i_1, ..., i_h` are pairwise distinct. -/
theorem markedPos_injective {T : List α} {pos h : ℕ}
    {M : Fin (h + 1) → List α} {p : Fin (h + 1) → ℕ}
    (hM : ∀ k, M k ∈ musCrossing T pos)
    (hp : ∀ k, p k ∈ occPositions T (M k))
    (hp_mono : StrictMono p)
    {sStart : Fin h → ℕ}
    (hsStart : ∀ k : Fin h, sStart k ∈ occPositions T (M k.castSucc).tail ∧
      sStart k ≠ p k.castSucc + 1) :
    Function.Injective (markedPos pos p sStart) := by
  intro k l heq
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · exact absurd heq (markedPos_ne_of_lt hM hp hp_mono hsStart hlt)
  · rfl
  · exact absurd heq.symm (markedPos_ne_of_lt hM hp hp_mono hsStart hgt)

/-! ### Lemma 2 (`lem:ik_interval`) -/

/-- Sorting three pairwise distinct elements of `Fin h`. -/
private lemma sort_three_fin {h : ℕ} {a b c : Fin h}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ c₁ c₂ c₃ : Fin h,
      c₁ < c₂ ∧ c₂ < c₃ ∧
      c₃.val = max a.val (max b.val c.val) ∧
      (∀ k, (k = c₁ ∨ k = c₂ ∨ k = c₃) → (k = a ∨ k = b ∨ k = c)) := by
  have h1 : a.val ≠ b.val := fun e ↦ hab (Fin.ext e)
  have h2 : a.val ≠ c.val := fun e ↦ hac (Fin.ext e)
  have h3 : b.val ≠ c.val := fun e ↦ hbc (Fin.ext e)
  rcases lt_or_gt_of_ne h1 with h_ab | h_ba
  · rcases lt_or_gt_of_ne h3 with h_bc | h_cb
    · exact ⟨a, b, c, h_ab, h_bc, by omega, fun _ hk ↦ hk⟩
    · rcases lt_or_gt_of_ne h2 with h_ac | h_ca
      · exact ⟨a, c, b, h_ac, h_cb, by omega,
          fun _ hk ↦ by rcases hk with rfl | rfl | rfl <;> tauto⟩
      · exact ⟨c, a, b, h_ca, h_ab, by omega,
          fun _ hk ↦ by rcases hk with rfl | rfl | rfl <;> tauto⟩
  · rcases lt_or_gt_of_ne h2 with h_ac | h_ca
    · exact ⟨b, a, c, h_ba, h_ac, by omega,
        fun _ hk ↦ by rcases hk with rfl | rfl | rfl <;> tauto⟩
    · rcases lt_or_gt_of_ne h3 with h_bc | h_cb
      · exact ⟨b, c, a, h_bc, h_ca, by omega,
          fun _ hk ↦ by rcases hk with rfl | rfl | rfl <;> tauto⟩
      · exact ⟨c, b, a, h_cb, h_ba, by omega,
          fun _ hk ↦ by rcases hk with rfl | rfl | rfl <;> tauto⟩

/-- **Lemma 2** (`lem:ik_interval`, `main.tex:374-377`):
For `h + 1` ordered MUSs crossing `pos` and the sorting permutation `f` of the `h` marked positions,
for every `x` with `x + 2 < h` and `ω = max {f(x), f(x+1), f(x+2)}` (0-based, so `ω + 1` in
1-based indexing), we have `i_{f(x+2)} - i_{f(x)} > h - (ω + 1)`. -/
theorem lem_ik_interval {T : List α} {pos h : ℕ}
    {M : Fin (h + 1) → List α} {p : Fin (h + 1) → ℕ}
    (hM : ∀ k, M k ∈ musCrossing T pos)
    (hp : ∀ k, p k ∈ occPositions T (M k))
    (hp_mono : StrictMono p)
    {sStart : Fin h → ℕ}
    (hsStart : ∀ k : Fin h, sStart k ∈ occPositions T (M k.castSucc).tail ∧
      sStart k ≠ p k.castSucc + 1)
    {f : Fin h ≃ Fin h}
    (hf : StrictMono (markedPos pos p sStart ∘ f))
    {x : ℕ} (hx : x + 2 < h) :
    h - (max (f ⟨x, by omega⟩).val
      (max (f ⟨x + 1, by omega⟩).val (f ⟨x + 2, hx⟩).val) + 1) <
      markedPos pos p sStart (f ⟨x + 2, hx⟩) -
        markedPos pos p sStart (f ⟨x, by omega⟩) := by
  let fx0 : Fin h := f ⟨x, by omega⟩
  let fx1 : Fin h := f ⟨x + 1, by omega⟩
  let fx2 : Fin h := f ⟨x + 2, hx⟩
  have hne01 : fx0 ≠ fx1 := fun e ↦ by
    have := f.injective e; simp only [Fin.mk.injEq] at this; omega
  have hne02 : fx0 ≠ fx2 := fun e ↦ by
    have := f.injective e; simp only [Fin.mk.injEq] at this; omega
  have hne12 : fx1 ≠ fx2 := fun e ↦ by
    have := f.injective e; simp only [Fin.mk.injEq] at this; omega
  obtain ⟨c₁, c₂, c₃, hc12, hc23, hc3_max, hmem_abc⟩ := sort_three_fin hne01 hne02 hne12
  -- Apply Lemma 1 to the three ordered MUSs `M c₁`, `M c₂`, `M c₃`.
  have hord12 : p c₁.castSucc < p c₂.castSucc := hp_mono (Fin.castSucc_lt_castSucc_iff.mpr hc12)
  have hord23 : p c₂.castSucc < p c₃.castSucc := hp_mono (Fin.castSucc_lt_castSucc_iff.mpr hc23)
  have hkey := lem_u_not_overlapped
    (hM c₁.castSucc) (hM c₂.castSucc) (hM c₃.castSucc)
    (hp c₁.castSucc) (hp c₂.castSucc) (hp c₃.castSucc)
    hord12 hord23
    (hsStart c₁).1 (hsStart c₂).1 (hsStart c₃).1
    (hsStart c₁).2 (hsStart c₂).2 (hsStart c₃).2
  set uLen := (slice T (p c₃.castSucc + 1) (p c₁.castSucc + (M c₁.castSucc).length)).length
  -- Shift each `U_k` by the common offset `δ = pos - (p c₃ + 1)` to reach `markedPos`.
  have hlast_le : p (Fin.last h) ≤ pos := (crossing_bounds_of_mem (hM (Fin.last h)) (hp _)).1
  have hpc3_lt : p c₃.castSucc < p (Fin.last h) := hp_mono (Fin.castSucc_lt_last c₃)
  set δ := pos - (p c₃.castSucc + 1)
  have hm1 : markedPos pos p sStart c₁ = sStart c₁ + (p c₃.castSucc - p c₁.castSucc) + δ := by
    unfold markedPos; omega
  have hm2 : markedPos pos p sStart c₂ = sStart c₂ + (p c₃.castSucc - p c₂.castSucc) + δ := by
    unfold markedPos; omega
  have hm3 : markedPos pos p sStart c₃ = sStart c₃ + δ := by
    unfold markedPos; omega
  -- Extract a pair `y, z ∈ {c₁, c₂, c₃}` whose marked positions are at least `uLen` apart.
  have hsep : ∃ y z : Fin h,
      (y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ (z = c₁ ∨ z = c₂ ∨ z = c₃) ∧
      markedPos pos p sStart y + uLen ≤ markedPos pos p sStart z := by
    rcases hkey with h12 | h13 | h23
    · rcases not_intervalsOverlap_iff.mp h12 with hle | hle
      · exact ⟨c₁, c₂, Or.inl rfl, Or.inr (Or.inl rfl), by omega⟩
      · exact ⟨c₂, c₁, Or.inr (Or.inl rfl), Or.inl rfl, by omega⟩
    · rcases not_intervalsOverlap_iff.mp h13 with hle | hle
      · exact ⟨c₁, c₃, Or.inl rfl, Or.inr (Or.inr rfl), by omega⟩
      · exact ⟨c₃, c₁, Or.inr (Or.inr rfl), Or.inl rfl, by omega⟩
    · rcases not_intervalsOverlap_iff.mp h23 with hle | hle
      · exact ⟨c₂, c₃, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega⟩
      · exact ⟨c₃, c₂, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by omega⟩
  obtain ⟨y, z, hy, hz, hyz⟩ := hsep
  have hmono01 : markedPos pos p sStart fx0 < markedPos pos p sStart fx1 :=
    hf (show (⟨x, by omega⟩ : Fin h) < ⟨x + 1, by omega⟩ by simp only [Fin.lt_def]; omega)
  have hmono12 : markedPos pos p sStart fx1 < markedPos pos p sStart fx2 :=
    hf (show (⟨x + 1, by omega⟩ : Fin h) < ⟨x + 2, hx⟩ by simp only [Fin.lt_def]; omega)
  have hfx0_le_y : markedPos pos p sStart fx0 ≤ markedPos pos p sStart y := by
    rcases hmem_abc y hy with rfl | rfl | rfl <;> omega
  have hz_le_fx2 : markedPos pos p sStart z ≤ markedPos pos p sStart fx2 := by
    rcases hmem_abc z hz with rfl | rfl | rfl <;> omega
  have hgap_ge_u : uLen ≤ markedPos pos p sStart fx2 - markedPos pos p sStart fx0 := by omega
  -- Lower bound `uLen ≥ pos - p c₃ ≥ h - c₃`.
  have hstep : p c₃.castSucc + (h - c₃.val) ≤ p (Fin.last h) := by
    have := strictMono_nat_add_le hp_mono (a := c₃.castSucc) (b := Fin.last h) (by
      simp only [Fin.val_castSucc, Fin.val_last]; omega)
    simpa only [Fin.val_castSucc, Fin.val_last] using this
  have hpos_lt_e1 : pos < p c₁.castSucc + (M c₁.castSucc).length :=
    (crossing_bounds_of_mem (hM c₁.castSucc) (hp _)).2
  have he1_le_len : p c₁.castSucc + (M c₁.castSucc).length ≤ T.length :=
    mem_occPositions_le_length (hp c₁.castSucc)
  have hu_eq : uLen = p c₁.castSucc + (M c₁.castSucc).length - (p c₃.castSucc + 1) :=
    length_slice he1_le_len
  dsimp only [fx0, fx1, fx2] at hgap_ge_u hc3_max
  omega

/-! ### Summation lemmas and `O(√n)` upper bound -/

/-- Step-2 telescoping identity: for any nondecreasing sequence `a : ℕ → ℕ`,
`∑ x ∈ range m, (a (x + 2) - a x) + a 0 + a 1 = a m + a (m + 1)`. -/
private lemma sum_step_two_telescope (a : ℕ → ℕ) (m : ℕ)
    (hmono : ∀ x < m, a x ≤ a (x + 2)) :
    (∑ x ∈ Finset.range m, (a (x + 2) - a x)) + a 0 + a 1 = a m + a (m + 1) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hih := ih (fun x hx ↦ hmono x (Nat.lt_succ_of_lt hx))
    have hle := hmono m (Nat.lt_succ_self m)
    have hadd : m + 1 + 1 = m + 2 := rfl
    rw [hadd]
    omega

/-- Double the sum of `1 + 2 + ... + m` equals `m * (m + 1)`. -/
private lemma two_mul_sum_fin_succ (m : ℕ) :
    2 * (∑ k : Fin m, (k.val + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

/-- If `g : Fin m → ℕ` takes positive values and attains each value at most 3 times,
then `m * (m + 1) ≤ 6 * ∑ x : Fin m, g x`. -/
private lemma mul_succ_le_six_mul_sum {m : ℕ} (g : Fin m → ℕ)
    (hpos : ∀ x, 1 ≤ g x)
    (hfiber : ∀ v, (Finset.univ.filter (fun x : Fin m ↦ g x = v)).card ≤ 3) :
    m * (m + 1) ≤ 6 * ∑ x : Fin m, g x := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort g
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  have hpt : ∀ k : Fin m, k.val + 1 ≤ 3 * g (σ k) := by
    intro k
    let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k.val)
    have hScard : S.card = k.val + 1 := by
      have hbij : S.card = (Finset.range (k.val + 1)).card := by
        apply Finset.card_bij (fun j _ ↦ j.val)
        · intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]; omega
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro r hr
          simp only [Finset.mem_range] at hr
          refine ⟨⟨r, by omega⟩, ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hmaps : ∀ j ∈ S, g (σ j) ∈ Finset.Icc 1 (g (σ k)) := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Icc]
      exact ⟨hpos (σ j), hmono (show j ≤ k from hj)⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hScard] at hpart
    calc k.val + 1
      _ = ∑ v ∈ Finset.Icc 1 (g (σ k)), (S.filter (fun j ↦ g (σ j) = v)).card := hpart
      _ ≤ ∑ _v ∈ Finset.Icc 1 (g (σ k)), 3 := by
        apply Finset.sum_le_sum
        intro v _
        have hsub : (S.filter (fun j ↦ g (σ j) = v)).card ≤
            (Finset.univ.filter (fun x : Fin m ↦ g x = v)).card := by
          apply Finset.card_le_card_of_injOn (fun j ↦ σ j)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj.2
          · intro j₁ _ j₂ _ heq; exact σ.injective heq
        exact Nat.le_trans hsub (hfiber v)
      _ = 3 * g (σ k) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hkpos := hpos (σ k)
        omega
  have hsum_le : ∑ k : Fin m, (k.val + 1) ≤ 3 * ∑ x : Fin m, g x := by
    calc ∑ k : Fin m, (k.val + 1)
      _ ≤ ∑ k : Fin m, 3 * g (σ k) := Finset.sum_le_sum (fun k _ ↦ hpt k)
      _ = 3 * ∑ k : Fin m, g (σ k) := (Finset.mul_sum _ _ _).symm
      _ = 3 * ∑ x : Fin m, g x := by
        congr 1
        exact Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)
  have h2 := two_mul_sum_fin_succ m
  omega

/-- Each value `q < h` is attained as `max {f(x), f(x+1), f(x+2)}` for at most 3 indices `x`. -/
private lemma card_filter_triple_max_le_three {h : ℕ} (f : Fin h ≃ Fin h) (v : ℕ) :
    (Finset.univ.filter (fun x : Fin (h - 2) ↦
      h - max (f ⟨x.val, by omega⟩).val
        (max (f ⟨x.val + 1, by omega⟩).val (f ⟨x.val + 2, by omega⟩).val) = v)).card ≤ 3 := by
  by_cases hv : 1 ≤ v ∧ v ≤ h
  · set q := h - v
    have hq_lt : q < h := by omega
    let y : ℕ := (f.symm ⟨q, hq_lt⟩).val
    let T3 : Finset ℕ := {y, y - 1, y - 2}
    have hcard_T3 : T3.card ≤ 3 := by
      calc T3.card
        _ ≤ ({y - 1, y - 2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({y - 2} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp only [Finset.card_singleton]
    have hinj : (Finset.univ.filter (fun x : Fin (h - 2) ↦
        h - max (f ⟨x.val, by omega⟩).val
          (max (f ⟨x.val + 1, by omega⟩).val
            (f ⟨x.val + 2, by omega⟩).val) = v)).card ≤ T3.card := by
      apply Finset.card_le_card_of_injOn (fun x : Fin (h - 2) ↦ x.val)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        set a := (f ⟨x.val, by omega⟩).val
        set b := (f ⟨x.val + 1, by omega⟩).val
        set c := (f ⟨x.val + 2, by omega⟩).val
        have ha_lt : a < h := (f ⟨x.val, by omega⟩).isLt
        have hb_lt : b < h := (f ⟨x.val + 1, by omega⟩).isLt
        have hc_lt : c < h := (f ⟨x.val + 2, by omega⟩).isLt
        have hmax_eq : max a (max b c) = q := by omega
        have hcases : a = q ∨ b = q ∨ c = q := by omega
        simp only [T3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with h1 | h2 | h3
        · have heq : (⟨x.val, by omega⟩ : Fin h) = f.symm ⟨q, hq_lt⟩ := by
            apply f.injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext h1
          left
          exact congrArg Fin.val heq
        · have heq : (⟨x.val + 1, by omega⟩ : Fin h) = f.symm ⟨q, hq_lt⟩ := by
            apply f.injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext h2
          right; left
          have hy_eq : x.val + 1 = y := congrArg Fin.val heq
          omega
        · have heq : (⟨x.val + 2, by omega⟩ : Fin h) = f.symm ⟨q, hq_lt⟩ := by
            apply f.injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext h3
          right; right
          have hy_eq : x.val + 2 = y := congrArg Fin.val heq
          omega
      · intro x₁ _ x₂ _ heq; exact Fin.ext heq
    exact Nat.le_trans hinj hcard_T3
  · have hempty : (Finset.univ.filter (fun x : Fin (h - 2) ↦
        h - max (f ⟨x.val, by omega⟩).val
          (max (f ⟨x.val + 1, by omega⟩).val (f ⟨x.val + 2, by omega⟩).val) = v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      have ha_lt : (f ⟨x.val, by omega⟩).val < h := (f ⟨x.val, by omega⟩).isLt
      have hb_lt : (f ⟨x.val + 1, by omega⟩).val < h := (f ⟨x.val + 1, by omega⟩).isLt
      have hc_lt : (f ⟨x.val + 2, by omega⟩).val < h := (f ⟨x.val + 2, by omega⟩).isLt
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le 3

/-- Exact quadratic upper bound: for every string `T` and position `pos`,
`|MUS(T, pos)|² ≤ 15 * |T|`. -/
theorem card_musCrossing_sq_le (T : List α) (pos : ℕ) :
    (musCrossing T pos).ncard ^ 2 ≤ 15 * T.length := by
  classical
  set k := (musCrossing T pos).ncard with hk_def
  by_cases hk4 : k < 4
  · by_cases hk0 : k = 0
    · rw [hk0]; exact Nat.zero_le _
    · have h2k := two_mul_card_musCrossing_sub_one_le T pos (by omega)
      rw [← hk_def] at h2k
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with hk1 | hk2 | hk3
      · rw [hk1] at h2k ⊢; omega
      · rw [hk2] at h2k ⊢; omega
      · rw [hk3] at h2k ⊢; omega
  -- Main case: `k = h + 1 ≥ 4`, so `h ≥ 3`.
  set h := k - 1
  have hh3 : 3 ≤ h := by omega
  have hk_eq : k = h + 1 := by omega
  have h2k := two_mul_card_musCrossing_sub_one_le T pos (by omega)
  rw [← hk_def] at h2k
  -- Step 1: Enumerate `musCrossing T pos` in strictly increasing order of starting positions.
  let S : Finset (List α) := (finite_musCrossing T pos).toFinset
  have hS_card : S.card = h + 1 := by
    rw [← Set.ncard_eq_toFinset_card (musCrossing T pos) (finite_musCrossing T pos), ← hk_def]
    exact hk_eq
  let startFn : List α → ℕ := fun w ↦ if hw : IsMUS T w then uniqueStartPos hw.isUnique else 0
  have hstart_eq : ∀ {w : List α} (hw : IsMUS T w), startFn w = uniqueStartPos hw.isUnique := by
    intro w hw; simp only [startFn, hw, ↓reduceDIte]
  have hstart_inj : Set.InjOn startFn (S : Set (List α)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw₁ hw₂
    have hm1 := isMUS_of_mem_musCrossing hw₁
    have hm2 := isMUS_of_mem_musCrossing hw₂
    rw [hstart_eq hm1, hstart_eq hm2] at heq
    by_contra hne
    exact mus_start_ne hm1 hm2 hne (uniqueStartPos_mem hm1.isUnique)
      (uniqueStartPos_mem hm2.isUnique) heq
  let startSet : Finset ℕ := S.image startFn
  have hstartSet_card : startSet.card = h + 1 := by
    rw [Finset.card_image_of_injOn hstart_inj, hS_card]
  let pEmb : Fin (h + 1) ↪o ℕ := startSet.orderEmbOfFin hstartSet_card
  let p : Fin (h + 1) → ℕ := fun j ↦ pEmb j
  have hp_mono : StrictMono p := pEmb.strictMono
  have hexM : ∀ j : Fin (h + 1), ∃ w ∈ musCrossing T pos, p j ∈ occPositions T w := by
    intro j
    have hmem : p j ∈ startSet := Finset.orderEmbOfFin_mem startSet hstartSet_card j
    rw [Finset.mem_image] at hmem
    obtain ⟨w, hwS, hfw⟩ := hmem
    rw [Set.Finite.mem_toFinset] at hwS
    refine ⟨w, hwS, ?_⟩
    rw [← hfw, hstart_eq (isMUS_of_mem_musCrossing hwS)]
    exact uniqueStartPos_mem (isMUS_of_mem_musCrossing hwS).isUnique
  let M : Fin (h + 1) → List α := fun j ↦ Classical.choose (hexM j)
  have hM : ∀ j, M j ∈ musCrossing T pos := fun j ↦ (Classical.choose_spec (hexM j)).1
  have hp : ∀ j, p j ∈ occPositions T (M j) := fun j ↦ (Classical.choose_spec (hexM j)).2
  -- Step 2: Pick a non-original occurrence `sStart j` of `(M j.castSucc).tail` for each `j`.
  have hexS : ∀ j : Fin h,
      ∃ s' ∈ occPositions T (M j.castSucc).tail, s' ≠ p j.castSucc + 1 := by
    intro j
    have hrep : IsRepeat T (M j.castSucc).tail := (isMUS_of_mem_musCrossing (hM _)).isRepeat_tail
    rw [isRepeat_iff, two_le_occ_iff] at hrep
    obtain ⟨k₁, k₂, hk₁, hk₂, hne⟩ := hrep
    by_cases h1 : k₁ = p j.castSucc + 1
    · exact ⟨k₂, hk₂, by omega⟩
    · exact ⟨k₁, hk₁, h1⟩
  let sStart : Fin h → ℕ := fun j ↦ Classical.choose (hexS j)
  have hsStart : ∀ j : Fin h,
      sStart j ∈ occPositions T (M j.castSucc).tail ∧ sStart j ≠ p j.castSucc + 1 :=
    fun j ↦ Classical.choose_spec (hexS j)
  -- Step 3: Sort the marked positions via `f = Tuple.sort (markedPos pos p sStart)`.
  let mp := markedPos pos p sStart
  let f : Fin h ≃ Fin h := Tuple.sort mp
  have hmp_inj : Function.Injective mp := markedPos_injective hM hp hp_mono hsStart
  have hf_strict : StrictMono (mp ∘ f) :=
    (Tuple.monotone_sort mp).strictMono_of_injective (hmp_inj.comp f.injective)
  -- Step 4: Sum Lemma 2 over `x ∈ Fin (h - 2)` and combine with telescoping + fiber bound.
  let g : Fin (h - 2) → ℕ := fun x ↦
    h - max (f ⟨x.val, by omega⟩).val
      (max (f ⟨x.val + 1, by omega⟩).val (f ⟨x.val + 2, by omega⟩).val)
  have hg_pos : ∀ x : Fin (h - 2), 1 ≤ g x := by
    intro x
    have ha := (f ⟨x.val, by omega⟩).isLt
    have hb := (f ⟨x.val + 1, by omega⟩).isLt
    have hc := (f ⟨x.val + 2, by omega⟩).isLt
    change 1 ≤ h - max _ (max _ _)
    omega
  have hg_le_gap : ∀ x : Fin (h - 2),
      g x ≤ mp (f ⟨x.val + 2, by omega⟩) - mp (f ⟨x.val, by omega⟩) := by
    intro x
    have hlem := lem_ik_interval hM hp hp_mono hsStart hf_strict (x := x.val) (by omega)
    have ha := (f ⟨x.val, by omega⟩).isLt
    have hb := (f ⟨x.val + 1, by omega⟩).isLt
    have hc := (f ⟨x.val + 2, by omega⟩).isLt
    change h - max _ (max _ _) ≤ markedPos pos p sStart _ - markedPos pos p sStart _
    omega
  let a : ℕ → ℕ := fun idx ↦ if hidx : idx < h then mp (f ⟨idx, hidx⟩) else 0
  have ha_eq : ∀ {idx : ℕ} (hidx : idx < h), a idx = mp (f ⟨idx, hidx⟩) := by
    intro idx hidx; simp only [a, hidx, ↓reduceDIte]
  have ha_mono : ∀ x < h - 2, a x ≤ a (x + 2) := by
    intro x hx
    rw [ha_eq (by omega), ha_eq (by omega)]
    exact Nat.le_of_lt (hf_strict (show (⟨x, by omega⟩ : Fin h) < ⟨x + 2, by omega⟩ by
      simp only [Fin.lt_def]; omega))
  have hsum_g_le : ∑ x : Fin (h - 2), g x ≤ ∑ x ∈ Finset.range (h - 2), (a (x + 2) - a x) := by
    rw [Finset.sum_range]
    apply Finset.sum_le_sum
    intro x _
    rw [ha_eq (by omega), ha_eq (by omega)]
    exact hg_le_gap x
  have htelesc := sum_step_two_telescope a (h - 2) ha_mono
  have ha_lt1 : a (h - 2) < T.length := by
    rw [ha_eq (by omega)]
    exact markedPos_lt_length hM hp hp_mono hsStart _
  have ha_lt2 : a (h - 2 + 1) < T.length := by
    rw [ha_eq (by omega)]
    exact markedPos_lt_length hM hp hp_mono hsStart _
  have hsum_lt : ∑ x : Fin (h - 2), g x < 2 * T.length := by omega
  have hlower := mul_succ_le_six_mul_sum g hg_pos (card_filter_triple_max_le_three f)
  have hquad : (h - 2) * (h - 1) < 12 * T.length := by
    have hsucc : h - 2 + 1 = h - 1 := by omega
    rw [hsucc] at hlower
    omega
  -- Combine `(h - 2) * (h - 1) < 12 * n` and `2 * (h + 1) - 1 ≤ n` to get `(h + 1)^2 ≤ 15 * n`.
  rw [hk_eq]
  have hcast : ((h - 2 : ℕ) : ℤ) * ((h - 1 : ℕ) : ℤ) < 12 * (T.length : ℤ) := by
    exact_mod_cast hquad
  have hsub2 : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
  have hsub1 : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
  rw [hsub2, hsub1] at hcast
  have h2k_z : 2 * ((h : ℤ) + 1) - 1 ≤ (T.length : ℤ) := by omega
  have hsq_z : ((h : ℤ) + 1) ^ 2 ≤ 15 * (T.length : ℤ) := by nlinarith
  exact_mod_cast hsq_z

/-- Explicit `O(√n)` upper bound: for every string `T` and position `pos`,
`|MUS(T, pos)| ≤ 4 * √|T|`. -/
theorem card_musCrossing_le_four_sqrt (T : List α) (pos : ℕ) :
    ((musCrossing T pos).ncard : ℝ) ≤ 4 * Real.sqrt (T.length : ℝ) := by
  have hsq : ((musCrossing T pos).ncard : ℝ) ^ 2 ≤ (4 * Real.sqrt (T.length : ℝ)) ^ 2 := by
    have hnat : ((musCrossing T pos).ncard : ℝ) ^ 2 ≤ 15 * (T.length : ℝ) := by
      exact_mod_cast card_musCrossing_sq_le T pos
    have hnn : (0 : ℝ) ≤ (T.length : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, Real.sq_sqrt hnn]
    linarith
  have hnonneg : (0 : ℝ) ≤ 4 * Real.sqrt (T.length : ℝ) := by positivity
  exact le_of_sq_le_sq hsq hnonneg

/-- Asymptotic upper bound (part 1 of Theorem 1, `theo:upper_bound_crossing_MUS`):
`maxMusCrossing α n = O(√n)`. -/
theorem maxMusCrossing_isBigO (α : Type u) :
    (fun n : ℕ ↦ (maxMusCrossing α n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hbound : (maxMusCrossing α n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
    have hnat : maxMusCrossing α n ≤ Nat.floor (4 * Real.sqrt (n : ℝ)) := by
      apply maxMusCrossing_le
      intro T i hlen _
      have hreal : ((musCrossing T i).ncard : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
        simpa only [hlen] using card_musCrossing_le_four_sqrt T i
      exact Nat.le_floor hreal
    exact le_trans (Nat.cast_le.mpr hnat) (Nat.floor_le (by positivity))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hbound

end Papers.arxiv_2508_16092
