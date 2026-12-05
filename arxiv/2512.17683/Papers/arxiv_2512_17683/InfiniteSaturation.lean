module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SequenceSaturation.GreedyCyclic

import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sublists

/-!
# Doubly Infinite Sequence Saturation for Strongly Irreducible Patterns

Formalization of the periodic test sequence $t_r(k)$, doubly infinite block construction $s$, and
Theorem proving existence of a doubly infinite $u$-saturated
sequence over $\{a_1, \dots, a_{r - 1}\} \cup \mathbb{Z}$ for every nonempty strongly
irreducible sequence $u$ in which every letter occurs at least twice, from Shihan Kanungo,
*Upper Bounds for Sequence Saturation* (`arXiv:2512.17683`).

## Main declarations

* `Papers.arxiv_2512_17683.periodicBlockWord`: doubly infinite periodic-block test word $t_r(k)$
  over `Fin (r - 1) ⊕ Unit`.
* `Papers.arxiv_2512_17683.biInfiniteWord`: doubly infinite block word over `Fin (r - 1) ⊕ ℤ`.
* `Papers.arxiv_2512_17683.avoidsSeqBi_periodicBlockWord_one`,
  `Papers.arxiv_2512_17683.exists_containsSeqCopyBi_periodicBlockWord`: base avoidance at $k = 1$
  and eventual containment of $u$ in $t_r(k)$.
* `Papers.arxiv_2512_17683.exists_isSeqSaturatedBi_of_stronglyIrreducible`: doubly infinite
  $u$-saturation theorem.

All declarations in this module compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 4. Doubly Infinite Sequence Saturation and Finite Interior Analogue -/

/-- Auxiliary bound `(z % n).toNat < n` for positive `n`. -/
lemma toNat_emod_lt {n : ℕ} (hn : 0 < n) (z : ℤ) : (z % (n : ℤ)).toNat < n :=
  Int.ofNat_lt.mp <| by
    have hpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hpos))]
    exact Int.emod_lt_of_pos z hpos

/-- The doubly infinite periodic-block test word $t_r(k)$ over `Fin (r - 1) ⊕ Unit`: for `i < 0`
it repeats `(inl 0, ..., inl (r - 2))` bi-infinitely ending at `inl (r - 2)` at `i = -1`, inside
the central window `[0, r * k)` it repeats `(inl 0, ..., inl (r - 2), inr ())` `k` times, and for
`i ≥ r * k` it repeats `(inl 0, ..., inl (r - 2))` starting at `inl 0` at `i = r * k` (degenerating
to `inr ()` when `r ≤ 1`, where `Fin (r - 1)` is empty). -/
def periodicBlockWord (r k : ℕ) (i : ℤ) : Fin (r - 1) ⊕ Unit :=
  if h2 : 2 ≤ r then
    if i < 0 then
      Sum.inl ⟨(i % ((r - 1 : ℕ) : ℤ)).toNat, toNat_emod_lt (by omega) i⟩
    else if i < (r : ℤ) * (k : ℤ) then
      if hlt : (i % (r : ℤ)).toNat < r - 1 then Sum.inl ⟨(i % (r : ℤ)).toNat, hlt⟩ else Sum.inr ()
    else
      Sum.inl ⟨((i - (k : ℤ)) % ((r - 1 : ℕ) : ℤ)).toNat, toNat_emod_lt (by omega) _⟩
  else Sum.inr ()

theorem periodicBlockWord_def (r k : ℕ) :
    periodicBlockWord r k = fun i : ℤ ↦
      if h2 : 2 ≤ r then
        if i < 0 then
          Sum.inl ⟨(i % ((r - 1 : ℕ) : ℤ)).toNat, toNat_emod_lt (by omega) i⟩
        else if i < (r : ℤ) * (k : ℤ) then
          if hlt : (i % (r : ℤ)).toNat < r - 1 then Sum.inl ⟨(i % (r : ℤ)).toNat, hlt⟩
          else Sum.inr ()
        else
          Sum.inl ⟨((i - (k : ℤ)) % ((r - 1 : ℕ) : ℤ)).toNat, toNat_emod_lt (by omega) _⟩
      else Sum.inr () := by
  unfold periodicBlockWord; rfl

@[simp, grind =]
theorem periodicBlockWord_apply (r k : ℕ) (i : ℤ) :
    periodicBlockWord r k i =
      if h2 : 2 ≤ r then
        if i < 0 then
          Sum.inl ⟨(i % ((r - 1 : ℕ) : ℤ)).toNat, toNat_emod_lt (by omega) i⟩
        else if i < (r : ℤ) * (k : ℤ) then
          if hlt : (i % (r : ℤ)).toNat < r - 1 then Sum.inl ⟨(i % (r : ℤ)).toNat, hlt⟩
          else Sum.inr ()
        else
          Sum.inl ⟨((i - (k : ℤ)) % ((r - 1 : ℕ) : ℤ)).toNat, toNat_emod_lt (by omega) _⟩
      else Sum.inr () := by
  unfold periodicBlockWord; rfl

private lemma int_mul_ediv_add_emod (a b : ℤ) : b * (a / b) + a % b = a := by
  rw [Int.emod_def]; ring

private lemma int_emod_mul_emod (z r p : ℤ) : (z % (r * p)) % r = z % r := by
  have h1 := int_mul_ediv_add_emod z (r * p)
  have h2 : z = z % (r * p) + r * (p * (z / (r * p))) := by linarith
  conv_rhs => rw [h2, Int.add_mul_emod_self_left]

private lemma int_dvd_sub_of_emod_eq {a b m : ℤ} (h : a % m = b % m) : m ∣ (b - a) := by
  have ha := int_mul_ediv_add_emod a m
  have hb := int_mul_ediv_add_emod b m
  refine ⟨b / m - a / m, ?_⟩
  calc b - a = (m * (b / m) + b % m) - (m * (a / m) + a % m) := by rw [hb, ha]
    _ = m * (b / m - a / m) := by rw [h]; ring

/-- When `2 ≤ distinctLetterCount u` and every letter of `u` occurs at least twice, the test word
`periodicBlockWord (distinctLetterCount u) 1` avoids `u` because `Sum.inr ()` occurs only once. -/
theorem avoidsSeqBi_periodicBlockWord_one {β : Type*} {u : List β}
    (hr : 2 ≤ distinctLetterCount u)
    (hrep : ∀ x ∈ u, ∃ i j : Fin u.length, i < j ∧ u[i] = x ∧ u[j] = x) :
    AvoidsSeqBi (periodicBlockWord (distinctLetterCount u) 1) u := by
  let r := distinctLetterCount u
  rintro ⟨e, he⟩
  have hinr_eq : ∀ p : ℤ, periodicBlockWord r 1 p = Sum.inr () → p = (r : ℤ) - 1 := by
    intro p hp
    have hr' : 2 ≤ r := hr
    simp only [periodicBlockWord_apply, hr', ↓reduceDIte] at hp
    split_ifs at hp with hneg hwin hlt
    have hmod_eq : p % (r : ℤ) = p :=
      Int.emod_eq_of_lt (by omega) (by simpa using hwin)
    rw [hmod_eq] at hlt; omega
  have hall_inl :
      ∀ i : Fin u.length, ∃ z : Fin (r - 1), periodicBlockWord r 1 (e i) = Sum.inl z := by
    intro i
    rcases hp : periodicBlockWord r 1 (e i) with z | ⟨⟩
    · exact ⟨z, rfl⟩
    · exfalso
      obtain ⟨i₁, i₂, hlt, hi₁, hi₂⟩ := hrep u[i] (List.getElem_mem _)
      have heq_e : e i₁ = e i₂ :=
        (hinr_eq (e i₁) (((he i₁ i).mp hi₁).trans hp)).trans
          (hinr_eq (e i₂) (((he i₂ i).mp hi₂).trans hp)).symm
      exact absurd (e.injective heq_e) (ne_of_lt hlt)
  let v : List (Fin (r - 1)) := List.ofFn fun i : Fin u.length ↦ (hall_inl i).choose
  have hiso : IsSeqIso u v := by
    refine ⟨by simp [v], fun i j ↦ ?_⟩
    simp only [Fin.getElem_fin, List.getElem_ofFn, v]
    have hij := he i j
    change u[i.1] = u[j.1] ↔ periodicBlockWord r 1 (e i) = periodicBlockWord r 1 (e j) at hij
    rw [hij, (hall_inl i).choose_spec, (hall_inl j).choose_spec, Sum.inl.injEq]
  have hcnt : distinctLetterCount v ≤ r - 1 := by
    rw [distinctLetterCount_eq_toFinset_card]
    exact (Finset.card_le_univ _).trans (by simp)
  rw [← hiso.distinctLetterCount_eq] at hcnt
  omega

/-- For `1 ≤ distinctLetterCount u`, `periodicBlockWord (distinctLetterCount u) u.length` contains
a copy of `u` inside its central slice `[0, r * u.length)`. -/
theorem exists_containsSeqCopyBi_periodicBlockWord {β : Type*} {u : List β} (hu : u ≠ []) :
    ∃ K : ℕ, ContainsSeqCopyBi (periodicBlockWord (distinctLetterCount u) K) u := by
  let r := distinctLetterCount u
  have hr_pos : 0 < r := distinctLetterCount_pos_iff.mpr hu
  have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
  refine ⟨u.length, containsSeqCopyBi_of_biSlice (a := 0) (n := r * u.length) ?_⟩
  let f : Fin r → Fin (r - 1) ⊕ Unit := fun x ↦
    if hx : x.1 < r - 1 then Sum.inl ⟨x.1, hx⟩ else Sum.inr ()
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    by_cases hx : x.1 < r - 1 <;> by_cases hy : y.1 < r - 1 <;>
      simp only [hx, hy, ↓reduceDIte] at hxy
    · have hval : (⟨x.1, hx⟩ : Fin (r - 1)).1 = (⟨y.1, hy⟩ : Fin (r - 1)).1 :=
        congrArg Fin.val (Sum.inl.inj hxy)
      exact Fin.ext hval
    · cases hxy
    · cases hxy
    · exact Fin.ext (by have := x.isLt; have := y.isLt; omega)
  have hslice_eq :
      InfiniteWord.biSlice (periodicBlockWord r u.length) 0 (r * u.length) =
        (cyclicWord r (r * u.length)).map f := by
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    have hidx : idx < r * u.length := by simpa using h1
    rw [InfiniteWord.getElem_biSlice, zero_add, List.getElem_map, getElem_cyclicWord]
    dsimp only [f]
    rcases lt_or_ge r 2 with hr1 | hr2
    · have hnot2 : ¬ 2 ≤ r := by omega
      have hnot_lt : ¬ idx % r < r - 1 := by omega
      simp [periodicBlockWord_apply, hnot2, hnot_lt]
    · have hnot_neg : ¬ (idx : ℤ) < 0 := by omega
      have hlt_win : (idx : ℤ) < (r : ℤ) * (u.length : ℤ) := by exact_mod_cast hidx
      have hmod_nat : ((idx : ℤ) % (r : ℤ)).toNat = idx % r := by omega
      simp only [periodicBlockWord_apply, hr2, ↓reduceDIte, hnot_neg, hlt_win, ↓reduceIte,
        hmod_nat]
  rw [hslice_eq, containsSeqCopy_map_of_injOn (fun _ _ _ _ h ↦ hf_inj h)]
  exact containsSeqCopy_cyclicWord_mul_length u

/-- Doubly infinite block sequence over `Fin (r - 1) ⊕ ℤ` concatenating blocks $t[n]$
($n \in \mathbb{Z}$) of $p$ repetitions of $(a_1 \dots a_{r-1} n)$ (or $p$ copies of $n$ when
$r \le 1$). -/
def biInfiniteWord (r p : ℕ) (i : ℤ) : Fin (r - 1) ⊕ ℤ :=
  if 2 ≤ r then
    let blockLen : ℤ := (r : ℤ) * (p : ℤ)
    let n : ℤ := i / blockLen
    let rem : ℤ := i % blockLen
    if hlt : (rem % (r : ℤ)).toNat < r - 1 then
      Sum.inl ⟨(rem % (r : ℤ)).toNat, hlt⟩
    else Sum.inr n
  else Sum.inr (i / (p : ℤ))

@[simp, grind =]
theorem biInfiniteWord_apply (r p : ℕ) (i : ℤ) :
    biInfiniteWord r p i =
      if 2 ≤ r then
        let blockLen : ℤ := (r : ℤ) * (p : ℤ)
        let n : ℤ := i / blockLen
        let rem : ℤ := i % blockLen
        if hlt : (rem % (r : ℤ)).toNat < r - 1 then
          Sum.inl ⟨(rem % (r : ℤ)).toNat, hlt⟩
        else Sum.inr n
      else Sum.inr (i / (p : ℤ)) := by
  unfold biInfiniteWord; rfl

theorem biInfiniteWord_of_two_le {r p : ℕ} (hr : 2 ≤ r) (i : ℤ) :
    biInfiniteWord r p i =
      if hlt : (i % (r : ℤ)).toNat < r - 1 then
        Sum.inl ⟨(i % (r : ℤ)).toNat, hlt⟩
      else Sum.inr (i / ((r : ℤ) * (p : ℤ))) := by
  simp only [biInfiniteWord, hr, ↓reduceIte, int_emod_mul_emod]

private lemma isRSparseBi_biInfiniteWord {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p) :
    IsRSparseBi r (biInfiniteWord r p) := by
  rw [isRSparseBi_iff_forall_lt]
  intro i j hij hdiff heq
  let B : ℤ := (r : ℤ) * (p : ℤ)
  have hB_pos : 0 < B := by positivity
  have hr_zpos : (0 : ℤ) < (r : ℤ) := by omega
  simp only [biInfiniteWord_of_two_le hr] at heq
  by_cases hi_lt : (i % (r : ℤ)).toNat < r - 1 <;>
    by_cases hj_lt : (j % (r : ℤ)).toNat < r - 1 <;>
    simp only [hi_lt, hj_lt, ↓reduceDIte] at heq
  · have hmod_eq : (i % (r : ℤ)).toNat = (j % (r : ℤ)).toNat := congrArg Fin.val (Sum.inl.inj heq)
    have hi_nn := Int.emod_nonneg i (ne_of_gt hr_zpos)
    have hj_nn := Int.emod_nonneg j (ne_of_gt hr_zpos)
    obtain ⟨c, hc⟩ := int_dvd_sub_of_emod_eq (show i % (r : ℤ) = j % (r : ℤ) by omega)
    have hc_pos : 0 < c := by
      by_contra hle; have : (r : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have : (r : ℤ) ≤ j - i := by rw [hc]; nlinarith
    omega
  · cases heq
  · cases heq
  · have hi_nn := Int.emod_nonneg i (ne_of_gt hr_zpos)
    have hj_nn := Int.emod_nonneg j (ne_of_gt hr_zpos)
    have hi_lt' := Int.emod_lt_of_pos i hr_zpos
    have hj_lt' := Int.emod_lt_of_pos j hr_zpos
    obtain ⟨c, hc⟩ := int_dvd_sub_of_emod_eq (show i % (r : ℤ) = j % (r : ℤ) by omega)
    have hc_pos : 0 < c := by
      by_contra hle; have : (r : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have : (r : ℤ) ≤ j - i := by rw [hc]; nlinarith
    omega

/-- Strict order-preserving index map embedding positions in `biInfiniteWord r p` avoiding
`Sum.inr m` (`m ≠ n₀`) into `periodicBlockWord r p`. -/
private def indexToPeriodic (r p : ℕ) (n₀ i : ℤ) : ℤ :=
  let B : ℤ := (r : ℤ) * (p : ℤ)
  let t : ℤ := i - n₀ * B
  if t < 0 then
    ((r : ℤ) - 1) * (t / (r : ℤ)) + t % (r : ℤ)
  else if t < B then
    t
  else
    B + ((r : ℤ) - 1) * ((t - B) / (r : ℤ)) + (t - B) % (r : ℤ)

private lemma indexToPeriodic_strictMono {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p) (n₀ : ℤ)
    {i j : ℤ} (hij : i < j)
    (hi : ∀ m : ℤ, biInfiniteWord r p i = Sum.inr m → m = n₀)
    (hj : ∀ m : ℤ, biInfiniteWord r p j = Sum.inr m → m = n₀) :
    indexToPeriodic r p n₀ i < indexToPeriodic r p n₀ j := by
  let B : ℤ := (r : ℤ) * (p : ℤ)
  have hB_pos : 0 < B := by positivity
  have hr_zpos : (0 : ℤ) < (r : ℤ) := by omega
  let ti := i - n₀ * B
  let tj := j - n₀ * B
  have htij : ti < tj := by dsimp [ti, tj]; omega
  have hmod_out : ∀ z : ℤ,
      (∀ m : ℤ, biInfiniteWord r p z = Sum.inr m → m = n₀) →
      ¬ (0 ≤ z - n₀ * B ∧ z - n₀ * B < B) → (z - n₀ * B) % (r : ℤ) < (r : ℤ) - 1 := by
    intro z hz hout
    have hdiv_z : z / B ≠ n₀ := by
      intro heq
      have h1 := int_mul_ediv_add_emod z B
      have h2 := Int.emod_nonneg z (ne_of_gt hB_pos)
      have h3 := Int.emod_lt_of_pos z hB_pos
      rw [heq] at h1; exact hout ⟨by linarith, by linarith⟩
    have hbz := hz (z / B)
    rw [biInfiniteWord_of_two_le hr] at hbz
    by_cases hlt : (z % (r : ℤ)).toNat < r - 1
    · have h1 : (z - n₀ * B) % (r : ℤ) = z % (r : ℤ) := by
        have : z - n₀ * B = z + (r : ℤ) * (-(n₀ * (p : ℤ))) := by dsimp [B]; ring
        rw [this, Int.add_mul_emod_self_left]
      have hnn := Int.emod_nonneg z (ne_of_gt hr_zpos)
      rw [h1]; omega
    · simp only [hlt, ↓reduceDIte] at hbz
      exact absurd (hbz rfl) hdiv_z
  have hlin_neg : ∀ z : ℤ, z < 0 → z % (r : ℤ) < (r : ℤ) - 1 →
      ((r : ℤ) - 1) * (z / (r : ℤ)) + z % (r : ℤ) < 0 := fun z hz hzm ↦ by
    have hq_neg : z / (r : ℤ) ≤ -1 := by
      have h1 := int_mul_ediv_add_emod z (r : ℤ)
      by_contra hge; have : 0 ≤ z / (r : ℤ) := by omega
      have hnn := Int.emod_nonneg z (ne_of_gt hr_zpos); nlinarith
    nlinarith
  have hlin_pos : ∀ z : ℤ, B ≤ z →
      B + ((r : ℤ) - 1) * ((z - B) / (r : ℤ)) + (z - B) % (r : ℤ) ≥ B :=
    fun z hz ↦ by
      have hq_nn : 0 ≤ (z - B) / (r : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      have hm_nn : 0 ≤ (z - B) % (r : ℤ) := Int.emod_nonneg _ (ne_of_gt hr_zpos)
      nlinarith
  have hstep : ∀ a b : ℤ, a < b → a % (r : ℤ) < (r : ℤ) - 1 → b % (r : ℤ) < (r : ℤ) - 1 →
      ((r : ℤ) - 1) * (a / (r : ℤ)) + a % (r : ℤ) <
        ((r : ℤ) - 1) * (b / (r : ℤ)) + b % (r : ℤ) := fun a b hab ham hbm ↦ by
    have hqa := int_mul_ediv_add_emod a (r : ℤ)
    have hqb := int_mul_ediv_add_emod b (r : ℤ)
    have hma_nn := Int.emod_nonneg a (ne_of_gt hr_zpos)
    have hmb_nn := Int.emod_nonneg b (ne_of_gt hr_zpos)
    by_cases hq_eq : a / (r : ℤ) = b / (r : ℤ)
    · rw [hq_eq] at hqa ⊢; omega
    · have hlt_mul : (r : ℤ) * (a / (r : ℤ)) + a % (r : ℤ) <
          (r : ℤ) * (b / (r : ℤ)) + b % (r : ℤ) := by linarith
      have hq_le : a / (r : ℤ) ≤ b / (r : ℤ) := by
        by_contra hgt
        have hmul := mul_le_mul_of_nonneg_left (show b / (r : ℤ) + 1 ≤ a / (r : ℤ) by omega)
          (le_of_lt hr_zpos)
        linarith only [hlt_mul, hmul, hma_nn, hmb_nn, hbm, hr_zpos]
      have hq_lt : a / (r : ℤ) + 1 ≤ b / (r : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_left hq_lt (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
      linarith only [hmul, hma_nn, hmb_nn, ham, hbm]
  dsimp only [indexToPeriodic]
  change (if ti < 0 then ((r : ℤ) - 1) * (ti / (r : ℤ)) + ti % (r : ℤ)
      else if ti < B then ti
      else B + ((r : ℤ) - 1) * ((ti - B) / (r : ℤ)) + (ti - B) % (r : ℤ)) <
    (if tj < 0 then ((r : ℤ) - 1) * (tj / (r : ℤ)) + tj % (r : ℤ)
      else if tj < B then tj
      else B + ((r : ℤ) - 1) * ((tj - B) / (r : ℤ)) + (tj - B) % (r : ℤ))
  by_cases hi1 : ti < 0 <;> by_cases hi2 : ti < B <;>
    by_cases hj1 : tj < 0 <;> by_cases hj2 : tj < B <;>
    simp only [hi1, hi2, hj1, hj2, ↓reduceIte]
  all_goals try omega
  · exact hstep ti tj htij (hmod_out i hi (by omega)) (hmod_out j hj (by omega))
  · exact lt_of_lt_of_le (hlin_neg ti hi1 (hmod_out i hi (by omega))) (by omega)
  · exact lt_trans (hlin_neg ti hi1 (hmod_out i hi (by omega)))
      (lt_of_lt_of_le hB_pos (hlin_pos tj (by omega)))
  · exact lt_of_lt_of_le hi2 (hlin_pos tj (by omega))
  · have hmi : (ti - B) % (r : ℤ) < (r : ℤ) - 1 := by
      have h1 : ti - B = ti + (r : ℤ) * (-(p : ℤ)) := by dsimp [B]; ring
      rw [h1, Int.add_mul_emod_self_left]; exact hmod_out i hi (by omega)
    have hmj : (tj - B) % (r : ℤ) < (r : ℤ) - 1 := by
      have h1 : tj - B = tj + (r : ℤ) * (-(p : ℤ)) := by dsimp [B]; ring
      rw [h1, Int.add_mul_emod_self_left]; exact hmod_out j hj (by omega)
    have hst := hstep (ti - B) (tj - B) (by omega) hmi hmj
    linarith

private lemma periodicBlockWord_indexToPeriodic {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    (n₀ i : ℤ) (hi : ∀ m : ℤ, biInfiniteWord r p i = Sum.inr m → m = n₀) :
    periodicBlockWord r p (indexToPeriodic r p n₀ i) =
      match biInfiniteWord r p i with
      | Sum.inl z => Sum.inl z
      | Sum.inr _ => Sum.inr () := by
  let B : ℤ := (r : ℤ) * (p : ℤ)
  have hB_pos : 0 < B := by positivity
  have hr_zpos : (0 : ℤ) < (r : ℤ) := by omega
  have hr1_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  let ti := i - n₀ * B
  have hti_rem : ti % (r : ℤ) = i % (r : ℤ) := by
    have : ti = i + (r : ℤ) * (-(n₀ * (p : ℤ))) := by dsimp [ti, B]; ring
    rw [this, Int.add_mul_emod_self_left]
  by_cases hwin : 0 ≤ ti ∧ ti < B
  · have hidx : indexToPeriodic r p n₀ i = ti := by
      dsimp only [indexToPeriodic]
      change (if ti < 0 then _ else if ti < B then ti else _) = ti
      simp only [show ¬ ti < 0 by omega, hwin.2, ↓reduceIte]
    rw [hidx]
    have hnot_neg : ¬ ti < 0 := by omega
    have hlt_B : ti < (r : ℤ) * (p : ℤ) := hwin.2
    simp only [periodicBlockWord_apply, biInfiniteWord_of_two_le hr, hr, ↓reduceDIte, ↓reduceIte,
      hnot_neg, hlt_B, hti_rem]
    split_ifs <;> rfl
  · have hdiv_ne : i / B ≠ n₀ := by
      intro heq
      have h1 := int_mul_ediv_add_emod i B
      have h2 := Int.emod_nonneg i (ne_of_gt hB_pos)
      have h3 := Int.emod_lt_of_pos i hB_pos
      rw [heq] at h1; exact hwin ⟨by dsimp [ti]; linarith, by dsimp [ti]; linarith⟩
    have hlt_r : (i % (r : ℤ)).toNat < r - 1 := by
      by_contra hge
      have hbi : biInfiniteWord r p i = Sum.inr (i / B) := by
        rw [biInfiniteWord_of_two_le hr]; simp only [hge, ↓reduceDIte]; dsimp [B]
      exact hdiv_ne (hi (i / B) hbi)
    have hbi_eq : biInfiniteWord r p i = Sum.inl ⟨(i % (r : ℤ)).toNat, hlt_r⟩ := by
      rw [biInfiniteWord_of_two_le hr]; simp only [hlt_r, ↓reduceDIte]
    rw [hbi_eq]
    have him_lt : i % (r : ℤ) < (r : ℤ) - 1 := by
      have hnn := Int.emod_nonneg i (ne_of_gt hr_zpos); omega
    by_cases hneg : ti < 0
    · have hidx_eq : indexToPeriodic r p n₀ i = ((r : ℤ) - 1) * (ti / (r : ℤ)) + ti % (r : ℤ) := by
        dsimp only [indexToPeriodic]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)
      have hq_neg : ti / (r : ℤ) ≤ -1 := by
        have h1 := int_mul_ediv_add_emod ti (r : ℤ)
        have h2 := Int.emod_nonneg ti (ne_of_gt hr_zpos)
        by_contra hge
        have : 0 ≤ (r : ℤ) * (ti / (r : ℤ)) := mul_nonneg (by omega) (by omega)
        linarith
      have hm_lt : ti % (r : ℤ) < (r : ℤ) - 1 := hti_rem.symm ▸ him_lt
      have hidx_neg : indexToPeriodic r p n₀ i < 0 := by rw [hidx_eq]; nlinarith
      have hidx_mod : indexToPeriodic r p n₀ i % ((r - 1 : ℕ) : ℤ) = i % (r : ℤ) := by
        rw [hr1_cast, hidx_eq, Int.add_comm, Int.add_mul_emod_self_left, hti_rem,
          Int.emod_eq_of_lt (Int.emod_nonneg i (ne_of_gt hr_zpos)) him_lt]
      simp only [periodicBlockWord_apply, hr, ↓reduceDIte, ↓reduceIte, hidx_neg, hidx_mod]
    · have hnot_lt_B : ¬ ti < B := by omega
      have hidx_eq : indexToPeriodic r p n₀ i =
          B + ((r : ℤ) - 1) * ((ti - B) / (r : ℤ)) + (ti - B) % (r : ℤ) := by
        dsimp only [indexToPeriodic]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt_B)]
      have hq_nn : 0 ≤ (ti - B) / (r : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      have hm_nn : 0 ≤ (ti - B) % (r : ℤ) := Int.emod_nonneg _ (ne_of_gt hr_zpos)
      have hidx_ge_B : (r : ℤ) * (p : ℤ) ≤ indexToPeriodic r p n₀ i := by
        rw [hidx_eq]; dsimp [B] at hq_nn hm_nn ⊢; nlinarith
      have hidx_not_neg : ¬ indexToPeriodic r p n₀ i < 0 := by omega
      have hidx_not_lt : ¬ indexToPeriodic r p n₀ i < (r : ℤ) * (p : ℤ) := by omega
      have hidx_mod : (indexToPeriodic r p n₀ i - (p : ℤ)) % ((r - 1 : ℕ) : ℤ) = i % (r : ℤ) := by
        rw [hr1_cast, hidx_eq]
        have hB_eq : B + ((r : ℤ) - 1) * ((ti - B) / (r : ℤ)) + (ti - B) % (r : ℤ) - (p : ℤ) =
            (ti - B) % (r : ℤ) + ((r : ℤ) - 1) * ((p : ℤ) + (ti - B) / (r : ℤ)) := by
          dsimp [B]; ring
        have htiB_rem : (ti - B) % (r : ℤ) = i % (r : ℤ) := by
          have : ti - B = ti + (r : ℤ) * (-(p : ℤ)) := by dsimp [B]; ring
          rw [this, Int.add_mul_emod_self_left, hti_rem]
        rw [hB_eq, Int.add_mul_emod_self_left, htiB_rem,
          Int.emod_eq_of_lt (Int.emod_nonneg i (ne_of_gt hr_zpos)) him_lt]
      simp only [periodicBlockWord_apply, hr, ↓reduceDIte, ↓reduceIte, hidx_not_neg,
        hidx_not_lt, hidx_mod]

/-- If `periodicBlockWord (distinctLetterCount u) p` avoids strongly irreducible `u`, then
`biInfiniteWord (distinctLetterCount u) p` also avoids `u`. -/
theorem avoidsSeqBi_biInfiniteWord {β : Type*} {u : List β}
    (hstr : IsSeqStronglyIrreducible u) {p : ℕ} (hr : 2 ≤ distinctLetterCount u) (hp : 1 ≤ p)
    (hav : AvoidsSeqBi (periodicBlockWord (distinctLetterCount u) p) u) :
    AvoidsSeqBi (biInfiniteWord (distinctLetterCount u) p) u := by
  let r := distinctLetterCount u
  have hr' : 2 ≤ r := hr
  let B : ℤ := (r : ℤ) * (p : ℤ)
  have hB_pos : 0 < B := by positivity
  rintro ⟨e, he⟩
  have hord : ∀ n₁ n₂ : ℤ, n₁ < n₂ → ∀ p₁ q₁ : ℤ,
      biInfiniteWord r p p₁ = Sum.inr n₁ → biInfiniteWord r p q₁ = Sum.inr n₂ → p₁ < q₁ := by
    intro n₁ n₂ hn12 p₁ q₁ hp₁ hq₁
    have hd1 : p₁ / B = n₁ := by
      rw [biInfiniteWord_of_two_le hr'] at hp₁; split_ifs at hp₁; exact Sum.inr.inj hp₁
    have hd2 : q₁ / B = n₂ := by
      rw [biInfiniteWord_of_two_le hr'] at hq₁; split_ifs at hq₁; exact Sum.inr.inj hq₁
    have hp1_lt : p₁ < (n₁ + 1) * B := by
      have h1 := int_mul_ediv_add_emod p₁ B; have h2 := Int.emod_lt_of_pos p₁ hB_pos
      rw [hd1] at h1; nlinarith
    have hq1_ge : n₂ * B ≤ q₁ := by
      have h1 := int_mul_ediv_add_emod q₁ B; have h2 := Int.emod_nonneg q₁ (ne_of_gt hB_pos)
      rw [hd2] at h1; nlinarith
    have hmid : (n₁ + 1) * B ≤ n₂ * B := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hB_pos)
    omega
  have hex_n₀ : ∃ n₀ : ℤ, ∀ (k : Fin u.length) (m : ℤ),
      biInfiniteWord r p (e k) = Sum.inr m → m = n₀ := by
    by_cases hex : ∃ (k : Fin u.length) (m : ℤ), biInfiniteWord r p (e k) = Sum.inr m
    · obtain ⟨k₀, n₀, hkn₀⟩ := hex
      refine ⟨n₀, fun k m hkm ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstr.not_both_mem_of_all_lt_bi (hord m n₀ hlt) he hkm hkn₀
      · exact hstr.not_both_mem_of_all_lt_bi (hord n₀ m hgt) he hkn₀ hkm
    · push Not at hex
      exact ⟨0, fun k m hkm ↦ absurd hkm (hex k m)⟩
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  let f : Fin u.length → ℤ := fun k ↦ indexToPeriodic r p n₀ (e k)
  have hf_strict : StrictMono f := fun k₁ k₂ hk ↦
    indexToPeriodic_strictMono hr hp n₀ (e.strictMono hk) (hn₀ k₁) (hn₀ k₂)
  refine hav ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i j ↦ ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono, f]
  rw [periodicBlockWord_indexToPeriodic hr hp n₀ (e i) (hn₀ i),
    periodicBlockWord_indexToPeriodic hr hp n₀ (e j) (hn₀ j), he i j]
  rcases hbi : biInfiniteWord r p (e i) with zi | mi <;>
    rcases hbj : biInfiniteWord r p (e j) with zj | mj
  · simp
  · simp
  · simp
  · simp [hn₀ i mi hbi, hn₀ j mj hbj]

private lemma containsSeqCopyBi_periodicBlockWord_mono {β : Type*} {u : List β}
    {r k₁ k₂ : ℕ} (hr : 2 ≤ r) (hk : k₁ ≤ k₂)
    (hcont : ContainsSeqCopyBi (periodicBlockWord r k₁) u) :
    ContainsSeqCopyBi (periodicBlockWord r k₂) u := by
  let D : ℤ := (r : ℤ) * ((k₂ - k₁ : ℕ) : ℤ)
  have hD_nn : 0 ≤ D := mul_nonneg (by omega) (by omega)
  let φ : ℤ → ℤ := fun i ↦ if i < (r : ℤ) * (k₁ : ℤ) then i else i + D
  have hφ_strict : StrictMono φ := fun i j hij ↦ by
    dsimp only [φ]; split_ifs with hi hj hj <;> omega
  obtain ⟨e, he⟩ := hcont
  refine ⟨e.trans (OrderEmbedding.ofStrictMono φ hφ_strict), fun i j ↦ ?_⟩
  have hval : ∀ z : ℤ, periodicBlockWord r k₂ (φ z) = periodicBlockWord r k₁ z := by
    intro z
    dsimp only [φ]
    split_ifs with hz
    · by_cases hz0 : z < 0
      · simp only [periodicBlockWord_apply, hr, ↓reduceDIte, ↓reduceIte, hz0]
      · have hlt2 : z < (r : ℤ) * (k₂ : ℤ) :=
          lt_of_lt_of_le hz (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by omega))
        simp only [periodicBlockWord_apply, hr, ↓reduceDIte, ↓reduceIte, hz0, hz, hlt2]
    · have hz_ge : (r : ℤ) * (k₁ : ℤ) ≤ z := by omega
      have hzk1_nn : (0 : ℤ) ≤ (r : ℤ) * (k₁ : ℤ) := by positivity
      have hz0 : ¬ z < 0 := by omega
      have hzd_ge : (r : ℤ) * (k₂ : ℤ) ≤ z + D := by
        have hk_eq : (k₁ : ℤ) + ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) := by omega
        dsimp [D]; nlinarith
      have hzk2_nn : (0 : ℤ) ≤ (r : ℤ) * (k₂ : ℤ) := by positivity
      have hzd0 : ¬ z + D < 0 := by omega
      have hzd_lt : ¬ z + D < (r : ℤ) * (k₂ : ℤ) := by omega
      have hmod_eq : (z + D - (k₂ : ℤ)) % ((r - 1 : ℕ) : ℤ) =
          (z - (k₁ : ℤ)) % ((r - 1 : ℕ) : ℤ) := by
        have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        have hk_eq : (k₁ : ℤ) + ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) := by omega
        rw [hcast]
        have : z + D - (k₂ : ℤ) =
            (z - (k₁ : ℤ)) + ((r : ℤ) - 1) * ((k₂ - k₁ : ℕ) : ℤ) := by
          dsimp [D]; linarith
        rw [this, Int.add_mul_emod_self_left]
      simp only [periodicBlockWord_apply, hr, ↓reduceDIte, ↓reduceIte, hz0, hz, hzd0,
        hzd_lt, hmod_eq]
  simp only [RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, hval]
  exact he i j

/-- Core lifting lemma for inserting `Sum.inr n` at index `i` into `biInfiniteWord r p`:
whenever `insertAtBi (biInfiniteWord r p) i (Sum.inr n)` is `r`-sparse on a window `[a_lo, a_hi)`
containing `[n * B, (n + 1) * B + 1)` and `i + 1`, there exists a strictly monotone map `g : ℤ → ℤ`
pulling back `periodicBlockWord r (p + 1)` into `insertAtBi (biInfiniteWord r p) i (Sum.inr n)`
with explicit linear bounds on `g j` for `j ∈ [-M * (r - 1), r * (p + 1) + M * (r - 1))`. -/
theorem exists_strictMono_insertAtBi_inr {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    (i n a_lo a_hi : ℤ)
    (hlo_n : a_lo ≤ n * ((r : ℤ) * (p : ℤ)))
    (hlo_i : a_lo ≤ i + 1)
    (hhi_n : n * ((r : ℤ) * (p : ℤ)) + ((r : ℤ) * (p : ℤ)) + 1 ≤ a_hi)
    (hhi_i : i + 1 < a_hi)
    (hsp_win : ∀ p₁ q₁ : ℤ, a_lo ≤ p₁ → p₁ < q₁ → q₁ < a_hi → q₁ - p₁ < (r : ℤ) →
      insertAtBi (biInfiniteWord r p) i (Sum.inr n) p₁ ≠
        insertAtBi (biInfiniteWord r p) i (Sum.inr n) q₁) :
    ∃ g : ℤ → ℤ, StrictMono g ∧
      (∀ j : ℤ, insertAtBi (biInfiniteWord r p) i (Sum.inr n) (g j) =
        match periodicBlockWord r (p + 1) j with
        | Sum.inl z => Sum.inl z
        | Sum.inr () => Sum.inr n) ∧
      (∀ M : ℕ, ∀ j : ℤ,
        -((M * (r - 1) : ℕ) : ℤ) ≤ j → j < ((r * (p + 1) + M * (r - 1) : ℕ) : ℤ) →
          min (n * ((r : ℤ) * (p : ℤ))) (i + 1) - ((M + 2 : ℕ) : ℤ) * (r : ℤ) ≤ g j ∧
          g j < max (n * ((r : ℤ) * (p : ℤ)) + ((r : ℤ) * (p : ℤ))) (i + 1) +
            ((M + 2 : ℕ) : ℤ) * (r : ℤ)) := by
  let w := biInfiniteWord r p
  let w' := insertAtBi w i (Sum.inr n)
  let B : ℤ := (r : ℤ) * (p : ℤ)
  have hB_pos : 0 < B := by positivity
  have hr_zpos : (0 : ℤ) < (r : ℤ) := by omega
  have hr1_zpos : (0 : ℤ) < (r : ℤ) - 1 := by omega
  have hw_inl : ∀ (z : ℤ) (hlt : (z % (r : ℤ)).toNat < r - 1),
      w z = Sum.inl ⟨(z % (r : ℤ)).toNat, hlt⟩ := fun z hlt ↦ by
    dsimp only [w]; rw [biInfiniteWord_of_two_le hr]; simp only [hlt, ↓reduceDIte]
  let x : ℕ → ℤ := fun t ↦ n * B + (t : ℤ) * (r : ℤ) + ((r : ℤ) - 1)
  have hx_inr : ∀ t : ℕ, t < p → w (x t) = Sum.inr n := fun t ht ↦ by
    have hrem_x : x t % B = (t : ℤ) * (r : ℤ) + ((r : ℤ) - 1) := by
      have h1 : x t = ((t : ℤ) * (r : ℤ) + ((r : ℤ) - 1)) + B * n := by dsimp [x]; ring
      have hnn : 0 ≤ (t : ℤ) * (r : ℤ) + ((r : ℤ) - 1) := by nlinarith
      rw [h1, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hnn (by dsimp [B]; nlinarith)
    have hdiv_x : x t / B = n := by
      have h1 := int_mul_ediv_add_emod (x t) B
      rw [hrem_x] at h1
      exact Int.eq_of_mul_eq_mul_left (ne_of_gt hB_pos) (by dsimp [x] at h1; linarith)
    have hmod_x : x t % (r : ℤ) = (r : ℤ) - 1 := by
      have : x t = ((r : ℤ) - 1) + (r : ℤ) * (n * (p : ℤ) + (t : ℤ)) := by dsimp [x, B]; ring
      rw [this, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hge_x : ¬ (x t % (r : ℤ)).toNat < r - 1 := by rw [hmod_x]; omega
    dsimp only [w]; rw [biInfiniteWord_of_two_le hr]
    simp only [hge_x, ↓reduceDIte]; rw [hdiv_x]
  let s₀ : ℕ := (Finset.filter (fun t : Fin p ↦ x t.1 ≤ i) Finset.univ).card
  have hs₀_le : s₀ ≤ p := (Finset.card_filter_le _ _).trans (by simp)
  have hx_strict : StrictMono x := fun a b hab ↦ by
    dsimp [x]; have : (a : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hab
    nlinarith
  have hs₀_iff : ∀ t : Fin p, x t.1 ≤ i ↔ t.1 < s₀ := by
    intro t
    have hsub_iff : (Finset.filter (fun u : Fin p ↦ x u.1 ≤ i) Finset.univ) =
        Finset.filter (fun u : Fin p ↦ u.1 < s₀) Finset.univ := by
      have hcard_eq : (Finset.filter (fun u : Fin p ↦ u.1 < s₀) Finset.univ).card = s₀ := by
        have hbij : Finset.filter (fun u : Fin p ↦ u.1 < s₀) Finset.univ =
            (Finset.range s₀).attachFin
              (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hs₀_le) := by
          ext u; simp
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      have hsub : Finset.filter (fun u : Fin p ↦ u.1 < s₀) Finset.univ ⊆
          Finset.filter (fun u : Fin p ↦ x u.1 ≤ i) Finset.univ := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ u, ?_⟩
        by_contra hgt
        have hsub2 : Finset.filter (fun v : Fin p ↦ x v.1 ≤ i) Finset.univ ⊆
            Finset.filter (fun v : Fin p ↦ v.1 < u.1) Finset.univ := by
          intro v hv; rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ v, ?_⟩
          by_contra hge
          have := hx_strict.monotone (Nat.le_of_not_lt hge)
          omega
        have hc1 := Finset.card_le_card hsub2
        have hc2 : (Finset.filter (fun v : Fin p ↦ v.1 < u.1) Finset.univ).card = u.1 := by
          have hbij2 : Finset.filter (fun v : Fin p ↦ v.1 < u.1) Finset.univ =
              (Finset.range u.1).attachFin
                (fun m hm ↦ lt_trans (Finset.mem_range.mp hm) u.isLt) := by
            ext v; simp
          rw [hbij2, Finset.card_attachFin, Finset.card_range]
        dsimp [s₀] at hu; omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    simpa using Finset.ext_iff.mp hsub_iff t
  let y : ℕ → ℤ := fun u ↦
    if u < s₀ then x u else if u = s₀ then i + 1 else x (u - 1) + 1
  have hy_inr : ∀ u : ℕ, u ≤ p → w' (y u) = Sum.inr n := fun u hu ↦ by
    dsimp only [y, w']
    split_ifs with h1 h2
    · have hle : x u ≤ i := (hs₀_iff ⟨u, lt_of_lt_of_le h1 hs₀_le⟩).mpr h1
      simp [insertAtBi_apply, hle, hx_inr u (lt_of_lt_of_le h1 hs₀_le)]
    · simp [insertAtBi_apply]
    · have hgt : ¬ x (u - 1) ≤ i := by
        rw [hs₀_iff ⟨u - 1, by omega⟩]; simp; omega
      simp [insertAtBi_apply, show ¬ x (u - 1) + 1 ≤ i by omega,
        show x (u - 1) + 1 ≠ i + 1 by omega, hx_inr (u - 1) (by omega)]
  have hy_strict : ∀ u₁ u₂ : ℕ, u₁ < u₂ → u₂ ≤ p → y u₁ < y u₂ := by
    intro u₁ u₂ hu12 hu2p
    dsimp only [y]
    split_ifs with h1 h2 h3 h4 h3 h4
    · exact hx_strict hu12
    · have := (hs₀_iff ⟨u₁, lt_of_lt_of_le h1 hs₀_le⟩).mpr h1; simp at this; omega
    · rcases eq_or_lt_of_le (show u₁ ≤ u₂ - 1 by omega) with heq | hlt
      · have hle : x u₁ ≤ i := (hs₀_iff ⟨u₁, lt_of_lt_of_le h1 hs₀_le⟩).mpr h1
        rw [← heq]; omega
      · have := hx_strict hlt; omega
    · omega
    · omega
    · have h_iff := hs₀_iff ⟨u₂ - 1, by omega⟩; simp only at h_iff
      have hnot : ¬ x (u₂ - 1) ≤ i := fun h ↦ by have := h_iff.mp h; omega
      omega
    · omega
    · omega
    · have := hx_strict (show u₁ - 1 < u₂ - 1 by omega); omega
  have hy_bounds : ∀ u : ℕ, u ≤ p → a_lo ≤ y u ∧ y u < a_hi := by
    intro u hup
    dsimp only [y]
    split_ifs with h1 h2
    · have hx0 : n * ((r : ℤ) * (p : ℤ)) ≤ x u := by dsimp [x, B]; nlinarith
      have hxp : x u < n * ((r : ℤ) * (p : ℤ)) + ((r : ℤ) * (p : ℤ)) := by
        dsimp [x, B]; have : (u : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast (lt_of_lt_of_le h1 hs₀_le)
        nlinarith
      omega
    · omega
    · have hx0 : n * ((r : ℤ) * (p : ℤ)) ≤ x (u - 1) := by dsimp [x, B]; nlinarith
      have hxp : x (u - 1) < n * ((r : ℤ) * (p : ℤ)) + ((r : ℤ) * (p : ℤ)) := by
        dsimp [x, B]; have : ((u - 1 : ℕ) : ℤ) + 1 ≤ (p : ℤ) := by omega
        nlinarith
      omega
  have hy_gap : ∀ u : ℕ, u < p → y u + (r : ℤ) ≤ y (u + 1) := by
    intro u hup
    by_contra hlt
    have hb1 := hy_bounds u (le_of_lt hup)
    have hb2 := hy_bounds (u + 1) (Nat.succ_le_of_lt hup)
    exact hsp_win (y u) (y (u + 1)) hb1.1
      (hy_strict u (u + 1) (Nat.lt_succ_self u) (Nat.succ_le_of_lt hup)) hb2.2 (by omega)
      ((hy_inr u (le_of_lt hup)).trans (hy_inr (u + 1) (Nat.succ_le_of_lt hup)).symm)
  let zMid : ℕ → ℤ → ℤ := fun u m ↦
    if u < s₀ then x u + 1 + m else x u - ((r : ℤ) - 1) + m + 1
  have hzMid_bounds : ∀ u : ℕ, u < p → ∀ m : ℤ, 0 ≤ m → m < (r : ℤ) - 1 →
      y u < zMid u m ∧ zMid u m < y (u + 1) := by
    intro u hup m hm0 hm_lt
    have hgap := hy_gap u hup
    dsimp only [zMid]
    split_ifs with hus
    · have hyu : y u = x u := by simp [y, hus]
      omega
    · have hyu1 : y (u + 1) = x u + 1 := by
        simp [y, show ¬ u + 1 < s₀ by omega, show u + 1 ≠ s₀ by omega]
      omega
  have hzMid_val : ∀ u : ℕ, u < p → ∀ (m : ℤ) (hm0 : 0 ≤ m) (hm_lt : m < (r : ℤ) - 1),
      w' (zMid u m) = Sum.inl ⟨m.toNat, Int.ofNat_lt.mp <| by
        rw [Int.toNat_of_nonneg hm0, Nat.cast_sub (by omega), Nat.cast_one]; exact hm_lt⟩ := by
    intro u hup m hm0 hm_lt
    have hm_nat : m.toNat < r - 1 := Int.ofNat_lt.mp <| by
      rw [Int.toNat_of_nonneg hm0, Nat.cast_sub (by omega), Nat.cast_one]; exact hm_lt
    have hys : y s₀ = i + 1 := by simp [y]
    have hgap := hy_gap u hup
    dsimp only [zMid]
    split_ifs with hus
    · have hyu : y u = x u := by simp [y, hus]
      have hle_i : x u + 1 + m ≤ i := by
        have hy_le : y (u + 1) ≤ y s₀ := by
          rcases eq_or_lt_of_le (show u + 1 ≤ s₀ by omega) with heq | hlt
          · rw [heq]
          · exact le_of_lt (hy_strict (u + 1) s₀ hlt hs₀_le)
        linarith only [hy_le, hys, hgap, hyu, hm_lt]
      have hmod_z : (x u + 1 + m) % (r : ℤ) = m := by
        have : x u + 1 + m = m + (r : ℤ) * (n * (p : ℤ) + (u : ℤ) + 1) := by dsimp [x]; ring
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hm0 (by omega)]
      simp only [w', insertAtBi_apply, hle_i, ↓reduceIte]
      rw [hw_inl _ (by rw [hmod_z]; exact hm_nat)]
      congr 1; ext; simp [hmod_z]
    · have hyu1 : y (u + 1) = x u + 1 := by
        simp [y, show ¬ u + 1 < s₀ by omega, show u + 1 ≠ s₀ by omega]
      have hgt_i : i < x u - ((r : ℤ) - 1) + m := by
        have hys_le : y s₀ ≤ y u := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hus) with heq | hlt
          · rw [← heq]
          · exact le_of_lt (hy_strict s₀ u hlt (le_of_lt hup))
        linarith only [hys_le, hys, hgap, hyu1, hm0]
      have hmod_z : (x u - ((r : ℤ) - 1) + m) % (r : ℤ) = m := by
        have : x u - ((r : ℤ) - 1) + m = m + (r : ℤ) * (n * (p : ℤ) + (u : ℤ)) := by
          dsimp [x]; ring
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hm0 (by omega)]
      simp only [w', insertAtBi_apply, show ¬ x u - ((r : ℤ) - 1) + m + 1 ≤ i by omega,
        show x u - ((r : ℤ) - 1) + m + 1 ≠ i + 1 by omega, ↓reduceIte, add_sub_cancel_right]
      rw [hw_inl _ (by rw [hmod_z]; exact hm_nat)]
      congr 1; ext; simp [hmod_z]
  let q_left : ℤ := y 0 / (r : ℤ) - 1
  have hq_left_lt : (q_left + 1) * (r : ℤ) ≤ y 0 := by
    have h1 := int_mul_ediv_add_emod (y 0) (r : ℤ)
    have h2 := Int.emod_nonneg (y 0) (ne_of_gt hr_zpos)
    dsimp [q_left]; nlinarith
  let q_right : ℤ := y p / (r : ℤ) + 1
  have hq_right_gt : y p < q_right * (r : ℤ) := by
    have h1 := int_mul_ediv_add_emod (y p) (r : ℤ)
    have h2 := Int.emod_lt_of_pos (y p) hr_zpos
    dsimp [q_right]; nlinarith
  let B_p1 : ℤ := (r : ℤ) * ((p + 1 : ℕ) : ℤ)
  let h_aff : ℤ → ℤ → ℤ := fun q₀ z ↦
    (q₀ + z / ((r : ℤ) - 1)) * (r : ℤ) + z % ((r : ℤ) - 1)
  have h_aff_strict : ∀ q₀ : ℤ, StrictMono (h_aff q₀) := fun q₀ j₁ j₂ hj12 ↦ by
    dsimp only [h_aff]
    have hq1 := int_mul_ediv_add_emod j₁ ((r : ℤ) - 1)
    have hq2 := int_mul_ediv_add_emod j₂ ((r : ℤ) - 1)
    have hm1_nn := Int.emod_nonneg j₁ (ne_of_gt hr1_zpos)
    have hm2_nn := Int.emod_nonneg j₂ (ne_of_gt hr1_zpos)
    have hm1_lt := Int.emod_lt_of_pos j₁ hr1_zpos
    have hm2_lt := Int.emod_lt_of_pos j₂ hr1_zpos
    by_cases hq_eq : j₁ / ((r : ℤ) - 1) = j₂ / ((r : ℤ) - 1)
    · rw [hq_eq] at hq1 ⊢; omega
    · have hq_le : j₁ / ((r : ℤ) - 1) ≤ j₂ / ((r : ℤ) - 1) := by
        by_contra hgt
        have hmul := mul_le_mul_of_nonneg_left
          (show j₂ / ((r : ℤ) - 1) + 1 ≤ j₁ / ((r : ℤ) - 1) by omega) (le_of_lt hr1_zpos)
        linarith only [hj12, hq1, hq2, hm1_nn, hm2_lt, hmul]
      have hq_lt : j₁ / ((r : ℤ) - 1) + 1 ≤ j₂ / ((r : ℤ) - 1) := by omega
      have hmul := mul_le_mul_of_nonneg_right hq_lt (le_of_lt hr_zpos)
      linarith only [hmul, hm1_lt, hm2_nn, hr_zpos]
  let g : ℤ → ℤ := fun j ↦
    if j < 0 then h_aff q_left j
    else if j < B_p1 then
      let blk := (j / (r : ℤ)).toNat
      let off := j % (r : ℤ)
      if blk = 0 then if off < (r : ℤ) - 1 then q_left * (r : ℤ) + off else y 0
      else if off < (r : ℤ) - 1 then zMid (blk - 1) off else y blk
    else h_aff q_right (j - B_p1) + 1
  have hys_le_i1 : y 0 ≤ i + 1 := by
    rcases Nat.eq_zero_or_pos s₀ with hs0 | hs0
    · simp [y, hs0]
    · have hlt := hy_strict 0 s₀ hs0 hs₀_le
      have hys : y s₀ = i + 1 := by simp [y]
      omega
  have hi1_le_yp : i + 1 ≤ y p := by
    rcases eq_or_lt_of_le hs₀_le with hsp_eq | hsp_lt
    · simp [y, hsp_eq]
    · have hlt := hy_strict s₀ p hsp_lt le_rfl
      have hys : y s₀ = i + 1 := by simp [y]
      omega
  have hg_val : ∀ j : ℤ, w' (g j) =
      match periodicBlockWord r (p + 1) j with
      | Sum.inl z => Sum.inl z
      | Sum.inr () => Sum.inr n := by
    intro j; dsimp only [g]
    by_cases hj_neg : j < 0
    · simp only [hj_neg, ↓reduceIte, h_aff]
      have hq_neg : j / ((r : ℤ) - 1) ≤ -1 := by
        have h1 := int_mul_ediv_add_emod j ((r : ℤ) - 1)
        by_contra hge; have : 0 ≤ j / ((r : ℤ) - 1) := by omega
        have hnn := Int.emod_nonneg j (ne_of_gt hr1_zpos); nlinarith
      have hm_nn : 0 ≤ j % ((r : ℤ) - 1) := Int.emod_nonneg j (ne_of_gt hr1_zpos)
      have hm_lt : j % ((r : ℤ) - 1) < (r : ℤ) - 1 := Int.emod_lt_of_pos j hr1_zpos
      have hpos_le : (q_left + j / ((r : ℤ) - 1)) * (r : ℤ) + j % ((r : ℤ) - 1) ≤ i := by
        have : (q_left + j / ((r : ℤ) - 1)) * (r : ℤ) + j % ((r : ℤ) - 1) <
            (q_left + 1) * (r : ℤ) := by nlinarith
        omega
      have hmod_g : ((q_left + j / ((r : ℤ) - 1)) * (r : ℤ) + j % ((r : ℤ) - 1)) % (r : ℤ) =
          j % ((r : ℤ) - 1) := by
        rw [Int.add_comm _ (j % ((r : ℤ) - 1)), Int.mul_comm _ (r : ℤ), Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt hm_nn (by omega)]
      have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      simp only [w', insertAtBi_apply, hj_neg, hpos_le, ↓reduceIte, periodicBlockWord_apply, hr,
        ↓reduceDIte, hcast]
      rw [hw_inl _ (by rw [hmod_g, ← hcast]; exact toNat_emod_lt (by omega) j)]
      congr 1; ext; simp [hmod_g]
    · simp only [hj_neg, ↓reduceIte]
      by_cases hj_win : j < B_p1
      · simp only [hj_win, ↓reduceIte]
        let blk := (j / (r : ℤ)).toNat
        let off := j % (r : ℤ)
        have hoff_nn : 0 ≤ off := Int.emod_nonneg j (ne_of_gt hr_zpos)
        have hoff_lt : off < (r : ℤ) := Int.emod_lt_of_pos j hr_zpos
        have hq_nn : 0 ≤ j / (r : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hblk_lt : blk < p + 1 := by
          have h1 := int_mul_ediv_add_emod j (r : ℤ)
          by_contra hge
          have hq_ge : ((p + 1 : ℕ) : ℤ) ≤ j / (r : ℤ) := by
            have := Nat.cast_le (α := ℤ).mpr (Nat.le_of_not_lt hge)
            rwa [Int.toNat_of_nonneg hq_nn] at this
          have hmul := mul_le_mul_of_nonneg_left hq_ge (le_of_lt hr_zpos)
          have hj_lt : j < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := hj_win
          linarith only [h1, hoff_nn, hmul, hj_lt]
        have hwin_lt : j < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := hj_win
        simp only [periodicBlockWord_apply, hr, ↓reduceDIte, ↓reduceIte, hj_neg, hwin_lt]
        have hoff_cond : (off.toNat < r - 1) ↔ (off < (r : ℤ) - 1) := by
          rw [← Int.ofNat_lt, Int.toNat_of_nonneg hoff_nn, Nat.cast_sub (by omega), Nat.cast_one]
        by_cases hblk0 : blk = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hblk0 h)]
          by_cases hoff_r1 : off < (r : ℤ) - 1
          · have hoff_nat : (j % (r : ℤ)).toNat < r - 1 := hoff_cond.mpr hoff_r1
            have hoff_r1' : j % (r : ℤ) < (r : ℤ) - 1 := hoff_r1
            simp only [hoff_r1', hoff_nat, ↓reduceIte, ↓reduceDIte]
            have hle_i : q_left * (r : ℤ) + j % (r : ℤ) ≤ i := by
              have : q_left * (r : ℤ) + off < (q_left + 1) * (r : ℤ) := by nlinarith
              change q_left * (r : ℤ) + off ≤ i; omega
            have hmod_g : (q_left * (r : ℤ) + j % (r : ℤ)) % (r : ℤ) = j % (r : ℤ) := by
              change (q_left * (r : ℤ) + off) % (r : ℤ) = off
              rw [Int.add_comm _ off, Int.mul_comm _ (r : ℤ), Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt hoff_nn hoff_lt]
            simp only [w', insertAtBi_apply, hle_i, ↓reduceIte]
            rw [hw_inl _ (by rw [hmod_g]; exact hoff_nat)]; congr 1; ext; simp [hmod_g]
          · have hoff_nat : ¬ (j % (r : ℤ)).toNat < r - 1 := fun h ↦ hoff_r1 (hoff_cond.mp h)
            have hoff_r1' : ¬ j % (r : ℤ) < (r : ℤ) - 1 := hoff_r1
            simp only [hoff_r1', hoff_nat, ↓reduceIte, ↓reduceDIte]
            exact hy_inr 0 (Nat.zero_le p)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hblk0)]
          by_cases hoff_r1 : off < (r : ℤ) - 1
          · have hoff_nat : (j % (r : ℤ)).toNat < r - 1 := hoff_cond.mpr hoff_r1
            have hoff_r1' : j % (r : ℤ) < (r : ℤ) - 1 := hoff_r1
            simp only [hoff_r1', hoff_nat, ↓reduceIte, ↓reduceDIte]
            exact hzMid_val (blk - 1) (by omega) off hoff_nn hoff_r1
          · have hoff_nat : ¬ (j % (r : ℤ)).toNat < r - 1 := fun h ↦ hoff_r1 (hoff_cond.mp h)
            have hoff_r1' : ¬ j % (r : ℤ) < (r : ℤ) - 1 := hoff_r1
            simp only [hoff_r1', hoff_nat, ↓reduceIte, ↓reduceDIte]
            exact hy_inr blk (by omega)
      · simp only [hj_win, ↓reduceIte, h_aff]
        have hq_nn : 0 ≤ (j - B_p1) / ((r : ℤ) - 1) := Int.ediv_nonneg (by omega) (by omega)
        have hm_nn : 0 ≤ (j - B_p1) % ((r : ℤ) - 1) := Int.emod_nonneg _ (ne_of_gt hr1_zpos)
        have hm_lt : (j - B_p1) % ((r : ℤ) - 1) < (r : ℤ) - 1 :=
          Int.emod_lt_of_pos _ hr1_zpos
        have hgt_i1 : i + 1 <
            (q_right + (j - B_p1) / ((r : ℤ) - 1)) * (r : ℤ) +
              (j - B_p1) % ((r : ℤ) - 1) + 1 := by
          have : y p < (q_right + (j - B_p1) / ((r : ℤ) - 1)) * (r : ℤ) +
              (j - B_p1) % ((r : ℤ) - 1) + 1 := by nlinarith
          omega
        have hmod_g : ((q_right + (j - B_p1) / ((r : ℤ) - 1)) * (r : ℤ) +
            (j - B_p1) % ((r : ℤ) - 1)) % (r : ℤ) =
            (j - B_p1) % ((r : ℤ) - 1) := by
          rw [Int.add_comm _ ((j - B_p1) % ((r : ℤ) - 1)),
            Int.mul_comm _ (r : ℤ), Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt hm_nn (by omega)]
        have hmod_B_p1 : (j - B_p1) % ((r : ℤ) - 1) = (j - ((p + 1 : ℕ) : ℤ)) % ((r : ℤ) - 1) := by
          have : j - B_p1 = (j - ((p + 1 : ℕ) : ℤ)) + ((r : ℤ) - 1) * (-((p + 1 : ℕ) : ℤ)) := by
            dsimp [B_p1]; ring
          rw [this, Int.add_mul_emod_self_left]
        have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        have hnot_win : ¬ j < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := hj_win
        have hnot_le_i : ¬ (q_right + (j - B_p1) / ((r : ℤ) - 1)) * (r : ℤ) +
            (j - B_p1) % ((r : ℤ) - 1) + 1 ≤ i := by omega
        have hne_i1 : (q_right + (j - B_p1) / ((r : ℤ) - 1)) * (r : ℤ) +
            (j - B_p1) % ((r : ℤ) - 1) + 1 ≠ i + 1 := by omega
        simp only [w', insertAtBi_apply, hnot_le_i, hne_i1, ↓reduceIte,
          periodicBlockWord_apply, hr, ↓reduceDIte, hj_neg, hnot_win, hcast, add_sub_cancel_right]
        rw [hw_inl _ (by rw [hmod_g, hmod_B_p1, ← hcast]; exact toNat_emod_lt (by omega) _)]
        congr 1; ext; dsimp only; rw [hmod_g, hmod_B_p1]
  have hseg_neg : ∀ j : ℤ, j < 0 → g j < q_left * (r : ℤ) := fun j hj ↦ by
    dsimp only [g, h_aff]; simp only [hj, ↓reduceIte]
    have hq_neg : j / ((r : ℤ) - 1) ≤ -1 := by
      have h1 := int_mul_ediv_add_emod j ((r : ℤ) - 1)
      by_contra hge; have : 0 ≤ j / ((r : ℤ) - 1) := by omega
      have hnn := Int.emod_nonneg j (ne_of_gt hr1_zpos); nlinarith
    have hm_lt : j % ((r : ℤ) - 1) < (r : ℤ) - 1 := Int.emod_lt_of_pos j hr1_zpos
    nlinarith
  have hseg_win_bounds : ∀ j : ℤ, 0 ≤ j → j < B_p1 →
      q_left * (r : ℤ) ≤ g j ∧ g j ≤ y p := fun j hj0 hjB ↦ by
    dsimp only [g]; simp only [show ¬ j < 0 by omega, hjB, ↓reduceIte]
    let blk := (j / (r : ℤ)).toNat
    let off := j % (r : ℤ)
    have hoff_nn : 0 ≤ off := Int.emod_nonneg j (ne_of_gt hr_zpos)
    have hq_nn : 0 ≤ j / (r : ℤ) := Int.ediv_nonneg hj0 (by omega)
    have hblk_le : blk ≤ p := by
      have h1 := int_mul_ediv_add_emod j (r : ℤ)
      by_contra hgt
      have hq_ge : ((p + 1 : ℕ) : ℤ) ≤ j / (r : ℤ) := by
        have := Nat.cast_le (α := ℤ).mpr (show p + 1 ≤ blk by omega)
        rwa [Int.toNat_of_nonneg hq_nn] at this
      have hmul : (r : ℤ) * ((p + 1 : ℕ) : ℤ) ≤ (r : ℤ) * (j / (r : ℤ)) :=
        mul_le_mul_of_nonneg_left hq_ge (le_of_lt hr_zpos)
      have hjB' : j < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := hjB
      linarith only [h1, hoff_nn, hjB', hmul]
    have hy0_yp : y 0 ≤ y p := (hy_strict 0 p (by omega) le_rfl).le
    by_cases hblk0 : blk = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hblk0 h)]
      split_ifs with hoff_r1
      · exact ⟨by omega, by linarith only [hq_left_lt, hoff_r1, hy0_yp]⟩
      · exact ⟨by linarith only [hq_left_lt, hr_zpos], hy0_yp⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hblk0)]
      have hql_le : q_left * (r : ℤ) ≤ y 0 := by
        have hadd : q_left * (r : ℤ) + (r : ℤ) = (q_left + 1) * (r : ℤ) := by ring
        linarith only [hq_left_lt, hr_zpos, hadd]
      have hy_le : y blk ≤ y p := by
        rcases eq_or_lt_of_le hblk_le with heq | hlt
        · rw [heq]
        · exact (hy_strict blk p hlt le_rfl).le
      split_ifs with hoff_r1
      · have hb := hzMid_bounds (blk - 1) (by omega) off hoff_nn hoff_r1
        have hy_ge : y 0 ≤ y (blk - 1) := by
          rcases Nat.eq_zero_or_pos (blk - 1) with hz | hp0
          · rw [hz]
          · exact (hy_strict 0 (blk - 1) hp0 (by omega)).le
        have hsub1 : blk - 1 + 1 = blk := by omega
        rw [hsub1] at hb
        change q_left * (r : ℤ) ≤ zMid (blk - 1) off ∧ zMid (blk - 1) off ≤ y p
        exact ⟨by linarith only [hql_le, hy_ge, hb.1], by linarith only [hb.2, hy_le]⟩
      · have hy_ge : y 0 ≤ y blk := (hy_strict 0 blk (by omega) hblk_le).le
        change q_left * (r : ℤ) ≤ y blk ∧ y blk ≤ y p
        exact ⟨by linarith only [hql_le, hy_ge], hy_le⟩
  have hseg_pos : ∀ j : ℤ, B_p1 ≤ j → y p < g j := fun j hjB ↦ by
    have hnot_lt : ¬ j < B_p1 := not_lt_of_ge hjB
    have hBp1_nn : 0 ≤ B_p1 := by dsimp [B_p1]; positivity
    have hnot_neg : ¬ j < 0 := by omega
    dsimp only [g, h_aff]; simp only [hnot_neg, hnot_lt, ↓reduceIte]
    have hq_nn : 0 ≤ (j - B_p1) / ((r : ℤ) - 1) := Int.ediv_nonneg (by omega) (by omega)
    have hm_nn : 0 ≤ (j - B_p1) % ((r : ℤ) - 1) := Int.emod_nonneg _ (ne_of_gt hr1_zpos)
    have hmul_nn : 0 ≤ ((j - B_p1) / ((r : ℤ) - 1)) * (r : ℤ) :=
      mul_nonneg hq_nn (le_of_lt hr_zpos)
    linarith only [hq_right_gt, hmul_nn, hm_nn]
  have hg_strict : StrictMono g := by
    intro j₁ j₂ hj12
    by_cases h1_neg : j₁ < 0
    · by_cases h2_neg : j₂ < 0
      · dsimp only [g]; simp only [h1_neg, h2_neg, ↓reduceIte]; exact h_aff_strict q_left hj12
      · by_cases h2_win : j₂ < B_p1
        · exact lt_of_lt_of_le (hseg_neg j₁ h1_neg) (hseg_win_bounds j₂ (by omega) h2_win).1
        · exact lt_trans (hseg_neg j₁ h1_neg)
            (lt_of_le_of_lt ((hseg_win_bounds 0 le_rfl (by dsimp [B_p1]; positivity)).1.trans
              (hseg_win_bounds 0 le_rfl (by dsimp [B_p1]; positivity)).2) (hseg_pos j₂ (by omega)))
    · by_cases h1_win : j₁ < B_p1
      · by_cases h2_win : j₂ < B_p1
        · let winVal : ℕ → ℤ := fun k ↦
            let blk := k / r
            let off : ℤ := (k % r : ℕ)
            if blk = 0 then if off < (r : ℤ) - 1 then q_left * (r : ℤ) + off else y 0
            else if off < (r : ℤ) - 1 then zMid (blk - 1) off else y blk
          have hg_winVal : ∀ j : ℤ, 0 ≤ j → j < B_p1 → g j = winVal j.toNat := fun j hj0 hjw ↦ by
            dsimp only [g, winVal]
            simp only [show ¬ j < 0 by omega, hjw, ↓reduceIte]
            have hj_eq : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
            have hq_eq : (j / (r : ℤ)).toNat = j.toNat / r := by
              conv_lhs => rw [← hj_eq, ← Int.natCast_ediv, Int.toNat_natCast]
            have hm_eq : j % (r : ℤ) = ((j.toNat % r : ℕ) : ℤ) := by
              conv_lhs => rw [← hj_eq, ← Int.natCast_emod]
            rw [hq_eq, hm_eq]
          have hstep_win : ∀ k : ℕ, k + 1 < r * (p + 1) → winVal k < winVal (k + 1) := by
            intro k hk1
            have hr_pos_nat : 0 < r := by omega
            have hk_blk_le : k / r ≤ p := by
              have h1 := Nat.div_add_mod k r
              by_contra hgt
              have hmul : r * (p + 1) ≤ r * (k / r) := Nat.mul_le_mul_left r (by omega)
              omega
            have hrem_lt : k % r < r := Nat.mod_lt k hr_pos_nat
            have hk_decomp : k + 1 = r * (k / r) + (k % r + 1) := by
              have h1 := Nat.div_add_mod k r; omega
            by_cases hrem1 : k % r + 1 < r
            · have hdiv1 : (k + 1) / r = k / r := by
                rw [hk_decomp, Nat.mul_add_div hr_pos_nat (k / r) (k % r + 1),
                  Nat.div_eq_of_lt hrem1, Nat.add_zero]
              have hmod1 : (k + 1) % r = k % r + 1 := by
                rw [hk_decomp, Nat.mul_add_mod r (k / r) (k % r + 1), Nat.mod_eq_of_lt hrem1]
              have hcast_rem : (((k % r + 1 : ℕ) : ℤ)) = ((k % r : ℕ) : ℤ) + 1 := by push_cast; rfl
              have hrem1_zlt : ((k % r : ℕ) : ℤ) + 1 < (r : ℤ) := by
                rw [← hcast_rem]; exact Nat.cast_lt.mpr hrem1
              dsimp only [winVal]
              rw [hdiv1, hmod1, hcast_rem]
              by_cases hblk0 : k / r = 0
              · simp only [hblk0, ↓reduceIte]
                split_ifs with h1 h2 h2
                · omega
                · linarith only [hq_left_lt, h1, h2]
                · omega
                · omega
              · simp only [hblk0, ↓reduceIte]
                have hk_pos : 1 ≤ k / r := Nat.pos_of_ne_zero hblk0
                split_ifs with h1 h2 h2
                · dsimp [zMid]; split_ifs <;> omega
                · have hb := hzMid_bounds (k / r - 1) (by omega) ((k % r : ℕ) : ℤ)
                    (Nat.cast_nonneg _) h1
                  have hsub1 : k / r - 1 + 1 = k / r := Nat.sub_add_cancel hk_pos
                  rw [hsub1] at hb; exact hb.2
                · omega
                · omega
            · have hrem_eq : k % r = r - 1 := by omega
              have hk_decomp2 : k + 1 = r * (k / r + 1) := by
                have h1 := Nat.div_add_mod k r
                calc k + 1 = r * (k / r) + (k % r + 1) := by omega
                  _ = r * (k / r) + r := by omega
                  _ = r * (k / r + 1) := by rw [Nat.mul_add_one]
              have hdiv1 : (k + 1) / r = k / r + 1 := by
                rw [hk_decomp2, Nat.mul_div_right (k / r + 1) hr_pos_nat]
              have hmod1 : (k + 1) % r = 0 := by
                rw [hk_decomp2, Nat.mul_mod_right r (k / r + 1)]
              have hk_blk_lt : k / r < p := by
                have hk1_lt_mul : (k / r + 1) * r < (p + 1) * r := by
                  rw [Nat.mul_comm (k / r + 1) r, ← hk_decomp2, Nat.mul_comm (p + 1) r]
                  exact hk1
                exact Nat.lt_of_add_lt_add_right (Nat.lt_of_mul_lt_mul_right hk1_lt_mul)
              dsimp only [winVal]
              rw [hdiv1, hmod1]
              have hnot_lt : ¬ (((k % r : ℕ) : ℤ) < (r : ℤ) - 1) := by
                have hcast_eq : ((k % r : ℕ) : ℤ) = (r : ℤ) - 1 := by
                  rw [hrem_eq]; exact Nat.cast_sub (by omega)
                omega
              have h0_lt : (((0 : ℕ) : ℤ) < (r : ℤ) - 1) := by simp only [Nat.cast_zero]; omega
              have hne0 : k / r + 1 ≠ 0 := Nat.add_one_ne_zero _
              have hsub1 : k / r + 1 - 1 = k / r := Nat.add_sub_cancel _ 1
              simp only [hne0, ↓reduceIte, h0_lt, hsub1]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt)]
              have hval_k : (if k / r = 0 then y 0 else y (k / r)) = y (k / r) := by
                by_cases hblk0 : k / r = 0 <;> simp [hblk0]
              rw [hval_k]
              exact (hzMid_bounds (k / r) hk_blk_lt 0 le_rfl hr1_zpos).1
          have hmono_win : ∀ a b : ℕ, a < b → b < r * (p + 1) → winVal a < winVal b := by
            intro a b hab hb
            induction b with
            | zero => omega
            | succ b ih =>
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
              · exact hstep_win a hb
              · exact lt_trans (ih hlt (by omega)) (hstep_win b hb)
          rw [hg_winVal j₁ (by omega) h1_win, hg_winVal j₂ (by omega) h2_win]
          refine hmono_win j₁.toNat j₂.toNat (by omega) ?_
          have hj₂_eq : ((j₂.toNat : ℕ) : ℤ) = j₂ := Int.toNat_of_nonneg (by omega)
          have hj₂_lt : ((j₂.toNat : ℕ) : ℤ) < ((r * (p + 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul]; have h2' : j₂ < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := h2_win
            linarith only [hj₂_eq, h2']
          exact Nat.cast_lt.mp hj₂_lt
        · exact lt_of_le_of_lt (hseg_win_bounds j₁ (by omega) h1_win).2 (hseg_pos j₂ (by omega))
      · dsimp only [g]
        simp only [h1_neg, show ¬ j₂ < 0 by omega, h1_win, show ¬ j₂ < B_p1 by omega, ↓reduceIte]
        exact Int.add_lt_add_right (h_aff_strict q_right (by omega)) 1
  refine ⟨g, hg_strict, hg_val, fun M j hj_lo hj_hi ↦ ?_⟩
  have hy0_ge_min : min (n * B) (i + 1) ≤ y 0 := by
    dsimp only [y]
    split_ifs with h0 h0_eq
    · exact le_trans (min_le_left _ _) (by dsimp [x]; omega)
    · exact min_le_right _ _
    · omega
  have hyp_le_max : y p ≤ max (n * B + B) (i + 1) := by
    dsimp only [y]
    split_ifs with hp0 hp_eq
    · omega
    · exact le_max_right _ _
    · have : x (p - 1) + 1 ≤ n * B + B := by
        dsimp [x, B]
        have hp_sub : ((p - 1 : ℕ) : ℤ) + 1 ≤ (p : ℤ) := by omega
        have hmul_le : (((p - 1 : ℕ) : ℤ) + 1) * (r : ℤ) ≤ (p : ℤ) * (r : ℤ) :=
          mul_le_mul_of_nonneg_right hp_sub (le_of_lt hr_zpos)
        linarith only [hmul_le]
      exact le_trans this (le_max_left _ _)
  have hql_ge : y 0 - 2 * (r : ℤ) < q_left * (r : ℤ) := by
    have h1 := int_mul_ediv_add_emod (y 0) (r : ℤ); have h2 := Int.emod_lt_of_pos (y 0) hr_zpos
    dsimp [q_left]; linarith only [h1, h2]
  have hqr_le : q_right * (r : ℤ) ≤ y p + (r : ℤ) := by
    have h1 := int_mul_ediv_add_emod (y p) (r : ℤ)
    have h2 := Int.emod_nonneg (y p) (ne_of_gt hr_zpos)
    dsimp [q_right]; linarith only [h1, h2]
  have hcast_r1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hj_div_lo : -((M : ℕ) : ℤ) ≤ j / ((r : ℤ) - 1) := by
    have h1 := int_mul_ediv_add_emod j ((r : ℤ) - 1)
    have h2 := Int.emod_lt_of_pos j hr1_zpos
    by_contra hlt
    have hmul : (j / ((r : ℤ) - 1) + 1) * ((r : ℤ) - 1) ≤ -((M : ℕ) : ℤ) * ((r : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hj_lo' : -((M : ℤ) * ((r : ℤ) - 1)) ≤ j := by
      rw [Nat.cast_mul, hcast_r1] at hj_lo; exact hj_lo
    linarith only [h1, h2, hmul, hj_lo']
  have hj_div_hi : (j - B_p1) / ((r : ℤ) - 1) < (M : ℤ) := by
    have h1 := int_mul_ediv_add_emod (j - B_p1) ((r : ℤ) - 1)
    have h2 := Int.emod_nonneg (j - B_p1) (ne_of_gt hr1_zpos)
    by_contra hge
    have hmul : (M : ℤ) * ((r : ℤ) - 1) ≤ ((j - B_p1) / ((r : ℤ) - 1)) * ((r : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hj_hi' : j < B_p1 + (M : ℤ) * ((r : ℤ) - 1) := by
      have hcast_hi : ((r * (p + 1) + M * (r - 1) : ℕ) : ℤ) = B_p1 + (M : ℤ) * ((r : ℤ) - 1) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hcast_r1]
      rwa [hcast_hi] at hj_hi
    linarith only [h1, h2, hmul, hj_hi']
  have hy0_yp : y 0 ≤ y p := (hy_strict 0 p (by omega) le_rfl).le
  have hM2_ge : 2 * (r : ℤ) ≤ ((M + 2 : ℕ) : ℤ) * (r : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (le_of_lt hr_zpos)
  have hr_pos : (0 : ℤ) < ((M + 2 : ℕ) : ℤ) * (r : ℤ) := by positivity
  dsimp [B] at hy0_ge_min hyp_le_max
  constructor
  · by_cases hj_neg : j < 0
    · dsimp only [g, h_aff]; simp only [hj_neg, ↓reduceIte]
      have hm_nn := Int.emod_nonneg j (ne_of_gt hr1_zpos)
      have hmul : (-((M : ℕ) : ℤ)) * (r : ℤ) ≤ (j / ((r : ℤ) - 1)) * (r : ℤ) :=
        mul_le_mul_of_nonneg_right hj_div_lo (by omega)
      push_cast at hy0_ge_min ⊢; linarith only [hy0_ge_min, hql_ge, hm_nn, hmul]
    · by_cases hj_win : j < B_p1
      · have hlb := (hseg_win_bounds j (by omega) hj_win).1
        linarith only [hy0_ge_min, hql_ge, hlb, hM2_ge]
      · have hlb := hseg_pos j (by omega)
        linarith only [hy0_ge_min, hy0_yp, hlb, hr_pos]
  · by_cases hj_neg : j < 0
    · have hub := hseg_neg j hj_neg
      have hql_le : q_left * (r : ℤ) ≤ y 0 := by linarith only [hq_left_lt, hr_zpos]
      linarith only [hyp_le_max, hy0_yp, hub, hql_le, hr_pos]
    · by_cases hj_win : j < B_p1
      · have hub := (hseg_win_bounds j (by omega) hj_win).2
        linarith only [hyp_le_max, hub, hr_pos]
      · dsimp only [g, h_aff]; simp only [hj_neg, hj_win, ↓reduceIte]
        have hm_lt := Int.emod_lt_of_pos (j - B_p1) hr1_zpos
        have hmul : ((j - B_p1) / ((r : ℤ) - 1) + 1) * (r : ℤ) ≤ (M : ℤ) * (r : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        push_cast at hyp_le_max ⊢; linarith only [hyp_le_max, hqr_le, hm_lt, hmul, hr_zpos]

/-- Doubly infinite saturation of `biInfiniteWord (distinctLetterCount u) p` when `r ≥ 2` and `p`
is the threshold where `periodicBlockWord r p` avoids `u` and `periodicBlockWord r (p + 1)`
contains `u`. -/
theorem isSeqSaturatedBi_biInfiniteWord_of_r_ge_two {β : Type*} {u : List β}
    {p : ℕ} (hr : 2 ≤ distinctLetterCount u) (hp : 1 ≤ p)
    (hav_p : AvoidsSeqBi (biInfiniteWord (distinctLetterCount u) p) u)
    (hcont_p1 : ContainsSeqCopyBi (periodicBlockWord (distinctLetterCount u) (p + 1)) u) :
    IsSeqSaturatedBi Set.univ u (biInfiniteWord (distinctLetterCount u) p) := by
  let r := distinctLetterCount u
  let w := biInfiniteWord r p
  let B : ℤ := (r : ℤ) * (p : ℤ)
  have hB_pos : 0 < B := by positivity
  have hr_zpos : (0 : ℤ) < (r : ℤ) := by omega
  have hw_inl : ∀ (z : ℤ) (hlt : (z % (r : ℤ)).toNat < r - 1),
      w z = Sum.inl ⟨(z % (r : ℤ)).toNat, hlt⟩ := fun z hlt ↦ by
    have hlt' : (z % (distinctLetterCount u : ℤ)).toNat < distinctLetterCount u - 1 := hlt
    dsimp only [w]; rw [biInfiniteWord_of_two_le hr]; simp only [hlt', ↓reduceDIte]; rfl
  refine ⟨isRSparseBi_biInfiniteWord hr hp, fun _ ↦ trivial, hav_p, fun i a _ ↦ ?_⟩
  rcases a with c | n
  · left
    intro hsp'
    rw [isRSparseBi_iff_forall_lt] at hsp'
    let m₁ : ℤ := i - (i - (c.1 : ℤ)) % (r : ℤ)
    let m₂ : ℤ := m₁ + (r : ℤ)
    have hrem_nn : 0 ≤ (i - (c.1 : ℤ)) % (r : ℤ) := Int.emod_nonneg _ (ne_of_gt hr_zpos)
    have hrem_lt : (i - (c.1 : ℤ)) % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ hr_zpos
    have hm₁_le : m₁ ≤ i := by dsimp [m₁]; omega
    have hc_lt_r : (c.1 : ℤ) < (r : ℤ) := by have := c.isLt; dsimp [r]; omega
    have hm₁_mod : m₁ % (r : ℤ) = (c.1 : ℤ) := by
      have hdiv := int_mul_ediv_add_emod (i - (c.1 : ℤ)) (r : ℤ)
      have : m₁ = (c.1 : ℤ) + (r : ℤ) * ((i - (c.1 : ℤ)) / (r : ℤ)) := by dsimp [m₁]; linarith
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) hc_lt_r]
    have hm₂_mod : m₂ % (r : ℤ) = (c.1 : ℤ) := by
      dsimp [m₂]; rw [Int.add_emod_right, hm₁_mod]
    have hc_lt : ((c.1 : ℤ)).toNat < r - 1 := by
      rw [Int.toNat_natCast]; exact c.isLt
    have hwm₁ : insertAtBi w i (Sum.inl c) m₁ = Sum.inl c := by
      rw [insertAtBi_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hm₁_le h),
        hw_inl m₁ (by rw [hm₁_mod]; exact hc_lt)]
      congr 1; ext; dsimp only; rw [hm₁_mod, Int.toNat_natCast]
    have hwi1 : insertAtBi w i (Sum.inl c) (i + 1) = Sum.inl c := by
      simp only [insertAtBi_apply, show ¬ i + 1 ≤ i by omega, ↓reduceIte]
    have hwm₂ : insertAtBi w i (Sum.inl c) (m₂ + 1) = Sum.inl c := by
      rw [insertAtBi_apply, ite_eq_right_iff.mpr (fun h ↦ by dsimp [m₂]; omega),
        ite_eq_right_iff.mpr (fun h ↦ by dsimp [m₂]; omega), add_sub_cancel_right,
        hw_inl m₂ (by rw [hm₂_mod]; exact hc_lt)]
      congr 1; ext; dsimp only; rw [hm₂_mod, Int.toNat_natCast]
    by_cases hd1 : (i + 1) - m₁ < (r : ℤ)
    · exact hsp' m₁ (i + 1) (by omega) hd1 (hwm₁.trans hwi1.symm)
    · exact hsp' (i + 1) (m₂ + 1) (by dsimp [m₂]; omega) (by dsimp [m₂]; omega)
        (hwi1.trans hwm₂.symm)
  · by_cases hsp' : IsRSparseBi r (insertAtBi w i (Sum.inr n))
    · right
      let a_lo := min (n * B) (i + 1)
      let a_hi := max (n * B + B + 1) (i + 2)
      obtain ⟨g, hg_strict, hg_val, _⟩ := exists_strictMono_insertAtBi_inr hr hp i n a_lo a_hi
        (min_le_left _ _) (min_le_right _ _) (le_max_left _ _)
        (lt_of_lt_of_le (by omega) (le_max_right _ _))
        (fun p₁ q₁ _ hpq _ hdiff ↦ isRSparseBi_iff_forall_lt.mp hsp' p₁ q₁ hpq hdiff)
      let lift : Fin (r - 1) ⊕ Unit → Fin (r - 1) ⊕ ℤ := fun s ↦
        match s with | Sum.inl z => Sum.inl z | Sum.inr () => Sum.inr n
      have hlift_inj : Function.Injective lift := by
        intro a b hab
        rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
        · exact congrArg Sum.inl (Sum.inl.inj hab)
        · exact nomatch hab
        · exact nomatch hab
        · rfl
      obtain ⟨e, he⟩ := hcont_p1
      refine ⟨e.trans (OrderEmbedding.ofStrictMono g hg_strict), fun t₁ t₂ ↦ ?_⟩
      simp only [RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono]
      have hv1 : insertAtBi w i (Sum.inr n) (g (e t₁)) =
          lift (periodicBlockWord r (p + 1) (e t₁)) := by
        rw [hg_val]
      have hv2 : insertAtBi w i (Sum.inr n) (g (e t₂)) =
          lift (periodicBlockWord r (p + 1) (e t₂)) := by
        rw [hg_val]
      rw [hv1, hv2, hlift_inj.eq_iff]
      exact he t₁ t₂
    · left; exact hsp'

/-- Existence of the maximal `p ≥ 1` for which `periodicBlockWord (distinctLetterCount u) p`
avoids `u` while `periodicBlockWord (distinctLetterCount u) (p + 1)` contains a copy of `u`. -/
theorem exists_max_periodic_avoiding {β : Type*} {u : List β}
    (hu_ne : u ≠ []) (hr : 2 ≤ distinctLetterCount u)
    (hrep : ∀ x ∈ u, ∃ i j : Fin u.length, i < j ∧ u[i] = x ∧ u[j] = x) :
    ∃ p : ℕ, 1 ≤ p ∧
      AvoidsSeqBi (periodicBlockWord (distinctLetterCount u) p) u ∧
      ContainsSeqCopyBi (periodicBlockWord (distinctLetterCount u) (p + 1)) u := by
  let r := distinctLetterCount u
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ AvoidsSeqBi (periodicBlockWord r k) u}
  have h1_mem : 1 ∈ S := ⟨le_rfl, avoidsSeqBi_periodicBlockWord_one hr hrep⟩
  obtain ⟨K, hK⟩ := exists_containsSeqCopyBi_periodicBlockWord hu_ne
  have hS_bdd : BddAbove S := ⟨K, fun k ⟨_, hk_av⟩ ↦ by
    by_contra hgt
    exact hk_av (containsSeqCopyBi_periodicBlockWord_mono hr (by omega) hK)⟩
  let p := sSup S
  obtain ⟨hp1, hp_av⟩ := Nat.sSup_mem ⟨1, h1_mem⟩ hS_bdd
  have hp1_not : p + 1 ∉ S := fun hmem ↦ by
    have hle := le_csSup hS_bdd hmem; omega
  refine ⟨p, hp1, hp_av, ?_⟩
  by_contra hnot
  exact hp1_not ⟨by omega, hnot⟩

/-- If `distinctLetterCount u = 1`, then all letters of `u` are pairwise equal. -/
theorem eq_of_distinctLetterCount_eq_one {β : Type*} {u : List β}
    (hr : distinctLetterCount u = 1) (i j : Fin u.length) : u[i] = u[j] := by
  by_contra hne
  have hsub : ({u[i], u[j]} : Set β) ⊆ {x : β | x ∈ u} := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxj
    · exact List.getElem_mem _
    · rw [Set.mem_singleton_iff.mp hxj]; exact List.getElem_mem _
  have hfin : ({x : β | x ∈ u}).Finite := by classical simp
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hne, ← distinctLetterCount_def, hr] at hcard
  omega

/-- Case `distinctLetterCount u = 1` for doubly infinite saturation: repeating each integer
`u.length - 1` times gives a `u`-saturated doubly infinite sequence over `Fin 0 ⊕ ℤ`. -/
theorem isSeqSaturatedBi_of_r_eq_one {β : Type*} {u : List β}
    (hu_ne : u ≠ []) (hr : distinctLetterCount u = 1)
    (hrep : ∀ x ∈ u, ∃ i j : Fin u.length, i < j ∧ u[i] = x ∧ u[j] = x) :
    IsSeqSaturatedBi Set.univ u (biInfiniteWord 1 (u.length - 1)) := by
  have hu_all_eq := eq_of_distinctLetterCount_eq_one hr
  have hu_len2 : 2 ≤ u.length := by
    have h0 : 0 < u.length := List.length_pos_of_ne_nil hu_ne
    obtain ⟨i, j, hij, _, _⟩ := hrep u[0] (List.getElem_mem h0)
    have : i.1 < j.1 := hij; have : j.1 < u.length := j.isLt; omega
  let p := u.length - 1
  have hp_pos : (0 : ℤ) < (p : ℤ) := by dsimp [p]; omega
  let w := biInfiniteWord 1 p
  have hw_eq : ∀ z : ℤ, w z = Sum.inr (z / (p : ℤ)) := fun z ↦ by simp [w]
  have hsp : IsRSparseBi (distinctLetterCount u) w := by
    rw [hr, isRSparseBi_iff_forall_lt]; intro i j hij hdiff; omega
  have hav : AvoidsSeqBi w u := by
    rintro ⟨e, he⟩
    let i0 : Fin u.length := ⟨0, by omega⟩
    let ilast : Fin u.length := ⟨u.length - 1, by omega⟩
    have heq_ends : w (e i0) = w (e ilast) := (he i0 ilast).mp (hu_all_eq i0 ilast)
    rw [hw_eq, hw_eq] at heq_ends
    have hn_eq : (e i0) / (p : ℤ) = (e ilast) / (p : ℤ) := Sum.inr.inj heq_ends
    set n := (e i0) / (p : ℤ)
    have hlb : n * (p : ℤ) ≤ e i0 := by
      have h1 := int_mul_ediv_add_emod (e i0) (p : ℤ)
      have h2 := Int.emod_nonneg (e i0) (ne_of_gt hp_pos)
      dsimp [n] at h1 ⊢; nlinarith
    have hub : e ilast < (n + 1) * (p : ℤ) := by
      have h1 := int_mul_ediv_add_emod (e ilast) (p : ℤ)
      have h2 := Int.emod_lt_of_pos (e ilast) hp_pos
      rw [← hn_eq] at h1; nlinarith
    let f : Fin u.length → Fin p := fun k ↦
      ⟨(e k - n * (p : ℤ)).toNat, Int.ofNat_lt.mp <| by
        have hk0 : e i0 ≤ e k := e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
        have hkl : e k ≤ e ilast := e.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))
        rw [Int.toNat_of_nonneg (by linarith only [hlb, hk0])]; linarith only [hub, hkl]⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ by
      have hv := congrArg Fin.val hfk
      dsimp [f] at hv
      have hk1 : n * (p : ℤ) ≤ e k₁ :=
        le_trans hlb (e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k₁.1)))
      have hk2 : n * (p : ℤ) ≤ e k₂ :=
        le_trans hlb (e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k₂.1)))
      exact e.injective (by omega)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin, p] at hcard; omega
  refine ⟨hsp, fun _ ↦ trivial, hav, fun i a _ ↦ Or.inr ?_⟩
  rcases a with c | n
  · exact Fin.elim0 c
  · let w' := insertAtBi w i (Sum.inr n)
    let pts : Finset ℤ :=
      insert (i + 1) ((Finset.range p).image (fun t : ℕ ↦
        let z := n * (p : ℤ) + (t : ℤ)
        if z ≤ i then z else z + 1))
    have hpts_card : pts.card = u.length := by
      have hnot_mem : i + 1 ∉ (Finset.range p).image (fun t : ℕ ↦
          let z := n * (p : ℤ) + (t : ℤ)
          if z ≤ i then z else z + 1) := by
        rw [Finset.mem_image]; rintro ⟨t, _, ht⟩; dsimp only at ht; split_ifs at ht <;> omega
      have hinj_img : Set.InjOn (fun t : ℕ ↦
          let z := n * (p : ℤ) + (t : ℤ)
          if z ≤ i then z else z + 1) (Finset.range p) := by
        intro t₁ _ t₂ _ ht12; dsimp only at ht12; split_ifs at ht12 <;> omega
      dsimp only [pts]
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj_img,
        Finset.card_range]
      dsimp [p]; omega
    have hpts_val : ∀ z ∈ pts, w' z = Sum.inr n := by
      intro z hz
      dsimp only [pts] at hz
      rw [Finset.mem_insert, Finset.mem_image] at hz
      rcases hz with rfl | ⟨t, ht, rfl⟩
      · simp [w', insertAtBi_apply]
      · have ht_lt : t < p := Finset.mem_range.mp ht
        let base := n * (p : ℤ) + (t : ℤ)
        have hbase_div : base / (p : ℤ) = n := by
          have h1 : base = (t : ℤ) + (p : ℤ) * n := by dsimp [base]; ring
          have hmod : base % (p : ℤ) = (t : ℤ) := by
            rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          have hdiv := int_mul_ediv_add_emod base (p : ℤ)
          rw [hmod] at hdiv
          exact Int.eq_of_mul_eq_mul_left (ne_of_gt hp_pos) (by dsimp [base] at hdiv; linarith)
        dsimp only [w']
        split_ifs with hle
        · rw [insertAtBi_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hw_eq, hbase_div]
        · rw [insertAtBi_apply,
            ite_eq_right_iff.mpr (fun h ↦ by dsimp [base] at h ⊢; omega),
            ite_eq_right_iff.mpr (fun h ↦ by dsimp [base] at h ⊢; omega),
            add_sub_cancel_right, hw_eq, hbase_div]
    let emb : Fin pts.card ↪o ℤ := pts.orderEmbOfFin rfl
    refine ⟨(Fin.castOrderIso hpts_card.symm).toOrderEmbedding.trans emb, fun j k ↦ ?_⟩
    have hj_mem : emb (Fin.castOrderIso hpts_card.symm j) ∈ pts := Finset.orderEmbOfFin_mem _ _ _
    have hk_mem : emb (Fin.castOrderIso hpts_card.symm k) ∈ pts := Finset.orderEmbOfFin_mem _ _ _
    simp only [RelEmbedding.trans_apply] at hj_mem hk_mem ⊢
    change u[j] = u[k] ↔
      w' (emb (Fin.castOrderIso hpts_card.symm j)) = w' (emb (Fin.castOrderIso hpts_card.symm k))
    rw [hpts_val _ hj_mem, hpts_val _ hk_mem, hu_all_eq j k]; simp

/-- **Doubly infinite sequence saturation (`thm: infinite sequences`)**: for every nonempty
strongly irreducible sequence `u` in which every letter occurs at least twice, there exists a
doubly infinite `u`-saturated sequence over `Fin (distinctLetterCount u - 1) ⊕ ℤ`. -/
theorem exists_isSeqSaturatedBi_of_stronglyIrreducible {β : Type*} {u : List β}
    (hu_ne : u ≠ []) (hstr : IsSeqStronglyIrreducible u)
    (hrep : ∀ x ∈ u, ∃ i j : Fin u.length, i < j ∧ u[i] = x ∧ u[j] = x) :
    ∃ w : ℤ → Fin (distinctLetterCount u - 1) ⊕ ℤ, IsSeqSaturatedBi Set.univ u w := by
  have hr_pos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu_ne
  rcases lt_or_ge (distinctLetterCount u) 2 with hr1 | hr2
  · have hr_eq1 : distinctLetterCount u = 1 := by omega
    have hsat := isSeqSaturatedBi_of_r_eq_one hu_ne hr_eq1 hrep
    revert hr_eq1 hsat
    generalize distinctLetterCount u = r
    rintro rfl hsat
    exact ⟨biInfiniteWord 1 (u.length - 1), hsat⟩
  · obtain ⟨p, hp1, hp_av, hp1_cont⟩ := exists_max_periodic_avoiding hu_ne hr2 hrep
    exact ⟨biInfiniteWord (distinctLetterCount u) p,
      isSeqSaturatedBi_biInfiniteWord_of_r_ge_two hr2 hp1
        (avoidsSeqBi_biInfiniteWord hstr hr2 hp1 hp_av) hp1_cont⟩


end Papers.arxiv_2512_17683
