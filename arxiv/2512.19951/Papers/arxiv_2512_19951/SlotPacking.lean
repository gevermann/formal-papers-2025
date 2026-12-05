module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2512_19951.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Slot Packing Methods: `VecConcat`, Binary Repacking, and `ImgConcat` (`arXiv:2512.19951` §5.2–5.3)

This module formalizes Section 5.2 (`VecConcat` packing, unpacking Eq. (6), and binary-doubling
repacking Eqs. (7)–(8), `main.tex:397-436`) and Section 5.3 (`ImgConcat` complex-slot packing
and unpacking Eqs. (9)–(10), `main.tex:438-466`) of Yufei Zhou, *Efficient Mod Approximation and
Its Applications to CKKS Ciphertexts* (`arXiv:2512.19951`).

## Main definitions

* `Papers.arxiv_2512_19951.prefixOffset`: cumulative slot offset `∑_{j < i} n_j`.
* `Papers.arxiv_2512_19951.vecConcatPack` and `Papers.arxiv_2512_19951.vecConcatUnpack`:
  vector concatenation packing and rotation-mask unpacking (Eq. 6, `main.tex:408`).
* `Papers.arxiv_2512_19951.repeatVec`: repetitive packing `x | x | ... | x | 0` (`r` copies).
* `Papers.arxiv_2512_19951.imgConcatPack`, `Papers.arxiv_2512_19951.imgConcatUnpackRe`,
  and `Papers.arxiv_2512_19951.imgConcatUnpackIm`: complex packing `a + i b` and
  conjugation-based unpacking (Eqs. 9–10, `main.tex:450, 454`).

## Main results

* `Papers.arxiv_2512_19951.vecConcatUnpack_vecConcatPack`: exact recovery of each sub-vector
  under `VecConcat` (Eq. 6).
* `Papers.arxiv_2512_19951.repeatVec_two_mul`: doubling recurrence
  `x_{2i} = x_i + rot(x_i, -i d_x)` (Eq. 7, `main.tex:427`).
* `Papers.arxiv_2512_19951.repeatVec_binary_repack`: binary-expansion repacking formula
  (Eq. 8, `main.tex:433`) and `Papers.arxiv_2512_19951.repack_rotation_count_le` (`≤ 2ℓ`
  rotations, `main.tex:435`).
* `Papers.arxiv_2512_19951.imgConcatUnpackRe_pack` and
  `Papers.arxiv_2512_19951.imgConcatUnpackIm_pack`: exact real and imaginary unpacking
  (Eqs. 9–10, `main.tex:450, 454`) together with sup-norm noise stability.
-/

public section

namespace Papers.arxiv_2512_19951

/-! ### `VecConcat` Packing and Unpacking (`main.tex:397-416`, Eq. 6) -/

/-- Cumulative slot offset `∑_{j < i} lens j` for the `i`-th packed vector (`main.tex:406`). -/
def prefixOffset {d : ℕ} (lens : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), lens j

/-- For `i < k`, the `i`-th segment ends at or before the start of the `k`-th segment. -/
theorem prefixOffset_add_le_of_lt {d : ℕ} (lens : Fin d → ℕ) {i k : Fin d} (hik : i < k) :
    prefixOffset lens i + lens i ≤ prefixOffset lens k := by
  unfold prefixOffset
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < k) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hji
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hji).2 hik⟩
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  calc
    (∑ j ∈ Finset.univ.filter (· < i), lens j) + lens i
        = ∑ j ∈ insert i (Finset.univ.filter (· < i)), lens j := by
          rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < k), lens j :=
          Finset.sum_le_sum_of_subset hsub

/-- Every segment `[prefixOffset lens i, prefixOffset lens i + lens i)` lies inside
`[0, ∑ j, lens j)`. -/
theorem prefixOffset_add_le_sum {d : ℕ} (lens : Fin d → ℕ) (i : Fin d) :
    prefixOffset lens i + lens i ≤ ∑ j : Fin d, lens j := by
  unfold prefixOffset
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  calc
    (∑ j ∈ Finset.univ.filter (· < i), lens j) + lens i
        = ∑ j ∈ insert i (Finset.univ.filter (· < i)), lens j := by
          rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ j : Fin d, lens j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Concatenation packing (`VecConcat`, `main.tex:399-401`): packs `d` vectors `vecs i` of
lengths `lens i` contiguously into an `n`-slot vector, zero-padding any unused trailing slots. -/
def vecConcatPack {α : Type*} [AddCommMonoid α] {d n : ℕ}
    (lens : Fin d → ℕ) (vecs : (i : Fin d) → Fin (lens i) → α) : Fin n → α :=
  fun j ↦ ∑ i : Fin d,
    if h : prefixOffset lens i ≤ j.val ∧ j.val < prefixOffset lens i + lens i then
      vecs i ⟨j.val - prefixOffset lens i, by omega⟩
    else 0

/-- Accessing `vecConcatPack` inside the `i`-th segment recovers `vecs i` exactly. -/
theorem vecConcatPack_apply_segment {α : Type*} [AddCommMonoid α] {d n : ℕ}
    (lens : Fin d → ℕ) (vecs : (i : Fin d) → Fin (lens i) → α)
    (i : Fin d) (k : Fin (lens i)) (hk : prefixOffset lens i + k.val < n) :
    vecConcatPack lens vecs ⟨prefixOffset lens i + k.val, hk⟩ = vecs i k := by
  unfold vecConcatPack
  rw [Finset.sum_eq_single i]
  · have hmem : prefixOffset lens i ≤ prefixOffset lens i + k.val ∧
        prefixOffset lens i + k.val < prefixOffset lens i + lens i :=
      ⟨Nat.le_add_right _ _, by omega⟩
    rw [dite_eq_left hmem]
    congr 1
    ext
    simp
  · intro i' _ hi'
    have hnot : ¬ (prefixOffset lens i' ≤ prefixOffset lens i + k.val ∧
        prefixOffset lens i + k.val < prefixOffset lens i' + lens i') := by
      rcases lt_or_gt_of_ne hi' with hlt | hgt
      · have hle := prefixOffset_add_le_of_lt lens hlt
        omega
      · have hle := prefixOffset_add_le_of_lt lens hgt
        omega
    rw [dite_eq_right hnot]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every slot entry of `vecConcatPack` is strictly less than `M` whenever `0 < M` and every
input vector entry is strictly less than `M`. -/
theorem vecConcatPack_lt {d n M : ℕ} (lens : Fin d → ℕ)
    (vecs : (i : Fin d) → Fin (lens i) → ℕ) (hM : 0 < M)
    (hbound : ∀ i k, vecs i k < M) (j : Fin n) :
    vecConcatPack lens vecs j < M := by
  unfold vecConcatPack
  by_cases hex : ∃ i₀ : Fin d,
      prefixOffset lens i₀ ≤ j.val ∧ j.val < prefixOffset lens i₀ + lens i₀
  · rcases hex with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · rw [dite_eq_left hi₀]
      exact hbound i₀ _
    · intro i₁ _ hi₁
      have hnot : ¬ (prefixOffset lens i₁ ≤ j.val ∧ j.val < prefixOffset lens i₁ + lens i₁) := by
        rcases lt_or_gt_of_ne hi₁ with hlt | hgt
        · have := prefixOffset_add_le_of_lt lens hlt; omega
        · have := prefixOffset_add_le_of_lt lens hgt; omega
      rw [dite_eq_right hnot]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · push Not at hex
    have hzero : (∑ i : Fin d,
        if h : prefixOffset lens i ≤ j.val ∧ j.val < prefixOffset lens i + lens i then
          vecs i ⟨j.val - prefixOffset lens i, by omega⟩
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬ (prefixOffset lens i ≤ j.val ∧ j.val < prefixOffset lens i + lens i) :=
        fun h ↦ not_lt.mpr (hex i h.1) h.2
      rw [dite_eq_right hnot]
    rw [hzero]
    exact hM

/-- `vecConcatPack` commutes with any additive monoid homomorphism applied entrywise. -/
theorem vecConcatPack_map {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] {d n : ℕ}
    (f : α →+ β) (lens : Fin d → ℕ) (vecs : (i : Fin d) → Fin (lens i) → α) (j : Fin n) :
    f (vecConcatPack lens vecs j) =
      vecConcatPack lens (fun i k ↦ f (vecs i k)) j := by
  unfold vecConcatPack
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rfl
  · exact map_zero f

/-- Mask vector `k^(i)` with `1` in the first `m` slots and `0` in the remaining slots
(`main.tex:406`). -/
def vecMask {R : Type*} [Zero R] [One R] (n m : ℕ) : Fin n → R :=
  fun j ↦ if j.val < m then 1 else 0

/-- `VecConcat` ciphertext unpacking (Eq. 6, `main.tex:408`): left-rotate by `∑_{j < i} n_j` and
multiply by the mask vector `k^(i)`. -/
def vecConcatUnpack {R : Type*} [CommSemiring R] {d n : ℕ}
    (lens : Fin d → ℕ) (x : Fin n → R) (i : Fin d) : Fin n → R :=
  vecMask n (lens i) * slotRot x (prefixOffset lens i : ℤ)

/-- Exact correctness of `VecConcat` unpacking (Eq. 6, `main.tex:408`): when `∑ j, lens j ≤ n`,
unpacking the `i`-th segment recovers `vecs i` in the first `lens i` slots and `0` elsewhere. -/
theorem vecConcatUnpack_vecConcatPack {R : Type*} [CommSemiring R] {d n : ℕ}
    (lens : Fin d → ℕ) (vecs : (i : Fin d) → Fin (lens i) → R)
    (hfit : ∑ j : Fin d, lens j ≤ n) (i : Fin d) (j : Fin n) :
    vecConcatUnpack lens (vecConcatPack lens vecs) i j =
      if hj : j.val < lens i then vecs i ⟨j.val, hj⟩ else 0 := by
  unfold vecConcatUnpack vecMask
  simp only [Pi.mul_apply]
  by_cases hj : j.val < lens i
  · rw [ite_eq_left hj, dite_eq_left hj, one_mul, slotRot_natCast_apply]
    have hlt : j.val + prefixOffset lens i < n := by
      have := prefixOffset_add_le_sum lens i
      omega
    have hlt' : prefixOffset lens i + j.val < n := by omega
    have hmod : (j.val + prefixOffset lens i) % n = prefixOffset lens i + j.val := by
      rw [Nat.mod_eq_of_lt hlt, add_comm]
    have hfin : (⟨(j.val + prefixOffset lens i) % n, Nat.mod_lt _ (Fin.pos j)⟩ : Fin n) =
        ⟨prefixOffset lens i + j.val, hlt'⟩ := by
      ext
      exact hmod
    rw [hfin]
    exact vecConcatPack_apply_segment lens vecs i ⟨j.val, hj⟩ hlt'
  · rw [ite_eq_right hj, dite_eq_right hj, zero_mul]

/-- Sup-norm stability of `VecConcat` unpacking over `ℂ`: masking and rotation do not amplify
noise. -/
theorem norm_vecConcatUnpack_sub_le {d n : ℕ} (lens : Fin d → ℕ)
    (x' x : Fin n → ℂ) (i : Fin d) :
    ‖vecConcatUnpack lens x' i - vecConcatUnpack lens x i‖ ≤ ‖x' - x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x' - x))]
  intro j
  simp only [Pi.sub_apply, vecConcatUnpack, Pi.mul_apply, vecMask]
  by_cases hj : j.val < lens i
  · simp only [ite_eq_left hj, one_mul]
    have hrot : slotRot x' (prefixOffset lens i : ℤ) j - slotRot x (prefixOffset lens i : ℤ) j =
        slotRot (x' - x) (prefixOffset lens i : ℤ) j := by
      rw [slotRot_sub_vec]; rfl
    rw [hrot]
    exact le_trans (norm_le_pi_norm _ j) (norm_slotRot_le (x' - x) (prefixOffset lens i : ℤ))
  · simp [ite_eq_right hj]

/-! ### `VecConcat` Binary-Doubling Repacking (`main.tex:417-436`, Eqs. 7–8) -/

/-- Repetitive packing `x_r = x | x | ... | x | 0` repeating the first `dx` slots of `x`
`r` times (`main.tex:422`). -/
def repeatVec {α : Type*} [Zero α] {n : ℕ} (dx r : ℕ) (x : Fin n → α) : Fin n → α :=
  fun j ↦ if j.val < r * dx then x ⟨j.val % dx, lt_of_le_of_lt (Nat.mod_le _ _) j.isLt⟩ else 0

/-- `repeatVec dx 0 x = 0`. -/
@[simp]
theorem repeatVec_zero {α : Type*} [Zero α] {n : ℕ} (dx : ℕ) (x : Fin n → α) :
    repeatVec dx 0 x = 0 := by
  ext j
  simp [repeatVec]

/-- For a vector supported in the first `dx` slots, `repeatVec dx 1 x = x`. -/
theorem repeatVec_one {α : Type*} [Zero α] {n : ℕ} {dx : ℕ} {x : Fin n → α}
    (hsupp : ∀ j : Fin n, dx ≤ j.val → x j = 0) :
    repeatVec dx 1 x = x := by
  ext j
  unfold repeatVec
  by_cases hj : j.val < dx
  · rw [one_mul, ite_eq_left hj]
    congr 1
    ext
    exact Nat.mod_eq_of_lt hj
  · rw [one_mul, ite_eq_right hj, hsupp j (Nat.le_of_not_lt hj)]

/-- General block-concatenation law for `repeatVec`: right-rotating `x_b` by `a * dx` and adding
to `x_a` produces `x_{a + b}` whenever `(a + b) * dx ≤ n`. -/
theorem repeatVec_add {α : Type*} [AddCommMonoid α] {n : ℕ} {dx a b : ℕ}
    (x : Fin n → α) (hfit : (a + b) * dx ≤ n) :
    repeatVec dx (a + b) x =
      repeatVec dx a x + slotRot (repeatVec dx b x) (-((a * dx : ℕ) : ℤ)) := by
  have hfit' : a * dx + b * dx ≤ n := by simpa [add_mul] using hfit
  ext j
  simp only [Pi.add_apply]
  by_cases h1 : j.val < a * dx
  · have hkn : a * dx ≤ n := by omega
    rw [slotRot_neg_natCast_of_lt _ h1 hkn]
    unfold repeatVec
    have hlt_ab : j.val < (a + b) * dx := by rw [add_mul]; omega
    have hge_b : ¬ j.val + n - a * dx < b * dx := by omega
    rw [ite_eq_left hlt_ab, ite_eq_left h1, ite_eq_right hge_b, add_zero]
  · have hle : a * dx ≤ j.val := Nat.le_of_not_lt h1
    rw [slotRot_neg_natCast_of_le _ hle]
    unfold repeatVec
    rw [ite_eq_right h1, zero_add]
    by_cases h2 : j.val < (a + b) * dx
    · have h2' : j.val < a * dx + b * dx := by simpa [add_mul] using h2
      have hsub_lt : j.val - a * dx < b * dx := by omega
      rw [ite_eq_left h2, ite_eq_left hsub_lt]
      congr 1
      ext
      dsimp only
      have hmod : j.val % dx = (j.val - a * dx) % dx := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        rw [Nat.add_mul_mod_self_right]
      exact hmod
    · have h2' : ¬ j.val < a * dx + b * dx := by simpa [add_mul] using h2
      have hsub_ge : ¬ j.val - a * dx < b * dx := by omega
      rw [ite_eq_right h2, ite_eq_right hsub_ge]

/-- Doubling recurrence for repetitive packing (Eq. 7, `main.tex:427`):
`x_{2i} = x_i + rot(x_i, -i * d_x)` whenever `2 * i * d_x ≤ n`. -/
theorem repeatVec_two_mul {α : Type*} [AddCommMonoid α] {n : ℕ} {dx i : ℕ}
    (x : Fin n → α) (hfit : 2 * i * dx ≤ n) :
    repeatVec dx (2 * i) x =
      repeatVec dx i x + slotRot (repeatVec dx i x) (-((i * dx : ℕ) : ℤ)) := by
  have h2 : 2 * i = i + i := two_mul i
  rw [h2]
  exact repeatVec_add x (by linarith)

private theorem repeatVec_sum_pow_two {α : Type*} [AddCommMonoid α] {n : ℕ} {dx : ℕ}
    (x : Fin n → α) (S : Finset ℕ) (hfit : (∑ i ∈ S, 2 ^ i) * dx ≤ n) :
    repeatVec dx (∑ i ∈ S, 2 ^ i) x =
      ∑ i ∈ S,
        slotRot (repeatVec dx (2 ^ i) x)
          (-((dx * ∑ j ∈ S.filter (i < ·), 2 ^ j : ℕ) : ℤ)) := by
  induction hk : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hm, hk]
      omega
    have hsum_split : ∑ i ∈ S, 2 ^ i = (∑ i ∈ S', 2 ^ i) + 2 ^ m := by
      rw [← Finset.add_sum_erase S (fun i ↦ 2 ^ i) hm, add_comm]
    have hfit' : (∑ i ∈ S', 2 ^ i) * dx ≤ n := by
      nlinarith [Nat.zero_le (2 ^ m * dx)]
    have hfilter_m : S.filter (m < ·) = S' := by
      ext j
      simp only [Finset.mem_filter, S', Finset.mem_erase]
      constructor
      · intro ⟨hj, hmj⟩
        exact ⟨ne_of_gt hmj, hj⟩
      · intro ⟨hjm, hj⟩
        have hle : m ≤ j := Finset.min'_le S j hj
        exact ⟨hj, lt_of_le_of_ne hle (Ne.symm hjm)⟩
    have hfilter_other : ∀ i ∈ S', S.filter (i < ·) = S'.filter (i < ·) := by
      intro i hi
      have him : m < i := by
        have hle : m ≤ i := Finset.min'_le S i (Finset.mem_of_mem_erase hi)
        exact lt_of_le_of_ne hle (Ne.symm (Finset.ne_of_mem_erase hi))
      ext j
      simp only [Finset.mem_filter, S', Finset.mem_erase]
      constructor
      · intro ⟨hj, hij⟩
        exact ⟨⟨ne_of_gt (lt_trans him hij), hj⟩, hij⟩
      · intro ⟨⟨_, hj⟩, hij⟩
        exact ⟨hj, hij⟩
    have hfit_split : ((∑ i ∈ S', 2 ^ i) + 2 ^ m) * dx ≤ n := by
      rw [← hsum_split]
      exact hfit
    rw [hsum_split, repeatVec_add x hfit_split, ih S' hfit' hcard']
    rw [← Finset.add_sum_erase S _ hm, add_comm (slotRot _ _)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hfilter_other i hi]
    · rw [hfilter_m, mul_comm dx]

private theorem sum_pow_two_filter_testBit (r : ℕ) :
    ∀ k : ℕ, r < 2 ^ k →
      ∑ i ∈ (Finset.range k).filter (fun i ↦ r.testBit i = true), 2 ^ i = r := by
  intro k
  induction k generalizing r with
  | zero =>
    intro hr
    have : r = 0 := by omega
    subst this
    simp
  | succ k ih =>
    intro hr
    have hdiv : r / 2 < 2 ^ k := by
      rw [pow_succ'] at hr
      omega
    have hih := ih (r / 2) hdiv
    have hsplit : ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ r.testBit i = true), 2 ^ i =
        (if r.testBit 0 = true then 1 else 0) +
          ∑ i ∈ (Finset.range k).filter (fun i ↦ (r / 2).testBit i = true), 2 ^ (i + 1) := by
      rw [Finset.range_eq_Ico]
      have h0 : (Finset.Ico 0 (k + 1)).filter (fun i ↦ r.testBit i = true) =
          (if r.testBit 0 = true then {0} else ∅) ∪
            ((Finset.range k).filter (fun i ↦ (r / 2).testBit i = true)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_image,
          Finset.mem_range]
        cases j with
        | zero =>
          by_cases hb : r.testBit 0 = true <;> simp [hb]
        | succ j =>
          have htb : r.testBit (j + 1) = (r / 2).testBit j := by
            rw [Nat.testBit_div_two]
          by_cases hb : r.testBit 0 = true <;> simp [hb, htb]
      have hdisj : Disjoint (if r.testBit 0 = true then ({0} : Finset ℕ) else ∅)
          (((Finset.range k).filter (fun i ↦ (r / 2).testBit i = true)).image (· + 1)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        have ha0 : a = 0 := by
          split_ifs at ha
          · exact Finset.mem_singleton.mp ha
          · exact False.elim (Finset.notMem_empty a ha)
        rcases Finset.mem_image.mp hb with ⟨j, _, hj⟩
        omega
      rw [h0, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      congr 1
      split_ifs <;> simp
    rw [hsplit]
    have hpow2 : ∑ i ∈ (Finset.range k).filter (fun i ↦ (r / 2).testBit i = true), 2 ^ (i + 1) =
        2 * ∑ i ∈ (Finset.range k).filter (fun i ↦ (r / 2).testBit i = true), 2 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    rw [hpow2, hih]
    have hbit0 : (if r.testBit 0 = true then 1 else 0) = r % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit0]
    omega

/-- Binary-expansion repacking theorem (Eq. 8, `main.tex:433`): writing `ℓ = ⌊log₂ r⌋`, `x_r` is
assembled from `x_{2^0}, ..., x_{2^ℓ}` by rotating each active lower power `x_{2^i}` right by
`d_x * ∑_{j = i + 1, r_j = 1}^ℓ 2^j`. -/
theorem repeatVec_binary_repack {α : Type*} [AddCommMonoid α] {n : ℕ} {dx r : ℕ}
    (x : Fin n → α) (hr : 0 < r) (hfit : r * dx ≤ n) :
    let ℓ := Nat.log 2 r
    repeatVec dx r x =
      repeatVec dx (2 ^ ℓ) x +
        ∑ i ∈ (Finset.range ℓ).filter (fun i ↦ r.testBit i = true),
          slotRot (repeatVec dx (2 ^ i) x)
            (-((dx * ∑ j ∈ (Finset.Icc (i + 1) ℓ).filter (fun j ↦ r.testBit j = true),
              2 ^ j : ℕ) : ℤ)) := by
  intro ℓ
  have hlt : r < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  have hge : 2 ^ ℓ ≤ r := Nat.pow_log_le_self 2 hr.ne'
  let S := (Finset.range (ℓ + 1)).filter (fun i ↦ r.testBit i = true)
  have hsumS : ∑ i ∈ S, 2 ^ i = r := sum_pow_two_filter_testBit r (ℓ + 1) hlt
  have hℓ_bit : r.testBit ℓ = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : r / 2 ^ ℓ = 1 := by
      have h1 : 1 ≤ r / 2 ^ ℓ := Nat.div_pos hge (by positivity)
      have h2 : r / 2 ^ ℓ < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ'] using hlt
      omega
    simp [hdiv1]
  have hℓ_mem : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self ℓ), hℓ_bit⟩
  have hmain := repeatVec_sum_pow_two x S (by rw [hsumS]; exact hfit)
  rw [hsumS] at hmain
  rw [hmain, ← Finset.add_sum_erase S _ hℓ_mem]
  have hfilter_top : S.filter (ℓ < ·) = ∅ := by
    ext j
    simp only [Finset.mem_filter, S, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hj
    omega
  have hS_erase : S.erase ℓ = (Finset.range ℓ).filter (fun i ↦ r.testBit i = true) := by
    ext i
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hne, hlt_i, hbit⟩
      exact ⟨by omega, hbit⟩
    · rintro ⟨hlt_i, hbit⟩
      exact ⟨by omega, by omega, hbit⟩
  rw [hfilter_top, Finset.sum_empty, mul_zero, Nat.cast_zero, neg_zero, slotRot_zero, hS_erase]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfilter_i : S.filter (i < ·) =
      (Finset.Icc (i + 1) ℓ).filter (fun j ↦ r.testBit j = true) := by
    ext j
    simp only [Finset.mem_filter, S, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlt_j, hbit⟩, hij⟩
      exact ⟨⟨by omega, by omega⟩, hbit⟩
    · rintro ⟨⟨hij, hjℓ⟩, hbit⟩
      exact ⟨⟨by omega, hbit⟩, by omega⟩
  rw [hfilter_i]

/-- Rotation complexity bound (`main.tex:435`): binary repacking for `r > 0` with `ℓ = ⌊log₂ r⌋`
performs `ℓ` doubling rotations plus at most `ℓ` combination rotations, for at most `2ℓ`
rotations in total. -/
theorem repack_rotation_count_le (r : ℕ) :
    let ℓ := Nat.log 2 r
    ℓ + ((Finset.range ℓ).filter (fun i ↦ r.testBit i = true)).card ≤ 2 * ℓ := by
  intro ℓ
  have hle : ((Finset.range ℓ).filter (fun i ↦ r.testBit i = true)).card ≤ (Finset.range ℓ).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_range] at hle
  omega

/-! ### `ImgConcat` Complex-Slot Packing for CKKS (`main.tex:438-466`, Eqs. 9–10) -/

/-- `ImgConcat` plaintext packing (`main.tex:444`): embeds two real slot vectors `a, b` into a
single complex slot vector `a + i b`. -/
def imgConcatPack {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I

/-- Real-part mask vector `r^(1)` (`main.tex:448`): `1/2` in the first `n₁` slots, `0`
elsewhere. -/
noncomputable def imgMaskRe (n n₁ : ℕ) : Fin n → ℂ :=
  fun j ↦ if j.val < n₁ then (1 / 2 : ℂ) else 0

/-- Imaginary-part mask vector `r^(2)` (`main.tex:448`): `-i/2` in the first `n₂` slots, `0`
elsewhere. -/
noncomputable def imgMaskIm (n n₂ : ℕ) : Fin n → ℂ :=
  fun j ↦ if j.val < n₂ then -(1 / 2 : ℂ) * Complex.I else 0

/-- `ImgConcat` unpacking for the real part (Eq. 9, `main.tex:450`):
`r^(1) * (x + conjugate(x))`. -/
noncomputable def imgConcatUnpackRe {n : ℕ} (n₁ : ℕ) (x : Fin n → ℂ) : Fin n → ℂ :=
  imgMaskRe n n₁ * (x + slotConj x)

/-- `ImgConcat` unpacking for the imaginary part (Eq. 10, `main.tex:454`):
`r^(2) * (x - conjugate(x))`. -/
noncomputable def imgConcatUnpackIm {n : ℕ} (n₂ : ℕ) (x : Fin n → ℂ) : Fin n → ℂ :=
  imgMaskIm n n₂ * (x - slotConj x)

/-- Scalar real-part extraction identity (`main.tex:459`). -/
theorem imgConcat_scalar_re (a b : ℝ) :
    (1 / 2 : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) + star ((a : ℂ) + (b : ℂ) * Complex.I)) =
      (a : ℂ) := by
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Scalar imaginary-part extraction identity (`main.tex:460`). -/
theorem imgConcat_scalar_im (a b : ℝ) :
    (-(1 / 2 : ℂ) * Complex.I) *
      (((a : ℂ) + (b : ℂ) * Complex.I) - star ((a : ℂ) + (b : ℂ) * Complex.I)) = (b : ℂ) := by
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(b : ℂ) * hI

/-- Exact real-part recovery for `ImgConcat` (Eq. 9, `main.tex:450`). -/
theorem imgConcatUnpackRe_pack {n : ℕ} (n₁ : ℕ) (a b : Fin n → ℝ) (j : Fin n) :
    imgConcatUnpackRe n₁ (imgConcatPack a b) j = if j.val < n₁ then (a j : ℂ) else 0 := by
  unfold imgConcatUnpackRe imgMaskRe imgConcatPack
  simp only [Pi.mul_apply, Pi.add_apply, slotConj_apply]
  by_cases hj : j.val < n₁
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact imgConcat_scalar_re (a j) (b j)
  · simp [ite_eq_right hj]

/-- Exact imaginary-part recovery for `ImgConcat` (Eq. 10, `main.tex:454`). -/
theorem imgConcatUnpackIm_pack {n : ℕ} (n₂ : ℕ) (a b : Fin n → ℝ) (j : Fin n) :
    imgConcatUnpackIm n₂ (imgConcatPack a b) j = if j.val < n₂ then (b j : ℂ) else 0 := by
  unfold imgConcatUnpackIm imgMaskIm imgConcatPack
  simp only [Pi.mul_apply, Pi.sub_apply, slotConj_apply]
  by_cases hj : j.val < n₂
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact imgConcat_scalar_im (a j) (b j)
  · simp [ite_eq_right hj]

/-- Sup-norm noise stability of `ImgConcat` real-part unpacking. -/
theorem norm_imgConcatUnpackRe_sub_le {n : ℕ} (n₁ : ℕ) (x' x : Fin n → ℂ) :
    ‖imgConcatUnpackRe n₁ x' - imgConcatUnpackRe n₁ x‖ ≤ ‖x' - x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x' - x))]
  intro j
  simp only [Pi.sub_apply, imgConcatUnpackRe, Pi.mul_apply, Pi.add_apply, imgMaskRe, slotConj_apply]
  by_cases hj : j.val < n₁
  · rw [ite_eq_left hj]
    have heq : (1 / 2 : ℂ) * (x' j + star (x' j)) - (1 / 2 : ℂ) * (x j + star (x j)) =
        (1 / 2 : ℂ) * ((x' j - x j) + star (x' j - x j)) := by
      simp only [star_sub]; ring
    rw [heq, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have htri : ‖(x' j - x j) + star (x' j - x j)‖ ≤ 2 * ‖x' - x‖ := by
      have h1 : ‖x' j - x j‖ ≤ ‖x' - x‖ := norm_le_pi_norm (x' - x) j
      have h2 : ‖star (x' j - x j)‖ = ‖x' j - x j‖ := by
        rw [RCLike.star_def, Complex.norm_conj]
      calc
        ‖(x' j - x j) + star (x' j - x j)‖
            ≤ ‖x' j - x j‖ + ‖star (x' j - x j)‖ := norm_add_le _ _
        _ = 2 * ‖x' j - x j‖ := by rw [h2]; ring
        _ ≤ 2 * ‖x' - x‖ := by linarith
    rw [hhalf]
    linarith
  · simp [ite_eq_right hj]

/-- Sup-norm noise stability of `ImgConcat` imaginary-part unpacking. -/
theorem norm_imgConcatUnpackIm_sub_le {n : ℕ} (n₂ : ℕ) (x' x : Fin n → ℂ) :
    ‖imgConcatUnpackIm n₂ x' - imgConcatUnpackIm n₂ x‖ ≤ ‖x' - x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x' - x))]
  intro j
  simp only [Pi.sub_apply, imgConcatUnpackIm, Pi.mul_apply, Pi.sub_apply, imgMaskIm, slotConj_apply]
  by_cases hj : j.val < n₂
  · rw [ite_eq_left hj]
    have heq : (-(1 / 2 : ℂ) * Complex.I) * (x' j - star (x' j)) -
        (-(1 / 2 : ℂ) * Complex.I) * (x j - star (x j)) =
        (-(1 / 2 : ℂ) * Complex.I) * ((x' j - x j) - star (x' j - x j)) := by
      simp only [star_sub]; ring
    rw [heq, norm_mul]
    have hhalf : ‖-(1 / 2 : ℂ) * Complex.I‖ = 1 / 2 := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
      norm_num
    have htri : ‖(x' j - x j) - star (x' j - x j)‖ ≤ 2 * ‖x' - x‖ := by
      have h1 : ‖x' j - x j‖ ≤ ‖x' - x‖ := norm_le_pi_norm (x' - x) j
      have h2 : ‖star (x' j - x j)‖ = ‖x' j - x j‖ := by
        rw [RCLike.star_def, Complex.norm_conj]
      calc
        ‖(x' j - x j) - star (x' j - x j)‖
            ≤ ‖x' j - x j‖ + ‖star (x' j - x j)‖ := norm_sub_le _ _
        _ = 2 * ‖x' j - x j‖ := by rw [h2]; ring
        _ ≤ 2 * ‖x' - x‖ := by linarith
    rw [hhalf]
    linarith
  · simp [ite_eq_right hj]

end Papers.arxiv_2512_19951
