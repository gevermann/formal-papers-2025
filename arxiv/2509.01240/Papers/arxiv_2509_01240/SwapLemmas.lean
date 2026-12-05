module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean  4 formalization) from: Viet Hai Le, Thanh Phong Pham, Tuan Thanh
   Nguyen, Kui Cai, Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
   Codes: A Universal Framework for the Bounded-Weight Constraint", arXiv:2509.01240 (v1),
   https://arxiv.org/abs/2509.01240. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01240.Defs

/-!
# Prefix-Swap Intermediate Value Lemmas

This module formalizes Lemmas 1 and 2 (`\label{swap}` and `\label{main_lemma}`) from Section 3
of Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai, and Kees A. Schouhamer Immink,
"From One-Dimensional Codes to Two-Dimensional Codes: A Universal Framework for the
Bounded-Weight Constraint" (`arXiv:2509.01240v1`), together with their matrix column-major
swapping specializations used in the divide-and-conquer balancing procedure.

## Main declarations

* `hammingNorm_swapPrefix_succ_eq`: exact single-step weight identity for `t ↦ t + 1`.
* `exists_hammingNorm_swapPrefix_eq`: **Lemma 1** (`\label{swap}`): discrete intermediate
  value property for prefix-swapping weight across any interval $[\alpha, \beta]$ (covering both
  $t_1 \le t_2$ and $t_2 \le t_1$).
* `exists_minimal_swapPrefix_ceil`: **Lemma 2(i)** (`\label{main_lemma}`): if
  $\mathrm{wt}(\mathbf{y}) > \alpha$ and $\mathrm{wt}(\mathbf{z}) < \alpha$, there exists a
  minimal index $t \in [1, n]$ with $\mathrm{wt}(\mathrm{Swap}_t(\mathbf{z}, \mathbf{y})) =
  \lfloor \alpha \rfloor + 1$, and for the smallest such $t$, the $t$-th bit of
  $\mathrm{Swap}_t(\mathbf{z}, \mathbf{y})$ equals $1$.
* `exists_minimal_swapPrefix_floor`: **Lemma 2(ii)** (`\label{main_lemma}`): under the same
  assumptions, there exists a minimal index $t \in [1, n]$ with
  $\mathrm{wt}(\mathrm{Swap}_t(\mathbf{y}, \mathbf{z})) = \lfloor \alpha \rfloor$, and for the
  smallest such $t$, the $t$-th bit of $\mathrm{Swap}_t(\mathbf{z}, \mathbf{y})$ equals $1$.
* `swapMatrixCols`: column-major prefix swap of two $m \times N$ binary matrices.
* `unbalanceEqualSubarrays`, `exists_balanceEqualSubarrays`: deterministic balancing step for
  two equal-width subarrays $L, R$ of total weight $\le \lfloor 2 N \alpha \rfloor$, producing
  indices $(t, \tau)$ and updated subarrays of weight at most $\lfloor N \alpha \rfloor$ together
  with lossless invertibility.

## Source correspondence

* `3.tex` (`\label{mainresult}`):
  * Lemma 1 (`\label{swap}`, lines 62–64): `exists_hammingNorm_swapPrefix_eq`.
  * Lemma 2 (`\label{main_lemma}`, lines 67–88): `exists_minimal_swapPrefix_ceil`,
    `exists_minimal_swapPrefix_floor`.
  * Section 3.2 Case 1 (lines 129–142): `swapMatrixCols`, `unbalanceEqualSubarrays`,
    `exists_balanceEqualSubarrays`.
-/

public section

namespace Papers.arxiv_2509_01240

section SwapIntermediateValue

/-- Advancing the prefix-swap length from $t$ to $t + 1$ replaces position $t$ of the first
vector by position $t$ of the second vector, changing the Hamming weight by $-1$, $0$, or $+1$. -/
theorem hammingNorm_swapPrefix_succ_eq {n t : ℕ} (ht : t < n)
    (y z : Fin n → ZMod 2) :
    (hammingNorm (swapPrefix (t + 1) y z) : ℤ) + (if y ⟨t, ht⟩ = 0 then 0 else 1) =
      (hammingNorm (swapPrefix t y z) : ℤ) + (if z ⟨t, ht⟩ = 0 then 0 else 1) := by
  classical
  simp only [hammingNorm, Finset.card_filter]
  push_cast
  have hsplit : ∀ f : Fin n → ℤ,
      ∑ i : Fin n, f i = f ⟨t, ht⟩ + ∑ i ∈ Finset.univ.erase ⟨t, ht⟩, f i := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨t, ht⟩)]
  rw [hsplit (fun i ↦ if swapPrefix (t + 1) y z i ≠ 0 then 1 else 0),
    hsplit (fun i ↦ if swapPrefix t y z i ≠ 0 then 1 else 0)]
  have h1 : swapPrefix (t + 1) y z ⟨t, ht⟩ = z ⟨t, ht⟩ :=
    swapPrefix_apply_lt y z (Nat.lt_succ_self t)
  have h2 : swapPrefix t y z ⟨t, ht⟩ = y ⟨t, ht⟩ :=
    swapPrefix_apply_ge y z le_rfl
  have hrest :
      (∑ i ∈ Finset.univ.erase ⟨t, ht⟩,
        if swapPrefix (t + 1) y z i ≠ 0 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.univ.erase ⟨t, ht⟩,
        if swapPrefix t y z i ≠ 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.val ≠ t := fun h ↦
      (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hlt : i.val < t
    · have hlt1 : i.val < t + 1 := Nat.lt_succ_of_lt hlt
      rw [swapPrefix_apply_lt y z hlt1, swapPrefix_apply_lt y z hlt]
    · have hgt : t + 1 ≤ i.val := by omega
      have hge : t ≤ i.val := by omega
      rw [swapPrefix_apply_ge y z hgt, swapPrefix_apply_ge y z hge]
  simp only [h1, h2]
  rw [hrest]
  by_cases hy0 : y ⟨t, ht⟩ = 0 <;> by_cases hz0 : z ⟨t, ht⟩ = 0 <;> simp [hy0, hz0]; ring

/-- Single-step variation bound
$|\mathrm{wt}(\mathrm{Swap}_{t+1}(y, z)) - \mathrm{wt}(\mathrm{Swap}_t(y, z))| \le 1$. -/
theorem hammingNorm_swapPrefix_succ_le_and_ge {n t : ℕ} (ht : t < n)
    (y z : Fin n → ZMod 2) :
    hammingNorm (swapPrefix (t + 1) y z) ≤ hammingNorm (swapPrefix t y z) + 1 ∧
      hammingNorm (swapPrefix t y z) ≤ hammingNorm (swapPrefix (t + 1) y z) + 1 := by
  have heq := hammingNorm_swapPrefix_succ_eq ht y z
  split_ifs at heq <;> omega

/-- Discrete intermediate value property along $0 \le t_1 \le t_2 \le n$: if a sequence
$w : \mathbb{N} \to \mathbb{N}$ changes by at most $1$ at each step and
$\alpha \le \gamma \le \beta$ with $w(t_1) = \alpha$, $w(t_2) = \beta$,
then some $t \in [t_1, t_2]$ attains $w(t) = \gamma$. -/
private theorem discrete_ivt_up {w : ℕ → ℕ} {t₁ t₂ γ : ℕ}
    (hle : t₁ ≤ t₂)
    (hstep : ∀ t, t₁ ≤ t → t < t₂ → w (t + 1) ≤ w t + 1)
    (hlo : w t₁ ≤ γ) (hhi : γ ≤ w t₂) :
    ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ w t = γ := by
  induction t₂, hle using Nat.le_induction generalizing γ with
  | base =>
    exact ⟨t₁, le_rfl, le_rfl, Nat.le_antisymm hlo hhi⟩
  | succ k hk ih =>
    by_cases hkγ : γ ≤ w k
    · rcases ih (fun t ht1 ht2 ↦ hstep t ht1 (Nat.lt_succ_of_lt ht2)) hlo hkγ with
        ⟨t, ht1, ht2, hwt⟩
      exact ⟨t, ht1, Nat.le_succ_of_le ht2, hwt⟩
    · have hlt : w k < γ := Nat.lt_of_not_ge hkγ
      have h1 : w (k + 1) ≤ w k + 1 := hstep k hk (Nat.lt_succ_self k)
      have heq : w (k + 1) = γ := by omega
      exact ⟨k + 1, Nat.le_succ_of_le hk, le_rfl, heq⟩

/-- Descending discrete intermediate value property along $t_1 \le t_2$. -/
private theorem discrete_ivt_down {w : ℕ → ℕ} {t₁ t₂ γ : ℕ}
    (hle : t₁ ≤ t₂)
    (hstep : ∀ t, t₁ ≤ t → t < t₂ → w t ≤ w (t + 1) + 1)
    (hhi : γ ≤ w t₁) (hlo : w t₂ ≤ γ) :
    ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ w t = γ := by
  induction t₂, hle using Nat.le_induction generalizing γ with
  | base =>
    exact ⟨t₁, le_rfl, le_rfl, Nat.le_antisymm hlo hhi⟩
  | succ k hk ih =>
    by_cases hkγ : w k ≤ γ
    · rcases ih (fun t ht1 ht2 ↦ hstep t ht1 (Nat.lt_succ_of_lt ht2)) hhi hkγ with
        ⟨t, ht1, ht2, hwt⟩
      exact ⟨t, ht1, Nat.le_succ_of_le ht2, hwt⟩
    · have hgt : γ < w k := Nat.lt_of_not_ge hkγ
      have h1 : w k ≤ w (k + 1) + 1 := hstep k hk (Nat.lt_succ_self k)
      have heq : w (k + 1) = γ := by omega
      exact ⟨k + 1, Nat.le_succ_of_le hk, le_rfl, heq⟩

/-- **Lemma 1** (`\label{swap}`): For any $t_1, t_2 \le n$ with
$\mathrm{wt}(\mathrm{Swap}_{t_1}(\mathbf{y}, \mathbf{z})) = \alpha < \beta =
\mathrm{wt}(\mathrm{Swap}_{t_2}(\mathbf{y}, \mathbf{z}))$ and any integer
$\gamma \in [\alpha, \beta]$, there exists an index $t$ between $t_1$ and $t_2$ such that
$\mathrm{wt}(\mathrm{Swap}_t(\mathbf{y}, \mathbf{z})) = \gamma$. -/
theorem exists_hammingNorm_swapPrefix_eq {n t₁ t₂ α β γ : ℕ}
    (ht₁ : t₁ ≤ n) (ht₂ : t₂ ≤ n)
    (y z : Fin n → ZMod 2)
    (hα : hammingNorm (swapPrefix t₁ y z) = α)
    (hβ : hammingNorm (swapPrefix t₂ y z) = β)
    (_hαβ : α < β) (hγ₁ : α ≤ γ) (hγ₂ : γ ≤ β) :
    ∃ t, min t₁ t₂ ≤ t ∧ t ≤ max t₁ t₂ ∧ hammingNorm (swapPrefix t y z) = γ := by
  by_cases hle : t₁ ≤ t₂
  · rw [min_eq_left hle, max_eq_right hle]
    refine discrete_ivt_up hle ?_ (hα ▸ hγ₁) (hβ ▸ hγ₂)
    intro t _ ht2
    exact (hammingNorm_swapPrefix_succ_le_and_ge (Nat.lt_of_lt_of_le ht2 ht₂) y z).1
  · have hge : t₂ ≤ t₁ := Nat.le_of_not_ge hle
    rw [min_eq_right hge, max_eq_left hge]
    refine discrete_ivt_down hge ?_ (by rw [hβ]; exact hγ₂) (by rw [hα]; exact hγ₁)
    intro t _ ht1
    exact (hammingNorm_swapPrefix_succ_le_and_ge (Nat.lt_of_lt_of_le ht1 ht₁) y z).2

end SwapIntermediateValue

section MainLemma

/-- Helper relating `hammingNorm z < α` to `hammingNorm z ≤ ⌊α⌋`. -/
private theorem int_hammingNorm_le_floor_of_lt {n : ℕ} {α : ℝ} (z : Fin n → ZMod 2)
    (hz : (hammingNorm z : ℝ) < α) :
    (hammingNorm z : ℤ) ≤ Int.floor α := by
  by_contra hcon
  push Not at hcon
  have h1 : (Int.floor α + 1 : ℤ) ≤ (hammingNorm z : ℤ) := hcon
  have h2 : ((Int.floor α + 1 : ℤ) : ℝ) ≤ (hammingNorm z : ℝ) := by
    simpa using (Int.cast_le (R := ℝ)).mpr h1
  have h3 : α < ((Int.floor α + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one α
  linarith

/-- Helper relating `α < hammingNorm y` to `⌊α⌋ < hammingNorm y`. -/
private theorem floor_lt_int_hammingNorm_of_lt {n : ℕ} {α : ℝ} (y : Fin n → ZMod 2)
    (hy : α < (hammingNorm y : ℝ)) :
    Int.floor α < (hammingNorm y : ℤ) := by
  have hfloor_lt_y : ((Int.floor α : ℤ) : ℝ) < ((hammingNorm y : ℤ) : ℝ) := by
    simpa using lt_of_le_of_lt (Int.floor_le α) hy
  exact Int.cast_lt.mp hfloor_lt_y

/-- Existence of a minimal index $t \in [1, n]$ achieving weight $\lfloor \alpha \rfloor + 1$
together with the bit-$1$ witness at position $t$ (**Lemma 2(i)**, `\label{main_lemma}`).
Note: `t` uses 1-based indexing in `1 ≤ t ≤ n`, so the $t$-th coordinate is `⟨t - 1, _⟩`. -/
theorem exists_minimal_swapPrefix_ceil {n : ℕ} {α : ℝ}
    (_hn : 0 < n) (y z : Fin n → ZMod 2)
    (hy : α < (hammingNorm y : ℝ)) (hz : (hammingNorm z : ℝ) < α) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
      hammingNorm (swapPrefix t z y) = Int.toNat (Int.floor α) + 1 ∧
      (∀ t' : ℕ, t' < t → hammingNorm (swapPrefix t' z y) ≠ Int.toNat (Int.floor α) + 1) ∧
      ∃ ht : t - 1 < n, swapPrefix t z y ⟨t - 1, ht⟩ = 1 := by
  classical
  have hz_le_floor := int_hammingNorm_le_floor_of_lt z hz
  have hfloor_nonneg : 0 ≤ Int.floor α := le_trans (Nat.cast_nonneg _) hz_le_floor
  let target : ℕ := Int.toNat (Int.floor α) + 1
  have hz_lt_target : hammingNorm z < target := by
    omega
  have hy_ge_target : target ≤ hammingNorm y := by
    have hfl := floor_lt_int_hammingNorm_of_lt y hy
    omega
  have hex : ∃ t, 0 ≤ t ∧ t ≤ n ∧ hammingNorm (swapPrefix t z y) = target := by
    rcases exists_hammingNorm_swapPrefix_eq (Nat.zero_le n) le_rfl z y
      (by simp) (by simp) (lt_of_lt_of_le hz_lt_target hy_ge_target)
      (Nat.le_of_lt hz_lt_target) hy_ge_target with ⟨t, ht1, ht2, hwt⟩
    rw [min_eq_left (Nat.zero_le n)] at ht1
    rw [max_eq_right (Nat.zero_le n)] at ht2
    exact ⟨t, ht1, ht2, hwt⟩
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun t ↦ hammingNorm (swapPrefix t z y) = target
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨t, _, ht2, hwt⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht2), hwt⟩⟩
  let t := S.min' hS_ne
  have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
  have ht_le_n : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_wt : hammingNorm (swapPrefix t z y) = target := (Finset.mem_filter.mp ht_mem).2
  have ht_min : ∀ t', t' < t → hammingNorm (swapPrefix t' z y) ≠ target := by
    intro t' ht' heq
    have ht'_mem : t' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_of_lt ht') ht_le_n)), heq⟩
    exact absurd (Finset.min'_le S t' ht'_mem) (Nat.not_le.mpr ht')
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have heq0 : t = 0 := by omega
    rw [heq0, swapPrefix_zero] at ht_wt
    omega
  have ht1_lt : t - 1 < n := by omega
  have hbit : swapPrefix t z y ⟨t - 1, ht1_lt⟩ = 1 := by
    by_contra hne1
    have h0 : swapPrefix t z y ⟨t - 1, ht1_lt⟩ = 0 := by
      generalize swapPrefix t z y ⟨t - 1, ht1_lt⟩ = b at hne1 ⊢
      fin_cases b
      · rfl
      · exact absurd rfl hne1
    have hy_t : y ⟨t - 1, ht1_lt⟩ = 0 := by
      have happly := swapPrefix_apply_lt z y (t := t) (i := ⟨t - 1, ht1_lt⟩) (by simp; omega)
      simpa [happly] using h0
    have heq_step := hammingNorm_swapPrefix_succ_eq ht1_lt z y
    have ht_succ : t - 1 + 1 = t := by omega
    rw [ht_succ] at heq_step
    by_cases hz_t : z ⟨t - 1, ht1_lt⟩ = 0
    · have hwt_prev : hammingNorm (swapPrefix (t - 1) z y) = target := by
        simp only [hz_t, hy_t, ↓reduceIte, add_zero] at heq_step
        omega
      exact ht_min (t - 1) (by omega) hwt_prev
    · have hwt_prev : hammingNorm (swapPrefix (t - 1) z y) = target + 1 := by
        simp only [hz_t, hy_t, ↓reduceIte, add_zero] at heq_step
        omega
      have hex_prev : ∃ t', 0 ≤ t' ∧ t' ≤ t - 1 ∧ hammingNorm (swapPrefix t' z y) = target := by
        rcases exists_hammingNorm_swapPrefix_eq (Nat.zero_le n) (by omega : t - 1 ≤ n) z y
          (by simp) hwt_prev (by omega) (Nat.le_of_lt hz_lt_target) (by omega) with
          ⟨t', ht'1, ht'2, hwt'⟩
        rw [min_eq_left (Nat.zero_le _)] at ht'1
        rw [max_eq_right (Nat.zero_le _)] at ht'2
        exact ⟨t', ht'1, ht'2, hwt'⟩
      rcases hex_prev with ⟨t', _, ht'2, hwt'⟩
      exact ht_min t' (by omega) hwt'
  exact ⟨t, ht_pos, ht_le_n, ht_wt, ht_min, ht1_lt, hbit⟩

/-- Existence of a minimal index $t \in [1, n]$ achieving weight $\lfloor \alpha \rfloor$ for
$\mathrm{Swap}_t(\mathbf{y}, \mathbf{z})$, together with the bit-$1$ witness at position $t$ of
$\mathrm{Swap}_t(\mathbf{z}, \mathbf{y})$ (equivalently $y_t = 1$)
(**Lemma 2(ii)**, `\label{main_lemma}`). -/
theorem exists_minimal_swapPrefix_floor {n : ℕ} {α : ℝ}
    (_hn : 0 < n) (y z : Fin n → ZMod 2)
    (hy : α < (hammingNorm y : ℝ)) (hz : (hammingNorm z : ℝ) < α) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
      hammingNorm (swapPrefix t y z) = Int.toNat (Int.floor α) ∧
      (∀ t' : ℕ, t' < t → hammingNorm (swapPrefix t' y z) ≠ Int.toNat (Int.floor α)) ∧
      ∃ ht : t - 1 < n, swapPrefix t z y ⟨t - 1, ht⟩ = 1 := by
  classical
  have hz_le_floor := int_hammingNorm_le_floor_of_lt z hz
  have hfloor_nonneg : 0 ≤ Int.floor α := le_trans (Nat.cast_nonneg _) hz_le_floor
  let target : ℕ := Int.toNat (Int.floor α)
  have hz_le_target : hammingNorm z ≤ target := by omega
  have hy_gt_target : target < hammingNorm y := by
    have hfl := floor_lt_int_hammingNorm_of_lt y hy
    omega
  have hex : ∃ t, 0 ≤ t ∧ t ≤ n ∧ hammingNorm (swapPrefix t y z) = target := by
    rcases exists_hammingNorm_swapPrefix_eq le_rfl (Nat.zero_le n) y z
      (by simp) (by simp) (lt_of_le_of_lt hz_le_target hy_gt_target)
      hz_le_target (Nat.le_of_lt hy_gt_target) with ⟨t, ht1, ht2, hwt⟩
    rw [min_eq_right (Nat.zero_le n)] at ht1
    rw [max_eq_left (Nat.zero_le n)] at ht2
    exact ⟨t, ht1, ht2, hwt⟩
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun t ↦ hammingNorm (swapPrefix t y z) = target
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨t, _, ht2, hwt⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht2), hwt⟩⟩
  let t := S.min' hS_ne
  have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
  have ht_le_n : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_wt : hammingNorm (swapPrefix t y z) = target := (Finset.mem_filter.mp ht_mem).2
  have ht_min : ∀ t', t' < t → hammingNorm (swapPrefix t' y z) ≠ target := by
    intro t' ht' heq
    have ht'_mem : t' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_of_lt ht') ht_le_n)), heq⟩
    exact absurd (Finset.min'_le S t' ht'_mem) (Nat.not_le.mpr ht')
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have heq0 : t = 0 := by omega
    rw [heq0, swapPrefix_zero] at ht_wt
    omega
  have ht1_lt : t - 1 < n := by omega
  have hbit : swapPrefix t z y ⟨t - 1, ht1_lt⟩ = 1 := by
    by_contra hne1
    have h0 : swapPrefix t z y ⟨t - 1, ht1_lt⟩ = 0 := by
      generalize swapPrefix t z y ⟨t - 1, ht1_lt⟩ = b at hne1 ⊢
      fin_cases b
      · rfl
      · exact absurd rfl hne1
    have hy_t : y ⟨t - 1, ht1_lt⟩ = 0 := by
      have happly := swapPrefix_apply_lt z y (t := t) (i := ⟨t - 1, ht1_lt⟩) (by simp; omega)
      simpa [happly] using h0
    have heq_step := hammingNorm_swapPrefix_succ_eq ht1_lt y z
    have ht_succ : t - 1 + 1 = t := by omega
    rw [ht_succ] at heq_step
    by_cases hz_t : z ⟨t - 1, ht1_lt⟩ = 0
    · have hwt_prev : hammingNorm (swapPrefix (t - 1) y z) = target := by
        simp only [hz_t, hy_t, ↓reduceIte, add_zero] at heq_step
        omega
      exact ht_min (t - 1) (by omega) hwt_prev
    · have hwt_prev : hammingNorm (swapPrefix (t - 1) y z) = target - 1 := by
        simp only [hz_t, hy_t, ↓reduceIte, add_zero] at heq_step
        omega
      have hex_prev : ∃ t', 0 ≤ t' ∧ t' ≤ t - 1 ∧ hammingNorm (swapPrefix t' y z) = target := by
        rcases exists_hammingNorm_swapPrefix_eq (by omega : t - 1 ≤ n) (Nat.zero_le n) y z
          hwt_prev (by simp) (by omega) (by omega) (Nat.le_of_lt hy_gt_target) with
          ⟨t', ht'1, ht'2, hwt'⟩
        rw [min_eq_right (Nat.zero_le _)] at ht'1
        rw [max_eq_left (Nat.zero_le _)] at ht'2
        exact ⟨t', ht'1, ht'2, hwt'⟩
      rcases hex_prev with ⟨t', _, ht'2, hwt'⟩
      exact ht_min t' (by omega) hwt'
  exact ⟨t, ht_pos, ht_le_n, ht_wt, ht_min, ht1_lt, hbit⟩

end MainLemma

section MatrixColumnSwap

/-- Prefix-swap of two $m \times N$ matrices along the column-major flattening order.
Swapping $t$ bits exchanges the first $t$ entries in column-major order while preserving the weight
of every row. -/
def swapMatrixCols {m N : ℕ} (t : ℕ) (L R : Matrix (Fin m) (Fin N) (ZMod 2)) :
    Matrix (Fin m) (Fin N) (ZMod 2) :=
  (colMajorFlattenEquiv m N).symm
    (swapPrefix t (colMajorFlattenEquiv m N L) (colMajorFlattenEquiv m N R))

/-- Unfolding lemma for `swapMatrixCols`. -/
theorem swapMatrixCols_def {m N : ℕ} (t : ℕ) (L R : Matrix (Fin m) (Fin N) (ZMod 2)) :
    swapMatrixCols t L R = (colMajorFlattenEquiv m N).symm
      (swapPrefix t (colMajorFlattenEquiv m N L) (colMajorFlattenEquiv m N R)) := by
  unfold swapMatrixCols
  rfl

/-- Elementwise characterization of `swapMatrixCols`: coordinate $(i, j)$ has column-major linear
index $j \cdot m + i$, so it comes from $R$ iff $j \cdot m + i < t$, and from $L$ otherwise. -/
@[simp]
theorem swapMatrixCols_apply {m N : ℕ} (t : ℕ) (L R : Matrix (Fin m) (Fin N) (ZMod 2))
    (i : Fin m) (j : Fin N) :
    swapMatrixCols t L R i j = if j.val * m + i.val < t then R i j else L i j := by
  rw [swapMatrixCols_def, colMajorFlattenEquiv_symm_apply]
  have hval : (Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j, i))).val = j.val * m + i.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  by_cases h : j.val * m + i.val < t
  · rw [swapPrefix_apply_lt _ _ (by omega), ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    simp
  · rw [swapPrefix_apply_ge _ _ (by omega), ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    simp

/-- Swapping $0$ bits leaves the first matrix unchanged. -/
@[simp]
theorem swapMatrixCols_zero {m N : ℕ} (L R : Matrix (Fin m) (Fin N) (ZMod 2)) :
    swapMatrixCols 0 L R = L := by
  ext i j
  simp

/-- Simultaneous column-major prefix swapping is an involution. -/
@[simp]
theorem swapMatrixCols_swapMatrixCols {m N : ℕ} (t : ℕ)
    (L R : Matrix (Fin m) (Fin N) (ZMod 2)) :
    swapMatrixCols t (swapMatrixCols t L R) (swapMatrixCols t R L) = L := by
  ext i j
  by_cases h : j.val * m + i.val < t <;> simp [h]

/-- Array weight of `swapMatrixCols t L R` equals `hammingNorm (swapPrefix t ...)`. -/
theorem arrayWeight_swapMatrixCols {m N : ℕ} (t : ℕ) (L R : Matrix (Fin m) (Fin N) (ZMod 2)) :
    arrayWeight (swapMatrixCols t L R) =
      hammingNorm (swapPrefix t (colMajorFlattenEquiv m N L) (colMajorFlattenEquiv m N R)) := by
  rw [arrayWeight_eq_hammingNorm_colMajor, swapMatrixCols_def, Equiv.apply_symm_apply]

/-- Swapping bits between $L$ and $R$ preserves the sum of weights in every row $i$. -/
theorem hammingNorm_row_swapMatrixCols_add {m N : ℕ} (t : ℕ)
    (L R : Matrix (Fin m) (Fin N) (ZMod 2)) (i : Fin m) :
    hammingNorm (swapMatrixCols t L R i) + hammingNorm (swapMatrixCols t R L i) =
      hammingNorm (L i) + hammingNorm (R i) := by
  classical
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j.val * m + i.val < t
  · rw [swapMatrixCols_apply, swapMatrixCols_apply,
      ite_eq_left_iff.mpr fun h' ↦ absurd h h', ite_eq_left_iff.mpr fun h' ↦ absurd h h',
      Nat.add_comm]
  · rw [swapMatrixCols_apply, swapMatrixCols_apply,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Linear column-major row index `(t - 1) % m` for $1$-based position `t` ($1 \le t \le m N$). -/
def colMajorRow {m N : ℕ} (hm : 0 < m) (t : ℕ) (_ht : 1 ≤ t) (_ht' : t ≤ m * N) : Fin m :=
  ⟨(t - 1) % m, Nat.mod_lt (t - 1) hm⟩

/-- Linear column-major column index `(t - 1) / m` for $1$-based position `t`
($1 \le t \le m N$). -/
def colMajorCol {m N : ℕ} (hm : 0 < m) (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ m * N) : Fin N :=
  ⟨(t - 1) / m, by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hlt : t - 1 < m * N := by omega
    linarith [Nat.mul_comm N m]⟩

/-- The column-major index `(colMajorCol, colMajorRow)` reproduces `t - 1`. -/
theorem colMajorCol_mul_add_colMajorRow {m N : ℕ} (hm : 0 < m) (t : ℕ)
    (ht : 1 ≤ t) (ht' : t ≤ m * N) :
    (colMajorCol hm t ht ht').val * m + (colMajorRow hm t ht ht').val = t - 1 := by
  simp only [colMajorCol, colMajorRow]
  have hdiv := Nat.div_add_mod (t - 1) m
  nlinarith [Nat.mul_comm ((t - 1) / m) m]

/-- Flipping a single entry $(i_0, j_0)$ of a matrix $M$ from $1$ to $0$. -/
def flipBitAt {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2)) (i₀ : Fin m) (j₀ : Fin N) :
    Matrix (Fin m) (Fin N) (ZMod 2) :=
  fun i j ↦ if i = i₀ ∧ j = j₀ then 0 else M i j

/-- Restoring a single entry $(i_0, j_0)$ of a matrix $M$ back to $1$. -/
def restoreBitOneAt {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2)) (i₀ : Fin m) (j₀ : Fin N) :
    Matrix (Fin m) (Fin N) (ZMod 2) :=
  fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else M i j

/-- Evaluation lemma for `restoreBitOneAt`. -/
@[simp]
theorem restoreBitOneAt_apply {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2))
    (i₀ i : Fin m) (j₀ j : Fin N) :
    restoreBitOneAt M i₀ j₀ i j = if i = i₀ ∧ j = j₀ then 1 else M i j := by
  unfold restoreBitOneAt
  rfl

/-- Evaluation of `colMajorRow`. -/
@[simp]
theorem colMajorRow_val {m N : ℕ} (hm : 0 < m) (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ m * N) :
    (colMajorRow hm t ht ht').val = (t - 1) % m := by
  unfold colMajorRow
  rfl

/-- Evaluation of `colMajorCol`. -/
@[simp]
theorem colMajorCol_val {m N : ℕ} (hm : 0 < m) (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ m * N) :
    (colMajorCol hm t ht ht').val = (t - 1) / m := by
  unfold colMajorCol
  rfl

/-- If $M_{i_0 j_0} = 1$, then `restoreBitOneAt (flipBitAt M i₀ j₀) i₀ j₀ = M`. -/
theorem restoreBitOneAt_flipBitAt {m N : ℕ} {M : Matrix (Fin m) (Fin N) (ZMod 2)}
    {i₀ : Fin m} {j₀ : Fin N} (h1 : M i₀ j₀ = 1) :
    restoreBitOneAt (flipBitAt M i₀ j₀) i₀ j₀ = M := by
  ext i j
  by_cases h : i = i₀ ∧ j = j₀
  · rcases h with ⟨rfl, rfl⟩
    simp [restoreBitOneAt, h1]
  · simp [restoreBitOneAt, flipBitAt, h]

/-- Flipping a `1` entry to `0` decreases the array weight by $1$. -/
theorem arrayWeight_flipBitAt_eq_sub_one {m N : ℕ} {M : Matrix (Fin m) (Fin N) (ZMod 2)}
    {i₀ : Fin m} {j₀ : Fin N} (h1 : M i₀ j₀ = 1) :
    arrayWeight (flipBitAt M i₀ j₀) + 1 = arrayWeight M := by
  classical
  rw [arrayWeight_eq_sum_rows, arrayWeight_eq_sum_rows]
  have hsum_rows :
      ∑ i : Fin m, hammingNorm (M i) =
        hammingNorm (M i₀) + ∑ i ∈ Finset.univ.erase i₀, hammingNorm (M i) :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ hammingNorm (M i)) (Finset.mem_univ i₀)).symm
  have hsum_flip :
      ∑ i : Fin m, hammingNorm (flipBitAt M i₀ j₀ i) =
        hammingNorm (flipBitAt M i₀ j₀ i₀) +
          ∑ i ∈ Finset.univ.erase i₀, hammingNorm (flipBitAt M i₀ j₀ i) :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ hammingNorm (flipBitAt M i₀ j₀ i))
      (Finset.mem_univ i₀)).symm
  have hrest :
      (∑ i ∈ Finset.univ.erase i₀, hammingNorm (flipBitAt M i₀ j₀ i)) =
        ∑ i ∈ Finset.univ.erase i₀, hammingNorm (M i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    congr 1
    ext j
    simp [flipBitAt, hne]
  have hrow0 : hammingNorm (flipBitAt M i₀ j₀ i₀) + 1 = hammingNorm (M i₀) := by
    simp only [hammingNorm, Finset.card_filter]
    have hr1 :
        ∑ j : Fin N, (if M i₀ j ≠ 0 then 1 else 0) =
          (if M i₀ j₀ ≠ 0 then 1 else 0) +
            ∑ j ∈ Finset.univ.erase j₀, (if M i₀ j ≠ 0 then 1 else 0) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ if M i₀ j ≠ 0 then 1 else 0)
        (Finset.mem_univ j₀)).symm
    have hr2 :
        ∑ j : Fin N, (if flipBitAt M i₀ j₀ i₀ j ≠ 0 then 1 else 0) =
          (if flipBitAt M i₀ j₀ i₀ j₀ ≠ 0 then 1 else 0) +
            ∑ j ∈ Finset.univ.erase j₀, (if flipBitAt M i₀ j₀ i₀ j ≠ 0 then 1 else 0) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ if flipBitAt M i₀ j₀ i₀ j ≠ 0 then 1 else 0)
        (Finset.mem_univ j₀)).symm
    have hrest_j :
        (∑ j ∈ Finset.univ.erase j₀, (if flipBitAt M i₀ j₀ i₀ j ≠ 0 then 1 else 0)) =
          ∑ j ∈ Finset.univ.erase j₀, (if M i₀ j ≠ 0 then 1 else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [flipBitAt, hne]
    rw [hr1, hr2, hrest_j]
    have hm1 : (if M i₀ j₀ ≠ 0 then 1 else 0) = 1 := by rw [h1]; decide
    have hm2 : (if flipBitAt M i₀ j₀ i₀ j₀ ≠ 0 then 1 else 0) = 0 := by simp [flipBitAt]
    rw [hm1, hm2]
    omega
  rw [hsum_rows, hsum_flip, hrest, ← hrow0]
  omega

/-- Flipping an entry from `1` to `0` does not increase the Hamming weight of any row. -/
theorem hammingNorm_row_flipBitAt_le {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2))
    (i₀ : Fin m) (j₀ : Fin N) (i : Fin m) :
    hammingNorm (flipBitAt M i₀ j₀ i) ≤ hammingNorm (M i) := by
  classical
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h : i = i₀ ∧ j = j₀
  · simp [flipBitAt, h]
  · simp [flipBitAt, h]

/-- Restoring a flipped bit from `0` to `1` increases the row weight by at most $1$. -/
theorem hammingNorm_row_restoreBitOneAt_le {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2))
    (i₀ : Fin m) (j₀ : Fin N) (i : Fin m) :
    hammingNorm (restoreBitOneAt M i₀ j₀ i) ≤ hammingNorm (M i) + 1 := by
  classical
  simp only [hammingNorm, Finset.card_filter]
  have hr1 :
      ∑ j : Fin N, (if restoreBitOneAt M i₀ j₀ i j ≠ 0 then 1 else 0) =
        (if restoreBitOneAt M i₀ j₀ i j₀ ≠ 0 then 1 else 0) +
          ∑ j ∈ Finset.univ.erase j₀, (if restoreBitOneAt M i₀ j₀ i j ≠ 0 then 1 else 0) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ if restoreBitOneAt M i₀ j₀ i j ≠ 0 then 1 else 0)
      (Finset.mem_univ j₀)).symm
  have hr2 :
      ∑ j : Fin N, (if M i j ≠ 0 then 1 else 0) =
        (if M i j₀ ≠ 0 then 1 else 0) +
          ∑ j ∈ Finset.univ.erase j₀, (if M i j ≠ 0 then 1 else 0) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ if M i j ≠ 0 then 1 else 0)
      (Finset.mem_univ j₀)).symm
  have hrest :
      (∑ j ∈ Finset.univ.erase j₀, (if restoreBitOneAt M i₀ j₀ i j ≠ 0 then 1 else 0)) =
        ∑ j ∈ Finset.univ.erase j₀, (if M i j ≠ 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [restoreBitOneAt, hne]
  rw [hr1, hr2, hrest]
  split_ifs <;> omega

/-- Balanced pair recovery operation for two $m \times N$ matrices (Section 3.2, Case 1).
Given `(t, τ)` and `(L', R')`, if `τ = 0` returns `(L', R')`; if `1 ≤ t ≤ m N` and
`τ ∈ {1, 2}`, restores the flipped `1` at the $t$-th column-major coordinate of `L'` or `R'`
and swaps the first $t$ column-major bits back. -/
def unbalanceEqualSubarrays {m N : ℕ} (hm : 0 < m) (t : ℕ) (τ : Fin 3)
    (L' R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    Matrix (Fin m) (Fin N) (ZMod 2) × Matrix (Fin m) (Fin N) (ZMod 2) :=
  if h1 : 1 ≤ t ∧ t ≤ m * N then
    let i₀ : Fin m := colMajorRow hm t h1.1 h1.2
    let j₀ : Fin N := colMajorCol hm t h1.1 h1.2
    if τ = 1 then
      let Lrest := restoreBitOneAt L' i₀ j₀
      (swapMatrixCols t Lrest R', swapMatrixCols t R' Lrest)
    else if τ = 2 then
      let Rrest := restoreBitOneAt R' i₀ j₀
      (swapMatrixCols t L' Rrest, swapMatrixCols t Rrest L')
    else
      (swapMatrixCols t L' R', swapMatrixCols t R' L')
  else
    (L', R')

/-- Unfolding lemma for `unbalanceEqualSubarrays` when `t = 0` and `τ = 0`. -/
@[simp]
theorem unbalanceEqualSubarrays_zero {m N : ℕ} (hm : 0 < m)
    (L' R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    unbalanceEqualSubarrays hm 0 0 L' R' = (L', R') := by
  simp [unbalanceEqualSubarrays]

/-- Unfolding lemma for `unbalanceEqualSubarrays` when `τ = 0` and `t ≤ m * N`. -/
theorem unbalanceEqualSubarrays_tau_zero {m N : ℕ} (hm : 0 < m) (t : ℕ) (htn : t ≤ m * N)
    (L' R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    unbalanceEqualSubarrays hm t 0 L' R' =
      (swapMatrixCols t L' R', swapMatrixCols t R' L') := by
  unfold unbalanceEqualSubarrays
  by_cases ht1 : 1 ≤ t
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    rw [dite_eq_left_of_eq_true (eq_true (⟨ht1, htn⟩ : 1 ≤ t ∧ t ≤ m * N))]
    simp only [h01, h02, ↓reduceIte]
  · have ht0 : t = 0 := by omega
    subst ht0
    simp [swapMatrixCols_zero]

/-- Unfolding lemma for `unbalanceEqualSubarrays` when `τ = 2` and `1 ≤ t ≤ m * N`. -/
theorem unbalanceEqualSubarrays_tau_two {m N : ℕ} (hm : 0 < m) (t : ℕ)
    (ht1 : 1 ≤ t) (htn : t ≤ m * N) (L' R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    unbalanceEqualSubarrays hm t 2 L' R' =
      let i₀ := colMajorRow hm t ht1 htn
      let j₀ := colMajorCol hm t ht1 htn
      let Rrest := restoreBitOneAt R' i₀ j₀
      (swapMatrixCols t L' Rrest, swapMatrixCols t Rrest L') := by
  unfold unbalanceEqualSubarrays
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [dite_eq_left_of_eq_true (eq_true (⟨ht1, htn⟩ : 1 ≤ t ∧ t ≤ m * N))]
  simp only [h21, ↓reduceIte]

/-- `unbalanceEqualSubarrays` recovers `(L, R)` whenever `(t, τ, L', R')` arises from either the
no-op branch (`τ = 0, t = 0`) or the swap-and-flip branch (`τ = 1` or `τ = 2`) with the flipped
entry originally equal to `1`. -/
theorem unbalanceEqualSubarrays_correct {m N : ℕ} (hm : 0 < m) (t : ℕ) (τ : Fin 3)
    (L R L' R' : Matrix (Fin m) (Fin N) (ZMod 2))
    (h : (t = 0 ∧ τ = 0 ∧ L' = L ∧ R' = R) ∨
      (∃ ht : 1 ≤ t, ∃ htn : t ≤ m * N,
        (τ = 1 ∧ swapMatrixCols t L R (colMajorRow hm t ht htn)
            (colMajorCol hm t ht htn) = 1 ∧
          L' = flipBitAt (swapMatrixCols t L R) (colMajorRow hm t ht htn)
            (colMajorCol hm t ht htn) ∧
          R' = swapMatrixCols t R L) ∨
        (τ = 2 ∧ swapMatrixCols t R L (colMajorRow hm t ht htn)
            (colMajorCol hm t ht htn) = 1 ∧
          L' = swapMatrixCols t L R ∧
          R' = flipBitAt (swapMatrixCols t R L) (colMajorRow hm t ht htn)
            (colMajorCol hm t ht htn)))) :
    unbalanceEqualSubarrays hm t τ L' R' = (L, R) := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨ht, htn, h1 | h2⟩
  · simp [unbalanceEqualSubarrays]
  · rcases h1 with ⟨rfl, hbit, rfl, rfl⟩
    have hinv : restoreBitOneAt
        (flipBitAt (swapMatrixCols t L R) (colMajorRow hm t ht htn)
          (colMajorCol hm t ht htn))
        (colMajorRow hm t ht htn) (colMajorCol hm t ht htn) = swapMatrixCols t L R :=
      restoreBitOneAt_flipBitAt hbit
    simp only [unbalanceEqualSubarrays, ht, htn, and_self, ↓reduceDIte, ↓reduceIte, hinv,
      swapMatrixCols_swapMatrixCols]
  · rcases h2 with ⟨rfl, hbit, rfl, rfl⟩
    have hinv : restoreBitOneAt
        (flipBitAt (swapMatrixCols t R L) (colMajorRow hm t ht htn)
          (colMajorCol hm t ht htn))
        (colMajorRow hm t ht htn) (colMajorCol hm t ht htn) = swapMatrixCols t R L :=
      restoreBitOneAt_flipBitAt hbit
    have hne : (2 : Fin 3) ≠ 1 := by decide
    simp only [unbalanceEqualSubarrays, ht, htn, and_self, ↓reduceDIte, hne, ↓reduceIte, hinv,
      swapMatrixCols_swapMatrixCols]

/-- Helper bound `⌊2 * x⌋.toNat ≤ 2 * ⌊x⌋.toNat + 1` for `x > 0`. -/
private theorem floor_two_mul_toNat_le {x : ℝ} (hx : 0 ≤ x) :
    Int.toNat (Int.floor (2 * x)) ≤ 2 * Int.toNat (Int.floor x) + 1 := by
  have hlt2 : ((Int.floor (2 * x) : ℤ) : ℝ) < ((2 * Int.floor x + 2 : ℤ) : ℝ) := by
    have h1 := Int.floor_le (2 * x)
    have h2 : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
    push_cast
    linarith
  have hlt2' : Int.floor (2 * x) < 2 * Int.floor x + 2 := Int.cast_lt.mp hlt2
  have hnn : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx
  omega

/-- Helper relating `w ≤ ⌊x⌋.toNat` and `w ≠ ⌊x⌋.toNat` (or `2 * ⌊x⌋.toNat + 1 ≤ ⌊2x⌋`) to
`(w : ℝ) < x`. -/
private theorem nat_lt_real_of_le_floor_and_lt {w : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hle : w ≤ Int.toNat (Int.floor x))
    (hstrict : w < Int.toNat (Int.floor x) ∨
      2 * Int.toNat (Int.floor x) + 1 ≤ Int.toNat (Int.floor (2 * x))) :
    (w : ℝ) < x := by
  have hnn : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx
  have hfl : ((Int.floor x : ℤ) : ℝ) ≤ x := Int.floor_le x
  rcases hstrict with hlt | h2
  · have h1 : (w : ℝ) < (Int.toNat (Int.floor x) : ℝ) := Nat.cast_lt.mpr hlt
    have h2 : (Int.toNat (Int.floor x) : ℝ) = (Int.floor x : ℝ) := by
      have : (Int.toNat (Int.floor x) : ℤ) = Int.floor x := by omega
      exact_mod_cast this
    linarith
  · have hfl2 : ((Int.floor (2 * x) : ℤ) : ℝ) ≤ 2 * x := Int.floor_le (2 * x)
    have h2nn : 0 ≤ Int.floor (2 * x) := Int.floor_nonneg.mpr (by linarith)
    have h2' : (2 * (Int.toNat (Int.floor x) : ℤ) + 1 : ℤ) ≤ Int.floor (2 * x) := by omega
    have h2'' : (2 * (Int.toNat (Int.floor x) : ℝ) + 1 : ℝ) ≤ ((Int.floor (2 * x) : ℤ) : ℝ) := by
      exact_mod_cast h2'
    have hthr_lt : (Int.toNat (Int.floor x) : ℝ) < x := by linarith
    have hw : (w : ℝ) ≤ (Int.toNat (Int.floor x) : ℝ) := Nat.cast_le.mpr hle
    linarith

/-- Balancing two equal-width subarrays $L, R \in \{0,1\}^{m \times N}$ (Case 1 of Section 3.2):
given $m, N > 0$, $\alpha > 0$, and
$\mathrm{wt}(L) + \mathrm{wt}(R) \le \lfloor 2 N \alpha \rfloor$,
there exist $t \le m N$, $\tau \in \{0, 1, 2\}$, and matrices $(L', R')$ such that:
1. both $\mathrm{wt}(L')$ and $\mathrm{wt}(R')$ are at most $\lfloor N \alpha \rfloor$;
2. each row's weight sum does not increase:
   $\mathrm{wt}(L'_i) + \mathrm{wt}(R'_i) \le \mathrm{wt}(L_i) + \mathrm{wt}(R_i)$;
3. `unbalanceEqualSubarrays hm t τ L' R' = (L, R)`. -/
theorem exists_balanceEqualSubarrays {m N : ℕ} {α : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hα : 0 < α) (L R : Matrix (Fin m) (Fin N) (ZMod 2))
    (htot : arrayWeight L + arrayWeight R ≤ Int.toNat (Int.floor (2 * (N : ℝ) * α))) :
    ∃ (t : ℕ) (τ : Fin 3) (L' R' : Matrix (Fin m) (Fin N) (ZMod 2)),
      t ≤ m * N ∧
      arrayWeight L' ≤ Int.toNat (Int.floor ((N : ℝ) * α)) ∧
      arrayWeight R' ≤ Int.toNat (Int.floor ((N : ℝ) * α)) ∧
      (∀ i : Fin m, hammingNorm (L' i) + hammingNorm (R' i) ≤
        hammingNorm (L i) + hammingNorm (R i)) ∧
      unbalanceEqualSubarrays hm t τ L' R' = (L, R) := by
  let thr := Int.toNat (Int.floor ((N : ℝ) * α))
  have hNa_nn : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα)
  have h2thr : Int.toNat (Int.floor (2 * ((N : ℝ) * α))) ≤ 2 * thr + 1 :=
    floor_two_mul_toNat_le hNa_nn
  have htot' : arrayWeight L + arrayWeight R ≤ Int.toNat (Int.floor (2 * ((N : ℝ) * α))) := by
    simpa [mul_assoc] using htot
  by_cases hboth : arrayWeight L ≤ thr ∧ arrayWeight R ≤ thr
  · refine ⟨0, 0, L, R, Nat.zero_le _, hboth.1, hboth.2, fun _ ↦ le_rfl, ?_⟩
    exact unbalanceEqualSubarrays_correct hm 0 0 L R L R (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · have hmn_pos : 0 < m * N := Nat.mul_pos hm hN
    have hfloor_nn : 0 ≤ Int.floor ((N : ℝ) * α) := Int.floor_nonneg.mpr hNa_nn
    by_cases hL : thr < arrayWeight L
    · have hL_gt : (N : ℝ) * α < (arrayWeight L : ℝ) := by
        have h1 : Int.floor ((N : ℝ) * α) + 1 ≤ (arrayWeight L : ℤ) := by omega
        have h2 : ((Int.floor ((N : ℝ) * α) + 1 : ℤ) : ℝ) ≤ (arrayWeight L : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).mpr h1
        have h3 : (N : ℝ) * α < ((Int.floor ((N : ℝ) * α) + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        linarith
      have hsum_le : arrayWeight L + arrayWeight R ≤ 2 * thr + 1 := le_trans htot' h2thr
      have hR_le : arrayWeight R ≤ thr := by omega
      have hR_lt : (arrayWeight R : ℝ) < (N : ℝ) * α :=
        nat_lt_real_of_le_floor_and_lt hNa_nn hR_le (by
          by_cases hReq : arrayWeight R = thr
          · right; omega
          · left; omega)
      rw [arrayWeight_eq_hammingNorm_colMajor L] at hL_gt
      rw [arrayWeight_eq_hammingNorm_colMajor R] at hR_lt
      rcases exists_minimal_swapPrefix_ceil hmn_pos
        (colMajorFlattenEquiv m N L) (colMajorFlattenEquiv m N R) hL_gt hR_lt with
        ⟨t, ht1, htn, hwt_R', _, ht_sub, hbit⟩
      let i₀ := colMajorRow hm t ht1 htn
      let j₀ := colMajorCol hm t ht1 htn
      let SL := swapMatrixCols t L R
      let SR := swapMatrixCols t R L
      have hbit_SR : SR i₀ j₀ = 1 := by
        have hlin : j₀.val * m + i₀.val = t - 1 := colMajorCol_mul_add_colMajorRow hm t ht1 htn
        have hval_cast : (Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀))).val = t - 1 := by
          simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hlin
        have hidx : Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀)) = ⟨t - 1, ht_sub⟩ :=
          Fin.ext hval_cast
        have hSR_def : SR i₀ j₀ =
            swapPrefix t (colMajorFlattenEquiv m N R) (colMajorFlattenEquiv m N L)
              ⟨t - 1, ht_sub⟩ := by
          simp only [SR, swapMatrixCols_def, colMajorFlattenEquiv_symm_apply]
          rw [hidx]
        rw [hSR_def, hbit]
      have hwt_SR : arrayWeight SR = thr + 1 := by
        simpa [SR, arrayWeight_swapMatrixCols, thr] using hwt_R'
      have hwt_SL : arrayWeight SL ≤ thr := by
        have hcons : arrayWeight SL + arrayWeight SR = arrayWeight L + arrayWeight R := by
          rw [arrayWeight_swapMatrixCols, arrayWeight_swapMatrixCols,
            arrayWeight_eq_hammingNorm_colMajor L, arrayWeight_eq_hammingNorm_colMajor R]
          exact hammingNorm_swapPrefix_add_symm t _ _
        omega
      let R' := flipBitAt SR i₀ j₀
      have hwt_R'_flip : arrayWeight R' ≤ thr := by
        have hflip : arrayWeight R' + 1 = arrayWeight SR :=
          arrayWeight_flipBitAt_eq_sub_one hbit_SR
        omega
      refine ⟨t, 2, SL, R', htn, hwt_SL, hwt_R'_flip, fun i ↦ ?_, ?_⟩
      · calc
          hammingNorm (SL i) + hammingNorm (R' i)
              ≤ hammingNorm (SL i) + hammingNorm (SR i) :=
                Nat.add_le_add_left (hammingNorm_row_flipBitAt_le SR i₀ j₀ i) _
          _ = hammingNorm (L i) + hammingNorm (R i) :=
                hammingNorm_row_swapMatrixCols_add t L R i
      · exact unbalanceEqualSubarrays_correct hm t 2 L R SL R'
          (Or.inr ⟨ht1, htn, Or.inr ⟨rfl, hbit_SR, rfl, rfl⟩⟩)
    · have hL_le : arrayWeight L ≤ thr := Nat.le_of_not_lt hL
      have hR_gt_thr : thr < arrayWeight R := by
        by_contra hcon
        exact hboth ⟨hL_le, Nat.le_of_not_lt hcon⟩
      have hR_gt : (N : ℝ) * α < (arrayWeight R : ℝ) := by
        have h1 : Int.floor ((N : ℝ) * α) + 1 ≤ (arrayWeight R : ℤ) := by omega
        have h2 : ((Int.floor ((N : ℝ) * α) + 1 : ℤ) : ℝ) ≤ (arrayWeight R : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).mpr h1
        have h3 : (N : ℝ) * α < ((Int.floor ((N : ℝ) * α) + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        linarith
      have hsum_le : arrayWeight L + arrayWeight R ≤ 2 * thr + 1 := le_trans htot' h2thr
      have hL_lt : (arrayWeight L : ℝ) < (N : ℝ) * α :=
        nat_lt_real_of_le_floor_and_lt hNa_nn hL_le (by
          by_cases hLeq : arrayWeight L = thr
          · right; omega
          · left; omega)
      rw [arrayWeight_eq_hammingNorm_colMajor R] at hR_gt
      rw [arrayWeight_eq_hammingNorm_colMajor L] at hL_lt
      rcases exists_minimal_swapPrefix_ceil hmn_pos
        (colMajorFlattenEquiv m N R) (colMajorFlattenEquiv m N L) hR_gt hL_lt with
        ⟨t, ht1, htn, hwt_L', _, ht_sub, hbit⟩
      let i₀ := colMajorRow hm t ht1 htn
      let j₀ := colMajorCol hm t ht1 htn
      let SL := swapMatrixCols t L R
      let SR := swapMatrixCols t R L
      have hbit_SL : SL i₀ j₀ = 1 := by
        have hlin : j₀.val * m + i₀.val = t - 1 := colMajorCol_mul_add_colMajorRow hm t ht1 htn
        have hval_cast : (Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀))).val = t - 1 := by
          simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hlin
        have hidx : Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀)) = ⟨t - 1, ht_sub⟩ :=
          Fin.ext hval_cast
        have hSL_def : SL i₀ j₀ =
            swapPrefix t (colMajorFlattenEquiv m N L) (colMajorFlattenEquiv m N R)
              ⟨t - 1, ht_sub⟩ := by
          simp only [SL, swapMatrixCols_def, colMajorFlattenEquiv_symm_apply]
          rw [hidx]
        rw [hSL_def, hbit]
      have hwt_SL : arrayWeight SL = thr + 1 := by
        simpa [SL, arrayWeight_swapMatrixCols, thr] using hwt_L'
      have hwt_SR : arrayWeight SR ≤ thr := by
        have hcons : arrayWeight SL + arrayWeight SR = arrayWeight L + arrayWeight R := by
          rw [arrayWeight_swapMatrixCols, arrayWeight_swapMatrixCols,
            arrayWeight_eq_hammingNorm_colMajor L, arrayWeight_eq_hammingNorm_colMajor R]
          exact hammingNorm_swapPrefix_add_symm t _ _
        omega
      let L' := flipBitAt SL i₀ j₀
      have hwt_L'_flip : arrayWeight L' ≤ thr := by
        have hflip : arrayWeight L' + 1 = arrayWeight SL :=
          arrayWeight_flipBitAt_eq_sub_one hbit_SL
        omega
      refine ⟨t, 1, L', SR, htn, hwt_L'_flip, hwt_SR, fun i ↦ ?_, ?_⟩
      · calc
          hammingNorm (L' i) + hammingNorm (SR i)
              ≤ hammingNorm (SL i) + hammingNorm (SR i) :=
                Nat.add_le_add_right (hammingNorm_row_flipBitAt_le SL i₀ j₀ i) _
          _ = hammingNorm (L i) + hammingNorm (R i) :=
                hammingNorm_row_swapMatrixCols_add t L R i
      · exact unbalanceEqualSubarrays_correct hm t 1 L R L' SR
          (Or.inr ⟨ht1, htn, Or.inl ⟨rfl, hbit_SL, rfl, rfl⟩⟩)

end MatrixColumnSwap

end Papers.arxiv_2509_01240
