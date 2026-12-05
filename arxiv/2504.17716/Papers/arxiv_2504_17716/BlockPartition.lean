module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Partition, Arithmetic Bounds, and Finite Metric Realization

Balanced partition of `Fin n` into $2\lfloor\sqrt n\rfloor$ blocks, arithmetic bounds used in
Lemma `half-alg`, the algebraic core of Claim 2, and finite metric-space realization of
pseudometric distance matrices for `arXiv:2504.17716` (`main.tex:253-351`).

## Main definitions

- `halfCeil`, `fmbN1`, `fmbN2`, `blockLen`, `blockStart`, `blockEnd`: block partition of `Fin n`.

## Main results

- `sum_blockLen_ge_halfCeil`: any $N_1 + 1$ blocks cover at least $\lceil n/2\rceil$ cells
  for $n \ge 4$.
- `seven_sqrt_add_four_div_le`: $7\lfloor\sqrt n\rfloor + 4n/\lfloor\sqrt n\rfloor \le 11\sqrt n$.
- `exists_unassigned_nonfull_block`: algebraic core of Claim 2 (`main.tex:300-302`).
- `exists_metricSpace_of_isPseudoMetricMatrix`: realization of a pseudometric matrix in a
  `MetricSpace`.
-/

public section

namespace Papers.arxiv_2504_17716

/-! ### Balanced block partition of `Fin n` into `2 * ⌊√n⌋` blocks -/

/-- Ceiling of `n / 2`, written `(n + 1) / 2`. -/
@[expose] def halfCeil (n : ℕ) : ℕ := (n + 1) / 2

/-- `halfCeil 0 = 0`. -/
@[simp] theorem halfCeil_zero : halfCeil 0 = 0 := rfl

/-- `halfCeil n + n / 2 = n`. -/
theorem halfCeil_add_div_two (n : ℕ) : halfCeil n + n / 2 = n := by
  unfold halfCeil; omega

/-- `halfCeil n ≤ n`. -/
theorem halfCeil_le (n : ℕ) : halfCeil n ≤ n := by
  unfold halfCeil; omega

/-- `2 * (halfCeil n - 1) ≤ n`. -/
theorem two_mul_halfCeil_sub_one_le (n : ℕ) : 2 * (halfCeil n - 1) ≤ n := by
  unfold halfCeil; omega

/-- Net-size threshold $N_1 = \lfloor \sqrt{n} \rfloor$ (`main.tex:262`). -/
@[expose] def fmbN1 (n : ℕ) : ℕ := Nat.sqrt n

/-- `fmbN1 n = Nat.sqrt n`. -/
theorem fmbN1_eq_sqrt (n : ℕ) : fmbN1 n = Nat.sqrt n := rfl

/-- Number of blocks $N_2 = 2 N_1 = 2 \lfloor \sqrt{n} \rfloor$ (`main.tex:262`). -/
@[expose] def fmbN2 (n : ℕ) : ℕ := 2 * Nat.sqrt n

/-- `fmbN2 n = 2 * fmbN1 n`. -/
theorem fmbN2_eq_two_mul_fmbN1 (n : ℕ) : fmbN2 n = 2 * fmbN1 n := rfl

/-- Length of block `b` in the balanced partition of `Fin n` into `fmbN2 n` blocks
(`main.tex:263`): the first `n % N₂` blocks have length `⌊n/N₂⌋ + 1` and the rest `⌊n/N₂⌋`. -/
def blockLen (n : ℕ) (b : Fin (fmbN2 n)) : ℕ :=
  n / fmbN2 n + if b.1 < n % fmbN2 n then 1 else 0

/-- Starting array index of block `b`. -/
def blockStart (n : ℕ) (b : Fin (fmbN2 n)) : ℕ :=
  b.1 * (n / fmbN2 n) + min b.1 (n % fmbN2 n)

/-- Exclusive ending array index of block `b`. -/
def blockEnd (n : ℕ) (b : Fin (fmbN2 n)) : ℕ :=
  blockStart n b + blockLen n b

theorem fmbN1_pos {n : ℕ} (hn : 0 < n) : 0 < fmbN1 n :=
  Nat.sqrt_pos.mpr hn

theorem fmbN2_pos {n : ℕ} (hn : 0 < n) : 0 < fmbN2 n := by
  unfold fmbN2
  have := fmbN1_pos hn
  unfold fmbN1 at this
  omega

/-- Every block has length at least `⌊n / N₂⌋` (`main.tex:263`). -/
theorem div_le_blockLen (n : ℕ) (b : Fin (fmbN2 n)) :
    n / fmbN2 n ≤ blockLen n b := by
  unfold blockLen
  omega

/-- Exclusive ending index of block `b` equals `blockStart n b + blockLen n b`. -/
theorem blockEnd_eq_add_blockLen (n : ℕ) (b : Fin (fmbN2 n)) :
    blockEnd n b = blockStart n b + blockLen n b := by
  unfold blockEnd; rfl

/-- Closed form for `blockEnd`. -/
theorem blockEnd_eq (n : ℕ) (b : Fin (fmbN2 n)) :
    blockEnd n b = (b.1 + 1) * (n / fmbN2 n) + min (b.1 + 1) (n % fmbN2 n) := by
  unfold blockEnd blockStart blockLen
  split_ifs with h
  · have h1 : min b.1 (n % fmbN2 n) = b.1 := Nat.min_eq_left (Nat.le_of_lt h)
    have h2 : min (b.1 + 1) (n % fmbN2 n) = b.1 + 1 := Nat.min_eq_left h
    rw [h1, h2]
    ring
  · have h1 : min b.1 (n % fmbN2 n) = n % fmbN2 n := Nat.min_eq_right (Nat.le_of_not_lt h)
    have h2 : min (b.1 + 1) (n % fmbN2 n) = n % fmbN2 n :=
      Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt h))
    rw [h1, h2]
    ring

/-- Blocks are ordered contiguously: `b₁ < b₂ → blockEnd n b₁ ≤ blockStart n b₂`. -/
theorem blockEnd_le_blockStart_of_lt {n : ℕ} {b₁ b₂ : Fin (fmbN2 n)} (h : b₁ < b₂) :
    blockEnd n b₁ ≤ blockStart n b₂ := by
  rw [blockEnd_eq]
  unfold blockStart
  have hle : b₁.1 + 1 ≤ b₂.1 := h
  have h1 : (b₁.1 + 1) * (n / fmbN2 n) ≤ b₂.1 * (n / fmbN2 n) := Nat.mul_le_mul_right _ hle
  have h2 : min (b₁.1 + 1) (n % fmbN2 n) ≤ min b₂.1 (n % fmbN2 n) :=
    min_le_min_right _ hle
  omega

/-- Every block ends at or before `n`. -/
theorem blockEnd_le_n {n : ℕ} (b : Fin (fmbN2 n)) : blockEnd n b ≤ n := by
  rw [blockEnd_eq]
  have hle : b.1 + 1 ≤ fmbN2 n := b.2
  have h1 : (b.1 + 1) * (n / fmbN2 n) ≤ fmbN2 n * (n / fmbN2 n) := Nat.mul_le_mul_right _ hle
  have h2 : min (b.1 + 1) (n % fmbN2 n) ≤ n % fmbN2 n := Nat.min_le_right _ _
  have hdiv : fmbN2 n * (n / fmbN2 n) + n % fmbN2 n = n := Nat.div_add_mod n (fmbN2 n)
  omega

/-- Cell coordinates `(b, off)` with `off < blockLen n b` lie in `Fin n`. -/
theorem blockStart_add_lt {n : ℕ} (b : Fin (fmbN2 n)) {off : ℕ} (hoff : off < blockLen n b) :
    blockStart n b + off < n := by
  have := blockEnd_le_n b
  unfold blockEnd at this
  omega

/-- Distinct `(b, off)` pairs map to distinct array indices. -/
theorem block_coord_inj {n : ℕ} {b₁ b₂ : Fin (fmbN2 n)} {o₁ o₂ : ℕ}
    (ho₁ : o₁ < blockLen n b₁) (ho₂ : o₂ < blockLen n b₂)
    (heq : blockStart n b₁ + o₁ = blockStart n b₂ + o₂) :
    b₁ = b₂ ∧ o₁ = o₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have := blockEnd_le_blockStart_of_lt hlt
    unfold blockEnd at this
    omega
  · exact ⟨rfl, by omega⟩
  · have := blockEnd_le_blockStart_of_lt hgt
    unfold blockEnd at this
    omega

/-- Every array index `j : Fin n` belongs to a unique block `(b, off)`. -/
theorem exists_block_coord {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ∃ (b : Fin (fmbN2 n)) (off : ℕ), off < blockLen n b ∧ blockStart n b + off = j.1 := by
  have hN2 : 0 < fmbN2 n := fmbN2_pos hn
  have hdiv : fmbN2 n * (n / fmbN2 n) + n % fmbN2 n = n := Nat.div_add_mod n (fmbN2 n)
  have hex : ∃ b : Fin (fmbN2 n), j.1 < blockEnd n b := by
    refine ⟨⟨fmbN2 n - 1, Nat.sub_lt hN2 Nat.zero_lt_one⟩, ?_⟩
    rw [blockEnd_eq]
    have h1 : fmbN2 n - 1 + 1 = fmbN2 n := Nat.sub_add_cancel hN2
    have hmod : n % fmbN2 n < fmbN2 n := Nat.mod_lt n hN2
    rw [h1, Nat.min_eq_right (Nat.le_of_lt hmod), hdiv]
    exact j.2
  classical
  let P : Finset (Fin (fmbN2 n)) := Finset.univ.filter fun b : Fin (fmbN2 n) ↦ j.1 < blockEnd n b
  have hne : P.Nonempty := by
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let b := P.min' hne
  have hb_lt : j.1 < blockEnd n b := (Finset.mem_filter.mp (Finset.min'_mem P hne)).2
  have hb_ge : blockStart n b ≤ j.1 := by
    by_cases hb0 : b.1 = 0
    · unfold blockStart; simp [hb0]
    · let bprev : Fin (fmbN2 n) := ⟨b.1 - 1, by omega⟩
      have hlt : bprev < b := by change b.1 - 1 < b.1; omega
      have hnot : ¬(j.1 < blockEnd n bprev) := by
        intro hlt'
        have hmem : bprev ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ bprev, hlt'⟩
        have hle : b ≤ bprev := Finset.min'_le P bprev hmem
        exact not_lt_of_ge hle hlt
      have heq : blockEnd n bprev = blockStart n b := by
        rw [blockEnd_eq]
        unfold blockStart
        have hsub : b.1 - 1 + 1 = b.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
        simp [bprev, hsub]
      omega
  refine ⟨b, j.1 - blockStart n b, ?_, by omega⟩
  unfold blockEnd at hb_lt
  omega

/-- Sum of all block lengths equals `n`. -/
theorem sum_blockLen {n : ℕ} (hn : 0 < n) : ∑ b : Fin (fmbN2 n), blockLen n b = n := by
  have hN2 : 0 < fmbN2 n := fmbN2_pos hn
  have hmod : n % fmbN2 n < fmbN2 n := Nat.mod_lt n hN2
  unfold blockLen
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hite :
      (∑ b : Fin (fmbN2 n), if b.1 < n % fmbN2 n then 1 else 0) = n % fmbN2 n := by
    rw [← Finset.card_filter]
    have hcard :
        (Finset.univ.filter fun b : Fin (fmbN2 n) ↦ b.1 < n % fmbN2 n) =
          Finset.univ.image (fun i : Fin (n % fmbN2 n) ↦
            (⟨i.1, Nat.lt_trans i.2 hmod⟩ : Fin (fmbN2 n))) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hb; exact ⟨⟨b.1, hb⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hcard, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hval := congrArg Fin.val hij
      dsimp at hval
      exact Fin.ext hval
  rw [hite, Nat.div_add_mod]

/-! ### Arithmetic helpers for Claim 2 and Claim 4 -/

/-- Any `N₁ + 1` blocks in the balanced partition have total length at least `⌈n/2⌉` for `n ≥ 4`. -/
theorem sum_blockLen_ge_halfCeil {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin (fmbN2 n)))
    (hS : fmbN1 n + 1 ≤ S.card) :
    halfCeil n ≤ ∑ b ∈ S, blockLen n b := by
  set k := fmbN1 n
  have hN2_eq : fmbN2 n = 2 * k := rfl
  set q := n / fmbN2 n
  set r := n % fmbN2 n
  have hk2 : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hsq : k * k ≤ n := Nat.sqrt_le n
  have hdiv : 2 * k * q + r = n := by
    have := Nat.div_add_mod n (fmbN2 n)
    rwa [hN2_eq] at this
  have h2kq : 2 * k * q = 2 * (k * q) := by ring
  have hk2q : 2 * k * q = k * (2 * q) := by ring
  have hrlt : r < 2 * k := by rw [← hN2_eq]; exact Nat.mod_lt n (by omega)
  let big : Finset (Fin (fmbN2 n)) := Finset.univ.filter (fun b ↦ b.1 < r)
  let small : Finset (Fin (fmbN2 n)) := Finset.univ.filter (fun b ↦ ¬(b.1 < r))
  have hbig_card : big.card = r := by
    have hcard :
        big = Finset.univ.image (fun i : Fin r ↦
          (⟨i.1, Nat.lt_trans i.2 (by rw [hN2_eq]; exact hrlt)⟩ : Fin (fmbN2 n))) := by
      ext b
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hb; exact ⟨⟨b.1, hb⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hcard, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hval := congrArg Fin.val hij
      dsimp at hval
      exact Fin.ext hval
  have hsmall_card : small.card = 2 * k - r := by
    have hdisj : Disjoint big small := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion : big ∪ small = Finset.univ := by
      ext b
      simp only [Finset.mem_union, big, small, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em (b.1 < r)
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hbig_card] at htot
    omega
  have hsum_eq : ∑ b ∈ S, blockLen n b = S.card * q + (S ∩ big).card := by
    have h1 :
        ∑ b ∈ S, blockLen n b =
          (∑ _b ∈ S, q) + ∑ b ∈ S, if b.1 < r then 1 else 0 := by
      unfold blockLen
      rw [Finset.sum_add_distrib]
    rw [h1, Finset.sum_const, smul_eq_mul, ← Finset.card_filter]
    congr 1
    congr 1
    ext b
    simp [big]
  have hS_inter : S.card ≤ (S ∩ big).card + small.card := by
    have hsub : S ⊆ (S ∩ big) ∪ small := by
      intro b hb
      by_cases hbr : b.1 < r
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr
          ⟨Finset.mem_univ b, hbr⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbr⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hmul : (k + 1) * q ≤ S.card * q := Nat.mul_le_mul_right q hS
  have hmul_exp : (k + 1) * q = k * q + q := by ring
  have hhalf_eq : halfCeil n = k * q + (r + 1) / 2 := by
    unfold halfCeil
    omega
  rw [hsum_eq, hhalf_eq]
  by_cases hrk : r ≤ k - 1
  · have h2q : k ≤ 2 * q := by
      by_contra hlt
      have h1 : 2 * q + 1 ≤ k := by omega
      have h2 : k * (2 * q) + k ≤ k * k := by
        have := Nat.mul_le_mul_left k h1
        linarith
      omega
    have hq_ge : (r + 1) / 2 ≤ q := by omega
    omega
  · have hrge : k ≤ r := by omega
    have h2q : k - 1 ≤ 2 * q := by
      by_contra hlt
      have h1 : 2 * q + 2 ≤ k := by omega
      have h2 : k * (2 * q) + 2 * k ≤ k * k := by
        have := Nat.mul_le_mul_left k h1
        linarith
      omega
    have hbig_ge : r - k + 1 ≤ (S ∩ big).card := by omega
    omega

/-- Key algebraic inequality for Claim 4: for every `n ≥ 4`,
`7 * ⌊√n⌋ + 4 * n / ⌊√n⌋ ≤ 11 * √n`. -/
theorem seven_sqrt_add_four_div_le {n : ℕ} (hn : 4 ≤ n) :
    7 * (fmbN1 n : ℝ) + 4 * (n : ℝ) / (fmbN1 n : ℝ) ≤ 11 * Real.sqrt n := by
  set k : ℕ := fmbN1 n
  have hk2 : (2 : ℕ) ≤ k := Nat.le_sqrt.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le n
  have hlt_succ : Real.sqrt n < (k : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hlt' : (n : ℝ) < ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt'
    nlinarith
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hfac1 : 0 ≤ Real.sqrt n - (k : ℝ) := by linarith
  have hfac2 : 4 * Real.sqrt n - 7 * (k : ℝ) ≤ 0 := by linarith
  have hprod : (4 * Real.sqrt n - 7 * (k : ℝ)) * (Real.sqrt n - (k : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hfac2 hfac1
  have hnum : 7 * (k : ℝ) * (k : ℝ) + 4 * (n : ℝ) ≤ 11 * (k : ℝ) * Real.sqrt n := by
    nlinarith [hsq, hprod]
  rw [add_div' _ _ _ (ne_of_gt hk_pos), div_le_iff₀ hk_pos]
  linarith

/-- Geometric sum bound for a list of doubling nonnegative numbers. -/
theorem doubling_sum_le_two_mul_last (L : List ℝ)
    (hnonneg : ∀ i (hi : i < L.length), 0 ≤ L[i])
    (hdbl : ∀ i (hi : i + 1 < L.length), 2 * L[i] ≤ L[i + 1]) :
    ∀ m (hm : m < L.length),
      (∑ i : Fin (m + 1), L[i.1]'(Nat.lt_of_lt_of_le i.2 hm)) ≤ 2 * L[m] := by
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : (0 : ℝ) ≤ L[0] := hnonneg 0 hm
    have hsum : (∑ i : Fin 1, L[i.1]'(Nat.lt_of_lt_of_le i.2 hm)) = L[0] :=
      Fin.sum_univ_one _
    rw [hsum]
    linarith
  | succ k ih =>
    intro hm
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hstep := hdbl k hm
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- Claim 2 (`main.tex:300-302`) at the algebraic level: whenever fewer than `⌈n/2⌉` points have
been placed, at most `N₁ - 1` non-full blocks are assigned, so an unassigned non-full block must
exist. -/
theorem exists_unassigned_nonfull_block {n : ℕ} (hn : 0 < n)
    (assign : Fin (fmbN2 n) → Option ℕ) (fill : Fin (fmbN2 n) → ℕ)
    (hsum : ∑ b : Fin (fmbN2 n), fill b < halfCeil n)
    (hasg_pos : ∀ b c, assign b = some c → 1 ≤ fill b)
    (hasg_card : (Finset.univ.filter fun b : Fin (fmbN2 n) ↦ (assign b).isSome ∧
      fill b < blockLen n b).card ≤ fmbN1 n - 1) :
    ∃ b : Fin (fmbN2 n), assign b = none ∧ fill b < blockLen n b := by
  classical
  by_contra hnone
  push Not at hnone
  let U : Finset (Fin (fmbN2 n)) := Finset.univ.filter fun b ↦ fill b < blockLen n b
  let F : Finset (Fin (fmbN2 n)) := Finset.univ.filter fun b ↦ blockLen n b ≤ fill b
  have hU_asg : ∀ b ∈ U, (assign b).isSome := by
    intro b hb
    have hlt : fill b < blockLen n b := (Finset.mem_filter.mp hb).2
    cases h : assign b with
    | none => exact absurd hlt (not_lt_of_ge (hnone b h))
    | some _ => rfl
  have hU_le : U.card ≤ fmbN1 n - 1 := by
    refine le_trans (Finset.card_le_card ?_) hasg_card
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hU_asg b hb, (Finset.mem_filter.mp hb).2⟩
  have hdisj : Disjoint U F := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : U ∪ F = Finset.univ := by
    ext b
    simp only [Finset.mem_union, U, F, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have htot : U.card + F.card = fmbN2 n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hN1 : 1 ≤ fmbN1 n := fmbN1_pos hn
  have hN2_eq : fmbN2 n = 2 * fmbN1 n := rfl
  have hF_ge : fmbN1 n + 1 ≤ F.card := by omega
  have hsum_split : ∑ b : Fin (fmbN2 n), fill b = (∑ b ∈ U, fill b) + ∑ b ∈ F, fill b := by
    rw [← Finset.sum_union hdisj, hunion]
  have hU_sum : U.card ≤ ∑ b ∈ U, fill b := by
    calc
      U.card = ∑ _b ∈ U, 1 := by simp
      _ ≤ ∑ b ∈ U, fill b := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hs := hU_asg b hb
        cases h : assign b with
        | none => simp [h] at hs
        | some c => exact hasg_pos b c h
  have hF_sum : ∑ b ∈ F, blockLen n b ≤ ∑ b ∈ F, fill b :=
    Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
  set q := n / fmbN2 n
  by_cases hq0 : q = 0
  · have hn1 : n = 1 := by
      have hlt : n < fmbN2 n :=
        (Nat.div_eq_zero_iff.mp hq0).resolve_left (ne_of_gt (fmbN2_pos hn))
      have hsq : fmbN1 n * fmbN1 n ≤ n := Nat.sqrt_le n
      unfold fmbN2 at hlt; unfold fmbN1 at hsq
      nlinarith
    subst hn1
    have hU0 : U.card = 0 := by
      have : fmbN1 1 = 1 := by decide
      omega
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
    have hFuniv : F = Finset.univ := by rw [hUempty, Finset.empty_union] at hunion; exact hunion
    have hFtot : ∑ b ∈ F, blockLen 1 b = 1 := by rw [hFuniv]; exact sum_blockLen hn
    unfold halfCeil at hsum
    omega
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hFq : F.card * q ≤ ∑ b ∈ F, blockLen n b := by
      calc
        F.card * q = ∑ _b ∈ F, q := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ F, blockLen n b := Finset.sum_le_sum fun b _ ↦ div_le_blockLen n b
    have hdiv : 2 * (fmbN1 n * q) + n % fmbN2 n = n := by
      have hdiv_raw : fmbN2 n * q + n % fmbN2 n = n := Nat.div_add_mod n (fmbN2 n)
      have hmul : fmbN2 n * q = 2 * (fmbN1 n * q) := by unfold fmbN2 fmbN1; ring
      omega
    have hmod : n % fmbN2 n < 2 * fmbN1 n := by
      rw [← hN2_eq]; exact Nat.mod_lt n (fmbN2_pos hn)
    have hF_split : F.card = (fmbN1 n + 1) + (fmbN1 n - 1 - U.card) := by omega
    have hFq_exp : F.card * q = fmbN1 n * q + q + (fmbN1 n - 1 - U.card) * q := by
      rw [hF_split]; ring
    have hdiff_mul : fmbN1 n - 1 - U.card ≤ (fmbN1 n - 1 - U.card) * q := by
      simpa using Nat.mul_le_mul_left (fmbN1 n - 1 - U.card) hq1
    have hlower : fmbN1 n * q + fmbN1 n ≤ F.card * q + U.card := by omega
    have hhalf_le : halfCeil n ≤ fmbN1 n * q + fmbN1 n := by
      unfold halfCeil; omega
    omega

/-- Every pseudometric matrix `D : Fin m → Fin m → ℝ` is realized as `distMatrix x` in a
concrete finite `MetricSpace` (the Kolmogorov quotient of `Fin m` by `D i j = 0`). -/
theorem exists_metricSpace_of_isPseudoMetricMatrix {m : ℕ}
    (D : Fin m → Fin m → ℝ) (hD : IsPseudoMetricMatrix D) :
    ∃ (Q : Type) (_ : MetricSpace Q) (x : Fin m → Q),
      ∀ i j : Fin m, dist (x i) (x j) = D i j := by
  classical
  let s : Setoid (Fin m) :=
    { r := fun i j ↦ D i j = 0
      iseqv :=
        { refl := fun i ↦ hD.1 i
          symm := fun {i j} h ↦ by rw [hD.2.1]; exact h
          trans := fun {i j k} h1 h2 ↦
            le_antisymm (by linarith [hD.2.2 i j k]) (hD.nonneg i k) } }
  let Q := Quotient s
  have hwd : ∀ i₁ j₁ i₂ j₂ : Fin m, s.r i₁ i₂ → s.r j₁ j₂ → D i₁ j₁ = D i₂ j₂ := by
    intro i₁ j₁ i₂ j₂ hi hj
    change D i₁ i₂ = 0 at hi
    change D j₁ j₂ = 0 at hj
    have h1 : D i₁ j₁ ≤ D i₁ i₂ + D i₂ j₁ := hD.2.2 i₁ i₂ j₁
    have h2 : D i₂ j₁ ≤ D i₂ j₂ + D j₂ j₁ := hD.2.2 i₂ j₂ j₁
    have h3 : D i₂ j₂ ≤ D i₂ i₁ + D i₁ j₂ := hD.2.2 i₂ i₁ j₂
    have h4 : D i₁ j₂ ≤ D i₁ j₁ + D j₁ j₂ := hD.2.2 i₁ j₁ j₂
    have hi' : D i₂ i₁ = 0 := by rw [hD.2.1]; exact hi
    have hj' : D j₂ j₁ = 0 := by rw [hD.2.1]; exact hj
    linarith
  let dQ : Q → Q → ℝ := Quotient.lift₂ D hwd
  have hdQ_self : ∀ p : Q, dQ p p = 0 := fun p ↦ Quotient.inductionOn p fun i ↦ hD.1 i
  have hdQ_comm : ∀ p q : Q, dQ p q = dQ q p :=
    fun p q ↦ Quotient.inductionOn₂ p q fun i j ↦ hD.2.1 i j
  have hdQ_tri : ∀ p q r : Q, dQ p r ≤ dQ p q + dQ q r :=
    fun p q r ↦ Quotient.inductionOn₃ p q r fun i j k ↦ hD.2.2 i j k
  have hdQ_eq0 : ∀ p q : Q, dQ p q = 0 → p = q := fun p q ↦
    Quotient.inductionOn₂ p q fun i j h ↦ Quotient.sound h
  have hdQ_pos : ∀ p q : Q, p ≠ q → 0 < dQ p q := by
    intro p q hne
    have hnn : 0 ≤ dQ p q := Quotient.inductionOn₂ p q fun i j ↦ hD.nonneg i j
    exact lt_of_le_of_ne hnn (fun h0 ↦ hne (hdQ_eq0 p q h0.symm))
  have : Fintype Q := Quotient.fintype s
  let : TopologicalSpace Q := ⊥
  let mQ : MetricSpace Q := MetricSpace.ofDistTopology dQ hdQ_self hdQ_comm hdQ_tri
    (by
      intro U
      have hopen : IsOpen U := trivial
      refine ⟨fun _ p hp ↦ ?_, fun _ ↦ hopen⟩
      let others : Finset Q := Finset.univ.filter fun q ↦ q ≠ p
      by_cases hne : others.Nonempty
      · let ε := others.inf' hne (fun q ↦ dQ p q)
        have hε_pos : 0 < ε := by
          obtain ⟨q, hq, hqeq⟩ := Finset.exists_mem_eq_inf' hne (fun q ↦ dQ p q)
          dsimp only [ε]
          rw [hqeq]
          exact hdQ_pos p q ((Finset.mem_filter.mp hq).2).symm
        refine ⟨ε, hε_pos, fun q hlt ↦ ?_⟩
        by_cases hqp : q = p
        · exact hqp ▸ hp
        · have hle : ε ≤ dQ p q :=
            Finset.inf'_le (f := fun r ↦ dQ p r)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩)
          linarith
      · refine ⟨1, zero_lt_one, fun q _ ↦ ?_⟩
        by_cases hqp : q = p
        · exact hqp ▸ hp
        · exact absurd ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩⟩ hne)
    hdQ_eq0
  exact ⟨Q, mQ, Quotient.mk s, fun i j ↦ rfl⟩

end Papers.arxiv_2504_17716
