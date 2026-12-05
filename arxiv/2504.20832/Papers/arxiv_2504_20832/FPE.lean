module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.FPEBlock
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Approximate Fourier Phase Estimation on a 1D Line (Lemma 2.2)

This module assembles the 2-round nearest-neighbor 1D approximate Fourier phase estimation
circuit `approxFpeCircuit` (`arXiv:2504.20832`, Section 2.3, `lem_FPE`, `eq_AFPE`) from the
single-block circuits in `Papers.arxiv_2504_20832.FPEBlock`, together with its entrywise
conjugate `approxFpeBarCircuit` for the backward QFT in Section 3 (`eq:backwardqft`).

## Main definitions

* `Papers.arxiv_2504_20832.approxFpeCircuit`: 2-round nearest-neighbor 1D FPE circuit on `2 * n`
  qubits with block parameter `k` and depth `≤ 96 * k + 2` (for all `n ≥ 1`, no divisibility
  assumption on `n`).
* `Papers.arxiv_2504_20832.conjUnitary`, `Papers.arxiv_2504_20832.LineCircuit.conj`:
  entrywise complex conjugation of unitaries and 1D line circuits.
* `Papers.arxiv_2504_20832.approxFpeBarCircuit`: entrywise-conjugate 1D circuit implementing
  approximate `fpeBarAB` (`|b⟩ |φ(-j)⟩ ↦ |b ⊕ j⟩ |φ(-j)⟩`) in identical depth.

## Main results

* `Papers.arxiv_2504_20832.depth_approxFpeCircuit_le`: `approxFpeCircuit` has depth
  `≤ 96 * k + 2`.
* `Papers.arxiv_2504_20832.lemma_fpe`: Lemma 2.2 (`lem_FPE`, `eq_AFPE`) — for every `n ≥ 1`,
  `0 < ε < 1`, and `P ≥ 0`, there is a `2 * n`-qubit 1D line circuit of depth
  `O(log (n * max P 1 / ε^2))` approximating `fpeAB n` to error `≤ ε` on `uniformStateSetT n E P`.
* `Papers.arxiv_2504_20832.lemma_fpe_poly`: polynomial-uniformity specialization of Lemma 2.2
  with depth `O(log (n / ε^2))`.
* `Papers.arxiv_2504_20832.lemma_fpeBar`: conjugate FPE approximation on `uniformStateSetTBar`.
-/

namespace Papers.arxiv_2504_20832

open scoped ComplexOrder Matrix
open Matrix Cslib.Quantum

public section

/-! ### 2-Round Right-to-Left Block Partition (`approxFpeCircuit`) -/

/-- Specification of one FPE block covering target `B`-indices `[s, s + r)` with total window
`[s, s + L)`. Either `isGuarded = false` (`s + L = n`, `L = r`) or `isGuarded = true`
(`L = r + k`). -/
private structure FpeBlockSpec (n k : ℕ) where
  s : ℕ
  L : ℕ
  r : ℕ
  hLpos : 1 ≤ L
  hrL : r ≤ L
  hsL : s + L ≤ n
  hLmax : L ≤ 2 * k
  isGuarded : Bool
  hguard : if isGuarded then L = r + k else L = r ∧ s + L = n

private def mkBlockM (n k : ℕ) (hk : 1 ≤ k) (hgt : 2 * k < n) (m : ℕ)
    (_hm : m < if n % k = 0 then n / k else n / k + 1) : FpeBlockSpec n k :=
  if h0 : m = 0 then
    { s := n - k, L := k, r := k, hLpos := hk, hrL := le_rfl, hsL := by omega,
      hLmax := by omega, isGuarded := false, hguard := by simp; omega }
  else if hq : m < n / k then
    { s := n - (m + 1) * k, L := 2 * k, r := k, hLpos := by omega, hrL := by omega,
      hsL := by
        have hmul1 : (m + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq
        have hmul2 : 2 * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega)
        have hdiv : (n / k) * k ≤ n := Nat.div_mul_le_self n k
        omega
      hLmax := le_rfl,
      isGuarded := true, hguard := by simp; omega }
  else
    { s := 0, L := n % k + k, r := n % k, hLpos := by omega, hrL := by omega,
      hsL := by
        have hrem : n % k < k := Nat.mod_lt n (by omega)
        omega
      hLmax := by
        have hrem : n % k < k := Nat.mod_lt n (by omega)
        omega
      isGuarded := true, hguard := by simp }

private def fpeEvenBlocks (n k : ℕ) : List (FpeBlockSpec n k) :=
  if hk : 1 ≤ k then
    if hn : 1 ≤ n then
      if hle : n ≤ 2 * k then
        [{ s := 0, L := n, r := n, hLpos := hn, hrL := le_rfl, hsL := by omega, hLmax := hle,
           isGuarded := false, hguard := by simp }]
      else
        let M := if n % k = 0 then n / k else n / k + 1
        ((List.range M).filter (fun m => m % 2 = 0)).attach.map fun x =>
          mkBlockM n k hk (by omega) x.1 (List.mem_range.mp (List.mem_filter.mp x.2).1)
    else []
  else []

private def fpeOddBlocks (n k : ℕ) : List (FpeBlockSpec n k) :=
  if hk : 1 ≤ k then
    if hn : 1 ≤ n then
      if hle : n ≤ 2 * k then []
      else
        let M := if n % k = 0 then n / k else n / k + 1
        ((List.range M).filter (fun m => m % 2 = 1)).attach.map fun x =>
          mkBlockM n k hk (by omega) x.1 (List.mem_range.mp (List.mem_filter.mp x.2).1)
    else []
  else []

private theorem mkBlockM_disjoint_of_gap {n k : ℕ} (hk : 1 ≤ k) (hgt : 2 * k < n)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < if n % k = 0 then n / k else n / k + 1)
    (hm₂ : m₂ < if n % k = 0 then n / k else n / k + 1) (hgap : m₁ + 2 ≤ m₂) :
    (mkBlockM n k hk hgt m₂ hm₂).s + (mkBlockM n k hk hgt m₂ hm₂).L ≤
      (mkBlockM n k hk hgt m₁ hm₁).s := by
  have hdiv : (n / k) * k + n % k = n := by have := Nat.div_add_mod n k; linarith
  have hrem_lt : n % k < k := Nat.mod_lt n (by omega)
  unfold mkBlockM
  by_cases h10 : m₁ = 0
  · rw [dite_eq_left h10]
    have h20 : m₂ ≠ 0 := by omega
    rw [dite_eq_right h20]
    by_cases h2q : m₂ < n / k
    · rw [dite_eq_left h2q]; dsimp only
      have hmul1 : (m₂ + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k h2q
      have hmul2 : 3 * k ≤ (m₂ + 1) * k := Nat.mul_le_mul_right k (by omega)
      omega
    · rw [dite_eq_right h2q]; dsimp only
      have hq2 : 2 ≤ n / k := by
        have := Nat.div_le_div_right (c := k) (show 2 * k ≤ n by omega)
        rw [Nat.mul_div_cancel _ (by omega)] at this; exact this
      have h2k : 2 * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq2
      omega
  · rw [dite_eq_right h10]
    have h1q : m₁ < n / k := by split_ifs at hm₂ <;> omega
    rw [dite_eq_left h1q]
    have h20 : m₂ ≠ 0 := by omega
    rw [dite_eq_right h20]
    by_cases h2q : m₂ < n / k
    · rw [dite_eq_left h2q]; dsimp only
      have hmul1 : (m₁ + 1) * k + 2 * k ≤ (m₂ + 1) * k := by
        have := Nat.mul_le_mul_right k (show m₁ + 1 + 2 ≤ m₂ + 1 by omega)
        rwa [add_mul] at this
      have hmul2 : (m₂ + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k h2q
      omega
    · rw [dite_eq_right h2q]; dsimp only
      have hrem_pos : n % k ≠ 0 := by intro h0; rw [ite_eq_left h0] at hm₂; omega
      have hm2_eq : m₂ = n / k := by rw [ite_eq_right hrem_pos] at hm₂; omega
      have hmul : (m₁ + 1) * k + k ≤ (n / k) * k := by
        have := Nat.mul_le_mul_right k (show m₁ + 2 ≤ n / k by omega)
        have hre : (m₁ + 2) * k = (m₁ + 1) * k + k := by ring
        omega
      omega

private theorem fpeBlocks_pairwise_disjoint_support {n k : ℕ} (bs : List (FpeBlockSpec n k))
    (hdisj : bs.Pairwise fun b₁ b₂ => b₁.s + b₁.L ≤ b₂.s ∨ b₂.s + b₂.L ≤ b₁.s) :
    (bs.map fun b => fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).Pairwise
      fun C₁ C₂ => Disjoint C₁.support C₂.support := by
  rw [List.pairwise_map]
  refine hdisj.imp fun {b₁ b₂} h => ?_
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  have hb1 := support_fpeBlockCircuit_bounds n b₁.s b₁.L b₁.r b₁.hLpos b₁.hrL b₁.hsL q hq1
  have hb2 := support_fpeBlockCircuit_bounds n b₂.s b₂.L b₂.r b₂.hLpos b₂.hrL b₂.hsL q hq2
  omega

private theorem pairwise_attach_val {α : Type*} {l : List α} {R : α → α → Prop}
    (h : l.Pairwise R) : l.attach.Pairwise fun a b => R a.1 b.1 := by
  have heq : l.attach.map (fun x : { x // x ∈ l } => x.1) = l := by
    simp
  exact List.pairwise_map.mp (heq.symm ▸ h)

private theorem fpeEvenBlocks_pairwise (n k : ℕ) :
    (fpeEvenBlocks n k).Pairwise fun b₁ b₂ => b₁.s + b₁.L ≤ b₂.s ∨ b₂.s + b₂.L ≤ b₁.s := by
  unfold fpeEvenBlocks
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk]
    by_cases hn : 1 ≤ n
    · rw [dite_eq_left hn]
      by_cases hle : n ≤ 2 * k
      · rw [dite_eq_left hle]; simp
      · rw [dite_eq_right hle, List.pairwise_map]
        have hpw : ((List.range (if n % k = 0 then n / k else n / k + 1)).filter
            (fun m => m % 2 = 0)).Pairwise (fun a b => a + 2 ≤ b) := by
          have hlt := (List.pairwise_lt_range
            (n := if n % k = 0 then n / k else n / k + 1)).filter (fun m => m % 2 = 0)
          refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hlt
          simp only [List.mem_filter, decide_eq_true_eq] at ha hb; omega
        exact (pairwise_attach_val hpw).imp fun {a b} hab =>
          Or.inr (mkBlockM_disjoint_of_gap hk (by omega) _ _ hab)
    · rw [dite_eq_right hn]; simp
  · rw [dite_eq_right hk]; simp

private theorem fpeOddBlocks_pairwise (n k : ℕ) :
    (fpeOddBlocks n k).Pairwise fun b₁ b₂ => b₁.s + b₁.L ≤ b₂.s ∨ b₂.s + b₂.L ≤ b₁.s := by
  unfold fpeOddBlocks
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk]
    by_cases hn : 1 ≤ n
    · rw [dite_eq_left hn]
      by_cases hle : n ≤ 2 * k
      · rw [dite_eq_left hle]; simp
      · rw [dite_eq_right hle, List.pairwise_map]
        have hpw : ((List.range (if n % k = 0 then n / k else n / k + 1)).filter
            (fun m => m % 2 = 1)).Pairwise (fun a b => a + 2 ≤ b) := by
          have hlt := (List.pairwise_lt_range
            (n := if n % k = 0 then n / k else n / k + 1)).filter (fun m => m % 2 = 1)
          refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hlt
          simp only [List.mem_filter, decide_eq_true_eq] at ha hb; omega
        exact (pairwise_attach_val hpw).imp fun {a b} hab =>
          Or.inr (mkBlockM_disjoint_of_gap hk (by omega) _ _ hab)
    · rw [dite_eq_right hn]; simp
  · rw [dite_eq_right hk]; simp

/-- The 2-round nearest-neighbor 1D approximate FPE circuit on `2 * n` qubits with block size
parameter `k` (`arXiv:2504.20832`, Section 2.3, Fig. 4). -/
noncomputable def approxFpeCircuit (n k : ℕ) : LineCircuit (2 * n) :=
  LineCircuit.mergeList ((fpeEvenBlocks n k).map fun b => fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL)
    (fpeBlocks_pairwise_disjoint_support _ (fpeEvenBlocks_pairwise n k)) ++
  LineCircuit.mergeList ((fpeOddBlocks n k).map fun b => fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL)
    (fpeBlocks_pairwise_disjoint_support _ (fpeOddBlocks_pairwise n k))

theorem depth_approxFpeCircuit_le (n k : ℕ) :
    (approxFpeCircuit n k).depth ≤ 96 * k + 2 := by
  rw [approxFpeCircuit, LineCircuit.depth_append]
  have hbound : ∀ (bs : List (FpeBlockSpec n k))
      (hdisj : (bs.map fun b => fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).Pairwise
        fun C₁ C₂ => Disjoint C₁.support C₂.support),
      (LineCircuit.mergeList (bs.map fun b => fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL)
        hdisj).depth ≤ 48 * k + 1 := by
    intro bs hdisj
    refine LineCircuit.depth_mergeList_le _ hdisj (48 * k + 1) fun C hC => ?_
    rw [List.mem_map] at hC
    obtain ⟨b, _, rfl⟩ := hC
    have h1 := depth_fpeBlockCircuit_le n b.s b.L b.r b.hrL b.hsL
    have h2 := b.hLmax
    omega
  have h1 := hbound _ (fpeBlocks_pairwise_disjoint_support _ (fpeEvenBlocks_pairwise n k))
  have h2 := hbound _ (fpeBlocks_pairwise_disjoint_support _ (fpeOddBlocks_pairwise n k))
  omega

/-- All-blocks guard condition for `approxFpeCircuit n k` with threshold `T`. -/
private def AllBlocksGood (n k T : ℕ) (j : ZMod (2 ^ n)) : Prop :=
  ∀ b ∈ fpeEvenBlocks n k ++ fpeOddBlocks n k,
    b.isGuarded = true → GoodGuard n b.s b.r k T j

private theorem length_allBlocks_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fpeEvenBlocks n k ++ fpeOddBlocks n k).length ≤ n := by
  simp only [List.length_append, fpeEvenBlocks, fpeOddBlocks, dite_eq_left hk, dite_eq_left hn]
  by_cases hle : n ≤ 2 * k
  · simp only [dite_eq_left hle, List.length_singleton, List.length_nil]; omega
  · simp only [dite_eq_right hle, List.length_map, List.length_attach]
    set M := if n % k = 0 then n / k else n / k + 1
    have hpart : ((List.range M).filter (fun m => m % 2 = 0)).length +
        ((List.range M).filter (fun m => m % 2 = 1)).length = M := by
      have h1 : ∀ l : List ℕ,
          (l.filter (fun m => decide (m % 2 = 0))).length +
          (l.filter (fun m => decide (m % 2 = 1))).length = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          have : x % 2 = 0 ∨ x % 2 = 1 := by omega
          rcases this with hx | hx <;> simp [hx] <;> omega
      rw [h1 (List.range M), List.length_range]
    rw [hpart]
    have hdiv : (n / k) * k + n % k = n := by have := Nat.div_add_mod n k; linarith
    by_cases hrem : n % k = 0
    · simp only [M, ite_eq_left hrem]; exact Nat.div_le_self n k
    · simp only [M, ite_eq_right hrem]
      by_cases hk1 : k = 1
      · subst hk1; exact absurd (Nat.mod_one n) hrem
      · have : 2 * (n / k) ≤ (n / k) * k := by
          rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
        have : 2 ≤ n / k := by
          have := Nat.div_le_div_right (c := k) (show 2 * k ≤ n by omega)
          rw [Nat.mul_div_cancel _ (by omega)] at this; exact this
        omega

private theorem count_mem_interval_allBlocks {n k : ℕ} (hk : 1 ≤ k) (ℓ : Fin n) :
    ((fpeEvenBlocks n k ++ fpeOddBlocks n k).filter
      (fun b => decide (n - b.s - b.r ≤ ℓ.val ∧ ℓ.val < n - b.s))).length = 1 := by
  have hn : 1 ≤ n := by have := ℓ.isLt; omega
  let p : FpeBlockSpec n k → Bool := fun b => decide (n - b.s - b.r ≤ ℓ.val ∧ ℓ.val < n - b.s)
  unfold fpeEvenBlocks fpeOddBlocks
  simp only [dite_eq_left hk, dite_eq_left hn]
  by_cases hle : n ≤ 2 * k
  · simp only [dite_eq_left hle, List.append_nil, List.filter_cons, List.filter_nil]
    simp
  · simp only [dite_eq_right hle]
    set M := if n % k = 0 then n / k else n / k + 1
    have hdiv : (n / k) * k + n % k = n := by have := Nat.div_add_mod n k; linarith
    have hrem_lt : n % k < k := Nat.mod_lt n (by omega)
    let m₀ : ℕ := ℓ.val / k
    have hm₀_lt : m₀ < M := by
      have h1 : ℓ.val < n := ℓ.isLt
      by_cases hrem : n % k = 0
      · simp only [M, ite_eq_left hrem, m₀]
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      · simp only [M, ite_eq_right hrem, m₀]
        have : ℓ.val / k ≤ n / k := Nat.div_le_div_right (by omega)
        omega
    have hp_iff : ∀ (m : ℕ) (hm : m < M),
        p (mkBlockM n k hk (by omega) m hm) = true ↔ m = m₀ := by
      intro m hm
      simp only [p, decide_eq_true_eq]
      unfold mkBlockM
      have hℓ := ℓ.isLt
      have hdiv_m₀ : m₀ * k ≤ ℓ.val ∧ ℓ.val < m₀ * k + k := by
        have hdm := Nat.div_add_mod ℓ.val k
        have hml := Nat.mod_lt ℓ.val (by omega : 0 < k)
        have hcomm : m₀ * k = k * (ℓ.val / k) := mul_comm _ _
        omega
      by_cases h0 : m = 0
      · rw [dite_eq_left h0]; dsimp only
        subst h0
        have hsub : n - (n - k) = k := by omega
        rw [hsub, Nat.sub_self]
        constructor
        · intro h; symm; exact Nat.div_eq_of_lt (by omega)
        · intro h; have : m₀ = 0 := h.symm; rw [this, zero_mul] at hdiv_m₀; omega
      · rw [dite_eq_right h0]
        by_cases hq : m < n / k
        · rw [dite_eq_left hq]; dsimp only
          have hmul : (m + 1) * k ≤ n := by
            have : (m + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq; omega
          have hmk : (m + 1) * k = m * k + k := by ring
          have hsub : n - (n - (m + 1) * k) = m * k + k := by omega
          rw [hsub, Nat.add_sub_cancel]
          constructor
          · intro h
            have h1 : m ≤ m₀ := (Nat.le_div_iff_mul_le (by omega)).mpr h.1
            have h2 : m₀ < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
            omega
          · intro h; subst h; omega
        · rw [dite_eq_right hq]; dsimp only
          have hrem_ne : n % k ≠ 0 := by intro h; simp only [M, ite_eq_left h] at hm; omega
          have hm_eq : m = n / k := by simp only [M, ite_eq_right hrem_ne] at hm; omega
          have hsub0 : n - 0 = n := Nat.sub_zero n
          have hsub1 : n - n % k = (n / k) * k := by omega
          rw [hsub0, hsub1]
          constructor
          · intro h
            have h1 : n / k ≤ m₀ := (Nat.le_div_iff_mul_le (by omega)).mpr h.1
            have h2 : m₀ ≤ n / k := Nat.div_le_div_right (by omega)
            omega
          · intro h; rw [← h, hm_eq] at hdiv_m₀; omega
    have hcount_sub : ∀ (r : ℕ),
        ((((List.range M).filter (fun m => m % 2 = r)).attach.map
          fun x => mkBlockM n k hk (by omega) x.1
            (List.mem_range.mp (List.mem_filter.mp x.2).1)).filter p).length =
          if m₀ % 2 = r then 1 else 0 := by
      intro r
      let l := (List.range M).filter (fun m => m % 2 = r)
      rw [List.filter_map, List.length_map]
      have hcongr : l.attach.filter (p ∘ fun x => mkBlockM n k hk (by omega) x.1
            (List.mem_range.mp (List.mem_filter.mp x.2).1)) =
          l.attach.filter (fun x => x.1 == m₀) := by
        refine List.filter_congr fun x _ => ?_
        have hm' := List.mem_range.mp (List.mem_filter.mp x.2).1
        rw [Function.comp_apply, Bool.eq_iff_iff, beq_iff_eq]
        exact hp_iff x.1 hm'
      rw [hcongr]
      have hmap_len : (l.attach.filter (fun x => x.1 == m₀)).length =
          (l.filter (fun m => m == m₀)).length := by
        have h1 : (l.attach.map (fun x => x.1)).filter (fun m => m == m₀) =
            (l.attach.filter (fun x => x.1 == m₀)).map (fun x => x.1) := by
          rw [List.filter_map]; rfl
        have h2 : l.attach.map (fun x => x.1) = l := by simp
        rw [h2] at h1
        rw [h1, List.length_map]
      rw [hmap_len]
      simp only [l, List.filter_filter]
      by_cases hmod : m₀ % 2 = r
      · rw [ite_eq_left hmod]
        have hsub : ∀ m ∈ List.range M,
            ((m == m₀) && decide (m % 2 = r)) = (m == m₀) := by
          intro m _
          by_cases h : m = m₀
          · subst h; simp [hmod]
          · simp [h]
        rw [List.filter_congr hsub]
        have hlen : ∀ (N : ℕ), m₀ < N →
            ((List.range N).filter (fun m => m == m₀)).length = 1 := by
          intro N
          induction N with
          | zero => intro hN; exact absurd hN (Nat.not_lt_zero _)
          | succ N ih =>
            intro hN
            rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
              List.filter_nil]
            by_cases heq : N = m₀
            · subst heq
              have hnil : (List.range m₀).filter (fun m => m == m₀) = [] :=
                List.filter_eq_nil_iff.mpr fun m hm => by
                  rw [List.mem_range] at hm; simp [Nat.ne_of_lt hm]
              rw [hnil]; simp
            · simp [heq, ih (by omega)]
        exact hlen M hm₀_lt
      · rw [ite_eq_right hmod]
        have heq : ((List.range M).filter (fun m => (m == m₀) && decide (m % 2 = r))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro m _
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
          intro h1 h2; subst h1; exact hmod h2
        rw [heq]; rfl
    rw [List.filter_append, List.length_append, hcount_sub 0, hcount_sub 1]
    have : m₀ % 2 = 0 ∨ m₀ % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]

private theorem fpe_telescoping {n k T : ℕ} (hT : 2 ≤ T) (j : ZMod (2 ^ n)) :
    ∀ (bs : List (FpeBlockSpec n k)) (a : Fin n → Bool),
      (∀ b ∈ bs, b.isGuarded = true → GoodGuard n b.s b.r k T j) →
      ‖unitaryEquiv
            (bs.foldr (fun b acc => acc * (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix) 1)
            (meshedProd n (ket a) (fourierState n j)) -
          meshedProd n (ket (bs.foldl (fun acc b => xorRange n b.s b.r j acc) a))
            (fourierState n j)‖ ≤
        ((bs.filter fun b => b.isGuarded).length : ℝ) * (2 / Real.sqrt T)
  | [], a, _ => by simp
  | b :: rest, a, hbg => by
      simp only [List.foldr_cons, List.foldl_cons, unitaryEquiv_mul, List.filter_cons]
      let Urest :=
        rest.foldr (fun b acc => acc * (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix) 1
      let a₁ := xorRange n b.s b.r j a
      let a₂ := rest.foldl (fun acc b => xorRange n b.s b.r j acc) a₁
      have hrest := fpe_telescoping hT j rest a₁ (fun b' hb' => hbg b' (List.mem_cons_of_mem b hb'))
      have htri :
          ‖unitaryEquiv Urest
                (unitaryEquiv (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix
                  (meshedProd n (ket a) (fourierState n j))) -
              meshedProd n (ket a₂) (fourierState n j)‖ ≤
            ‖unitaryEquiv (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix
                  (meshedProd n (ket a) (fourierState n j)) -
                meshedProd n (ket a₁) (fourierState n j)‖ +
              ‖unitaryEquiv Urest (meshedProd n (ket a₁) (fourierState n j)) -
                meshedProd n (ket a₂) (fourierState n j)‖ := by
        calc _ ≤ ‖unitaryEquiv Urest
                    (unitaryEquiv (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix
                      (meshedProd n (ket a) (fourierState n j))) -
                  unitaryEquiv Urest (meshedProd n (ket a₁) (fourierState n j))‖ +
                ‖unitaryEquiv Urest (meshedProd n (ket a₁) (fourierState n j)) -
                  meshedProd n (ket a₂) (fourierState n j)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
      cases hgb : b.isGuarded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hguard := b.hguard
        rw [hgb] at hguard
        simp only [Bool.false_eq_true, ↓reduceIte] at hguard
        rcases hguard with ⟨hLr, hsLn⟩
        have hex : unitaryEquiv (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix
              (meshedProd n (ket a) (fourierState n j)) =
            meshedProd n (ket a₁) (fourierState n j) := by
          rcases b with ⟨s, L, r, _, hrL, hsL, _, isG, _⟩
          dsimp only at hLr hsLn a₁
          subst hLr
          exact fpeBlockCircuit_exact n s L hsLn a j
        rw [hex]
        exact hrest
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hguard := b.hguard
        rw [hgb] at hguard
        simp only [↓reduceIte] at hguard
        have hbgb := hbg b List.mem_cons_self hgb
        have hstep : ‖unitaryEquiv (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix
              (meshedProd n (ket a) (fourierState n j)) -
            meshedProd n (ket a₁) (fourierState n j)‖ ≤ 2 / Real.sqrt T := by
          rcases b with ⟨s, L, r, _, hrL, hsL, _, isG, _⟩
          dsimp only at hguard hbgb a₁
          subst hguard
          exact norm_fpeBlockCircuit_guarded_le n s r k T hsL hT a j hbgb
        linarith

private theorem approxFpeCircuit_good_error_le {n k T : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hT : 2 ≤ T)
    (j : ZMod (2 ^ n)) (hgood : AllBlocksGood n k T j) :
    ‖unitaryEquiv (fpeAB n) (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n j)) -
        unitaryEquiv (approxFpeCircuit n k).matrix
          (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n j))‖ ≤
      2 * (n : ℝ) / Real.sqrt T := by
  let allBs := fpeEvenBlocks n k ++ fpeOddBlocks n k
  have hmat : (approxFpeCircuit n k).matrix =
      allBs.foldr (fun b acc => acc * (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix) 1 := by
    rw [approxFpeCircuit, LineCircuit.matrix_append, LineCircuit.matrix_mergeList,
      LineCircuit.matrix_mergeList]
    simp only [allBs, List.foldr_append, List.foldr_map]
    have hfold_mul : ∀ (bs : List (FpeBlockSpec n k))
        (init : unitaryGroup (Fin (2 * n) → Bool) ℂ),
        bs.foldr (fun b acc => acc * (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix) init =
          init *
            bs.foldr (fun b acc => acc * (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix) 1 := by
      intro bs
      induction bs with
      | nil => intro init; simp
      | cons b rest ih =>
        intro init; simp only [List.foldr_cons]; rw [ih init, ih 1, one_mul, mul_assoc]
    conv_rhs => rw [hfold_mul (fpeEvenBlocks n k)]
  have ha_zero :
      allBs.foldl (fun acc b => xorRange n b.s b.r j acc) ((bitsEquivZMod n).symm j) =
        fun _ => false := by
    have hfold_bit : ∀ (bs : List (FpeBlockSpec n k)) (a : Fin n → Bool) (ℓ : Fin n),
        (bs.foldl (fun acc b => xorRange n b.s b.r j acc) a) ℓ =
          if (bs.filter fun b => decide (n - b.s - b.r ≤ ℓ.val ∧ ℓ.val < n - b.s)).length % 2 = 1
          then a ℓ ^^ (bitsEquivZMod n).symm j ℓ else a ℓ := by
      intro bs
      induction bs with
      | nil => intro a ℓ; simp
      | cons b rest ih =>
        intro a ℓ
        simp only [List.foldl_cons, List.filter_cons, ih, xorRange_apply]
        by_cases h : n - b.s - b.r ≤ ℓ.val ∧ ℓ.val < n - b.s
        · simp only [decide_eq_true h, ite_eq_left h, ↓reduceIte, List.length_cons]
          set cnt := (rest.filter fun b =>
            decide (n - b.s - b.r ≤ ℓ.val ∧ ℓ.val < n - b.s)).length
          by_cases hp : cnt % 2 = 1
          · have hp' : ¬(cnt + 1) % 2 = 1 := by omega
            rw [ite_eq_left hp, ite_eq_right hp']
            cases a ℓ <;> cases (bitsEquivZMod n).symm j ℓ <;> rfl
          · have hp' : (cnt + 1) % 2 = 1 := by omega
            rw [ite_eq_right hp, ite_eq_left hp']
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ite_eq_right h]
    funext ℓ
    rw [hfold_bit allBs ((bitsEquivZMod n).symm j) ℓ, count_mem_interval_allBlocks hk ℓ]
    simp
  have hfpe_exact :
      unitaryEquiv (fpeAB n) (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n j)) =
        meshedProd n (ket (fun _ => false)) (fourierState n j) := by
    have hj : j = bitsEquivZMod n ((bitsEquivZMod n).symm j) :=
      (Equiv.apply_symm_apply (bitsEquivZMod n) j).symm
    conv_lhs => rw [hj]
    rw [fpeAB_eval_ket_fourier, ← hj]
    congr 2; funext i; simp
  have hguarded_le : (allBs.filter fun b => b.isGuarded).length ≤ n :=
    le_trans (List.length_filter_le _ _) (length_allBlocks_le hn hk)
  rw [norm_sub_rev, hmat, hfpe_exact, ← ha_zero]
  calc ‖unitaryEquiv
          (allBs.foldr (fun b acc => acc * (fpeBlockCircuit n b.s b.L b.r b.hrL b.hsL).matrix) 1)
          (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n j)) -
        meshedProd n
          (ket (allBs.foldl (fun acc b => xorRange n b.s b.r j acc) ((bitsEquivZMod n).symm j)))
          (fourierState n j)‖
      ≤ ((allBs.filter fun b => b.isGuarded).length : ℝ) * (2 / Real.sqrt T) :=
        fpe_telescoping hT j allBs ((bitsEquivZMod n).symm j) hgood
    _ ≤ (n : ℝ) * (2 / Real.sqrt T) := by
        have : ((allBs.filter fun b => b.isGuarded).length : ℝ) ≤ n := by exact_mod_cast hguarded_le
        gcongr
    _ = 2 * (n : ℝ) / Real.sqrt T := by ring

/-- Cardinality of bad `j : ZMod (2^n)` for a single guarded block is `≤ 2 * T * 2^(n - k)`. -/
private theorem card_bad_guard_le {n s r k T : ℕ} (hsrk : s + (r + k) ≤ n)
    [DecidablePred (GoodGuard n s r k T)] :
    (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬GoodGuard n s r k T j).card ≤
      2 * T * 2 ^ (n - k) := by
  let p := n - s - (r + k)
  have hpk : p + k ≤ n := by omega
  let e : ZMod (2 ^ n) ≃ Fin (2 ^ p) × Fin (2 ^ k) × Fin (2 ^ (n - p - k)) :=
    { toFun := fun j =>
        (⟨j.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩,
         ⟨(j.val / 2 ^ p) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩,
         ⟨j.val / 2 ^ (p + k), by
           rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
             show n - p - k + (p + k) = n by omega]
           exact ZMod.val_lt j⟩)
      invFun := fun t =>
        ((t.1.val + t.2.1.val * 2 ^ p + t.2.2.val * 2 ^ (p + k) : ℕ) : ZMod (2 ^ n))
      left_inv := fun j => by
        have h1 := Nat.div_add_mod j.val (2 ^ p)
        have h2 := Nat.div_add_mod (j.val / 2 ^ p) (2 ^ k)
        have h3 : (j.val / 2 ^ p) / 2 ^ k = j.val / 2 ^ (p + k) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add]
        have hsum : j.val % 2 ^ p + (j.val / 2 ^ p) % 2 ^ k * 2 ^ p +
            j.val / 2 ^ (p + k) * 2 ^ (p + k) = j.val := by
          rw [h3] at h2
          calc j.val % 2 ^ p + (j.val / 2 ^ p) % 2 ^ k * 2 ^ p +
                  j.val / 2 ^ (p + k) * 2 ^ (p + k)
              = 2 ^ p * (2 ^ k * (j.val / 2 ^ (p + k)) + (j.val / 2 ^ p) % 2 ^ k) +
                  j.val % 2 ^ p := by rw [pow_add]; ring
            _ = 2 ^ p * (j.val / 2 ^ p) + j.val % 2 ^ p := by rw [h2]
            _ = j.val := h1
        dsimp only
        rw [hsum, ZMod.natCast_zmod_val]
      right_inv := fun ⟨a, b, c⟩ => by
        have hlt : a.val + b.val * 2 ^ p + c.val * 2 ^ (p + k) < 2 ^ n := by
          have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
          have hpow : 2 ^ n = 2 ^ (n - p - k) * 2 ^ (p + k) := by
            rw [← pow_add, show n - p - k + (p + k) = n by omega]
          have h1 : a.val + b.val * 2 ^ p < 2 ^ (p + k) := by
            have hstep : (b.val + 1) * 2 ^ p ≤ 2 ^ k * 2 ^ p := Nat.mul_le_mul_right _ hb
            rw [add_mul, one_mul] at hstep; rw [pow_add, mul_comm (2 ^ p)]; omega
          have h2 : (c.val + 1) * 2 ^ (p + k) ≤ 2 ^ (n - p - k) * 2 ^ (p + k) :=
            Nat.mul_le_mul_right _ hc
          rw [add_mul, one_mul] at h2; omega
        have hval : ((a.val + b.val * 2 ^ p + c.val * 2 ^ (p + k) : ℕ) : ZMod (2 ^ n)).val =
            a.val + b.val * 2 ^ p + c.val * 2 ^ (p + k) := ZMod.val_natCast_of_lt hlt
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · dsimp only; rw [hval]
          have hre : a.val + b.val * 2 ^ p + c.val * 2 ^ (p + k) =
              a.val + (b.val + c.val * 2 ^ k) * 2 ^ p := by rw [pow_add]; ring
          rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        · dsimp only; rw [hval]
          have hre : a.val + b.val * 2 ^ p + c.val * 2 ^ (p + k) =
              a.val + (b.val + c.val * 2 ^ k) * 2 ^ p := by rw [pow_add]; ring
          rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a.isLt, zero_add,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
        · dsimp only; rw [hval]
          have h1 : a.val + b.val * 2 ^ p < 2 ^ (p + k) := by
            have ha := a.isLt; have hb := b.isLt
            have hstep : (b.val + 1) * 2 ^ p ≤ 2 ^ k * 2 ^ p := Nat.mul_le_mul_right _ hb
            rw [add_mul, one_mul] at hstep; rw [pow_add, mul_comm (2 ^ p)]; omega
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add] }
  let badMid : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter fun b => ¬(T ≤ b.val ∧ b.val + T < 2 ^ k)
  have hbadMid_card : badMid.card ≤ 2 * T := by
    have hsub : badMid ⊆
        (Finset.univ.filter fun b : Fin (2 ^ k) => b.val < T) ∪
        (Finset.univ.filter fun b : Fin (2 ^ k) => 2 ^ k - T ≤ b.val) := by
      intro b hb
      simp only [badMid, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hb ⊢
      omega
    have h1 : (Finset.univ.filter fun b : Fin (2 ^ k) => b.val < T).card ≤ T := by
      calc (Finset.univ.filter fun b : Fin (2 ^ k) => b.val < T).card
          = ((Finset.univ.filter fun b : Fin (2 ^ k) => b.val < T).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range T).card := by
            refine Finset.card_le_card fun x hx => ?_
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx ⊢
            obtain ⟨b, hb, rfl⟩ := hx; exact hb.2
        _ = T := Finset.card_range T
    have h2 : (Finset.univ.filter fun b : Fin (2 ^ k) => 2 ^ k - T ≤ b.val).card ≤ T := by
      calc (Finset.univ.filter fun b : Fin (2 ^ k) => 2 ^ k - T ≤ b.val).card
          = ((Finset.univ.filter fun b : Fin (2 ^ k) => 2 ^ k - T ≤ b.val).image
              (fun b : Fin (2 ^ k) => 2 ^ k - 1 - b.val)).card := by
            symm
            refine Finset.card_image_of_injOn fun b₁ _ b₂ _ h => ?_
            have h1 := b₁.isLt; have h2 := b₂.isLt; exact Fin.ext (by omega)
        _ ≤ (Finset.range T).card := by
            refine Finset.card_le_card fun x hx => ?_
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx ⊢
            obtain ⟨b, hb, rfl⟩ := hx; have := b.isLt; omega
        _ = T := Finset.card_range T
    calc badMid.card
        ≤ ((Finset.univ.filter fun b : Fin (2 ^ k) => b.val < T) ∪
            (Finset.univ.filter fun b : Fin (2 ^ k) => 2 ^ k - T ≤ b.val)).card :=
          Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ T + T := Nat.add_le_add h1 h2
      _ = 2 * T := by omega
  calc (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬GoodGuard n s r k T j).card
      = (Finset.univ ×ˢ (badMid ×ˢ (Finset.univ : Finset (Fin (2 ^ (n - p - k)))))).card := by
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
            badMid, goodGuard_iff] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact e.injective h
        · intro t ht
          refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            badMid, goodGuard_iff] at ht ⊢
          have heq : (e (e.symm t)).2.1 = t.2.1 := congrArg (fun u => u.2.1) (e.apply_symm_apply t)
          have hval : ((e.symm t).val / 2 ^ p) % 2 ^ k = t.2.1.val := congrArg Fin.val heq
          simpa [p, hval] using ht
    _ = 2 ^ p * (badMid.card * 2 ^ (n - p - k)) := by simp [Finset.card_product]
    _ = badMid.card * 2 ^ (n - k) := by
        have hpow : 2 ^ p * 2 ^ (n - p - k) = 2 ^ (n - k) := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ p * (badMid.card * 2 ^ (n - p - k))
            = badMid.card * (2 ^ p * 2 ^ (n - p - k)) := by ring
          _ = badMid.card * 2 ^ (n - k) := by rw [hpow]
    _ ≤ 2 * T * 2 ^ (n - k) := Nat.mul_le_mul_right _ hbadMid_card

/-- Total bad-set fraction bound: `|B| / 2^n ≤ 2 * n * T / 2^k` (for all `n ≥ 1, k ≥ 1`). -/
private theorem bad_set_fraction_le {n k T : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    [DecidablePred (AllBlocksGood n k T)] :
    ((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j).card : ℝ) /
        (2 ^ n : ℝ) ≤
      2 * (n : ℝ) * (T : ℝ) / (2 ^ k : ℝ) := by
  classical
  by_cases hle : n ≤ 2 * k
  · have hemp : (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      rw [not_not]
      intro b hb hg
      simp only [fpeEvenBlocks, fpeOddBlocks, dite_eq_left hk, dite_eq_left hn, dite_eq_left hle,
        List.append_nil, List.mem_singleton] at hb
      subst hb; simp at hg
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hk_le_n : k ≤ n := by omega
    let allBs := fpeEvenBlocks n k ++ fpeOddBlocks n k
    have hsub : (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j) ⊆
        (allBs.filter fun b => b.isGuarded).toFinset.biUnion fun b =>
          Finset.univ.filter fun j : ZMod (2 ^ n) => ¬GoodGuard n b.s b.r k T j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AllBlocksGood, not_forall] at hj
      obtain ⟨b, hb, hg, hng⟩ := hj
      rw [Finset.mem_biUnion]
      refine ⟨b, ?_, by simp [hng]⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨hb, hg⟩
    have hcard_le : (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j).card ≤
        n * (2 * T * 2 ^ (n - k)) := by
      calc (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j).card
          ≤ ((allBs.filter fun b => b.isGuarded).toFinset.biUnion fun b =>
              Finset.univ.filter fun j : ZMod (2 ^ n) => ¬GoodGuard n b.s b.r k T j).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ b ∈ (allBs.filter fun b => b.isGuarded).toFinset,
              (Finset.univ.filter fun j : ZMod (2 ^ n) => ¬GoodGuard n b.s b.r k T j).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ (allBs.filter fun b => b.isGuarded).toFinset, (2 * T * 2 ^ (n - k)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            simp only [List.mem_toFinset, List.mem_filter] at hb
            have hguard := b.hguard
            rw [hb.2] at hguard
            simp only [↓reduceIte] at hguard
            exact card_bad_guard_le (n := n) (s := b.s) (r := b.r) (k := k) (T := T)
              (by have := b.hsL; omega)
        _ = (allBs.filter fun b => b.isGuarded).toFinset.card * (2 * T * 2 ^ (n - k)) := by simp
        _ ≤ n * (2 * T * 2 ^ (n - k)) :=
            Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le _)
              (le_trans (List.length_filter_le _ _) (length_allBlocks_le hn hk)))
    have hcard_r : ((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j).card : ℝ) ≤
        (n : ℝ) * (2 * (T : ℝ) * (2 : ℝ) ^ (n - k)) := by
      exact_mod_cast hcard_le
    rw [div_le_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le_n]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    calc ((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬AllBlocksGood n k T j).card : ℝ)
        ≤ (n : ℝ) * (2 * (T : ℝ) * (2 : ℝ) ^ (n - k)) := hcard_r
      _ = 2 * (n : ℝ) * (T : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ n := by
          rw [← hpow]; field_simp [h2k]

/-! ### Entrywise Conjugation (`LineCircuit.conj`) and Conjugate FPE (`approxFpeBarCircuit`) -/

/-- Entrywise complex conjugate of a unitary matrix. -/
noncomputable def conjUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : unitaryGroup ι ℂ :=
  ⟨(U : Matrix ι ι ℂ).map (starRingEnd ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hmul : ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) y x = (1 : Matrix ι ι ℂ) y x :=
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) y) x
    have hconj := congrArg (starRingEnd ℂ) hmul
    rw [Matrix.mul_apply, map_sum, Matrix.one_apply] at hconj
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert hconj using 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.star_apply]
    · split_ifs <;> simp⟩

theorem conjUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (y x : ι) :
    (conjUnitary U : Matrix ι ι ℂ) y x = star ((U : Matrix ι ι ℂ) y x) := by
  rfl

theorem conjUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    conjUnitary (1 : unitaryGroup ι ℂ) = 1 := by
  apply Subtype.ext; ext y x
  rw [conjUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
  split_ifs <;> simp

theorem conjUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : unitaryGroup ι ℂ) :
    conjUnitary (U * V) = conjUnitary U * conjUnitary V := by
  apply Subtype.ext; ext y x
  rw [conjUnitary_apply, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
    star_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [star_mul', conjUnitary_apply, conjUnitary_apply]

/-- Entrywise complex conjugate of a `LineGate`. -/
noncomputable def LineGate.conj {W : ℕ} : LineGate W → LineGate W
  | .single q U => .single q (conjUnitary U)
  | .adj q hq U => .adj q hq (conjUnitary U)

private theorem LineGate.support_conj {W : ℕ} (g : LineGate W) :
    g.conj.support = g.support := by
  cases g <;> rfl

private theorem LineGate.matrix_conj {W : ℕ} (g : LineGate W) :
    g.conj.toPlacedGate.matrix = conjUnitary g.toPlacedGate.matrix := by
  cases g with
  | single q U =>
    apply Subtype.ext; ext y x
    change (place (LineGate.singleEmb q) (conjUnitary U) : Matrix _ _ ℂ) y x =
      star ((place (LineGate.singleEmb q) U : Matrix _ _ ℂ) y x)
    rw [place_apply, place_apply]
    split_ifs <;> simp [conjUnitary_apply]
  | adj q hq U =>
    apply Subtype.ext; ext y x
    change (place (LineGate.adjEmb q hq) (conjUnitary U) : Matrix _ _ ℂ) y x =
      star ((place (LineGate.adjEmb q hq) U : Matrix _ _ ℂ) y x)
    rw [place_apply, place_apply]
    split_ifs <;> simp [conjUnitary_apply]

/-- Entrywise complex conjugate of a depth-1 `LineLayer`. -/
noncomputable def LineLayer.conj {W : ℕ} (layer : LineLayer W) : LineLayer W :=
  ⟨layer.gates.map LineGate.conj, by
    rw [List.pairwise_map]
    exact layer.pairwise_disjoint.imp fun {g₁ g₂} h => by
      simpa [LineGate.support_conj] using h⟩

private theorem LineLayer.matrix_conj {W : ℕ} (layer : LineLayer W) :
    layer.conj.matrix = conjUnitary layer.matrix := by
  rcases layer with ⟨gs, hdisj⟩
  induction gs with
  | nil =>
    change (⟨[], List.Pairwise.nil⟩ : LineLayer W).matrix =
      conjUnitary (⟨[], hdisj⟩ : LineLayer W).matrix
    rw [LineLayer.matrix_mk_nil, conjUnitary_one]
  | cons g rest ih =>
    have hcons := List.pairwise_cons.mp hdisj
    have hpw : (g.conj :: rest.map LineGate.conj).Pairwise
        fun g₁ g₂ => Disjoint g₁.support g₂.support := by
      have h := (⟨g :: rest, hdisj⟩ : LineLayer W).conj.pairwise_disjoint
      simpa [LineLayer.conj] using h
    change (⟨g.conj :: rest.map LineGate.conj, hpw⟩ : LineLayer W).matrix =
      conjUnitary (⟨g :: rest, hdisj⟩ : LineLayer W).matrix
    rw [LineLayer.matrix_mk_cons, LineLayer.matrix_mk_cons, conjUnitary_mul,
      LineGate.matrix_conj, ← ih hcons.2]
    rfl

/-- Entrywise complex conjugate of a `LineCircuit` (preserves depth). -/
noncomputable def LineCircuit.conj {W : ℕ} (C : LineCircuit W) : LineCircuit W :=
  C.map LineLayer.conj

theorem LineCircuit.depth_conj {W : ℕ} (C : LineCircuit W) : C.conj.depth = C.depth := by
  simp [LineCircuit.conj, LineCircuit.depth_eq_length]

theorem LineCircuit.matrix_conj {W : ℕ} (C : LineCircuit W) :
    C.conj.matrix = conjUnitary C.matrix := by
  induction C with
  | nil => rw [LineCircuit.conj, List.map_nil, LineCircuit.matrix_nil, conjUnitary_one]
  | cons layer rest ih =>
    rw [LineCircuit.conj, List.map_cons, LineCircuit.matrix_cons, LineCircuit.matrix_cons,
      conjUnitary_mul, LineLayer.matrix_conj, ← ih]
    rfl

private theorem conjUnitary_fpeAB (n : ℕ) : conjUnitary (fpeAB n) = fpeBarAB n := by
  have hqft_conj : conjUnitary (qftOnQubits n) = star (qftOnQubits n) := by
    apply Subtype.ext; ext y x
    rw [conjUnitary_apply, Unitary.coe_star, Matrix.star_apply, qftOnQubits_apply,
      qftOnQubits_apply, mul_comm (bitsEquivZMod n x)]
  have hqft_star_conj : conjUnitary (star (qftOnQubits n)) = qftOnQubits n := by
    apply Subtype.ext; ext y x
    rw [conjUnitary_apply, Unitary.coe_star, Matrix.star_apply, star_star, qftOnQubits_apply,
      qftOnQubits_apply, mul_comm (bitsEquivZMod n x)]
  have hxor_conj : conjUnitary (xorBtoA n) = xorBtoA n := by
    apply Subtype.ext; ext y x
    rw [conjUnitary_apply, xorBtoA_apply]
    split_ifs <;> simp
  have honSecond_conj : ∀ U : unitaryGroup (Fin n → Bool) ℂ,
      conjUnitary (onSecond (ι := Fin n → Bool) U) = onSecond (conjUnitary U) := by
    intro U; apply Subtype.ext; ext y x
    rw [conjUnitary_apply, Cslib.Quantum.onSecond_apply, Cslib.Quantum.onSecond_apply]
    split_ifs <;> simp [conjUnitary_apply]
  have hreindex_conj : ∀ U : unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ,
      conjUnitary (reindexUnitary (meshedEquiv n) U) =
        reindexUnitary (meshedEquiv n) (conjUnitary U) := by
    intro U; apply Subtype.ext; ext y x
    rw [conjUnitary_apply, reindexUnitary_apply, reindexUnitary_apply, conjUnitary_apply]
  rw [fpeAB_eq_reindex, fpeBarAB_eq_reindex, hreindex_conj, conjUnitary_mul, conjUnitary_mul,
    honSecond_conj, honSecond_conj, hqft_conj, hxor_conj, hqft_star_conj]

/-- Conjugate 1D approximate FPE circuit `FPĒ_AB^{(ε)}` for Section 3 (`eq:backwardqft`). -/
noncomputable def approxFpeBarCircuit (n k : ℕ) : LineCircuit (2 * n) :=
  (approxFpeCircuit n k).conj

theorem depth_approxFpeBarCircuit_le (n k : ℕ) :
    (approxFpeBarCircuit n k).depth ≤ 96 * k + 2 := by
  rw [approxFpeBarCircuit, LineCircuit.depth_conj]
  exact depth_approxFpeCircuit_le n k

/-! ### Lemma 2.2 (`lem_FPE`, `eq_AFPE`) and Conjugate FPE (`eq:backwardqft`) -/

private theorem norm_meshedProd_eq (n : ℕ) (a b : Qubits n) :
    ‖meshedProd n a b‖ = ‖a‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_equiv (meshedEquiv n).symm
    (fun p => ‖(meshedProd n a b).ofLp ((meshedEquiv n).symm p)‖ ^ 2) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [meshedProd_apply, Equiv.apply_symm_apply, norm_mul, mul_pow]

/-- Shared orthogonal-branch state-distance bound: if two unitaries `U, V` agree on every
`j ∈ Bᶜ` to within `δ_good` on basis-Fourier inputs `|j⟩_A |φ(±j)⟩_B`, then
`‖((U - V) ⊗ I_E) ψ‖² ≤ δ_good² + 4 * P * (|B| / 2^n)`. -/
private theorem norm_sq_uniformT_bound {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (U V : unitaryGroup (Fin (2 * n) → Bool) ℂ) (P : ℝ) (hP : 0 ≤ P)
    (sgn : ZMod (2 ^ n) → ZMod (2 ^ n))
    (ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E))
    (β : ZMod (2 ^ n) → E → ℂ)
    (hnorm1 : ‖ψ‖ = 1)
    (hψ_eq : ∀ x m, ψ.ofLp (x, m) =
      β (bitsEquivZMod n (meshedEquiv n x).1) m *
        (fourierState n (sgn (bitsEquivZMod n (meshedEquiv n x).1))).ofLp (meshedEquiv n x).2)
    (huni : ∀ j l : ZMod (2 ^ n),
      ‖∑ m : E, β j m * star (β l m)‖ ≤ if j = l then P / (2 ^ n : ℝ) else 0)
    (good : ZMod (2 ^ n) → Prop) [DecidablePred good]
    {δ_good : ℝ}
    (hgood_bd : ∀ j : ZMod (2 ^ n), good j →
      ‖unitaryEquiv U (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (sgn j))) -
        unitaryEquiv V (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (sgn j)))‖ ≤
        δ_good) :
    ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ ^ 2 ≤
      δ_good ^ 2 +
        4 * P *
          (((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬good j).card : ℝ) / (2 ^ n : ℝ)) := by
  have horth : ∀ j l : ZMod (2 ^ n), j ≠ l → ∑ m : E, β j m * star (β l m) = 0 := by
    intro j l hjl
    have h := huni j l
    rw [ite_eq_right hjl] at h
    exact norm_le_zero_iff.mp h
  have hweight_le : ∀ j : ZMod (2 ^ n), ∑ m : E, ‖β j m‖ ^ 2 ≤ P / (2 ^ n : ℝ) := by
    intro j
    have h := huni j j
    rw [ite_eq_left rfl] at h
    have heq : ∑ m : E, β j m * star (β j m) = ((∑ m : E, ‖β j m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    exact h
  let u : ZMod (2 ^ n) → Qubits (2 * n) := fun j =>
    meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (sgn j))
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j => by
    rw [norm_meshedProd_eq, norm_ket, norm_fourierState, mul_one]
  have hψ_repr : ψ = WithLp.toLp 2 (fun p : (Fin (2 * n) → Bool) × E =>
      ∑ j : ZMod (2 ^ n), β j p.2 * (u j).ofLp p.1) := by
    ext ⟨x, m⟩
    rw [hψ_eq x m]
    change _ = ∑ j : ZMod (2 ^ n), β j m * (u j).ofLp x
    rw [Finset.sum_eq_single (bitsEquivZMod n (meshedEquiv n x).1)]
    · simp [u, meshedProd_apply, ket_apply]
    · intro j _ hj
      simp only [u, meshedProd_apply, ket_apply]
      have hne : (meshedEquiv n x).1 ≠ (bitsEquivZMod n).symm j := fun h => hj (by
        have := congrArg (bitsEquivZMod n) h; simpa using this.symm)
      rw [ite_eq_right hne, zero_mul, mul_zero]
    · simp
  have hsum_weights : ∑ j : ZMod (2 ^ n), (∑ m : E, ‖β j m‖ ^ 2) = 1 := by
    have h := norm_sq_sum_tensor_orthogonal u β horth
    rw [← hψ_repr, hnorm1, one_pow] at h
    simpa [hu_norm] using h.symm
  let v : ZMod (2 ^ n) → Qubits (2 * n) := fun j =>
    unitaryEquiv U (u j) - unitaryEquiv V (u j)
  have hdiff_repr :
      unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ =
        WithLp.toLp 2 (fun p : (Fin (2 * n) → Bool) × E =>
          ∑ j : ZMod (2 ^ n), β j p.2 * (v j).ofLp p.1) := by
    ext ⟨x, m⟩
    rw [PiLp.sub_apply, unitaryEquiv_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
      Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
      Matrix.kronecker_one_mulVec_apply]
    have hlin : ∀ A : unitaryGroup (Fin (2 * n) → Bool) ℂ,
        ((A : Matrix _ _ ℂ) *ᵥ fun y => ψ.ofLp (y, m)) x =
          ∑ j : ZMod (2 ^ n), β j m * (unitaryEquiv A (u j)).ofLp x := by
      intro A
      simp only [mulVec, dotProduct]
      have hsub : ∀ y : Fin (2 * n) → Bool,
          (A : Matrix _ _ ℂ) x y * ψ.ofLp (y, m) =
            ∑ j : ZMod (2 ^ n), β j m * ((A : Matrix _ _ ℂ) x y * (u j).ofLp y) := by
        intro y
        have hy := congrArg (fun w : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E) => w.ofLp (y, m))
          hψ_repr
        rw [hy]
        change (A : Matrix _ _ ℂ) x y * (∑ j : ZMod (2 ^ n), β j m * (u j).ofLp y) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun y _ => hsub y, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, unitaryEquiv_apply, mulVec, dotProduct]
    rw [hlin U, hlin V, ← Finset.sum_sub_distrib]
    change _ = ∑ j : ZMod (2 ^ n), β j m * (v j).ofLp x
    refine Finset.sum_congr rfl fun j _ => by simp only [v, PiLp.sub_apply]; ring
  rw [hdiff_repr, norm_sq_sum_tensor_orthogonal v β horth,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ good]
  have hgood_sum :
      ∑ j ∈ Finset.univ.filter good, (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2 ≤ δ_good ^ 2 := by
    calc ∑ j ∈ Finset.univ.filter good, (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2
        ≤ ∑ j ∈ Finset.univ.filter good, (∑ m : E, ‖β j m‖ ^ 2) * δ_good ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hgood_bd j (Finset.mem_filter.mp hj).2) 2
          exact mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ j ∈ Finset.univ.filter good, ∑ m : E, ‖β j m‖ ^ 2) * δ_good ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ (∑ j : ZMod (2 ^ n), ∑ m : E, ‖β j m‖ ^ 2) * δ_good ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = δ_good ^ 2 := by rw [hsum_weights, one_mul]
  have hbad_sum :
      ∑ j ∈ Finset.univ.filter (fun j => ¬good j), (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2 ≤
        4 * P *
          (((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬good j).card : ℝ) / (2 ^ n : ℝ)) := by
    have hv2 : ∀ j, ‖v j‖ ^ 2 ≤ 4 := by
      intro j
      have h2 : ‖v j‖ ≤ 2 := by
        calc ‖unitaryEquiv U (u j) - unitaryEquiv V (u j)‖
            ≤ ‖unitaryEquiv U (u j)‖ + ‖unitaryEquiv V (u j)‖ := norm_sub_le _ _
          _ = 2 := by
              rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hu_norm]; norm_num
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      norm_num at this; exact this
    calc ∑ j ∈ Finset.univ.filter (fun j => ¬good j), (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2
        ≤ ∑ _j ∈ Finset.univ.filter (fun j => ¬good j), (P / (2 ^ n : ℝ)) * 4 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul (hweight_le j) (hv2 j) (sq_nonneg _) (by positivity)
      _ = ((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬good j).card : ℝ) *
            ((P / (2 ^ n : ℝ)) * 4) := by simp
      _ = 4 * P *
            (((Finset.univ.filter fun j : ZMod (2 ^ n) => ¬good j).card : ℝ) / (2 ^ n : ℝ)) := by
          ring
  linarith

private theorem fpe_combine_terms {n t : ℕ} {ε P frac : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hP : 0 ≤ P)
    (h2t : 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ (2 : ℝ) ^ t)
    (hfrac : frac ≤ 2 * (n : ℝ) * ((2 ^ t : ℕ) : ℝ) / (2 ^ (3 * t) : ℝ)) :
    (2 * (n : ℝ) / Real.sqrt (2 ^ t : ℕ)) ^ 2 + 4 * P * frac ≤ ε ^ 2 := by
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hgood_term : (2 * (n : ℝ) / Real.sqrt (2 ^ t : ℕ)) ^ 2 ≤ ε ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ h2t_pos]
    have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
    have h1 : 16 * (n : ℝ) ^ 2 / ε ^ 2 ≤ (2 : ℝ) ^ t := by
      calc 16 * (n : ℝ) ^ 2 / ε ^ 2
          = 16 * (n : ℝ) ^ 2 * 1 / ε ^ 2 := by ring
        _ ≤ 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 := by gcongr
        _ ≤ (2 : ℝ) ^ t := h2t
    have h2 : 16 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ t * ε ^ 2 := (div_le_iff₀ (by positivity)).mp h1
    nlinarith
  have hbad_term : 4 * P * frac ≤ ε ^ 2 / 2 := by
    have hfrac2 : frac ≤ 2 * (n : ℝ) / (2 : ℝ) ^ t := by
      refine le_trans hfrac ?_
      have hpow : (2 : ℝ) ^ (3 * t) = (2 : ℝ) ^ t * ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.one_le_two_pow
      rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
      have hsimp : 2 * (n : ℝ) * (2 : ℝ) ^ t / ((2 : ℝ) ^ t * ((2 : ℝ) ^ t * (2 : ℝ) ^ t)) =
          2 * (n : ℝ) / ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
        field_simp [ne_of_gt h2t_pos]
      rw [hsimp]
      refine div_le_div_of_nonneg_left (by positivity) h2t_pos ?_
      nlinarith
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hP_le : P ≤ max P 1 := le_max_left P 1
    have hmul : 16 * (n : ℝ) ^ 2 * max P 1 ≤ (2 : ℝ) ^ t * ε ^ 2 :=
      (div_le_iff₀ (by positivity)).mp h2t
    calc 4 * P * frac
        ≤ 4 * P * (2 * (n : ℝ) / (2 : ℝ) ^ t) := by gcongr
      _ = 8 * (n : ℝ) * P / (2 : ℝ) ^ t := by ring
      _ ≤ 8 * (n : ℝ) ^ 2 * max P 1 / (2 : ℝ) ^ t := by gcongr
      _ ≤ ε ^ 2 / 2 := by rw [div_le_iff₀ h2t_pos]; linarith
  linarith

theorem stateDist_fpeAB_approxFpeCircuit_le {n t : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {ε P : ℝ} (hn : 1 ≤ n) (ht : 2 ≤ t) (hε : 0 < ε) (hP : 0 ≤ P)
    (h2t : 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ (2 : ℝ) ^ t) :
    stateDist (uniformStateSetT n E P) (fpeAB n) (approxFpeCircuit n (3 * t)).matrix ≤ ε := by
  classical
  refine stateDist_le_of_forall (le_of_lt hε) fun ψ hψ => ?_
  rw [mem_uniformStateSetT_iff] at hψ
  obtain ⟨β, hnorm1, hψ_eq, huni⟩ := hψ
  have hTge : 2 ≤ 2 ^ t := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hbd := norm_sq_uniformT_bound (fpeAB n) (approxFpeCircuit n (3 * t)).matrix P hP id ψ β
    hnorm1 hψ_eq huni (AllBlocksGood n (3 * t) (2 ^ t))
    (fun j hj => approxFpeCircuit_good_error_le hn (by omega) hTge j hj)
  have hfrac := bad_set_fraction_le (n := n) (k := 3 * t) (T := 2 ^ t) hn (by omega)
  have hcomb := fpe_combine_terms hn hε hP h2t hfrac
  exact (sq_le_sq₀ (norm_nonneg _) (le_of_lt hε)).mp (le_trans hbd hcomb)

theorem stateDist_fpeBarAB_approxFpeBarCircuit_le {n t : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {ε P : ℝ} (hn : 1 ≤ n) (ht : 2 ≤ t) (hε : 0 < ε) (hP : 0 ≤ P)
    (h2t : 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ (2 : ℝ) ^ t) :
    stateDist (uniformStateSetTBar n E P) (fpeBarAB n)
        (approxFpeBarCircuit n (3 * t)).matrix ≤ ε := by
  classical
  refine stateDist_le_of_forall (le_of_lt hε) fun ψ hψ => ?_
  rw [mem_uniformStateSetTBar_iff] at hψ
  obtain ⟨β, hnorm1, hψ_eq, huni⟩ := hψ
  have hTge : 2 ≤ 2 ^ t := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hconj_good : ∀ j : ZMod (2 ^ n), AllBlocksGood n (3 * t) (2 ^ t) j →
      ‖unitaryEquiv (fpeBarAB n)
            (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (-j))) -
          unitaryEquiv (approxFpeBarCircuit n (3 * t)).matrix
            (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (-j)))‖ ≤
        2 * (n : ℝ) / Real.sqrt (2 ^ t : ℕ) := by
    intro j hj
    have hbase := approxFpeCircuit_good_error_le hn (by omega) hTge j hj
    refine le_trans (le_of_eq ?_) hbase
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconj_vec : ∀ U : unitaryGroup (Fin (2 * n) → Bool) ℂ,
        (unitaryEquiv (conjUnitary U)
          (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (-j)))).ofLp x =
        star ((unitaryEquiv U
          (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n j))).ofLp x) := by
      intro U
      rw [unitaryEquiv_apply, unitaryEquiv_apply, mulVec, dotProduct, mulVec, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [conjUnitary_apply, star_mul']
      congr 1
      rw [meshedProd_apply, meshedProd_apply, ket_apply, star_mul']
      congr 1
      · split_ifs <;> simp
      · rw [fourierState_apply, fourierState_apply, star_mul', mul_neg, AddChar.map_neg_eq_inv]
        congr 1
        · simp
        · have hunit : ZMod.stdAddChar (bitsEquivZMod n (meshedEquiv n y).2 * j) *
              star (ZMod.stdAddChar (bitsEquivZMod n (meshedEquiv n y).2 * j)) = 1 := by
            have h := Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ n)
              (bitsEquivZMod n (meshedEquiv n y).2) j
            rw [Cslib.Quantum.qft_apply, div_eq_inv_mul, ← Complex.ofReal_inv] at h
            have hne : ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by positivity
            have hchar : ZMod.stdAddChar (bitsEquivZMod n (meshedEquiv n y).2 * j) =
                Complex.exp (2 * Real.pi * Complex.I *
                  (bitsEquivZMod n (meshedEquiv n y).2).val * j.val / (2 ^ n : ℕ)) :=
              mul_left_cancel₀ hne h
            rw [hchar, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
            have h0 : 2 * Real.pi * Complex.I * (bitsEquivZMod n (meshedEquiv n y).2).val *
                  j.val / (2 ^ n : ℕ) +
                starRingEnd ℂ (2 * Real.pi * Complex.I *
                  (bitsEquivZMod n (meshedEquiv n y).2).val * j.val / (2 ^ n : ℕ)) = 0 := by
              simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
                map_natCast]
              ring
            rw [h0, Complex.exp_zero]
          exact inv_eq_of_mul_eq_one_right hunit
    simp only [PiLp.sub_apply, approxFpeBarCircuit, LineCircuit.matrix_conj, ← conjUnitary_fpeAB]
    rw [hconj_vec (fpeAB n), hconj_vec (approxFpeCircuit n (3 * t)).matrix, ← star_sub, norm_star]
  have hbd := norm_sq_uniformT_bound (fpeBarAB n) (approxFpeBarCircuit n (3 * t)).matrix P hP
    (fun j => -j) ψ β hnorm1 hψ_eq huni (AllBlocksGood n (3 * t) (2 ^ t))
    hconj_good
  have hfrac := bad_set_fraction_le (n := n) (k := 3 * t) (T := 2 ^ t) hn (by omega)
  have hcomb := fpe_combine_terms hn hε hP h2t hfrac
  exact (sq_le_sq₀ (norm_nonneg _) (le_of_lt hε)).mp (le_trans hbd hcomb)

private theorem fpe_t_bounds {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let t := max 2 (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)))
    2 ≤ t ∧
      16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ (2 : ℝ) ^ t ∧
      (96 * (3 * t) + 2 : ℝ) ≤ 864 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2600 := by
  intro t
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
  have hε2_lt1 : ε ^ 2 < 1 := by nlinarith
  have harg_ge16 : 16 ≤ 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * max P 1 := by nlinarith
    nlinarith
  have hlogb_ge4 : 4 ≤ Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2) := by
    have h16 : Real.logb 2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← h16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) harg_ge16
  have ht_ge2 : 2 ≤ t := le_max_left _ _
  have h2t : 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ (2 : ℝ) ^ t := by
    have hceil_le : Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)) ≤ t :=
      le_max_right 2 _
    have hceil : Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2) ≤ (t : ℝ) := by
      calc Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)
          ≤ (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)) : ℝ) := Nat.le_ceil _
        _ ≤ (t : ℝ) := by exact_mod_cast hceil_le
    calc 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2
        = (2 : ℝ) ^ Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = (2 : ℝ) ^ t := Real.rpow_natCast 2 t
  have hdepth : (96 * (3 * t) + 2 : ℝ) ≤ 864 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2600 := by
    have ht_eq : t = Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)) := by
      apply max_eq_right
      have hge2 : (2 : ℝ) ≤ (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)) : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast hge2
    have ht_lt : (t : ℝ) < Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2) + 1 := by
      rw [ht_eq]
      exact Nat.ceil_lt_add_one (by linarith)
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog16 : Real.log 16 / Real.log 2 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; norm_num
    have hsq_le : (n : ℝ) ^ 2 * max P 1 / ε ^ 2 ≤ ((n : ℝ) * max P 1 / ε ^ 2) ^ 2 := by
      have : ((n : ℝ) * max P 1 / ε ^ 2) ^ 2 =
          ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) * (max P 1 / ε ^ 2) := by ring
      rw [this]
      have hge1 : 1 ≤ max P 1 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * max P 1 / ε ^ 2 by positivity]
    have hlog_ge0 : 0 ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hlog_bound : Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2) ≤
        4 + 3 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      rw [Real.logb, show 16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2 =
          16 * ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) by ring,
        Real.log_mul (by norm_num) (by positivity), add_div, hlog16]
      have hlog_le : Real.log ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) ≤
          2 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
        calc Real.log ((n : ℝ) ^ 2 * max P 1 / ε ^ 2)
            ≤ Real.log (((n : ℝ) * max P 1 / ε ^ 2) ^ 2) :=
              Real.log_le_log (by positivity) hsq_le
          _ = 2 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by rw [Real.log_pow]; norm_num
      have hdiv_le : Real.log ((n : ℝ) ^ 2 * max P 1 / ε ^ 2) / Real.log 2 ≤
          3 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        nlinarith
      linarith
    have : (t : ℝ) ≤ 5 + 3 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by linarith
    linarith
  exact ⟨ht_ge2, h2t, hdepth⟩

/-- **Lemma 2.2 (`lem_FPE`, `eq_AFPE`)**: For every `n ≥ 1`, `0 < ε < 1`, and uniformity factor
`P ≥ 0`, there is a `2 * n`-qubit 1D nearest-neighbor circuit `C` of depth
`≤ 864 * log (n * max P 1 / ε^2) + 2600` (and `≤ 4700 * log (n * max P 1 / ε^2)` for `n ≥ 2`)
such that `dist_{T_uni^{(P)}}(FPE_AB, C) ≤ ε` for every finite reference system `E`. -/
theorem lemma_fpe {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hP : 0 ≤ P) :
    ∃ C : LineCircuit (2 * n),
      (C.depth : ℝ) ≤ 864 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2600 ∧
      (2 ≤ n → (C.depth : ℝ) ≤ 4700 * Real.log ((n : ℝ) * max P 1 / ε ^ 2)) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E],
        stateDist (uniformStateSetT n E P) (fpeAB n) C.matrix ≤ ε) := by
  let t := max 2 (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)))
  obtain ⟨ht2, h2t, hdepth⟩ := fpe_t_bounds (P := P) hn hε0 hε1
  refine ⟨approxFpeCircuit n (3 * t), ?_, ?_, ?_⟩
  · have h1r : ((approxFpeCircuit n (3 * t)).depth : ℝ) ≤ (96 * (3 * t) + 2 : ℝ) := by
      exact_mod_cast depth_approxFpeCircuit_le n (3 * t)
    linarith
  · intro hn2
    have h1 : ((approxFpeCircuit n (3 * t)).depth : ℝ) ≤ (96 * (3 * t) + 2 : ℝ) := by
      exact_mod_cast depth_approxFpeCircuit_le n (3 * t)
    have hge2 : (2 : ℝ) ≤ (n : ℝ) * max P 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
      have hε2 : ε ^ 2 < 1 := by nlinarith
      nlinarith
    have hlog_ge : (0.69 : ℝ) ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      calc (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := Real.log_le_log (by norm_num) hge2
    linarith
  · intro E _ _
    exact stateDist_fpeAB_approxFpeCircuit_le hn ht2 hε0 hP h2t

/-- Polynomial-uniformity specialization of **Lemma 2.2 (`lem_FPE`)**: when `P ≤ D * n ^ d` with
fixed polynomial parameters `D ≥ 1, d : ℕ`, the 1D circuit depth is explicitly
`O_{D, d}(log (n / ε^2))`. -/
theorem lemma_fpe_poly {n d : ℕ} {ε P D : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : 0 ≤ P) (hD : 1 ≤ D) (hpoly : P ≤ D * (n : ℝ) ^ d) :
    ∃ C : LineCircuit (2 * n),
      (C.depth : ℝ) ≤
        (4700 * (d + 1) + 4700 * (Real.log D / Real.log 2)) * Real.log ((n : ℝ) / ε ^ 2) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E],
        stateDist (uniformStateSetT n E P) (fpeAB n) C.matrix ≤ ε) := by
  obtain ⟨C, _, hdep2, hdist⟩ := lemma_fpe (by omega : 1 ≤ n) hε0 hε1 hP
  refine ⟨C, ?_, hdist⟩
  have h1 := hdep2 hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / ε ^ 2) := Real.log_le_log (by norm_num) hge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_le : max P 1 ≤ D * (n : ℝ) ^ d := max_le hpoly (by
    have : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by linarith)
    nlinarith)
  have hlog_bd : Real.log ((n : ℝ) * max P 1 / ε ^ 2) ≤
      ((d + 1 : ℝ) + Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) := by
    have hprod_le : (n : ℝ) * max P 1 / ε ^ 2 ≤ D * ((n : ℝ) / ε ^ 2) ^ (d + 1) := by
      have hpow_le : (n : ℝ) ^ (d + 1) / ε ^ 2 ≤ ((n : ℝ) / ε ^ 2) ^ (d + 1) := by
        rw [div_pow]
        have hε_pow : (ε ^ 2) ^ (d + 1) ≤ ε ^ 2 := by
          rw [pow_succ']
          have hle1 : (ε ^ 2) ^ d ≤ 1 := pow_le_one₀ (by positivity) (le_of_lt hε2)
          nlinarith [show (0 : ℝ) < ε ^ 2 by positivity]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε_pow
      calc (n : ℝ) * max P 1 / ε ^ 2
          ≤ (n : ℝ) * (D * (n : ℝ) ^ d) / ε ^ 2 := by gcongr
        _ = D * ((n : ℝ) ^ (d + 1) / ε ^ 2) := by rw [pow_succ']; ring
        _ ≤ D * ((n : ℝ) / ε ^ 2) ^ (d + 1) := by gcongr
    calc Real.log ((n : ℝ) * max P 1 / ε ^ 2)
        ≤ Real.log (D * ((n : ℝ) / ε ^ 2) ^ (d + 1)) :=
          Real.log_le_log (by positivity) hprod_le
      _ = Real.log D + (d + 1 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
          push_cast; ring
      _ ≤ (Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) +
            (d + 1 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := by
          have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
          have : Real.log D ≤ (Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
            exact mul_le_mul_of_nonneg_left hlog_ge hlogD
          linarith
      _ = ((d + 1 : ℝ) + Real.log D / Real.log 2) * Real.log ((n : ℝ) / ε ^ 2) := by ring
  nlinarith

/-- **Conjugate FPE approximation (Section 3, L559, `eq:backwardqft`)**: identical depth and
accuracy guarantees for `fpeBarAB n` on `uniformStateSetTBar n E P`. -/
theorem lemma_fpeBar {n : ℕ} {ε P : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hP : 0 ≤ P) :
    ∃ C : LineCircuit (2 * n),
      (C.depth : ℝ) ≤ 864 * Real.log ((n : ℝ) * max P 1 / ε ^ 2) + 2600 ∧
      (2 ≤ n → (C.depth : ℝ) ≤ 4700 * Real.log ((n : ℝ) * max P 1 / ε ^ 2)) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E],
        stateDist (uniformStateSetTBar n E P) (fpeBarAB n) C.matrix ≤ ε) := by
  let t := max 2 (Nat.ceil (Real.logb 2 (16 * (n : ℝ) ^ 2 * max P 1 / ε ^ 2)))
  obtain ⟨ht2, h2t, hdepth⟩ := fpe_t_bounds (P := P) hn hε0 hε1
  refine ⟨approxFpeBarCircuit n (3 * t), ?_, ?_, ?_⟩
  · have h1r : ((approxFpeBarCircuit n (3 * t)).depth : ℝ) ≤ (96 * (3 * t) + 2 : ℝ) := by
      exact_mod_cast depth_approxFpeBarCircuit_le n (3 * t)
    linarith
  · intro hn2
    have h1 : ((approxFpeBarCircuit n (3 * t)).depth : ℝ) ≤ (96 * (3 * t) + 2 : ℝ) := by
      exact_mod_cast depth_approxFpeBarCircuit_le n (3 * t)
    have hge2 : (2 : ℝ) ≤ (n : ℝ) * max P 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hM1 : (1 : ℝ) ≤ max P 1 := le_max_right P 1
      have hε2 : ε ^ 2 < 1 := by nlinarith
      nlinarith
    have hlog_ge : (0.69 : ℝ) ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := by
      calc (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ ≤ Real.log ((n : ℝ) * max P 1 / ε ^ 2) := Real.log_le_log (by norm_num) hge2
    linarith
  · intro E _ _
    exact stateDist_fpeBarAB_approxFpeBarCircuit_le hn ht2 hε0 hP h2t

end

end Papers.arxiv_2504_20832
