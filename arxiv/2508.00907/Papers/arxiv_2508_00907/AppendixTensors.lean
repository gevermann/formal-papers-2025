module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00907.AppendixTensorsGrid
import Papers.arxiv_2508_00907.AppendixTensorsArith
import Mathlib.Tactic.FinCases

/-!
# Appendix A Tensor Network Definitions and Exact Factorization Equivalence

This module formalizes the local indicator tensors of Appendix A ("Tensor network definition")
of *Prime Factorization Equation from a Tensor Network Perspective* (`arXiv:2508.00907`),
constructs the contracted 2D grid tensor network `contractAppendixGrid`, diagnoses four
Appendix A discrepancies (initial-layer concatenation remark and three boundary-layer
equations), and proves that the repaired network evaluates exactly to the multiplication indicator
`1[p * q = N]` for every `n ≥ 5`, every `n`-bit odd integer `N`, and all admissible odd
`q < 2 ^ ⌈n / 2⌉` and `p < 2 ^ (n - 1)`.

## Main declarations

- `decodeDim3`, `encodeDim3`: encoding and decoding of dimension-`3` vertical `(c, y)` wires.
- `tensorZ0`, `tensorZk`, `tensorZTop`, `tensorT`, `tensorS`, `tensorK`: initial and interior
  indicator tensors of the multiplication grid.
- `tensorSSatPaper`, `tensorRPostPaper`, `tensorFFinalPaper`: literal boundary tensors from
  Appendix A (`S^{n-1}`, `R^{n-1}`, `F^{n-1}`) with ceiling carry bounds.
- `tensorRPostFloorOnly`, `tensorFFinalFloorOnly`: floor-only intermediate boundary variants
  isolating the missing overflow-bit tracking in `R^{n-1}` and `F^{n-1}`.
- `tensorSSat`, `tensorRPost`, `tensorFFinal`: repaired boundary tensors.
- `tensorT_arith`, `tensorS_arith`, `tensorK_arith`, `tensorSSat_arith`, `tensorRPost_arith`,
  `tensorFFinal_arith`: local carry-conservation and control-bit propagation invariants.
- `GridWires`, `colRows`, `col0Weight`, `colWeight`, `gridWeight`, `contractAppendixGrid`:
  exact finite-sum contraction of the 2D tensor network parameterized by boundary tensors.
- `tensorFFinalPaper_eq_zero`, `tensorSSatPaper_sum_zero`, `appendixPaperNetwork_eq_zero`,
  `col0WeightConcat_odd_eq_zero`, `appendixFloorOnlyR_spurious_93`,
  `appendixFloorOnlyF_spurious_123`: formal disproofs and spurious-factorization witnesses for the
  unpatched and floor-only Appendix A formulas.
- `contractAppendixRepaired_eq_indicator`, `contractAppendixRepaired_21`,
  `contractAppendixRepaired_93`: exact indicator theorem and concrete factorization benchmarks.

## Source correspondence

From `templateArxiv.tex` (`arXiv:2508.00907`, Appendix A ("Tensor network definition"),
lines 514--618):

- Eq. (A.1)--(A.3) (Initial layer): `tensorZ0`, `tensorZk`, `tensorZTop`, plus binary-concatenation
  disproof `col0WeightConcat_odd_eq_zero`.
- Eq. (A.4)--(A.6) (Presaturation layers): `tensorT`, `decodeDim3`, `encodeDim3`, `tensorS`,
  `tensorK`, and local arithmetic invariants `tensorT_arith`, `tensorS_arith`, `tensorK_arith`.
- Eq. (A.7) (Saturation layer `S^{n-1}`): `tensorSSatPaper` and repaired `tensorSSat`.
- Eq. (A.8) (Post-saturation layer `R^{n-1}`): `tensorRPostPaper`, `tensorRPostFloorOnly`, and
  repaired `tensorRPost`.
- Eq. (A.9) (Final layer `F^{n-1}`): `tensorFFinalPaper`, `tensorFFinalFloorOnly`, and repaired
  `tensorFFinal`.
- Exact network contraction and equivalence: `contractAppendixGrid`, `contractAppendixRepaired`,
  `contractAppendixRepaired_eq_indicator`.

## Formalization notes

1. In Eq. (A.7)--(A.9), the carry-suppression constraints write `\lceil ... / 2 \rceil = 0` instead
   of `\lfloor ... / 2 \rfloor = 0`. In `F^{n-1}` (Eq. A.9), combining `\lceil (y_i + c(l + y))
   / 2 \rceil = 0` with `y_i \oplus c(l \oplus y) = 1` gives `tensorFFinalPaper = 0` identically
   (`tensorFFinalPaper_eq_zero`), so `appendixPaperNetwork_eq_zero` holds for all inputs. In
   `S^{n-1}` (Eq. A.7), the ceiling bound forces the output bit to `0` (`tensorSSatPaper_sum_zero`).
2. In Eq. (A.8) (`R^{n-1}`), the overflow guard `c y_s (l + y) = 0` vanishes whenever `l = y = 0`
   even if `c = y_s = 1`, and `mu = 2 l + ...` drops the incoming flag `y_s`. With `S^{n-1}`
   fixed to floor, `appendixFloorOnlyR_spurious_93` exhibits `n = 7, N = 93, p = 53, q = 9`
   (`53 * 9 = 477 ≠ 93`) evaluating to `1`. Repair: `c * y_s = 0` and `mu = 2 * max y_s l + ...`.
3. In Eq. (A.9) (`F^{n-1}`), the overflow guard `y_s = 1 \Rightarrow c(l + y) = 0` vanishes when
   `l = y = 0` even if `c = y_s = 1`. With `S^{n-1}` and `R^{n-1}` fixed,
   `appendixFloorOnlyF_spurious_123` exhibits `n = 7, N = 123, p = 39, q = 13` (`39 * 13 = 507
   ≠ 123`) evaluating to `1`. Repair: `y_s = 1 \Rightarrow c = 0`.
4. In Appendix A (line 515), the prose states that `\mu = jl` denotes binary concatenation rather
   than ordinary multiplication, whereas Eqs. (A.2)--(A.3) take `\mu` of dimension `2` and encode
   partial-product bits `p_0 q_r = j * l` (`col0WeightConcat_odd_eq_zero`).
-/


@[expose] public section

namespace Papers.arxiv_2508_00907

private lemma ite_one_zero_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = 1 ↔ P := by
  split_ifs with h <;> simp [h]

private lemma ite_one_zero_ne_zero_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) ≠ 0 ↔ P := by
  split_ifs with h <;> simp [h]

private lemma colTopVal_SSat_extract {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (kIdx : Fin (n - 2)) (hk2 : kIdx.1 + 1 = n - (n + 1) / 2)
    (htop : colTopVal tensorSSat tensorRPost tensorFFinal n hn
      (canonicalWires true n p q) kIdx ≠ 0) :
    carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 1) = 0 := by
  rw [colTopVal_def] at htop; dsimp only at htop
  have h1 : ¬ (kIdx.1 + 1 < n - (n + 1) / 2) := by omega
  rw [dite_eq_right h1, dite_eq_left hk2] at htop
  have hts : tensorSSat
      ((canonicalWires true n p q).vCol kIdx
        ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
      ((canonicalWires true n p q).dTop ⟨kIdx.1, by omega⟩)
      ((canonicalWires true n p q).hTop ⟨0, by omega⟩) = 1 := by
    rw [tensorSSat_def] at htop ⊢
    rw [ite_one_zero_eq_one_iff]
    exact (ite_one_zero_ne_zero_iff _).mp htop
  exact ((@colSSat_eq_one_iff n hn p q (canonicalWires true n p q) true
    kIdx hk2 rfl rfl _).mp hts).1

private lemma colTopVal_RPost_extract {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (kIdx : Fin (n - 2))
    (hgt : n - (n + 1) / 2 < kIdx.1 + 1) (hk3 : kIdx.1 + 1 < n - 2)
    (htop : colTopVal tensorSSat tensorRPost tensorFFinal n hn
      (canonicalWires true n p q) kIdx ≠ 0) :
    (ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2)) = 1 →
      p.1.testBit (kIdx.1 + 1) = false) ∧
      carryAt p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 1) = 0 := by
  rw [colTopVal_def] at htop; dsimp only at htop
  have h1 : ¬ (kIdx.1 + 1 < n - (n + 1) / 2) := by omega
  have h2 : ¬ (kIdx.1 + 1 = n - (n + 1) / 2) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left hk3] at htop
  have hcrp : colRows n (kIdx.1 + 1 - 1) = n - (kIdx.1 + 1 - 1) := colRows_eq_sub (by omega)
  have hcrk : colRows n (kIdx.1 + 1) = n - (kIdx.1 + 1) := colRows_eq_sub (by omega)
  let w1 := canonicalWires true n p q
  have htr : tensorRPost (w1.hTop ⟨kIdx.1 + 1 - 1 - (n - (n + 1) / 2), by omega⟩)
      (w1.vCol kIdx ⟨colRows n (kIdx.1 + 1) - 2, by rw [hcrk]; omega⟩)
      (w1.dWire ⟨kIdx.1 - 1, by omega⟩
        ⟨colRows n (kIdx.1 + 1) - 2, by
          dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega, hcrk, hcrp]; omega⟩)
      (w1.hTop ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩) = 1 := by
    rw [tensorRPost_def] at htop ⊢
    rw [ite_one_zero_eq_one_iff]
    exact (ite_one_zero_ne_zero_iff _).mp htop
  have hr := (@colRPost_eq_one_iff n hn p q w1 kIdx hgt hk3 rfl rfl rfl _).mp htr
  exact ⟨hr.1, hr.2.1⟩

private lemma colTopVal_FFinal_extract {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (kIdx : Fin (n - 2)) (hk_last : kIdx.1 + 1 = n - 2)
    (htop : colTopVal tensorSSat tensorRPost tensorFFinal n hn
      (canonicalWires true n p q) kIdx ≠ 0) :
    (ysSeq q.1 ((n + 1) / 2) true (n - 3 - (n - (n + 1) / 2)) = 1 →
      p.1.testBit (n - 2) = false) ∧
      carryAt p.1 q.1 (n - 2) 1 = 0 ∧
      (partialProductSum p.1 q.1 (n - 1)).testBit (n - 1) = true := by
  rw [colTopVal_def] at htop; dsimp only at htop
  have h1 : ¬ (kIdx.1 + 1 < n - (n + 1) / 2) := by omega
  have h2 : ¬ (kIdx.1 + 1 = n - (n + 1) / 2) := by omega
  have h3 : ¬ (kIdx.1 + 1 < n - 2) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3] at htop
  have hcrk : colRows n (kIdx.1 + 1) = 2 := by rw [colRows_eq_sub (by omega)]; omega
  have hcrp : colRows n (kIdx.1 + 1 - 1) = 3 := by rw [colRows_eq_sub (by omega)]; omega
  let w1 := canonicalWires true n p q
  have htf : tensorFFinal (w1.hTop ⟨n - 3 - (n - (n + 1) / 2), by omega⟩)
      (w1.vCol kIdx ⟨0, by rw [hcrk]; omega⟩)
      (w1.dWire ⟨n - 4, by omega⟩
        ⟨0, by dsimp only; rw [show n - 4 + 1 = kIdx.1 + 1 - 1 by omega, hcrp]; omega⟩) = 1 := by
    rw [tensorFFinal_def] at htop ⊢
    rw [ite_one_zero_eq_one_iff]
    exact (ite_one_zero_ne_zero_iff _).mp htop
  exact (@colFFinal_eq_one_iff n hn p q w1 true kIdx hk_last rfl rfl rfl).mp htf

private lemma tensorRPost_det :
    ∀ (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4), tensorRPost i j l mu ≠ 0 →
      mu.1 = 2 * (if true = true then max (i.1 / 2) l.1 else l.1) +
        (i.1 % 2 + ((j.1 + 1) / 2) * ((l.1 + (j.1 - (j.1 + 1) / 2)) % 2)) % 2 := by
  intro i j l mu hne
  have h1 : tensorRPost i j l mu = 1 := by simpa [tensorRPost_def] using hne
  rw [tensorRPost_def, ite_one_zero_eq_one_iff] at h1; exact h1.2.2

private lemma contractAppendixRepaired_ne_zero_impossible {n : ℕ} (hn : 5 ≤ n) {N : ℕ}
    (hN_lo : 2 ^ (n - 1) ≤ N) (hN_hi : N < 2 ^ n)
    (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) (hq_odd : Odd q.1)
    (hpq : p.1 * q.1 ≠ N) (w : GridWires n)
    (hnz : gridWeight tensorSSat tensorRPost tensorFFinal n hn N p q w ≠ 0) : False := by
  obtain ⟨rfl, hbits⟩ := wires_eq_canonical_of_gridWeight_ne_zero true hq_odd tensorRPost_det hnz
  have htop_ne : ∀ kIdx : Fin (n - 2),
      colTopVal tensorSSat tensorRPost tensorFFinal n hn (canonicalWires true n p q) kIdx ≠ 0 :=
    fun kIdx ↦ right_ne_zero_of_mul
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hnz) kIdx (Finset.mem_univ kIdx))
  let m := (n + 1) / 2
  let kSat := n - m
  have hbound : ∀ k : ℕ, k ≤ n - 1 → partialProductSum p.1 q.1 k < 2 ^ n := by
    have hstep : ∀ t : ℕ, kSat + t ≤ n - 1 → partialProductSum p.1 q.1 (kSat + t) < 2 ^ n := by
      intro t; induction t with
      | zero =>
        intro _
        exact lt_of_lt_of_le (partialProductSum_lt_two_pow_add q.isLt)
          (Nat.pow_le_pow_right (by omega) (by omega))
      | succ t ih =>
        intro ht
        rcases eq_or_lt_of_le (Nat.zero_le t) with ht0 | ht_pos
        · subst ht0
          let kIdx : Fin (n - 2) := ⟨kSat - 1, by omega⟩
          have hc0 := colTopVal_SSat_extract hn kIdx (by dsimp [kIdx]; omega) (htop_ne kIdx)
          have hkk : kIdx.1 + 1 = kSat := by dsimp [kIdx]; omega
          rw [hkk] at hc0
          rw [carryAt_eq_zero_iff_lt] at hc0
          · rwa [show kSat + ((n + 1) / 2 - 1 + 1) = n by omega] at hc0
          · rw [show kSat + ((n + 1) / 2 - 1 + 1) = n by omega]
            exact lt_of_lt_of_le (partialProductSum_lt_two_pow_add q.isLt)
              (Nat.pow_le_pow_right (by omega) (by omega))
          · rw [show (n + 1) / 2 - 1 + 1 = (n + 1) / 2 by omega]
            split_ifs <;> simp [q.isLt]
        · have ih' := ih (by omega)
          let kCur := kSat + t; let kIdx : Fin (n - 2) := ⟨kCur - 1, by omega⟩
          have hkk : kIdx.1 + 1 = kCur := by dsimp [kIdx]; omega
          have hksub : kIdx.1 - (n - (n + 1) / 2) = kCur - 1 - kSat := by dsimp [kIdx, kSat]
          have hpair : (ysSeq q.1 m true (kCur - 1 - kSat) = 1 →
              p.1.testBit kCur = false) ∧ carryAt p.1 q.1 kCur (n - kCur - 1) = 0 := by
            by_cases hk3 : kCur < n - 2
            · have hr := colTopVal_RPost_extract hn kIdx (by dsimp [kIdx]; omega)
                (by dsimp [kIdx]; omega) (htop_ne kIdx)
              rw [hkk, hksub] at hr; exact hr
            · have hcn : kCur = n - 2 := by omega
              have hf := colTopVal_FFinal_extract hn kIdx (by dsimp [kIdx]; omega) (htop_ne kIdx)
              refine ⟨?_, ?_⟩
              · rw [show kCur - 1 - kSat = n - 3 - (n - (n + 1) / 2) by omega, hcn]; exact hf.1
              · rw [hcn, show n - (n - 2) - 1 = 1 by omega]; exact hf.2.1
          have hq_lt : (if p.1.testBit kCur then 1 else 0) * q.1 < 2 ^ (n - kCur) := by
            by_cases hpt : p.1.testBit kCur = true
            · have hys0 : ysSeq q.1 m true (kCur - 1 - kSat) = 0 := by
                have := ysSeq_le_one q.1 m true (kCur - 1 - kSat)
                by_contra hne; have h1 : ysSeq q.1 m true (kCur - 1 - kSat) = 1 := by omega
                have := hpair.1 h1; simp_all
              rw [ysSeq_true_zero_iff q.isLt (by omega),
                show m - 1 - (kCur - 1 - kSat) = n - kCur by omega] at hys0
              simpa [hpt] using hys0
            · have hpf : p.1.testBit kCur = false := by cases hb : p.1.testBit kCur <;> simp_all
              simp [hpf]
          have hc0 := hpair.2
          rw [carryAt_eq_zero_iff_lt] at hc0
          · rwa [show kCur + (n - kCur - 1 + 1) = n by omega,
              show kCur + 1 = kSat + (t + 1) by omega] at hc0
          · rw [show kCur + (n - kCur - 1 + 1) = n by omega]; exact ih'
          · rw [show n - kCur - 1 + 1 = n - kCur by omega]; exact hq_lt
    intro k hk
    by_cases hle : k ≤ kSat
    · exact lt_of_lt_of_le (partialProductSum_lt_two_pow_add q.isLt)
        (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [show k = kSat + (k - kSat) by omega]
      exact hstep (k - kSat) (by omega)
  let kLast : Fin (n - 2) := ⟨n - 3, by omega⟩
  have hmsb := (colTopVal_FFinal_extract hn kLast (by dsimp [kLast]; omega) (htop_ne kLast)).2.2
  have hN_msb : N.testBit (n - 1) = true := by
    by_contra hf
    have hfl : N.testBit (n - 1) = false := by cases hb : N.testBit (n - 1) <;> simp_all
    have hlt := lt_two_pow_of_testBit_false
      (by rw [show n - 1 + 1 = n by omega]; exact hN_hi) hfl
    exact absurd hlt (not_lt_of_ge hN_lo)
  have heq_mul : p.1 * q.1 = N := by
    rw [← Nat.mul_comm q.1 p.1, ← partialProductSum_eq_mul p.isLt]
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    by_cases hj : j < n - 1
    · rw [← partialProductSum_testBit_lt_of_le (show j + 1 ≤ n - 1 by omega) (by omega)]
      exact (hbits j (by omega)).symm
    · by_cases hjeq : j = n - 1
      · subst hjeq; rw [hmsb, hN_msb]
      · have hjge : n ≤ j := by omega
        have hlt1 := lt_of_lt_of_le (hbound (n - 1) le_rfl) (Nat.pow_le_pow_right (by omega) hjge)
        have hlt2 := lt_of_lt_of_le hN_hi (Nat.pow_le_pow_right (by omega) hjge)
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  exact hpq heq_mul

private lemma contractAppendixRepaired_eq_indicator_aux {n : ℕ} (hn : 5 ≤ n) {N : ℕ}
    (hN_lo : 2 ^ (n - 1) ≤ N) (hN_hi : N < 2 ^ n)
    (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) (hq_odd : Odd q.1)
    (hpq : p.1 * q.1 ≠ N) :
    (∑ w : GridWires n, gridWeight tensorSSat tensorRPost tensorFFinal n hn N p q w) = 0 :=
  Finset.sum_eq_zero fun w _ ↦ by_contra fun hnz ↦
    contractAppendixRepaired_ne_zero_impossible hn hN_lo hN_hi p q hq_odd hpq w hnz
/-! ### Main Equivalence Theorem, Spurious Counterexamples, and Benchmarks -/

/-- Exact equivalence theorem for the repaired Appendix A tensor network: for every `n ≥ 5`,
every `n`-bit odd integer `N`, and all admissible `p < 2 ^ (n - 1)` and odd `q < 2 ^ ⌈n / 2⌉`,
`contractAppendixRepaired n N p q` equals `1` if `p * q = N` and `0` otherwise. -/
theorem contractAppendixRepaired_eq_indicator {n : ℕ} (hn : 5 ≤ n) {N : ℕ}
    (hN_lo : 2 ^ (n - 1) ≤ N) (hN_hi : N < 2 ^ n) (hN_odd : Odd N)
    (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) (hq_odd : Odd q.1) :
    contractAppendixRepaired n N p q = if p.1 * q.1 = N then 1 else 0 := by
  simp only [contractAppendixGrid_def, hn, ↓reduceDIte]
  set w₀ := canonicalWires true n p q
  by_cases hpq : p.1 * q.1 = N
  · simp only [hpq, ↓reduceIte]
    have hmul_eq : partialProductSum p.1 q.1 (n - 1) = N := by
      rw [partialProductSum_eq_mul p.isLt, Nat.mul_comm, hpq]
    have hbound : ∀ k ≤ n - 1, partialProductSum p.1 q.1 k < 2 ^ n := fun k hk ↦
      lt_of_le_of_lt (partialProductSum_mono hk) (hmul_eq ▸ hN_hi)
    have hbits : ∀ k ≤ n - 2,
        N.testBit k = (partialProductSum p.1 q.1 (k + 1)).testBit k := fun k hk ↦ by
      rw [← hmul_eq]
      exact (partialProductSum_testBit_lt_of_le (show k + 1 ≤ n - 1 by omega)
        (Nat.lt_succ_self k)).symm
    have hcol0 : col0Weight n hn N p q w₀ = 1 := by
      rw [col0Weight_canonical]
      have hp0 : p.1.testBit 0 = true := by
        rw [Nat.testBit_zero]; by_contra hne
        have hev : p.1 % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one p.1 with h0 | h1
          · exact h0
          · simp [h1] at hne
        have hmul_even : (p.1 * q.1) % 2 = 0 := by rw [Nat.mul_mod, hev, Nat.zero_mul, Nat.zero_mod]
        obtain ⟨t, ht⟩ := hN_odd; rw [← hpq] at ht; omega
      have hN0 : N.testBit 0 = true := by
        rw [Nat.testBit_zero]; obtain ⟨t, ht⟩ := hN_odd; simp [ht, Nat.add_mod]
      simp [hN0, hp0]
    have hcols : ∀ kIdx : Fin (n - 2),
        colWeight tensorSSat tensorRPost tensorFFinal n hn N p q w₀ kIdx = 1 := by
      intro kIdx
      have ht1 : colTVal n hn N p w₀ kIdx = 1 :=
        (colTVal_eq_one_iff true hq_odd kIdx rfl).mpr ⟨hbits (kIdx.1 + 1) (by omega), rfl⟩
      have hs1 : colSProd n hn q w₀ kIdx = 1 := colSProd_canonical true hn p q kIdx
      have htop1 : colTopVal tensorSSat tensorRPost tensorFFinal n hn w₀ kIdx = 1 := by
        rw [colTopVal_def]; dsimp only
        split_ifs with hk1 hk2 hk3
        · exact (@colK_eq_one_iff n hn p q (canonicalWires true n p q) true
            kIdx hk1 rfl rfl).mpr ⟨rfl, rfl⟩
        · refine (@colSSat_eq_one_iff n hn p q (canonicalWires true n p q) true
            kIdx hk2 rfl rfl _).mpr ⟨?_, rfl⟩
          rw [carryAt_eq_zero_iff_lt]
          · rw [show kIdx.1 + 1 + ((n + 1) / 2 - 1 + 1) = n by omega]
            exact hbound (kIdx.1 + 2) (by omega)
          · rw [show kIdx.1 + 1 + ((n + 1) / 2 - 1 + 1) = n by omega]
            exact lt_of_lt_of_le (partialProductSum_lt_two_pow_add q.isLt)
              (Nat.pow_le_pow_right (by omega) (by omega))
          · rw [show (n + 1) / 2 - 1 + 1 = (n + 1) / 2 by omega]
            split_ifs <;> [simp [q.isLt]; simp]
        · have hq_lt_nk : (if p.1.testBit (kIdx.1 + 1) then 1 else 0) * q.1 <
              2 ^ (n - (kIdx.1 + 1)) := by
            by_cases hpk : p.1.testBit (kIdx.1 + 1) = true
            · simp only [hpk, ↓reduceIte, Nat.one_mul]
              have h2k : 2 ^ (kIdx.1 + 1) * q.1 ≤ partialProductSum p.1 q.1 (kIdx.1 + 2) := by
                rw [partialProductSum_succ, hpk]; simp only [↓reduceIte, Nat.mul_one]; omega
              have hlt_mul : 2 ^ (kIdx.1 + 1) * q.1 <
                  2 ^ (kIdx.1 + 1) * 2 ^ (n - (kIdx.1 + 1)) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
                exact lt_of_le_of_lt h2k (hbound (kIdx.1 + 2) (by omega))
              exact Nat.lt_of_mul_lt_mul_left hlt_mul
            · have hpf : p.1.testBit (kIdx.1 + 1) = false := by
                cases hb : p.1.testBit (kIdx.1 + 1) <;> simp_all
              simp [hpf]
          have hys0 : ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2)) = 1 →
              p.1.testBit (kIdx.1 + 1) = false := by
            intro hys; by_contra hpt
            have hpt' : p.1.testBit (kIdx.1 + 1) = true := by
              cases hb : p.1.testBit (kIdx.1 + 1) <;> simp_all
            have hz : ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2)) = 0 := by
              rw [ysSeq_true_zero_iff q.isLt (by omega),
                show (n + 1) / 2 - 1 - (kIdx.1 - (n - (n + 1) / 2)) = n - (kIdx.1 + 1) by omega]
              simpa [hpt'] using hq_lt_nk
            omega
          have hcarry0 : carryAt p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 1) = 0 := by
            rw [carryAt_eq_zero_iff_lt]
            · rw [show kIdx.1 + 1 + (n - (kIdx.1 + 1) - 1 + 1) = n by omega]
              exact hbound (kIdx.1 + 2) (by omega)
            · rw [show kIdx.1 + 1 + (n - (kIdx.1 + 1) - 1 + 1) = n by omega]
              exact hbound (kIdx.1 + 1) (by omega)
            · rw [show n - (kIdx.1 + 1) - 1 + 1 = n - (kIdx.1 + 1) by omega]; exact hq_lt_nk
          exact (@colRPost_eq_one_iff n hn p q (canonicalWires true n p q)
            kIdx (by omega) hk3 rfl rfl rfl _).mpr ⟨hys0, hcarry0, rfl⟩
        · have hq_lt_nk : (if p.1.testBit (n - 2) then 1 else 0) * q.1 < 2 ^ 2 := by
            by_cases hpk : p.1.testBit (n - 2) = true
            · simp only [hpk, ↓reduceIte, Nat.one_mul]
              have h2k : 2 ^ (n - 2) * q.1 ≤ partialProductSum p.1 q.1 (n - 1) := by
                have heq_n1 : n - 1 = (n - 2) + 1 := by omega
                have hs := partialProductSum_succ p.1 q.1 (n - 2)
                rw [← heq_n1, hpk] at hs
                simp only [↓reduceIte, Nat.mul_one] at hs
                omega
              have hlt_mul : 2 ^ (n - 2) * q.1 < 2 ^ (n - 2) * 2 ^ 2 := by
                rw [← pow_add, show n - 2 + 2 = n by omega]
                exact lt_of_le_of_lt h2k (hbound (n - 1) le_rfl)
              exact Nat.lt_of_mul_lt_mul_left hlt_mul
            · have hpf : p.1.testBit (n - 2) = false := by
                cases hb : p.1.testBit (n - 2) <;> simp_all
              simp [hpf]
          have hys0 : ysSeq q.1 ((n + 1) / 2) true (n - 3 - (n - (n + 1) / 2)) = 1 →
              p.1.testBit (n - 2) = false := by
            intro hys; by_contra hpt
            have hpt' : p.1.testBit (n - 2) = true := by
              cases hb : p.1.testBit (n - 2) <;> simp_all
            have hz : ysSeq q.1 ((n + 1) / 2) true (n - 3 - (n - (n + 1) / 2)) = 0 := by
              rw [ysSeq_true_zero_iff q.isLt (by omega),
                show (n + 1) / 2 - 1 - (n - 3 - (n - (n + 1) / 2)) = 2 by omega]
              simpa [hpt'] using hq_lt_nk
            omega
          have hcarry0 : carryAt p.1 q.1 (n - 2) 1 = 0 := by
            have hbn1 : partialProductSum p.1 q.1 (n - 2 + 1) < 2 ^ (n - 2 + (1 + 1)) := by
              rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + (1 + 1) = n by omega]
              exact hbound (n - 1) le_rfl
            have hbn2 : partialProductSum p.1 q.1 (n - 2) < 2 ^ (n - 2 + (1 + 1)) := by
              rw [show n - 2 + (1 + 1) = n by omega]
              exact hbound (n - 2) (by omega)
            rw [carryAt_eq_zero_iff_lt hbn2 (by simpa using hq_lt_nk)]
            exact hbn1
          have hN_msb : N.testBit (n - 1) = true := by
            by_contra hf
            have hfl : N.testBit (n - 1) = false := by cases hb : N.testBit (n - 1) <;> simp_all
            have hlt := lt_two_pow_of_testBit_false
              (by rw [show n - 1 + 1 = n by omega]; exact hN_hi) hfl
            omega
          have hmsb : (partialProductSum p.1 q.1 (n - 1)).testBit (n - 1) = true := by
            rw [hmul_eq, hN_msb]
          exact (@colFFinal_eq_one_iff n hn p q (canonicalWires true n p q) true
            kIdx (by omega) rfl rfl rfl).mpr ⟨hys0, hcarry0, hmsb⟩
      rw [colWeight_def, ht1, hs1, htop1, one_mul, one_mul]
    rw [Finset.sum_eq_single w₀]
    · rw [gridWeight_def, hcol0, Finset.prod_eq_one (fun kIdx _ ↦ hcols kIdx), mul_one]
    · intro w _ hne; by_contra hnz
      exact hne (wires_eq_canonical_of_gridWeight_ne_zero true hq_odd tensorRPost_det hnz).1
    · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
  · simp only [hpq, ↓reduceIte]
    exact contractAppendixRepaired_eq_indicator_aux hn hN_lo hN_hi p q hq_odd hpq

private lemma colTopVal_K_canon {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (trackMax : Bool) (kIdx : Fin (n - 2))
    (hk1 : kIdx.1 + 1 < n - (n + 1) / 2)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    colTopVal tensorSSat rPost fFinal n hn (canonicalWires trackMax n p q) kIdx = 1 := by
  rw [colTopVal_def]; dsimp only; rw [dite_eq_left hk1]
  exact (@colK_eq_one_iff n hn p q (canonicalWires trackMax n p q) trackMax
    kIdx hk1 rfl rfl).mpr ⟨rfl, rfl⟩

private lemma colTopVal_SSat_canon {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (trackMax : Bool) (kIdx : Fin (n - 2))
    (hk2 : kIdx.1 + 1 = n - (n + 1) / 2)
    (hc : carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 1) = 0)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    colTopVal tensorSSat rPost fFinal n hn (canonicalWires trackMax n p q) kIdx = 1 := by
  rw [colTopVal_def]; dsimp only
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_left hk2]
  exact (@colSSat_eq_one_iff n hn p q (canonicalWires trackMax n p q) trackMax
    kIdx hk2 rfl rfl _).mpr ⟨hc, rfl⟩

private lemma colTopVal_RPost_canon {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (trackMax : Bool)
    (kIdx : Fin (n - 2)) (hgt : n - (n + 1) / 2 < kIdx.1 + 1) (hk3 : kIdx.1 + 1 < n - 2)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (hw : rPost ((canonicalWires trackMax n p q).hTop ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩)
      ((canonicalWires trackMax n p q).vCol kIdx
        ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩)
      ((canonicalWires trackMax n p q).dWire ⟨kIdx.1 - 1, by omega⟩
        ⟨colRows n (kIdx.1 + 1) - 2, by
          dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega,
            colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩)
      ((canonicalWires trackMax n p q).hTop ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩) = 1) :
    colTopVal tensorSSat rPost fFinal n hn (canonicalWires trackMax n p q) kIdx = 1 := by
  rw [colTopVal_def]; dsimp only
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega), dite_eq_left hk3]
  simpa only [show kIdx.1 + 1 - 1 - (n - (n + 1) / 2) = kIdx.1 - (n - (n + 1) / 2) by omega]
    using hw

private lemma colTopVal_FFinal_canon {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (trackMax : Bool)
    (kIdx : Fin (n - 2)) (hk_last : kIdx.1 + 1 = n - 2)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (hw : fFinal ((canonicalWires trackMax n p q).hTop ⟨n - 3 - (n - (n + 1) / 2), by omega⟩)
      ((canonicalWires trackMax n p q).vCol kIdx ⟨0, by rw [colRows_eq_sub (by omega)]; omega⟩)
      ((canonicalWires trackMax n p q).dWire ⟨n - 4, by omega⟩
        ⟨0, by dsimp only; rw [show n - 4 + 1 = n - 3 by omega,
          colRows_eq_sub (by omega)]; omega⟩) = 1) :
    colTopVal tensorSSat rPost fFinal n hn (canonicalWires trackMax n p q) kIdx = 1 := by
  rw [colTopVal_def]; dsimp only
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega),
    dite_eq_right (fun h ↦ by omega)]
  exact hw

private lemma colRPostFloorOnly_spurious_witness {n : ℕ} (hn : 5 ≤ n) {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} (kIdx : Fin (n - 2))
    (hgt : n - (n + 1) / 2 < kIdx.1 + 1) (hk3 : kIdx.1 + 1 < n - 2)
    (hguard : ((canonicalWires false n p q).vCol kIdx
        ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩).1 = 1)
    (hh0 : ((canonicalWires false n p q).hTop
        ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩).1 = 2)
    (hh1 : ((canonicalWires false n p q).hTop
        ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩).1 = 0)
    (hd : (canonicalWires false n p q).dWire ⟨kIdx.1 - 1, by omega⟩
        ⟨colRows n (kIdx.1 + 1) - 2, by
          dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega,
            colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩ = 0) :
    colTopVal tensorSSat tensorRPostFloorOnly tensorFFinal n hn
      (canonicalWires false n p q) kIdx = 1 := by
  refine colTopVal_RPost_canon hn false kIdx hgt hk3 _ _ ?_
  rw [tensorRPostFloorOnly_def, ite_one_zero_eq_one_iff]
  have hv : (canonicalWires false n p q).vCol kIdx
      ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩ = 1 :=
    Fin.ext hguard
  have hh0' : (canonicalWires false n p q).hTop
      ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩ = 2 := Fin.ext hh0
  have hh1' : (canonicalWires false n p q).hTop
      ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩ = 0 := Fin.ext hh1
  rw [hv, hh0', hh1', hd]
  decide

/-- Floor-only `R^{n-1}` counterexample (`n = 7`, `N = 93 = 3 * 31`, `p = 53`, `q = 9`,
`53 * 9 = 477 ≠ 93`): retaining the incomplete overflow guard `c * y_s * (l + y) = 0` and
flag-dropping output `mu = 2 * l + ...` makes `contractAppendixFloorOnlyR` evaluate to `1`. -/
theorem appendixFloorOnlyR_spurious_93 :
    contractAppendixFloorOnlyR 7 93 ⟨53, by omega⟩ ⟨9, by omega⟩ = 1 := by
  have hr_det : ∀ (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4),
      tensorRPostFloorOnly i j l mu ≠ 0 →
      mu.1 = 2 * (if false = true then max (i.1 / 2) l.1 else l.1) +
        (i.1 % 2 + ((j.1 + 1) / 2) * ((l.1 + (j.1 - (j.1 + 1) / 2)) % 2)) % 2 := by
    intro i j l mu hne
    have h1 : tensorRPostFloorOnly i j l mu = 1 := by simpa [tensorRPostFloorOnly_def] using hne
    rw [tensorRPostFloorOnly_def, ite_one_zero_eq_one_iff] at h1; exact h1.2.2
  have hn : 5 ≤ (7 : ℕ) := by omega
  simp only [contractAppendixGrid_def, hn, ↓reduceDIte]
  set p : Fin (2 ^ (7 - 1)) := ⟨53, by omega⟩
  set q : Fin (2 ^ ((7 + 1) / 2)) := ⟨9, by omega⟩
  set w₀ := canonicalWires false 7 p q
  have hpv : p.1 = 53 := rfl
  have hqv : q.1 = 9 := rfl
  have hqodd : Odd q.1 := by rw [hqv]; exact ⟨4, rfl⟩
  have hcol0 : col0Weight 7 hn 93 p q w₀ = 1 := by
    rw [col0Weight_canonical, hpv]; norm_num
  have hcols : ∀ kIdx : Fin 5,
      colWeight tensorSSat tensorRPostFloorOnly tensorFFinal 7 hn 93 p q w₀ kIdx = 1 := by
    intro kIdx
    fin_cases kIdx
    · have hs1 := colSProd_canonical false hn p q 0
      have ht1 : colTVal 7 hn 93 p w₀ 0 = 1 := by
        refine colTVal_canon_check hn 93 p q false hqodd 0 ?_
        rw [hpv, hqv]; decide
      have htop1 := colTopVal_K_canon hn false (0 : Fin 5) (by decide)
        tensorRPostFloorOnly tensorFFinal (p := p) (q := q)
      change colTVal _ _ _ _ _ 0 * colSProd _ _ _ _ 0 * colTopVal _ _ _ _ _ _ 0 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical false hn p q 1
      have ht1 : colTVal 7 hn 93 p w₀ 1 = 1 := by
        refine colTVal_canon_check hn 93 p q false hqodd 1 ?_
        rw [hpv, hqv]; decide
      have htop1 := colTopVal_K_canon hn false (1 : Fin 5) (by decide)
        tensorRPostFloorOnly tensorFFinal (p := p) (q := q)
      change colTVal _ _ _ _ _ 1 * colSProd _ _ _ _ 1 * colTopVal _ _ _ _ _ _ 1 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical false hn p q 2
      have ht1 : colTVal 7 hn 93 p w₀ 2 = 1 := by
        refine colTVal_canon_check hn 93 p q false hqodd 2 ?_
        rw [hpv, hqv]; decide
      have hc2 : carryAt p.1 q.1 ((2 : Fin 5).1 + 1) ((7 + 1) / 2 - 1) = 0 := by
        rw [hpv, hqv]; decide
      have htop1 := colTopVal_SSat_canon hn false (2 : Fin 5) (by decide) hc2
        tensorRPostFloorOnly tensorFFinal (p := p) (q := q)
      change colTVal _ _ _ _ _ 2 * colSProd _ _ _ _ 2 * colTopVal _ _ _ _ _ _ 2 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical false hn p q 3
      have ht1 : colTVal 7 hn 93 p w₀ 3 = 1 := by
        refine colTVal_canon_check hn 93 p q false hqodd 3 ?_
        rw [hpv, hqv]; decide
      have hv_eq : ((canonicalWires false 7 p q).vCol (3 : Fin 5)
          ⟨colRows 7 ((3 : Fin 5).1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩).1 = 1 := by
        rw [canonical_vCol_val, hpv, hqv]; decide
      have hh0_eq : ((canonicalWires false 7 p q).hTop
          ⟨(3 : Fin 5).1 - (7 - (7 + 1) / 2), by omega⟩).1 = 2 := by
        rw [hTop_canon_val, hpv, hqv]; decide
      have hh1_eq : ((canonicalWires false 7 p q).hTop
          ⟨(3 : Fin 5).1 + 1 - (7 - (7 + 1) / 2), by omega⟩).1 = 0 := by
        rw [hTop_canon_val, hpv, hqv]; decide
      have hd_eq : (canonicalWires false 7 p q).dWire ⟨(3 : Fin 5).1 - 1, by omega⟩
          ⟨colRows 7 ((3 : Fin 5).1 + 1) - 2, by
            dsimp only; rw [show (3 : Fin 5).1 - 1 + 1 = (3 : Fin 5).1 + 1 - 1 by omega,
              colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩ = 0 := by
        rw [dWire_canon_val, hqv]; decide
      have htop1 : colTopVal tensorSSat tensorRPostFloorOnly tensorFFinal 7 hn w₀ 3 = 1 :=
        colRPostFloorOnly_spurious_witness hn (3 : Fin 5) (by decide) (by decide)
          hv_eq hh0_eq hh1_eq hd_eq
      change colTVal _ _ _ _ _ 3 * colSProd _ _ _ _ 3 * colTopVal _ _ _ _ _ _ 3 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical false hn p q 4
      have ht1 : colTVal 7 hn 93 p w₀ 4 = 1 := by
        refine colTVal_canon_check hn 93 p q false hqodd 4 ?_
        rw [hpv, hqv]; decide
      have h4a : ysSeq q.1 ((7 + 1) / 2) false (7 - 3 - (7 - (7 + 1) / 2)) = 1 →
          p.1.testBit (7 - 2) = false := by rw [hpv, hqv]; decide
      have h4b : carryAt p.1 q.1 (7 - 2) 1 = 0 := by rw [hpv, hqv]; decide
      have h4c : (partialProductSum p.1 q.1 (7 - 1)).testBit (7 - 1) = true := by
        rw [hpv, hqv]; decide
      have htop1 : colTopVal tensorSSat tensorRPostFloorOnly tensorFFinal 7 hn w₀ 4 = 1 :=
        colTopVal_FFinal_canon hn false (4 : Fin 5) (by decide) _ _
          ((@colFFinal_eq_one_iff 7 hn p q w₀ false (4 : Fin 5) (by decide) rfl rfl rfl).mpr
            ⟨h4a, h4b, h4c⟩)
      change colTVal _ _ _ _ _ 4 * colSProd _ _ _ _ 4 * colTopVal _ _ _ _ _ _ 4 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
  rw [Finset.sum_eq_single w₀]
  · rw [gridWeight_def, hcol0, Finset.prod_eq_one (fun kIdx _ ↦ hcols kIdx), mul_one]
  · intro w _ hne; by_contra hnz
    exact hne (wires_eq_canonical_of_gridWeight_ne_zero false hqodd hr_det hnz).1
  · intro hmem; exact absurd (Finset.mem_univ w₀) hmem

/-- Floor-only `F^{n-1}` counterexample (`n = 7`, `N = 123 = 3 * 41`, `p = 39`, `q = 13`,
`39 * 13 = 507 ≠ 123`): with `S^{n-1}` and `R^{n-1}` repaired, retaining the incomplete guard
`y_s = 1 → c * (l + y) = 0` in `tensorFFinalFloorOnly` evaluates to `1`. -/
theorem appendixFloorOnlyF_spurious_123 :
    contractAppendixFloorOnlyF 7 123 ⟨39, by omega⟩ ⟨13, by omega⟩ = 1 := by
  have hr_det : ∀ (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4), tensorRPost i j l mu ≠ 0 →
      mu.1 = 2 * (if true = true then max (i.1 / 2) l.1 else l.1) +
        (i.1 % 2 + ((j.1 + 1) / 2) * ((l.1 + (j.1 - (j.1 + 1) / 2)) % 2)) % 2 := by
    intro i j l mu hne
    have h1 : tensorRPost i j l mu = 1 := by simpa [tensorRPost_def] using hne
    rw [tensorRPost_def, ite_one_zero_eq_one_iff] at h1; exact h1.2.2
  have hn : 5 ≤ (7 : ℕ) := by omega
  simp only [contractAppendixGrid_def, hn, ↓reduceDIte]
  set p : Fin (2 ^ (7 - 1)) := ⟨39, by omega⟩
  set q : Fin (2 ^ ((7 + 1) / 2)) := ⟨13, by omega⟩
  set w₀ := canonicalWires true 7 p q
  have hpv : p.1 = 39 := rfl
  have hqv : q.1 = 13 := rfl
  have hqodd : Odd q.1 := by rw [hqv]; exact ⟨6, rfl⟩
  have hcol0 : col0Weight 7 hn 123 p q w₀ = 1 := by
    rw [col0Weight_canonical, hpv]; norm_num
  have hcols : ∀ kIdx : Fin 5,
      colWeight tensorSSat tensorRPost tensorFFinalFloorOnly 7 hn 123 p q w₀ kIdx = 1 := by
    intro kIdx
    fin_cases kIdx
    · have hs1 := colSProd_canonical true hn p q 0
      have ht1 : colTVal 7 hn 123 p w₀ 0 = 1 := by
        refine colTVal_canon_check hn 123 p q true hqodd 0 ?_; rw [hpv, hqv]; decide
      have htop1 := colTopVal_K_canon hn true (0 : Fin 5) (by decide)
        tensorRPost tensorFFinalFloorOnly (p := p) (q := q)
      change colTVal _ _ _ _ _ 0 * colSProd _ _ _ _ 0 * colTopVal _ _ _ _ _ _ 0 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical true hn p q 1
      have ht1 : colTVal 7 hn 123 p w₀ 1 = 1 := by
        refine colTVal_canon_check hn 123 p q true hqodd 1 ?_; rw [hpv, hqv]; decide
      have htop1 := colTopVal_K_canon hn true (1 : Fin 5) (by decide)
        tensorRPost tensorFFinalFloorOnly (p := p) (q := q)
      change colTVal _ _ _ _ _ 1 * colSProd _ _ _ _ 1 * colTopVal _ _ _ _ _ _ 1 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical true hn p q 2
      have ht1 : colTVal 7 hn 123 p w₀ 2 = 1 := by
        refine colTVal_canon_check hn 123 p q true hqodd 2 ?_; rw [hpv, hqv]; decide
      have hc2 : carryAt p.1 q.1 ((2 : Fin 5).1 + 1) ((7 + 1) / 2 - 1) = 0 := by
        rw [hpv, hqv]; decide
      have htop1 := colTopVal_SSat_canon hn true (2 : Fin 5) (by decide) hc2
        tensorRPost tensorFFinalFloorOnly (p := p) (q := q)
      change colTVal _ _ _ _ _ 2 * colSProd _ _ _ _ 2 * colTopVal _ _ _ _ _ _ 2 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical true hn p q 3
      have ht1 : colTVal 7 hn 123 p w₀ 3 = 1 := by
        refine colTVal_canon_check hn 123 p q true hqodd 3 ?_; rw [hpv, hqv]; decide
      have h3a : ysSeq q.1 ((7 + 1) / 2) true ((3 : Fin 5).1 - (7 - (7 + 1) / 2)) = 1 →
          p.1.testBit ((3 : Fin 5).1 + 1) = false := by rw [hpv, hqv]; decide
      have h3b : carryAt p.1 q.1 ((3 : Fin 5).1 + 1) (7 - ((3 : Fin 5).1 + 1) - 1) = 0 := by
        rw [hpv, hqv]; decide
      have htop1 : colTopVal tensorSSat tensorRPost tensorFFinalFloorOnly 7 hn w₀ 3 = 1 :=
        colTopVal_RPost_canon hn true (3 : Fin 5) (by decide) (by decide) _ _
          ((@colRPost_eq_one_iff 7 hn p q w₀ (3 : Fin 5) (by decide) (by decide)
            rfl rfl rfl _).mpr ⟨h3a, h3b, rfl⟩)
      change colTVal _ _ _ _ _ 3 * colSProd _ _ _ _ 3 * colTopVal _ _ _ _ _ _ 3 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
    · have hs1 := colSProd_canonical true hn p q 4
      have ht1 : colTVal 7 hn 123 p w₀ 4 = 1 := by
        refine colTVal_canon_check hn 123 p q true hqodd 4 ?_; rw [hpv, hqv]; decide
      have htop1 : colTopVal tensorSSat tensorRPost tensorFFinalFloorOnly 7 hn w₀ 4 = 1 := by
        refine colTopVal_FFinal_canon hn true (4 : Fin 5) (by decide) _ _ ?_
        rw [tensorFFinalFloorOnly_def, ite_one_zero_eq_one_iff]
        have hv_val : (w₀.vCol (4 : Fin 5) ⟨0, by rw [colRows_eq_sub (by decide)]; decide⟩).1 =
            1 := by
          dsimp only [w₀]; rw [canonical_vCol_val, hpv, hqv]; decide
        have hv : w₀.vCol (4 : Fin 5) ⟨0, by rw [colRows_eq_sub (by decide)]; decide⟩ = 1 :=
          Fin.ext hv_val
        have hh_val : (w₀.hTop ⟨1, by omega⟩).1 = 3 := by
          dsimp only [w₀]; rw [hTop_canon_val, hpv, hqv]; decide
        have hh : w₀.hTop ⟨1, by omega⟩ = 3 := Fin.ext hh_val
        have hd : w₀.dWire ⟨3, by omega⟩ ⟨0, by
            dsimp only; rw [colRows_eq_sub (by omega)]; omega⟩ = 0 := by
          dsimp only [w₀]; rw [dWire_canon_val, hqv]; decide
        rw [hv, hh, hd]; decide
      change colTVal _ _ _ _ _ 4 * colSProd _ _ _ _ 4 * colTopVal _ _ _ _ _ _ 4 = 1
      rw [ht1, hs1, htop1, one_mul, one_mul]
  rw [Finset.sum_eq_single w₀]
  · rw [gridWeight_def, hcol0, Finset.prod_eq_one (fun kIdx _ ↦ hcols kIdx), mul_one]
  · intro w _ hne; by_contra hnz
    exact hne (wires_eq_canonical_of_gridWeight_ne_zero true hqodd tensorRPost_det hnz).1
  · intro hmem; exact absurd (Finset.mem_univ w₀) hmem

/-- Benchmark instantiation on `N = 21 = 7 * 3` (`n = 5`): the repaired network accepts both
`(7, 3)` and `(3, 7)` and rejects `(5, 5)`. -/
theorem contractAppendixRepaired_21 :
    contractAppendixRepaired 5 21 ⟨7, by omega⟩ ⟨3, by omega⟩ = 1 ∧
      contractAppendixRepaired 5 21 ⟨3, by omega⟩ ⟨7, by omega⟩ = 1 ∧
      contractAppendixRepaired 5 21 ⟨5, by omega⟩ ⟨5, by omega⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [contractAppendixRepaired_eq_indicator (by omega) (by omega) (by omega) (by decide) _ _
      (by decide)]
    norm_num

/-- Benchmark instantiation on `N = 93 = 31 * 3` (`n = 7`): the repaired network accepts
`(31, 3)` and rejects the spurious `R^{n-1}` candidate `(53, 9)` (and rejects `(39, 13)` on
`N = 123`). -/
theorem contractAppendixRepaired_93 :
    contractAppendixRepaired 7 93 ⟨31, by omega⟩ ⟨3, by omega⟩ = 1 ∧
      contractAppendixRepaired 7 93 ⟨53, by omega⟩ ⟨9, by omega⟩ = 0 ∧
      contractAppendixRepaired 7 123 ⟨41, by omega⟩ ⟨3, by omega⟩ = 1 ∧
      contractAppendixRepaired 7 123 ⟨39, by omega⟩ ⟨13, by omega⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [contractAppendixRepaired_eq_indicator (by omega) (by omega) (by omega) (by decide) _ _
      (by decide)]
    norm_num

end Papers.arxiv_2508_00907
