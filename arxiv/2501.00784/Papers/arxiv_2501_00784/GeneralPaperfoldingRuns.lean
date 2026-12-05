module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.GeneralPaperfolding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7 Extensions: Run Structure of General Paperfolding Sequences

This module completes the Section 7 extensions from Jeffrey Shallit, *Cloitre's
Self-Generating Sequence* (`arXiv:2501.00784v1`), for arbitrary `{-1, 1}` unfolding sequences
`f : ℕ → {-1, 1}` under standard Lean axioms:

1. **Remaining Section 7 sequence analogues (`genSPrime`, `genESeq`, `genSSeq`, `genRSeq`,
   `genSigmaSeq`, `genHSeq`)**:
   extension of all remaining Table 1 / Section 3 sequences to arbitrary `f`, together with their
   `_def`, `@[simp, grind =]`, and `1^ω` specialization lemmas.
2. **Block structure of `genEps f (2 * r)` and second-level runs**:
   closed-form evaluation `genEps_two_mul`, finite-run property `hasFiniteRuns_genBSeq`, exact
   run-endpoint formulas `genESeq_eq_block` across all `f : ℕ → {-1, 1}`, and the `{1, 2, 4}`
   run-length theorem `genRSeq_mem_one_two_four`.
3. **Run sums, non-self-generation, and discrepancy sequence `genHSeq`**:
   run-sum alternation `genSigmaSeq_odd_of_eq`, `genSigmaSeq_even_of_eq`, `genSigmaSeq_odd_of_ne`,
   `genSigmaSeq_even_of_ne`, explicit failure of self-generation `altFoldThird_sigmaSeq_one_ne`
   confirming Section 7 (`cloitre.tex:607-608`), and sharp discrepancy bounds `genHSeq_bounds`.

## Main declarations

- `Papers.arxiv_2501_00784.genSPrime`, `genESeq`, `genSSeq`, `genRSeq`, `genSigmaSeq`,
  `genHSeq` and their `_def` and `*_const_one` specializations.
- `Papers.arxiv_2501_00784.genEps_two_mul`, `genEPrime_eq_sum_genBSeq`,
  `hasFiniteRuns_genBSeq`, `genESeq_eq_block`, `genRSeq_mem_one_two_four`,
  `genESeq_eq_sum_genRSeq`.
- `Papers.arxiv_2501_00784.genSigmaSeq_odd_of_eq`, `genSigmaSeq_even_of_eq`,
  `genSigmaSeq_odd_of_ne`, `genSigmaSeq_even_of_ne`, `altFoldThird_sigmaSeq_one_ne`,
  `genHSeq_bounds_of_eq`, `genHSeq_bounds_of_ne`, `genHSeq_bounds`.

## Source correspondence

- Section 7 (`cloitre.tex`, lines 607–610): extensions of the Table 1
  sequences (`s'_n, e_n, s_n, r_n, \sigma_n, h_n`) and Section 4–5 results (including
  `r_n ∈ {1, 2, 4}`, sum identities, and the non-self-generation witness) to arbitrary
  paperfolding sequences.

## Formalization Notes

- Complements `Papers.arxiv_2501_00784.GeneralPaperfolding` on the sharp discrepancy bounds
  `-4 ≤ genHSeq f n ≤ 4` for arbitrary `f : ℕ → {-1, 1}`.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Remaining Section 7 Sequence Analogues and `1^ω` Specializations -/

/-- The `n`-th run starting position `genSPrime f n` of `genDPrime f` (with
`genSPrime f 0 = 0`). -/
noncomputable def genSPrime (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runStart (genDPrime f) n

/-- Definitional unfolding of `genSPrime`. -/
theorem genSPrime_def (f : ℕ → ℤ) (n : ℕ) :
    genSPrime f n = InfiniteWord.runStart (genDPrime f) n := (rfl)

/-- At index `0`, `genSPrime f 0 = 0`. -/
@[simp, grind =]
theorem genSPrime_zero (f : ℕ → ℤ) : genSPrime f 0 = 0 :=
  InfiniteWord.runStart_zero (genDPrime f)

/-- For `n + 1`, `genSPrime f (n + 1) = genEPrime f n + 1`. -/
@[simp, grind =]
theorem genSPrime_succ (f : ℕ → ℤ) (n : ℕ) : genSPrime f (n + 1) = genEPrime f n + 1 := by
  rw [genSPrime_def, genEPrime_def, InfiniteWord.runStart_succ]

/-- The `n`-th run endpoint `genESeq f n` of `genBSeq f` (with `genESeq f 0 = 0`). -/
noncomputable def genESeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runEnd (genBSeq f) n

/-- Definitional unfolding of `genESeq`. -/
theorem genESeq_def (f : ℕ → ℤ) (n : ℕ) :
    genESeq f n = InfiniteWord.runEnd (genBSeq f) n := (rfl)

/-- At index `0`, `genESeq f 0 = 0`. -/
@[simp, grind =]
theorem genESeq_zero (f : ℕ → ℤ) : genESeq f 0 = 0 :=
  InfiniteWord.runEnd_zero (genBSeq f)

/-- The `n`-th run starting position `genSSeq f n` of `genBSeq f` (with `genSSeq f 0 = 0`). -/
noncomputable def genSSeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runStart (genBSeq f) n

/-- Definitional unfolding of `genSSeq`. -/
theorem genSSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genSSeq f n = InfiniteWord.runStart (genBSeq f) n := (rfl)

/-- At index `0`, `genSSeq f 0 = 0`. -/
@[simp, grind =]
theorem genSSeq_zero (f : ℕ → ℤ) : genSSeq f 0 = 0 :=
  InfiniteWord.runStart_zero (genBSeq f)

/-- For `n + 1`, `genSSeq f (n + 1) = genESeq f n + 1`. -/
@[simp, grind =]
theorem genSSeq_succ (f : ℕ → ℤ) (n : ℕ) : genSSeq f (n + 1) = genESeq f n + 1 := by
  rw [genSSeq_def, genESeq_def, InfiniteWord.runStart_succ]

/-- The `n`-th run length `genRSeq f n` of `genBSeq f` (with `genRSeq f 0 = 0`). -/
noncomputable def genRSeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runLength (genBSeq f) n

/-- Definitional unfolding of `genRSeq`. -/
theorem genRSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genRSeq f n = InfiniteWord.runLength (genBSeq f) n := (rfl)

/-- At index `0`, `genRSeq f 0 = 0`. -/
@[simp, grind =]
theorem genRSeq_zero (f : ℕ → ℤ) : genRSeq f 0 = 0 :=
  InfiniteWord.runLength_zero (genBSeq f)

/-- For `n + 1`, `genRSeq f (n + 1) = genESeq f (n + 1) - genESeq f n`. -/
theorem genRSeq_succ (f : ℕ → ℤ) (n : ℕ) :
    genRSeq f (n + 1) = genESeq f (n + 1) - genESeq f n := by
  rw [genRSeq_def, genESeq_def, genESeq_def, InfiniteWord.runLength_succ]

/-- The `n`-th run sum `genSigmaSeq f n` of `genBSeq f` (with `genSigmaSeq f 0 = 0`). -/
noncomputable def genSigmaSeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runSum (genBSeq f) n

/-- Definitional unfolding of `genSigmaSeq`. -/
theorem genSigmaSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genSigmaSeq f n = InfiniteWord.runSum (genBSeq f) n := (rfl)

/-- At index `0`, `genSigmaSeq f 0 = 0`. -/
@[simp, grind =]
theorem genSigmaSeq_zero (f : ℕ → ℤ) : genSigmaSeq f 0 = 0 :=
  InfiniteWord.runSum_zero (genBSeq f)

/-- The discrepancy sequence `genHSeq f n = 3 * genGSeq f n - 2 * n`. -/
noncomputable def genHSeq (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  3 * (genGSeq f n : ℤ) - 2 * (n : ℤ)

/-- Definitional unfolding of `genHSeq`. -/
theorem genHSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genHSeq f n = 3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) := (rfl)

/-- Evaluation formula `genHSeq f n = 3 * genGSeq f n - 2 * n`. -/
@[simp, grind =]
theorem genHSeq_apply (f : ℕ → ℤ) (n : ℕ) :
    genHSeq f n = 3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) := (rfl)

private lemma genDPrime_const_one_fun : genDPrime (fun _ ↦ 1) = dPrime := by
  funext m
  rcases lt_trichotomy m 1 with hm0 | rfl | hm2
  · rcases Nat.lt_one_iff.mp hm0 with rfl
    simp
  · simp
  · rw [genDPrime_def, genD_eq_sub _ hm2, dPrime_def, dSeq_eq_sub hm2,
      genQ_const_one, genQ_const_one]

/-- Specializing `genD` to `1^ω` recovers `dSeq`. -/
@[simp, grind =]
theorem genD_const_one (n : ℕ) : genD (fun _ ↦ 1) n = dSeq n := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · rcases Nat.lt_one_iff.mp hn0 with rfl
    simp
  · simp
  · rw [genD_eq_sub _ hn2, dSeq_eq_sub hn2, genQ_const_one, genQ_const_one]

/-- Specializing `genDPrime` to `1^ω` recovers `dPrime`. -/
@[simp, grind =]
theorem genDPrime_const_one (n : ℕ) : genDPrime (fun _ ↦ 1) n = dPrime n :=
  congrFun genDPrime_const_one_fun n

/-- Specializing `genEPrime` to `1^ω` recovers `ePrime`. -/
@[simp, grind =]
theorem genEPrime_const_one (n : ℕ) : genEPrime (fun _ ↦ 1) n = ePrime n := by
  rw [genEPrime_def, ePrime_def, genDPrime_const_one_fun]

/-- Specializing `genSPrime` to `1^ω` recovers `sPrime`. -/
@[simp, grind =]
theorem genSPrime_const_one (n : ℕ) : genSPrime (fun _ ↦ 1) n = sPrime n := by
  rw [genSPrime_def, sPrime_def, genDPrime_const_one_fun]

/-- Specializing `genBSeq` to `1^ω` recovers `bSeq`. -/
@[simp, grind =]
theorem genBSeq_const_one (n : ℕ) : genBSeq (fun _ ↦ 1) n = bSeq n := by
  rw [genBSeq_def, bSeq_def, genDPrime_const_one_fun]

private lemma genBSeq_const_one_fun : genBSeq (fun _ ↦ 1) = bSeq :=
  funext genBSeq_const_one

/-- Specializing `genESeq` to `1^ω` recovers `eSeq`. -/
@[simp, grind =]
theorem genESeq_const_one (n : ℕ) : genESeq (fun _ ↦ 1) n = eSeq n := by
  rw [genESeq_def, eSeq_def, genBSeq_const_one_fun]

/-- Specializing `genSSeq` to `1^ω` recovers `sSeq`. -/
@[simp, grind =]
theorem genSSeq_const_one (n : ℕ) : genSSeq (fun _ ↦ 1) n = sSeq n := by
  rw [genSSeq_def, sSeq_def, genBSeq_const_one_fun]

/-- Specializing `genRSeq` to `1^ω` recovers `rSeq`. -/
@[simp, grind =]
theorem genRSeq_const_one (n : ℕ) : genRSeq (fun _ ↦ 1) n = rSeq n := by
  rw [genRSeq_def, rSeq_def, genBSeq_const_one_fun]

/-- Specializing `genSigmaSeq` to `1^ω` recovers `sigmaSeq`. -/
@[simp, grind =]
theorem genSigmaSeq_const_one (n : ℕ) : genSigmaSeq (fun _ ↦ 1) n = sigmaSeq n := by
  rw [genSigmaSeq_def, sigmaSeq_def, genBSeq_const_one_fun]

/-- Specializing `genGSeq` to `1^ω` recovers `gSeq`. -/
@[simp, grind =]
theorem genGSeq_const_one (n : ℕ) : genGSeq (fun _ ↦ 1) n = gSeq n := by
  rw [genGSeq_def, gSeq_def, genBSeq_const_one_fun]

/-- Specializing `genHSeq` to `1^ω` recovers `hSeq`. -/
@[grind =]
theorem genHSeq_const_one (n : ℕ) : genHSeq (fun _ ↦ 1) n = hSeq n := by
  rw [genHSeq_def, hSeq_def, genGSeq_const_one]

/-! ### 2. Sum Identities, `genEps (2 * r)`, and Finite Runs of `genBSeq` -/

/-- Prefix sum identity `genEPrime f n = ∑_{1 ≤ i ≤ n} genBSeq f i`. -/
theorem genEPrime_eq_sum_genBSeq (f : ℕ → ℤ) (n : ℕ) :
    genEPrime f n = ∑ i ∈ Finset.Icc 1 n, genBSeq f i := by
  rw [genEPrime_def]
  simp_rw [genBSeq_def]
  exact (InfiniteWord.sum_runLength_eq_runEnd (genDPrime f) n).symm

/-- Closed-form parity formula `genEps f (2 * r) = if f 1 = f 2 then r % 2 else 1 - r % 2`
for every `f : ℕ → {-1, 1}` and `r : ℕ`. -/
theorem genEps_two_mul {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (r : ℕ) :
    genEps f (2 * r) = if f 1 = f 2 then r % 2 else 1 - r % 2 := by
  have hd3 : genDPrime f (4 * (2 * r) + 3) = if f 0 = f 1 then 1 else 0 := by
    have h := genDPrime_four_mul_add_three hf (2 * r)
    simpa [Nat.mul_mod_right] using h
  have hq3 : genQ f (4 * (2 * r) + 3) = if f 0 = -1 then 0 else 1 :=
    genQ_four_mul_add_three f (2 * r)
  have hq4 : genQ f (4 * (2 * r + 1)) =
      if r % 2 = 0 then (if f 2 = 1 then 0 else 1) else (if f 2 = -1 then 0 else 1) := by
    rw [show 4 * (2 * r + 1) = 2 * (2 * (2 * r + 1)) by ring, genQ_two_mul, genQ_two_mul]
    rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
    · have hmod : (2 * t) % 2 = 0 := Nat.mul_mod_right 2 t
      have hq := genQ_four_mul_add_one (fun i ↦ f (i + 1 + 1)) t
      rw [show 2 * (2 * t) + 1 = 4 * t + 1 by ring, hq, hmod]
      simp
    · have hmod : (2 * t + 1) % 2 = 1 := by omega
      have hq := genQ_four_mul_add_three (fun i ↦ f (i + 1 + 1)) t
      rw [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by ring, hq, hmod]
      simp
  rw [genEps_def, hd3, genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 4 * (2 * r + 1)),
    show 4 * (2 * r + 1) - 1 = 4 * (2 * r) + 3 by omega, hq4, hq3]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    simp [h0, h1, h2, hr]

/-- Alternating step identity `genEps f (2 * r + 2) = 1 - genEps f (2 * r)`. -/
theorem genEps_two_mul_add_two {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (r : ℕ) :
    genEps f (2 * r + 2) = 1 - genEps f (2 * r) := by
  rw [show 2 * r + 2 = 2 * (r + 1) by ring, genEps_two_mul hf (r + 1), genEps_two_mul hf r]
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> split_ifs <;> omega

/-- Every sequence `genBSeq f` (`f : ℕ → {-1, 1}`) has finite runs. -/
theorem hasFiniteRuns_genBSeq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    InfiniteWord.HasFiniteRuns (genBSeq f) := by
  refine InfiniteWord.hasFiniteRuns_iff.mpr fun m hm ↦ ?_
  by_cases h01 : f 0 = f 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f m) with he | he
    · refine ⟨3 * m + 3, by omega, ?_⟩
      rw [genBSeq_three_mul_add_four_of_eq hf h01 m,
        genBSeq_three_mul_add_three_of_eq hf h01 m, he]
      omega
    · refine ⟨3 * m + 4, by omega, ?_⟩
      rw [show 3 * m + 4 + 1 = 3 * m + 5 by ring,
        genBSeq_three_mul_add_five_of_eq hf h01 m,
        genBSeq_three_mul_add_four_of_eq hf h01 m, he]
      omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f m) with he | he
    · refine ⟨3 * m + 2, by omega, ?_⟩
      rw [genBSeq_three_mul_add_three_of_ne hf h01 m,
        genBSeq_three_mul_add_two_of_ne hf h01 m, he]
      omega
    · refine ⟨3 * m + 3, by omega, ?_⟩
      rw [show 3 * m + 3 + 1 = 3 * m + 4 by ring,
        genBSeq_three_mul_add_four_of_ne hf h01 m,
        genBSeq_three_mul_add_three_of_ne hf h01 m, he]
      omega

/-! ### 3. Unified Six-Element Block Structure of `genBSeq f` and `genESeq f` -/

private def blockBase (f : ℕ → ℤ) : ℕ :=
  if f 0 = f 1 then 1 else 0

private def blockC0 (f : ℕ → ℤ) : ℕ :=
  if f 0 = f 2 then 1 else 0

private lemma blockBase_le_one (f : ℕ → ℤ) : blockBase f ≤ 1 := by
  unfold blockBase; split_ifs <;> omega

private lemma blockC0_le_one (f : ℕ → ℤ) : blockC0 f ≤ 1 := by
  unfold blockC0; split_ifs <;> omega

private def blockOffset : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 2
  | 0, 0, 1 => 4
  | 0, 0, _ => 5
  | 0, _, 0 => 2
  | 0, _, 1 => 6
  | 0, _, _ => 7
  | _, 0, 0 => 3
  | _, 0, 1 => 5
  | _, 0, _ => 7
  | _, _, 0 => 3
  | _, _, 1 => 4
  | _, _, _ => 6

private lemma blockOffset_bounds (u v rem : ℕ) :
    2 ≤ blockOffset u v rem ∧ blockOffset u v rem ≤ 7 := by
  rcases u with _ | u <;> rcases v with _ | v <;> rcases rem with _ | _ | rem <;>
    simp [blockOffset]

private lemma blockOffset_lt_within (u v rem : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    (hrem : rem = 0 ∨ rem = 1) :
    blockOffset u v rem < blockOffset u v (rem + 1) := by
  rcases hrem with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    decide

private lemma blockOffset_lt_next (u v v' : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (hv' : v' ≤ 1) :
    blockOffset u v 2 < 6 + blockOffset (1 - u) v' 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv' with rfl | rfl <;>
    decide

private lemma blockOffset_eq_ite (u v rem : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (hrem : rem < 3) :
    blockOffset u v rem =
      (if u = 0 then
        if v = 0 then (if rem = 0 then 2 else if rem = 1 then 4 else 5)
        else (if rem = 0 then 2 else if rem = 1 then 6 else 7)
      else
        if v = 0 then (if rem = 0 then 3 else if rem = 1 then 5 else 7)
        else (if rem = 0 then 3 else if rem = 1 then 4 else 6)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with rfl | rfl | rfl <;>
    decide

private def genESeqCand (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if blockC0 f = 1 ∧ n = 0 then 1 + blockBase f
    else
      let m := n - blockC0 f
      6 * (m / 3) + blockBase f +
        blockOffset (genEps f (2 * (m / 3))) (genEps f (2 * (m / 3) + 1)) (m % 3)

private lemma genESeqCand_zero (f : ℕ → ℤ) : genESeqCand f 0 = 0 := rfl

private lemma genESeqCand_one_of_c0 {f : ℕ → ℤ} (hc0 : blockC0 f = 1) :
    genESeqCand f 1 = 1 + blockBase f := by
  simp [genESeqCand, hc0]

private lemma genESeqCand_block (f : ℕ → ℤ) (r rem : ℕ) (hrem : rem < 3) :
    genESeqCand f (3 * r + blockC0 f + rem + 1) =
      6 * r + blockBase f +
        blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) rem := by
  have hm : 3 * r + blockC0 f + rem - blockC0 f = 3 * r + rem := by omega
  have hdiv : (3 * r + rem) / 3 = r := by omega
  have hmod : (3 * r + rem) % 3 = rem := by omega
  have hne : ¬ (blockC0 f = 1 ∧ 3 * r + blockC0 f + rem = 0) := by omega
  rw [show 3 * r + blockC0 f + rem + 1 = (3 * r + blockC0 f + rem) + 1 by ring, genESeqCand]
  simp only [hne, ↓reduceIte]
  rw [hm, hdiv, hmod]

private lemma genESeqCand_cases (f : ℕ → ℤ) (n : ℕ) :
    n = 0 ∨ (blockC0 f = 1 ∧ n = 1) ∨
      ∃ r rem : ℕ, rem < 3 ∧ n = 3 * r + blockC0 f + rem + 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl rfl
  · by_cases hc : blockC0 f = 1 ∧ n = 1
    · exact Or.inr (Or.inl hc)
    · have hc0 := blockC0_le_one f
      have hge : blockC0 f + 1 ≤ n := by omega
      have hdiv := Nat.div_add_mod (n - 1 - blockC0 f) 3
      refine Or.inr (Or.inr ⟨(n - 1 - blockC0 f) / 3, (n - 1 - blockC0 f) % 3,
        Nat.mod_lt _ (by omega), by omega⟩)

private lemma genBSeq_block_eval {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (r t : ℕ) :
    (t = 2 → genBSeq f (6 * r + blockBase f + t) = 2 - genEps f (2 * r)) ∧
    (t = 3 → genBSeq f (6 * r + blockBase f + t) = 1) ∧
    (t = 4 → genBSeq f (6 * r + blockBase f + t) = 1 + genEps f (2 * r)) ∧
    (t = 5 → genBSeq f (6 * r + blockBase f + t) = 2 - genEps f (2 * r + 1)) ∧
    (t = 6 → genBSeq f (6 * r + blockBase f + t) = 1) ∧
    (t = 7 → genBSeq f (6 * r + blockBase f + t) = 1 + genEps f (2 * r + 1)) ∧
    (t = 8 → genBSeq f (6 * r + blockBase f + t) = 1 + genEps f (2 * r)) ∧
    (t = 9 → genBSeq f (6 * r + blockBase f + t) = 1) := by
  by_cases h01 : f 0 = f 1
  · have hb : blockBase f = 1 := by simp [blockBase, h01]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · rw [hb, show 6 * r + 1 + 2 = 3 * (2 * r) + 3 by ring,
        genBSeq_three_mul_add_three_of_eq hf h01]
    · rw [hb, show 6 * r + 1 + 3 = 3 * (2 * r) + 4 by ring,
        genBSeq_three_mul_add_four_of_eq hf h01]
    · rw [hb, show 6 * r + 1 + 4 = 3 * (2 * r) + 5 by ring,
        genBSeq_three_mul_add_five_of_eq hf h01]
    · rw [hb, show 6 * r + 1 + 5 = 3 * (2 * r + 1) + 3 by ring,
        genBSeq_three_mul_add_three_of_eq hf h01]
    · rw [hb, show 6 * r + 1 + 6 = 3 * (2 * r + 1) + 4 by ring,
        genBSeq_three_mul_add_four_of_eq hf h01]
    · rw [hb, show 6 * r + 1 + 7 = 3 * (2 * r + 1) + 5 by ring,
        genBSeq_three_mul_add_five_of_eq hf h01]
    · rw [hb, show 6 * r + 1 + 8 = 3 * (2 * (r + 1)) + 3 by ring,
        genBSeq_three_mul_add_three_of_eq hf h01,
        show 2 * (r + 1) = 2 * r + 2 by ring, genEps_two_mul_add_two hf r]
      have := genEps_le_one f (2 * r)
      omega
    · rw [hb, show 6 * r + 1 + 9 = 3 * (2 * (r + 1)) + 4 by ring,
        genBSeq_three_mul_add_four_of_eq hf h01]
  · have hb : blockBase f = 0 := by simp [blockBase, h01]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · rw [hb, show 6 * r + 0 + 2 = 3 * (2 * r) + 2 by ring,
        genBSeq_three_mul_add_two_of_ne hf h01]
    · rw [hb, show 6 * r + 0 + 3 = 3 * (2 * r) + 3 by ring,
        genBSeq_three_mul_add_three_of_ne hf h01]
    · rw [hb, show 6 * r + 0 + 4 = 3 * (2 * r) + 4 by ring,
        genBSeq_three_mul_add_four_of_ne hf h01]
    · rw [hb, show 6 * r + 0 + 5 = 3 * (2 * r + 1) + 2 by ring,
        genBSeq_three_mul_add_two_of_ne hf h01]
    · rw [hb, show 6 * r + 0 + 6 = 3 * (2 * r + 1) + 3 by ring,
        genBSeq_three_mul_add_three_of_ne hf h01]
    · rw [hb, show 6 * r + 0 + 7 = 3 * (2 * r + 1) + 4 by ring,
        genBSeq_three_mul_add_four_of_ne hf h01]
    · rw [hb, show 6 * r + 0 + 8 = 3 * (2 * (r + 1)) + 2 by ring,
        genBSeq_three_mul_add_two_of_ne hf h01,
        show 2 * (r + 1) = 2 * r + 2 by ring, genEps_two_mul_add_two hf r]
      have := genEps_le_one f (2 * r)
      omega
    · rw [hb, show 6 * r + 0 + 9 = 3 * (2 * (r + 1)) + 3 by ring,
        genBSeq_three_mul_add_three_of_ne hf h01]

private lemma genEps_zero_of_c0 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (blockC0 f = 1 → genEps f 0 = if f 0 = f 1 then 0 else 1) ∧
    (blockC0 f = 0 → genEps f 0 = if f 0 = f 1 then 1 else 0) := by
  have he0 := genEps_two_mul hf 0
  simp only [mul_zero, Nat.zero_mod] at he0
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
    simp [blockC0, he0, h0, h1, h2]

private lemma genBSeq_prefix_eval {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (blockBase f = 1 → genBSeq f 1 = 1 ∧ genBSeq f 2 = 1) ∧
    (blockBase f = 0 → genBSeq f 1 = 2) := by
  by_cases h01 : f 0 = f 1
  · have hb : blockBase f = 1 := by simp [blockBase, h01]
    exact ⟨fun _ ↦ ⟨genBSeq_one_of_eq hf h01, genBSeq_two_of_eq hf h01⟩, fun h ↦ by omega⟩
  · have hb : blockBase f = 0 := by simp [blockBase, h01]
    exact ⟨fun h ↦ by omega, fun _ ↦ genBSeq_one_of_ne hf h01⟩

private lemma genESeqCand_step_lt {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (m : ℕ) :
    genESeqCand f m < genESeqCand f (m + 1) := by
  rcases genESeqCand_cases f m with rfl | ⟨hc0, rfl⟩ | ⟨r, rem, hrem, rfl⟩
  · rw [genESeqCand_zero]
    by_cases hc0 : blockC0 f = 1
    · rw [show (0 : ℕ) + 1 = 1 by rfl, genESeqCand_one_of_c0 hc0]; omega
    · have hc00 : blockC0 f = 0 := by have := blockC0_le_one f; omega
      rw [show (0 : ℕ) + 1 = 3 * 0 + blockC0 f + 0 + 1 by omega,
        genESeqCand_block f 0 0 (by omega)]
      have := blockOffset_bounds (genEps f (2 * 0)) (genEps f (2 * 0 + 1)) 0
      omega
  · rw [genESeqCand_one_of_c0 hc0,
      show (1 : ℕ) + 1 = 3 * 0 + blockC0 f + 0 + 1 by omega,
      genESeqCand_block f 0 0 (by omega)]
    have hb := blockBase_le_one f
    have := blockOffset_bounds (genEps f (2 * 0)) (genEps f (2 * 0 + 1)) 0
    omega
  · have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem_cases with rfl | rfl | rfl
    · rw [show 3 * r + blockC0 f + 0 + 1 + 1 = 3 * r + blockC0 f + 1 + 1 by ring,
        genESeqCand_block f r 1 (by omega), genESeqCand_block f r 0 (by omega)]
      have hlt := blockOffset_lt_within (genEps f (2 * r)) (genEps f (2 * r + 1)) 0
        (genEps_le_one _ _) (genEps_le_one _ _) (Or.inl rfl)
      rw [show (0 : ℕ) + 1 = 1 by rfl] at hlt
      omega
    · rw [show 3 * r + blockC0 f + 1 + 1 + 1 = 3 * r + blockC0 f + 2 + 1 by ring,
        genESeqCand_block f r 2 (by omega), genESeqCand_block f r 1 (by omega)]
      have hlt := blockOffset_lt_within (genEps f (2 * r)) (genEps f (2 * r + 1)) 1
        (genEps_le_one _ _) (genEps_le_one _ _) (Or.inr rfl)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at hlt
      omega
    · rw [show 3 * r + blockC0 f + 2 + 1 + 1 = 3 * (r + 1) + blockC0 f + 0 + 1 by ring,
        genESeqCand_block f (r + 1) 0 (by omega), genESeqCand_block f r 2 (by omega),
        show 2 * (r + 1) = 2 * r + 2 by ring, genEps_two_mul_add_two hf r]
      have hlt := blockOffset_lt_next (genEps f (2 * r)) (genEps f (2 * r + 1))
        (genEps f (2 * r + 2 + 1)) (genEps_le_one _ _) (genEps_le_one _ _) (genEps_le_one _ _)
      omega

private lemma genESeqCand_jump_block {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (r rem : ℕ) (hrem : rem < 3) :
    genBSeq f (genESeqCand f (3 * r + blockC0 f + rem + 1) + 1) ≠
      genBSeq f (genESeqCand f (3 * r + blockC0 f + rem + 1)) := by
  rw [genESeqCand_block f r rem hrem]
  have heu := genEps_le_one f (2 * r)
  have hev := genEps_le_one f (2 * r + 1)
  have hb2 := (genBSeq_block_eval hf r 2).1 rfl
  have hb3 := (genBSeq_block_eval hf r 3).2.1 rfl
  have hb4 := (genBSeq_block_eval hf r 4).2.2.1 rfl
  have hb5 := (genBSeq_block_eval hf r 5).2.2.2.1 rfl
  have hb6 := (genBSeq_block_eval hf r 6).2.2.2.2.1 rfl
  have hb7 := (genBSeq_block_eval hf r 7).2.2.2.2.2.1 rfl
  have hb8 := (genBSeq_block_eval hf r 8).2.2.2.2.2.2.1 rfl
  rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with rfl | rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
    simp only [blockOffset, hu, hv]
  · rw [show 6 * r + blockBase f + 2 + 1 = 6 * r + blockBase f + 3 by ring, hb3, hb2, hu]; omega
  · rw [show 6 * r + blockBase f + 2 + 1 = 6 * r + blockBase f + 3 by ring, hb3, hb2, hu]; omega
  · rw [show 6 * r + blockBase f + 3 + 1 = 6 * r + blockBase f + 4 by ring, hb4, hb3, hu]; omega
  · rw [show 6 * r + blockBase f + 3 + 1 = 6 * r + blockBase f + 4 by ring, hb4, hb3, hu]; omega
  · rw [show 6 * r + blockBase f + 4 + 1 = 6 * r + blockBase f + 5 by ring, hb5, hb4, hu, hv]
    omega
  · rw [show 6 * r + blockBase f + 6 + 1 = 6 * r + blockBase f + 7 by ring, hb7, hb6, hv]; omega
  · rw [show 6 * r + blockBase f + 5 + 1 = 6 * r + blockBase f + 6 by ring, hb6, hb5, hv]; omega
  · rw [show 6 * r + blockBase f + 4 + 1 = 6 * r + blockBase f + 5 by ring, hb5, hb4, hu, hv]
    omega
  · rw [show 6 * r + blockBase f + 5 + 1 = 6 * r + blockBase f + 6 by ring, hb6, hb5, hv]; omega
  · rw [show 6 * r + blockBase f + 7 + 1 = 6 * r + blockBase f + 8 by ring, hb8, hb7, hu, hv]
    omega
  · rw [show 6 * r + blockBase f + 7 + 1 = 6 * r + blockBase f + 8 by ring, hb8, hb7, hu, hv]
    omega
  · rw [show 6 * r + blockBase f + 6 + 1 = 6 * r + blockBase f + 7 by ring, hb7, hb6, hv]; omega

private lemma genESeqCand_jump_self {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (m : ℕ) (hm : 1 ≤ m) :
    genBSeq f (genESeqCand f m + 1) ≠ genBSeq f (genESeqCand f m) := by
  rcases genESeqCand_cases f m with rfl | ⟨hc0, rfl⟩ | ⟨r, rem, hrem, rfl⟩
  · omega
  · rw [genESeqCand_one_of_c0 hc0]
    have he0 := (genEps_zero_of_c0 hf).1 hc0
    have hb2 := (genBSeq_block_eval hf 0 2).1 rfl
    have hp := genBSeq_prefix_eval hf
    by_cases h01 : f 0 = f 1
    · have hbase : blockBase f = 1 := by simp [blockBase, h01]
      have he0' : genEps f 0 = 0 := by simpa [h01] using he0
      have h2 : genBSeq f 2 = 1 := (hp.1 hbase).2
      have h3 : genBSeq f 3 = 2 := by simpa [hbase, he0'] using hb2
      rw [hbase, show 1 + 1 = 2 by rfl, h2, h3]
      omega
    · have hbase : blockBase f = 0 := by simp [blockBase, h01]
      have he0' : genEps f 0 = 1 := by simpa [h01] using he0
      have h1 : genBSeq f 1 = 2 := hp.2 hbase
      have h2 : genBSeq f 2 = 1 := by simpa [hbase, he0'] using hb2
      rw [hbase, show 1 + 0 = 1 by rfl, h1, h2]
      omega
  · exact genESeqCand_jump_block hf r rem hrem

private lemma genESeqCand_const_rem0_zero {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (j : ℕ) (hj1 : genESeqCand f (blockC0 f) + 2 ≤ j)
    (hj2 : j ≤ genESeqCand f (blockC0 f + 1)) :
    genBSeq f j = genBSeq f (genESeqCand f (blockC0 f) + 1) := by
  have hb2 := (genBSeq_block_eval hf 0 2).1 rfl
  have hb3 := (genBSeq_block_eval hf 0 3).2.1 rfl
  have hp := genBSeq_prefix_eval hf
  by_cases hc0 : blockC0 f = 1
  · have hblk := genESeqCand_block f 0 0 (by omega)
    rw [hc0] at hj1 hj2 ⊢
    rw [genESeqCand_one_of_c0 hc0] at hj1 ⊢
    rw [show (1 : ℕ) + 1 = 3 * 0 + blockC0 f + 0 + 1 by omega, hblk] at hj2
    have he0 := (genEps_zero_of_c0 hf).1 hc0
    by_cases h01 : f 0 = f 1
    · have hbase : blockBase f = 1 := by simp [blockBase, h01]
      have he0' : genEps f 0 = 0 := by simpa [h01] using he0
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f 1) with hv | hv <;>
        · simp [hbase, he0', hv, blockOffset] at hj1 hj2; omega
    · have hbase : blockBase f = 0 := by simp [blockBase, h01]
      have he0' : genEps f 0 = 1 := by simpa [h01] using he0
      have h2 : genBSeq f 2 = 1 := by simpa [hbase, he0'] using hb2
      have h3 : genBSeq f 3 = 1 := by simpa [hbase] using hb3
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f 1) with hv | hv <;>
        · simp [hbase, he0', hv, blockOffset] at hj1 hj2
          have hj : j = 3 := by omega
          rw [hj, hbase, show 1 + 0 + 1 = 2 by rfl, h2, h3]
  · have hc0' : blockC0 f = 0 := by have := blockC0_le_one f; omega
    have hblk := genESeqCand_block f 0 0 (by omega)
    rw [hc0'] at hj1 hj2 ⊢
    rw [genESeqCand_zero] at hj1 ⊢
    rw [show (0 : ℕ) + 1 = 3 * 0 + blockC0 f + 0 + 1 by omega, hblk] at hj2
    have he0 := (genEps_zero_of_c0 hf).2 hc0'
    by_cases h01 : f 0 = f 1
    · have hbase : blockBase f = 1 := by simp [blockBase, h01]
      have he0' : genEps f 0 = 1 := by simpa [h01] using he0
      have h1 : genBSeq f 1 = 1 := (hp.1 hbase).1
      have h2 : genBSeq f 2 = 1 := (hp.1 hbase).2
      have h3 : genBSeq f 3 = 1 := by simpa [hbase, he0'] using hb2
      have h4 : genBSeq f 4 = 1 := by simpa [hbase] using hb3
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f 1) with hv | hv <;>
        · simp [hbase, he0', hv, blockOffset] at hj1 hj2
          rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
            simp [h1, h2, h3, h4]
    · have hbase : blockBase f = 0 := by simp [blockBase, h01]
      have he0' : genEps f 0 = 0 := by simpa [h01] using he0
      have h1 : genBSeq f 1 = 2 := hp.2 hbase
      have h2 : genBSeq f 2 = 2 := by simpa [hbase, he0'] using hb2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f 1) with hv | hv <;>
        · simp [hbase, he0', hv, blockOffset] at hj1 hj2
          have hj : j = 2 := by omega
          rw [hj, h1, h2]

private lemma genESeqCand_const_rem0_succ {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (t j : ℕ) (hj1 : genESeqCand f (3 * t + blockC0 f + 2 + 1) + 2 ≤ j)
    (hj2 : j ≤ genESeqCand f (3 * (t + 1) + blockC0 f + 0 + 1)) :
    genBSeq f j = genBSeq f (genESeqCand f (3 * t + blockC0 f + 2 + 1) + 1) := by
  rw [genESeqCand_block f t 2 (by omega)] at hj1 ⊢
  rw [genESeqCand_block f (t + 1) 0 (by omega)] at hj2
  have heu := genEps_le_one f (2 * t)
  have hev := genEps_le_one f (2 * t + 1)
  have hev' := genEps_le_one f (2 * (t + 1) + 1)
  have henext : genEps f (2 * (t + 1)) = 1 - genEps f (2 * t) := by
    simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using genEps_two_mul_add_two hf t
  have hb6 := (genBSeq_block_eval hf t 6).2.2.2.2.1 rfl
  have hb7 := (genBSeq_block_eval hf t 7).2.2.2.2.2.1 rfl
  have hb8 := (genBSeq_block_eval hf t 8).2.2.2.2.2.2.1 rfl
  have hb9 := (genBSeq_block_eval hf t 9).2.2.2.2.2.2.2 rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev' with hv' | hv' <;>
    (simp only [blockOffset, hu, hv, hv', henext, Nat.sub_zero, Nat.sub_self] at hj1 hj2 ⊢;
      try omega)
  · rcases (by omega : j = 6 * t + blockBase f + 7 ∨
        j = 6 * t + blockBase f + 8 ∨ j = 6 * t + blockBase f + 9) with rfl | rfl | rfl
    · rw [show 6 * t + blockBase f + 5 + 1 = 6 * t + blockBase f + 6 by ring, hb6, hb7, hv]
    · rw [show 6 * t + blockBase f + 5 + 1 = 6 * t + blockBase f + 6 by ring, hb6, hb8, hu]
    · rw [show 6 * t + blockBase f + 5 + 1 = 6 * t + blockBase f + 6 by ring, hb6, hb9]
  · rcases (by omega : j = 6 * t + blockBase f + 7 ∨
        j = 6 * t + blockBase f + 8 ∨ j = 6 * t + blockBase f + 9) with rfl | rfl | rfl
    · rw [show 6 * t + blockBase f + 5 + 1 = 6 * t + blockBase f + 6 by ring, hb6, hb7, hv]
    · rw [show 6 * t + blockBase f + 5 + 1 = 6 * t + blockBase f + 6 by ring, hb6, hb8, hu]
    · rw [show 6 * t + blockBase f + 5 + 1 = 6 * t + blockBase f + 6 by ring, hb6, hb9]
  · have hj : j = 6 * t + blockBase f + 9 := by omega
    rw [hj, show 6 * t + blockBase f + 7 + 1 = 6 * t + blockBase f + 8 by ring, hb8, hb9, hu]
  · have hj : j = 6 * t + blockBase f + 9 := by omega
    rw [hj, show 6 * t + blockBase f + 7 + 1 = 6 * t + blockBase f + 8 by ring, hb8, hb9, hu]
  · have hj : j = 6 * t + blockBase f + 8 := by omega
    rw [hj, show 6 * t + blockBase f + 6 + 1 = 6 * t + blockBase f + 7 by ring, hb7, hb8, hu, hv]
  · have hj : j = 6 * t + blockBase f + 8 := by omega
    rw [hj, show 6 * t + blockBase f + 6 + 1 = 6 * t + blockBase f + 7 by ring, hb7, hb8, hu, hv]

private lemma genESeqCand_const_rem1 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (r j : ℕ) (hj1 : genESeqCand f (3 * r + blockC0 f + 0 + 1) + 2 ≤ j)
    (hj2 : j ≤ genESeqCand f (3 * r + blockC0 f + 1 + 1)) :
    genBSeq f j = genBSeq f (genESeqCand f (3 * r + blockC0 f + 0 + 1) + 1) := by
  rw [genESeqCand_block f r 0 (by omega)] at hj1 ⊢
  rw [genESeqCand_block f r 1 (by omega)] at hj2
  have heu := genEps_le_one f (2 * r)
  have hev := genEps_le_one f (2 * r + 1)
  have hb3 := (genBSeq_block_eval hf r 3).2.1 rfl
  have hb4 := (genBSeq_block_eval hf r 4).2.2.1 rfl
  have hb5 := (genBSeq_block_eval hf r 5).2.2.2.1 rfl
  have hb6 := (genBSeq_block_eval hf r 6).2.2.2.2.1 rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
    (simp only [blockOffset, hu, hv] at hj1 hj2 ⊢; try omega)
  · have hj : j = 6 * r + blockBase f + 4 := by omega
    rw [hj, show 6 * r + blockBase f + 2 + 1 = 6 * r + blockBase f + 3 by ring, hb3, hb4, hu]
  · rcases (by omega : j = 6 * r + blockBase f + 4 ∨
        j = 6 * r + blockBase f + 5 ∨ j = 6 * r + blockBase f + 6) with rfl | rfl | rfl
    · rw [show 6 * r + blockBase f + 2 + 1 = 6 * r + blockBase f + 3 by ring, hb3, hb4, hu]
    · rw [show 6 * r + blockBase f + 2 + 1 = 6 * r + blockBase f + 3 by ring, hb3, hb5, hv]
    · rw [show 6 * r + blockBase f + 2 + 1 = 6 * r + blockBase f + 3 by ring, hb3, hb6]
  · have hj : j = 6 * r + blockBase f + 5 := by omega
    rw [hj, show 6 * r + blockBase f + 3 + 1 = 6 * r + blockBase f + 4 by ring, hb4, hb5, hu, hv]

private lemma genESeqCand_const_rem2 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (r j : ℕ) (hj1 : genESeqCand f (3 * r + blockC0 f + 1 + 1) + 2 ≤ j)
    (hj2 : j ≤ genESeqCand f (3 * r + blockC0 f + 2 + 1)) :
    genBSeq f j = genBSeq f (genESeqCand f (3 * r + blockC0 f + 1 + 1) + 1) := by
  rw [genESeqCand_block f r 1 (by omega)] at hj1 ⊢
  rw [genESeqCand_block f r 2 (by omega)] at hj2
  have heu := genEps_le_one f (2 * r)
  have hev := genEps_le_one f (2 * r + 1)
  have hb5 := (genBSeq_block_eval hf r 5).2.2.2.1 rfl
  have hb6 := (genBSeq_block_eval hf r 6).2.2.2.2.1 rfl
  have hb7 := (genBSeq_block_eval hf r 7).2.2.2.2.2.1 rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
    (simp only [blockOffset, hu, hv] at hj1 hj2 ⊢; try omega)
  · have hj : j = 6 * r + blockBase f + 7 := by omega
    rw [hj, show 6 * r + blockBase f + 5 + 1 = 6 * r + blockBase f + 6 by ring, hb6, hb7, hv]
  · have hj : j = 6 * r + blockBase f + 6 := by omega
    rw [hj, show 6 * r + blockBase f + 4 + 1 = 6 * r + blockBase f + 5 by ring, hb5, hb6, hv]

private lemma genESeqCand_const {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (m j : ℕ) (hm : 1 ≤ m) (hj1 : genESeqCand f (m - 1) + 2 ≤ j) (hj2 : j ≤ genESeqCand f m) :
    genBSeq f j = genBSeq f (genESeqCand f (m - 1) + 1) := by
  rcases genESeqCand_cases f m with rfl | ⟨hc0, rfl⟩ | ⟨r, rem, hrem, rfl⟩
  · omega
  · rw [show (1 : ℕ) - 1 = 0 by rfl, genESeqCand_zero] at hj1 ⊢
    rw [genESeqCand_one_of_c0 hc0] at hj2
    by_cases h01 : f 0 = f 1
    · have hbase : blockBase f = 1 := by simp [blockBase, h01]
      rw [hbase] at hj2
      have hj : j = 2 := by omega
      have hp := (genBSeq_prefix_eval hf).1 hbase
      rw [hj, hp.1, hp.2]
    · have hbase : blockBase f = 0 := by simp [blockBase, h01]
      rw [hbase] at hj2
      omega
  · rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with rfl | rfl | rfl
    · rcases eq_or_ne r 0 with rfl | hr0
      · have hpred : 3 * 0 + blockC0 f + 0 + 1 - 1 = blockC0 f := by omega
        have hsucc : 3 * 0 + blockC0 f + 0 + 1 = blockC0 f + 1 := by omega
        rw [hpred] at hj1 ⊢
        rw [hsucc] at hj2
        exact genESeqCand_const_rem0_zero hf j hj1 hj2
      · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        have hpred : 3 * (t + 1) + blockC0 f + 0 + 1 - 1 = 3 * t + blockC0 f + 2 + 1 := by omega
        rw [hpred] at hj1 ⊢
        exact genESeqCand_const_rem0_succ hf t j hj1 hj2
    · have hpred : 3 * r + blockC0 f + 1 + 1 - 1 = 3 * r + blockC0 f + 0 + 1 := by omega
      rw [hpred] at hj1 ⊢
      exact genESeqCand_const_rem1 hf r j hj1 hj2
    · have hpred : 3 * r + blockC0 f + 2 + 1 - 1 = 3 * r + blockC0 f + 1 + 1 := by omega
      rw [hpred] at hj1 ⊢
      exact genESeqCand_const_rem2 hf r j hj1 hj2

private lemma genESeq_eq_cand {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (n : ℕ) :
    genESeq f n = genESeqCand f n := by
  rw [genESeq_def]
  refine InfiniteWord.runEnd_eq_of_spec' rfl (genESeqCand_step_lt hf) (fun m hm ↦ ?_)
    (fun m j hm hj1 hj2 ↦ genESeqCand_const hf m j hm hj1 hj2) n
  have hjump := genESeqCand_jump_self hf m hm
  have hlt := genESeqCand_step_lt hf (m - 1)
  rw [Nat.sub_add_cancel hm] at hlt
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
  · rw [Nat.succ_eq_add_one] at heq
    rw [heq]
    exact hjump
  · have hc := genESeqCand_const hf m (genESeqCand f m) hm hgt le_rfl
    rwa [← hc]

/-- Exact block formula for `genESeq f n` (`n ≥ 1`) across all `f : ℕ → {-1, 1}`. -/
theorem genESeq_eq_block {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) {n : ℕ} (hn : 1 ≤ n) :
    genESeq f n =
      if f 0 = f 2 ∧ n = 1 then (if f 0 = f 1 then 2 else 1)
      else
        let c0 : ℕ := if f 0 = f 2 then 1 else 0
        let base : ℕ := if f 0 = f 1 then 1 else 0
        let m := n - 1 - c0
        let r := m / 3
        let u := genEps f (2 * r)
        let v := genEps f (2 * r + 1)
        6 * r + base +
          (if u = 0 then
            if v = 0 then (if m % 3 = 0 then 2 else if m % 3 = 1 then 4 else 5)
            else (if m % 3 = 0 then 2 else if m % 3 = 1 then 6 else 7)
          else
            if v = 0 then (if m % 3 = 0 then 3 else if m % 3 = 1 then 5 else 7)
            else (if m % 3 = 0 then 3 else if m % 3 = 1 then 4 else 6)) := by
  rw [genESeq_eq_cand hf]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hc : f 0 = f 2 ∧ k + 1 = 1
  · have hc0 : blockC0 f = 1 := by simp [blockC0, hc.1]
    have hk0 : k = 0 := by omega
    subst hk0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), genESeqCand_one_of_c0 hc0, blockBase]
    by_cases h01 : f 0 = f 1 <;> simp [h01]
  · have hne : ¬ (blockC0 f = 1 ∧ k = 0) := by
      rintro ⟨h1, rfl⟩
      apply hc
      refine ⟨?_, rfl⟩
      by_contra h02
      simp [blockC0, h02] at h1
    have he1 : genEps f (2 * ((k - blockC0 f) / 3)) ≤ 1 := genEps_le_one _ _
    have he2 : genEps f (2 * ((k - blockC0 f) / 3) + 1) ≤ 1 := genEps_le_one _ _
    have hmod : (k - blockC0 f) % 3 < 3 := Nat.mod_lt _ (by omega)
    dsimp only
    rw [genESeqCand, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Nat.add_sub_cancel]
    dsimp only
    rw [blockOffset_eq_ite _ _ _ he1 he2 hmod]
    by_cases h02 : f 0 = f 2 <;> by_cases h01 : f 0 = f 1 <;>
      simp [blockC0, blockBase, h02, h01]

private lemma blockOffset_gap_within (u v rem : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    (hrem : rem = 0 ∨ rem = 1) :
    blockOffset u v (rem + 1) - blockOffset u v rem = 1 ∨
    blockOffset u v (rem + 1) - blockOffset u v rem = 2 ∨
    blockOffset u v (rem + 1) - blockOffset u v rem = 4 := by
  rcases hrem with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    decide

private lemma blockOffset_gap_next (u v v' : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (hv' : v' ≤ 1) :
    6 + blockOffset (1 - u) v' 0 - blockOffset u v 2 = 1 ∨
    6 + blockOffset (1 - u) v' 0 - blockOffset u v 2 = 2 ∨
    6 + blockOffset (1 - u) v' 0 - blockOffset u v 2 = 4 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv' with rfl | rfl <;>
    decide

/-- Every positive run length `genRSeq f n` (`n ≥ 1`) lies in `{1, 2, 4}` for every
`f : ℕ → {-1, 1}`. -/
theorem genRSeq_mem_one_two_four (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    genRSeq f n = 1 ∨ genRSeq f n = 2 ∨ genRSeq f n = 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [genRSeq_succ, genESeq_eq_cand hf (m + 1), genESeq_eq_cand hf m]
  rcases genESeqCand_cases f (m + 1) with h0 | ⟨hc0, hm1⟩ | ⟨r, rem, hrem, hm_eq⟩
  · omega
  · obtain rfl : m = 0 := by omega
    rw [genESeqCand_one_of_c0 hc0, genESeqCand_zero]
    unfold blockBase; split_ifs <;> omega
  · rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with rfl | rfl | rfl
    · rcases eq_or_ne r 0 with rfl | hr0
      · by_cases hc0 : blockC0 f = 1
        · obtain rfl : m = 1 := by omega
          rw [show (1 : ℕ) + 1 = 3 * 0 + blockC0 f + 0 + 1 by omega,
            genESeqCand_block f 0 0 hrem, genESeqCand_one_of_c0 hc0]
          have he0 := (genEps_zero_of_c0 hf).1 hc0
          have hev := genEps_le_one f 1
          by_cases h01 : f 0 = f 1
          · have hbase : blockBase f = 1 := by simp [blockBase, h01]
            have he0' : genEps f 0 = 0 := by simpa [h01] using he0
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              simp [hbase, he0', hv, blockOffset]
          · have hbase : blockBase f = 0 := by simp [blockBase, h01]
            have he0' : genEps f 0 = 1 := by simpa [h01] using he0
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              simp [hbase, he0', hv, blockOffset]
        · have hc0' : blockC0 f = 0 := by have := blockC0_le_one f; omega
          obtain rfl : m = 0 := by omega
          rw [show (0 : ℕ) + 1 = 3 * 0 + blockC0 f + 0 + 1 by omega,
            genESeqCand_block f 0 0 hrem, genESeqCand_zero]
          have he0 := (genEps_zero_of_c0 hf).2 hc0'
          have hev := genEps_le_one f 1
          by_cases h01 : f 0 = f 1
          · have hbase : blockBase f = 1 := by simp [blockBase, h01]
            have he0' : genEps f 0 = 1 := by simpa [h01] using he0
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              simp [hbase, he0', hv, blockOffset]
          · have hbase : blockBase f = 0 := by simp [blockBase, h01]
            have he0' : genEps f 0 = 0 := by simpa [h01] using he0
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              simp [hbase, he0', hv, blockOffset]
      · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        have hm : m = 3 * t + blockC0 f + 2 + 1 := by omega
        rw [hm, show 3 * t + blockC0 f + 2 + 1 + 1 =
            3 * (t + 1) + blockC0 f + 0 + 1 by omega,
          genESeqCand_block f (t + 1) 0 hrem, genESeqCand_block f t 2 (by omega),
          show 2 * (t + 1) = 2 * t + 2 by ring, genEps_two_mul_add_two hf t]
        have hgap := blockOffset_gap_next (genEps f (2 * t)) (genEps f (2 * t + 1))
          (genEps f (2 * t + 2 + 1)) (genEps_le_one _ _) (genEps_le_one _ _)
          (genEps_le_one _ _)
        have hsub : 6 * (t + 1) + blockBase f +
            blockOffset (1 - genEps f (2 * t)) (genEps f (2 * t + 2 + 1)) 0 -
            (6 * t + blockBase f + blockOffset (genEps f (2 * t)) (genEps f (2 * t + 1)) 2) =
            6 + blockOffset (1 - genEps f (2 * t)) (genEps f (2 * t + 2 + 1)) 0 -
            blockOffset (genEps f (2 * t)) (genEps f (2 * t + 1)) 2 := by
          have := (blockOffset_bounds (genEps f (2 * t)) (genEps f (2 * t + 1)) 2).2
          omega
        rwa [hsub]
    · have hm : m = 3 * r + blockC0 f + 0 + 1 := by omega
      rw [hm, show 3 * r + blockC0 f + 0 + 1 + 1 =
          3 * r + blockC0 f + 1 + 1 by ring,
        genESeqCand_block f r 1 hrem, genESeqCand_block f r 0 (by omega)]
      have hgap := blockOffset_gap_within (genEps f (2 * r)) (genEps f (2 * r + 1)) 0
        (genEps_le_one _ _) (genEps_le_one _ _) (Or.inl rfl)
      rw [show (0 : ℕ) + 1 = 1 by rfl] at hgap
      have hsub : 6 * r + blockBase f + blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 1 -
          (6 * r + blockBase f + blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 0) =
          blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 1 -
          blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 0 := by omega
      rwa [hsub]
    · have hm : m = 3 * r + blockC0 f + 1 + 1 := by omega
      rw [hm, show 3 * r + blockC0 f + 1 + 1 + 1 =
          3 * r + blockC0 f + 2 + 1 by ring,
        genESeqCand_block f r 2 hrem, genESeqCand_block f r 1 (by omega)]
      have hgap := blockOffset_gap_within (genEps f (2 * r)) (genEps f (2 * r + 1)) 1
        (genEps_le_one _ _) (genEps_le_one _ _) (Or.inr rfl)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at hgap
      have hsub : 6 * r + blockBase f + blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 2 -
          (6 * r + blockBase f + blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 1) =
          blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 2 -
          blockOffset (genEps f (2 * r)) (genEps f (2 * r + 1)) 1 := by omega
      rwa [hsub]

/-- Prefix sum identity `genESeq f n = ∑_{1 ≤ i ≤ n} genRSeq f i`. -/
theorem genESeq_eq_sum_genRSeq (f : ℕ → ℤ) (n : ℕ) :
    genESeq f n = ∑ i ∈ Finset.Icc 1 n, genRSeq f i := by
  rw [genESeq_def]
  simp_rw [genRSeq_def]
  exact (InfiniteWord.sum_runLength_eq_runEnd (genBSeq f) n).symm

/-! ### 4. Run Sums `genSigmaSeq`, Non-Self-Generation Witness, and `genHSeq` Bounds -/

/-- When `f 0 = f 1`, odd-indexed run sums satisfy `genSigmaSeq f (2 * k + 1) =
genRSeq f (2 * k + 1)`. -/
theorem genSigmaSeq_odd_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) :
    genSigmaSeq f (2 * k + 1) = genRSeq f (2 * k + 1) := by
  rw [genSigmaSeq_def, genRSeq_def]
  exact InfiniteWord.runSum_one_two_odd (hasFiniteRuns_genBSeq f hf)
    (fun _ hn ↦ genBSeq_eq_one_or_two f hf hn) (genBSeq_one_of_eq hf h01) k

/-- When `f 0 = f 1`, even-indexed run sums satisfy `genSigmaSeq f (2 * k) =
2 * genRSeq f (2 * k)`. -/
theorem genSigmaSeq_even_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) :
    genSigmaSeq f (2 * k) = 2 * genRSeq f (2 * k) := by
  rw [genSigmaSeq_def, genRSeq_def]
  exact InfiniteWord.runSum_one_two_even (hasFiniteRuns_genBSeq f hf)
    (fun _ hn ↦ genBSeq_eq_one_or_two f hf hn) (genBSeq_one_of_eq hf h01) k

/-- When `f 0 ≠ f 1`, odd-indexed run sums satisfy `genSigmaSeq f (2 * k + 1) =
2 * genRSeq f (2 * k + 1)`. -/
theorem genSigmaSeq_odd_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) :
    genSigmaSeq f (2 * k + 1) = 2 * genRSeq f (2 * k + 1) := by
  rw [genSigmaSeq_def, genRSeq_def,
    InfiniteWord.runSum_nat_eq_mul (hasFiniteRuns_genBSeq f hf) (by omega),
    InfiniteWord.runVal_two_valued_odd (hasFiniteRuns_genBSeq f hf)
      (fun _ hn ↦ (genBSeq_eq_one_or_two f hf hn).symm) (genBSeq_one_of_ne hf h01) k]
  ring

/-- When `f 0 ≠ f 1`, even-indexed run sums satisfy `genSigmaSeq f (2 * k) =
genRSeq f (2 * k)`. -/
theorem genSigmaSeq_even_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) :
    genSigmaSeq f (2 * k) = genRSeq f (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [genSigmaSeq_def, genRSeq_def,
      InfiniteWord.runSum_nat_eq_mul (hasFiniteRuns_genBSeq f hf) (by omega),
      InfiniteWord.runVal_two_valued_even (hasFiniteRuns_genBSeq f hf)
        (fun _ hn ↦ (genBSeq_eq_one_or_two f hf hn).symm) (genBSeq_one_of_ne hf h01)
        (by omega : 1 ≤ k)]
    ring

/-- Explicit non-self-generation witness (`cloitre.tex:607-608`): for `altFoldThird`, the first
run of `genBSeq altFoldThird` has length and sum `4` whereas `2 * genBSeq altFoldThird 1 = 2`. -/
theorem altFoldThird_sigmaSeq_one_ne :
    genSigmaSeq altFoldThird 1 ≠ 2 * genBSeq altFoldThird 1 := by
  have h01 : altFoldThird 0 = altFoldThird 1 := by simp [altFoldThird_def]
  have h02 : altFoldThird 0 ≠ altFoldThird 2 := by simp [altFoldThird_def]
  have hc0 : blockC0 altFoldThird = 0 := by simp [blockC0, h02]
  have hbase : blockBase altFoldThird = 1 := by simp [blockBase, h01]
  have he1 : genESeq altFoldThird 1 = 4 := by
    rw [genESeq_eq_cand altFoldThird_mem,
      show (1 : ℕ) = 3 * 0 + blockC0 altFoldThird + 0 + 1 by omega,
      genESeqCand_block altFoldThird 0 0 (by omega)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one altFoldThird 1) with he | he <;>
      simp [hbase, altFoldThird_genEps_zero, he, blockOffset]
  have hr1 : genRSeq altFoldThird 1 = 4 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, genRSeq_succ, he1, genESeq_zero]
  have hs1 : genSigmaSeq altFoldThird 1 = 4 := by
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl,
      genSigmaSeq_odd_of_eq altFoldThird altFoldThird_mem h01 0]
    exact hr1
  have hb1 : genBSeq altFoldThird 1 = 1 := genBSeq_one_of_eq altFoldThird_mem h01
  rw [hs1, hb1]
  omega

/-- Discrepancy bounds `0 ≤ genHSeq f n ≤ 4` for all `n : ℕ` when `f 0 = f 1`. -/
theorem genHSeq_bounds_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (n : ℕ) : 0 ≤ genHSeq f n ∧ genHSeq f n ≤ 4 :=
  genGSeq_bounds_of_eq f hf h01 n

/-- Discrepancy bounds `-4 ≤ genHSeq f n ≤ 0` for all `n : ℕ` when `f 0 ≠ f 1`. -/
theorem genHSeq_bounds_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (n : ℕ) : -4 ≤ genHSeq f n ∧ genHSeq f n ≤ 0 :=
  genGSeq_bounds_of_ne f hf h01 n

/-- Uniform discrepancy bounds `-4 ≤ genHSeq f n ≤ 4` for all `f : ℕ → {-1, 1}` and `n : ℕ`. -/
theorem genHSeq_bounds (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) (n : ℕ) :
    -4 ≤ genHSeq f n ∧ genHSeq f n ≤ 4 :=
  genGSeq_bounds f hf n

end Papers.arxiv_2501_00784
