module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization and documentation) from: Cheng Yeaw Ku, Leyou Xu,
   "Proof of a conjecture on eigenvalues of transposition graph", arXiv:2506.14419v1
   (https://arxiv.org/abs/2506.14419). Copyright (c) 2025 Cheng Yeaw Ku, Leyou Xu. Licensed under
   CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14419.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_14419.SmallEigenvalues

/-!
# The Odd Case for Eigenvalues of the Transposition Graph

Complete formalization of Section 3.1 (`The odd case`) of Ku and Xu (`arXiv:2506.14419v1`) under
standard Lean axioms: when $n - a \equiv 1 \pmod{2}$ and $3 \le a \le \lfloor (n - 15) / 3
\rfloor$ with $n \ge 24$, every integer in $\bigl[\binom{a - 1}{2} + 1, \binom{a}{2}\bigr]$ is
realized as the total cell content $\rho_\lambda$ of an explicit partition $\lambda \vdash n$
whose first row and column height are at most $\lfloor (n - 1) / 2 \rfloor$, and hence is an
eigenvalue of $\mathrm{Cay}(S_n, T_n)$.

## Main declarations

- `Papers.arxiv_2506_14419.lemma_odd`, `Papers.arxiv_2506_14419.exists_partition_odd`
- `Papers.arxiv_2506_14419.lemma_odd1`, `Papers.arxiv_2506_14419.exists_partition_odd1`,
  `Papers.arxiv_2506_14419.odd1_boundary_counterexample`,
  `Papers.arxiv_2506_14419.odd1_ten_counterexample`
- `Papers.arxiv_2506_14419.lemma_odd2`, `Papers.arxiv_2506_14419.exists_partition_odd2`
- `Papers.arxiv_2506_14419.corollary_corodd`,
  `Papers.arxiv_2506_14419.exists_partition_corodd`
- `Papers.arxiv_2506_14419.lemma_odd3`, `Papers.arxiv_2506_14419.exists_partition_odd3`
- `Papers.arxiv_2506_14419.lemma_odd4`, `Papers.arxiv_2506_14419.exists_partition_odd4`
- `Papers.arxiv_2506_14419.theorem_x1`, `Papers.arxiv_2506_14419.exists_partition_x1`

## Source correspondence

Corresponds to `transposition_eigenvalue_V3.tex`
(`arXiv:2506.14419v1`, Section 3.1, lines 209–437):
- Theorem 3.1 (`x1`, lines 209–211, 433–437): `theorem_x1`, `exists_partition_x1`.
- Lemma 3.1 (`odd`, lines 223–234): `lemma_odd`, `exists_partition_odd`.
- Lemma 3.2 (`odd1`, lines 237–248): `lemma_odd1`, `exists_partition_odd1`.
- Lemma 3.3 (`odd2`, lines 250–264): `lemma_odd2`, `exists_partition_odd2`.
- Corollary 3.1 (`corodd`, lines 268–270): `corollary_corodd`, `exists_partition_corodd`.
- Lemma 3.4 (`odd3`) & Table 1 (lines 281–302): `lemma_odd3`, `exists_partition_odd3`.
- Lemma 3.5 (`odd4`) & Table 2 (lines 363–380): `lemma_odd4`, `exists_partition_odd4`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2506_14419

/-! ### Arithmetic and Block-Validation Helpers -/

private theorem two_mul_choose_two_int (a : ℕ) :
    2 * (a.choose 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
  rcases a with _ | m
  · simp
  · rw [Nat.choose_two_right]
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨q, hq⟩ := heven
    have hdiv : (m + 1) * m / 2 = q := by omega
    simp only [Nat.add_sub_cancel, hdiv]
    have hqZ : (((m + 1) * m : ℕ) : ℤ) = ((2 * q : ℕ) : ℤ) := congrArg Nat.cast hq
    push_cast at hqZ ⊢
    linarith

private theorem two_mul_choose_two_sub (a : ℕ) (x : ℤ) :
    2 * ((a.choose 2 : ℤ) - x) = (a : ℤ) * ((a : ℤ) - 1) - 2 * x := by
  linarith [two_mul_choose_two_int a]

private theorem choose_sub_one_two_add_one {a : ℕ} (ha : 1 ≤ a) :
    ((a - 1).choose 2 : ℤ) + 1 = (a.choose 2 : ℤ) - ((a : ℤ) - 2) := by
  have h1 := two_mul_choose_two_int (a - 1)
  have haZ : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  rw [haZ] at h1
  linarith [two_mul_choose_two_int a]

private def posParts : List PartBlock → Prop
  | [] => True
  | b :: bs => (0 < b.mult → 0 < b.part) ∧ posParts bs

private def adjParts : List PartBlock → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: bs => b2.part ≤ b1.part ∧ adjParts (b2 :: bs)

private def boundedParts (M : ℕ) : List PartBlock → Prop
  | [] => True
  | b :: bs => (0 < b.mult → b.part ≤ M) ∧ boundedParts M bs

private theorem posParts_imp :
    ∀ {bs : List PartBlock}, posParts bs → ∀ b ∈ bs, 0 < b.mult → 0 < b.part
  | [], _, _, hb, _ => nomatch hb
  | _ :: _, ⟨h1, h2⟩, x, hx, hm => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h1 hm
    · exact posParts_imp h2 x hmem hm

private theorem boundedParts_imp {M : ℕ} :
    ∀ {bs : List PartBlock}, boundedParts M bs → ∀ b ∈ bs, 0 < b.mult → b.part ≤ M
  | [], _, _, hb, _ => nomatch hb
  | _ :: _, ⟨h1, h2⟩, x, hx, hm => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h1 hm
    · exact boundedParts_imp h2 x hmem hm

private theorem adjParts_step :
    ∀ {bs : List PartBlock}, adjParts bs →
      ∀ i (hi : i + 1 < bs.length), bs[i + 1].part ≤ bs[i].part
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, ⟨h12, _⟩, 0, _ => h12
  | _ :: b2 :: bs, ⟨_, hrest⟩, i + 1, hi => by
    have hi' : i + 1 < (b2 :: bs).length := by simpa using hi
    simpa using adjParts_step hrest i hi'

private theorem validBlocks_of_parts {n : ℕ} (bs : List PartBlock)
    (hpos : posParts bs) (hadj : adjParts bs) (hsum : blocksSum bs = n) : ValidBlocks n bs :=
  validBlocks_of_adjacent bs (posParts_imp hpos) (adjParts_step hadj) hsum

private theorem exists_bounded_of_parts {n : ℕ} (bs : List PartBlock) {k : ℤ} {M : ℕ}
    (hpos : posParts bs) (hadj : adjParts bs) (hsum : blocksSum bs = n)
    (hk : blockContentTwoSum bs 0 = 2 * k) (hpart : boundedParts M bs)
    (hlen : blocksLen bs ≤ M) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M :=
  exists_partition_bounded_of_blocks bs (validBlocks_of_parts bs hpos hadj hsum)
    hk (boundedParts_imp hpart) hlen

/-! ### 1. Lemma 3.1: Eigenvalue $\binom{a}{2}$ -/

/-- Bounded-partition witness for Lemma 3.1 (`odd`): $\bigl(\frac{1}{2}(n - a + 1), a + 1,
1 \times \frac{1}{2}(n - a - 3)\bigr) \vdash n$ realizes $\binom{a}{2}$. -/
theorem exists_partition_odd {n a : ℕ} (hn : 7 ≤ n) (ha1 : 2 ≤ a) (ha2 : a ≤ (n - 1) / 3)
    (hpar : (n - a) % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  refine exists_bounded_of_parts
    [⟨(n - a + 1) / 2, 1⟩, ⟨a + 1, 1⟩, ⟨1, (n - a - 3) / 2⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  obtain ⟨q, hq0, hq1⟩ : ∃ q, (n - a - 3) / 2 = q ∧ (n - a + 1) / 2 = q + 2 :=
    ⟨(n - a - 3) / 2, rfl, by omega⟩
  simp only [hq0, hq1, blockContentTwoSum_cons, blockContentTwoSum_nil, two_mul_choose_two_int]
  push_cast
  ring

/-- **Eigenvalue $\binom{a}{2}$ in the odd case** (Lemma 3.1). -/
theorem lemma_odd {n a : ℕ} (hn : 7 ≤ n) (ha1 : 2 ≤ a) (ha2 : a ≤ (n - 1) / 3)
    (hpar : (n - a) % 2 = 1) :
    isEigenvalue n (a.choose 2 : ℤ) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_odd hn ha1 ha2 hpar
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 2. Lemma 3.2: Eigenvalue $\binom{a}{2} - 1$ and Boundary Counterexamples -/

/-- Bounded-partition witness for Lemma 3.2 (`odd1`, `transposition_eigenvalue_V3.tex:237-242`)
under the sharp upper bound $a \le \lfloor (n - 1) / 3 \rfloor$ excluding only
$(n, a) = (10, 3)$. -/
theorem exists_partition_odd1 {n a : ℕ} (hn : 9 ≤ n) (ha1 : 2 ≤ a) (ha2 : a ≤ (n - 1) / 3)
    (hpar : (n - a) % 2 = 1) (hne : ¬(n = 10 ∧ a = 3)) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - 1 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  by_cases ha3 : a ≤ (n - 3) / 3
  · refine exists_bounded_of_parts
      [⟨(n - a - 1) / 2, 1⟩, ⟨a + 1, 1⟩, ⟨3, 1⟩, ⟨1, (n - a - 7) / 2⟩]
      (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
      (by simp [boundedParts]; omega) (by simp; omega)
    obtain ⟨q, hq0, hq1⟩ : ∃ q, (n - a - 7) / 2 = q ∧ (n - a - 1) / 2 = q + 3 :=
      ⟨(n - a - 7) / 2, rfl, by omega⟩
    simp only [hq0, hq1, blockContentTwoSum_cons, blockContentTwoSum_nil, two_mul_choose_two_sub]
    push_cast
    ring
  · have hn_eq : n = 3 * a + 1 := by omega
    have ha4 : 4 ≤ a := by omega
    rcases (show a = 4 ∨ a = 5 ∨ 6 ≤ a by omega) with rfl | rfl | ha6
    · refine exists_bounded_of_parts
        [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩]
        (by simp [posParts]) (by simp [adjParts]) (by simp; omega)
        (by decide) (by simp [boundedParts]; omega) (by simp; omega)
    · refine exists_bounded_of_parts
        [⟨7, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩]
        (by simp [posParts]) (by simp [adjParts]) (by simp; omega)
        (by decide) (by simp [boundedParts]; omega) (by simp; omega)
    · refine exists_bounded_of_parts
        [⟨a, 1⟩, ⟨a - 1, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨1, a - 6⟩]
        (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
        (by simp [boundedParts]; omega) (by simp; omega)
      have e1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      have e2 : ((a - 6 : ℕ) : ℤ) = (a : ℤ) - 6 := by omega
      simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, e1, e2, two_mul_choose_two_sub]
      ring

/-- **Eigenvalue $\binom{a}{2} - 1$ in the odd case** (Lemma 3.2 / `odd1`,
`transposition_eigenvalue_V3.tex:237-242`), sharp on the full range
$2 \le a \le \lfloor (n - 1) / 3 \rfloor$ except $(n, a) = (10, 3)$. -/
theorem lemma_odd1 {n a : ℕ} (hn : 9 ≤ n) (ha1 : 2 ≤ a) (ha2 : a ≤ (n - 1) / 3)
    (hpar : (n - a) % 2 = 1) (hne : ¬(n = 10 ∧ a = 3)) :
    isEigenvalue n ((a.choose 2 : ℤ) - 1) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_odd1 hn ha1 ha2 hpar hne
  exact isEigenvalue_of_partition_eq lam hlam

/-- **Boundary counterexample to the printed partition in Lemma 3.2 at $(n, a) = (13, 4)$**:
the printed tuple $[4, 5, 3, 1]$ is not weakly decreasing, its sorted partition $[5, 4, 3, 1]
\vdash 13$ has total content $6 \ne 5 = \binom{4}{2} - 1$, whereas $[6, 3, 2, 1, 1] \vdash 13$
realizes $5 = \binom{4}{2} - 1$. -/
theorem odd1_boundary_counterexample :
    (4 = (13 - 1) / 3 ∧ (13 - 4) % 2 = 1) ∧
    ¬ ([4, 5, 3, 1] : List ℕ).Pairwise (· ≥ ·) ∧
    (∃ hsort : ValidBlocks 13 [⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩],
      (partitionOfBlocks _ hsort).totalContent = 6 ∧
      (partitionOfBlocks _ hsort).totalContent ≠ (Nat.choose 4 2 : ℤ) - 1) ∧
    (∃ hrep : ValidBlocks 13 [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩],
      (partitionOfBlocks _ hrep).totalContent = (Nat.choose 4 2 : ℤ) - 1) := by
  refine ⟨⟨by decide, by decide⟩, by decide, ?_, ?_⟩
  · have hsort : ValidBlocks 13 [⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] :=
      validBlocks_of_parts _ (by simp [posParts]) (by simp [adjParts]) (by simp)
    have h2 := two_mul_totalContent_partitionOfBlocks [⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] hsort
    have hc : blockContentTwoSum [⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩] 0 = 12 := by simp
    have htot : (partitionOfBlocks _ hsort).totalContent = 6 := by linarith
    have hch : (Nat.choose 4 2 : ℤ) - 1 = 5 := by decide
    exact ⟨hsort, htot, by omega⟩
  · have hrep : ValidBlocks 13 [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩] :=
      validBlocks_of_parts _ (by simp [posParts]) (by simp [adjParts]) (by simp)
    have h2 := two_mul_totalContent_partitionOfBlocks [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩] hrep
    have hc : blockContentTwoSum [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩] 0 = 10 := by simp
    have hch : (Nat.choose 4 2 : ℤ) - 1 = 5 := by decide
    exact ⟨hrep, by linarith⟩

/-- **Eigenvalue counterexample to Lemma 3.2 at $(n, a) = (10, 3)$**: all printed hypotheses
$9 \le 10$, $2 \le 3 \le \lfloor (10 - 1) / 3 \rfloor$, and $(10 - 3) \bmod 2 = 1$ hold, yet
$\binom{3}{2} - 1 = 2$ is not an eigenvalue of $\mathrm{Cay}(S_{10}, T_{10})$. -/
theorem odd1_ten_counterexample :
    9 ≤ 10 ∧ 2 ≤ 3 ∧ 3 ≤ (10 - 1) / 3 ∧ (10 - 3) % 2 = 1 ∧
      ¬ isEigenvalue 10 ((Nat.choose 3 2 : ℤ) - 1) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hch : (Nat.choose 3 2 : ℤ) - 1 = 2 := by decide
  rw [hch]
  exact not_isEigenvalue_ten_two

/-! ### 3. Lemma 3.3 & Corollary 3.1 -/

/-- Bounded-partition witness for Lemma 3.3 (`odd2`): $\bigl(\frac{1}{2}(n - a + 1 - 2b), a + 1,
b + 2, 2 \times (b - 1), 1 \times \frac{1}{2}(n - a - 3 - 4b)\bigr) \vdash n$ realizes
$\binom{a}{2} - b$. -/
theorem exists_partition_odd2 {n a b : ℕ} (hn : 17 ≤ n) (ha1 : 4 ≤ a) (ha2 : a ≤ (n + 3) / 5)
    (hpar : (n - a) % 2 = 1) (hb1 : 2 ≤ b) (hb2 : b + 2 ≤ a) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (b : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  refine exists_bounded_of_parts
    [⟨(n - a + 1 - 2 * b) / 2, 1⟩, ⟨a + 1, 1⟩, ⟨b + 2, 1⟩, ⟨2, b - 1⟩,
      ⟨1, (n - a - 3 - 4 * b) / 2⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 2 := ⟨b - 2, by omega⟩
  obtain ⟨q, hq0, hq1⟩ :
      ∃ q, (n - a - 3 - 4 * (d + 2)) / 2 = q ∧
        (n - a + 1 - 2 * (d + 2)) / 2 = q + (d + 2) + 2 :=
    ⟨(n - a - 3 - 4 * (d + 2)) / 2, rfl, by omega⟩
  simp only [hq0, hq1, show d + 2 - 1 = d + 1 by omega, blockContentTwoSum_cons,
    blockContentTwoSum_nil, two_mul_choose_two_sub]
  push_cast
  ring

/-- **Eigenvalue $\binom{a}{2} - b$ in the odd case** (Lemma 3.3). -/
theorem lemma_odd2 {n a b : ℕ} (hn : 17 ≤ n) (ha1 : 4 ≤ a) (ha2 : a ≤ (n + 3) / 5)
    (hpar : (n - a) % 2 = 1) (hb1 : 2 ≤ b) (hb2 : b + 2 ≤ a) :
    isEigenvalue n ((a.choose 2 : ℤ) - (b : ℤ)) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_odd2 hn ha1 ha2 hpar hb1 hb2
  exact isEigenvalue_of_partition_eq lam hlam

/-- Bounded-partition witness for Corollary 3.1 (`corodd`) covering
$\bigl[\binom{a - 1}{2} + 1, \binom{a}{2}\bigr]$ for $17 \le n$ and
$3 \le a \le \lfloor (n + 3) / 5 \rfloor$. -/
theorem exists_partition_corodd {n a : ℕ} (hn : 17 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n + 3) / 5)
    (hpar : (n - a) % 2 = 1) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hlow := choose_sub_one_two_add_one (a := a) (by omega)
  obtain ⟨c, hcZ⟩ : ∃ c : ℕ, (c : ℤ) = (a.choose 2 : ℤ) - k :=
    ⟨((a.choose 2 : ℤ) - k).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hk_eq : k = (a.choose 2 : ℤ) - (c : ℤ) := by linarith
  have hca : c + 2 ≤ a := by
    have : (c : ℤ) ≤ (a : ℤ) - 2 := by linarith
    omega
  rw [hk_eq]
  rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
  · simpa using exists_partition_odd (by omega) (by omega) (by omega) hpar
  · simpa using exists_partition_odd1 (by omega) (by omega) (by omega) hpar (by omega)
  · exact exists_partition_odd2 hn (by omega) ha2 hpar hc2 hca

/-- **Interval corollary for small $a$ in the odd case** (Corollary 3.1). -/
theorem corollary_corodd {n a : ℕ} (hn : 17 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n + 3) / 5)
    (hpar : (n - a) % 2 = 1) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    isEigenvalue n k := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_corodd hn ha1 ha2 hpar hk1 hk2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 4. Lemma 3.4: Table 1 Partitions ($2 \le c \le b + 1$) -/

private theorem odd3_row1 {n a : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - 2 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 1⟩, ⟨a - 1, 1⟩, ⟨b, 1⟩, ⟨7, 1⟩, ⟨6, 1⟩, ⟨4, 1⟩, ⟨2, b - 7⟩, ⟨1, a - b - 1⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  have e2 : ((b - 7 : ℕ) : ℤ) = (b : ℤ) - 7 := by omega
  have e3 : ((a - b - 1 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 1 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, two_mul_choose_two_sub]
  ring

private theorem odd3_row2 {n a : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - 3 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 2⟩, ⟨b, 1⟩, ⟨6, 2⟩, ⟨3, 1⟩, ⟨2, b - 7⟩, ⟨1, a - b⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((b - 7 : ℕ) : ℤ) = (b : ℤ) - 7 := by omega
  have e2 : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, two_mul_choose_two_sub]
  ring

private theorem odd3_row3 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (hpar : (n - a) % 2 = 1) (hc1 : 4 ≤ c) (hc2 : c ≤ ((n - 3 * a - 1) / 2 + 1) / 2) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 2⟩, ⟨b - c + 5, 1⟩, ⟨2 + c, 1⟩, ⟨4, 1⟩, ⟨3, c - 3⟩, ⟨2, b + 2 - 2 * c⟩,
      ⟨1, a - b + c - 5⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((b - c + 5 : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) + 5 := by omega
  have e2 : ((c - 3 : ℕ) : ℤ) = (c : ℤ) - 3 := by omega
  have e3 : ((b + 2 - 2 * c : ℕ) : ℤ) = (b : ℤ) + 2 - 2 * (c : ℤ) := by omega
  have e4 : ((a - b + c - 5 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + (c : ℤ) - 5 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, e4, two_mul_choose_two_sub]
  ring

private theorem odd3_row4 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (hpar : (n - a) % 2 = 1) (hc1 : ((n - 3 * a - 1) / 2 + 1) / 2 + 1 ≤ c)
    (hc2 : c + 2 ≤ (n - 3 * a - 1) / 2) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 2⟩, ⟨c + 2, 1⟩, ⟨b - c + 4, 1⟩, ⟨6, 1⟩, ⟨3, b - c - 2⟩, ⟨2, 2 * c - b - 1⟩,
      ⟨1, a - c - 3⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((b - c + 4 : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) + 4 := by omega
  have e2 : ((b - c - 2 : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) - 2 := by omega
  have e3 : ((2 * c - b - 1 : ℕ) : ℤ) = 2 * (c : ℤ) - (b : ℤ) - 1 := by omega
  have e4 : ((a - c - 3 : ℕ) : ℤ) = (a : ℤ) - (c : ℤ) - 3 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, e4, two_mul_choose_two_sub]
  ring

private theorem odd3_row5 {n a : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (((n - 3 * a - 1) / 2 - 1 : ℕ) : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 2⟩, ⟨b, 1⟩, ⟨7, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, b - 6⟩, ⟨1, a - b - 1⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((b - 6 : ℕ) : ℤ) = (b : ℤ) - 6 := by omega
  have e2 : ((a - b - 1 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 1 := by omega
  have e3 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, two_mul_choose_two_sub]
  ring

private theorem odd3_row6 {n a : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (((n - 3 * a - 1) / 2 : ℕ) : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 2⟩, ⟨b + 1, 1⟩, ⟨6, 1⟩, ⟨4, 1⟩, ⟨2, b - 4⟩, ⟨1, a - b - 2⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((b - 4 : ℕ) : ℤ) = (b : ℤ) - 4 := by omega
  have e2 : ((a - b - 2 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 2 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, two_mul_choose_two_sub]
  ring

private theorem odd3_row7 {n a : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (((n - 3 * a - 1) / 2 + 1 : ℕ) : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 1⟩, ⟨a - 1, 1⟩, ⟨b, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨2, b - 6⟩, ⟨1, a - b - 2⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  have e2 : ((b - 6 : ℕ) : ℤ) = (b : ℤ) - 6 := by omega
  have e3 : ((a - b - 2 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 2 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, two_mul_choose_two_sub]
  ring

/-- Bounded-partition witness for Lemma 3.4 (`odd3`) covering $\binom{a}{2} - c$ for
$2 \le c \le b + 1$ via the 7 rows of Table 1. -/
theorem exists_partition_odd3 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) (hc1 : 2 ≤ c)
    (hc2 : c ≤ (n - 3 * a - 1) / 2 + 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  have hb7 : 7 ≤ b := by omega
  rcases (show c = 2 ∨ c = 3 ∨ (4 ≤ c ∧ c ≤ (b + 1) / 2) ∨
      ((b + 1) / 2 + 1 ≤ c ∧ c + 2 ≤ b) ∨ c = b - 1 ∨ c = b ∨ c = b + 1 by omega) with
    rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · simpa using odd3_row1 hn ha1 ha2 hpar
  · simpa using odd3_row2 hn ha1 ha2 hpar
  · exact odd3_row3 hn ha1 hpar h1 h2
  · exact odd3_row4 hn ha1 hpar h1 h2
  · exact odd3_row5 hn ha1 ha2 hpar
  · exact odd3_row6 hn ha1 ha2 hpar
  · exact odd3_row7 hn ha1 ha2 hpar

/-- **Eigenvalues $\binom{a}{2} - c$ for $2 \le c \le b + 1$ in the odd case** (Lemma 3.4). -/
theorem lemma_odd3 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 1) (hc1 : 2 ≤ c)
    (hc2 : c ≤ (n - 3 * a - 1) / 2 + 1) :
    isEigenvalue n ((a.choose 2 : ℤ) - (c : ℤ)) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_odd3 hn ha1 ha2 hpar hc1 hc2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 5. Lemma 3.5: Table 2 Partitions ($b + 2 \le c \le a - 2$) -/

private theorem odd4_row1 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 11) / 3) (hpar : (n - a) % 2 = 1)
    (hc1 : (n - 3 * a - 1) / 2 + 2 ≤ c) (hc2 : c + 2 ≤ a)
    (hcmid : c ≤ (a + (n - 3 * a - 1) / 2) / 2) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 1⟩, ⟨a + b - c + 2, 1⟩, ⟨c + 1, 1⟩, ⟨4, 1⟩, ⟨2, c - 3⟩, ⟨1, a + b - 2 * c⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((a + b - c + 2 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - (c : ℤ) + 2 := by omega
  have e2 : ((c - 3 : ℕ) : ℤ) = (c : ℤ) - 3 := by omega
  have e3 : ((a + b - 2 * c : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - 2 * (c : ℤ) := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, two_mul_choose_two_sub]
  ring

private theorem odd4_row2 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 11) / 3) (hpar : (n - a) % 2 = 1)
    (hc1 : (n - 3 * a - 1) / 2 + 2 ≤ c) (hc2 : c + 2 ≤ a)
    (hcmid : (a + (n - 3 * a - 1) / 2) / 2 ≤ c) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a - 1) / 2
  refine exists_bounded_of_parts
    [⟨a, 1⟩, ⟨c + 1, 1⟩, ⟨a + b - c - 1, 1⟩, ⟨6, 2⟩, ⟨2, a + b - c - 7⟩,
      ⟨1, 2 * c + 3 - a - b⟩]
    (by simp [posParts]; omega) (by simp [adjParts]; omega) (by simp; omega) ?_
    (by simp [boundedParts]; omega) (by simp; omega)
  have e1 : ((a + b - c - 1 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - (c : ℤ) - 1 := by omega
  have e2 : ((a + b - c - 7 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - (c : ℤ) - 7 := by omega
  have e3 : ((2 * c + 3 - a - b : ℕ) : ℤ) = 2 * (c : ℤ) - (a : ℤ) - (b : ℤ) + 3 := by omega
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, e1, e2, e3, two_mul_choose_two_sub]
  ring

/-- Bounded-partition witness for Lemma 3.5 (`odd4`) covering $\binom{a}{2} - c$ for
$b + 2 \le c \le a - 2$ via the 2 rows of Table 2. -/
theorem exists_partition_odd4 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 11) / 3) (hpar : (n - a) % 2 = 1)
    (hc1 : (n - 3 * a - 1) / 2 + 2 ≤ c) (hc2 : c + 2 ≤ a) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases le_total c ((a + (n - 3 * a - 1) / 2) / 2) with hle | hge
  · exact odd4_row1 hn ha1 ha2 hpar hc1 hc2 hle
  · exact odd4_row2 hn ha1 ha2 hpar hc1 hc2 hge

/-- **Eigenvalues $\binom{a}{2} - c$ for $b + 2 \le c \le a - 2$ in the odd case**
(Lemma 3.5). -/
theorem lemma_odd4 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 7) / 5 ≤ a)
    (ha2 : a ≤ (n - 11) / 3) (hpar : (n - a) % 2 = 1)
    (hc1 : (n - 3 * a - 1) / 2 + 2 ≤ c) (hc2 : c + 2 ≤ a) :
    isEigenvalue n ((a.choose 2 : ℤ) - (c : ℤ)) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_odd4 hn ha1 ha2 hpar hc1 hc2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 6. Theorem 3.1: Main Interval Theorem for the Odd Case -/

/-- Bounded-partition witness for Theorem 3.1 (`x1`): for $24 \le n$,
$3 \le a \le \lfloor (n - 15) / 3 \rfloor$, and $n - a \equiv 1 \pmod{2}$, every integer
$k \in \bigl[\binom{a - 1}{2} + 1, \binom{a}{2}\bigr]$ is realized by a partition $\lambda \vdash n$
with first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_x1 {n a : ℕ} (hn : 24 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n - 15) / 3)
    (hpar : (n - a) % 2 = 1) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases (show n ≤ 44 ∨ 45 ≤ n by omega) with hn44 | hn45
  · exact exists_partition_corodd (by omega) ha1 (by omega) hpar hk1 hk2
  · rcases (show a ≤ (n + 3) / 5 ∨ (n + 7) / 5 ≤ a by omega) with ha_small | ha_large
    · exact exists_partition_corodd (by omega) ha1 ha_small hpar hk1 hk2
    · have hlow := choose_sub_one_two_add_one (a := a) (by omega)
      obtain ⟨c, hcZ⟩ : ∃ c : ℕ, (c : ℤ) = (a.choose 2 : ℤ) - k :=
        ⟨((a.choose 2 : ℤ) - k).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hk_eq : k = (a.choose 2 : ℤ) - (c : ℤ) := by linarith
      have hca : c + 2 ≤ a := by
        have : (c : ℤ) ≤ (a : ℤ) - 2 := by linarith
        omega
      rw [hk_eq]
      set b := (n - 3 * a - 1) / 2
      rcases (show c = 0 ∨ c = 1 ∨ (2 ≤ c ∧ c ≤ b + 1) ∨ b + 2 ≤ c by omega) with
        rfl | rfl | ⟨hc1, hc2⟩ | hc1
      · simpa using exists_partition_odd (by omega) (by omega) (by omega) hpar
      · simpa using exists_partition_odd1 (by omega) (by omega) (by omega) hpar (by omega)
      · exact exists_partition_odd3 hn45 ha_large ha2 hpar hc1 hc2
      · exact exists_partition_odd4 hn45 ha_large (by omega) hpar hc1 hca

/-- **The odd case** (Theorem 3.1): for $24 \le n$ and
$3 \le a \le \lfloor (n - 15) / 3 \rfloor$ with $n - a \equiv 1 \pmod{2}$, every integer
$k \in \bigl[\binom{a - 1}{2} + 1, \binom{a}{2}\bigr]$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$. -/
theorem theorem_x1 {n a : ℕ} (hn : 24 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n - 15) / 3)
    (hpar : (n - a) % 2 = 1) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    isEigenvalue n k := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_x1 hn ha1 ha2 hpar hk1 hk2
  exact isEigenvalue_of_partition_eq lam hlam

end Papers.arxiv_2506_14419
