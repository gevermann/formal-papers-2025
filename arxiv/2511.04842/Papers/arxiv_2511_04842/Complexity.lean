module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Zhang, Yuntao Liu, "Security
   Evaluation of Quantum Circuit Split Compilation under an Oracle-Guided Attack",
   arXiv:2511.04842, https://arxiv.org/abs/2511.04842. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04842.Defs

import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Search-Space Reduction, Ascending-Order Optimality, and Depth Monotonicity

Formalization of the combinatorial complexity claims in `arXiv:2511.04842`:

- Single-cut (`m!`) and multi-cut (`∏_r m_r!`) brute-force permutation spaces (§2.2,
  `main.tex:185`).
- Hierarchical block-permutation complexity `∑_{b=1}^m n_b b! ≤ m!` and strict reduction `< m!`
  for `m ≥ 3` whenever Split 2 is not fully entangled (§4.3, `main.tex:387–388`), plus the sharp
  boundary case `m = 2` (`2 · 1! = 2!`).
- Global optimality of processing qubit blocks in ascending order of block size `b` to minimize
  Phase-1 subset-sensitization oracle queries `2 ∑_j C(r_j, b_j)` (§4.2.2, `main.tex:264`).
- Monotonicity of entanglement-block complexity as the number of Split-2 layers `n` increases
  (§5.3, `main.tex:432–433`).
- Explicit comparison between Phase-2 complexity `∑ n_b b!` and full Phase-1 + Phase-2 worst-case
  query count (`m = 3` witness and `m ≥ 5` asymptotic dominance over `m!`).

## Main results

- `card_singleCut_perms`, `card_multiCut_perms`: exact cardinalities of single-cut and multi-cut
  split-compilation permutation spaces.
- `circuitBlockComplexity_le_factorial`, `circuitBlockComplexity_lt_factorial_of_not_connected`:
  hierarchical block-permutation search-space bound and strict reduction for `m ≥ 3`.
- `phase1Queries_sorted_le`: ascending block-size ordering globally minimizes Phase-1 queries.
- `circuitBlockComplexity_mono_splitDepth`: increasing Split-2 depth monotonically increases
  entanglement-block complexity.
-/

public section

namespace Papers.arxiv_2511_04842

open Finset Cslib.Quantum

/-! ### Brute-force split-compilation candidate spaces (§2.2, `main.tex:185`) -/

/-- A single split cut exposing `m` boundary wires has `m!` candidate cross-partition permutations
(§2.2, `main.tex:185`). -/
theorem card_singleCut_perms (m : ℕ) : Fintype.card (Equiv.Perm (Fin m)) = m.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Multiple independent cuts of boundary sizes `m₁, …, m_R` induce a candidate space of size
`∏_{r=1}^R m_r!` (§2.2, `main.tex:185`). -/
theorem card_multiCut_perms {R : ℕ} (ms : Fin R → ℕ) :
    Fintype.card (∀ r : Fin R, Equiv.Perm (Fin (ms r))) = ∏ r : Fin R, (ms r).factorial := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ => card_singleCut_perms (ms r)

/-! ### Hierarchical block-permutation complexity (§4.3, `main.tex:387–388`) -/

/-- Sum of factorials `∑_j b_j!` for a list `bs` of qubit-block sizes. -/
def blockPermComplexity (bs : List ℕ) : ℕ :=
  (bs.map Nat.factorial).sum

/-- Empty block list has zero block-permutation complexity. -/
@[simp] theorem blockPermComplexity_nil : blockPermComplexity [] = 0 := by
  rfl

/-- Prepending a block of size `a` adds `a!` to `blockPermComplexity`. -/
@[simp] theorem blockPermComplexity_cons (a : ℕ) (l : List ℕ) :
    blockPermComplexity (a :: l) = a.factorial + blockPermComplexity l := by
  simp [blockPermComplexity]

/-- Sum formula for `blockPermComplexity`. -/
theorem blockPermComplexity_eq_sum (bs : List ℕ) :
    blockPermComplexity bs = (bs.map Nat.factorial).sum := by
  rfl

/-- Graph-level block-permutation complexity `∑_{b=1}^m n_b b!`. -/
noncomputable def graphBlockComplexity {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ :=
  ∑ b ∈ Finset.Icc 1 m, graphBlockCount G b * b.factorial

/-- Circuit-level block-permutation complexity `∑_{b=1}^m n_b b!` of Split 2
(§4.3, `main.tex:387`). -/
noncomputable def circuitBlockComplexity {m : ℕ} (C : Circuit m) : ℕ :=
  graphBlockComplexity (entanglementGraph C)

/-- Product of block permutation counts `∏_{b=1}^m (b!)^{n_b}`: total number of global wire
permutations consistent with the true block assignment `A^b_i ↔ B^b_i`. -/
noncomputable def circuitBlockPermProduct {m : ℕ} (C : Circuit m) : ℕ :=
  ∏ b ∈ Finset.Icc 1 m, (b.factorial) ^ (blockCount C b)

/-- Rewriting `graphBlockComplexity G` as a sum of `B.card!` over all qubit blocks `B`. -/
theorem graphBlockComplexity_eq_sum {m : ℕ} (G : SimpleGraph (Fin m)) :
    graphBlockComplexity G = ∑ B ∈ graphBlocks G, B.card.factorial := by
  have hmap : ∀ B ∈ graphBlocks G, B.card ∈ Finset.Icc 1 m :=
    fun B hB => card_mem_Icc_of_mem_graphBlocks G hB
  have hfiber := Finset.sum_fiberwise_of_maps_to hmap
    (f := fun B : Finset (Fin m) => B.card.factorial)
  rw [← hfiber, graphBlockComplexity]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [graphBlockCount_eq]
  have hconst : ∑ B ∈ (graphBlocks G).filter (fun B => B.card = b), B.card.factorial =
      ∑ _B ∈ (graphBlocks G).filter (fun B => B.card = b), b.factorial :=
    Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_filter.mp hB).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]

/-- Rewriting `circuitBlockComplexity C` as `∑ B ∈ qubitBlocks C, B.card!`. -/
theorem circuitBlockComplexity_eq_sum {m : ℕ} (C : Circuit m) :
    circuitBlockComplexity C = ∑ B ∈ qubitBlocks C, B.card.factorial := by
  rw [circuitBlockComplexity, qubitBlocks_eq]
  exact graphBlockComplexity_eq_sum (entanglementGraph C)

/-- Fundamental factorial superadditivity: `a! + b! ≤ (a + b)!` for all positive `a, b ≥ 1`. -/
theorem factorial_add_factorial_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.factorial + b.factorial ≤ (a + b).factorial := by
  have hle : ∀ x y : ℕ, 1 ≤ x → x ≤ y → x.factorial + y.factorial ≤ (x + y).factorial := by
    intro x y hx hxy
    have hfac : x.factorial ≤ y.factorial := Nat.factorial_le hxy
    have hy1 : 2 ≤ y + 1 := by omega
    have h1 : x.factorial + y.factorial ≤ (y + 1) * y.factorial := by
      have : x.factorial + y.factorial ≤ 2 * y.factorial := by omega
      exact this.trans (Nat.mul_le_mul_right _ hy1)
    have h2 : (y + 1) * y.factorial = (y + 1).factorial := (Nat.factorial_succ y).symm
    have h3 : (y + 1).factorial ≤ (x + y).factorial := Nat.factorial_le (by omega)
    exact h1.trans (h2 ▸ h3)
  rcases le_total a b with hab | hba
  · exact hle a b ha hab
  · rw [add_comm a.factorial, add_comm a b]
    exact hle b a hb hba

/-- Strict factorial superadditivity: `a! + b! < (a + b)!` for all `a, b ≥ 1` with `a + b ≥ 3`. -/
theorem factorial_add_factorial_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h3 : 3 ≤ a + b) :
    a.factorial + b.factorial < (a + b).factorial := by
  have hlt : ∀ x y : ℕ, 1 ≤ x → x ≤ y → 3 ≤ x + y →
      x.factorial + y.factorial < (x + y).factorial := by
    intro x y hx hxy hsum
    have hy2 : 2 ≤ y := by omega
    have hfac : x.factorial ≤ y.factorial := Nat.factorial_le hxy
    have hypos : 0 < y.factorial := Nat.factorial_pos y
    have h1 : x.factorial + y.factorial < (y + 1) * y.factorial := by
      have h3y : 3 ≤ y + 1 := by omega
      have : 2 * y.factorial < 3 * y.factorial := by omega
      have hmul : 3 * y.factorial ≤ (y + 1) * y.factorial := Nat.mul_le_mul_right _ h3y
      omega
    have h2 : (y + 1) * y.factorial = (y + 1).factorial := (Nat.factorial_succ y).symm
    have h3' : (y + 1).factorial ≤ (x + y).factorial := Nat.factorial_le (by omega)
    exact lt_of_lt_of_le (h2 ▸ h1) h3'
  rcases le_total a b with hab | hba
  · exact hlt a b ha hab h3
  · rw [add_comm a.factorial, add_comm a b]
    exact hlt b a hb hba (by omega)

/-- For any finite family of positive block sizes, `∑ x ∈ s, (f x)! ≤ (∑ x ∈ s, f x)!`. -/
theorem sum_factorial_le_factorial_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) :
    ∑ x ∈ s, (f x).factorial ≤ (∑ x ∈ s, f x).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 1 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    by_cases hs : s = ∅
    · subst hs; simp
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      obtain ⟨b, hb⟩ := hne
      have hsum_pos : 1 ≤ ∑ x ∈ s, f x :=
        (hfs b hb).trans (Finset.single_le_sum (fun x _ => Nat.zero_le (f x)) hb)
      exact (Nat.add_le_add_left (ih hfs) _).trans (factorial_add_factorial_le hfa hsum_pos)

/-- Strict inequality `∑ x ∈ s, (f x)! < (∑ x ∈ s, f x)!` when `|s| ≥ 2` and total size `≥ 3`. -/
theorem sum_factorial_lt_factorial_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) (hcard : 2 ≤ s.card) (hsum : 3 ≤ ∑ x ∈ s, f x) :
    ∑ x ∈ s, (f x).factorial < (∑ x ∈ s, f x).factorial := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let t := s.erase a
  have hat : a ∉ t := Finset.notMem_erase a s
  have hst : insert a t = s := Finset.insert_erase ha
  have htcard : t.card = s.card - 1 := Finset.card_erase_of_mem ha
  have hcard_t : 1 ≤ t.card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have hfa : 1 ≤ f a := hf a ha
  have hft : ∀ x ∈ t, 1 ≤ f x := fun x hx => hf x (Finset.mem_of_mem_erase hx)
  have hsum_t : 1 ≤ ∑ x ∈ t, f x :=
    (hft b hb).trans (Finset.single_le_sum (fun x _ => Nat.zero_le (f x)) hb)
  have hsum_eq : f a + ∑ x ∈ t, f x = ∑ x ∈ s, f x := by
    rw [← Finset.sum_insert hat, hst]
  have hfac_eq : (f a).factorial + ∑ x ∈ t, (f x).factorial = ∑ x ∈ s, (f x).factorial := by
    rw [← Finset.sum_insert (f := fun x => (f x).factorial) hat, hst]
  rw [← hfac_eq, ← hsum_eq]
  have hle := sum_factorial_le_factorial_sum t f hft
  exact lt_of_le_of_lt (Nat.add_le_add_left hle _)
    (factorial_add_factorial_lt hfa hsum_t (by omega))

/-- List version: `blockPermComplexity bs ≤ bs.sum!` for positive block sizes `bs`. -/
theorem blockPermComplexity_le_factorial (bs : List ℕ) (hbs : ∀ b ∈ bs, 1 ≤ b) :
    blockPermComplexity bs ≤ bs.sum.factorial := by
  induction bs with
  | nil => simp [blockPermComplexity]
  | cons a l ih =>
    simp only [blockPermComplexity, List.map_cons, List.sum_cons] at ih ⊢
    have ha : 1 ≤ a := hbs a (by simp)
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => hbs b (by simp [hb])
    cases l with
    | nil => simp
    | cons b l' =>
      have hpos : 1 ≤ (b :: l').sum := by
        have hb : 1 ≤ b := hl b (by simp)
        simp only [List.sum_cons]
        omega
      exact (Nat.add_le_add_left (ih hl) _).trans (factorial_add_factorial_le ha hpos)

/-- List version of strict search-space reduction for `≥ 2` blocks of total size `≥ 3`. -/
theorem blockPermComplexity_lt_factorial (bs : List ℕ) (hbs : ∀ b ∈ bs, 1 ≤ b)
    (hlen : 2 ≤ bs.length) (hsum : 3 ≤ bs.sum) :
    blockPermComplexity bs < bs.sum.factorial := by
  cases bs with
  | nil => simp at hlen
  | cons a l =>
    cases l with
    | nil => simp at hlen
    | cons b l' =>
      simp only [blockPermComplexity, List.map_cons, List.sum_cons] at hsum ⊢
      have ha : 1 ≤ a := hbs a (by simp)
      have hl : ∀ x ∈ b :: l', 1 ≤ x := fun x hx => hbs x (by simp [hx])
      have hpos : 1 ≤ b + l'.sum := by
        have hb : 1 ≤ b := hl b (by simp)
        omega
      have ih := blockPermComplexity_le_factorial (b :: l') hl
      simp only [blockPermComplexity, List.map_cons, List.sum_cons] at ih
      exact lt_of_le_of_lt (Nat.add_le_add_left ih _)
        (factorial_add_factorial_lt ha hpos (by omega))

/-- For any `m`-qubit Split-2 circuit `C`, the hierarchical block-permutation complexity never
exceeds brute-force `m!` (§4.3, `main.tex:387`). -/
theorem circuitBlockComplexity_le_factorial {m : ℕ} (C : Circuit m) :
    circuitBlockComplexity C ≤ m.factorial := by
  rw [circuitBlockComplexity_eq_sum]
  have hsum : ∑ B ∈ qubitBlocks C, B.card = m := by
    rw [qubitBlocks_eq]
    exact sum_card_graphBlocks (entanglementGraph C)
  exact (sum_factorial_le_factorial_sum (qubitBlocks C) Finset.card fun B hB =>
    (nonempty_of_mem_graphBlocks (entanglementGraph C) (qubitBlocks_eq C ▸ hB)).card_pos).trans_eq
    (by rw [hsum])

/-- If `entanglementGraph C` is disconnected on `m ≥ 1` qubits, Split 2 decomposes into at least
two disjoint qubit blocks. -/
theorem two_le_card_qubitBlocks_of_not_connected {m : ℕ} (C : Circuit m) (hm : 1 ≤ m)
    (hnc : ¬ (entanglementGraph C).Connected) : 2 ≤ (qubitBlocks C).card := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  by_contra hlt
  have hle : (qubitBlocks C).card ≤ 1 := by omega
  apply hnc
  refine ⟨fun u v => ?_⟩
  have hu : graphBlockOf (entanglementGraph C) u ∈ qubitBlocks C := by
    rw [qubitBlocks_eq]
    exact graphBlockOf_mem_graphBlocks (entanglementGraph C) u
  have hv : graphBlockOf (entanglementGraph C) v ∈ qubitBlocks C := by
    rw [qubitBlocks_eq]
    exact graphBlockOf_mem_graphBlocks (entanglementGraph C) v
  have heq : graphBlockOf (entanglementGraph C) u = graphBlockOf (entanglementGraph C) v :=
    Finset.card_le_one.mp hle _ hu _ hv
  have hmem : v ∈ graphBlockOf (entanglementGraph C) u := by
    rw [heq]; exact mem_graphBlockOf_self _ v
  exact (mem_graphBlockOf _ u v).mp hmem

/-- Strict search-space reduction (§4.3, `main.tex:387–388`): whenever `m ≥ 3` and not all qubits
entangle together in Split 2 (`¬ (entanglementGraph C).Connected`), the block-permutation
complexity is strictly smaller than brute-force `m!`. -/
theorem circuitBlockComplexity_lt_factorial_of_not_connected {m : ℕ} (C : Circuit m) (hm : 3 ≤ m)
    (hnc : ¬ (entanglementGraph C).Connected) :
    circuitBlockComplexity C < m.factorial := by
  rw [circuitBlockComplexity_eq_sum]
  have hsum : ∑ B ∈ qubitBlocks C, B.card = m := by
    rw [qubitBlocks_eq]
    exact sum_card_graphBlocks (entanglementGraph C)
  have hlt := sum_factorial_lt_factorial_sum (qubitBlocks C) Finset.card
    (fun B hB =>
      (nonempty_of_mem_graphBlocks (entanglementGraph C) (qubitBlocks_eq C ▸ hB)).card_pos)
    (two_le_card_qubitBlocks_of_not_connected C (by omega) hnc)
    (hsum.symm ▸ hm)
  rwa [hsum] at hlt

/-- Sharp boundary case for `m = 2`: two unentangled single-qubit blocks have `2 · 1! = 2!`, so
`m ≥ 3` is necessary for strict inequality `< m!` (§4.3 Formalization Note). -/
theorem blockPermComplexity_eq_factorial_two_singletons :
    blockPermComplexity [1, 1] = (2 : ℕ).factorial := by
  decide

/-- Product of block factorials divides (and hence is at most) the total factorial. -/
theorem prod_factorial_dvd_factorial_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ x ∈ s, (f x).factorial) ∣ (∑ x ∈ s, f x).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_dvd_mul_left (f a).factorial ih).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (f a) (∑ x ∈ s, f x))

/-- The product of within-block permutation counts `∏_{b=1}^m (b!)^{n_b}` never exceeds `m!`. -/
theorem circuitBlockPermProduct_le_factorial {m : ℕ} (C : Circuit m) :
    circuitBlockPermProduct C ≤ m.factorial := by
  have hmap : ∀ B ∈ qubitBlocks C, B.card ∈ Finset.Icc 1 m :=
    fun B hB => card_mem_Icc_of_mem_graphBlocks (entanglementGraph C) (qubitBlocks_eq C ▸ hB)
  have hfiber := Finset.prod_fiberwise_of_maps_to (g := fun B : Finset (Fin m) => B.card) hmap
    (f := fun B : Finset (Fin m) => B.card.factorial)
  have hprod : circuitBlockPermProduct C = ∏ B ∈ qubitBlocks C, B.card.factorial := by
    rw [← hfiber, circuitBlockPermProduct]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [blockCount_eq, graphBlockCount_eq, qubitBlocks_eq]
    have hconst : ∏ B ∈ (graphBlocks (entanglementGraph C)).filter (fun B => B.card = b),
        B.card.factorial =
        ∏ _B ∈ (graphBlocks (entanglementGraph C)).filter (fun B => B.card = b), b.factorial :=
      Finset.prod_congr rfl fun B hB => by rw [(Finset.mem_filter.mp hB).2]
    rw [hconst, Finset.prod_const]
  rw [hprod]
  have hsum : ∑ B ∈ qubitBlocks C, B.card = m := by
    rw [qubitBlocks_eq]
    exact sum_card_graphBlocks (entanglementGraph C)
  have hdvd := prod_factorial_dvd_factorial_sum (qubitBlocks C) Finset.card
  rw [hsum] at hdvd
  exact Nat.le_of_dvd (Nat.factorial_pos _) hdvd

/-! ### Optimality of ascending block-size order (§4.2.2, `main.tex:264`) -/

/-- Worst-case number of candidate Split-1 subsets `A^b_i` enumerated in Phase 1 when processing
qubit blocks in the size order given by `bs`. -/
def phase1Candidates : List ℕ → ℕ
  | [] => 0
  | b :: rest => (b + rest.sum).choose b + phase1Candidates rest

/-- Worst-case Phase-1 oracle query count (`2` queries per candidate subset `A^b_i`,
Algorithm 1 `main.tex:341–346`). -/
def phase1Queries (bs : List ℕ) : ℕ :=
  2 * phase1Candidates bs

/-- Empty block list requires zero Phase-1 queries. -/
@[simp] theorem phase1Queries_nil : phase1Queries [] = 0 := by
  rfl

/-- Prepending a block of size `b` adds `2 * C(b + rest.sum, b)` to `phase1Queries`. -/
@[simp] theorem phase1Queries_cons (b : ℕ) (rest : List ℕ) :
    phase1Queries (b :: rest) = 2 * (b + rest.sum).choose b + phase1Queries rest := by
  simp [phase1Queries, phase1Candidates, mul_add]

/-- Full worst-case oracle query count of Algorithm 1 (Phase 1 subset sensitization + Phase 2
within-block permutation search). -/
def totalWorstCaseQueries (bs : List ℕ) : ℕ :=
  phase1Queries bs + blockPermComplexity bs

/-- Multinomial product identity `C(R, a) · C(R - a, b) = C(R, b) · C(R - b, a)` for `a + b ≤ R`. -/
theorem choose_mul_choose_eq (R a b : ℕ) (hab : a + b ≤ R) :
    R.choose a * (R - a).choose b = R.choose b * (R - b).choose a := by
  have hpos : 0 < a.factorial * b.factorial * (R - a - b).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : R.choose a * (R - a).choose b * (a.factorial * b.factorial * (R - a - b).factorial) =
      R.factorial := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ R by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ R - a by omega)
    calc
      R.choose a * (R - a).choose b * (a.factorial * b.factorial * (R - a - b).factorial)
        = R.choose a * a.factorial * ((R - a).choose b * b.factorial * (R - a - b).factorial) := by
          ring
      _ = R.choose a * a.factorial * (R - a).factorial := by rw [hc2]
      _ = R.factorial := hc1
  have h2 : R.choose b * (R - b).choose a * (a.factorial * b.factorial * (R - a - b).factorial) =
      R.factorial := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show b ≤ R by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ R - b by omega)
    have hsub : R - a - b = R - b - a := by omega
    calc
      R.choose b * (R - b).choose a * (a.factorial * b.factorial * (R - a - b).factorial)
        = R.choose b * b.factorial * ((R - b).choose a * a.factorial * (R - b - a).factorial) := by
          rw [hsub]; ring
      _ = R.choose b * b.factorial * (R - b).factorial := by rw [hc2]
      _ = R.factorial := hc1
  rw [h1, h2]

/-- Binomial unimodality: if `a ≤ b` and `a + b ≤ R`, then `C(R, a) ≤ C(R, b)`. -/
theorem choose_le_choose_of_le_of_add_le (R a b : ℕ) (hab : a ≤ b) (hsum : a + b ≤ R) :
    R.choose a ≤ R.choose b := by
  by_cases hb : b ≤ R / 2
  · exact Cslib.choose_le_choose_of_le_of_le_half hab hb
  · have hrb : R - b ≤ R / 2 := by omega
    have harb : a ≤ R - b := by omega
    have h := Cslib.choose_le_choose_of_le_of_le_half harb hrb
    rwa [Nat.choose_symm (show b ≤ R by omega)] at h

/-- Adjacent swap inequality: processing the smaller block `a ≤ b` first never increases the
Phase-1 candidate count `C(R, a) + C(R - a, b) ≤ C(R, b) + C(R - b, a)`. -/
theorem choose_swap_le (R a b : ℕ) (hab : a ≤ b) (hsum : a + b ≤ R) :
    R.choose a + (R - a).choose b ≤ R.choose b + (R - b).choose a := by
  have hprod := choose_mul_choose_eq R a b hsum
  have hx12 : R.choose a ≤ R.choose b := choose_le_choose_of_le_of_add_le R a b hab hsum
  have hy12 : (R - a).choose b ≤ R.choose b := Nat.choose_le_choose b (Nat.sub_le R a)
  have hx2pos : 0 < R.choose b := Nat.choose_pos (by omega)
  zify at hprod hx12 hy12 hx2pos ⊢
  have hfactor :
      ((R.choose b : ℤ) - (R.choose a : ℤ)) * ((R.choose b : ℤ) - ((R - a).choose b : ℤ)) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Insertion of `a` into a list preserving ascending order. -/
private def insertSorted (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- Insertion sort on `List ℕ`. -/
private def insertionSort : List ℕ → List ℕ
  | [] => []
  | a :: l => insertSorted a (insertionSort l)

private theorem sum_insertSorted (a : ℕ) (l : List ℕ) :
    (insertSorted a l).sum = a + l.sum := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    simp only [insertSorted]
    split_ifs
    · simp [List.sum_cons]
    · simp only [List.sum_cons, ih]
      omega

private theorem perm_insertSorted (a : ℕ) (l : List ℕ) :
    (insertSorted a l).Perm (a :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    simp only [insertSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)

private theorem pairwise_insertSorted (a : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertSorted]
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h
        · exact h.trans (hl.1 x hx)
      · rw [List.pairwise_cons]; exact hl
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih hl.2⟩
      have hx' := (perm_insertSorted a l).mem_iff.mp hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hx'
      · omega
      · exact hl.1 x hx'

private theorem perm_insertionSort (bs : List ℕ) : (insertionSort bs).Perm bs := by
  induction bs with
  | nil => simp [insertionSort]
  | cons a l ih =>
    exact (perm_insertSorted a (insertionSort l)).trans (List.Perm.cons a ih)

private theorem pairwise_insertionSort (bs : List ℕ) : (insertionSort bs).Pairwise (· ≤ ·) := by
  induction bs with
  | nil => simp [insertionSort]
  | cons a l ih => exact pairwise_insertSorted a ih

private theorem phase1Candidates_insertSorted_le (a : ℕ) (l : List ℕ) :
    phase1Candidates (insertSorted a l) ≤ phase1Candidates (a :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    simp only [insertSorted]
    split_ifs with h
    · exact le_rfl
    · have hba : b ≤ a := by omega
      simp only [phase1Candidates, sum_insertSorted, List.sum_cons]
      have hstep :
          (b + (a + l.sum)).choose b + phase1Candidates (insertSorted a l) ≤
            (b + (a + l.sum)).choose b + phase1Candidates (a :: l) :=
        Nat.add_le_add_left ih _
      have hswap := choose_swap_le (a + b + l.sum) b a hba (by omega)
      have hsub1 : a + b + l.sum - b = a + l.sum := by omega
      have hsub2 : a + b + l.sum - a = b + l.sum := by omega
      have hcomm : b + (a + l.sum) = a + b + l.sum := by omega
      have hcomm2 : a + (b + l.sum) = a + b + l.sum := by omega
      rw [hsub1, hsub2] at hswap
      simp only [phase1Candidates] at hstep
      rw [hcomm] at hstep ⊢
      rw [hcomm2]
      omega

private theorem phase1Candidates_insertionSort_le (bs : List ℕ) :
    phase1Candidates (insertionSort bs) ≤ phase1Candidates bs := by
  induction bs with
  | nil => simp [insertionSort]
  | cons a l ih =>
    simp only [insertionSort]
    refine (phase1Candidates_insertSorted_le a (insertionSort l)).trans ?_
    simp only [phase1Candidates]
    rw [(perm_insertionSort l).sum_eq]
    exact Nat.add_le_add_left ih _

/-- Global optimality of ascending block-size ordering (§4.2.2, `main.tex:264`): any permutation
`bs'` of `bs` sorted in ascending order (`bs'.Pairwise (· ≤ ·)`) achieves the minimum possible
Phase-1 candidate count over all permutations of the qubit blocks. -/
theorem phase1Candidates_sorted_le {bs bs' : List ℕ} (hperm : bs'.Perm bs)
    (hsorted : bs'.Pairwise (· ≤ ·)) :
    phase1Candidates bs' ≤ phase1Candidates bs := by
  have heq : bs' = insertionSort bs :=
    (hperm.trans (perm_insertionSort bs).symm).eq_of_pairwise
      (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted (pairwise_insertionSort bs)
  rw [heq]
  exact phase1Candidates_insertionSort_le bs

/-- Ascending block-size ordering globally minimizes Phase-1 oracle queries (§4.2.2,
`main.tex:264`). -/
theorem phase1Queries_sorted_le {bs bs' : List ℕ} (hperm : bs'.Perm bs)
    (hsorted : bs'.Pairwise (· ≤ ·)) :
    phase1Queries bs' ≤ phase1Queries bs :=
  Nat.mul_le_mul_left 2 (phase1Candidates_sorted_le hperm hsorted)

/-! ### Monotonicity of entanglement-block complexity with Split-2 depth (§5.3) -/

/-- Adding gates to Split 2 can only add edges to its entanglement graph. -/
theorem entanglementGraph_mono {m : ℕ} {C₁ C₂ : Circuit m} (h : ∀ g ∈ C₁, g ∈ C₂) :
    entanglementGraph C₁ ≤ entanglementGraph C₂ := by
  intro u v huv
  rw [entanglementGraph_adj_iff] at huv ⊢
  obtain ⟨hne, g, hg, hu, hv⟩ := huv
  exact ⟨hne, g, h g hg, hu, hv⟩

/-- Coarsening monotonicity: if `G₁ ≤ G₂`, every connected component of `G₁` is contained in a
connected component of `G₂`, so `graphBlockComplexity G₁ ≤ graphBlockComplexity G₂`. -/
theorem graphBlockComplexity_mono {m : ℕ} {G₁ G₂ : SimpleGraph (Fin m)} (h : G₁ ≤ G₂) :
    graphBlockComplexity G₁ ≤ graphBlockComplexity G₂ := by
  classical
  rw [graphBlockComplexity_eq_sum, graphBlockComplexity_eq_sum]
  let f : Finset (Fin m) → Finset (Fin m) := fun B₁ =>
    if hne : B₁.Nonempty then graphBlockOf G₂ hne.choose else ∅
  have hsub : ∀ B₁ ∈ graphBlocks G₁, B₁ ⊆ f B₁ := by
    intro B₁ hB₁
    have hne : B₁.Nonempty := nonempty_of_mem_graphBlocks G₁ hB₁
    have hf_eq : f B₁ = graphBlockOf G₂ hne.choose := by
      simp [f, hne]
    rw [hf_eq]
    intro u hu
    obtain ⟨v, rfl⟩ := (mem_graphBlocks_iff G₁ B₁).mp hB₁
    have hv_choose : G₁.Reachable v hne.choose := (mem_graphBlockOf G₁ v _).mp hne.choose_spec
    have hv_u : G₁.Reachable v u := (mem_graphBlockOf G₁ v u).mp hu
    have hreach1 : G₁.Reachable hne.choose u := hv_choose.symm.trans hv_u
    exact (mem_graphBlockOf G₂ _ u).mpr (hreach1.mono h)
  have hmap : ∀ B₁ ∈ graphBlocks G₁, f B₁ ∈ graphBlocks G₂ := by
    intro B₁ hB₁
    have hne : B₁.Nonempty := nonempty_of_mem_graphBlocks G₁ hB₁
    have hf_eq : f B₁ = graphBlockOf G₂ hne.choose := by
      simp [f, hne]
    rw [hf_eq]
    exact graphBlockOf_mem_graphBlocks G₂ _
  have hfiber := Finset.sum_fiberwise_of_maps_to hmap
    (f := fun B₁ : Finset (Fin m) => B₁.card.factorial)
  rw [← hfiber]
  refine Finset.sum_le_sum fun B₂ _ => ?_
  have hsum_le := sum_factorial_le_factorial_sum
    ((graphBlocks G₁).filter fun B₁ => f B₁ = B₂) Finset.card
    (fun B₁ hB₁ => (nonempty_of_mem_graphBlocks G₁ (Finset.mem_filter.mp hB₁).1).card_pos)
  refine hsum_le.trans (Nat.factorial_le ?_)
  have hdisj :
      (((graphBlocks G₁).filter fun B₁ => f B₁ = B₂) : Set (Finset (Fin m))).PairwiseDisjoint
        id :=
    (graphBlocks_pairwiseDisjoint G₁).subset (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hcard_union :
      (((graphBlocks G₁).filter fun B₁ => f B₁ = B₂).biUnion id).card =
        ∑ B₁ ∈ (graphBlocks G₁).filter fun B₁ => f B₁ = B₂, B₁.card :=
    Finset.card_biUnion hdisj
  rw [← hcard_union]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨B₁, hB₁, huB₁⟩ := hu
  obtain ⟨hB₁_mem, hfB₁⟩ := Finset.mem_filter.mp hB₁
  exact hfB₁ ▸ hsub B₁ hB₁_mem huB₁

/-- Monotonicity with Split-2 depth (§5.3, `main.tex:432–433`): retaining more trailing layers in
Split 2 (`n₁ ≤ n₂`) can only increase or preserve the entanglement-block complexity. -/
theorem circuitBlockComplexity_mono_splitDepth {m : ℕ} (layers : List (Circuit m)) {n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) :
    circuitBlockComplexity (split2Layers layers n₁) ≤
      circuitBlockComplexity (split2Layers layers n₂) := by
  apply graphBlockComplexity_mono
  apply entanglementGraph_mono
  intro g hg
  rw [mem_split2Layers_iff] at hg ⊢
  obtain ⟨layer, hlayer, hgl⟩ := hg
  refine ⟨layer, ?_, hgl⟩
  have hdrop : layers.drop (layers.length - n₂) =
      (layers.drop (layers.length - n₂)).take (layers.length - n₁ - (layers.length - n₂)) ++
        layers.drop (layers.length - n₁) := by
    have := List.take_append_drop (layers.length - n₁ - (layers.length - n₂))
      (layers.drop (layers.length - n₂))
    rw [List.drop_drop, show layers.length - n₂ + (layers.length - n₁ - (layers.length - n₂)) =
      layers.length - n₁ by omega] at this
    exact this.symm
  rw [hdrop]
  exact List.mem_append_right _ hlayer

/-! ### Phase-1 + Phase-2 total query count comparisons (§4.3 Formalization Note) -/

/-- For `m = 3` unentangled single-qubit blocks, Phase-2 complexity is `3 < 3! = 6`, whereas full
Phase-1 + Phase-2 worst-case query count is `15 > 6` (§4.3 Formalization Note). -/
theorem phase1_plus_phase2_exceeds_factorial_m3 :
    blockPermComplexity [1, 1, 1] < (3 : ℕ).factorial ∧
      (3 : ℕ).factorial < totalWorstCaseQueries [1, 1, 1] := by
  decide

/-- Closed form for `m` unentangled single-qubit blocks: `phase1Candidates = m(m+1)/2` and
`totalWorstCaseQueries = m(m+1) + m`. -/
theorem totalWorstCaseQueries_singletons (m : ℕ) :
    totalWorstCaseQueries (List.replicate m 1) = m * (m + 1) + m := by
  have hp1 : ∀ k : ℕ, 2 * phase1Candidates (List.replicate k 1) = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp [phase1Candidates]
    | succ k ih =>
      rw [List.replicate_succ, phase1Candidates, List.sum_replicate, smul_eq_mul, mul_one,
        Nat.choose_one_right, mul_add, ih]
      ring
  have hp2 : ∀ k : ℕ, blockPermComplexity (List.replicate k 1) = k := by
    intro k
    simp [blockPermComplexity]
  rw [totalWorstCaseQueries, phase1Queries, hp1, hp2]

/-- For `m ≥ 5` unentangled qubits, even the full Phase-1 + Phase-2 worst-case query count
`m(m + 1) + m` is strictly smaller than brute-force `m!`. -/
theorem totalWorstCaseQueries_singletons_lt_factorial (m : ℕ) (hm : 5 ≤ m) :
    totalWorstCaseQueries (List.replicate m 1) < m.factorial := by
  rw [totalWorstCaseQueries_singletons]
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have hmul : (k + 1) * (k * (k + 1) + k) < (k + 1) * k.factorial :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    nlinarith

end Papers.arxiv_2511_04842
