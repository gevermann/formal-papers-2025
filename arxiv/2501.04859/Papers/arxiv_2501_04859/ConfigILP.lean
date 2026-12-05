/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPSlack
public import Papers.arxiv_2501_04859.MultiChoiceILPDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Configuration Multi-Choice ILP and Multiway Partitioning Solvers (Section 4 & 5)

This module formalizes Section 4 (`main.tex:545-596`) and the multiplicity-level solver of
Section 5 (`main.tex:612-635`):
1. The **relaxed multiplicity model** `HMPartitionInstance.IsHMModIPRelax` (`main.tex:548-554`) and
   its equivalence with `mod-IP(a)` (`main.tex:555-562`, both `B = ∅` and `B ≠ ∅`), together with
   the bounded-configuration reduction (`x_{i,k} < p_max^4` on small machines, `x_{i,k} < a` on big
   machines, `main.tex:567-569`).
2. The **Configuration Multi-Choice ILP** (`main.tex:571-595`) with `d + 1` constraints, entry
   bound `Δ = p_max^4`, `p_max^4 + a` machine-type blocks, and total cardinality target `m`.
3. The padded executable solver `solveRawHMPartitionPad` for High-Multiplicity Multiway
   Partitioning, and `solveRawMultiwayPad` for natural-encoding Multiway Partitioning, together
   with complete correctness theorems (`solveRawHMPartitionPad_spec`, `solveRawMultiwayPad_spec`).

## Main definitions

* `Papers.arxiv_2501_04859.HMPartitionInstance`: high-multiplicity Multiway Partitioning
  instance `(p, mult, T)`.
* `Papers.arxiv_2501_04859.HMPartitionInstance.IsHMModIPRelax`: relaxed `mod-IP(a)` model
  (`main.tex:548-554`).
* `Papers.arxiv_2501_04859.rawBuildConfigMCILPPad`: builds the Configuration Multi-Choice ILP
  (`main.tex:571-595`) with `pad`-capped enumeration.
* `Papers.arxiv_2501_04859.decodeConfigSol`, `Papers.arxiv_2501_04859.rawLiftRelaxToModIP`:
  decodes a configuration ILP solution to a `mod-IP(a)` multiplicity matrix.
* `Papers.arxiv_2501_04859.solveRawHMPartitionPad`: padded solver for High-Multiplicity Multiway
  Partitioning.
* `Papers.arxiv_2501_04859.rawAssignFromMatrix`, `Papers.arxiv_2501_04859.solveRawMultiwayPad`:
  padded solver for natural-encoding Multiway Partitioning.

## Main results

* `Papers.arxiv_2501_04859.HMPartitionInstance.exists_pivot_relax`: multiplicity-level Lemma 9
  (`main.tex:517-544`).
* `Papers.arxiv_2501_04859.HMPartitionInstance.relax_to_modIP`: equivalence of the relaxation
  (`main.tex:555-562`).
* `Papers.arxiv_2501_04859.HMPartitionInstance.relax_bounded`: bounded-multiplicity reduction
  (`main.tex:567-569`).
* `Papers.arxiv_2501_04859.solveRawHMPartitionPad_spec`: exact correctness of
  `solveRawHMPartitionPad`.
* `Papers.arxiv_2501_04859.solveRawMultiwayPad_spec`: exact correctness of `solveRawMultiwayPad`.
-/

public section

namespace Papers.arxiv_2501_04859

/-- `List.getD` at an in-bounds index equals `List.getElem`. -/
private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- `dotNat` on `List.ofFn` vectors equals the `Finset.univ` sum of products. -/
theorem dotNat_ofFn {d : ℕ} (p row : Fin d → ℕ) :
    dotNat (List.ofFn p) (List.ofFn row) = ∑ k : Fin d, p k * row k := by
  have hgen : ∀ {n : ℕ} (a b : Fin n → ℕ),
      ((List.ofFn a).zipWith (· * ·) (List.ofFn b)).sum = ∑ k : Fin n, a k * b k := by
    intro n
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ]
      congr 1
      exact ih (fun k => a k.succ) (fun k => b k.succ)
  exact hgen p row

/-! ### 1. High-Multiplicity Multiway Partitioning and Relaxed `mod-IP(a)` (`main.tex:545-570`) -/

/-- A High-Multiplicity instance of Multiway Partitioning: `d` distinct positive job sizes
`p : Fin d → ℕ` with multiplicities `mult : Fin d → ℕ`, and `m` machines with target loads
`T : Fin m → ℕ`, satisfying `∑ k, mult k * p k = ∑ i, T i`. -/
@[ext]
structure HMPartitionInstance where
  /-- Number of distinct job sizes `d`. -/
  d : ℕ
  /-- Number of machines `m`. -/
  m : ℕ
  /-- Distinct positive job sizes `p_1, …, p_d`. -/
  p : Fin d → ℕ
  /-- Job multiplicities `n_1, …, n_d`. -/
  mult : Fin d → ℕ
  /-- Machine target loads `T_1, …, T_m`. -/
  T : Fin m → ℕ
  /-- At least one job size type. -/
  hd : 0 < d
  /-- At least one machine. -/
  hm : 0 < m
  /-- Every job size is positive. -/
  hp : ∀ k, 0 < p k
  /-- Job sizes are pairwise distinct. -/
  hinj : Function.Injective p
  /-- Total job size equals total target load. -/
  hsum : ∑ k : Fin d, mult k * p k = ∑ i : Fin m, T i

namespace HMPartitionInstance

variable (I : HMPartitionInstance)

/-- Maximum job size `p_max = max_k p_k`. -/
def pMax : ℕ :=
  Finset.univ.sup I.p

/-- Definitional characterization of `pMax`. -/
theorem pMax_eq : I.pMax = Finset.univ.sup I.p := by rfl

theorem le_pMax (k : Fin I.d) : I.p k ≤ I.pMax :=
  Finset.le_sup (f := I.p) (Finset.mem_univ k)

theorem pMax_pos : 0 < I.pMax :=
  Nat.lt_of_lt_of_le (I.hp ⟨0, I.hd⟩) (I.le_pMax ⟨0, I.hd⟩)

theorem d_le_pMax : I.d ≤ I.pMax := by
  have hsub : Finset.univ.image I.p ⊆ Finset.Icc 1 I.pMax := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨I.hp k, I.le_pMax k⟩
  calc I.d = (Finset.univ : Finset (Fin I.d)).card := by simp
    _ = (Finset.univ.image I.p).card := (Finset.card_image_of_injective _ I.hinj).symm
    _ ≤ (Finset.Icc 1 I.pMax).card := Finset.card_le_card hsub
    _ = I.pMax := by simp

/-- Feasibility of a multiplicity assignment matrix `x : Fin I.m → Fin I.d → ℕ`. -/
def IsFeasibleMatrix (x : Fin I.m → Fin I.d → ℕ) : Prop :=
  (∀ k : Fin I.d, ∑ i : Fin I.m, x i k = I.mult k) ∧
  (∀ i : Fin I.m, matLoad I.p x i = I.T i)

/-- Unfolding characterization of `IsFeasibleMatrix`. -/
theorem isFeasibleMatrix_iff (x : Fin I.m → Fin I.d → ℕ) :
    I.IsFeasibleMatrix x ↔
      (∀ k : Fin I.d, ∑ i : Fin I.m, x i k = I.mult k) ∧
      (∀ i : Fin I.m, matLoad I.p x i = I.T i) :=
  Iff.rfl

/-- **Relaxed `mod-IP(a)` model (`main.tex:548-554`)** in multiplicity form: small machines match
`T_i` exactly, big machines match `T_i (mod a)`, at most `mult[ka] - p_max^2 * |B|` pivot jobs are
placed on small machines, and total assigned jobs of each type `k` are at most `mult k`. -/
structure IsHMModIPRelax (ka : Fin I.d) (x : Fin I.m → Fin I.d → ℕ) : Prop where
  /-- Small machines match `T_i` exactly. -/
  small_eq : ∀ i : Fin I.m, I.T i < I.pMax ^ 4 → matLoad I.p x i = I.T i
  /-- Big machines match `T_i (mod p ka)`. -/
  big_modEq : ∀ i : Fin I.m, I.pMax ^ 4 ≤ I.T i → matLoad I.p x i ≡ I.T i [MOD I.p ka]
  /-- Small machines use at most `mult ka - pMax^2 * |B|` pivot jobs. -/
  small_pivot_le :
    (∑ i : Fin I.m with I.T i < I.pMax ^ 4, x i ka) +
      I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤ I.mult ka
  /-- Every job type is assigned at most `mult k` times. -/
  col_le : ∀ k : Fin I.d, ∑ i : Fin I.m, x i k ≤ I.mult k

/-- **Multiplicity-level Pivot Existence (`main.tex:517-544`)**: every feasible high-multiplicity
Multiway Partitioning solution `x` satisfies `I.IsHMModIPRelax ka x` for some pivot `ka`. -/
theorem exists_pivot_relax {x : Fin I.m → Fin I.d → ℕ} (hx : I.IsFeasibleMatrix x) :
    ∃ ka : Fin I.d, I.IsHMModIPRelax ka x := by
  let B : Finset (Fin I.m) := Finset.univ.filter fun i => I.pMax ^ 4 ≤ I.T i
  have hbig_jobs : ∀ i ∈ B, I.pMax ^ 3 ≤ ∑ k : Fin I.d, x i k := by
    intro i hiB
    have hTi : I.pMax ^ 4 ≤ I.T i := (Finset.mem_filter.mp hiB).2
    have hload : I.T i ≤ I.pMax * ∑ k : Fin I.d, x i k := by
      rw [← hx.2 i, matLoad_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right (x i k) (I.le_pMax k)
    have hmul : I.pMax * I.pMax ^ 3 ≤ I.pMax * ∑ k : Fin I.d, x i k := by
      calc I.pMax * I.pMax ^ 3 = I.pMax ^ 4 := by ring
        _ ≤ I.T i := hTi
        _ ≤ I.pMax * ∑ k : Fin I.d, x i k := hload
    exact Nat.le_of_mul_le_mul_left hmul I.pMax_pos
  have htot : I.d * (I.pMax ^ 2 * B.card) ≤ ∑ k : Fin I.d, ∑ i ∈ B, x i k := by
    rw [Finset.sum_comm]
    calc I.d * (I.pMax ^ 2 * B.card)
        ≤ I.pMax * (I.pMax ^ 2 * B.card) := Nat.mul_le_mul_right _ I.d_le_pMax
      _ = B.card * I.pMax ^ 3 := by ring
      _ = ∑ _i ∈ B, I.pMax ^ 3 := by simp
      _ ≤ ∑ i ∈ B, ∑ k : Fin I.d, x i k := Finset.sum_le_sum hbig_jobs
  have hd_ne : (Finset.univ : Finset (Fin I.d)).Nonempty := ⟨⟨0, I.hd⟩, Finset.mem_univ _⟩
  have hex : ∃ ka : Fin I.d, I.pMax ^ 2 * B.card ≤ ∑ i ∈ B, x i ka := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k : Fin I.d, ∑ i ∈ B, x i k < ∑ _k : Fin I.d, (I.pMax ^ 2 * B.card) :=
      Finset.sum_lt_sum_of_nonempty hd_ne fun k _ => hall k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  obtain ⟨ka, hka⟩ := hex
  refine ⟨ka, fun i _ => hx.2 i, fun i _ => by rw [hx.2 i], ?_, fun k => (hx.1 k).le⟩
  have hsplit :
      (∑ i : Fin I.m with I.T i < I.pMax ^ 4, x i ka) + (∑ i ∈ B, x i ka) = I.mult ka := by
    rw [← hx.1 ka]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin I.m => I.T i < I.pMax ^ 4) B := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.univ.filter fun i : Fin I.m => I.T i < I.pMax ^ 4) ∪ B = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, B]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  dsimp only [B] at hka hsplit
  omega

/-- **Equivalence of relaxed `mod-IP(a)` with `IsModIPMatrix` (`main.tex:555-562`)**:
1. If all machines are small (`B = ∅`), `x` itself already has `∑_i x i k = mult k` and satisfies
   `IsModIPMatrix`.
2. If some machine `i₀` is big (`I.T i₀ ≥ I.pMax ^ 4`), adding the unassigned remainder
   `rem k = mult k - ∑_i x i k` to machine `i₀` yields `x'` with `∑_i x' i k = mult k` and
   `IsModIPMatrix I.p I.pMax I.T ka x'`. -/
theorem relax_to_modIP {ka : Fin I.d} {x : Fin I.m → Fin I.d → ℕ}
    (hx : I.IsHMModIPRelax ka x) :
    ((∀ i : Fin I.m, I.T i < I.pMax ^ 4) →
      (∀ k : Fin I.d, ∑ i : Fin I.m, x i k = I.mult k) ∧
        IsModIPMatrix I.p I.pMax I.T ka x) ∧
    (∀ (i₀ : Fin I.m), I.pMax ^ 4 ≤ I.T i₀ →
      let x' : Fin I.m → Fin I.d → ℕ := fun i k =>
        x i k + if i = i₀ then I.mult k - ∑ i' : Fin I.m, x i' k else 0
      (∀ k : Fin I.d, ∑ i : Fin I.m, x' i k = I.mult k) ∧
        IsModIPMatrix I.p I.pMax I.T ka x') := by
  have hsum_x_le : ∀ k : Fin I.d, I.p k * (∑ i : Fin I.m, x i k) ≤ I.p k * I.mult k := fun k =>
    Nat.mul_le_mul_left _ (hx.col_le k)
  constructor
  · intro hnoBig
    have hload_tot : ∑ k : Fin I.d, I.p k * (∑ i : Fin I.m, x i k) =
        ∑ k : Fin I.d, I.p k * I.mult k := by
      have h1 : ∑ k : Fin I.d, I.p k * (∑ i : Fin I.m, x i k) = ∑ i : Fin I.m, matLoad I.p x i := by
        simp_rw [matLoad_eq, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h1]
      calc ∑ i : Fin I.m, matLoad I.p x i
          = ∑ i : Fin I.m, I.T i := Finset.sum_congr rfl fun i _ => hx.small_eq i (hnoBig i)
        _ = ∑ k : Fin I.d, I.mult k * I.p k := I.hsum.symm
        _ = ∑ k : Fin I.d, I.p k * I.mult k := Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hcol_eq : ∀ k : Fin I.d, ∑ i : Fin I.m, x i k = I.mult k := by
      intro k
      have hmul : I.p k * (∑ i : Fin I.m, x i k) = I.p k * I.mult k := by
        by_contra hne
        have hlt : I.p k * (∑ i : Fin I.m, x i k) < I.p k * I.mult k :=
          lt_of_le_of_ne (hsum_x_le k) hne
        have hsum_lt : ∑ k' : Fin I.d, I.p k' * (∑ i : Fin I.m, x i k') <
            ∑ k' : Fin I.d, I.p k' * I.mult k' :=
          Finset.sum_lt_sum (fun k' _ => hsum_x_le k') ⟨k, Finset.mem_univ k, hlt⟩
        omega
      exact Nat.eq_of_mul_eq_mul_left (I.hp k) hmul
    refine ⟨hcol_eq, ?_, hx.small_eq, hx.big_modEq, ?_⟩
    · rw [hload_tot]
      calc ∑ k : Fin I.d, I.p k * I.mult k
          = ∑ k : Fin I.d, I.mult k * I.p k := Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = ∑ i : Fin I.m, I.T i := I.hsum
    · have hempty : (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; exact hnoBig i
      rw [hempty]; simp
  · intro i₀ hi₀ x'
    have hcol_eq : ∀ k : Fin I.d, ∑ i : Fin I.m, x' i k = I.mult k := by
      intro k
      dsimp only [x']
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hle := hx.col_le k
      omega
    have hrem_load_mod :
        (∑ k : Fin I.d, I.p k * (I.mult k - ∑ i : Fin I.m, x i k)) ≡ 0 [MOD I.p ka] := by
      have htot_eq :
          (∑ i : Fin I.m, matLoad I.p x i) +
              (∑ k : Fin I.d, I.p k * (I.mult k - ∑ i : Fin I.m, x i k)) =
            ∑ i : Fin I.m, I.T i := by
        have h1 :
            ∑ i : Fin I.m, matLoad I.p x i = ∑ k : Fin I.d, I.p k * (∑ i : Fin I.m, x i k) := by
          simp_rw [matLoad_eq, Finset.mul_sum]; exact Finset.sum_comm
        rw [h1, ← Finset.sum_add_distrib]
        calc ∑ k : Fin I.d,
                (I.p k * (∑ i : Fin I.m, x i k) + I.p k * (I.mult k - ∑ i : Fin I.m, x i k))
            = ∑ k : Fin I.d, I.p k * I.mult k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Nat.mul_add, Nat.add_sub_of_le (hx.col_le k)]
          _ = ∑ k : Fin I.d, I.mult k * I.p k := Finset.sum_congr rfl fun k _ => mul_comm _ _
          _ = ∑ i : Fin I.m, I.T i := I.hsum
      have hsum_mod : (∑ i : Fin I.m, matLoad I.p x i) ≡ (∑ i : Fin I.m, I.T i) [MOD I.p ka] := by
        have hgen : ∀ (s : Finset (Fin I.m)),
            (∑ i ∈ s, matLoad I.p x i) ≡ (∑ i ∈ s, I.T i) [MOD I.p ka] := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [Nat.ModEq]
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            have ha_mod : matLoad I.p x a ≡ I.T a [MOD I.p ka] := by
              by_cases hTa : I.T a < I.pMax ^ 4
              · rw [hx.small_eq a hTa]
              · exact hx.big_modEq a (Nat.le_of_not_lt hTa)
            exact ha_mod.add ih
        exact hgen Finset.univ
      have h1 : (∑ i : Fin I.m, matLoad I.p x i) +
            (∑ k : Fin I.d, I.p k * (I.mult k - ∑ i : Fin I.m, x i k)) ≡
          (∑ i : Fin I.m, matLoad I.p x i) + 0 [MOD I.p ka] := by
        rw [htot_eq, add_zero]
        exact hsum_mod.symm
      exact Nat.ModEq.add_left_cancel' _ h1
    refine ⟨hcol_eq, ?_, ?_, ?_, ?_⟩
    · calc ∑ k : Fin I.d, I.p k * (∑ i : Fin I.m, x' i k)
          = ∑ k : Fin I.d, I.p k * I.mult k := Finset.sum_congr rfl fun k _ => by rw [hcol_eq k]
        _ = ∑ k : Fin I.d, I.mult k * I.p k := Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = ∑ i : Fin I.m, I.T i := I.hsum
    · intro i hi
      have hne : i ≠ i₀ := fun heq => by subst heq; omega
      have hload : matLoad I.p x' i = matLoad I.p x i := by
        rw [matLoad_eq, matLoad_eq]
        refine Finset.sum_congr rfl fun k _ => by simp [x', hne]
      rw [hload]
      exact hx.small_eq i hi
    · intro i hi
      by_cases heq : i = i₀
      · subst heq
        have hload : matLoad I.p x' i =
            matLoad I.p x i + ∑ k : Fin I.d, I.p k * (I.mult k - ∑ i' : Fin I.m, x i' k) := by
          rw [matLoad_eq, matLoad_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp [x', Nat.mul_add]
        rw [hload]
        have hadd := (hx.big_modEq i hi).add hrem_load_mod
        simpa using hadd
      · have hload : matLoad I.p x' i = matLoad I.p x i := by
          rw [matLoad_eq, matLoad_eq]
          refine Finset.sum_congr rfl fun k _ => by simp [x', heq]
        rw [hload]
        exact hx.big_modEq i hi
    · have hsmall_eq :
          ∑ i : Fin I.m with I.T i < I.pMax ^ 4, x' i ka =
            ∑ i : Fin I.m with I.T i < I.pMax ^ 4, x i ka := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hTi := (Finset.mem_filter.mp hi).2
        have hne : i ≠ i₀ := fun h => by subst h; omega
        simp [x', hne]
      have hsplit :
          (∑ i : Fin I.m with I.T i < I.pMax ^ 4, x' i ka) +
            (∑ i : Fin I.m with I.pMax ^ 4 ≤ I.T i, x' i ka) = I.mult ka := by
        rw [← hcol_eq ka]
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin I.m => I.T i < I.pMax ^ 4)
            (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion : (Finset.univ.filter fun i : Fin I.m => I.T i < I.pMax ^ 4) ∪
            (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.sum_union hdisj, hunion]
      have hsp := hx.small_pivot_le
      omega

/-- **Bounded-configuration reduction (`main.tex:567-569`)**: reducing every big machine's row
modulo `a = I.p ka` preserves `IsHMModIPRelax` and guarantees `x' i k < I.pMax ^ 4` on small
machines and `x' i k < I.p ka` on big machines. -/
theorem relax_bounded {ka : Fin I.d} {x : Fin I.m → Fin I.d → ℕ}
    (hx : I.IsHMModIPRelax ka x) :
    let x' : Fin I.m → Fin I.d → ℕ := fun i k =>
      if I.T i < I.pMax ^ 4 then x i k else x i k % I.p ka
    I.IsHMModIPRelax ka x' ∧
    (∀ i : Fin I.m, I.T i < I.pMax ^ 4 → ∀ k : Fin I.d, x' i k < I.pMax ^ 4) ∧
    (∀ i : Fin I.m, I.pMax ^ 4 ≤ I.T i → ∀ k : Fin I.d, x' i k < I.p ka) := by
  intro x'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have hload : matLoad I.p x' i = matLoad I.p x i := by
      rw [matLoad_eq, matLoad_eq]
      exact Finset.sum_congr rfl fun k _ => by simp [x', hi]
    rw [hload]; exact hx.small_eq i hi
  · intro i hi
    have hmod : matLoad I.p x' i ≡ matLoad I.p x i [MOD I.p ka] := by
      rw [matLoad_eq, matLoad_eq]
      have hgen : ∀ (s : Finset (Fin I.d)),
          (∑ k ∈ s, I.p k * x' i k) ≡ (∑ k ∈ s, I.p k * x i k) [MOD I.p ka] := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [Nat.ModEq]
        | cons k s hk ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          have hk_mod : I.p k * x' i k ≡ I.p k * x i k [MOD I.p ka] := by
            simp only [x', Nat.not_lt.mpr hi, ↓reduceIte]
            exact Nat.ModEq.mul_left (I.p k) (Nat.mod_modEq (x i k) (I.p ka))
          exact hk_mod.add ih
      exact hgen Finset.univ
    exact hmod.trans (hx.big_modEq i hi)
  · have hsm : ∑ i : Fin I.m with I.T i < I.pMax ^ 4, x' i ka =
        ∑ i : Fin I.m with I.T i < I.pMax ^ 4, x i ka :=
      Finset.sum_congr rfl fun i hi => by simp [x', (Finset.mem_filter.mp hi).2]
    rw [hsm]; exact hx.small_pivot_le
  · intro k
    calc ∑ i : Fin I.m, x' i k
        ≤ ∑ i : Fin I.m, x i k := Finset.sum_le_sum fun i _ => by
          dsimp only [x']; split_ifs
          · exact le_rfl
          · exact Nat.mod_le _ _
      _ ≤ I.mult k := hx.col_le k
  · intro i hi k
    simp only [x', hi, ↓reduceIte]
    have hle : x i k ≤ matLoad I.p x i := by
      rw [matLoad_eq]
      calc x i k = 1 * x i k := (one_mul _).symm
        _ ≤ I.p k * x i k := Nat.mul_le_mul_right _ (I.hp k)
        _ ≤ ∑ k' : Fin I.d, I.p k' * x i k' :=
          Finset.single_le_sum (f := fun k' => I.p k' * x i k') (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ k)
    rw [hx.small_eq i hi] at hle
    exact Nat.lt_of_le_of_lt hle hi
  · intro i hi k
    simp only [x', Nat.not_lt.mpr hi, ↓reduceIte]
    exact Nat.mod_lt _ (I.hp ka)

end HMPartitionInstance

/-! ### 2. Executable Configuration Multi-Choice ILP (`main.tex:571-595`) -/

/-- Machine type index of target load `t`: `t` for small machines (`t < thresh`), and
`thresh + t % a` for big machines (`t ≥ thresh`). -/
@[expose]
def machineTypeOf (thresh a t : ℕ) : ℕ :=
  if t < thresh then t else thresh + t % a

/-- Small configurations `C ∈ {0, …, thresh - 1}^d` with `dotNat ps C < thresh`, enumerated up to
`min pad (thresh ^ d)`. -/
@[expose]
def rawSmallConfigsPad (ps : List ℕ) (thresh pad : ℕ) : List (List ℕ) :=
  let d := ps.length
  ((List.range (min pad (thresh ^ d))).map fun code => decodeDigitsIter d thresh code).filter
    fun cfg => decide (dotNat ps cfg < thresh)

/-- Big configurations `C ∈ {0, …, a - 1}^d`, enumerated up to `min pad (a ^ d)`. -/
@[expose]
def rawBigConfigsPad (d a pad : ℕ) : List (List ℕ) :=
  (List.range (min pad (a ^ d))).map fun code => decodeDigitsIter d a code

/-- Build the **Configuration Multi-Choice ILP** (`main.tex:571-595`) as a `RawMCILP` for pivot
index `ka` (`a = ps[ka]`), returning `none` if the pivot capacity `mults[ka] - pMax^2 * |B|` is
negative. -/
@[expose]
def rawBuildConfigMCILPPad (ps mults Ts : List ℕ) (pMax ka pad : ℕ) : Option RawMCILP :=
  let d := ps.length
  let a := ps.getD ka 1
  let thresh := pMax ^ 4
  let numBig := (Ts.filter fun t => decide (thresh ≤ t)).length
  if mults.getD ka 0 < pMax ^ 2 * numBig then
    none
  else
    let pivCap := mults.getD ka 0 - pMax ^ 2 * numBig
    let smallCfgs := rawSmallConfigsPad ps thresh pad
    let bigCfgs := rawBigConfigsPad d a pad
    let smallCols := smallCfgs.map fun cfg => cfg.map Int.ofNat ++ [(cfg.getD ka 0 : ℤ)]
    let bigCols := bigCfgs.map fun cfg => cfg.map Int.ofNat ++ [(0 : ℤ)]
    let cols := smallCols ++ bigCols
    let smallParts := smallCfgs.map fun cfg => dotNat ps cfg
    let bigParts := bigCfgs.map fun cfg => thresh + dotNat ps cfg % a
    let parts := smallParts ++ bigParts
    let b := mults.map Int.ofNat ++ [(pivCap : ℤ)]
    let c := List.replicate cols.length (0 : ℤ)
    let smallTargets := (List.range (min pad thresh)).map fun τ =>
      (Ts.filter fun t => t == τ).length
    let bigTargets := (List.range (min pad a)).map fun r =>
      (Ts.filter fun t => decide (thresh ≤ t) && (t % a == r)).length
    let targets := smallTargets ++ bigTargets
    some ((d + 1, thresh), (b, cols), (c, parts, targets))

/-- Decode a configuration ILP solution vector `y : List ℕ` into an `m × d` multiplicity matrix
satisfying `IsHMModIPRelax`. -/
@[expose]
def decodeConfigSol (ps Ts : List ℕ) (pMax ka pad : ℕ) (y : List ℕ) : List (List ℕ) :=
  let d := ps.length
  let a := ps.getD ka 1
  let thresh := pMax ^ 4
  let m := Ts.length
  let smallCfgs := rawSmallConfigsPad ps thresh pad
  let bigCfgs := rawBigConfigsPad d a pad
  let allCfgs := smallCfgs ++ bigCfgs
  let parts := (smallCfgs.map fun cfg => dotNat ps cfg) ++
    (bigCfgs.map fun cfg => thresh + dotNat ps cfg % a)
  (List.range m).map fun i =>
    let τ := machineTypeOf thresh a (Ts.getD i 0)
    let rank := ((Ts.take i).filter fun t => machineTypeOf thresh a t == τ).length
    let cfgsτ := ((List.range allCfgs.length).filter fun v =>
        parts.getD v (thresh + a) == τ).flatMap fun v =>
      List.replicate (min m (y.getD v 0)) (allCfgs.getD v (List.replicate d 0))
    cfgsτ.getD rank (List.replicate d 0)

/-- Lift a relaxed `mod-IP(a)` multiplicity matrix `x` to a full `mod-IP(a)` matrix by placing
all unassigned jobs onto the first big machine (if any exists; `main.tex:557-562`). -/
@[expose]
def rawLiftRelaxToModIP (mults Ts : List ℕ) (pMax : ℕ) (x : List (List ℕ)) : List (List ℕ) :=
  let d := mults.length
  let thresh := pMax ^ 4
  let rems := (List.range d).map fun k =>
    mults.getD k 0 - (x.map fun row => row.getD k 0).sum
  match (List.range Ts.length).find? fun i => decide (thresh ≤ Ts.getD i 0) with
  | none => x
  | some i₀ =>
    (List.range Ts.length).map fun i =>
      let row := x.getD i (List.replicate d 0)
      if i == i₀ then (List.range d).map fun k => row.getD k 0 + rems.getD k 0
      else row

/-- Solve High-Multiplicity Multiway Partitioning for a single guessed pivot index `ka`
(`main.tex:545-595`, `628-635`). -/
@[expose]
def solveRawHMPartitionPivotPad (ps mults Ts : List ℕ) (pMax ka pad : ℕ) : Option (List (List ℕ)) :=
  match rawBuildConfigMCILPPad ps mults Ts pMax ka pad with
  | none => none
  | some rawILP =>
    match solveRawMCILPLePad rawILP pad with
    | none => none
    | some y =>
      let xRelax := decodeConfigSol ps Ts pMax ka pad y
      let xModIP := rawLiftRelaxToModIP mults Ts pMax xRelax
      some (rawModIPMatrixToPartition ps Ts pMax ka xModIP)

/-- **Padded High-Multiplicity Multiway Partitioning Solver (`main.tex:545-595`, `628-635`)**:
tries every pivot index `ka < ps.length` and returns the first feasible multiplicity matrix. -/
@[expose]
def solveRawHMPartitionPad (ps mults Ts : List ℕ) (pad : ℕ) : Option (List (List ℕ)) :=
  if ps.isEmpty || Ts.isEmpty || (dotNat ps mults != Ts.sum) then
    none
  else
    let pMax := ps.foldl max 0
    if pMax == 0 then none
    else
      (List.range ps.length).foldl
        (fun acc ka =>
          match acc with
          | some mat => some mat
          | none => solveRawHMPartitionPivotPad ps mults Ts pMax ka pad)
        none

/-! ### 3. Bridge Between `rawModIPMatrixToPartition` and `finModIPToPartitionMatrix` -/

private theorem rawPhase1Matrix_eq_fin {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (x : Fin m → Fin d → ℕ) :
    rawPhase1Matrix (List.ofFn p) (List.ofFn T) pMax ka.val
        (List.ofFn fun i => List.ofFn fun k => x i k) =
      List.ofFn fun i => List.ofFn fun k => finPhase1 p pMax T ka x i k := by
  rw [rawPhase1Matrix_eq_map]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < m := by simpa using hi2
  simp only [List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [list_getD_eq_getElem (List.ofFn T) (by simp [hi]) 0,
    list_getD_eq_getElem (List.ofFn fun i => List.ofFn fun k => x i k) (by simp [hi]) []]
  simp only [List.getElem_ofFn]
  by_cases hTi : T ⟨i, hi⟩ < pMax ^ 4
  · simp only [hTi, ↓reduceIte]
    refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    simp [finPhase1_of_lt _ _ _ _ _ hTi]
  · simp only [hTi, ↓reduceIte]
    refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    have hk : k < d := by simpa using hk2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      finPhase1_of_ge _ _ _ _ _ hTi]
    rw [list_getD_eq_getElem (List.ofFn p) (by simp [ka.isLt]) 1,
      list_getD_eq_getElem (List.ofFn fun k => x ⟨i, hi⟩ k) (by simp [hk]) 0]
    simp only [List.getElem_ofFn]
    by_cases hka : k = ka.val
    · simp [hka]
    · have hfne : (⟨k, hk⟩ : Fin d) ≠ ka := fun h => hka (congrArg Fin.val h)
      simp [hka, hfne]

private theorem rawPhase1Bundles_eq_fin {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (x : Fin m → Fin d → ℕ) :
    rawPhase1Bundles (List.ofFn p) (List.ofFn T) pMax ka.val
        (List.ofFn fun i => List.ofFn fun k => x i k) =
      List.ofFn (finPhase1Bundles p pMax T ka x) := by
  rw [rawPhase1Bundles_eq_map]
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  have hk : k < d := by simpa using hk2
  simp only [List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [list_getD_eq_getElem (List.ofFn p) (by simp [ka.isLt]) 1]
  simp only [List.getElem_ofFn]
  by_cases hka : k = ka.val
  · have hfeq : (⟨k, hk⟩ : Fin d) = ka := Fin.ext hka
    rw [hfeq, finPhase1Bundles_self]; simp [hka]
  · have hfne : (⟨k, hk⟩ : Fin d) ≠ ka := fun h => hka (congrArg Fin.val h)
    rw [finPhase1Bundles_ne _ _ _ _ _ hfne]
    simp only [beq_eq_false_iff_ne.mpr hka, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_filter]
    have hmap :
        ((List.range m).map fun i =>
          if (List.ofFn T).getD i 0 < pMax ^ 4 then 0
          else ((List.ofFn fun i => List.ofFn fun k => x i k).getD i []).getD k 0 / p ka) =
        List.ofFn fun i : Fin m => if pMax ^ 4 ≤ T i then x i ⟨k, hk⟩ / p ka else 0 := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi : i < m := by simpa using hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [list_getD_eq_getElem (List.ofFn T) (by simp [hi]) 0,
        list_getD_eq_getElem (List.ofFn fun i => List.ofFn fun k => x i k) (by simp [hi]) []]
      simp only [List.getElem_ofFn]
      rw [list_getD_eq_getElem (List.ofFn fun k => x ⟨i, hi⟩ k) (by simp [hk]) 0]
      simp only [List.getElem_ofFn]
      by_cases hTi : T ⟨i, hi⟩ < pMax ^ 4
      · simp [hTi, Nat.not_le.mpr hTi]
      · simp [hTi, Nat.le_of_not_lt hTi]
    rw [hmap, List.sum_ofFn]

private theorem rawPhase2OneType_eq_fin {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (a : ℕ) (k : Fin d) (qty : ℕ) (y : Fin m → Fin d → ℕ) :
    rawPhase2OneType (List.ofFn p) (List.ofFn T) pMax a k.val qty
        (List.ofFn fun i => List.ofFn fun k' => y i k') =
      List.ofFn fun i => List.ofFn fun k' => (finPhase2Pass p pMax T a k m (qty, y)).2 i k' := by
  let psL := List.ofFn p
  let TsL := List.ofFn T
  let matL := List.ofFn fun i => List.ofFn fun k' => y i k'
  let stepRaw := fun (st : ℕ × List (List ℕ)) (i : ℕ) =>
    let row := matL.getD i []
    let Ti := TsL.getD i 0
    if Ti < pMax ^ 4 then (st.1, st.2 ++ [row])
    else
      let load := dotNat psL row
      let take := min st.1 ((Ti - load) / (a * psL.getD k.val 1))
      (st.1 - take, st.2 ++ [listAddAt row k.val (a * take)])
  have hinv : ∀ r ≤ m,
      let stRaw := (List.range r).foldl stepRaw (qty, [])
      let stFin := finPhase2Pass p pMax T a k r (qty, y)
      stRaw.1 = stFin.1 ∧
      stRaw.2.length = r ∧
      (∀ (i : Fin m), i.val < r →
        stRaw.2.getD i.val [] = List.ofFn fun k' => stFin.2 i k') ∧
      (∀ (i : Fin m), r ≤ i.val → ∀ k', stFin.2 i k' = y i k') := by
    intro r hr
    induction r with
    | zero => exact ⟨rfl, rfl, fun i hi => by omega, fun _ _ _ => rfl⟩
    | succ r ih =>
      have hr_lt : r < m := Nat.lt_of_succ_le hr
      obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.le_of_lt hr_lt)
      set stR := (List.range r).foldl stepRaw (qty, [])
      set stF := finPhase2Pass p pMax T a k r (qty, y)
      let i₀ : Fin m := ⟨r, hr_lt⟩
      have hfold : (List.range (r + 1)).foldl stepRaw (qty, []) = stepRaw stR r := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfin : finPhase2Pass p pMax T a k (r + 1) (qty, y) =
          if T i₀ < pMax ^ 4 then stF
          else
            let load := matLoad p stF.2 i₀
            let take := min stF.1 ((T i₀ - load) / (a * p k))
            (stF.1 - take, fun i' k' =>
              if i' = i₀ ∧ k' = k then stF.2 i' k' + a * take else stF.2 i' k') :=
        finPhase2Pass_succ_of_lt p pMax T a k hr_lt (qty, y)
      have hrow_i₀ : matL.getD r [] = List.ofFn fun k' => stF.2 i₀ k' := by
        rw [list_getD_eq_getElem matL (by simp [matL, hr_lt]) []]
        simp only [matL, List.getElem_ofFn]
        refine List.ext_getElem (by simp) fun k' hk1 hk2 => ?_
        have hk' : k' < d := by simpa using hk2
        simp [h4 i₀ le_rfl ⟨k', hk'⟩, i₀]
      have hTi₀ : TsL.getD r 0 = T i₀ := by
        rw [list_getD_eq_getElem TsL (by simp [TsL, hr_lt]) 0]; simp [TsL, i₀]
      have hpk : psL.getD k.val 1 = p k := by
        rw [list_getD_eq_getElem psL (by simp [psL, k.isLt]) 1]; simp [psL]
      rw [hfold, hfin]
      dsimp only [stepRaw]
      rw [hrow_i₀, hTi₀, hpk, h1]
      by_cases hTi : T i₀ < pMax ^ 4
      · simp only [hTi, ↓reduceIte]
        refine ⟨trivial, by simp [h2], fun i hilt => ?_, fun i hge k' => h4 i (by omega) k'⟩
        rw [list_getD_eq_getElem _ (by simp [h2]; omega) []]
        by_cases hir : i.val < r
        · rw [List.getElem_append_left (by omega)]
          have hg := h3 i hir
          rw [list_getD_eq_getElem _ (by omega) []] at hg
          exact hg
        · have heq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst heq
          rw [List.getElem_append_right (by omega)]
          simp [h2, i₀]
      · simp only [hTi, ↓reduceIte]
        have hdot : dotNat psL (List.ofFn fun k' => stF.2 i₀ k') = matLoad p stF.2 i₀ := by
          rw [matLoad_eq]; exact dotNat_ofFn p (stF.2 i₀)
        rw [hdot]
        set take := min stF.1 ((T i₀ - matLoad p stF.2 i₀) / (a * p k))
        refine ⟨rfl, by simp [h2], fun i hilt => ?_, fun i hge k' => ?_⟩
        · rw [list_getD_eq_getElem _ (by simp [h2]; omega) []]
          by_cases hir : i.val < r
          · rw [List.getElem_append_left (by omega)]
            have hne : i ≠ i₀ := fun h => by subst h; dsimp [i₀] at hir; omega
            have hg := h3 i hir
            rw [list_getD_eq_getElem _ (by omega) []] at hg
            rw [hg]
            refine List.ext_getElem (by simp) fun k' hk1 hk2 => by simp [hne]
          · have heq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
            subst heq
            rw [List.getElem_append_right (by omega)]
            simp only [h2, i₀, Nat.sub_self, List.getElem_cons_zero]
            refine List.ext_getElem (by simp [listAddAt_length]) fun k' hk1 hk2 => ?_
            have hk' : k' < d := by simpa using hk2
            rw [listAddAt_getElem]
            simp only [List.getElem_ofFn, true_and]
            by_cases hkk : k.val = k'
            · have hfeq : (⟨k', hk'⟩ : Fin d) = k := Fin.ext hkk.symm
              rw [list_getD_eq_getElem (List.ofFn fun k' => stF.2 i₀ k') (by simp [k.isLt]) 0]
              simp [hkk, hfeq, i₀]
            · have hfne : (⟨k', hk'⟩ : Fin d) ≠ k := fun h => hkk (congrArg Fin.val h).symm
              simp [hkk, hfne]
        · have hne : i ≠ i₀ := fun h => by subst h; dsimp [i₀] at hge; omega
          simp [hne, h4 i (by omega) k']
  obtain ⟨_, hlen, hget, _⟩ := hinv m le_rfl
  rw [rawPhase2OneType_eq_foldl]
  have hlen' : ((List.range (List.ofFn T).length).foldl stepRaw (qty, [])).2.length = m := by
    simpa [List.length_ofFn] using hlen
  refine List.ext_getElem (by simpa [stepRaw, psL, TsL, matL] using hlen') fun i hi1 hi2 => ?_
  have hi : i < m := by simpa using hi2
  have hg := hget ⟨i, hi⟩ hi
  rw [list_getD_eq_getElem _ (by omega) []] at hg
  simpa [stepRaw, psL, TsL, matL] using hg

private theorem rawPhase2Matrix_eq_fin {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (y : Fin m → Fin d → ℕ) (Q : Fin d → ℕ) :
    rawPhase2Matrix (List.ofFn p) (List.ofFn T) pMax ka.val
        (List.ofFn fun i => List.ofFn fun k => y i k) (List.ofFn Q) =
      List.ofFn fun i => List.ofFn fun k => finPhase2Loop p pMax T ka Q d y i k := by
  let psL := List.ofFn p
  let TsL := List.ofFn T
  let QL := List.ofFn Q
  have ha_get : psL.getD ka.val 1 = p ka := by
    rw [list_getD_eq_getElem psL (by simp [psL, ka.isLt]) 1]; simp [psL]
  have hgen : ∀ r ≤ d,
      (List.range r).foldl
        (fun cur k => if k == ka.val then cur
          else rawPhase2OneType psL TsL pMax (psL.getD ka.val 1) k (QL.getD k 0) cur)
        (List.ofFn fun i => List.ofFn fun k => y i k) =
      List.ofFn fun i => List.ofFn fun k => finPhase2Loop p pMax T ka Q r y i k := by
    intro r hr
    induction r with
    | zero => simp [finPhase2Loop_zero]
    | succ r ih =>
      have hr_lt : r < d := Nat.lt_of_succ_le hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_lt hr_lt)]
      let k₀ : Fin d := ⟨r, hr_lt⟩
      have hfin : finPhase2Loop p pMax T ka Q (r + 1) y =
          if k₀ = ka then finPhase2Loop p pMax T ka Q r y
          else (finPhase2Pass p pMax T (p ka) k₀ m (Q k₀, finPhase2Loop p pMax T ka Q r y)).2 :=
        finPhase2Loop_succ_of_lt p pMax T ka Q hr_lt y
      rw [hfin, ha_get]
      by_cases hka : r = ka.val
      · have hfeq : k₀ = ka := Fin.ext hka
        simp [hka, hfeq]
      · have hfne : k₀ ≠ ka := fun h => hka (congrArg Fin.val h)
        have hQk : QL.getD r 0 = Q k₀ := by
          rw [list_getD_eq_getElem QL (by simp [QL, hr_lt]) 0]; simp [QL, k₀]
        simp only [beq_eq_false_iff_ne.mpr hka, Bool.false_eq_true, ↓reduceIte, hfne, hQk]
        exact rawPhase2OneType_eq_fin p pMax T (p ka) k₀ (Q k₀) (finPhase2Loop p pMax T ka Q r y)
  rw [rawPhase2Matrix_eq_foldl]
  simpa [psL, TsL, QL] using hgen d le_rfl

private theorem rawPhase3Matrix_eq_fin {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (y : Fin m → Fin d → ℕ) :
    rawPhase3Matrix (List.ofFn p) (List.ofFn T) pMax ka.val
        (List.ofFn fun i => List.ofFn fun k => y i k) =
      List.ofFn fun i => List.ofFn fun k => finPhase3 p pMax T ka y i k := by
  rw [rawPhase3Matrix_eq_map]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < m := by simpa using hi2
  simp only [List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [list_getD_eq_getElem (List.ofFn p) (by simp [ka.isLt]) 1,
    list_getD_eq_getElem (List.ofFn T) (by simp [hi]) 0,
    list_getD_eq_getElem (List.ofFn fun i => List.ofFn fun k => y i k) (by simp [hi]) []]
  simp only [List.getElem_ofFn]
  by_cases hTi : T ⟨i, hi⟩ < pMax ^ 4
  · simp only [hTi, ↓reduceIte]
    refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp [finPhase3_of_lt _ _ _ _ _ hTi]
  · simp only [hTi, ↓reduceIte]
    have hdot : dotNat (List.ofFn p) (List.ofFn fun k => y ⟨i, hi⟩ k) = matLoad p y ⟨i, hi⟩ := by
      rw [matLoad_eq]; exact dotNat_ofFn p (y ⟨i, hi⟩)
    rw [hdot]
    refine List.ext_getElem (by simp [listSetAt_length]) fun k hk1 hk2 => ?_
    have hk : k < d := by simpa using hk2
    rw [listSetAt_getElem]
    simp only [List.getElem_ofFn, finPhase3_of_ge _ _ _ _ _ hTi]
    by_cases hka : ka.val = k
    · have hfeq : (⟨k, hk⟩ : Fin d) = ka := Fin.ext hka.symm
      simp [hka, hfeq]
    · have hfne : (⟨k, hk⟩ : Fin d) ≠ ka := fun h => hka (congrArg Fin.val h).symm
      simp [hka, hfne]

/-- Exact agreement between executable `rawModIPMatrixToPartition` and the verified `Fin`-indexed
`finModIPToPartitionMatrix`. -/
theorem rawModIPMatrixToPartition_eq_fin {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (x : Fin m → Fin d → ℕ) :
    rawModIPMatrixToPartition (List.ofFn p) (List.ofFn T) pMax ka.val
        (List.ofFn fun i => List.ofFn fun k => x i k) =
      List.ofFn fun i => List.ofFn fun k => finModIPToPartitionMatrix p pMax T ka x i k := by
  rw [rawModIPMatrixToPartition_eq_phases, finModIPToPartitionMatrix_eq_phases,
    rawPhase1Matrix_eq_fin, rawPhase1Bundles_eq_fin, rawPhase2Matrix_eq_fin,
    rawPhase3Matrix_eq_fin]

/-! ### 4. Structured Configuration `MultiChoiceILP` (`main.tex:571-595`) -/

/-- Build the structured `MultiChoiceILP` corresponding to `rawBuildConfigMCILPPad` when
`pad ≥ thresh ^ d`. -/
@[expose]
def hmConfigILP (I : HMPartitionInstance) (ka : Fin I.d)
    (_hcap : I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤
      I.mult ka)
    (pad : ℕ) : MultiChoiceILP :=
  let thresh := I.pMax ^ 4
  let a := I.p ka
  let psL := List.ofFn I.p
  let TsL := List.ofFn I.T
  let smallCfgs := rawSmallConfigsPad psL thresh pad
  let bigCfgs := rawBigConfigsPad I.d a pad
  let allCfgs := smallCfgs ++ bigCfgs
  let numBig := (Finset.univ.filter fun i : Fin I.m => thresh ≤ I.T i).card
  let pivCap := I.mult ka - I.pMax ^ 2 * numBig
  { d := I.d + 1
    n := allCfgs.length
    Δ := thresh
    numParts := thresh + a
    A := Matrix.of fun r j =>
      let cfg := allCfgs[j.val]
      if hr : r.val < I.d then (cfg.getD r.val 0 : ℤ)
      else if j.val < smallCfgs.length then (cfg.getD ka.val 0 : ℤ)
      else 0
    b := fun r => if hr : r.val < I.d then (I.mult ⟨r.val, hr⟩ : ℤ) else (pivCap : ℤ)
    c := fun _ => 0
    part := fun j =>
      let cfg := allCfgs[j.val]
      if hj : j.val < smallCfgs.length then
        ⟨dotNat psL cfg, by
          have hmem : cfg ∈ smallCfgs := by
            have hget : allCfgs[j.val] = smallCfgs[j.val] := List.getElem_append_left hj
            dsimp only [cfg]
            rw [hget]; exact List.getElem_mem hj
          have hlt : dotNat psL cfg < thresh := by
            simpa [smallCfgs, rawSmallConfigsPad] using (List.mem_filter.mp hmem).2
          omega⟩
      else
        ⟨thresh + dotNat psL cfg % a, by
          have ha_pos : 0 < a := I.hp ka
          have hlt : dotNat psL cfg % a < a := Nat.mod_lt _ ha_pos
          omega⟩
    target := fun q =>
      if q.val < thresh then (TsL.filter fun t => t == q.val).length
      else (TsL.filter fun t => decide (thresh ≤ t) && (t % a == q.val - thresh)).length
    hA := fun r j => by
      dsimp only [Matrix.of_apply]
      have hcfg_lt : ∀ k < I.d, allCfgs[j.val].getD k 0 < thresh := by
        intro k hk
        by_cases hj : j.val < smallCfgs.length
        · have hmem : allCfgs[j.val] ∈ smallCfgs := by
            rw [List.getElem_append_left hj]; exact List.getElem_mem hj
          rcases List.mem_map.mp (List.mem_filter.mp hmem).1 with ⟨code, _, heq⟩
          have hpslen : psL.length = I.d := List.length_ofFn
          rw [← heq, decodeDigitsIter_eq, hpslen, decodeDigits_getD I.d thresh code k hk]
          exact Nat.mod_lt _ (Nat.pow_pos I.pMax_pos)
        · have hmem : allCfgs[j.val] ∈ bigCfgs := by
            rw [List.getElem_append_right (Nat.le_of_not_lt hj)]
            exact List.getElem_mem (by
              have := j.isLt; simp only [allCfgs, List.length_append] at this; omega)
          rcases List.mem_map.mp hmem with ⟨code, _, heq⟩
          rw [← heq, decodeDigitsIter_eq, decodeDigits_getD I.d a code k hk]
          have ha_le : a ≤ thresh := by
            have h1 : a ≤ I.pMax := I.le_pMax ka
            have h2 : I.pMax ≤ I.pMax ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) I.pMax
            exact h1.trans h2
          exact (Nat.mod_lt _ (I.hp ka)).trans_le ha_le
      split_ifs with hr hj
      · rw [Int.natAbs_natCast]; exact (hcfg_lt r.val hr).le
      · rw [Int.natAbs_natCast]; exact (hcfg_lt ka.val ka.isLt).le
      · simp }

/-- Length of filtering `List.ofFn T` equals the `Finset.filter` cardinality. -/
theorem filter_length_ofFn {m : ℕ} (T : Fin m → ℕ) (p : ℕ → Bool) :
    ((List.ofFn T).filter p).length =
      (Finset.univ.filter fun i : Fin m => p (T i) = true).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    by_cases h0 : p (T 0) = true
    · simp [h0, ih fun i => T i.succ, Nat.add_comm]
    · simp [h0, ih fun i => T i.succ]

/-- `rawBuildConfigMCILPPad` produces the raw encoding of `hmConfigILP`. -/
theorem rawBuildConfigMCILPPad_eq_toRaw (I : HMPartitionInstance) (ka : Fin I.d)
    (hcap : I.pMax ^ 2 * (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card ≤
      I.mult ka) (pad : ℕ) (hpad_thresh : I.pMax ^ 4 ≤ pad) :
    rawBuildConfigMCILPPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.T) I.pMax ka.val pad =
      some (hmConfigILP I ka hcap pad).toRaw := by
  have hpad_a : I.p ka ≤ pad :=
    ((I.le_pMax ka).trans (Nat.le_self_pow (by decide : 4 ≠ 0) I.pMax)).trans hpad_thresh
  have ha_get : (List.ofFn I.p).getD ka.val 1 = I.p ka := by
    rw [list_getD_eq_getElem (List.ofFn I.p) (by simp [ka.isLt]) 1]; simp
  have hmult_get : (List.ofFn I.mult).getD ka.val 0 = I.mult ka := by
    rw [list_getD_eq_getElem (List.ofFn I.mult) (by simp [ka.isLt]) 0]; simp
  have hnumBig :
      ((List.ofFn I.T).filter fun t => decide (I.pMax ^ 4 ≤ t)).length =
        (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card := by
    rw [filter_length_ofFn]; simp
  have hnot_lt : ¬ I.mult ka < I.pMax ^ 2 *
      (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card := Nat.not_lt.mpr hcap
  unfold rawBuildConfigMCILPPad
  dsimp only
  rw [ha_get, hmult_get, hnumBig]
  simp only [List.length_ofFn, hnot_lt, ↓reduceIte, Option.some.injEq]
  rw [(hmConfigILP I ka hcap pad).toRaw_eq]
  dsimp only [hmConfigILP]
  simp only [Prod.mk.injEq, true_and, Matrix.of_apply]
  have hcfg_len_sm :
      ∀ cfg ∈ rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad, cfg.length = I.d := by
    intro cfg hsm
    rcases List.mem_map.mp (List.mem_filter.mp hsm).1 with ⟨code, _, rfl⟩
    rw [decodeDigitsIter_eq, decodeDigits_length, List.length_ofFn]
  have hcfg_len_bg : ∀ cfg ∈ rawBigConfigsPad I.d (I.p ka) pad, cfg.length = I.d := by
    intro cfg hbg
    rcases List.mem_map.mp hbg with ⟨code, _, rfl⟩
    rw [decodeDigitsIter_eq, decodeDigits_length]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `b`
    refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
    simp only [List.getElem_ofFn]
    by_cases hrd : r < I.d
    · rw [List.getElem_append_left (by simp [hrd])]
      simp [hrd]
    · rw [List.getElem_append_right (by simp; omega)]
      have hreq : r = I.d := by simp at hr2; omega
      simp [hreq]
  · -- `cols`
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_map, List.length_ofFn])
      fun j hj1 hj2 => ?_
    have hj_lt : j < (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length +
        (rawBigConfigsPad I.d (I.p ka) pad).length := by
      simpa only [List.length_ofFn, List.length_append] using hj2
    simp only [List.getElem_ofFn]
    by_cases hjs : j < (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length
    · rw [List.getElem_append_left (by simpa only [List.length_map] using hjs)]
      simp only [List.getElem_map]
      have hlen_c : (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad)[j].length = I.d :=
        hcfg_len_sm _ (List.getElem_mem hjs)
      refine List.ext_getElem
        (by simp only [List.length_append, List.length_map, List.length_singleton, List.length_ofFn,
          hlen_c])
        fun r hr1 hr2 => ?_
      simp only [List.getElem_ofFn]
      rw [List.getElem_append_left hjs]
      by_cases hrd : r < I.d
      · rw [List.getElem_append_left (by simp only [List.length_map, hlen_c]; exact hrd)]
        simp only [List.getElem_map, hrd, ↓reduceDIte]
        rw [list_getD_eq_getElem _ (by omega) 0]
        rfl
      · rw [List.getElem_append_right (by simp only [List.length_map, hlen_c]; omega)]
        have hreq : r = I.d := by simp only [List.length_ofFn] at hr2; omega
        simp only [List.length_map, hlen_c, hreq, Nat.sub_self, List.getElem_cons_zero,
          lt_self_iff_false, ↓reduceDIte, hjs, ↓reduceIte]
    · rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, List.getElem_map]
      have hjb :
          j - (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length <
            (rawBigConfigsPad I.d (I.p ka) pad).length := by omega
      have hlen_c :
          (rawBigConfigsPad I.d (I.p ka) pad)[j -
            (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length].length = I.d :=
        hcfg_len_bg _ (List.getElem_mem hjb)
      refine List.ext_getElem
        (by simp only [List.length_append, List.length_map, List.length_singleton, List.length_ofFn,
          hlen_c])
        fun r hr1 hr2 => ?_
      simp only [List.getElem_ofFn]
      rw [List.getElem_append_right (Nat.le_of_not_lt hjs)]
      by_cases hrd : r < I.d
      · rw [List.getElem_append_left (by simp only [List.length_map, hlen_c]; exact hrd)]
        simp only [List.getElem_map, hrd, ↓reduceDIte]
        rw [list_getD_eq_getElem _ (by omega) 0]
        rfl
      · rw [List.getElem_append_right (by simp only [List.length_map, hlen_c]; omega)]
        have hreq : r = I.d := by simp only [List.length_ofFn] at hr2; omega
        simp only [List.length_map, hlen_c, hreq, Nat.sub_self, List.getElem_cons_zero,
          lt_self_iff_false, ↓reduceDIte, hjs, ↓reduceIte]
  · -- `c`
    refine List.ext_getElem
      (by simp only [List.length_replicate, List.length_append, List.length_map, List.length_ofFn])
      fun j hj1 hj2 => by simp only [List.getElem_replicate, List.getElem_ofFn]
  · -- `parts`
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_map, List.length_ofFn])
      fun j hj1 hj2 => ?_
    simp only [List.getElem_ofFn]
    by_cases hjs : j < (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad).length
    · rw [List.getElem_append_left (by simpa only [List.length_map] using hjs)]
      simp only [List.getElem_map, hjs, ↓reduceDIte, List.getElem_append_left hjs]
    · rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, List.getElem_map, hjs, ↓reduceDIte,
        List.getElem_append_right (Nat.le_of_not_lt hjs)]
  · -- `targets`
    rw [Nat.min_eq_right hpad_thresh, Nat.min_eq_right hpad_a]
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_map, List.length_range, List.length_ofFn])
      fun q hq1 hq2 => ?_
    simp only [List.getElem_ofFn]
    by_cases hqt : q < I.pMax ^ 4
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hqt)]
      simp only [List.getElem_map, List.getElem_range, hqt, ↓reduceIte]
    · rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, hqt,
        ↓reduceIte]

/-! ### 5. Public API Lemmas for Configuration ILP & Multiway Partitioning -/

theorem machineTypeOf_of_lt {thresh a t : ℕ} (h : t < thresh) :
    machineTypeOf thresh a t = t := by simp [machineTypeOf, h]

theorem machineTypeOf_of_ge {thresh a t : ℕ} (h : thresh ≤ t) :
    machineTypeOf thresh a t = thresh + t % a := by simp [machineTypeOf, Nat.not_lt.mpr h]

theorem dotNat_lt_of_mem_rawSmallConfigsPad {ps : List ℕ} {thresh pad : ℕ} {cfg : List ℕ}
    (h : cfg ∈ rawSmallConfigsPad ps thresh pad) : dotNat ps cfg < thresh := by
  simpa [rawSmallConfigsPad] using (List.mem_filter.mp h).2

theorem rawBuildConfigMCILPPad_of_lt {ps mults Ts : List ℕ} {pMax ka pad : ℕ}
    (h : mults.getD ka 0 < pMax ^ 2 * (Ts.filter fun t => decide (pMax ^ 4 ≤ t)).length) :
    rawBuildConfigMCILPPad ps mults Ts pMax ka pad = none := by
  unfold rawBuildConfigMCILPPad; simp only [h, ↓reduceIte]

theorem rawBuildConfigMCILPPad_of_ge {ps mults Ts : List ℕ} {pMax ka pad : ℕ}
    (h : ¬ mults.getD ka 0 < pMax ^ 2 * (Ts.filter fun t => decide (pMax ^ 4 ≤ t)).length) :
    rawBuildConfigMCILPPad ps mults Ts pMax ka pad =
      let d := ps.length
      let a := ps.getD ka 1
      let thresh := pMax ^ 4
      let numBig := (Ts.filter fun t => decide (thresh ≤ t)).length
      let pivCap := mults.getD ka 0 - pMax ^ 2 * numBig
      let smallCfgs := rawSmallConfigsPad ps thresh pad
      let bigCfgs := rawBigConfigsPad d a pad
      let cols := (smallCfgs.map fun cfg => cfg.map Int.ofNat ++ [(cfg.getD ka 0 : ℤ)]) ++
        (bigCfgs.map fun cfg => cfg.map Int.ofNat ++ [(0 : ℤ)])
      let parts := (smallCfgs.map fun cfg => dotNat ps cfg) ++
        (bigCfgs.map fun cfg => thresh + dotNat ps cfg % a)
      let b := mults.map Int.ofNat ++ [(pivCap : ℤ)]
      let c := List.replicate cols.length (0 : ℤ)
      let targets :=
        ((List.range (min pad thresh)).map fun τ => (Ts.filter fun t => t == τ).length) ++
        ((List.range (min pad a)).map fun r =>
          (Ts.filter fun t => decide (thresh ≤ t) && (t % a == r)).length)
      some ((d + 1, thresh), (b, cols), (c, parts, targets)) := by
  unfold rawBuildConfigMCILPPad; simp only [h, ↓reduceIte]

theorem decodeConfigSol_length (ps Ts : List ℕ) (pMax ka pad : ℕ) (y : List ℕ) :
    (decodeConfigSol ps Ts pMax ka pad y).length = Ts.length := by
  simp [decodeConfigSol]

theorem decodeConfigSol_eq_map (ps Ts : List ℕ) (pMax ka pad : ℕ) (y : List ℕ) :
    decodeConfigSol ps Ts pMax ka pad y =
      let d := ps.length
      let a := ps.getD ka 1
      let thresh := pMax ^ 4
      let m := Ts.length
      let smallCfgs := rawSmallConfigsPad ps thresh pad
      let bigCfgs := rawBigConfigsPad d a pad
      let allCfgs := smallCfgs ++ bigCfgs
      let parts := (smallCfgs.map fun cfg => dotNat ps cfg) ++
        (bigCfgs.map fun cfg => thresh + dotNat ps cfg % a)
      (List.range m).map fun i =>
        let τ := machineTypeOf thresh a (Ts.getD i 0)
        let rank := ((Ts.take i).filter fun t => machineTypeOf thresh a t == τ).length
        let cfgsτ := ((List.range allCfgs.length).filter fun v =>
            parts.getD v (thresh + a) == τ).flatMap fun v =>
          List.replicate (min m (y.getD v 0)) (allCfgs.getD v (List.replicate d 0))
        cfgsτ.getD rank (List.replicate d 0) := by rfl

theorem rawLiftRelaxToModIP_eq_match (mults Ts : List ℕ) (pMax : ℕ) (x : List (List ℕ)) :
    rawLiftRelaxToModIP mults Ts pMax x =
      let d := mults.length
      let thresh := pMax ^ 4
      let rems := (List.range d).map fun k =>
        mults.getD k 0 - (x.map fun row => row.getD k 0).sum
      match (List.range Ts.length).find? fun i => decide (thresh ≤ Ts.getD i 0) with
      | none => x
      | some i₀ =>
        (List.range Ts.length).map fun i =>
          let row := x.getD i (List.replicate d 0)
          if i == i₀ then (List.range d).map fun k => row.getD k 0 + rems.getD k 0
          else row := by rfl

theorem solveRawHMPartitionPivotPad_eq_match (ps mults Ts : List ℕ) (pMax ka pad : ℕ) :
    solveRawHMPartitionPivotPad ps mults Ts pMax ka pad =
      match rawBuildConfigMCILPPad ps mults Ts pMax ka pad with
      | none => none
      | some rawILP =>
        match solveRawMCILPLePad rawILP pad with
        | none => none
        | some y =>
          some (rawModIPMatrixToPartition ps Ts pMax ka
            (rawLiftRelaxToModIP mults Ts pMax (decodeConfigSol ps Ts pMax ka pad y))) := by rfl

theorem solveRawHMPartitionPad_eq_ite (ps mults Ts : List ℕ) (pad : ℕ) :
    solveRawHMPartitionPad ps mults Ts pad =
      if ps.isEmpty || Ts.isEmpty || (dotNat ps mults != Ts.sum) then none
      else
        let pMax := ps.foldl max 0
        if pMax == 0 then none
        else
          (List.range ps.length).foldl
            (fun acc ka =>
              match acc with
              | some mat => some mat
              | none => solveRawHMPartitionPivotPad ps mults Ts pMax ka pad)
            none := by rfl

theorem hmConfigILP_d (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ) :
    (hmConfigILP I ka hcap pad).d = I.d + 1 := by rfl

theorem hmConfigILP_n (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ) :
    (hmConfigILP I ka hcap pad).n =
      (rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad ++
        rawBigConfigsPad I.d (I.p ka) pad).length := by rfl

theorem hmConfigILP_Δ (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ) :
    (hmConfigILP I ka hcap pad).Δ = I.pMax ^ 4 := by rfl

theorem hmConfigILP_numParts (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ) :
    (hmConfigILP I ka hcap pad).numParts = I.pMax ^ 4 + I.p ka := by rfl

theorem hmConfigILP_A (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ)
    (r : Fin (hmConfigILP I ka hcap pad).d) (j : Fin (hmConfigILP I ka hcap pad).n) :
    (hmConfigILP I ka hcap pad).A r j =
      let smallCfgs := rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad
      let allCfgs := smallCfgs ++ rawBigConfigsPad I.d (I.p ka) pad
      let cfg := allCfgs[j.val]'(by rw [← hmConfigILP_n I ka hcap pad]; exact j.isLt)
      if r.val < I.d then (cfg.getD r.val 0 : ℤ)
      else if j.val < smallCfgs.length then (cfg.getD ka.val 0 : ℤ)
      else 0 := by
  change (if _ : r.val < I.d then _ else _) = _
  dsimp only
  split_ifs <;> rfl

theorem hmConfigILP_b (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ)
    (r : Fin (hmConfigILP I ka hcap pad).d) :
    (hmConfigILP I ka hcap pad).b r =
      if hr : r.val < I.d then (I.mult ⟨r.val, hr⟩ : ℤ)
      else ((I.mult ka - I.pMax ^ 2 *
        (Finset.univ.filter fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i).card : ℕ) : ℤ) := by rfl

theorem hmConfigILP_part_val (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ)
    (j : Fin (hmConfigILP I ka hcap pad).n) :
    ((hmConfigILP I ka hcap pad).part j).val =
      let smallCfgs := rawSmallConfigsPad (List.ofFn I.p) (I.pMax ^ 4) pad
      let allCfgs := smallCfgs ++ rawBigConfigsPad I.d (I.p ka) pad
      let cfg := allCfgs[j.val]'(by rw [← hmConfigILP_n I ka hcap pad]; exact j.isLt)
      if j.val < smallCfgs.length then dotNat (List.ofFn I.p) cfg
      else I.pMax ^ 4 + dotNat (List.ofFn I.p) cfg % I.p ka := by
  dsimp only [hmConfigILP]
  split_ifs <;> rfl

theorem hmConfigILP_target (I : HMPartitionInstance) (ka : Fin I.d) (hcap) (pad : ℕ)
    (q : Fin (hmConfigILP I ka hcap pad).numParts) :
    (hmConfigILP I ka hcap pad).target q =
      if q.val < I.pMax ^ 4 then ((List.ofFn I.T).filter fun t => t == q.val).length
      else ((List.ofFn I.T).filter fun t =>
        decide (I.pMax ^ 4 ≤ t) && (t % I.p ka == q.val - I.pMax ^ 4)).length := by rfl

end Papers.arxiv_2501_04859
