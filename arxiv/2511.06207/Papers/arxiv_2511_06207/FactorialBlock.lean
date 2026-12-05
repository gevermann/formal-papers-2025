module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Li, Xinsheng Wang, Jianjie Zhao, "Mean
   Li-Yorke chaos for a sequence of operators on Banach spaces", arXiv:2511.06207,
   https://arxiv.org/abs/2511.06207v1, DOI: https://doi.org/10.1007/s10473-026-0308-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06207.Defs

/-!
# Factorial-Block Operator Sequence on $\mathbb{R}$

This file formalizes the factorial-block operator sequence on $\mathbb{R}$ from Section 3 of
*Mean Li-Yorke chaos for a sequence of operators on Banach spaces*
(`main.tex`, `arXiv:2511.06207v1`) under standard Lean axioms.

Using block endpoints $a_n = 2 n! - 1$ and $b_n = (n + 1)! + n! - 1$ ($a_n < b_n < a_{n + 1}$),
the operator sequence `factorialBlockOpSeq` alternates between $0$ on $[a_n, b_n)$ and
$2 \mathrm{id}_{\mathbb{R}}$ on $[b_n, a_{n + 1})$. Every vector $x \in \mathbb{R}$ satisfies lower
Cesàro norm limit $0$ and upper Cesàro norm limit $\|x\|$, so every nonzero vector in $\mathbb{R}$
is absolutely mean semi-irregular while no vector is absolutely mean irregular.

## Main declarations

- `Papers.arxiv_2511_06207.factorialBlockA`, `Papers.arxiv_2511_06207.factorialBlockB`,
  `Papers.arxiv_2511_06207.factorialBlockA_lt_factorialBlockB`,
  `Papers.arxiv_2511_06207.factorialBlockB_lt_factorialBlockA_add_one`
- `Papers.arxiv_2511_06207.factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.factorialBlockOpSeq_of_mem_Ico_left`,
  `Papers.arxiv_2511_06207.factorialBlockOpSeq_of_mem_Ico_right`,
  `Papers.arxiv_2511_06207.exists_mem_Ico_factorialBlock`
- `Papers.arxiv_2511_06207.meanLiminf_factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.meanLimsup_factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.isAbsMeanSemiIrregular_factorialBlockOpSeq_iff`,
  `Papers.arxiv_2511_06207.not_isAbsMeanIrregular_factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_meanLiminf_zero_meanLimsup_eq_norm`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_forall_ne_zero_semiIrregular_no_irregular`

## Source correspondence

Corresponds to Section 3 (lines 712–754, 793–795) of `main.tex`
(`arXiv:2511.06207v1`):
- Example, part (1) (`\label{Ex: 1}`, lines 715–754):
  `Papers.arxiv_2511_06207.factorialBlockA`, `Papers.arxiv_2511_06207.factorialBlockB`,
  `Papers.arxiv_2511_06207.factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.meanLiminf_factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.meanLimsup_factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_meanLiminf_zero_meanLimsup_eq_norm`.
- Remark (lines 793–795):
  `Papers.arxiv_2511_06207.isAbsMeanSemiIrregular_factorialBlockOpSeq_iff`,
  `Papers.arxiv_2511_06207.not_isAbsMeanIrregular_factorialBlockOpSeq`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_forall_ne_zero_semiIrregular_no_irregular`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

/-! ### Private interval-partition helpers for alternating block sequences -/

section BlockPartitionHelpers

private lemma block_strictMono {u : ℕ+ → ℕ} (hu : ∀ n : ℕ+, u n < u (n + 1)) :
    StrictMono u := by
  intro m n
  induction n using PNat.recOn with
  | one =>
    intro hlt
    exact False.elim (not_lt_of_ge one_le hlt)
  | succ n ih =>
    intro hmn
    have hle : m ≤ n := PNat.lt_add_one_iff.mp hmn
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (ih hlt).trans (hu n)
    · exact hu m

private lemma coe_le_block {u : ℕ+ → ℕ} (hu1 : u 1 = 1) (hu : ∀ n : ℕ+, u n < u (n + 1))
    (n : ℕ+) : (n : ℕ) ≤ u n := by
  induction n using PNat.recOn with
  | one =>
    simp [hu1]
  | succ n ih =>
    have hstep : u n < u (n + 1) := hu n
    rw [PNat.add_coe, PNat.val_ofNat]
    omega

private lemma block_eq_of_mem_right {u v : ℕ+ → ℕ}
    (huv : ∀ n : ℕ+, u n < v n) (hvu : ∀ n : ℕ+, v n < u (n + 1))
    {m n : ℕ+} {k : ℕ} (hm : k ∈ Set.Ico (v m) (u (m + 1)))
    (hn : k ∈ Set.Ico (v n) (u (n + 1))) : m = n := by
  have hmono : StrictMono u := block_strictMono fun j ↦ (huv j).trans (hvu j)
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso
    have hmn : m + 1 ≤ n := hlt
    have hu_le : u (m + 1) ≤ u n := hmono.monotone hmn
    have hvn : u n < v n := huv n
    have h1 := hm.2
    have h2 := hn.1
    omega
  · rfl
  · exfalso
    have hnm : n + 1 ≤ m := hgt
    have hu_le : u (n + 1) ≤ u m := hmono.monotone hnm
    have hvm : u m < v m := huv m
    have h1 := hm.1
    have h2 := hn.2
    omega

private lemma block_not_mem_right_of_mem_left {u v : ℕ+ → ℕ}
    (huv : ∀ n : ℕ+, u n < v n) (hvu : ∀ n : ℕ+, v n < u (n + 1))
    {m n : ℕ+} {k : ℕ} (hm : k ∈ Set.Ico (u m) (v m)) :
    k ∉ Set.Ico (v n) (u (n + 1)) := by
  have hmono : StrictMono u := block_strictMono fun j ↦ (huv j).trans (hvu j)
  intro hn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hmn : m + 1 ≤ n := hlt
    have hu_le : u (m + 1) ≤ u n := hmono.monotone hmn
    have hvm : v m < u (m + 1) := hvu m
    have hvn : u n < v n := huv n
    have h1 := hm.2
    have h2 := hn.1
    omega
  · have h1 := hm.2
    have h2 := hn.1
    omega
  · have hnm : n + 1 ≤ m := hgt
    have hu_le : u (n + 1) ≤ u m := hmono.monotone hnm
    have h1 := hm.1
    have h2 := hn.2
    omega

private lemma exists_mem_block_Ico {u v : ℕ+ → ℕ} (hu1 : u 1 = 1)
    (huv : ∀ n : ℕ+, u n < v n) (hvu : ∀ n : ℕ+, v n < u (n + 1)) (i : ℕ+) :
    ∃ n : ℕ+, (i : ℕ) ∈ Set.Ico (u n) (v n) ∨ (i : ℕ) ∈ Set.Ico (v n) (u (n + 1)) := by
  have hcover : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ+, m ∈ Set.Ico (u n) (u (n + 1)) := by
    intro m
    induction m with
    | zero =>
      intro h
      omega
    | succ m ih =>
      intro _
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨1, ?_⟩
        rw [Set.mem_Ico, hu1]
        exact ⟨le_rfl, (hu1 ▸ huv 1).trans (hvu 1)⟩
      · obtain ⟨n, hn⟩ := ih (Nat.pos_of_ne_zero hm0)
        rw [Set.mem_Ico] at hn
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn.2) with hlt | heq
        · exact ⟨n, Nat.le_succ_of_le hn.1, hlt⟩
        · refine ⟨n + 1, ?_⟩
          rw [Set.mem_Ico]
          have heq' : m + 1 = u (n + 1) := heq
          rw [heq']
          exact ⟨le_rfl, (huv (n + 1)).trans (hvu (n + 1))⟩
  obtain ⟨n, hn1, hn2⟩ := hcover (i : ℕ) i.pos
  rcases lt_or_ge (i : ℕ) (v n) with hlt | hge
  · exact ⟨n, Or.inl ⟨hn1, hlt⟩⟩
  · exact ⟨n, Or.inr ⟨hge, hn2⟩⟩

private lemma blockSum_of_mem_left {M : Type*} [AddCommMonoid M]
    {u v : ℕ+ → ℕ} (huv : ∀ n : ℕ+, u n < v n) (hvu : ∀ n : ℕ+, v n < u (n + 1))
    (g : ℕ+ → M) {i n : ℕ+} (hi : (i : ℕ) ∈ Set.Ico (u n) (v n)) :
    (∑ m ∈ Finset.Icc (1 : ℕ+) i, if (i : ℕ) ∈ Set.Ico (v m) (u (m + 1)) then g m else 0) = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hnot := block_not_mem_right_of_mem_left huv hvu hi (n := m)
  simp [hnot]

private lemma blockSum_of_mem_right {M : Type*} [AddCommMonoid M]
    {u v : ℕ+ → ℕ} (hu1 : u 1 = 1)
    (huv : ∀ n : ℕ+, u n < v n) (hvu : ∀ n : ℕ+, v n < u (n + 1))
    (g : ℕ+ → M) {i n : ℕ+} (hi : (i : ℕ) ∈ Set.Ico (v n) (u (n + 1))) :
    (∑ m ∈ Finset.Icc (1 : ℕ+) i, if (i : ℕ) ∈ Set.Ico (v m) (u (m + 1)) then g m else 0) =
      g n := by
  have hu_step : ∀ j : ℕ+, u j < u (j + 1) := fun j ↦ (huv j).trans (hvu j)
  have hn_le_i : n ≤ i := by
    rw [← PNat.coe_le_coe]
    exact (coe_le_block hu1 hu_step n).trans ((huv n).le.trans hi.1)
  rw [Finset.sum_eq_single n]
  · simp [hi]
  · intro m _ hmn
    have hnot : (i : ℕ) ∉ Set.Ico (v m) (u (m + 1)) := fun hm ↦
      hmn (block_eq_of_mem_right huv hvu hm hi)
    simp [hnot]
  · intro hn_mem
    exact False.elim (hn_mem (Finset.mem_Icc.mpr ⟨one_le, hn_le_i⟩))

private lemma sum_Icc_pnat_eq_sum_Ico_nat {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (k : ℕ+) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) k, f (i : ℕ) = ∑ j ∈ Finset.Ico 1 ((k : ℕ) + 1), f j := by
  refine Finset.sum_nbij PNat.val ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Ico]
    have hi2 : (i : ℕ) ≤ (k : ℕ) := hi.2
    exact ⟨i.pos, Nat.lt_succ_of_le hi2⟩
  · intro a _ b _ hab
    exact PNat.eq hab
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Ico] at hj
    let jp : ℕ+ := ⟨j, hj.1⟩
    refine ⟨jp, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨one_le, ?_⟩
    rw [← PNat.coe_le_coe]
    change j ≤ (k : ℕ)
    omega

end BlockPartitionHelpers

/-! ### Factorial-block operator sequence on `ℝ` -/

section FactorialBlock

/-- Left endpoint `a_n = 2 * n! - 1` (`n ≥ 1`) of the `n`-th block in the factorial-block
operator sequence on `ℝ`. -/
def factorialBlockA (n : ℕ+) : ℕ :=
  2 * Nat.factorial (n : ℕ) - 1

/-- Midpoint `b_n = (n + 1)! + n! - 1` (`n ≥ 1`) separating the zero and doubling subintervals of
the `n`-th factorial block. -/
def factorialBlockB (n : ℕ+) : ℕ :=
  Nat.factorial ((n : ℕ) + 1) + Nat.factorial (n : ℕ) - 1

/-- Definitional unfolding of `factorialBlockA`. -/
theorem factorialBlockA_def (n : ℕ+) :
    factorialBlockA n = 2 * Nat.factorial (n : ℕ) - 1 := by
  unfold factorialBlockA
  rfl

/-- Definitional unfolding of `factorialBlockB`. -/
theorem factorialBlockB_def (n : ℕ+) :
    factorialBlockB n = Nat.factorial ((n : ℕ) + 1) + Nat.factorial (n : ℕ) - 1 := by
  unfold factorialBlockB
  rfl

@[simp, grind =]
theorem factorialBlockA_one : factorialBlockA 1 = 1 := by
  rw [factorialBlockA_def]
  rfl

@[simp, grind =]
theorem factorialBlockB_one : factorialBlockB 1 = 2 := by
  rw [factorialBlockB_def]
  rfl

/-- For every `n : ℕ+`, the left endpoint `factorialBlockA n` is strictly smaller than the
midpoint `factorialBlockB n`. -/
theorem factorialBlockA_lt_factorialBlockB (n : ℕ+) :
    factorialBlockA n < factorialBlockB n := by
  rw [factorialBlockA_def, factorialBlockB_def]
  have hf_pos : 0 < Nat.factorial (n : ℕ) := Nat.factorial_pos (n : ℕ)
  have hn_pos : 1 ≤ (n : ℕ) := n.pos
  have hf_lt : Nat.factorial (n : ℕ) < Nat.factorial ((n : ℕ) + 1) := by
    rw [Nat.factorial_succ]
    exact lt_mul_of_one_lt_left hf_pos (by omega)
  omega

/-- For every `n : ℕ+`, the midpoint `factorialBlockB n` is strictly smaller than the next block
endpoint `factorialBlockA (n + 1)`. -/
theorem factorialBlockB_lt_factorialBlockA_add_one (n : ℕ+) :
    factorialBlockB n < factorialBlockA (n + 1) := by
  rw [factorialBlockB_def, factorialBlockA_def, PNat.add_coe, PNat.val_ofNat]
  have hf_pos : 0 < Nat.factorial (n : ℕ) := Nat.factorial_pos (n : ℕ)
  have hn_pos : 1 ≤ (n : ℕ) := n.pos
  have hf_lt : Nat.factorial (n : ℕ) < Nat.factorial ((n : ℕ) + 1) := by
    rw [Nat.factorial_succ]
    exact lt_mul_of_one_lt_left hf_pos (by omega)
  omega

/-- The factorial-block operator sequence on `ℝ`, equal to `0` on
`[factorialBlockA n, factorialBlockB n)` and to `2 • id` on
`[factorialBlockB n, factorialBlockA (n + 1))` for each `n : ℕ+`. -/
noncomputable def factorialBlockOpSeq (i : ℕ+) : ℝ →L[ℝ] ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℕ+) i,
    if (i : ℕ) ∈ Set.Ico (factorialBlockB n) (factorialBlockA (n + 1)) then
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    else
      0

/-- Definitional unfolding of `factorialBlockOpSeq`. -/
theorem factorialBlockOpSeq_def (i : ℕ+) :
    factorialBlockOpSeq i =
      ∑ n ∈ Finset.Icc (1 : ℕ+) i,
        if (i : ℕ) ∈ Set.Ico (factorialBlockB n) (factorialBlockA (n + 1)) then
          (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
        else
          0 := by
  unfold factorialBlockOpSeq
  rfl

/-- On `[factorialBlockA n, factorialBlockB n)`, `factorialBlockOpSeq` evaluates to `0`. -/
theorem factorialBlockOpSeq_of_mem_Ico_left {i n : ℕ+}
    (hi : (i : ℕ) ∈ Set.Ico (factorialBlockA n) (factorialBlockB n)) :
    factorialBlockOpSeq i = 0 := by
  rw [factorialBlockOpSeq_def]
  exact blockSum_of_mem_left factorialBlockA_lt_factorialBlockB
    factorialBlockB_lt_factorialBlockA_add_one _ hi

/-- On `[factorialBlockB n, factorialBlockA (n + 1))`, `factorialBlockOpSeq` evaluates to
`2 • id`. -/
theorem factorialBlockOpSeq_of_mem_Ico_right {i n : ℕ+}
    (hi : (i : ℕ) ∈ Set.Ico (factorialBlockB n) (factorialBlockA (n + 1))) :
    factorialBlockOpSeq i = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  rw [factorialBlockOpSeq_def]
  exact blockSum_of_mem_right factorialBlockA_one factorialBlockA_lt_factorialBlockB
    factorialBlockB_lt_factorialBlockA_add_one _ hi

/-- Every positive integer index belongs either to `[factorialBlockA n, factorialBlockB n)` or to
`[factorialBlockB n, factorialBlockA (n + 1))` for some `n : ℕ+`. -/
theorem exists_mem_Ico_factorialBlock (i : ℕ+) :
    ∃ n : ℕ+, (i : ℕ) ∈ Set.Ico (factorialBlockA n) (factorialBlockB n) ∨
      (i : ℕ) ∈ Set.Ico (factorialBlockB n) (factorialBlockA (n + 1)) :=
  exists_mem_block_Ico factorialBlockA_one factorialBlockA_lt_factorialBlockB
    factorialBlockB_lt_factorialBlockA_add_one i

private def factorialWeight (j : ℕ) : ℕ :=
  if hj : 0 < j then
    ∑ n ∈ Finset.Icc (1 : ℕ+) ⟨j, hj⟩,
      if j ∈ Set.Ico (factorialBlockB n) (factorialBlockA (n + 1)) then 2 else 0
  else
    0

private lemma factorialWeight_of_mem_left {j : ℕ} {n : ℕ+}
    (hj : j ∈ Set.Ico (factorialBlockA n) (factorialBlockB n)) :
    factorialWeight j = 0 := by
  have hj_pos : 0 < j := by
    have ha_ge : 1 ≤ factorialBlockA n :=
      le_trans n.pos (coe_le_block factorialBlockA_one
        (fun m ↦ (factorialBlockA_lt_factorialBlockB m).trans
          (factorialBlockB_lt_factorialBlockA_add_one m)) n)
    exact lt_of_lt_of_le Nat.zero_lt_one (ha_ge.trans hj.1)
  let jp : ℕ+ := ⟨j, hj_pos⟩
  unfold factorialWeight
  simp only [hj_pos, ↓reduceDIte]
  exact blockSum_of_mem_left factorialBlockA_lt_factorialBlockB
    factorialBlockB_lt_factorialBlockA_add_one (fun _ ↦ 2) (i := jp) hj

private lemma factorialWeight_of_mem_right {j : ℕ} {n : ℕ+}
    (hj : j ∈ Set.Ico (factorialBlockB n) (factorialBlockA (n + 1))) :
    factorialWeight j = 2 := by
  have hj_pos : 0 < j := by
    have ha_ge : 1 ≤ factorialBlockA n :=
      le_trans n.pos (coe_le_block factorialBlockA_one
        (fun m ↦ (factorialBlockA_lt_factorialBlockB m).trans
          (factorialBlockB_lt_factorialBlockA_add_one m)) n)
    have hb_gt : 1 < factorialBlockB n := ha_ge.trans_lt (factorialBlockA_lt_factorialBlockB n)
    exact lt_of_lt_of_le (Nat.zero_lt_one.trans hb_gt) hj.1
  let jp : ℕ+ := ⟨j, hj_pos⟩
  unfold factorialWeight
  simp only [hj_pos, ↓reduceDIte]
  exact blockSum_of_mem_right factorialBlockA_one factorialBlockA_lt_factorialBlockB
    factorialBlockB_lt_factorialBlockA_add_one (fun _ ↦ 2) (i := jp) hj

private lemma norm_factorialBlockOpSeq_apply (i : ℕ+) (x : ℝ) :
    ‖factorialBlockOpSeq i x‖ = (factorialWeight (i : ℕ) : ℝ) * ‖x‖ := by
  obtain ⟨n, hleft | hright⟩ := exists_mem_Ico_factorialBlock i
  · rw [factorialBlockOpSeq_of_mem_Ico_left hleft, factorialWeight_of_mem_left hleft]
    simp
  · rw [factorialBlockOpSeq_of_mem_Ico_right hright, factorialWeight_of_mem_right hright]
    simp

private lemma sum_factorialWeight_to_A (n : ℕ+) :
    ∑ j ∈ Finset.Ico 1 (factorialBlockA n), factorialWeight j =
      2 * (Nat.factorial (n : ℕ) - 1) := by
  induction n using PNat.recOn with
  | one =>
    simp
  | succ cur ih =>
    have h1a : 1 ≤ factorialBlockA cur :=
      le_trans cur.pos (coe_le_block factorialBlockA_one
        (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
          (factorialBlockB_lt_factorialBlockA_add_one r)) cur)
    have hab : factorialBlockA cur ≤ factorialBlockB cur :=
      (factorialBlockA_lt_factorialBlockB cur).le
    have h1b : 1 ≤ factorialBlockB cur := h1a.trans hab
    have hba : factorialBlockB cur ≤ factorialBlockA (cur + 1) :=
      (factorialBlockB_lt_factorialBlockA_add_one cur).le
    rw [← Finset.sum_Ico_consecutive _ h1b hba, ← Finset.sum_Ico_consecutive _ h1a hab]
    have hzero : ∑ j ∈ Finset.Ico (factorialBlockA cur) (factorialBlockB cur),
        factorialWeight j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ factorialWeight_of_mem_left (Finset.mem_Ico.mp hj)
    have htwo : ∑ j ∈ Finset.Ico (factorialBlockB cur) (factorialBlockA (cur + 1)),
        factorialWeight j = 2 * (factorialBlockA (cur + 1) - factorialBlockB cur) := by
      have hconst : ∑ j ∈ Finset.Ico (factorialBlockB cur) (factorialBlockA (cur + 1)),
          factorialWeight j =
        ∑ _j ∈ Finset.Ico (factorialBlockB cur) (factorialBlockA (cur + 1)), 2 :=
        Finset.sum_congr rfl fun j hj ↦ factorialWeight_of_mem_right (Finset.mem_Ico.mp hj)
      rw [hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
    rw [ih, hzero, htwo, factorialBlockA_def, factorialBlockB_def, PNat.add_coe, PNat.val_ofNat]
    have hf0 : 1 ≤ Nat.factorial (cur : ℕ) := Nat.factorial_pos (cur : ℕ)
    have hf_le : Nat.factorial (cur : ℕ) ≤ Nat.factorial ((cur : ℕ) + 1) :=
      Nat.factorial_le (Nat.le_succ _)
    omega

private lemma sum_factorialWeight_to_B (n : ℕ+) :
    ∑ j ∈ Finset.Ico 1 (factorialBlockB n), factorialWeight j =
      2 * (Nat.factorial (n : ℕ) - 1) := by
  have h1a : 1 ≤ factorialBlockA n :=
    le_trans n.pos (coe_le_block factorialBlockA_one
      (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
        (factorialBlockB_lt_factorialBlockA_add_one r)) n)
  have hab : factorialBlockA n ≤ factorialBlockB n :=
    (factorialBlockA_lt_factorialBlockB n).le
  rw [← Finset.sum_Ico_consecutive _ h1a hab, sum_factorialWeight_to_A n]
  have hzero : ∑ j ∈ Finset.Ico (factorialBlockA n) (factorialBlockB n), factorialWeight j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ factorialWeight_of_mem_left (Finset.mem_Ico.mp hj)
  omega

private lemma sum_factorialWeight_le (k : ℕ+) :
    ∑ j ∈ Finset.Ico 1 ((k : ℕ) + 1), factorialWeight j ≤ (k : ℕ) := by
  obtain ⟨n, hleft | hright⟩ := exists_mem_Ico_factorialBlock k
  · have h1a : 1 ≤ factorialBlockA n :=
      le_trans n.pos (coe_le_block factorialBlockA_one
        (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
          (factorialBlockB_lt_factorialBlockA_add_one r)) n)
    have hak : factorialBlockA n ≤ (k : ℕ) + 1 := le_trans hleft.1 (Nat.le_succ _)
    rw [← Finset.sum_Ico_consecutive _ h1a hak, sum_factorialWeight_to_A n]
    have hzero : ∑ j ∈ Finset.Ico (factorialBlockA n) ((k : ℕ) + 1), factorialWeight j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ factorialWeight_of_mem_left (n := n) ?_
      rw [Finset.mem_Ico] at hj
      exact ⟨hj.1, lt_of_lt_of_le hj.2 hleft.2⟩
    have ha_le : 2 * Nat.factorial (n : ℕ) - 1 ≤ (k : ℕ) := hleft.1
    have hf_pos : 1 ≤ Nat.factorial (n : ℕ) := Nat.factorial_pos (n : ℕ)
    omega
  · have h1b : 1 ≤ factorialBlockB n := by
      have h1a : 1 ≤ factorialBlockA n :=
        le_trans n.pos (coe_le_block factorialBlockA_one
          (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
            (factorialBlockB_lt_factorialBlockA_add_one r)) n)
      exact h1a.trans (factorialBlockA_lt_factorialBlockB n).le
    have hbk : factorialBlockB n ≤ (k : ℕ) + 1 := le_trans hright.1 (Nat.le_succ _)
    rw [← Finset.sum_Ico_consecutive _ h1b hbk, sum_factorialWeight_to_B n]
    have htwo : ∑ j ∈ Finset.Ico (factorialBlockB n) ((k : ℕ) + 1), factorialWeight j =
        2 * ((k : ℕ) + 1 - factorialBlockB n) := by
      have hconst : ∑ j ∈ Finset.Ico (factorialBlockB n) ((k : ℕ) + 1), factorialWeight j =
          ∑ _j ∈ Finset.Ico (factorialBlockB n) ((k : ℕ) + 1), 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ factorialWeight_of_mem_right (n := n) ?_
        rw [Finset.mem_Ico] at hj
        exact ⟨hj.1, lt_of_lt_of_le hj.2 hright.2⟩
      rw [hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
    rw [htwo]
    have hb_eq : factorialBlockB n = Nat.factorial ((n : ℕ) + 1) + Nat.factorial (n : ℕ) - 1 :=
      factorialBlockB_def n
    have ha_gt : (k : ℕ) < 2 * Nat.factorial ((n : ℕ) + 1) - 1 := by
      simpa [factorialBlockA_def, PNat.add_coe, PNat.val_ofNat] using hright.2
    have hbk' : factorialBlockB n ≤ (k : ℕ) := hright.1
    have hf0 : 1 ≤ Nat.factorial (n : ℕ) := Nat.factorial_pos (n : ℕ)
    omega

private lemma cesaroNormAvg_factorialBlockOpSeq_eq (k : ℕ+) (x : ℝ) :
    cesaroNormAvg factorialBlockOpSeq k x =
      ((∑ j ∈ Finset.Ico 1 ((k : ℕ) + 1), factorialWeight j : ℕ) : ℝ) * ‖x‖ / (k : ℕ) := by
  rw [cesaroNormAvg_def]
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ+) k, ‖factorialBlockOpSeq i x‖ =
      ∑ i ∈ Finset.Icc (1 : ℕ+) k, (factorialWeight (i : ℕ) : ℝ) * ‖x‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_factorialBlockOpSeq_apply i x
  rw [hsum, sum_Icc_pnat_eq_sum_Ico_nat (fun j ↦ (factorialWeight j : ℝ) * ‖x‖) k,
    ← Finset.sum_mul, Nat.cast_sum]

private lemma cesaroNormAvg_factorialBlockOpSeq_le_norm (k : ℕ+) (x : ℝ) :
    cesaroNormAvg factorialBlockOpSeq k x ≤ ‖x‖ := by
  rw [cesaroNormAvg_factorialBlockOpSeq_eq]
  have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
  rw [div_le_iff₀ hk_pos]
  have hw : ((∑ j ∈ Finset.Ico 1 ((k : ℕ) + 1), factorialWeight j : ℕ) : ℝ) ≤ (k : ℕ) := by
    exact_mod_cast sum_factorialWeight_le k
  nlinarith [norm_nonneg x]

/-- Every vector `x : ℝ` has lower Cesàro norm limit `0` under `factorialBlockOpSeq`. -/
theorem meanLiminf_factorialBlockOpSeq (x : ℝ) :
    meanLiminf factorialBlockOpSeq x = 0 := by
  rw [meanLiminf_eq_zero_iff]
  intro ε hε N
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖x‖ / ε)
  let n : ℕ+ := ⟨max (N : ℕ) (m + 1), by positivity⟩
  have hbn_ge : 2 ≤ factorialBlockB n := by
    have h1a : 1 ≤ factorialBlockA n :=
      le_trans n.pos (coe_le_block factorialBlockA_one
        (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
          (factorialBlockB_lt_factorialBlockA_add_one r)) n)
    have hlt := factorialBlockA_lt_factorialBlockB n
    omega
  let k : ℕ+ := ⟨factorialBlockB n - 1, by omega⟩
  have hk_ge_N : N ≤ k := by
    rw [← PNat.coe_le_coe]
    have hnN : (N : ℕ) ≤ (n : ℕ) := le_max_left _ _
    have hn_le_a : (n : ℕ) ≤ factorialBlockA n :=
      coe_le_block factorialBlockA_one
        (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
          (factorialBlockB_lt_factorialBlockA_add_one r)) n
    have ha_lt_b : factorialBlockA n < factorialBlockB n := factorialBlockA_lt_factorialBlockB n
    change (N : ℕ) ≤ factorialBlockB n - 1
    omega
  refine ⟨k, hk_ge_N, ?_⟩
  have hk_succ : (k : ℕ) + 1 = factorialBlockB n := by
    change factorialBlockB n - 1 + 1 = factorialBlockB n
    omega
  rw [cesaroNormAvg_factorialBlockOpSeq_eq, hk_succ, sum_factorialWeight_to_B n]
  have hnat_ineq : (n : ℕ) * (2 * (Nat.factorial (n : ℕ) - 1)) ≤ 2 * (k : ℕ) := by
    let f : ℕ := Nat.factorial (n : ℕ)
    have hf_pos : 1 ≤ f := Nat.factorial_pos (n : ℕ)
    have hstep1 : (n : ℕ) * (2 * (f - 1)) ≤ 2 * ((n : ℕ) * f) := by
      have hsub : 2 * (f - 1) ≤ 2 * f := by omega
      calc
        (n : ℕ) * (2 * (f - 1)) ≤ (n : ℕ) * (2 * f) := Nat.mul_le_mul_left _ hsub
        _ = 2 * ((n : ℕ) * f) := by ring
    have hstep2 : (n : ℕ) * f ≤ (k : ℕ) := by
      change (n : ℕ) * f ≤ factorialBlockB n - 1
      rw [factorialBlockB_def, Nat.factorial_succ]
      change (n : ℕ) * f ≤ ((n : ℕ) + 1) * f + f - 1 - 1
      have hexp : ((n : ℕ) + 1) * f + f = (n : ℕ) * f + 2 * f := by ring
      rw [hexp]
      omega
    exact hstep1.trans (Nat.mul_le_mul_left 2 hstep2)
  have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hreal_ineq :
      ((2 * (Nat.factorial (n : ℕ) - 1) : ℕ) : ℝ) * ‖x‖ / (k : ℕ) ≤ 2 * ‖x‖ / (n : ℕ) := by
    rw [div_le_div_iff₀ hk_pos hn_pos]
    have hcast : ((n : ℕ) : ℝ) * ((2 * (Nat.factorial (n : ℕ) - 1) : ℕ) : ℝ) ≤
        2 * ((k : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
    nlinarith [norm_nonneg x]
  have hlt_eps : 2 * ‖x‖ / (n : ℕ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hmn : (m : ℝ) < (n : ℕ) := by
      have hmn_nat : m < (n : ℕ) := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
      exact_mod_cast hmn_nat
    have hm' : 2 * ‖x‖ < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    nlinarith
  exact hreal_ineq.trans_lt hlt_eps

/-- Every vector `x : ℝ` has upper Cesàro norm limit `ENNReal.ofReal ‖x‖` under
`factorialBlockOpSeq`. -/
theorem meanLimsup_factorialBlockOpSeq (x : ℝ) :
    meanLimsup factorialBlockOpSeq x = ENNReal.ofReal ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine le_antisymm ?_ ?_
    · exact (meanLimsup_le_meanSup factorialBlockOpSeq x).trans
        ((meanSup_le_ofReal_iff factorialBlockOpSeq x (norm_nonneg x)).mpr
          fun k ↦ cesaroNormAvg_factorialBlockOpSeq_le_norm k x)
    · rw [ofReal_le_meanLimsup_iff factorialBlockOpSeq x (norm_pos_iff.mpr hx)]
      intro ε hε N
      have ha_ge : 2 ≤ factorialBlockA (N + 1) := by
        rw [factorialBlockA_def, PNat.add_coe, PNat.val_ofNat]
        have hf2 : 2 ≤ Nat.factorial ((N : ℕ) + 1) := by
          have h2le : 2 ≤ (N : ℕ) + 1 := Nat.succ_le_succ N.pos
          simpa using Nat.factorial_le h2le
        omega
      let k : ℕ+ := ⟨factorialBlockA (N + 1) - 1, by omega⟩
      have hk_ge_N : N ≤ k := by
        rw [← PNat.coe_le_coe]
        have hN_nat : ((N + 1 : ℕ+) : ℕ) ≤ factorialBlockA (N + 1) :=
          coe_le_block factorialBlockA_one
            (fun r ↦ (factorialBlockA_lt_factorialBlockB r).trans
              (factorialBlockB_lt_factorialBlockA_add_one r)) (N + 1)
        rw [PNat.add_coe, PNat.val_ofNat] at hN_nat
        change (N : ℕ) ≤ factorialBlockA (N + 1) - 1
        omega
      refine ⟨k, hk_ge_N, ?_⟩
      have hk_succ : (k : ℕ) + 1 = factorialBlockA (N + 1) := by
        change factorialBlockA (N + 1) - 1 + 1 = factorialBlockA (N + 1)
        omega
      have hw_eq : ∑ j ∈ Finset.Ico 1 ((k : ℕ) + 1), factorialWeight j = (k : ℕ) := by
        rw [hk_succ, sum_factorialWeight_to_A (N + 1)]
        change 2 * (Nat.factorial ((N + 1 : ℕ+) : ℕ) - 1) = factorialBlockA (N + 1) - 1
        rw [factorialBlockA_def]
        have hf_pos : 1 ≤ Nat.factorial ((N + 1 : ℕ+) : ℕ) := Nat.factorial_pos _
        omega
      have hk_ne : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
      have havg : cesaroNormAvg factorialBlockOpSeq k x = ‖x‖ := by
        rw [cesaroNormAvg_factorialBlockOpSeq_eq, hw_eq, mul_div_cancel_left₀ _ hk_ne]
      linarith

/-- A vector `x : ℝ` is absolutely mean semi-irregular for `factorialBlockOpSeq` if and only if
`x ≠ 0`. -/
theorem isAbsMeanSemiIrregular_factorialBlockOpSeq_iff (x : ℝ) :
    IsAbsMeanSemiIrregular factorialBlockOpSeq x ↔ x ≠ 0 := by
  rw [isAbsMeanSemiIrregular_iff, meanLiminf_factorialBlockOpSeq,
    meanLimsup_factorialBlockOpSeq, ENNReal.ofReal_pos, norm_pos_iff]
  simp

/-- No vector `x : ℝ` is absolutely mean irregular for `factorialBlockOpSeq`. -/
theorem not_isAbsMeanIrregular_factorialBlockOpSeq (x : ℝ) :
    ¬ IsAbsMeanIrregular factorialBlockOpSeq x := by
  rw [isAbsMeanIrregular_iff, meanLimsup_factorialBlockOpSeq]
  rintro ⟨_, htop⟩
  exact ENNReal.ofReal_ne_top htop

/-- There exists a sequence of bounded linear operators on `ℝ` such that every nonzero vector `x`
satisfies `meanLiminf T x = 0` and `meanLimsup T x = ENNReal.ofReal ‖x‖`. -/
theorem exists_opSeq_real_meanLiminf_zero_meanLimsup_eq_norm :
    ∃ T : ℕ+ → ℝ →L[ℝ] ℝ,
      ∀ x : ℝ, x ≠ 0 → meanLiminf T x = 0 ∧ meanLimsup T x = ENNReal.ofReal ‖x‖ :=
  ⟨factorialBlockOpSeq, fun x _ ↦
    ⟨meanLiminf_factorialBlockOpSeq x, meanLimsup_factorialBlockOpSeq x⟩⟩

/-- There exists a sequence of bounded linear operators on `ℝ` for which every nonzero vector is
absolutely mean semi-irregular yet no vector is absolutely mean irregular. -/
theorem exists_opSeq_real_forall_ne_zero_semiIrregular_no_irregular :
    ∃ T : ℕ+ → ℝ →L[ℝ] ℝ,
      (∀ x : ℝ, x ≠ 0 → IsAbsMeanSemiIrregular T x) ∧ ¬ ∃ x : ℝ, IsAbsMeanIrregular T x :=
  ⟨factorialBlockOpSeq,
    fun x hx ↦ (isAbsMeanSemiIrregular_factorialBlockOpSeq_iff x).mpr hx,
    not_exists.mpr not_isAbsMeanIrregular_factorialBlockOpSeq⟩

end FactorialBlock

end Papers.arxiv_2511_06207
