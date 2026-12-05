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
# Cubic-Block Operator Sequence on $\mathbb{R}$

This file formalizes the cubic-block operator sequence on $\mathbb{R}$ from Section 3 of
*Mean Li-Yorke chaos for a sequence of operators on Banach spaces*
(`main.tex`, `arXiv:2511.06207v1`) under standard Lean axioms.

Using recursively defined block endpoints $c_1 = 1$, $d_n = c_n + n^3 c_n$, and
$c_{n + 1} = d_n + n$ ($c_n < d_n < c_{n + 1}$), the operator sequence `cubicBlockOpSeq`
alternates between $0$ on $[c_n, d_n)$ and $c_{n + 1} \mathrm{id}_{\mathbb{R}}$ on
$[d_n, c_{n + 1})$. Every nonzero vector $x \in \mathbb{R}$ satisfies lower Cesàro norm limit $0$
and upper Cesàro norm limit $\infty$, making every nonzero vector absolutely mean irregular and the
full space $\top : \mathrm{Submodule}\;\mathbb{R}\;\mathbb{R}$ an absolutely mean irregular
manifold.

## Main declarations

- `Papers.arxiv_2511_06207.cubicBlockC`, `Papers.arxiv_2511_06207.cubicBlockD`,
  `Papers.arxiv_2511_06207.cubicBlockC_lt_cubicBlockD`,
  `Papers.arxiv_2511_06207.cubicBlockD_lt_cubicBlockC_add_one`
- `Papers.arxiv_2511_06207.cubicBlockOpSeq`,
  `Papers.arxiv_2511_06207.cubicBlockOpSeq_of_mem_Ico_left`,
  `Papers.arxiv_2511_06207.cubicBlockOpSeq_of_mem_Ico_right`,
  `Papers.arxiv_2511_06207.exists_mem_Ico_cubicBlock`
- `Papers.arxiv_2511_06207.meanLiminf_cubicBlockOpSeq`,
  `Papers.arxiv_2511_06207.meanLimsup_cubicBlockOpSeq_of_ne_zero`,
  `Papers.arxiv_2511_06207.isAbsMeanIrregular_cubicBlockOpSeq_iff`,
  `Papers.arxiv_2511_06207.isAbsMeanIrregularManifold_top_cubicBlockOpSeq`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_meanLiminf_zero_meanLimsup_eq_top`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_forall_ne_zero_irregular`

## Source correspondence

Corresponds to Section 3 (lines 755–797) of `main.tex`
(`arXiv:2511.06207v1`):
- Example, part (2) (`\label{Ex: 2}`, lines 755–791):
  `Papers.arxiv_2511_06207.cubicBlockC`, `Papers.arxiv_2511_06207.cubicBlockD`,
  `Papers.arxiv_2511_06207.cubicBlockOpSeq`,
  `Papers.arxiv_2511_06207.meanLiminf_cubicBlockOpSeq`,
  `Papers.arxiv_2511_06207.meanLimsup_cubicBlockOpSeq_of_ne_zero`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_meanLiminf_zero_meanLimsup_eq_top`.
- Remark (lines 796–797):
  `Papers.arxiv_2511_06207.isAbsMeanIrregular_cubicBlockOpSeq_iff`,
  `Papers.arxiv_2511_06207.isAbsMeanIrregularManifold_top_cubicBlockOpSeq`,
  `Papers.arxiv_2511_06207.exists_opSeq_real_forall_ne_zero_irregular`.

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

/-! ### Cubic-block operator sequence on `ℝ` -/

section CubicBlock

/-- Left endpoint `c_n` (`n ≥ 1`) of the `n`-th block in the cubic-block operator sequence on `ℝ`,
defined recursively by `c_1 = 1` and `c_{n + 1} = (c_n + n ^ 3 * c_n) + n`. -/
def cubicBlockC (n : ℕ+) : ℕ :=
  Nat.rec 1 (fun k c ↦ c + (k + 1) ^ 3 * c + (k + 1)) ((n : ℕ) - 1)

/-- Midpoint `d_n = c_n + n ^ 3 * c_n` (`n ≥ 1`) separating the zero and scaling subintervals of
the `n`-th cubic block. -/
def cubicBlockD (n : ℕ+) : ℕ :=
  cubicBlockC n + (n : ℕ) ^ 3 * cubicBlockC n

/-- Definitional unfolding of `cubicBlockC`. -/
theorem cubicBlockC_def (n : ℕ+) :
    cubicBlockC n = Nat.rec 1 (fun k c ↦ c + (k + 1) ^ 3 * c + (k + 1)) ((n : ℕ) - 1) := by
  unfold cubicBlockC
  rfl

/-- Definitional unfolding of `cubicBlockD`. -/
theorem cubicBlockD_def (n : ℕ+) :
    cubicBlockD n = cubicBlockC n + (n : ℕ) ^ 3 * cubicBlockC n := by
  unfold cubicBlockD
  rfl

@[simp, grind =]
theorem cubicBlockC_one : cubicBlockC 1 = 1 := by
  rw [cubicBlockC_def]
  rfl

@[simp, grind =]
theorem cubicBlockD_one : cubicBlockD 1 = 2 := by
  rw [cubicBlockD_def, cubicBlockC_one]
  rfl

@[simp, grind =]
theorem cubicBlockC_add_one (n : ℕ+) :
    cubicBlockC (n + 1) = cubicBlockD n + (n : ℕ) := by
  rw [cubicBlockC_def, cubicBlockD_def, cubicBlockC_def, PNat.add_coe, PNat.val_ofNat]
  have hn_pos : 1 ≤ (n : ℕ) := n.pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, (Nat.sub_add_cancel hn_pos).symm⟩
  rw [hk]
  rfl

private lemma cubicBlockC_pos (n : ℕ+) : 0 < cubicBlockC n := by
  induction n using PNat.recOn with
  | one =>
    simp
  | succ n _ =>
    rw [cubicBlockC_add_one]
    exact Nat.add_pos_right _ n.pos

/-- For every `n : ℕ+`, the left endpoint `cubicBlockC n` is strictly smaller than the midpoint
`cubicBlockD n`. -/
theorem cubicBlockC_lt_cubicBlockD (n : ℕ+) :
    cubicBlockC n < cubicBlockD n := by
  rw [cubicBlockD_def]
  have hc_pos : 0 < cubicBlockC n := cubicBlockC_pos n
  have hpow_pos : 0 < (n : ℕ) ^ 3 := pow_pos n.pos 3
  have hmul_pos : 0 < (n : ℕ) ^ 3 * cubicBlockC n := Nat.mul_pos hpow_pos hc_pos
  omega

/-- For every `n : ℕ+`, the midpoint `cubicBlockD n` is strictly smaller than the next block
endpoint `cubicBlockC (n + 1)`. -/
theorem cubicBlockD_lt_cubicBlockC_add_one (n : ℕ+) :
    cubicBlockD n < cubicBlockC (n + 1) := by
  rw [cubicBlockC_add_one]
  exact Nat.lt_add_of_pos_right n.pos

/-- The cubic-block operator sequence on `ℝ`, equal to `0` on `[cubicBlockC n, cubicBlockD n)` and
to `(cubicBlockC (n + 1) : ℝ) • id` on `[cubicBlockD n, cubicBlockC (n + 1))` for each `n : ℕ+`. -/
noncomputable def cubicBlockOpSeq (i : ℕ+) : ℝ →L[ℝ] ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℕ+) i,
    if (i : ℕ) ∈ Set.Ico (cubicBlockD n) (cubicBlockC (n + 1)) then
      ((cubicBlockC (n + 1) : ℕ) : ℝ) • ContinuousLinearMap.id ℝ ℝ
    else
      0

/-- Definitional unfolding of `cubicBlockOpSeq`. -/
theorem cubicBlockOpSeq_def (i : ℕ+) :
    cubicBlockOpSeq i =
      ∑ n ∈ Finset.Icc (1 : ℕ+) i,
        if (i : ℕ) ∈ Set.Ico (cubicBlockD n) (cubicBlockC (n + 1)) then
          ((cubicBlockC (n + 1) : ℕ) : ℝ) • ContinuousLinearMap.id ℝ ℝ
        else
          0 := by
  unfold cubicBlockOpSeq
  rfl

/-- On `[cubicBlockC n, cubicBlockD n)`, `cubicBlockOpSeq` evaluates to `0`. -/
theorem cubicBlockOpSeq_of_mem_Ico_left {i n : ℕ+}
    (hi : (i : ℕ) ∈ Set.Ico (cubicBlockC n) (cubicBlockD n)) :
    cubicBlockOpSeq i = 0 := by
  rw [cubicBlockOpSeq_def]
  exact blockSum_of_mem_left cubicBlockC_lt_cubicBlockD cubicBlockD_lt_cubicBlockC_add_one _ hi

/-- On `[cubicBlockD n, cubicBlockC (n + 1))`, `cubicBlockOpSeq` evaluates to
`(cubicBlockC (n + 1) : ℝ) • id`. -/
theorem cubicBlockOpSeq_of_mem_Ico_right {i n : ℕ+}
    (hi : (i : ℕ) ∈ Set.Ico (cubicBlockD n) (cubicBlockC (n + 1))) :
    cubicBlockOpSeq i = ((cubicBlockC (n + 1) : ℕ) : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  rw [cubicBlockOpSeq_def]
  exact blockSum_of_mem_right cubicBlockC_one cubicBlockC_lt_cubicBlockD
    cubicBlockD_lt_cubicBlockC_add_one _ hi

/-- Every positive integer index belongs either to `[cubicBlockC n, cubicBlockD n)` or to
`[cubicBlockD n, cubicBlockC (n + 1))` for some `n : ℕ+`. -/
theorem exists_mem_Ico_cubicBlock (i : ℕ+) :
    ∃ n : ℕ+, (i : ℕ) ∈ Set.Ico (cubicBlockC n) (cubicBlockD n) ∨
      (i : ℕ) ∈ Set.Ico (cubicBlockD n) (cubicBlockC (n + 1)) :=
  exists_mem_block_Ico cubicBlockC_one cubicBlockC_lt_cubicBlockD
    cubicBlockD_lt_cubicBlockC_add_one i

private def cubicWeight (j : ℕ) : ℕ :=
  if hj : 0 < j then
    ∑ n ∈ Finset.Icc (1 : ℕ+) ⟨j, hj⟩,
      if j ∈ Set.Ico (cubicBlockD n) (cubicBlockC (n + 1)) then cubicBlockC (n + 1) else 0
  else
    0

private lemma cubicWeight_of_mem_left {j : ℕ} {n : ℕ+}
    (hj : j ∈ Set.Ico (cubicBlockC n) (cubicBlockD n)) :
    cubicWeight j = 0 := by
  have hj_pos : 0 < j := lt_of_lt_of_le (cubicBlockC_pos n) hj.1
  let jp : ℕ+ := ⟨j, hj_pos⟩
  unfold cubicWeight
  simp only [hj_pos, ↓reduceDIte]
  exact blockSum_of_mem_left cubicBlockC_lt_cubicBlockD
    cubicBlockD_lt_cubicBlockC_add_one (fun m ↦ cubicBlockC (m + 1)) (i := jp) hj

private lemma cubicWeight_of_mem_right {j : ℕ} {n : ℕ+}
    (hj : j ∈ Set.Ico (cubicBlockD n) (cubicBlockC (n + 1))) :
    cubicWeight j = cubicBlockC (n + 1) := by
  have hj_pos : 0 < j :=
    lt_of_lt_of_le ((cubicBlockC_pos n).trans (cubicBlockC_lt_cubicBlockD n)) hj.1
  let jp : ℕ+ := ⟨j, hj_pos⟩
  unfold cubicWeight
  simp only [hj_pos, ↓reduceDIte]
  exact blockSum_of_mem_right cubicBlockC_one cubicBlockC_lt_cubicBlockD
    cubicBlockD_lt_cubicBlockC_add_one (fun m ↦ cubicBlockC (m + 1)) (i := jp) hj

private lemma norm_cubicBlockOpSeq_apply (i : ℕ+) (x : ℝ) :
    ‖cubicBlockOpSeq i x‖ = (cubicWeight (i : ℕ) : ℝ) * ‖x‖ := by
  obtain ⟨n, hleft | hright⟩ := exists_mem_Ico_cubicBlock i
  · rw [cubicBlockOpSeq_of_mem_Ico_left hleft, cubicWeight_of_mem_left hleft]
    simp
  · rw [cubicBlockOpSeq_of_mem_Ico_right hright, cubicWeight_of_mem_right hright]
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_natCast]

private lemma cesaroNormAvg_cubicBlockOpSeq_eq (k : ℕ+) (x : ℝ) :
    cesaroNormAvg cubicBlockOpSeq k x =
      ((∑ j ∈ Finset.Ico 1 ((k : ℕ) + 1), cubicWeight j : ℕ) : ℝ) * ‖x‖ / (k : ℕ) := by
  rw [cesaroNormAvg_def]
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ+) k, ‖cubicBlockOpSeq i x‖ =
      ∑ i ∈ Finset.Icc (1 : ℕ+) k, (cubicWeight (i : ℕ) : ℝ) * ‖x‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_cubicBlockOpSeq_apply i x
  rw [hsum, sum_Icc_pnat_eq_sum_Ico_nat (fun j ↦ (cubicWeight j : ℝ) * ‖x‖) k,
    ← Finset.sum_mul, Nat.cast_sum]

private lemma sum_cubicWeight_to_D_eq_to_C (n : ℕ+) :
    ∑ j ∈ Finset.Ico 1 (cubicBlockD n), cubicWeight j =
      ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j := by
  have h1c : 1 ≤ cubicBlockC n := cubicBlockC_pos n
  have hcd : cubicBlockC n ≤ cubicBlockD n := (cubicBlockC_lt_cubicBlockD n).le
  rw [← Finset.sum_Ico_consecutive _ h1c hcd]
  have hzero : ∑ j ∈ Finset.Ico (cubicBlockC n) (cubicBlockD n), cubicWeight j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ cubicWeight_of_mem_left (Finset.mem_Ico.mp hj)
  omega

private lemma sum_cubicWeight_to_C_add_one (n : ℕ+) :
    ∑ j ∈ Finset.Ico 1 (cubicBlockC (n + 1)), cubicWeight j =
      ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j + (n : ℕ) * cubicBlockC (n + 1) := by
  have h1d : 1 ≤ cubicBlockD n :=
    (cubicBlockC_pos n).trans_le (cubicBlockC_lt_cubicBlockD n).le
  have hdc : cubicBlockD n ≤ cubicBlockC (n + 1) := (cubicBlockD_lt_cubicBlockC_add_one n).le
  rw [← Finset.sum_Ico_consecutive _ h1d hdc, sum_cubicWeight_to_D_eq_to_C n]
  have hright : ∑ j ∈ Finset.Ico (cubicBlockD n) (cubicBlockC (n + 1)), cubicWeight j =
      (n : ℕ) * cubicBlockC (n + 1) := by
    have hconst : ∑ j ∈ Finset.Ico (cubicBlockD n) (cubicBlockC (n + 1)), cubicWeight j =
        ∑ _j ∈ Finset.Ico (cubicBlockD n) (cubicBlockC (n + 1)), cubicBlockC (n + 1) :=
      Finset.sum_congr rfl fun j hj ↦ cubicWeight_of_mem_right (Finset.mem_Ico.mp hj)
    rw [hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul, cubicBlockC_add_one,
      Nat.add_sub_cancel_left]
  rw [hright]

private lemma sum_cubicWeight_to_C_le (n : ℕ+) :
    ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j ≤ (n : ℕ) ^ 2 * cubicBlockC n := by
  induction n using PNat.recOn with
  | one =>
    simp
  | succ cur ih =>
    rw [sum_cubicWeight_to_C_add_one cur, PNat.add_coe, PNat.val_ofNat]
    have hc_le : cubicBlockC cur ≤ cubicBlockC (cur + 1) :=
      ((cubicBlockC_lt_cubicBlockD cur).trans (cubicBlockD_lt_cubicBlockC_add_one cur)).le
    have h1 : (cur : ℕ) ^ 2 * cubicBlockC cur ≤ (cur : ℕ) ^ 2 * cubicBlockC (cur + 1) :=
      Nat.mul_le_mul_left _ hc_le
    calc
      ∑ j ∈ Finset.Ico 1 (cubicBlockC cur), cubicWeight j + (cur : ℕ) * cubicBlockC (cur + 1)
        ≤ (cur : ℕ) ^ 2 * cubicBlockC cur + (cur : ℕ) * cubicBlockC (cur + 1) :=
          Nat.add_le_add_right ih _
      _ ≤ (cur : ℕ) ^ 2 * cubicBlockC (cur + 1) + (cur : ℕ) * cubicBlockC (cur + 1) :=
          Nat.add_le_add_right h1 _
      _ = ((cur : ℕ) ^ 2 + (cur : ℕ)) * cubicBlockC (cur + 1) := by ring
      _ ≤ ((cur : ℕ) + 1) ^ 2 * cubicBlockC (cur + 1) := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith

/-- Every vector `x : ℝ` has lower Cesàro norm limit `0` under `cubicBlockOpSeq`. -/
theorem meanLiminf_cubicBlockOpSeq (x : ℝ) :
    meanLiminf cubicBlockOpSeq x = 0 := by
  rw [meanLiminf_eq_zero_iff]
  intro ε hε N
  obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ / ε)
  let n : ℕ+ := ⟨max (N : ℕ) (m + 1), by positivity⟩
  have hdn_ge : 2 ≤ cubicBlockD n := by
    have hc_pos : 1 ≤ cubicBlockC n := cubicBlockC_pos n
    have hlt := cubicBlockC_lt_cubicBlockD n
    omega
  let k : ℕ+ := ⟨cubicBlockD n - 1, by omega⟩
  have hk_ge_N : N ≤ k := by
    rw [← PNat.coe_le_coe]
    have hnN : (N : ℕ) ≤ (n : ℕ) := le_max_left _ _
    have hn_le_c : (n : ℕ) ≤ cubicBlockC n :=
      coe_le_block cubicBlockC_one
        (fun r ↦ (cubicBlockC_lt_cubicBlockD r).trans (cubicBlockD_lt_cubicBlockC_add_one r)) n
    have hc_lt_d : cubicBlockC n < cubicBlockD n := cubicBlockC_lt_cubicBlockD n
    change (N : ℕ) ≤ cubicBlockD n - 1
    omega
  refine ⟨k, hk_ge_N, ?_⟩
  have hk_succ : (k : ℕ) + 1 = cubicBlockD n := by
    change cubicBlockD n - 1 + 1 = cubicBlockD n
    omega
  rw [cesaroNormAvg_cubicBlockOpSeq_eq, hk_succ, sum_cubicWeight_to_D_eq_to_C n]
  have hnat_ineq :
      (n : ℕ) * ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j ≤ (k : ℕ) := by
    have hsum_le := sum_cubicWeight_to_C_le n
    have hmul_le : (n : ℕ) * ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j ≤
        (n : ℕ) ^ 3 * cubicBlockC n := by
      calc
        (n : ℕ) * ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j
          ≤ (n : ℕ) * ((n : ℕ) ^ 2 * cubicBlockC n) := Nat.mul_le_mul_left _ hsum_le
        _ = (n : ℕ) ^ 3 * cubicBlockC n := by ring
    have hc_pos : 1 ≤ cubicBlockC n := cubicBlockC_pos n
    have hk_ge : (n : ℕ) ^ 3 * cubicBlockC n ≤ (k : ℕ) := by
      change (n : ℕ) ^ 3 * cubicBlockC n ≤ cubicBlockD n - 1
      rw [cubicBlockD_def]
      omega
    exact hmul_le.trans hk_ge
  have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hreal_ineq :
      ((∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j : ℕ) : ℝ) * ‖x‖ / (k : ℕ) ≤
        ‖x‖ / (n : ℕ) := by
    rw [div_le_div_iff₀ hk_pos hn_pos]
    have hcast : ((n : ℕ) : ℝ) *
        ((∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j : ℕ) : ℝ) ≤ (k : ℕ) := by
      exact_mod_cast hnat_ineq
    nlinarith [norm_nonneg x]
  have hlt_eps : ‖x‖ / (n : ℕ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hmn : (m : ℝ) < (n : ℕ) := by
      have hmn_nat : m < (n : ℕ) := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
      exact_mod_cast hmn_nat
    have hm' : ‖x‖ < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    nlinarith
  exact hreal_ineq.trans_lt hlt_eps

/-- Every nonzero vector `x : ℝ` has upper Cesàro norm limit `⊤` under `cubicBlockOpSeq`. -/
theorem meanLimsup_cubicBlockOpSeq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    meanLimsup cubicBlockOpSeq x = ⊤ := by
  rw [meanLimsup_eq_top_iff]
  intro M N
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨m, hm⟩ := exists_nat_gt (M / ‖x‖)
  let n : ℕ+ := ⟨max (N : ℕ) (m + 1), by positivity⟩
  have hcn_ge : 2 ≤ cubicBlockC (n + 1) := by
    have hc_pos : 1 ≤ cubicBlockC n := cubicBlockC_pos n
    have hcd := cubicBlockC_lt_cubicBlockD n
    have hdc := cubicBlockD_lt_cubicBlockC_add_one n
    omega
  let k : ℕ+ := ⟨cubicBlockC (n + 1) - 1, by omega⟩
  have hk_ge_N : N ≤ k := by
    rw [← PNat.coe_le_coe]
    have hnN : (N : ℕ) ≤ (n : ℕ) := le_max_left _ _
    have hdn_ge : 2 ≤ cubicBlockD n := by
      have hc_pos : 1 ≤ cubicBlockC n := cubicBlockC_pos n
      have hlt := cubicBlockC_lt_cubicBlockD n
      omega
    change (N : ℕ) ≤ cubicBlockC (n + 1) - 1
    rw [cubicBlockC_add_one]
    omega
  refine ⟨k, hk_ge_N, ?_⟩
  have hk_succ : (k : ℕ) + 1 = cubicBlockC (n + 1) := by
    change cubicBlockC (n + 1) - 1 + 1 = cubicBlockC (n + 1)
    omega
  rw [cesaroNormAvg_cubicBlockOpSeq_eq, hk_succ, sum_cubicWeight_to_C_add_one n]
  have hnat_ge : (n : ℕ) * (k : ℕ) ≤
      ∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j + (n : ℕ) * cubicBlockC (n + 1) := by
    have hk_le : (k : ℕ) ≤ cubicBlockC (n + 1) := by
      change cubicBlockC (n + 1) - 1 ≤ cubicBlockC (n + 1)
      omega
    exact (Nat.mul_le_mul_left (n : ℕ) hk_le).trans (Nat.le_add_left _ _)
  have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
  have havg_ge : ((n : ℕ) : ℝ) * ‖x‖ ≤
      ((∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j +
        (n : ℕ) * cubicBlockC (n + 1) : ℕ) : ℝ) * ‖x‖ / (k : ℕ) := by
    rw [le_div_iff₀ hk_pos]
    have hcast : ((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) ≤
        ((∑ j ∈ Finset.Ico 1 (cubicBlockC n), cubicWeight j +
          (n : ℕ) * cubicBlockC (n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat_ge
    nlinarith
  have hM_lt : M < ((n : ℕ) : ℝ) * ‖x‖ := by
    have hmn : (m : ℝ) < (n : ℕ) := by
      have hmn_nat : m < (n : ℕ) := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
      exact_mod_cast hmn_nat
    have hm' : M < (m : ℝ) * ‖x‖ := (div_lt_iff₀ hx_pos).mp hm
    nlinarith
  exact hM_lt.trans_le havg_ge

/-- A vector `x : ℝ` is absolutely mean irregular for `cubicBlockOpSeq` if and only if `x ≠ 0`. -/
theorem isAbsMeanIrregular_cubicBlockOpSeq_iff (x : ℝ) :
    IsAbsMeanIrregular cubicBlockOpSeq x ↔ x ≠ 0 := by
  rw [isAbsMeanIrregular_iff]
  constructor
  · rintro ⟨_, htop⟩ rfl
    rw [meanLimsup_zero] at htop
    exact ENNReal.zero_ne_top htop
  · intro hx
    exact ⟨meanLiminf_cubicBlockOpSeq x, meanLimsup_cubicBlockOpSeq_of_ne_zero hx⟩

/-- The full space `⊤ : Submodule ℝ ℝ` is an absolutely mean irregular manifold for
`cubicBlockOpSeq`. -/
theorem isAbsMeanIrregularManifold_top_cubicBlockOpSeq :
    IsAbsMeanIrregularManifold cubicBlockOpSeq (⊤ : Submodule ℝ ℝ) := by
  rw [isAbsMeanIrregularManifold_iff]
  intro z _ hz
  exact (isAbsMeanIrregular_cubicBlockOpSeq_iff z).mpr hz

/-- There exists a sequence of bounded linear operators on `ℝ` such that every nonzero vector `x`
satisfies `meanLiminf T x = 0` and `meanLimsup T x = ⊤`. -/
theorem exists_opSeq_real_meanLiminf_zero_meanLimsup_eq_top :
    ∃ T : ℕ+ → ℝ →L[ℝ] ℝ,
      ∀ x : ℝ, x ≠ 0 → meanLiminf T x = 0 ∧ meanLimsup T x = ⊤ :=
  ⟨cubicBlockOpSeq, fun x hx ↦
    ⟨meanLiminf_cubicBlockOpSeq x, meanLimsup_cubicBlockOpSeq_of_ne_zero hx⟩⟩

/-- There exists a sequence of bounded linear operators on `ℝ` for which every nonzero vector is
absolutely mean irregular. -/
theorem exists_opSeq_real_forall_ne_zero_irregular :
    ∃ T : ℕ+ → ℝ →L[ℝ] ℝ, ∀ x : ℝ, x ≠ 0 → IsAbsMeanIrregular T x :=
  ⟨cubicBlockOpSeq, fun x hx ↦ (isAbsMeanIrregular_cubicBlockOpSeq_iff x).mpr hx⟩

end CubicBlock

end Papers.arxiv_2511_06207
