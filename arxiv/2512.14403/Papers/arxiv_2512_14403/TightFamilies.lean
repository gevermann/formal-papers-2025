module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Papers.arxiv_2512_14403.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_14403.Parallelepiped

/-!
# Tightness Families for Exponential Freiman Dimension

This module formalizes the three upper-bound tightness families from Section 1 of *On
exponential Freiman
dimension* (`arXiv:2512.14403`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_14403.tightFamilyOne`, `tightFamilyOne_expFreimanDim`,
  `tightFamilyOne_card`, `tightFamilyOne_sumset_eq`, `tightFamilyOne_sumset_card`,
  `tightFamilyOne_eq`, `tightFamilyOne_tendsto`: $\{0, 1\}^{d-1} \times [0, N]$.
* `Papers.arxiv_2512_14403.tightFamilyEven`, `tightFamilyEven_expFreimanDim`,
  `tightFamilyEven_card`, `tightFamilyEven_sumset_eq`, `tightFamilyEven_sumset_card`,
  `tightFamilyEven_tendsto`: $\{0, 1\}^{2m} \cup (\{0\}^m \times [0, N]^m)$.
* `Papers.arxiv_2512_14403.tightFamilyOdd`, `tightFamilyOdd_expFreimanDim`,
  `tightFamilyOdd_card`, `tightFamilyOdd_sumset_eq`, `tightFamilyOdd_sumset_card`,
  `tightFamilyOdd_tendsto`: $\{0, 1\}^{2m+1} \cup (\{0\}^m \times \{0, 1\} \times [0, N]^m)$.

## Source correspondence

From `A+A_cubes_arxiv.tex` (Section 1):
* Lines 273, 279--280: `tightFamilyOne` and its invariants.
* Lines 274--275, 281--285: `tightFamilyEven` and its invariants.
* Lines 276--277, 286--296: `tightFamilyOdd` and its invariants.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2512_14403

/-! ### Section 1: Private Cube, Interval, and Sumset Helpers -/

private noncomputable abbrev natIcc (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)

private theorem card_natIcc (N : ℕ) : (natIcc N).card = N + 1 := by
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

private theorem natIcc_subset_of_le {M N : ℕ} (h : M ≤ N) : natIcc M ⊆ natIcc N :=
  Finset.image_subset_image (Finset.range_mono (by omega))

private theorem natIcc_inter (M N : ℕ) : natIcc M ∩ natIcc N = natIcc (min M N) := by
  rcases le_total M N with h | h
  · rw [min_eq_left h, Finset.inter_eq_left.mpr (natIcc_subset_of_le h)]
  · rw [min_eq_right h, Finset.inter_eq_right.mpr (natIcc_subset_of_le h)]

private theorem natIcc_add (M N : ℕ) : natIcc M + natIcc N = natIcc (M + N) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨i + j, by omega, by push_cast; ring⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(min k M : ℕ), ⟨min k M, by omega, rfl⟩, (k - min k M : ℕ),
      ⟨k - min k M, by omega, rfl⟩, ?_⟩
    norm_cast
    omega

private theorem zero_eq_natIcc : ({0} : Finset ℝ) = natIcc 0 := by
  ext x; simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  exact ⟨fun h ↦ ⟨0, by omega, by simp [h]⟩,
    fun ⟨n, hn, hx⟩ ↦ by interval_cases n; simp [← hx]⟩

private theorem zeroOne_eq_natIcc : ({0, 1} : Finset ℝ) = natIcc 1 := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun ⟨n, hn, hx⟩ ↦ ?_⟩
  · rintro (rfl | rfl)
    exacts [⟨0, by omega, by norm_num⟩, ⟨1, by omega, by norm_num⟩]
  · interval_cases n <;> simp [← hx]

private theorem zeroOneTwo_eq_natIcc : ({0, 1, 2} : Finset ℝ) = natIcc 2 := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun ⟨n, hn, hx⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by omega, by norm_num⟩, ⟨1, by omega, by norm_num⟩, ⟨2, by omega, by norm_num⟩]
  · interval_cases n <;> simp [← hx]

private theorem inter_ite_same {α : Type*} [DecidableEq α] (p : Prop) [Decidable p]
    (s a b : Finset α) :
    s ∩ (if p then a else b) = if p then s ∩ a else s ∩ b := by
  split_ifs <;> rfl

private theorem ite_inter_ite_same {α : Type*} [DecidableEq α] (p : Prop) [Decidable p]
    (a b c d : Finset α) :
    (if p then a else b) ∩ (if p then c else d) = if p then a ∩ c else b ∩ d := by
  split_ifs <;> rfl

private theorem piFinset_add_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : ι → Finset ℝ) :
    Fintype.piFinset s + Fintype.piFinset t = Fintype.piFinset fun i ↦ s i + t i := by
  classical
  ext x
  simp only [Finset.mem_add, Fintype.mem_piFinset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro hx
    choose a ha b hb hab using hx
    exact ⟨a, ha, b, hb, funext hab⟩

private theorem union_sum_self {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A B : Finset α) :
    (A ∪ B) + (A ∪ B) = (A + A) ∪ (A + B) ∪ (B + B) := by
  rw [Finset.union_add, Finset.add_union, Finset.add_union, add_comm B A]
  ext x
  simp only [Finset.mem_union]
  tauto

private theorem card_piFinset_two_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → Finset ℝ) :
    (Fintype.piFinset f ∪ Fintype.piFinset g).card +
        (Fintype.piFinset fun i ↦ f i ∩ g i).card =
      (Fintype.piFinset f).card + (Fintype.piFinset g).card := by
  have h := Finset.card_union_add_card_inter (Fintype.piFinset f) (Fintype.piFinset g)
  rwa [← Fintype.piFinset_inter] at h

private theorem card_piFinset_three_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₁ f₂ f₃ : ι → Finset ℝ) (hsub : ∀ i, f₁ i ∩ f₃ i ⊆ f₂ i) :
    ((Fintype.piFinset f₁ ∪ Fintype.piFinset f₂ ∪ Fintype.piFinset f₃).card : ℝ) =
      (Fintype.piFinset f₁).card + (Fintype.piFinset f₂).card + (Fintype.piFinset f₃).card -
        (Fintype.piFinset fun i ↦ f₁ i ∩ f₂ i).card -
        (Fintype.piFinset fun i ↦ f₂ i ∩ f₃ i).card := by
  have h12 := Finset.card_union_add_card_inter (Fintype.piFinset f₁) (Fintype.piFinset f₂)
  have h123 := Finset.card_union_add_card_inter
    (Fintype.piFinset f₁ ∪ Fintype.piFinset f₂) (Fintype.piFinset f₃)
  have hinter : (Fintype.piFinset f₁ ∪ Fintype.piFinset f₂) ∩ Fintype.piFinset f₃ =
      Fintype.piFinset f₂ ∩ Fintype.piFinset f₃ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Fintype.mem_piFinset]
    exact ⟨fun ⟨hx12, hx3⟩ ↦ ⟨hx12.elim (fun hx1 i ↦ hsub i (Finset.mem_inter.mpr ⟨hx1 i, hx3 i⟩))
      id, hx3⟩, fun ⟨hx2, hx3⟩ ↦ ⟨Or.inr hx2, hx3⟩⟩
  rw [hinter, ← Fintype.piFinset_inter] at h123
  rw [← Fintype.piFinset_inter] at h12
  have hr := congrArg (Nat.cast : ℕ → ℝ) (by omega :
    (Fintype.piFinset f₁ ∪ Fintype.piFinset f₂ ∪ Fintype.piFinset f₃).card +
      (Fintype.piFinset fun i ↦ f₁ i ∩ f₂ i).card +
      (Fintype.piFinset fun i ↦ f₂ i ∩ f₃ i).card =
      (Fintype.piFinset f₁).card + (Fintype.piFinset f₂).card + (Fintype.piFinset f₃).card)
  push_cast at hr
  linarith

private theorem expFreimanDim_le_dim {m : ℕ} (A : Finset (Fin m → ℝ)) :
    expFreimanDim A ≤ m := by
  simpa [Module.finrank_pi] using expFreimanDim_le_finrank A

private theorem containsParallelepiped_of_boolCube_subset {m : ℕ} {A : Finset (Fin m → ℝ)}
    (hsub : Fintype.piFinset (fun _ : Fin m ↦ ({0, 1} : Finset ℝ)) ⊆ A) :
    ContainsParallelepiped A m := by
  rw [containsParallelepiped_def]
  refine ⟨0, fun i ↦ Pi.single i (1 : ℝ), ?_, fun ε ↦ hsub ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    simpa [Pi.single_apply] using congrFun hc i
  · rw [Fintype.mem_piFinset]
    intro j
    have hj : (0 + ∑ i : Fin m, ((ε i).val : ℝ) • Pi.single i (1 : ℝ)) j =
        ((ε j).val : ℝ) := by simp [Pi.single_apply]
    rw [hj]
    have hlt := (ε j).2
    rcases (by omega : (ε j).val = 0 ∨ (ε j).val = 1) with h | h <;> simp [h]

private theorem card_piFinset_last {d : ℕ} (hd : 1 ≤ d) (sLast sRest : Finset ℝ) :
    (Fintype.piFinset fun i : Fin d ↦ if i.1 + 1 = d then sLast else sRest).card =
      sRest.card ^ (d - 1) * sLast.card := by
  rw [Fintype.card_piFinset]
  let last : Fin d := ⟨d - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : (if last.1 + 1 = d then sLast else sRest).card = sLast.card := by
    have : last.1 + 1 = d := by dsimp [last]; omega
    simp [this]
  have hrest : ∏ i ∈ Finset.univ.erase last,
      (if i.1 + 1 = d then sLast else sRest).card = sRest.card ^ (d - 1) := by
    have hcongr : ∏ i ∈ Finset.univ.erase last,
        (if i.1 + 1 = d then sLast else sRest).card =
        ∏ _i ∈ Finset.univ.erase last, sRest.card :=
      Finset.prod_congr rfl fun i hi ↦ by
        have : i.1 + 1 ≠ d := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext (by dsimp [last]; omega))
        simp [this]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_univ, Fintype.card_fin]
  rw [hlast, hrest, mul_comm]

private theorem card_filter_lt {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
  trans (Finset.range m).card
  · refine Finset.card_nbij (fun i : Fin n ↦ i.1)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨⟨k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
  · exact Finset.card_range m

private theorem card_piFinset_if_even {m : ℕ} (s₁ s₂ : Finset ℝ) :
    (Fintype.piFinset fun i : Fin (2 * m) ↦ if i.1 < m then s₁ else s₂).card =
      s₁.card ^ m * s₂.card ^ m := by
  rw [Fintype.card_piFinset]
  have hcongr : ∏ i : Fin (2 * m), (if i.1 < m then s₁ else s₂).card =
      ∏ i : Fin (2 * m), if i.1 < m then s₁.card else s₂.card :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m).card = m :=
    card_filter_lt (by omega)
  have h2 : (Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m).card = m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun i ↦ i.1 < m)
    rw [Finset.card_univ, Fintype.card_fin, h1] at hsum
    omega
  rw [h1, h2]

private theorem card_piFinset_if_odd {m : ℕ} (s₁ s₂ s₃ : Finset ℝ) :
    (Fintype.piFinset fun i : Fin (2 * m + 1) ↦
        if i.1 < m then s₁ else if i.1 = m then s₂ else s₃).card =
      s₁.card ^ m * s₂.card * s₃.card ^ m := by
  rw [Fintype.card_piFinset]
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mid)]
  have hmid : (if mid.1 < m then s₁ else if mid.1 = m then s₂ else s₃).card = s₂.card := by
    have hm1 : ¬ mid.1 < m := by dsimp [mid]; omega
    have hm2 : mid.1 = m := rfl
    split_ifs; rfl
  have hrest : ∏ i ∈ Finset.univ.erase mid,
      (if i.1 < m then s₁ else if i.1 = m then s₂ else s₃).card =
      ∏ i ∈ Finset.univ.erase mid, if i.1 < m then s₁.card else s₃.card :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hne : i.1 ≠ m := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      split_ifs <;> simp_all
  rw [hmid, hrest, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : ((Finset.univ.erase mid).filter fun i : Fin (2 * m + 1) ↦ i.1 < m).card = m := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [mid])]
    exact card_filter_lt (by omega)
  have h2 : ((Finset.univ.erase mid).filter fun i : Fin (2 * m + 1) ↦ ¬ i.1 < m).card = m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase mid) (p := fun i : Fin (2 * m + 1) ↦ i.1 < m)
    rw [Finset.card_erase_of_mem (Finset.mem_univ mid), Finset.card_univ, Fintype.card_fin, h1]
      at hsum
    omega
  rw [h1, h2]; ring

private theorem tendsto_add_two_div_add_one :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) / ((N : ℝ) + 1)) Filter.atTop (nhds 1) := by
  have hfun : (fun N : ℕ ↦ ((N : ℝ) + 2) / ((N : ℝ) + 1)) =
      fun N : ℕ ↦ 1 + 1 / ((N : ℝ) + 1) := by
    ext N
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_two_mul_add_one_div_add_one :
    Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / ((N : ℝ) + 1)) Filter.atTop (nhds 2) := by
  have hfun : (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / ((N : ℝ) + 1)) =
      fun N : ℕ ↦ 2 - 1 / ((N : ℝ) + 1) := by
    ext N
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_const_div_add_one_pow (c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ ↦ c / ((N : ℝ) + 1) ^ m) Filter.atTop (nhds 0) := by
  have hfun : (fun N : ℕ ↦ c / ((N : ℝ) + 1) ^ m) =
      fun N : ℕ ↦ c * (1 / ((N : ℝ) + 1)) ^ m := by
    ext N; rw [div_pow, one_pow, mul_one_div]
  rw [hfun]
  have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
  simpa [h0] using (tendsto_const_nhds (x := c)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat.pow m)

private theorem tendsto_rat_pow_div {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ)
    (a₁ a₂ a₃ c₁ b₁ c₂ : ℝ) (hb₁ : b₁ ≠ 0)
    (hf : ∀ᶠ N in Filter.atTop,
      f N = (a₁ * ((N : ℝ) + 2) ^ m + a₂ * (2 * (N : ℝ) + 1) ^ m -
        a₃ * ((N : ℝ) + 2) ^ m + c₁) / (b₁ * ((N : ℝ) + 1) ^ m + c₂)) :
    Filter.Tendsto f Filter.atTop (nhds ((a₁ + a₂ * 2 ^ m - a₃) / b₁)) := by
  have h1 := tendsto_add_two_div_add_one.pow m
  have h2 := tendsto_two_mul_add_one_div_add_one.pow m
  have hnum := (((tendsto_const_nhds (x := a₁)).mul h1).add
    ((tendsto_const_nhds (x := a₂)).mul h2)).sub
    ((tendsto_const_nhds (x := a₃)).mul h1) |>.add
    (tendsto_const_div_add_one_pow c₁ hm)
  have hden := (tendsto_const_nhds (x := b₁)).add (tendsto_const_div_add_one_pow c₂ hm)
  rw [show a₁ * (1 : ℝ) ^ m + a₂ * (2 : ℝ) ^ m - a₃ * (1 : ℝ) ^ m + 0 =
    a₁ + a₂ * (2 : ℝ) ^ m - a₃ by ring] at hnum
  rw [add_zero] at hden
  refine (hnum.div hden hb₁).congr' (hf.mono fun N hN ↦ ?_)
  rw [Pi.div_apply, hN]
  have hpos : ((N : ℝ) + 1) ^ m ≠ 0 := by positivity
  simp only [div_pow]; field_simp

/-! ### Section 2: Tightness Family 1 -/

/-- The first tightness family:
$A = \{0, 1\}^{d-1} \times [0, N] \subset \mathbb{R}^d$. -/
noncomputable def tightFamilyOne (d N : ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun i : Fin d ↦
    if i.1 + 1 = d then (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ) else ({0, 1} : Finset ℝ)

/-- Definitional unfolding of `tightFamilyOne`. -/
theorem tightFamilyOne_def (d N : ℕ) :
    tightFamilyOne d N = Fintype.piFinset fun i : Fin d ↦
      if i.1 + 1 = d then (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)
      else ({0, 1} : Finset ℝ) := by
  rfl

/-- Membership characterization for `tightFamilyOne`. -/
@[simp]
theorem mem_tightFamilyOne_iff (d N : ℕ) (x : Fin d → ℝ) :
    x ∈ tightFamilyOne d N ↔
      ∀ i : Fin d, x i ∈
        if i.1 + 1 = d then (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)
        else ({0, 1} : Finset ℝ) := by
  rw [tightFamilyOne_def, Fintype.mem_piFinset]

/-- For $N \ge 1$, `tightFamilyOne d N` has exponential Freiman dimension $d$. -/
theorem tightFamilyOne_expFreimanDim {d N : ℕ} (hN : 1 ≤ N) :
    expFreimanDim (tightFamilyOne d N) = d := by
  refine le_antisymm (expFreimanDim_le_dim _) ?_
  refine le_expFreimanDim_of_containsParallelepiped (containsParallelepiped_of_boolCube_subset ?_)
  rw [tightFamilyOne_def]
  refine Fintype.piFinset_subset _ _ fun i ↦ ?_
  split_ifs
  · rw [zeroOne_eq_natIcc]; exact natIcc_subset_of_le hN
  · exact Finset.Subset.rfl

/-- For $d \ge 1$, `tightFamilyOne d N` has cardinality $2^{d - 1}(N + 1)$. -/
theorem tightFamilyOne_card {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (tightFamilyOne d N).card = 2 ^ (d - 1) * (N + 1) := by
  rw [tightFamilyOne_def, card_piFinset_last hd, zeroOne_eq_natIcc, card_natIcc, card_natIcc]

/-- Sumset formula for `tightFamilyOne d N`: $A + A = \{0, 1, 2\}^{d - 1} \times [0, 2N]$. -/
theorem tightFamilyOne_sumset_eq (d N : ℕ) :
    tightFamilyOne d N + tightFamilyOne d N =
      Fintype.piFinset fun i : Fin d ↦
        if i.1 + 1 = d then (Finset.range (2 * N + 1)).image (Nat.cast : ℕ → ℝ)
        else ({0, 1, 2} : Finset ℝ) := by
  rw [tightFamilyOne_def, piFinset_add_piFinset]
  congr 1; ext1 i; split_ifs
  · simpa [two_mul] using natIcc_add N N
  · rw [zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc, natIcc_add]

/-- For $d \ge 1$, $|A + A| = 3^{d - 1}(2N + 1)$ for $A = \{0, 1\}^{d - 1} \times [0, N]$. -/
theorem tightFamilyOne_sumset_card {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (tightFamilyOne d N + tightFamilyOne d N).card = 3 ^ (d - 1) * (2 * N + 1) := by
  rw [tightFamilyOne_sumset_eq, card_piFinset_last hd, zeroOneTwo_eq_natIcc,
    card_natIcc, card_natIcc]

/-- For $1 \le d \le 5$, `tightFamilyOne d N` achieves exact equality in Theorem 1.1:
$|A + A| = C_d(|A| - 2^d) + 3^d$. -/
theorem tightFamilyOne_eq {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (N : ℕ) :
    ((tightFamilyOne d N + tightFamilyOne d N).card : ℝ) =
      expFreimanConst d * ((tightFamilyOne d N).card - 2 ^ d) + 3 ^ d := by
  rw [tightFamilyOne_sumset_card hd1 N, tightFamilyOne_card hd1 N, expFreimanConst_of_le_five hd5]
  push_cast
  have hpow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  have hpow3 : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  have h32 : ((3 : ℝ) / 2) ^ (d - 1) * (2 : ℝ) ^ (d - 1) = (3 : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; norm_num
  rw [hpow2, hpow3, ← h32]
  ring

/-- Asymptotic doubling limit for `tightFamilyOne d N`: $|A + A| / |A| \to 2(3/2)^{d - 1}$
as $N \to \infty$. -/
theorem tightFamilyOne_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((tightFamilyOne d N + tightFamilyOne d N).card : ℝ) /
        (tightFamilyOne d N).card)
      Filter.atTop (nhds (2 * ((3 : ℝ) / 2) ^ (d - 1))) := by
  have hfun : (fun N : ℕ ↦ ((tightFamilyOne d N + tightFamilyOne d N).card : ℝ) /
        (tightFamilyOne d N).card) =
      fun N : ℕ ↦ ((3 : ℝ) / 2) ^ (d - 1) * ((2 * (N : ℝ) + 1) / ((N : ℝ) + 1)) := by
    ext N; rw [tightFamilyOne_sumset_card hd N, tightFamilyOne_card hd N]
    push_cast; rw [div_pow, mul_div_mul_comm]
  rw [hfun, mul_comm 2]
  exact (tendsto_const_nhds (x := ((3 : ℝ) / 2) ^ (d - 1))).mul
    tendsto_two_mul_add_one_div_add_one

/-! ### Section 3: Tightness Family 2 -/

/-- The even-dimension tightness family:
$A = \{0, 1\}^{2m} \cup (\{0\}^m \times [0, N]^m) \subset \mathbb{R}^{2m}$. -/
noncomputable def tightFamilyEven (m N : ℕ) : Finset (Fin (2 * m) → ℝ) :=
  Fintype.piFinset (fun _ : Fin (2 * m) ↦ ({0, 1} : Finset ℝ)) ∪
    Fintype.piFinset (fun i : Fin (2 * m) ↦
      if i.1 < m then ({0} : Finset ℝ) else (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ))

/-- Definitional unfolding of `tightFamilyEven`. -/
theorem tightFamilyEven_def (m N : ℕ) :
    tightFamilyEven m N =
      Fintype.piFinset (fun _ : Fin (2 * m) ↦ ({0, 1} : Finset ℝ)) ∪
        Fintype.piFinset (fun i : Fin (2 * m) ↦
          if i.1 < m then ({0} : Finset ℝ)
          else (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)) := by
  rfl

/-- Membership characterization for `tightFamilyEven`. -/
@[simp]
theorem mem_tightFamilyEven_iff (m N : ℕ) (x : Fin (2 * m) → ℝ) :
    x ∈ tightFamilyEven m N ↔
      (∀ i : Fin (2 * m), x i ∈ ({0, 1} : Finset ℝ)) ∨
        (∀ i : Fin (2 * m), x i ∈
          if i.1 < m then ({0} : Finset ℝ)
          else (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)) := by
  rw [tightFamilyEven_def, Finset.mem_union, Fintype.mem_piFinset, Fintype.mem_piFinset]

/-- `tightFamilyEven m N` has exponential Freiman dimension $2m$. -/
theorem tightFamilyEven_expFreimanDim (m N : ℕ) :
    expFreimanDim (tightFamilyEven m N) = 2 * m := by
  refine le_antisymm (expFreimanDim_le_dim _) ?_
  refine le_expFreimanDim_of_containsParallelepiped (containsParallelepiped_of_boolCube_subset ?_)
  rw [tightFamilyEven_def]
  exact Finset.subset_union_left

/-- For $N \ge 1$, `tightFamilyEven m N` has cardinality $(N + 1)^m + 2^{2m} - 2^m$. -/
theorem tightFamilyEven_card {m N : ℕ} (hN : 1 ≤ N) :
    (tightFamilyEven m N).card = (N + 1) ^ m + 2 ^ (2 * m) - 2 ^ m := by
  have h := card_piFinset_two_union (fun _ : Fin (2 * m) ↦ ({0, 1} : Finset ℝ))
    (fun i : Fin (2 * m) ↦ if i.1 < m then ({0} : Finset ℝ) else natIcc N)
  rw [← tightFamilyEven_def, zero_eq_natIcc, zeroOne_eq_natIcc] at h
  simp only [inter_ite_same, natIcc_inter, show min 1 0 = 0 by omega,
    show min 1 N = 1 by omega] at h
  rw [card_piFinset_if_even, card_piFinset_if_even, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simp only [card_natIcc, Nat.zero_add, show 1 + 1 = 2 by rfl, one_pow, one_mul] at h
  omega

/-- Sumset formula for `tightFamilyEven m N`:
$A + A = \{0, 1, 2\}^{2m} \cup (\{0, 1\}^m \times [0, N + 1]^m) \cup
(\{0\}^m \times [0, 2N]^m)$. -/
theorem tightFamilyEven_sumset_eq (m N : ℕ) :
    tightFamilyEven m N + tightFamilyEven m N =
      Fintype.piFinset (fun _ : Fin (2 * m) ↦ ({0, 1, 2} : Finset ℝ)) ∪
        Fintype.piFinset (fun i : Fin (2 * m) ↦
          if i.1 < m then ({0, 1} : Finset ℝ)
          else (Finset.range (N + 2)).image (Nat.cast : ℕ → ℝ)) ∪
        Fintype.piFinset (fun i : Fin (2 * m) ↦
          if i.1 < m then ({0} : Finset ℝ)
          else (Finset.range (2 * N + 1)).image (Nat.cast : ℕ → ℝ)) := by
  rw [tightFamilyEven_def, union_sum_self,
    piFinset_add_piFinset, piFinset_add_piFinset, piFinset_add_piFinset]
  congr 2
  · congr 1; ext1 _
    rw [zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc, natIcc_add]
  · congr 1; ext1 i; split_ifs
    · rw [zeroOne_eq_natIcc, zero_eq_natIcc, natIcc_add]
    · rw [zeroOne_eq_natIcc, natIcc_add, show 1 + N = N + 1 by omega]
  · ext1 i; split_ifs
    · simp
    · simpa [two_mul] using natIcc_add N N

/-- For $N \ge 1$, exact sumset cardinality of `tightFamilyEven m N`:
$|A + A| = 2^m (N + 2)^m + (2N + 1)^m - (N + 2)^m + (3^{2m} - 6^m)$. -/
theorem tightFamilyEven_sumset_card {m N : ℕ} (hN : 1 ≤ N) :
    ((tightFamilyEven m N + tightFamilyEven m N).card : ℝ) =
      (2 : ℝ) ^ m * (N + 2) ^ m + (2 * N + 1) ^ m - (N + 2) ^ m +
        ((3 : ℝ) ^ (2 * m) - (6 : ℝ) ^ m) := by
  rw [tightFamilyEven_sumset_eq, card_piFinset_three_union]
  · rw [zero_eq_natIcc, zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc]
    simp only [ite_inter_ite_same]
    simp only [inter_ite_same, natIcc_inter,
      show min 2 1 = 1 by omega, show min 2 (N + 1) = 2 by omega,
      show min 1 0 = 0 by omega, show min (N + 1) (2 * N) = N + 1 by omega]
    rw [card_piFinset_if_even, card_piFinset_if_even, card_piFinset_if_even,
      card_piFinset_if_even, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simp only [card_natIcc, Nat.zero_add, show 1 + 1 = 2 by rfl, show 2 + 1 = 3 by rfl,
      one_pow, one_mul]
    push_cast
    have h6 : (2 : ℝ) ^ m * (3 : ℝ) ^ m = (6 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rw [h6]; ring
  · intro i; split_ifs
    · intro x hx; simp only [Finset.mem_inter, Finset.mem_singleton] at hx; simp [hx.2]
    · rw [zeroOneTwo_eq_natIcc]
      intro x hx; exact natIcc_subset_of_le (by omega) (Finset.mem_inter.mp hx).1

/-- Asymptotic doubling limit for `tightFamilyEven m N`: $|A + A| / |A| \to 2 \cdot 2^m - 1$
as $N \to \infty$. -/
theorem tightFamilyEven_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((tightFamilyEven m N + tightFamilyEven m N).card : ℝ) /
        (tightFamilyEven m N).card)
      Filter.atTop (nhds (2 * (2 : ℝ) ^ m - 1)) := by
  have hlim := tendsto_rat_pow_div hm
    (fun N : ℕ ↦ ((tightFamilyEven m N + tightFamilyEven m N).card : ℝ) /
      (tightFamilyEven m N).card)
    ((2 : ℝ) ^ m) 1 1 ((3 : ℝ) ^ (2 * m) - (6 : ℝ) ^ m)
    1 ((2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ m) one_ne_zero ?_
  · rwa [show ((2 : ℝ) ^ m + 1 * (2 : ℝ) ^ m - 1) / 1 = 2 * (2 : ℝ) ^ m - 1 by ring] at hlim
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    rw [tightFamilyEven_sumset_card hN, tightFamilyEven_card hN, Nat.cast_sub
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * m)) (Nat.le_add_left _ _))]
    push_cast; ring

/-! ### Section 4: Tightness Family 3 -/

/-- The odd-dimension tightness family:
$A = \{0, 1\}^{2m + 1} \cup (\{0\}^m \times \{0, 1\} \times [0, N]^m) \subset
\mathbb{R}^{2m + 1}$. -/
noncomputable def tightFamilyOdd (m N : ℕ) : Finset (Fin (2 * m + 1) → ℝ) :=
  Fintype.piFinset (fun _ : Fin (2 * m + 1) ↦ ({0, 1} : Finset ℝ)) ∪
    Fintype.piFinset (fun i : Fin (2 * m + 1) ↦
      if i.1 < m then ({0} : Finset ℝ)
      else if i.1 = m then ({0, 1} : Finset ℝ)
      else (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ))

/-- Definitional unfolding of `tightFamilyOdd`. -/
theorem tightFamilyOdd_def (m N : ℕ) :
    tightFamilyOdd m N =
      Fintype.piFinset (fun _ : Fin (2 * m + 1) ↦ ({0, 1} : Finset ℝ)) ∪
        Fintype.piFinset (fun i : Fin (2 * m + 1) ↦
          if i.1 < m then ({0} : Finset ℝ)
          else if i.1 = m then ({0, 1} : Finset ℝ)
          else (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)) := by
  rfl

/-- Membership characterization for `tightFamilyOdd`. -/
@[simp]
theorem mem_tightFamilyOdd_iff (m N : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    x ∈ tightFamilyOdd m N ↔
      (∀ i : Fin (2 * m + 1), x i ∈ ({0, 1} : Finset ℝ)) ∨
        (∀ i : Fin (2 * m + 1), x i ∈
          if i.1 < m then ({0} : Finset ℝ)
          else if i.1 = m then ({0, 1} : Finset ℝ)
          else (Finset.range (N + 1)).image (Nat.cast : ℕ → ℝ)) := by
  rw [tightFamilyOdd_def, Finset.mem_union, Fintype.mem_piFinset, Fintype.mem_piFinset]

/-- `tightFamilyOdd m N` has exponential Freiman dimension $2m + 1$. -/
theorem tightFamilyOdd_expFreimanDim (m N : ℕ) :
    expFreimanDim (tightFamilyOdd m N) = 2 * m + 1 := by
  refine le_antisymm (expFreimanDim_le_dim _) ?_
  refine le_expFreimanDim_of_containsParallelepiped (containsParallelepiped_of_boolCube_subset ?_)
  rw [tightFamilyOdd_def]
  exact Finset.subset_union_left

/-- For $N \ge 1$, `tightFamilyOdd m N` has cardinality $2(N + 1)^m + 2^{2m + 1} - 2^{m + 1}$. -/
theorem tightFamilyOdd_card {m N : ℕ} (hN : 1 ≤ N) :
    (tightFamilyOdd m N).card = 2 * (N + 1) ^ m + 2 ^ (2 * m + 1) - 2 ^ (m + 1) := by
  have h := card_piFinset_two_union (fun _ : Fin (2 * m + 1) ↦ ({0, 1} : Finset ℝ))
    (fun i : Fin (2 * m + 1) ↦
      if i.1 < m then ({0} : Finset ℝ) else if i.1 = m then ({0, 1} : Finset ℝ) else natIcc N)
  rw [← tightFamilyOdd_def, zero_eq_natIcc, zeroOne_eq_natIcc] at h
  simp only [inter_ite_same, natIcc_inter, show min 1 0 = 0 by omega,
    show min 1 1 = 1 by omega, show min 1 N = 1 by omega] at h
  rw [card_piFinset_if_odd, card_piFinset_if_odd, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simp only [card_natIcc, Nat.zero_add, show 1 + 1 = 2 by rfl, one_pow, one_mul] at h
  have hpow : 2 ^ m * 2 = 2 ^ (m + 1) := by rw [pow_succ]
  omega

/-- Sumset formula for `tightFamilyOdd m N`. -/
theorem tightFamilyOdd_sumset_eq (m N : ℕ) :
    tightFamilyOdd m N + tightFamilyOdd m N =
      Fintype.piFinset (fun _ : Fin (2 * m + 1) ↦ ({0, 1, 2} : Finset ℝ)) ∪
        Fintype.piFinset (fun i : Fin (2 * m + 1) ↦
          if i.1 < m then ({0, 1} : Finset ℝ)
          else if i.1 = m then ({0, 1, 2} : Finset ℝ)
          else (Finset.range (N + 2)).image (Nat.cast : ℕ → ℝ)) ∪
        Fintype.piFinset (fun i : Fin (2 * m + 1) ↦
          if i.1 < m then ({0} : Finset ℝ)
          else if i.1 = m then ({0, 1, 2} : Finset ℝ)
          else (Finset.range (2 * N + 1)).image (Nat.cast : ℕ → ℝ)) := by
  rw [tightFamilyOdd_def, union_sum_self,
    piFinset_add_piFinset, piFinset_add_piFinset, piFinset_add_piFinset]
  congr 2
  · congr 1; ext1 _
    rw [zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc, natIcc_add]
  · congr 1; ext1 i; split_ifs
    · rw [zeroOne_eq_natIcc, zero_eq_natIcc, natIcc_add]
    · rw [zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc, natIcc_add]
    · rw [zeroOne_eq_natIcc, natIcc_add, show 1 + N = N + 1 by omega]
  · ext1 i; split_ifs
    · simp
    · rw [zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc, natIcc_add]
    · simpa [two_mul] using natIcc_add N N

/-- For $N \ge 1$, exact sumset cardinality of `tightFamilyOdd m N`:
$|A + A| = 3 \cdot 2^m (N + 2)^m + 3(2N + 1)^m - 3(N + 2)^m + (3^{2m + 1} - 3 \cdot 6^m)$. -/
theorem tightFamilyOdd_sumset_card {m N : ℕ} (hN : 1 ≤ N) :
    ((tightFamilyOdd m N + tightFamilyOdd m N).card : ℝ) =
      3 * (2 : ℝ) ^ m * (N + 2) ^ m + 3 * (2 * N + 1) ^ m - 3 * (N + 2) ^ m +
        ((3 : ℝ) ^ (2 * m + 1) - 3 * (6 : ℝ) ^ m) := by
  rw [tightFamilyOdd_sumset_eq, card_piFinset_three_union]
  · rw [zero_eq_natIcc, zeroOne_eq_natIcc, zeroOneTwo_eq_natIcc]
    simp only [ite_inter_ite_same]
    simp only [inter_ite_same, natIcc_inter,
      show min 2 1 = 1 by omega, show min 2 2 = 2 by omega, show min 2 (N + 1) = 2 by omega,
      show min 1 0 = 0 by omega, show min (N + 1) (2 * N) = N + 1 by omega]
    rw [card_piFinset_if_odd, card_piFinset_if_odd, card_piFinset_if_odd,
      card_piFinset_if_odd, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simp only [card_natIcc, Nat.zero_add, show 1 + 1 = 2 by rfl, show 2 + 1 = 3 by rfl,
      one_pow, one_mul]
    push_cast
    have h6 : (6 : ℝ) ^ m = (2 : ℝ) ^ m * (3 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rw [h6]; ring
  · intro i; split_ifs
    · intro x hx; simp only [Finset.mem_inter, Finset.mem_singleton] at hx; simp [hx.2]
    · intro x hx; exact (Finset.mem_inter.mp hx).1
    · rw [zeroOneTwo_eq_natIcc]
      intro x hx; exact natIcc_subset_of_le (by omega) (Finset.mem_inter.mp hx).1

/-- Asymptotic doubling limit for `tightFamilyOdd m N`: $|A + A| / |A| \to 3 \cdot 2^m - 3/2$
as $N \to \infty$. -/
theorem tightFamilyOdd_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((tightFamilyOdd m N + tightFamilyOdd m N).card : ℝ) /
        (tightFamilyOdd m N).card)
      Filter.atTop (nhds (3 * (2 : ℝ) ^ m - 3 / 2)) := by
  have hlim := tendsto_rat_pow_div hm
    (fun N : ℕ ↦ ((tightFamilyOdd m N + tightFamilyOdd m N).card : ℝ) /
      (tightFamilyOdd m N).card)
    (3 * (2 : ℝ) ^ m) 3 3 ((3 : ℝ) ^ (2 * m + 1) - 3 * (6 : ℝ) ^ m)
    2 ((2 : ℝ) ^ (2 * m + 1) - (2 : ℝ) ^ (m + 1)) (by norm_num) ?_
  · rwa [show (3 * (2 : ℝ) ^ m + 3 * (2 : ℝ) ^ m - 3) / 2 =
      3 * (2 : ℝ) ^ m - 3 / 2 by ring] at hlim
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    rw [tightFamilyOdd_sumset_card hN, tightFamilyOdd_card hN, Nat.cast_sub
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ 2 * m + 1))
        (Nat.le_add_left _ _))]
    push_cast; ring

end Papers.arxiv_2512_14403
