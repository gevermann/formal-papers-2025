module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Multiset Density and Periodic Covering Criteria for Dimension Sequences

Formalizes the sequence-level multiset density theory, bounded-error and 12-periodic linear
density formulas, the finite-window covering criterion (Lemma 4.1), and the
bijective closed-form sequence helpers for Corollary 1.4 from Erick Ross,
*Dimension sequences of modular forms* (`arXiv:2507.12340v1`,
`main.tex`).

`Papers.arxiv_2507_12340.HasMultisetDensity.finite_le` guards `Set.ncard` so Mathlib's `0`
default on infinite sets never yields spurious density `0`
(`Papers.arxiv_2507_12340.not_hasMultisetDensity_const`).

## Main declarations

- **Multiset density**: `Papers.arxiv_2507_12340.HasMultisetDensity`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_def`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_iff`,
  `Papers.arxiv_2507_12340.HasMultisetDensity.unique`,
  `Papers.arxiv_2507_12340.HasMultisetDensity.nonneg`,
  `Papers.arxiv_2507_12340.HasMultisetDensity.congr_ici_one`,
  `Papers.arxiv_2507_12340.not_hasMultisetDensity_const`.
- **Surjectivity and unique attainment**:
  `Papers.arxiv_2507_12340.HasMultisetDensity.one_le_of_forall_exists`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_one_of_forall_existsUnique`,
  `Papers.arxiv_2507_12340.sub_one_sub_neg_one_pow_nonneg`,
  `Papers.arxiv_2507_12340.sub_one_add_neg_one_pow_add_delta_nonneg`,
  `Papers.arxiv_2507_12340.forall_existsUnique_sub_one`,
  `Papers.arxiv_2507_12340.forall_existsUnique_sub_one_sub_neg_one_pow`,
  `Papers.arxiv_2507_12340.forall_existsUnique_sub_one_add_neg_one_pow_add_delta`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_sub_one`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_sub_one_sub_neg_one_pow`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_sub_one_add_neg_one_pow_add_delta`.
- **Linear-plus-bounded / periodic density**:
  `Papers.arxiv_2507_12340.hasMultisetDensity_of_linear_add_bounded`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_of_linear_add_periodic`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_of_linear_add_periodic_rat`.
- **Periodic covering (Lemma 4.1) and computable checks**:
  `Papers.arxiv_2507_12340.forall_exists_eq_iff_Icc_of_linear_add_periodic`,
  `Papers.arxiv_2507_12340.forall_exists_eq_iff_Icc_of_linear_add_periodic_rat`,
  `Papers.arxiv_2507_12340.two_mul_le_of_forall_exists_eq`,
  `Papers.arxiv_2507_12340.two_mul_le_of_forall_exists_eq_rat`,
  `Papers.arxiv_2507_12340.le_twelve_mul_of_forall_exists_eq`,
  `Papers.arxiv_2507_12340.le_twelve_mul_of_forall_exists_eq_rat`,
  `Papers.arxiv_2507_12340.forall_lt_two_mul_exists_Icc_eq_iff_all_any`,
  `Papers.arxiv_2507_12340.forall_exists_eq_iff_all_any_of_linear_add_periodic_rat`.

## Source correspondence

- `main.tex` (`arXiv:2507.12340v1`, lines 177–186, 432–436):
  `Papers.arxiv_2507_12340.HasMultisetDensity`,
  `Papers.arxiv_2507_12340.HasMultisetDensity.one_le_of_forall_exists`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_of_linear_add_bounded`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_of_linear_add_periodic_rat`.
- Lemma 4.1 (lines 381–400):
  `Papers.arxiv_2507_12340.forall_exists_eq_iff_Icc_of_linear_add_periodic`,
  `Papers.arxiv_2507_12340.forall_exists_eq_iff_Icc_of_linear_add_periodic_rat`,
  `Papers.arxiv_2507_12340.two_mul_le_of_forall_exists_eq`,
  `Papers.arxiv_2507_12340.forall_lt_two_mul_exists_Icc_eq_iff_all_any`.
- Corollary 1.4 (lines 188–190, 524–562):
  `Papers.arxiv_2507_12340.hasMultisetDensity_one_of_forall_existsUnique`,
  `Papers.arxiv_2507_12340.forall_existsUnique_sub_one`,
  `Papers.arxiv_2507_12340.forall_existsUnique_sub_one_sub_neg_one_pow`,
  `Papers.arxiv_2507_12340.forall_existsUnique_sub_one_add_neg_one_pow_add_delta`.
-/

public section

namespace Papers.arxiv_2507_12340

/-! ### Multiset density of positive-indexed natural-number sequences -/

/-- A positive-indexed sequence `{α_k}_{k ≥ 1}` of natural numbers has multiset density `ρ`
when every real threshold bounds only finitely many terms `α_k` (`k ≥ 1`) and
`#{k ≥ 1 : α_k ≤ x} / x → ρ` as `x → ∞`. -/
structure HasMultisetDensity (α : ℕ → ℕ) (ρ : ℝ) : Prop where
  /-- Every real threshold bounds only finitely many positive-index terms. -/
  finite_le : ∀ x : ℝ, {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.Finite
  /-- The counting ratio `#{k ≥ 1 : α_k ≤ x} / x` tends to `ρ` as `x → ∞`. -/
  tendsto_ncard_div :
    Filter.Tendsto
      (fun x : ℝ ↦ ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) / x)
      Filter.atTop (nhds ρ)

/-- Explicit unfolding of `HasMultisetDensity` into finiteness of sublevel sets and convergence of
the counting ratio. -/
theorem hasMultisetDensity_def (α : ℕ → ℕ) (ρ : ℝ) :
    HasMultisetDensity α ρ ↔
      (∀ x : ℝ, {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.Finite) ∧
        Filter.Tendsto
          (fun x : ℝ ↦ ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) / x)
          Filter.atTop (nhds ρ) := by
  exact ⟨fun h ↦ ⟨h.finite_le, h.tendsto_ncard_div⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Characterization of `HasMultisetDensity α ρ` via finiteness of sublevel sets and convergence of
the counting ratio. -/
@[grind =]
theorem hasMultisetDensity_iff {α : ℕ → ℕ} {ρ : ℝ} :
    HasMultisetDensity α ρ ↔
      (∀ x : ℝ, {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.Finite) ∧
        Filter.Tendsto
          (fun x : ℝ ↦ ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) / x)
          Filter.atTop (nhds ρ) :=
  hasMultisetDensity_def α ρ

/-- The multiset density of a positive-indexed sequence is unique whenever it exists. -/
theorem HasMultisetDensity.unique {α : ℕ → ℕ} {ρ₁ ρ₂ : ℝ}
    (h₁ : HasMultisetDensity α ρ₁) (h₂ : HasMultisetDensity α ρ₂) :
    ρ₁ = ρ₂ :=
  tendsto_nhds_unique h₁.tendsto_ncard_div h₂.tendsto_ncard_div

/-- Any multiset density of a positive-indexed natural-number sequence is nonnegative. -/
theorem HasMultisetDensity.nonneg {α : ℕ → ℕ} {ρ : ℝ} (h : HasMultisetDensity α ρ) :
    0 ≤ ρ := by
  refine ge_of_tendsto h.tendsto_ncard_div ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  positivity

/-- Multiset density depends only on the values of the sequence at positive indices `k ≥ 1`. -/
theorem HasMultisetDensity.congr_ici_one {α β : ℕ → ℕ} {ρ : ℝ}
    (h : ∀ k ≥ 1, α k = β k) :
    HasMultisetDensity α ρ ↔ HasMultisetDensity β ρ := by
  have hset : ∀ x : ℝ,
      {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x} = {k : ℕ | 1 ≤ k ∧ (β k : ℝ) ≤ x} := fun x ↦
    Set.ext fun k ↦ and_congr_right fun hk ↦ by rw [h k hk]
  simp only [hasMultisetDensity_iff, hset]

/-- No constant sequence admits a multiset density, confirming that `HasMultisetDensity.finite_le`
rules out spurious density `0` from `Set.ncard` on infinite sublevel sets. -/
@[simp]
theorem not_hasMultisetDensity_const (c : ℕ) (ρ : ℝ) :
    ¬ HasMultisetDensity (fun _ ↦ c) ρ := by
  intro h
  have hfin := h.finite_le (c : ℝ)
  have heq : {k : ℕ | 1 ≤ k ∧ (c : ℝ) ≤ (c : ℝ)} = Set.Ici 1 := by ext k; simp
  exact Set.Ici_infinite 1 (heq ▸ hfin)

/-! ### Surjectivity, unique attainment, and closed-form bijections -/

/-- Any positive-indexed sequence `{α_k}_{k ≥ 1}` with multiset density `ρ` that takes on every
natural number satisfies `1 ≤ ρ`. -/
theorem HasMultisetDensity.one_le_of_forall_exists {α : ℕ → ℕ} {ρ : ℝ}
    (h : HasMultisetDensity α ρ) (hsurj : ∀ n : ℕ, ∃ k ≥ 1, α k = n) :
    1 ≤ ρ := by
  choose g hg₁ hgα using hsurj
  have hginj : Function.Injective g := fun m n hmn ↦ by rw [← hgα m, hmn, hgα n]
  refine ge_of_tendsto h.tendsto_ncard_div ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hsub : g '' (Finset.Iic ⌊x⌋₊ : Set ℕ) ⊆ {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x} := by
    rintro _ ⟨n, hn, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Iic] at hn
    exact ⟨hg₁ n, (hgα n).symm ▸ (Nat.cast_le.mpr hn).trans (Nat.floor_le hx.le)⟩
  have hcard : ⌊x⌋₊ + 1 ≤ {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard := by
    have himg : (g '' (Finset.Iic ⌊x⌋₊ : Set ℕ)).ncard = ⌊x⌋₊ + 1 := by
      rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset, Nat.card_Iic]
    exact himg ▸ Set.ncard_le_ncard hsub (h.finite_le x)
  have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hcast : (⌊x⌋₊ : ℝ) + 1 ≤ ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) := by
    exact_mod_cast hcard
  exact (one_le_div hx).mpr (by linarith)

/-- Any positive-indexed sequence `{α_k}_{k ≥ 1}` that takes on every natural number uniquely
has multiset density `1`. -/
theorem hasMultisetDensity_one_of_forall_existsUnique {α : ℕ → ℕ}
    (h : ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧ α k = n) :
    HasMultisetDensity α 1 := by
  choose g hg hu using h
  have hg₁ : ∀ n : ℕ, 1 ≤ g n := fun n ↦ (hg n).1
  have hgα : ∀ n : ℕ, α (g n) = n := fun n ↦ (hg n).2
  have hginj : Function.Injective g := fun m n hmn ↦ by rw [← hgα m, hmn, hgα n]
  have hset_nonneg : ∀ {x : ℝ}, 0 ≤ x →
      {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x} = g '' (Finset.Iic ⌊x⌋₊ : Set ℕ) := by
    intro x hx
    ext k
    constructor
    · rintro ⟨hk₁, hkα⟩
      exact ⟨α k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.le_floor hkα)),
        (hu (α k) k ⟨hk₁, rfl⟩).symm⟩
    · rintro ⟨n, hn, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Iic] at hn
      exact ⟨hg₁ n, (hgα n).symm ▸ (Nat.cast_le.mpr hn).trans (Nat.floor_le hx)⟩
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : 0 ≤ x
    · rw [hset_nonneg hx]
      exact (Finset.Iic ⌊x⌋₊).finite_toSet.image g
    · refine Set.finite_empty.subset ?_
      rintro k ⟨-, hkα⟩
      have hnonneg : (0 : ℝ) ≤ (α k : ℝ) := Nat.cast_nonneg _
      linarith
  · have hlower : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    have hupper : Filter.Tendsto (fun x : ℝ ↦ 1 + x⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hset_nonneg hx.le, Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset,
        Nat.card_Iic, Nat.cast_add, Nat.cast_one, one_le_div hx]
      exact (Nat.lt_floor_add_one x).le
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hset_nonneg hx.le, Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset,
        Nat.card_Iic, Nat.cast_add, Nat.cast_one, add_div, one_div]
      gcongr
      exact (div_le_one hx).mpr (Nat.floor_le hx.le)

/-- For every `k ≥ 1`, the integer `(k : ℤ) - 1 - (-1 : ℤ) ^ k` is nonnegative, so `Int.toNat`
evaluates without truncation. -/
theorem sub_one_sub_neg_one_pow_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (k : ℤ) - 1 - (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · rw [hk_ev.neg_one_pow]; obtain ⟨m, rfl⟩ := hk_ev; omega
  · rw [hk_od.neg_one_pow]; omega

/-- For every `k : ℕ`, the integer `(k : ℤ) - 1 + (-1 : ℤ) ^ k + (if k = 1 then 1 else 0)` is
nonnegative, so `Int.toNat` evaluates without truncation. -/
theorem sub_one_add_neg_one_pow_add_delta_nonneg (k : ℕ) :
    0 ≤ (k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0 := by
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · rw [hk_ev.neg_one_pow]; split_ifs <;> omega
  · rw [hk_od.neg_one_pow]; obtain ⟨m, rfl⟩ := hk_od; split_ifs <;> omega

/-- The sequence `{k - 1}_{k ≥ 1}` takes on every natural number uniquely. -/
theorem forall_existsUnique_sub_one :
    ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧ k - 1 = n := fun n ↦
  ⟨n + 1, ⟨by omega, by omega⟩, fun _ ⟨_, _⟩ ↦ by omega⟩

private lemma sub_one_sub_neg_one_pow_eq_iff {k n : ℕ} :
    (1 ≤ k ∧ Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k) = n) ↔
      k = if n % 2 = 0 then n + 2 else n := by
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · rw [hk_ev.neg_one_pow]; obtain ⟨j, rfl⟩ := hk_ev; split_ifs <;> omega
  · rw [hk_od.neg_one_pow]; obtain ⟨j, rfl⟩ := hk_od; split_ifs <;> omega

/-- The sequence `{k - 1 - (-1)^k}_{k ≥ 1}` takes on every natural number uniquely. -/
theorem forall_existsUnique_sub_one_sub_neg_one_pow :
    ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧ Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k) = n := by
  intro n
  simp_rw [sub_one_sub_neg_one_pow_eq_iff]
  exact existsUnique_eq

private lemma sub_one_add_neg_one_pow_add_delta_eq_iff {k n : ℕ} :
    (1 ≤ k ∧ Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0) = n) ↔
      k = if n = 0 then 1 else if n % 2 = 0 then n else n + 2 := by
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · rw [hk_ev.neg_one_pow]; obtain ⟨j, rfl⟩ := hk_ev; split_ifs <;> omega
  · rw [hk_od.neg_one_pow]; obtain ⟨j, rfl⟩ := hk_od; split_ifs <;> omega

/-- The sequence `{k - 1 + (-1)^k + δ_{k, 1}}_{k ≥ 1}` takes on every natural number uniquely. -/
theorem forall_existsUnique_sub_one_add_neg_one_pow_add_delta :
    ∀ n : ℕ, ∃! k : ℕ,
      1 ≤ k ∧ Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0) = n := by
  intro n
  simp_rw [sub_one_add_neg_one_pow_add_delta_eq_iff]
  exact existsUnique_eq

/-- The sequence `{k - 1}_{k ≥ 1}` has multiset density `1`. -/
theorem hasMultisetDensity_sub_one :
    HasMultisetDensity (fun k ↦ k - 1) 1 :=
  hasMultisetDensity_one_of_forall_existsUnique forall_existsUnique_sub_one

/-- The sequence `{k - 1 - (-1)^k}_{k ≥ 1}` has multiset density `1`. -/
theorem hasMultisetDensity_sub_one_sub_neg_one_pow :
    HasMultisetDensity (fun k ↦ Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k)) 1 :=
  hasMultisetDensity_one_of_forall_existsUnique forall_existsUnique_sub_one_sub_neg_one_pow

/-- The sequence `{k - 1 + (-1)^k + δ_{k, 1}}_{k ≥ 1}` has multiset density `1`. -/
theorem hasMultisetDensity_sub_one_add_neg_one_pow_add_delta :
    HasMultisetDensity
      (fun k ↦ Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0)) 1 :=
  hasMultisetDensity_one_of_forall_existsUnique
    forall_existsUnique_sub_one_add_neg_one_pow_add_delta

/-! ### Multiset density of linear-plus-bounded and linear-plus-periodic sequences -/

private lemma periodic_add_twelve_mul {β : Type*} {c : ℕ → β}
    (hc : ∀ k ≥ 2, c (k + 12) = c k) {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    c (k + 12 * t) = c k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : k + 12 * (t + 1) = (k + 12 * t) + 12 := by omega
    rw [hstep, hc (k + 12 * t) (by omega), ih]

private lemma exists_abs_le_of_periodic_twelve {c : ℕ → ℝ}
    (hc : ∀ k ≥ 2, c (k + 12) = c k) :
    ∃ C : ℝ, ∀ k ≥ 2, |c k| ≤ C := by
  refine ⟨(Finset.Icc 2 13).sup' ⟨2, by simp⟩ fun j ↦ |c j|, fun k hk ↦ ?_⟩
  have hdecomp : k = ((k - 2) % 12 + 2) + 12 * ((k - 2) / 12) := by omega
  have hr₂ : 2 ≤ (k - 2) % 12 + 2 := by omega
  have hr₁₃ : (k - 2) % 12 + 2 ≤ 13 := by omega
  rw [hdecomp, periodic_add_twelve_mul hc hr₂]
  exact Finset.le_sup' (fun j ↦ |c j|) (Finset.mem_Icc.mpr ⟨hr₂, hr₁₃⟩)

private lemma linear_add_periodic_real_of_rat {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℚ}
    (hα : ∀ k ≥ 2, (α k : ℚ) = ((a : ℚ) / (12 * (b : ℚ))) * (k : ℚ) + c k) :
    ∀ k ≥ 2, (α k : ℝ) = ((a : ℝ) / (12 * (b : ℝ))) * (k : ℝ) + (c k : ℝ) := by
  intro k hk
  have hq := congrArg (Rat.cast (K := ℝ)) (hα k hk)
  push_cast at hq
  exact hq

/-- Any positive-indexed sequence `{α_k}_{k ≥ 1}` satisfying `|α_k - s k| ≤ C` for all `k ≥ 2`
with slope `s > 0` has multiset density `s⁻¹`. -/
theorem hasMultisetDensity_of_linear_add_bounded {α : ℕ → ℕ} {s C : ℝ}
    (hs : 0 < s) (hα : ∀ k ≥ 2, |(α k : ℝ) - s * (k : ℝ)| ≤ C) :
    HasMultisetDensity α s⁻¹ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hα 2 le_rfl)
  have hfin : ∀ x : ℝ, {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.Finite := by
    intro x
    refine (Set.finite_Iic (max 1 ⌊max 0 ((x + C) / s)⌋₊)).subset ?_
    rintro k ⟨hk₁, hkα⟩
    rw [Set.mem_Iic]
    rcases eq_or_ne k 1 with rfl | hkne
    · exact le_max_left _ _
    · have hk₂ : 2 ≤ k := by omega
      have habs := (abs_le.mp (hα k hk₂)).1
      have hkdiv : (k : ℝ) ≤ max 0 ((x + C) / s) :=
        ((le_div_iff₀ hs).mpr (by linarith)).trans (le_max_right _ _)
      exact (Nat.le_floor hkdiv).trans (le_max_right _ _)
  refine ⟨hfin, ?_⟩
  have hlow_lim : Filter.Tendsto (fun x : ℝ ↦ s⁻¹ - (C / s + 2) * x⁻¹)
      Filter.atTop (nhds s⁻¹) := by
    simpa using (tendsto_const_nhds (x := s⁻¹)).sub (tendsto_inv_atTop_zero.const_mul (C / s + 2))
  have hupp_lim : Filter.Tendsto (fun x : ℝ ↦ s⁻¹ + (C / s) * x⁻¹)
      Filter.atTop (nhds s⁻¹) := by
    simpa using (tendsto_const_nhds (x := s⁻¹)).add (tendsto_inv_atTop_zero.const_mul (C / s))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * s + C))] with x hx
    have hx₁ : 1 ≤ x := (le_max_left _ _).trans hx
    have hx₀ : 0 < x := by linarith
    have hx₂ : 2 * s + C ≤ x := (le_max_right _ _).trans hx
    have hdiv₂ : 2 ≤ (x - C) / s := (le_div_iff₀ hs).mpr (by linarith)
    have hfl₂ : 2 ≤ ⌊(x - C) / s⌋₊ := Nat.le_floor (by exact_mod_cast hdiv₂)
    have hsub : (Finset.Icc 2 ⌊(x - C) / s⌋₊ : Set ℕ) ⊆
        {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x} := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨by omega, ?_⟩
      have hk_le : (k : ℝ) ≤ (x - C) / s :=
        (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by linarith))
      have hsk := (le_div_iff₀ hs).mp hk_le
      have habs := (abs_le.mp (hα k hk.1)).2
      linarith
    have hcard : ⌊(x - C) / s⌋₊ - 1 ≤ {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard := by
      have himg : (Finset.Icc 2 ⌊(x - C) / s⌋₊ : Set ℕ).ncard = ⌊(x - C) / s⌋₊ - 1 := by
        rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
      exact himg ▸ Set.ncard_le_ncard hsub (hfin x)
    have hfl_lt : (x - C) / s < (⌊(x - C) / s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : ((⌊(x - C) / s⌋₊ - 1 : ℕ) : ℝ) = (⌊(x - C) / s⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hnum : (x - C) / s - 2 ≤ ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) := by
      have hcard_r : ((⌊(x - C) / s⌋₊ - 1 : ℕ) : ℝ) ≤
          ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) := by exact_mod_cast hcard
      linarith
    have hrew : s⁻¹ - (C / s + 2) * x⁻¹ = ((x - C) / s - 2) / x := by field_simp; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum hx₀.le
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * s + C))] with x hx
    have hx₁ : 1 ≤ x := (le_max_left _ _).trans hx
    have hx₀ : 0 < x := by linarith
    have hx₂ : 2 * s + C ≤ x := (le_max_right _ _).trans hx
    have hdiv₂ : 2 ≤ (x + C) / s := (le_div_iff₀ hs).mpr (by linarith)
    have hfl₁ : 1 ≤ ⌊(x + C) / s⌋₊ := by
      have : 2 ≤ ⌊(x + C) / s⌋₊ := Nat.le_floor (by exact_mod_cast hdiv₂)
      omega
    have hsub : {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x} ⊆
        (Finset.Icc 1 ⌊(x + C) / s⌋₊ : Set ℕ) := by
      rintro k ⟨hk₁, hkα⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨hk₁, ?_⟩
      rcases eq_or_ne k 1 with rfl | hkne
      · exact hfl₁
      · have habs := (abs_le.mp (hα k (by omega))).1
        exact Nat.le_floor ((le_div_iff₀ hs).mpr (by linarith))
    have hcard : {k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard ≤ ⌊(x + C) / s⌋₊ := by
      have himg : (Finset.Icc 1 ⌊(x + C) / s⌋₊ : Set ℕ).ncard = ⌊(x + C) / s⌋₊ := by
        rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
      exact himg ▸ Set.ncard_le_ncard hsub (Finset.Icc 1 ⌊(x + C) / s⌋₊).finite_toSet
    have hnum : ({k : ℕ | 1 ≤ k ∧ (α k : ℝ) ≤ x}.ncard : ℝ) ≤ (x + C) / s :=
      (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    have hrew : s⁻¹ + (C / s) * x⁻¹ = ((x + C) / s) / x := by field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum hx₀.le

/-- Any positive-indexed sequence of the form `α_k = (a / (12 b)) k + c(k)` for `k ≥ 2`, where
`a, b ≥ 1` and `c : ℕ → ℝ` is `12`-periodic on `k ≥ 2`, has multiset density `12 b / a`. -/
theorem hasMultisetDensity_of_linear_add_periodic {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℝ) = ((a : ℝ) / (12 * (b : ℝ))) * (k : ℝ) + c k) :
    HasMultisetDensity α ((12 * (b : ℝ)) / (a : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_periodic_twelve hc_per
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < 12 * (b : ℝ) := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have hd := hasMultisetDensity_of_linear_add_bounded (α := α) (div_pos ha_pos hb_pos) fun k hk ↦ by
    rw [hα k hk, add_sub_cancel_left]
    exact hC k hk
  rwa [inv_div] at hd

/-- Rational specialization of `hasMultisetDensity_of_linear_add_periodic`: any positive-indexed
sequence of the form `α_k = (a / (12 b)) k + c(k)` in `ℚ` for `k ≥ 2`, where `a, b ≥ 1` and
`c : ℕ → ℚ` is `12`-periodic on `k ≥ 2`, has multiset density `12 b / a`. -/
theorem hasMultisetDensity_of_linear_add_periodic_rat {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℚ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℚ) = ((a : ℚ) / (12 * (b : ℚ))) * (k : ℚ) + c k) :
    HasMultisetDensity α ((12 * (b : ℝ)) / (a : ℝ)) :=
  hasMultisetDensity_of_linear_add_periodic ha hb
    (fun k hk ↦ by exact_mod_cast hc_per k hk)
    (linear_add_periodic_real_of_rat hα)

/-! ### Periodic covering criterion (Lemma 4.1) and finite check -/

private lemma shift_twelve_mul_of_linear_add_periodic {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℝ}
    (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℝ) = ((a : ℝ) / (12 * (b : ℝ))) * (k : ℝ) + c k)
    {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    α (k + 12 * (t * b)) = α k + a * t := by
  have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have hreal : (α (k + 12 * (t * b)) : ℝ) = ((α k + a * t : ℕ) : ℝ) := by
    rw [hα (k + 12 * (t * b)) (by omega), periodic_add_twelve_mul hc_per hk (t * b)]
    push_cast
    rw [hα k hk]
    field_simp
    ring
  exact Nat.cast_injective hreal

/-- Periodic covering criterion (Lemma 4.1): if `α_k = (a / (12 b)) k + c(k)` for
`k ≥ 2`, where `a, b ≥ 1` and `c` is `12`-periodic on `k ≥ 2`, then `{α_k}_{k ≥ 1}` takes on every
natural number if and only if `{α_k}_{1 ≤ k ≤ 24 b + 1}` takes on every natural number in
`[0, 2 a)`. -/
theorem forall_exists_eq_iff_Icc_of_linear_add_periodic {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℝ) = ((a : ℝ) / (12 * (b : ℝ))) * (k : ℝ) + c k) :
    (∀ n : ℕ, ∃ k ≥ 1, α k = n) ↔
      ∀ n < 2 * a, ∃ k, 1 ≤ k ∧ k ≤ 24 * b + 1 ∧ α k = n := by
  constructor
  · intro hsurj n hn
    obtain ⟨k, hk₁, hkn⟩ := hsurj n
    refine ⟨k, hk₁, ?_, hkn⟩
    by_contra hgt
    have hk_shift : 2 ≤ k - 24 * b := by omega
    have hdecomp : k = (k - 24 * b) + 12 * (2 * b) := by omega
    have hval := shift_twelve_mul_of_linear_add_periodic hb hc_per hα hk_shift 2
    rw [← hdecomp, hkn] at hval
    omega
  · intro hfin n
    let n₀ : ℕ := if α 1 < a then a else 0
    have hn₀_add : n₀ + a ≤ 2 * a := by dsimp only [n₀]; split_ifs <;> omega
    have hα₁_ne : ∀ m : ℕ, n₀ ≤ m → m < n₀ + a → α 1 ≠ m := by
      intro m hm₁ hm₂; dsimp only [n₀] at hm₁ hm₂; split_ifs at hm₁ hm₂ <;> omega
    by_cases hlt : n < n₀
    · obtain ⟨k, hk₁, -, hkn⟩ := hfin n (by omega)
      exact ⟨k, hk₁, hkn⟩
    · have hn₀_le : n₀ ≤ n := Nat.not_lt.mp hlt
      have hmod : (n - n₀) % a < a := Nat.mod_lt _ ha
      obtain ⟨k, hk₁, -, hkn'⟩ := hfin (n₀ + (n - n₀) % a) (by omega)
      have hk_ne_one : k ≠ 1 := by
        rintro rfl
        exact hα₁_ne (n₀ + (n - n₀) % a) (Nat.le_add_right _ _) (by omega) hkn'
      have hk₂ : 2 ≤ k := by omega
      refine ⟨k + 12 * (((n - n₀) / a) * b), by omega, ?_⟩
      rw [shift_twelve_mul_of_linear_add_periodic hb hc_per hα hk₂ ((n - n₀) / a), hkn']
      have hdiv_mod := Nat.div_add_mod (n - n₀) a
      omega

/-- Rational specialization of `forall_exists_eq_iff_Icc_of_linear_add_periodic`. -/
theorem forall_exists_eq_iff_Icc_of_linear_add_periodic_rat {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℚ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℚ) = ((a : ℚ) / (12 * (b : ℚ))) * (k : ℚ) + c k) :
    (∀ n : ℕ, ∃ k ≥ 1, α k = n) ↔
      ∀ n < 2 * a, ∃ k, 1 ≤ k ∧ k ≤ 24 * b + 1 ∧ α k = n :=
  forall_exists_eq_iff_Icc_of_linear_add_periodic ha hb
    (fun k hk ↦ by exact_mod_cast hc_per k hk)
    (linear_add_periodic_real_of_rat hα)

/-- Pigeonhole bound from Lemma 4.1: if `{α_k}_{k ≥ 1}` of the `12`-periodic
linear form takes on every natural number, then the `24 b + 1` indices in `[1, 24 b + 1]` must
cover `[0, 2 a)`, forcing `2 * a ≤ 24 * b + 1`. -/
theorem two_mul_le_of_forall_exists_eq {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℝ) = ((a : ℝ) / (12 * (b : ℝ))) * (k : ℝ) + c k)
    (hsurj : ∀ n : ℕ, ∃ k ≥ 1, α k = n) :
    2 * a ≤ 24 * b + 1 := by
  have hcov :=
    (forall_exists_eq_iff_Icc_of_linear_add_periodic ha hb hc_per hα).mp hsurj
  have hsub : Finset.range (2 * a) ⊆ (Finset.Icc 1 (24 * b + 1)).image α := by
    intro n hn
    obtain ⟨k, hk₁, hk₂, hkn⟩ := hcov n (Finset.mem_range.mp hn)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩, hkn⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range, Nat.card_Icc] at hcard
  omega

/-- Rational specialization of `two_mul_le_of_forall_exists_eq`. -/
theorem two_mul_le_of_forall_exists_eq_rat {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℚ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℚ) = ((a : ℚ) / (12 * (b : ℚ))) * (k : ℚ) + c k)
    (hsurj : ∀ n : ℕ, ∃ k ≥ 1, α k = n) :
    2 * a ≤ 24 * b + 1 :=
  two_mul_le_of_forall_exists_eq ha hb
    (fun k hk ↦ by exact_mod_cast hc_per k hk)
    (linear_add_periodic_real_of_rat hα) hsurj

/-- Even-parity refinement of `two_mul_le_of_forall_exists_eq`: `a ≤ 12 * b`. -/
theorem le_twelve_mul_of_forall_exists_eq {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℝ) = ((a : ℝ) / (12 * (b : ℝ))) * (k : ℝ) + c k)
    (hsurj : ∀ n : ℕ, ∃ k ≥ 1, α k = n) :
    a ≤ 12 * b := by
  have h := two_mul_le_of_forall_exists_eq ha hb hc_per hα hsurj
  omega

/-- Rational specialization of `le_twelve_mul_of_forall_exists_eq`. -/
theorem le_twelve_mul_of_forall_exists_eq_rat {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℚ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℚ) = ((a : ℚ) / (12 * (b : ℚ))) * (k : ℚ) + c k)
    (hsurj : ∀ n : ℕ, ∃ k ≥ 1, α k = n) :
    a ≤ 12 * b := by
  have h := two_mul_le_of_forall_exists_eq_rat ha hb hc_per hα hsurj
  omega

/-- Computable `List.all`/`List.any` `Bool` equivalence for the finite covering condition of
Lemma 4.1. -/
theorem forall_lt_two_mul_exists_Icc_eq_iff_all_any (α : ℕ → ℕ) (a b : ℕ) :
    (∀ n < 2 * a, ∃ k, 1 ≤ k ∧ k ≤ 24 * b + 1 ∧ α k = n) ↔
      ((List.range (2 * a)).all fun n ↦
        (List.range' 1 (24 * b + 1)).any fun k ↦ α k == n) = true := by
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_range'_1, beq_iff_eq]
  exact forall_congr' fun n ↦ imp_congr_right fun _ ↦ exists_congr fun k ↦
    ⟨fun ⟨hk₁, hk₂, hkn⟩ ↦ ⟨⟨hk₁, by omega⟩, hkn⟩,
      fun ⟨⟨hk₁, hk₂⟩, hkn⟩ ↦ ⟨hk₁, by omega, hkn⟩⟩

/-- Combined Lemma 4.1 and computable `Bool` decision criterion over `ℚ`. -/
theorem forall_exists_eq_iff_all_any_of_linear_add_periodic_rat
    {α : ℕ → ℕ} {a b : ℕ} {c : ℕ → ℚ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc_per : ∀ k ≥ 2, c (k + 12) = c k)
    (hα : ∀ k ≥ 2, (α k : ℚ) = ((a : ℚ) / (12 * (b : ℚ))) * (k : ℚ) + c k) :
    (∀ n : ℕ, ∃ k ≥ 1, α k = n) ↔
      ((List.range (2 * a)).all fun n ↦
        (List.range' 1 (24 * b + 1)).any fun k ↦ α k == n) = true :=
  (forall_exists_eq_iff_Icc_of_linear_add_periodic_rat ha hb hc_per hα).trans
    (forall_lt_two_mul_exists_Icc_eq_iff_all_any α a b)

end Papers.arxiv_2507_12340
