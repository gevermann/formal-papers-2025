module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.RegretLowerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global-Scale Collapse Guards (`α > 2` and `p > 0` Covering Vacuity)

Boundary-guard theorems for `arXiv:2509.20618v1`:

- **Global `α > 2` collapse (`global_alpha_gt_two_collapse`)**: for any `F ⊆ [-1, 1]^X` and any
  `α > 2`, both `nonseqRealGappedDim` and `seqRealGappedDim` collapse to `0`, and both
  `nonseqRealCoveringNumber` and `seqRealCoveringNumber` are `≤ 1` (`log = 0`), refuting a
  literal `∀ α > 0` global lower-bound assumption at `n = 1`.
- **Global covering `TildeOmegaScale` vacuity (`global_covering_scale_vacuity_of_pos`)**: for any
  `F ⊆ [-1, 1]^X` and any `p > 0`, at `n = 1` we have `log N_∞(F, x, α) ≤ log(2 / α)`, so
  `TildeOmegaScale (sup_x log N_∞(F, x, α)) p` (and `TildeOmegaScale (sup_x log N_∞^{seq}) p`)
  never holds without the packing condition `α^(-p) ≤ n` (`TildeOmegaEntropy`).

## Main declarations

- `Papers.arxiv_2509_20618.global_alpha_gt_two_collapse`
- `Papers.arxiv_2509_20618.global_covering_scale_vacuity_of_pos`

## Source correspondence

- Global `α > 0` quantifier convention in `natarajan.tex`:
  `L102` (`Notation`), `L221` (`thm: offset-lower-bound-2`), `L247` (`corr: transductive`),
  `L376` (`thm: offset-lower-bound`), `L390` (`corr: sequential`).

## Formalization Notes

Formalizes `README.md#formalization-notes` items 2 and 3: for bounded `F ⊆ [-1, 1]^X`, a literal
`∀ α > 0`
`TildeOmegaScale` condition collapses for `α > 2`, and `TildeOmegaScale` on `log N_∞` is
uninhabited at `n = 1` for every `p > 0`.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Global `α > 2` Dimension Collapse and `p > 0` Covering-Scale Vacuity -/

section GlobalScaleCollapse

/-- **Global `α > 2` Collapse**: for every `F ⊆ [-1, 1]^X` and every `α > 2` (and arbitrary `β`):
1. `nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = 0`;
2. `seqRealGappedDim (fun a b ↦ |a - b|) F α β = 0`;
3. `nonseqRealCoveringNumber ≤ 1` (`log = 0`);
4. `seqRealCoveringNumber ≤ 1` (`log = 0`);
5. no `c > 0` and `r : ℝ` can satisfy the literal `∀ α' > 0` lower bound at `n = 1` for
   `nonseqRealGappedDim (fun a b ↦ |a - b|) F α' (α' / 40)` with `p = 1`. -/
theorem global_alpha_gt_two_collapse {X : Type*} (F : Set (X → ℝ))
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α : ℝ} (hα : 2 < α) (β : ℝ) :
    nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = 0 ∧
      seqRealGappedDim (fun a b ↦ |a - b|) F α β = 0 ∧
      (∀ (n : ℕ) (x : Fin n → X),
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 ∧
        Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) = 0) ∧
      (∀ (n : ℕ) (x : MistakeTree X n),
        seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 ∧
        Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) = 0) ∧
      ∀ {c r : ℝ}, 0 < c →
        ¬ (∀ α' > 0, c * α' ^ (-1 : ℝ) / (Real.log (2 * Real.exp 1 * 1 / α')) ^ r ≤
          ((nonseqRealGappedDim (fun a b ↦ |a - b|) F α' (α' / 40)).toNat : ℝ)) := by
  have hnon_zero : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = 0 := by
    refine le_antisymm (nonseqRealGappedDim_le_nat_iff.mpr ?_) bot_le
    rw [hasNonseqRealGappedDimGe_iff]
    rintro ⟨x, hx⟩
    obtain ⟨_, s, hsI, hsα, _⟩ := nonseqRealGappedShatters_iff.mp hx
    have hgap : |(s 0).2 - (s 0).1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hsI 0).1.2, (hsI 0).2.1], by linarith [(hsI 0).1.1, (hsI 0).2.2]⟩
    linarith [hsα 0]
  have hseq_zero : seqRealGappedDim (fun a b ↦ |a - b|) F α β = 0 := by
    refine le_antisymm (seqRealGappedDim_le_nat_iff.mpr ?_) bot_le
    rw [hasSeqRealGappedDimGe_iff]
    rintro ⟨x, hx⟩
    cases x with
    | node x₀ left right =>
      obtain ⟨s₀, hs₀I, hs₀α, _, _⟩ := seqRealGappedShatters_node.mp hx
      have hgap : |s₀.2 - s₀.1| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hs₀I.1.2, hs₀I.2.1], by linarith [hs₀I.1.1, hs₀I.2.2]⟩
      linarith
  have hnon_cov : ∀ (n : ℕ) (x : Fin n → X),
      nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 ∧
      Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) = 0 := by
    intro n x
    have hcov1 : IsNonseqRealCover (fun a b ↦ |a - b|) F x α {fun _ ↦ (0 : ℝ)} :=
      isNonseqRealCover_iff.mpr
        ⟨fun v hv _ ↦ by rw [Finset.mem_singleton.mp hv]; norm_num,
         fun f hf ↦ ⟨fun _ ↦ 0, Finset.mem_singleton_self _, fun t ↦ by
           have hfx := hFbdd f hf (x t)
           simp only [sub_zero]
           exact (abs_le.mpr ⟨hfx.1, hfx.2⟩).trans (by linarith)⟩⟩
    have hle1 : nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 := by
      simpa using nonseqRealCoveringNumber_le_card hcov1
    have htoNat : (nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat ≤ 1 := by
      exact_mod_cast
        (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle1)).symm ▸ hle1
    have hlog0 :
        Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) = 0 := by
      interval_cases hN : (nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat <;> simp
    exact ⟨hle1, hlog0⟩
  have hseq_cov : ∀ (n : ℕ) (x : MistakeTree X n),
      seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 ∧
      Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) = 0 := by
    intro n x
    have hcov1 : IsSeqRealCover (fun a b ↦ |a - b|) F x α {mapMistakeTree (fun _ ↦ (0 : ℝ)) x} :=
      isSeqRealCover_iff.mpr fun f hf b ↦
        ⟨mapMistakeTree (fun _ ↦ (0 : ℝ)) x, Finset.mem_singleton_self _, fun t ↦ by
          have hfx := hFbdd f hf (x.queryAt b t)
          simp only [queryAt_mapMistakeTree, sub_zero]
          exact (abs_le.mpr ⟨hfx.1, hfx.2⟩).trans (by linarith)⟩
    have hle1 : seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 := by
      simpa using seqRealCoveringNumber_le_card hcov1
    have htoNat : (seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat ≤ 1 := by
      exact_mod_cast
        (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle1)).symm ▸ hle1
    have hlog0 :
        Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) = 0 := by
      interval_cases hN : (seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat <;> simp
    exact ⟨hle1, hlog0⟩
  refine ⟨hnon_zero, hseq_zero, hnon_cov, hseq_cov, ?_⟩
  intro c r hc hlit
  have h3 := hlit 3 (by norm_num)
  have hdim3 : nonseqRealGappedDim (fun a b ↦ |a - b|) F 3 (3 / 40) = 0 := by
    refine le_antisymm (nonseqRealGappedDim_le_nat_iff.mpr ?_) bot_le
    rw [hasNonseqRealGappedDimGe_iff]
    rintro ⟨x, hx⟩
    obtain ⟨_, s, hsI, hsα, _⟩ := nonseqRealGappedShatters_iff.mp hx
    have hgap : |(s 0).2 - (s 0).1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hsI 0).1.2, (hsI 0).2.1], by linarith [(hsI 0).1.1, (hsI 0).2.2]⟩
    linarith [hsα 0]
  rw [hdim3] at h3
  simp only [ENat.toNat_zero, Nat.cast_zero] at h3
  have hexp_gt_three_halves : (3 / 2 : ℝ) < 2 * Real.exp 1 * 1 / 3 := by
    have := Real.exp_one_gt_d9
    linarith
  have hlog_pos : 0 < Real.log (2 * Real.exp 1 * 1 / 3) :=
    Real.log_pos (by linarith : (1 : ℝ) < 2 * Real.exp 1 * 1 / 3)
  have hpos_lhs : 0 < c * (3 : ℝ) ^ (-1 : ℝ) / (Real.log (2 * Real.exp 1 * 1 / 3)) ^ r :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos hlog_pos r)
  linarith

private lemma neg_one_plus_grid_cover {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    ∃ (M : ℕ) (u : Fin M → ℝ), 1 ≤ M ∧ (M : ℝ) ≤ 2 / α ∧
      (∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ i, |y - u i| ≤ α := by
  let M : ℕ := Nat.floor (2 / α)
  have hM : 1 ≤ M := Nat.le_floor (by simpa using (one_le_div hα).mpr hα2)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1M_le : 1 / (M : ℝ) ≤ α := by
    have hlt : 2 / α < 2 * M := (Nat.lt_floor_add_one (2 / α)).trans_le
      (by exact_mod_cast (by omega : M + 1 ≤ 2 * M))
    rw [div_lt_iff₀ hα] at hlt; rw [div_le_iff₀ hMpos]; nlinarith
  let u : Fin M → ℝ := fun i ↦ -1 + (2 * (i.val : ℝ) + 1) / (M : ℝ)
  refine ⟨M, u, hM, Nat.floor_le (by positivity), fun i ↦ ?_, fun y hy ↦ ?_⟩
  · have hiM : (i.val : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
    have hdiv_pos : 0 ≤ (2 * (i.val : ℝ) + 1) / (M : ℝ) := by positivity
    have hdiv_le : (2 * (i.val : ℝ) + 1) / (M : ℝ) ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith
    exact ⟨by linarith, by linarith⟩
  · let z : ℝ := (y + 1) * M / 2
    have hz0 : 0 ≤ z := div_nonneg (mul_nonneg (by linarith [hy.1]) hMpos.le) zero_le_two
    have hzM : z ≤ M := by dsimp [z]; nlinarith [hy.2]
    let k : ℕ := min (Nat.floor z) (M - 1)
    have hkM : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
    refine ⟨⟨k, hkM⟩, ?_⟩
    have hzk : |z - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hfl : Nat.floor z ≤ M - 1
      · have hk_eq : k = Nat.floor z := min_eq_left hfl
        have h1 : (k : ℝ) ≤ z := hk_eq ▸ Nat.floor_le hz0
        have h2 : z < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one z
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hMz : (M : ℝ) ≤ z := (by exact_mod_cast (by omega : M ≤ Nat.floor z) :
          (M : ℝ) ≤ Nat.floor z).trans (Nat.floor_le hz0)
        have hkR : (k : ℝ) = M - 1 := by
          dsimp [k]; rw [min_eq_right (by omega), Nat.cast_sub hM, Nat.cast_one]
        rw [le_antisymm hzM hMz, hkR, show (M : ℝ) - ((M : ℝ) - 1 + 1 / 2) = 1 / 2 by ring]
        norm_num
    have hdiff : y - u ⟨k, hkM⟩ = (2 / (M : ℝ)) * (z - ((k : ℝ) + 1 / 2)) := by
      dsimp [u, z]; field_simp [hMpos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hzk (by positivity)).trans
      (by linarith [show (2 / (M : ℝ)) * (1 / 2) = 1 / (M : ℝ) by ring])

/-- **Global Covering `TildeOmegaScale` Vacuity (`p > 0`)**: for every bounded function class
`F ⊆ [-1, 1]^X` and every `p > 0`, at sample size `n = 1` every covering number at scale
`α ∈ (0, 2]` satisfies `N_∞(F, x, α) ≤ 2 / α` and `N_∞^{seq}(F, x, α) ≤ 2 / α`, so
`sup_x log N_∞(F, x, α) ≤ log(2 / α) = o(α^{-p} / log^r(2e/α))`. Consequently, neither
`TildeOmegaScale (sup_x log N_∞)` nor `TildeOmegaScale (sup_x log N_∞^{seq})` ever holds for
`p > 0` without the packing condition `α^{-p} ≤ n` (`TildeOmegaEntropy`). -/
theorem global_covering_scale_vacuity_of_pos {X : Type*} (F : Set (X → ℝ))
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : 0 < p) :
    ¬ TildeOmegaScale (fun α n ↦ sSup { v : ℝ | ∃ x : Fin n → X,
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
        v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) }) p ∧
      ¬ TildeOmegaScale (fun α n ↦ sSup { v : ℝ | ∃ x : MistakeTree X n,
        seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
        v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) }) p := by
  have hasymp : ∀ {α₀ c r : ℝ}, 0 < α₀ → α₀ ≤ 2 → 0 < c → 0 < r →
      ∃ α ∈ Set.Ioc (0 : ℝ) α₀,
        Real.log (2 / α) < c * α ^ (-p) / (Real.log (2 * Real.exp 1 * (1 : ℕ) / α)) ^ r := by
    intro α₀ c r hα₀_pos hα₀_le2 hc hr
    have hlog_sub_div : ∀ {y : ℝ}, 1 ≤ y → Real.log y ≤ y ^ (p / 2) / (p / 2) := by
      intro y hy
      have hy_pos : 0 < y := by linarith
      have hp2 : 0 < p / 2 := half_pos hp
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (p / 2))
      have hmul : Real.log (y ^ (p / 2)) = (p / 2) * Real.log y :=
        Real.log_rpow hy_pos (p / 2)
      rw [hmul] at h1
      have h2 : (p / 2) * Real.log y ≤ y ^ (p / 2) := by linarith
      exact (le_div_iff₀' hp2).mpr h2
    have hrpow_log_le : ∀ {y : ℝ}, 1 ≤ y →
        (Real.log y) ^ r ≤ ((4 * r / p) ^ r) * y ^ (p / 4) := by
      intro y hy
      have hy_pos : 0 < y := by linarith
      have hq : 0 < p / (4 * r) := by positivity
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (p / (4 * r)))
      have hmul : Real.log (y ^ (p / (4 * r))) = (p / (4 * r)) * Real.log y :=
        Real.log_rpow hy_pos (p / (4 * r))
      rw [hmul] at h1
      have hlog_le : Real.log y ≤ (4 * r / p) * y ^ (p / (4 * r)) := by
        have h2 : (p / (4 * r)) * Real.log y ≤ y ^ (p / (4 * r)) := by linarith
        have h3 := (le_div_iff₀' hq).mpr h2
        calc Real.log y ≤ y ^ (p / (4 * r)) / (p / (4 * r)) := h3
          _ = (4 * r / p) * y ^ (p / (4 * r)) := by
              rw [div_div_eq_mul_div, mul_comm]; ring
      have hpow := Real.rpow_le_rpow (Real.log_nonneg hy) hlog_le hr.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hy_pos.le] at hpow
      have hmul_exp : (p / (4 * r)) * r = p / 4 := by field_simp [hr.ne']
      rwa [hmul_exp] at hpow
    let Aconst : ℝ := (2 * Real.exp 1) ^ (p / 4) * ((4 * r / p) ^ r)
    let K : ℝ := (2 * (2 : ℝ) ^ p / (c * p)) * Aconst
    have hK_pos : 0 < K := by positivity
    let y₀ : ℝ := max (2 / α₀) ((K + 1) ^ (4 / p) + 1)
    have hy₀_gt_one : 1 < y₀ := by
      have hpos1 : 0 < (K + 1) ^ (4 / p) := Real.rpow_pos_of_pos (by positivity) _
      exact lt_max_of_lt_right (by linarith)
    have hy₀_ge_2α₀ : 2 / α₀ ≤ y₀ := le_max_left _ _
    let α : ℝ := 2 / y₀
    have hα_pos : 0 < α := div_pos zero_lt_two (by linarith)
    have hα_le : α ≤ α₀ := by
      dsimp [α]; rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hα₀_pos] at hy₀_ge_2α₀
      linarith
    refine ⟨α, ⟨hα_pos, hα_le⟩, ?_⟩
    have hy₀_eq : 2 / α = y₀ := by dsimp [α]; field_simp [(by linarith : y₀ ≠ 0)]
    have hy₀_gt_K : K < y₀ ^ (p / 4) := by
      have hpow_ge : (K + 1) ^ (4 / p) < y₀ := by
        have hpos1 : 0 < (K + 1) ^ (4 / p) := Real.rpow_pos_of_pos (by positivity) _
        exact lt_max_of_lt_right (by linarith)
      have hp4 : 0 < p / 4 := by positivity
      have hmono := Real.rpow_lt_rpow (by positivity) hpow_ge hp4
      rw [← Real.rpow_mul (by positivity), show (4 / p) * (p / 4) = 1 by field_simp [hp.ne'],
        Real.rpow_one] at hmono
      linarith
    have harg_eq : 2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α = Real.exp 1 * y₀ := by
      rw [Nat.cast_one, show 2 * Real.exp 1 * 1 / α = Real.exp 1 * (2 / α) by ring, hy₀_eq]
    have hlog_rpow_le : (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α)) ^ r ≤
        Aconst * y₀ ^ (p / 4) := by
      have h1 : 1 ≤ Real.exp 1 * y₀ := by
        have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      rw [harg_eq]
      have h2 := hrpow_log_le h1
      rw [Real.mul_rpow (Real.exp_pos 1).le (by linarith)] at h2
      have h3 : (Real.exp 1) ^ (p / 4) ≤ (2 * Real.exp 1) ^ (p / 4) :=
        Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_pos 1]) (by positivity)
      calc (Real.log (Real.exp 1 * y₀)) ^ r
          ≤ (4 * r / p) ^ r * ((Real.exp 1) ^ (p / 4) * y₀ ^ (p / 4)) := h2
        _ ≤ (4 * r / p) ^ r * ((2 * Real.exp 1) ^ (p / 4) * y₀ ^ (p / 4)) := by gcongr
        _ = Aconst * y₀ ^ (p / 4) := by dsimp [Aconst]; ring
    have hlog_lhs : Real.log (2 / α) ≤ (2 / p) * y₀ ^ (p / 2) := by
      rw [hy₀_eq]
      exact (hlog_sub_div hy₀_gt_one.le).trans_eq (by ring)
    have hα_rpow_eq : y₀ ^ p / (2 : ℝ) ^ p = α ^ (-p) := by
      calc y₀ ^ p / (2 : ℝ) ^ p = (y₀ / 2) ^ p := (Real.div_rpow (by linarith) zero_le_two p).symm
        _ = ((y₀ / 2)⁻¹) ^ (-p) := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        _ = (2 / y₀) ^ (-p) := by rw [inv_div]
        _ = α ^ (-p) := rfl
    have hprod : y₀ ^ (p / 2) * y₀ ^ (p / 4) <
        (c * p / (2 * (2 : ℝ) ^ p * Aconst)) * y₀ ^ p := by
      have hy_pos : 0 < y₀ := by linarith
      have hsum : y₀ ^ (p / 2) * y₀ ^ (p / 4) * y₀ ^ (p / 4) = y₀ ^ p := by
        rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]
        congr 1; ring
      have hK_lt' : K * y₀ ^ (p / 2) * y₀ ^ (p / 4) <
          y₀ ^ (p / 4) * y₀ ^ (p / 2) * y₀ ^ (p / 4) := by
        have hp12 : 0 < y₀ ^ (p / 2) * y₀ ^ (p / 4) :=
          mul_pos (Real.rpow_pos_of_pos hy_pos _) (Real.rpow_pos_of_pos hy_pos _)
        have hmul := mul_lt_mul_of_pos_right hy₀_gt_K hp12
        linarith
      have hEq : y₀ ^ (p / 4) * y₀ ^ (p / 2) * y₀ ^ (p / 4) = y₀ ^ p := by
        calc y₀ ^ (p / 4) * y₀ ^ (p / 2) * y₀ ^ (p / 4)
            = y₀ ^ (p / 2) * y₀ ^ (p / 4) * y₀ ^ (p / 4) := by ring
          _ = y₀ ^ p := hsum
      rw [hEq] at hK_lt'
      have hdiv := mul_lt_mul_of_pos_left hK_lt'
        (by positivity : 0 < c * p / (2 * (2 : ℝ) ^ p * Aconst))
      have hmulK : (c * p / (2 * (2 : ℝ) ^ p * Aconst)) * (K * y₀ ^ (p / 2) * y₀ ^ (p / 4)) =
          y₀ ^ (p / 2) * y₀ ^ (p / 4) := by
        dsimp [K]
        field_simp [hc.ne', hp.ne', (show (2 : ℝ) ^ p ≠ 0 by positivity),
          (show Aconst ≠ 0 by positivity)]
      linarith
    have hlog_α_pos : 0 < (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α)) ^ r := by
      have h1 : 1 < Real.exp 1 * y₀ := by
        have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      rw [harg_eq]
      exact Real.rpow_pos_of_pos (Real.log_pos h1) r
    rw [lt_div_iff₀ hlog_α_pos]
    calc Real.log (2 / α) * (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α)) ^ r
        ≤ ((2 / p) * y₀ ^ (p / 2)) * (Aconst * y₀ ^ (p / 4)) := by
            exact mul_le_mul hlog_lhs hlog_rpow_le hlog_α_pos.le (by positivity)
      _ = (2 * Aconst / p) * (y₀ ^ (p / 2) * y₀ ^ (p / 4)) := by ring
      _ < (2 * Aconst / p) * ((c * p / (2 * (2 : ℝ) ^ p * Aconst)) * y₀ ^ p) := by gcongr
      _ = c * (y₀ ^ p / (2 : ℝ) ^ p) := by
          field_simp [hp.ne', (show Aconst ≠ 0 by positivity),
            (show (2 : ℝ) ^ p ≠ 0 by positivity)]
      _ = c * α ^ (-p) := by rw [hα_rpow_eq]
  refine ⟨?_, ?_⟩
  · intro hscale
    obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c, hc, r, hr, hspec⟩ := tildeOmegaScale_iff.mp hscale
    obtain ⟨α, hα, hstrict⟩ := hasymp hα₀_pos hα₀_le2 hc hr
    have hα_le2 : α ≤ 2 := hα.2.trans hα₀_le2
    obtain ⟨M, u, hM, hM_le, hu_mem, hu_net⟩ := neg_one_plus_grid_cover hα.1 hα_le2
    have hbound := hspec 1 le_rfl α hα
    have hsup_le : sSup { v : ℝ | ∃ x : Fin 1 → X,
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
        v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) } ≤
        Real.log (2 / α) := by
      refine csSup_le ?_ ?_
      · by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hbound
        have h1 : 1 < 2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α := by
          have hexp : 2 < Real.exp 1 := Real.exp_one_gt_two
          rw [Nat.cast_one, lt_div_iff₀ hα.1]; nlinarith
        have hpos : 0 < c * α ^ (-p) / (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α)) ^ r :=
          div_pos (mul_pos hc (Real.rpow_pos_of_pos hα.1 (-p)))
            (Real.rpow_pos_of_pos (Real.log_pos h1) r)
        linarith
      · rintro _ ⟨x, hne, rfl⟩
        let V : Finset (Fin 1 → ℝ) := Finset.univ.image fun i : Fin M ↦ fun _ ↦ u i
        have hcov : IsNonseqRealCover (fun a b ↦ |a - b|) F x α V :=
          isNonseqRealCover_iff.mpr
            ⟨fun v hv _ ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hu_mem i,
             fun f hf ↦ by
              obtain ⟨i, hi⟩ := hu_net (f (x 0)) (hFbdd f hf (x 0))
              exact ⟨fun _ ↦ u i, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun t ↦ by
                obtain rfl : t = 0 := Subsingleton.elim _ _; exact hi⟩⟩
        have hle_M : nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ M :=
          (nonseqRealCoveringNumber_le_card hcov).trans
            (by exact_mod_cast Finset.card_image_le.trans (by simp))
        have htoNat_le :
            ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) ≤ 2 / α := by
          have h1 : (nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat ≤ M := by
            have := (ENat.natCast_toNat hne) ▸ hle_M
            exact Nat.cast_le.mp this
          exact (by exact_mod_cast h1 : _ ≤ (M : ℝ)).trans hM_le
        rcases eq_or_lt_of_le (Nat.zero_le
            (nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat) with h0 | hpos
        · have hz : (nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat = 0 := h0.symm
          rw [hz, Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by rw [le_div_iff₀ hα.1]; linarith)
        · exact Real.log_le_log (by exact_mod_cast hpos) htoNat_le
    linarith
  · intro hscale
    obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c, hc, r, hr, hspec⟩ := tildeOmegaScale_iff.mp hscale
    obtain ⟨α, hα, hstrict⟩ := hasymp hα₀_pos hα₀_le2 hc hr
    have hα_le2 : α ≤ 2 := hα.2.trans hα₀_le2
    obtain ⟨M, u, hM, hM_le, hu_mem, hu_net⟩ := neg_one_plus_grid_cover hα.1 hα_le2
    have hbound := hspec 1 le_rfl α hα
    have hsup_le : sSup { v : ℝ | ∃ x : MistakeTree X 1,
        seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
        v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) } ≤
        Real.log (2 / α) := by
      refine csSup_le ?_ ?_
      · by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hbound
        have h1 : 1 < 2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α := by
          have hexp : 2 < Real.exp 1 := Real.exp_one_gt_two
          rw [Nat.cast_one, lt_div_iff₀ hα.1]; nlinarith
        have hpos : 0 < c * α ^ (-p) / (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α)) ^ r :=
          div_pos (mul_pos hc (Real.rpow_pos_of_pos hα.1 (-p)))
            (Real.rpow_pos_of_pos (Real.log_pos h1) r)
        linarith
      · classical
        rintro _ ⟨x, hne, rfl⟩
        let V : Finset (MistakeTree ℝ 1) :=
          Finset.univ.image fun i : Fin M ↦ MistakeTree.node (u i) .leaf .leaf
        have hcov : IsSeqRealCover (fun a b ↦ |a - b|) F x α V :=
          isSeqRealCover_iff.mpr fun f hf b ↦ by
            obtain ⟨i, hi⟩ := hu_net (f (x.queryAt b 0)) (hFbdd f hf _)
            refine ⟨MistakeTree.node (u i) .leaf .leaf,
              Finset.mem_image_of_mem _ (Finset.mem_univ i), fun t ↦ ?_⟩
            obtain rfl : t = 0 := Subsingleton.elim _ _
            simpa using hi
        have hle_M : seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ M :=
          (seqRealCoveringNumber_le_card hcov).trans
            (by exact_mod_cast (Finset.card_image_le.trans (by simp) : V.card ≤ M))
        have htoNat_le :
            ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) ≤ 2 / α := by
          have h1 : (seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat ≤ M := by
            have := (ENat.natCast_toNat hne) ▸ hle_M
            exact Nat.cast_le.mp this
          exact (by exact_mod_cast h1 : _ ≤ (M : ℝ)).trans hM_le
        rcases eq_or_lt_of_le (Nat.zero_le
            (seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat) with h0 | hpos
        · have hz : (seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat = 0 := h0.symm
          rw [hz, Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by rw [le_div_iff₀ hα.1]; linarith)
        · exact Real.log_le_log (by exact_mod_cast hpos) htoNat_le
    linarith

end GlobalScaleCollapse

end Papers.arxiv_2509_20618
