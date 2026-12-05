module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, "Gabor frames
   for functions supported on a semi-axis", arXiv:2505.14207, https://arxiv.org/abs/2505.14207,
   DOI: https://doi.org/10.1016/j.acha.2026.101892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_14207/README.md.
-/

public import PaperLib.Analysis.Gabor.IrregularRonShen
public import Papers.arxiv_2505_14207.Basic

import PaperLib.Analysis.Gabor.MatrixLowerBound

/-!
# Semi-Irregular Gabor Frames for Stably Decreasing Windows (`arXiv:2505.14207`)

Semi-irregular Ron--Shen frame criterion for `(0, β)`-invariant Gabor sets, the semi-irregular
Gabor frame theorem for stably decreasing windows supported on `[0, ∞)` with a positive left
limit at `α⁻` and boundedly separated, `α`-dense shifts `Λ = range lam`, a genuine non-lattice
exponential-window frame witness, and a gap-sharpness counterexample, formalizing the
semi-irregular results of Yurii Belov and Aleksei Kulikov, *Gabor frames for functions supported on
a semi-axis* (`GF_on_semiaxis.tex`).

## Main declarations

- Semi-irregular Ron--Shen criterion (`Papers.arxiv_2505_14207`):
  `semiIrregular_ronShen_criterion`, `semiIrregular_ronShen_exists_iff`,
  `semiIrregular_ronShen_prod_iff`.
- Semi-irregular Gabor frames for stably decreasing windows (`Papers.arxiv_2505_14207`):
  `gaborSetFrame_semiIrregular_stablyDecreasing`.
- Non-lattice witness & sharpness (`Papers.arxiv_2505_14207`):
  `isGaborSetFrame_exp_neg_nonLattice`, `not_isGaborSetFrame_exp_neg_indicator_Icc_two_one`.

## Source correspondence

From `GF_on_semiaxis.tex`:
- `\label{newron}` (with `(β * A, β * B)` scaling and explicit `Λ.Countable`):
  `semiIrregular_ronShen_criterion`, `semiIrregular_ronShen_exists_iff`,
  `semiIrregular_ronShen_prod_iff`.
- `\label{irrth}`: `gaborSetFrame_semiIrregular_stablyDecreasing`.
- Concrete non-lattice and gap-sharpness witnesses: `isGaborSetFrame_exp_neg_nonLattice`,
  `not_isGaborSetFrame_exp_neg_indicator_Icc_two_one`.

## Formalization Notes

One statement discrepancy and one formalization note in `\label{newron}` (`GF_on_semiaxis.tex`,
lines 338--346, recorded in `README.md#formalization-notes`) are addressed in
`semiIrregular_ronShen_criterion` and `semiIrregular_ronShen_exists_iff`:
1. **Rescaled $\beta$ frame-bound factor**: `\label{newron}` states the pre-Gramian bounds as
   $(A / \beta, B / \beta)$, whereas the source proof yields $M_x = \frac{1}{\beta} G_x^* G_x$; the
   exact equivalence holds with $(\beta A, \beta B)$ replacing $(A / \beta, B / \beta)$.
2. **Explicit countability (`hΛ : Λ.Countable`)**: line 339 describes $\Lambda \subset \mathbb{R}$
   and $c_\lambda$ as a "sequence of numbers"; the formalization makes `hΛ : Λ.Countable` explicit.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2505_14207

open Gabor

/-! ### Semi-irregular Ron--Shen criterion -/

/-- `(0, β)`-invariant semi-irregular Ron--Shen frame criterion with explicit frame bounds
`(A, B)`: for `g ∈ L²(ℝ, ℂ)`, `β > 0`, countable `Λ ⊆ ℝ`, and `c : Λ → ℝ`, the system over
`semiIrregularSet β Λ c` is an `(A, B)`-frame of `L²(ℝ, ℂ)` if and only if `0 < A ≤ B` and for
almost every `x : ℝ` and all `v ∈ ℓ²(ℤ)`, `semiIrregularPreGramian g β Λ c x v` converges
entrywise and satisfies `(β * A) * ‖v‖² ≤ ‖G_x v‖² ≤ (β * B) * ‖v‖²`.

Uses the exact pre-Gramian scaling `(β * A, β * B)` matching `M_x = β⁻¹ G_x^* G_x` (adjusting
`(A / β, B / β)` in the source statement) and makes `hΛ : Λ.Countable` explicit. -/
theorem semiIrregular_ronShen_criterion {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ} (hΛ : Λ.Countable) (c : Λ → ℝ) {A B : ℝ} :
    IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) A B ↔
      0 < A ∧ A ≤ B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ, Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
        (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
        Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
          (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) :=
  isGaborSetFrameWithBounds_semiIrregular_iff hg hβ hΛ c

/-- Existential repaired `(0, β)`-invariant semi-irregular Ron--Shen frame criterion: for
`g ∈ L²(ℝ, ℂ)`, `β > 0`, countable `Λ ⊆ ℝ`, and `c : Λ → ℝ`, `IsGaborSetFrame` holds for
`semiIrregularSet β Λ c` if and only if there exist `0 < A ≤ B` satisfying the almost-everywhere
pre-Gramian `ℓ²` bounds with scaling `(β * A, β * B)`. -/
theorem semiIrregular_ronShen_exists_iff {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ} (hΛ : Λ.Countable) (c : Λ → ℝ) :
    IsGaborSetFrame g (semiIrregularSet β Λ c) ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
        (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
        Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
          (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) :=
  isGaborSetFrame_semiIrregular_iff hg hβ hΛ c

/-- Zero-shift Cartesian product specialization of the repaired semi-irregular Ron--Shen
criterion for `(Set.range lam) ×ˢ (Set.range fun n : ℤ ↦ β * (n : ℝ))` with injective
`lam : ℤ → ℝ`. -/
theorem semiIrregular_ronShen_prod_iff {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {lam : ℤ → ℝ} (hlam : Function.Injective lam) :
    IsGaborSetFrame g (Set.range lam ×ˢ Set.range fun n : ℤ ↦ β * (n : ℝ)) ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
        (∀ k : ℤ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - lam k) * v n) ∧
        Summable (fun k : ℤ ↦ ‖∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n‖ ^ 2) ∧
        (β * A) * (∑' n : ℤ, ‖v n‖ ^ 2) ≤
          (∑' k : ℤ, ‖∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n‖ ^ 2) ∧
        (∑' k : ℤ, ‖∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n‖ ^ 2) ≤
          (β * B) * (∑' n : ℤ, ‖v n‖ ^ 2) := by
  have hprod : Set.range lam ×ˢ Set.range (fun n : ℤ ↦ β * (n : ℝ)) =
      Set.range fun p : ℤ × ℤ ↦ (lam p.1, β * (p.2 : ℝ)) := by
    ext ⟨a, b⟩
    simp only [mem_prod, mem_range, Prod.mk.injEq, Prod.exists]
    exact ⟨fun ⟨⟨k, hk⟩, ⟨n, hn⟩⟩ ↦ ⟨k, n, hk, hn⟩, fun ⟨k, n, hk, hn⟩ ↦ ⟨⟨k, hk⟩, ⟨n, hn⟩⟩⟩
  rw [hprod]
  exact isGaborSetFrame_range_prod_iff hg hβ hlam

/-! ### Helper lemmas for stably decreasing semi-irregular frames -/

private lemma stablyDecreasing_le_of_tendsto_left {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    {α L : ℝ} (hL : Tendsto g (𝓝[<] α) (𝓝 L)) {y : ℝ} (hy0 : 0 ≤ y) (hyα : y < α) :
    L ≤ g y := by
  have hmem : Set.Ioo y α ∈ 𝓝[<] α := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hyα)) self_mem_nhdsWithin
  exact le_of_tendsto hL (Filter.eventually_of_mem hmem fun z hz ↦ hg.le_of_le hy0 hz.1.le)

private lemma stablyDecreasing_shift_step_pow {g : ℝ → ℝ} {β q : ℝ}
    (hβ : 0 < β) (hq0 : 0 < q) (hq : ∀ y : ℝ, 0 ≤ y → g (y + 1 / β) ≤ q * g y)
    {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    g (y + (j : ℝ) / β) ≤ g y * q ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hyj : 0 ≤ y + (j : ℝ) / β := add_nonneg hy (div_nonneg (Nat.cast_nonneg j) hβ.le)
    calc
      g (y + ((j + 1 : ℕ) : ℝ) / β) = g ((y + (j : ℝ) / β) + 1 / β) := by
          congr 1; push_cast; ring
      _ ≤ q * g (y + (j : ℝ) / β) := hq _ hyj
      _ ≤ q * (g y * q ^ j) := mul_le_mul_of_nonneg_left ih hq0.le
      _ = g y * q ^ (j + 1) := by ring

private lemma strictMono_of_step {α : ℝ} {lam : ℤ → ℝ}
    (hstep : ∀ n : ℤ, 0 < lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ α) :
    StrictMono lam :=
  strictMono_int_of_lt_succ fun n ↦ sub_pos.mp (hstep n).1

private lemma lam_sep_mul {lam : ℤ → ℝ} {m : ℕ}
    (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) :
    1 ≤ m ∧ ∀ (j : ℕ) (n : ℤ), (j : ℝ) ≤ lam (n + ((j * m : ℕ) : ℤ)) - lam n := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    have h0 := hm 0
    simp [hm'] at h0
    norm_num at h0
  refine ⟨hm_pos, fun j ↦ ?_⟩
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    have h1 := hm (n + ((j * m : ℕ) : ℤ))
    have h2 := ih n
    have heq : n + (((j + 1) * m : ℕ) : ℤ) = n + ((j * m : ℕ) : ℤ) + (m : ℤ) := by
      push_cast; ring
    rw [heq]
    push_cast at h1 h2 ⊢
    linarith

private lemma lam_diff_ge_div {lam : ℤ → ℝ} (hmono : StrictMono lam) {m : ℕ}
    (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) {k k' : ℤ} (hk : k' ≤ k) :
    (((k - k').toNat / m : ℕ) : ℝ) ≤ lam k - lam k' := by
  obtain ⟨_, hmul⟩ := lam_sep_mul hm
  have hle : k' + ((((k - k').toNat / m) * m : ℕ) : ℤ) ≤ k := by
    have hdiv : ((k - k').toNat / m) * m ≤ (k - k').toNat := Nat.div_mul_le_self _ _
    omega
  have hmono_le : lam (k' + ((((k - k').toNat / m) * m : ℕ) : ℤ)) ≤ lam k := hmono.monotone hle
  linarith [hmul ((k - k').toNat / m) k']

private lemma existsUnique_lam_interval {lam : ℤ → ℝ} (hmono : StrictMono lam) {m : ℕ}
    (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) (y : ℝ) :
    ∃! k : ℤ, lam k ≤ y ∧ y < lam (k + 1) := by
  obtain ⟨_, hmul⟩ := lam_sep_mul hm
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt (y - lam 0)
  obtain ⟨j₂, hj₂⟩ := exists_nat_ge (lam 0 - y)
  let a : ℤ := -((j₂ * m : ℕ) : ℤ)
  let b : ℤ := ((j₁ * m : ℕ) : ℤ)
  have ha : lam a ≤ y := by
    have h := hmul j₂ a
    rw [show a + ((j₂ * m : ℕ) : ℤ) = 0 by dsimp [a]; ring] at h
    linarith
  have hb : y < lam b := by
    have h := hmul j₁ 0
    rw [zero_add] at h
    push_cast at h
    dsimp [b]
    linarith
  have hab : a ≤ b := hmono.le_iff_le.mp (ha.trans hb.le)
  let S : Finset ℤ := (Finset.Icc a b).filter fun k ↦ lam k ≤ y
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, ha⟩
  let k : ℤ := S.max' ⟨a, haS⟩
  have hkS : k ∈ S := S.max'_mem ⟨a, haS⟩
  have hk_icc : k ∈ Finset.Icc a b := (Finset.mem_filter.mp hkS).1
  have hk_le : lam k ≤ y := (Finset.mem_filter.mp hkS).2
  have hk_lt_b : k < b := by
    by_contra hnot
    have hkb : k = b := le_antisymm (Finset.mem_Icc.mp hk_icc).2 (not_lt.mp hnot)
    rw [hkb] at hk_le
    exact hb.not_ge hk_le
  have hk1_gt : y < lam (k + 1) := by
    by_contra hnot
    have hk1_mem : k + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk_icc).1], by omega⟩,
        not_lt.mp hnot⟩
    have := S.le_max' (k + 1) hk1_mem
    omega
  refine ⟨k, ⟨hk_le, hk1_gt⟩, fun k' ⟨hk'1, hk'2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : lam (k' + 1) ≤ lam k := hmono.monotone (by omega)
    linarith
  · have : lam (k + 1) ≤ lam k' := hmono.monotone (by omega)
    linarith

private noncomputable def lamRowSelection {α β : ℝ} (hβ : 0 < β) (hαβ : α * β ≤ 1)
    {lam : ℤ → ℝ} (hstep : ∀ n : ℤ, 0 < lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ α)
    {m : ℕ} (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) (x : ℝ) : ℤ ↪ ℤ :=
  let hmono := strictMono_of_step hstep
  let r : ℤ → ℤ := fun n ↦ (existsUnique_lam_interval hmono hm (x + (n : ℝ) / β)).choose
  have hr_spec : ∀ n : ℤ, lam (r n) ≤ x + (n : ℝ) / β ∧ x + (n : ℝ) / β < lam (r n + 1) :=
    fun n ↦ (existsUnique_lam_interval hmono hm (x + (n : ℝ) / β)).choose_spec.1
  { toFun := r
    inj' := fun n₁ n₂ h ↦ by
      by_contra hne
      have hα_le : α ≤ 1 / β := (le_div_iff₀ hβ).mpr hαβ
      have h1 := hr_spec n₁
      have h2 := hr_spec n₂
      rw [h] at h1
      have hstep_r : lam (r n₂ + 1) - lam (r n₂) ≤ α := (hstep (r n₂)).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap : 1 / β ≤ ((n₂ : ℝ) - (n₁ : ℝ)) / β := by
          refine div_le_div_of_nonneg_right ?_ hβ.le
          exact_mod_cast (show (1 : ℤ) ≤ n₂ - n₁ by omega)
        have hdiff : ((n₂ : ℝ) - (n₁ : ℝ)) / β = (x + (n₂ : ℝ) / β) - (x + (n₁ : ℝ) / β) := by ring
        linarith
      · have hgap : 1 / β ≤ ((n₁ : ℝ) - (n₂ : ℝ)) / β := by
          refine div_le_div_of_nonneg_right ?_ hβ.le
          exact_mod_cast (show (1 : ℤ) ≤ n₁ - n₂ by omega)
        have hdiff : ((n₁ : ℝ) - (n₂ : ℝ)) / β = (x + (n₁ : ℝ) / β) - (x + (n₂ : ℝ) / β) := by ring
        linarith }

private lemma lamRowSelection_spec {α β : ℝ} (hβ : 0 < β) (hαβ : α * β ≤ 1)
    {lam : ℤ → ℝ} (hstep : ∀ n : ℤ, 0 < lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ α)
    {m : ℕ} (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) (x : ℝ) (n : ℤ) :
    lam (lamRowSelection hβ hαβ hstep hm x n) ≤ x + (n : ℝ) / β ∧
      x + (n : ℝ) / β < lam (lamRowSelection hβ hαβ hstep hm x n + 1) :=
  (existsUnique_lam_interval (strictMono_of_step hstep) hm (x + (n : ℝ) / β)).choose_spec.1

private lemma summable_int_ite_nonneg (u : ℕ → ℝ) (hu : Summable u) :
    Summable (fun d : ℤ ↦ if 0 ≤ d then u d.toNat else 0) ∧
      (∑' d : ℤ, if 0 ≤ d then u d.toNat else 0) = ∑' j : ℕ, u j := by
  let F : ℤ → ℝ := fun d ↦ if 0 ≤ d then u d.toNat else 0
  have h1 : Summable (fun j : ℕ ↦ F j) := hu.congr fun j ↦ by dsimp only [F]; simp
  have h2 : Summable (fun j : ℕ ↦ F (-(j + 1 : ℤ))) :=
    summable_zero.congr fun j ↦ by dsimp only [F]; rw [ite_eq_right (by omega)]
  refine ⟨Summable.of_nat_of_neg_add_one (f := F) h1 h2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := F) h1 h2]
  have hs1 : (∑' j : ℕ, F j) = ∑' j : ℕ, u j := tsum_congr fun j ↦ by dsimp only [F]; simp
  have hs2 : (∑' j : ℕ, F (-(j + 1 : ℤ))) = 0 := by
    rw [show (fun j : ℕ ↦ F (-(j + 1 : ℤ))) = fun _ ↦ 0 from
      funext fun j ↦ by dsimp only [F]; exact ite_eq_right (by omega), tsum_zero]
  rw [hs1, hs2, add_zero]

private lemma summable_pow_div_nat {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m : ℕ} (hm : 0 < m) :
    Summable (fun d : ℕ ↦ q ^ (d / m)) ∧
      (∑' d : ℕ, q ^ (d / m)) = (m : ℝ) / (1 - q) := by
  let e : ℕ × Fin m ≃ ℕ :=
    { toFun := fun p ↦ m * p.1 + p.2.1
      invFun := fun d ↦ (d / m, ⟨d % m, Nat.mod_lt d hm⟩)
      left_inv := fun ⟨j, r⟩ ↦ Prod.ext
        (by dsimp only; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero])
        (Fin.ext (by simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]))
      right_inv := fun d ↦ Nat.div_add_mod d m }
  have hcomp : (fun d : ℕ ↦ q ^ (d / m)) ∘ e = fun p : ℕ × Fin m ↦ q ^ p.1 := by
    ext ⟨j, r⟩
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Nat.mul_add_div hm,
      Nat.div_eq_of_lt r.isLt, add_zero]
  have hgeom := summable_geometric_of_lt_one hq0 hq1
  have hprod : Summable (fun p : ℕ × Fin m ↦ q ^ p.1) :=
    (summable_prod_of_nonneg fun _ ↦ pow_nonneg hq0 _).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa [tsum_fintype] using hgeom.mul_left (m : ℝ)⟩
  have hsum : Summable (fun d : ℕ ↦ q ^ (d / m)) := by
    rw [← e.summable_iff, hcomp]; exact hprod
  refine ⟨hsum, ?_⟩
  calc
    ∑' d : ℕ, q ^ (d / m) = ∑' p : ℕ × Fin m, ((fun d : ℕ ↦ q ^ (d / m)) ∘ e) p :=
        (e.tsum_eq _).symm
    _ = ∑' p : ℕ × Fin m, q ^ p.1 := by rw [hcomp]
    _ = ∑' j : ℕ, ∑' _ : Fin m, q ^ j := hprod.tsum_prod
    _ = (m : ℝ) / (1 - q) := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        rw [div_eq_mul_inv, mul_comm]

private lemma preGramian_row_schur {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {g : ℝ → ℝ} (hg : IsStablyDecreasing g) (hsupp : ∀ x < 0, g x = 0)
    (hq : ∀ y : ℝ, 0 ≤ y → g (y + 1 / β) ≤ q * g y) (lam : ℤ → ℝ) (x : ℝ) (k : ℤ) :
    Summable (fun n : ℤ ↦ ‖(g (x + (n : ℝ) / β - lam k) : ℂ)‖) ∧
      (∑' n : ℤ, ‖(g (x + (n : ℝ) / β - lam k) : ℂ)‖) ≤ g 0 / (1 - q) := by
  let n₀ : ℤ := ⌈β * (lam k - x)⌉
  let maj : ℤ → ℝ := fun n ↦ if n₀ ≤ n then g 0 * q ^ (n - n₀).toNat else 0
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  have hmaj_nn : ∀ n : ℤ, 0 ≤ maj n := fun n ↦ by
    dsimp only [maj]; split_ifs <;> positivity
  have hpt : ∀ n : ℤ, ‖(g (x + (n : ℝ) / β - lam k) : ℂ)‖ ≤ maj n := fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hn : n₀ ≤ n
    · have hyn₀ : 0 ≤ x + (n₀ : ℝ) / β - lam k := by
        have hle : β * (lam k - x) ≤ (n₀ : ℝ) := Int.le_ceil _
        have hdiv : lam k - x ≤ (n₀ : ℝ) / β := (le_div_iff₀ hβ).mpr (by linarith)
        linarith
      let j : ℕ := (n - n₀).toNat
      have hnj : n = n₀ + (j : ℤ) := by dsimp [j]; omega
      have hyn : 0 ≤ x + (n : ℝ) / β - lam k := by
        have hle : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact hyn₀.trans (by linarith [div_le_div_of_nonneg_right hle hβ.le])
      have harg : x + (n : ℝ) / β - lam k = (x + (n₀ : ℝ) / β - lam k) + (j : ℝ) / β := by
        rw [hnj]; push_cast; ring
      have hpow := (stablyDecreasing_shift_step_pow hβ hq0 hq hyn₀ j).trans
        (mul_le_mul_of_nonneg_right (hg.le_of_le le_rfl hyn₀) (pow_nonneg hq0.le j))
      dsimp only [maj]
      rw [ite_eq_left hn, abs_of_nonneg (hg.nonneg hyn), harg]
      exact hpow
    · have hn_lt : (n : ℝ) ≤ (n₀ : ℝ) - 1 := by exact_mod_cast (by omega : n ≤ n₀ - 1)
      have hceil : (n₀ : ℝ) - 1 < β * (lam k - x) := by
        linarith [Int.ceil_lt_add_one (β * (lam k - x))]
      have hneg : x + (n : ℝ) / β - lam k < 0 := by
        have hdiv : (n : ℝ) / β < lam k - x := (div_lt_iff₀ hβ).mpr (by linarith)
        linarith
      rw [hsupp _ hneg, abs_zero]
      exact hmaj_nn n
  obtain ⟨hbase_sum, hbase_eq⟩ := summable_int_ite_nonneg (fun j : ℕ ↦ g 0 * q ^ j)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (g 0))
  have hmaj_eq : ∀ d : ℤ, maj ((Equiv.addLeft n₀) d) = if 0 ≤ d then g 0 * q ^ d.toNat else 0 :=
    fun d ↦ by dsimp only [maj, Equiv.addLeft]; simp
  have hmaj_sum : Summable maj :=
    (Equiv.addLeft n₀).summable_iff.mp (hbase_sum.congr fun d ↦ (hmaj_eq d).symm)
  have hrow := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hmaj_sum
  refine ⟨hrow, (hrow.tsum_le_tsum hpt hmaj_sum).trans_eq ?_⟩
  rw [← (Equiv.addLeft n₀).tsum_eq maj, tsum_congr hmaj_eq, hbase_eq, tsum_mul_left,
    tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]

private lemma preGramian_col_schur {β q₁ : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1)
    {g : ℝ → ℝ} (hg : IsStablyDecreasing g) (hsupp : ∀ x < 0, g x = 0)
    (hq₁ : ∀ y : ℝ, 0 ≤ y → g y ≤ g 0 * q₁ ^ ⌊y / 1⌋₊) {lam : ℤ → ℝ}
    (hmono : StrictMono lam) {m : ℕ} (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n)
    (x : ℝ) (n : ℤ) :
    Summable (fun k : ℤ ↦ ‖(g (x + (n : ℝ) / β - lam k) : ℂ)‖) ∧
      (∑' k : ℤ, ‖(g (x + (n : ℝ) / β - lam k) : ℂ)‖) ≤ g 0 * ((m : ℝ) / (1 - q₁)) := by
  obtain ⟨hm_pos, _⟩ := lam_sep_mul hm
  obtain ⟨k₀, ⟨hk₀_le, hk₀_gt⟩, _⟩ := existsUnique_lam_interval hmono hm (x + (n : ℝ) / β)
  let maj : ℤ → ℝ := fun k ↦ if k ≤ k₀ then g 0 * q₁ ^ ((k₀ - k).toNat / m) else 0
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  have hmaj_nn : ∀ k : ℤ, 0 ≤ maj k := fun k ↦ by dsimp only [maj]; split_ifs <;> positivity
  have hpt : ∀ k : ℤ, ‖(g (x + (n : ℝ) / β - lam k) : ℂ)‖ ≤ maj k := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hk : k ≤ k₀
    · have hyk : 0 ≤ x + (n : ℝ) / β - lam k := by
        linarith [hmono.monotone hk]
      have hdiff : (((k₀ - k).toNat / m : ℕ) : ℝ) ≤ x + (n : ℝ) / β - lam k :=
        (lam_diff_ge_div hmono hm hk).trans (by linarith)
      have hfl : (k₀ - k).toNat / m ≤ ⌊(x + (n : ℝ) / β - lam k) / 1⌋₊ := by
        rw [div_one]; exact Nat.le_floor hdiff
      have hpow : q₁ ^ ⌊(x + (n : ℝ) / β - lam k) / 1⌋₊ ≤ q₁ ^ ((k₀ - k).toNat / m) :=
        pow_le_pow_of_le_one hq₁0.le hq₁1.le hfl
      dsimp only [maj]
      rw [ite_eq_left hk, abs_of_nonneg (hg.nonneg hyk)]
      exact (hq₁ _ hyk).trans (mul_le_mul_of_nonneg_left hpow hg0)
    · have hk1 : k₀ + 1 ≤ k := by omega
      have hneg : x + (n : ℝ) / β - lam k < 0 := by
        linarith [hmono.monotone hk1]
      rw [hsupp _ hneg, abs_zero]
      exact hmaj_nn k
  obtain ⟨hdiv_sum, hdiv_eq⟩ := summable_pow_div_nat hq₁0.le hq₁1 hm_pos
  obtain ⟨hbase_sum, hbase_eq⟩ := summable_int_ite_nonneg (fun d : ℕ ↦ g 0 * q₁ ^ (d / m))
    (hdiv_sum.mul_left (g 0))
  have hmaj_eq : ∀ d : ℤ, maj ((Equiv.subLeft k₀) d) =
      if 0 ≤ d then g 0 * q₁ ^ (d.toNat / m) else 0 := fun d ↦ by
    dsimp only [maj, Equiv.subLeft]; simp
  have hmaj_sum : Summable maj :=
    (Equiv.subLeft k₀).summable_iff.mp (hbase_sum.congr fun d ↦ (hmaj_eq d).symm)
  have hcol := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hmaj_sum
  refine ⟨hcol, (hcol.tsum_le_tsum hpt hmaj_sum).trans_eq ?_⟩
  rw [← (Equiv.subLeft k₀).tsum_eq maj, tsum_congr hmaj_eq, hbase_eq, tsum_mul_left, hdiv_eq]

private lemma diagDominant_bounds_for_D {α β q L : ℝ} (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hsupp : ∀ x < 0, g x = 0) (hq : ∀ y : ℝ, 0 ≤ y → g (y + 1 / β) ≤ q * g y)
    (hL_ge : ∀ y : ℝ, 0 ≤ y → y < α → L ≤ g y) {lam : ℤ → ℝ}
    (hstep : ∀ n : ℤ, 0 < lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ α)
    {m : ℕ} (hm : ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) (x : ℝ) :
    let r := lamRowSelection hβ hαβ hstep hm x
    let D : ℤ → ℤ → ℂ := fun k j ↦
      (g (x + (j : ℝ) / β - lam k) : ℂ) -
        (q : ℂ) * (g (x + ((j - 1 : ℤ) : ℝ) / β - lam k) : ℂ)
    (∀ n : ℤ, L ≤ ‖D (r n) n‖) ∧
      (∀ n j : ℤ, ‖D (r n) j‖ ≤ g 0 * q ^ (j - n).natAbs) ∧
      (∀ n : ℤ, (∑' j : ℤ, if j = n then 0 else ‖D (r n) j‖) ≤ q * ‖D (r n) n‖) := by
  intro r D
  have hr := lamRowSelection_spec hβ hαβ hstep hm x
  have hα_le : α ≤ 1 / β := (le_div_iff₀ hβ).mpr hαβ
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  have hdiag : ∀ n : ℤ, L ≤ ‖D (r n) n‖ ∧ D (r n) n = (g (x + (n : ℝ) / β - lam (r n)) : ℂ) ∧
      ‖D (r n) n‖ = g (x + (n : ℝ) / β - lam (r n)) := fun n ↦ by
    have hyn : 0 ≤ x + (n : ℝ) / β - lam (r n) := sub_nonneg.mpr (hr n).1
    have hyα : x + (n : ℝ) / β - lam (r n) < α := by
      linarith [(hr n).2, (hstep (r n)).2]
    have hyprev : x + ((n - 1 : ℤ) : ℝ) / β - lam (r n) < 0 := by
      rw [show x + ((n - 1 : ℤ) : ℝ) / β - lam (r n) =
        (x + (n : ℝ) / β - lam (r n)) - 1 / β by push_cast; ring]
      linarith
    have hD_eq : D (r n) n = (g (x + (n : ℝ) / β - lam (r n)) : ℂ) := by
      dsimp only [D]; rw [hsupp _ hyprev, Complex.ofReal_zero, mul_zero, sub_zero]
    have hnorm : ‖D (r n) n‖ = g (x + (n : ℝ) / β - lam (r n)) := by
      rw [hD_eq, Complex.norm_real, Real.norm_of_nonneg (hg.nonneg hyn)]
    exact ⟨hnorm.symm ▸ hL_ge _ hyn hyα, hD_eq, hnorm⟩
  have hlt : ∀ n j : ℤ, j < n → D (r n) j = 0 := fun n j hjn ↦ by
    have hyα : x + (n : ℝ) / β - lam (r n) < 1 / β := by
      linarith [(hr n).2, (hstep (r n)).2]
    have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : j ≤ n - 1)
    have hj1 : x + (j : ℝ) / β - lam (r n) < 0 := by
      have hdiv : ((j : ℝ) - (n : ℝ)) / β ≤ -(1 / β) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) hβ.le
      have : x + (j : ℝ) / β - lam (r n) =
          (x + (n : ℝ) / β - lam (r n)) + ((j : ℝ) - (n : ℝ)) / β := by ring
      linarith
    have hj2 : x + ((j - 1 : ℤ) : ℝ) / β - lam (r n) < 0 := by
      have : x + ((j - 1 : ℤ) : ℝ) / β - lam (r n) =
          (x + (j : ℝ) / β - lam (r n)) - 1 / β := by push_cast; ring
      linarith [one_div_pos.mpr hβ]
    dsimp only [D]
    rw [hsupp _ hj1, hsupp _ hj2, Complex.ofReal_zero, mul_zero, sub_zero]
  have hdec : ∀ n j : ℤ, ‖D (r n) j‖ ≤ g 0 * q ^ (j - n).natAbs := fun n j ↦ by
    rcases lt_trichotomy j n with hjn | hjn_eq | hnj
    · rw [hlt n j hjn, norm_zero]; positivity
    · rw [hjn_eq, (hdiag n).2.2, sub_self, Int.natAbs_zero, pow_zero, mul_one]
      exact hg.le_of_le le_rfl (sub_nonneg.mpr (hr n).1)
    · let l : ℕ := (j - n - 1).toNat
      have hjl : j = n + ((l + 1 : ℕ) : ℤ) := by dsimp [l]; omega
      have hnat : (j - n).natAbs = l + 1 := by rw [hjl]; omega
      have hyn : 0 ≤ x + (n : ℝ) / β - lam (r n) := sub_nonneg.mpr (hr n).1
      have hyl : 0 ≤ x + ((n + (l : ℤ) : ℤ) : ℝ) / β - lam (r n) := by
        push_cast
        rw [add_div]
        linarith [div_nonneg (Nat.cast_nonneg l) hβ.le]
      have harg1 : x + (j : ℝ) / β - lam (r n) =
          (x + ((n + (l : ℤ) : ℤ) : ℝ) / β - lam (r n)) + 1 / β := by
        rw [hjl]; push_cast; ring
      have harg2 : x + ((j - 1 : ℤ) : ℝ) / β - lam (r n) =
          (x + (n : ℝ) / β - lam (r n)) + (l : ℝ) / β := by
        rw [hjl]; push_cast; ring
      have hsub_le : g (x + (j : ℝ) / β - lam (r n)) ≤
          q * g (x + ((j - 1 : ℤ) : ℝ) / β - lam (r n)) := by
        rw [harg1, harg2, show (x + (n : ℝ) / β - lam (r n)) + (l : ℝ) / β =
          x + ((n + (l : ℤ) : ℤ) : ℝ) / β - lam (r n) by push_cast; ring]
        exact hq _ hyl
      have hD_real : D (r n) j =
          ((g (x + (j : ℝ) / β - lam (r n)) -
            q * g (x + ((j - 1 : ℤ) : ℝ) / β - lam (r n)) : ℝ) : ℂ) := by
        dsimp only [D]; push_cast; rfl
      have hD_norm : ‖D (r n) j‖ =
          q * g (x + ((j - 1 : ℤ) : ℝ) / β - lam (r n)) -
            g (x + (j : ℝ) / β - lam (r n)) := by
        rw [hD_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hsub_le)]
        ring
      have harg1_ge : 0 ≤ x + (j : ℝ) / β - lam (r n) := by
        rw [harg1]; exact add_nonneg hyl (one_div_pos.mpr hβ).le
      have hpow : g (x + ((j - 1 : ℤ) : ℝ) / β - lam (r n)) ≤ g 0 * q ^ l := by
        rw [harg2]
        exact (stablyDecreasing_shift_step_pow hβ hq0 hq hyn l).trans
          (mul_le_mul_of_nonneg_right (hg.le_of_le le_rfl hyn) (pow_nonneg hq0.le l))
      rw [hD_norm, hnat, pow_succ']
      linarith [hg.nonneg harg1_ge, mul_le_mul_of_nonneg_left hpow hq0.le]
  have hdom : ∀ n : ℤ, (∑' j : ℤ, if j = n then 0 else ‖D (r n) j‖) ≤ q * ‖D (r n) n‖ := by
    intro n
    have hyn : 0 ≤ x + (n : ℝ) / β - lam (r n) := sub_nonneg.mpr (hr n).1
    let a : ℕ → ℝ := fun l ↦ g ((x + (n : ℝ) / β - lam (r n)) + (l : ℝ) / β)
    have ha_nn : ∀ l : ℕ, 0 ≤ a l := fun l ↦
      hg.nonneg (add_nonneg hyn (div_nonneg (Nat.cast_nonneg l) hβ.le))
    have ha_step : ∀ l : ℕ, a (l + 1) ≤ q * a l := fun l ↦ by
      have harg : (x + (n : ℝ) / β - lam (r n)) + ((l + 1 : ℕ) : ℝ) / β =
          ((x + (n : ℝ) / β - lam (r n)) + (l : ℝ) / β) + 1 / β := by push_cast; ring
      dsimp only [a]; rw [harg]
      exact hq _ (add_nonneg hyn (div_nonneg (Nat.cast_nonneg l) hβ.le))
    have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn
      (fun l ↦ (stablyDecreasing_shift_step_pow hβ hq0 hq hyn l).trans
        (mul_le_mul_of_nonneg_right (hg.le_of_le le_rfl hyn) (pow_nonneg hq0.le l)))
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (g 0))
    have ha_succ_sum : Summable (fun l : ℕ ↦ a (l + 1)) :=
      ha_sum.comp_injective Nat.succ_injective
    let f : ℤ → ℝ := fun d ↦ if n + d = n then 0 else ‖D (r n) (n + d)‖
    have hf_pos : ∀ l : ℕ, f ((l : ℤ) + 1) = q * a l - a (l + 1) := fun l ↦ by
      dsimp only [f]
      rw [ite_eq_right (by omega : n + ((l : ℤ) + 1) ≠ n)]
      have harg1 : x + ((n + ((l : ℤ) + 1) : ℤ) : ℝ) / β - lam (r n) =
          (x + (n : ℝ) / β - lam (r n)) + ((l + 1 : ℕ) : ℝ) / β := by push_cast; ring
      have harg2 : x + (((n + ((l : ℤ) + 1) - 1 : ℤ) : ℝ)) / β - lam (r n) =
          (x + (n : ℝ) / β - lam (r n)) + (l : ℝ) / β := by push_cast; ring
      have hD_real : D (r n) (n + ((l : ℤ) + 1)) = ((a (l + 1) - q * a l : ℝ) : ℂ) := by
        dsimp only [D, a]; rw [harg1, harg2]; push_cast; rfl
      rw [hD_real, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (ha_step l))]
      ring
    have hf_neg : ∀ l : ℕ, f (-((l : ℤ) + 1)) = 0 := fun l ↦ by
      dsimp only [f]
      split_ifs
      · rfl
      · rw [hlt n (n + (-((l : ℤ) + 1))) (by omega), norm_zero]
    have hf_pos_sum : Summable (fun l : ℕ ↦ f ((l : ℤ) + 1)) := by
      simp_rw [hf_pos]; exact (ha_sum.mul_left q).sub ha_succ_sum
    have hf_neg_sum : Summable (fun l : ℕ ↦ f (-((l : ℤ) + 1))) := by
      simp_rw [hf_neg]; exact summable_zero
    rw [← (Equiv.addLeft n).tsum_eq (fun j ↦ if j = n then 0 else ‖D (r n) j‖)]
    change ∑' d : ℤ, f d ≤ q * ‖D (r n) n‖
    have hf0 : f 0 = 0 := by simp [f]
    rw [tsum_of_add_one_of_neg_add_one (f := f) hf_pos_sum hf_neg_sum, hf0, add_zero]
    rw [tsum_congr hf_neg, tsum_zero, add_zero, tsum_congr hf_pos]
    rw [(ha_sum.mul_left q).tsum_sub ha_succ_sum, tsum_mul_left, ha_sum.tsum_eq_zero_add]
    have hrest_nn : 0 ≤ (1 - q) * ∑' l : ℕ, a (l + 1) :=
      mul_nonneg (sub_nonneg.mpr hq1.le) (tsum_nonneg fun l ↦ ha_nn (l + 1))
    have ha0 : a 0 = g (x + (n : ℝ) / β - lam (r n)) := by dsimp only [a]; simp
    rw [(hdiag n).2.2, ← ha0]
    linarith
  exact ⟨fun n ↦ (hdiag n).1, hdec, hdom⟩

/-! ### Main theorem -/

/-- **Semi-irregular Gabor frame theorem for stably decreasing windows**: let `α, β > 0` with
`α * β ≤ 1`, let `g : ℝ → ℝ` satisfy `g ∈ L²(ℝ)` (`MemLp (fun x ↦ (g x : ℂ)) 2 volume`),
vanish on `(-∞, 0)`, be stably decreasing on `[0, ∞)`, and have a strictly positive left limit
`L > 0` as `x → α⁻`. If `lam : ℤ → ℝ` satisfies `0 < lam (n + 1) - lam n ≤ α` for all `n : ℤ`
and `1 ≤ lam (n + m) - lam n` for some `m : ℕ` and all `n : ℤ`, then the semi-irregular Gabor
system over `(Set.range lam) ×ˢ (Set.range fun n : ℤ ↦ β * (n : ℝ))` is a frame for
`L²(ℝ, ℂ)`. -/
theorem gaborSetFrame_semiIrregular_stablyDecreasing {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) {g : ℝ → ℝ} (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume)
    (hsupp : ∀ x < 0, g x = 0) (hg : IsStablyDecreasing g) {L : ℝ} (hL_pos : 0 < L)
    (hL : Tendsto g (𝓝[<] α) (𝓝 L)) {lam : ℤ → ℝ}
    (hlam_step : ∀ n : ℤ, 0 < lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ α)
    (hlam_sep : ∃ m : ℕ, ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n) :
    IsGaborSetFrame (fun x ↦ (g x : ℂ)) (Set.range lam ×ˢ Set.range fun n : ℤ ↦ β * (n : ℝ)) := by
  have hmono : StrictMono lam := strictMono_of_step hlam_step
  obtain ⟨m, hm⟩ := hlam_sep
  obtain ⟨hm_pos, _⟩ := lam_sep_mul hm
  have hL_ge : ∀ y : ℝ, 0 ≤ y → y < α → L ≤ g y := fun y hy0 hyα ↦
    stablyDecreasing_le_of_tendsto_left hg hL hy0 hyα
  have hg0_pos : 0 < g 0 := hL_pos.trans_le (hL_ge 0 le_rfl hα)
  obtain ⟨q, hq0, hq1, hq⟩ := (isStablyDecreasing_iff.mp hg).2 (1 / β) (one_div_pos.mpr hβ)
  obtain ⟨q₁, hq₁0, hq₁1, hq₁⟩ := hg.le_mul_pow_div zero_lt_one
  obtain ⟨ε, hε, hlow_gen⟩ := exists_lower_bound_of_rowSelection_expDecay_diagDominant
    (ι := ℤ) hL_pos hg0_pos hq0 hq1
  let R₁ : ℝ := g 0 / (1 - q)
  let R₂ : ℝ := g 0 * ((m : ℝ) / (1 - q₁))
  have hR₁ : 0 ≤ R₁ := div_nonneg hg0_pos.le (sub_nonneg.mpr hq1.le)
  let L_low : ℝ := (ε / (1 + q)) ^ 2
  let R_up : ℝ := R₁ * R₂
  have hbound_x : ∀ (x : ℝ) (v : ℤ → ℂ), Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
      (∀ k : ℤ, Summable fun n : ℤ ↦ (g (x + (n : ℝ) / β - lam k) : ℂ) * v n) ∧
      Summable (fun k : ℤ ↦ ‖∑' n : ℤ, (g (x + (n : ℝ) / β - lam k) : ℂ) * v n‖ ^ 2) ∧
      L_low * (∑' n : ℤ, ‖v n‖ ^ 2) ≤
        (∑' k : ℤ, ‖∑' n : ℤ, (g (x + (n : ℝ) / β - lam k) : ℂ) * v n‖ ^ 2) ∧
      (∑' k : ℤ, ‖∑' n : ℤ, (g (x + (n : ℝ) / β - lam k) : ℂ) * v n‖ ^ 2) ≤
        R_up * (∑' n : ℤ, ‖v n‖ ^ 2) := by
    intro x v hv
    let G : ℤ → ℤ → ℂ := fun k n ↦ (g (x + (n : ℝ) / β - lam k) : ℂ)
    have hrow : ∀ k : ℤ, Summable (fun n : ℤ ↦ ‖G k n‖) ∧ (∑' n : ℤ, ‖G k n‖) ≤ R₁ :=
      fun k ↦ preGramian_row_schur hβ hq0 hq1 hg hsupp hq lam x k
    have hcol : ∀ n : ℤ, Summable (fun k : ℤ ↦ ‖G k n‖) ∧ (∑' k : ℤ, ‖G k n‖) ≤ R₂ :=
      fun n ↦ preGramian_col_schur hq₁0 hq₁1 hg hsupp hq₁ hmono hm x n
    obtain ⟨hG_row, hG_sum, hG_up⟩ := summable_matrixAction_sq_of_schur hR₁ hrow hcol hv
    simp_rw [matrixAction_apply] at hG_sum hG_up
    have hq_norm : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
    obtain ⟨w, hw_sum, hw_eq, hw_norm⟩ := exists_shift_sub_eq_of_summable_sq (q := (q : ℂ))
      (by rwa [hq_norm]) hv
    have hw_shift_sum : Summable (fun n : ℤ ↦ ‖(q : ℂ) * w (n + 1)‖ ^ 2) := by
      simp_rw [norm_mul, hq_norm, mul_pow]
      exact ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hw_sum).mul_left (q ^ 2)
    have hGw_row := (summable_matrixAction_sq_of_schur hR₁ hrow hcol hw_sum).1
    have hGqw_row := (summable_matrixAction_sq_of_schur hR₁ hrow hcol hw_shift_sum).1
    let D : ℤ → ℤ → ℂ := fun k j ↦ G k j - (q : ℂ) * G k (j - 1)
    have hD_eq : ∀ k : ℤ, ∑' j : ℤ, D k j * w j = ∑' n : ℤ, G k n * v n := fun k ↦ by
      have h1 := hGw_row k
      have h2 : Summable (fun j : ℤ ↦ G k (j - 1) * ((q : ℂ) * w j)) := by
        simpa only [Function.comp_def, Equiv.subRight_apply, sub_add_cancel] using
          (Equiv.subRight (1 : ℤ)).summable_iff.mpr (hGqw_row k)
      have hv_rw : ∑' n : ℤ, G k n * v n =
          (∑' n : ℤ, G k n * w n) - ∑' n : ℤ, G k n * ((q : ℂ) * w (n + 1)) := by
        rw [← (hGw_row k).tsum_sub (hGqw_row k)]
        exact tsum_congr fun n ↦ by rw [← hw_eq n]; ring
      rw [hv_rw, ← (Equiv.subRight (1 : ℤ)).tsum_eq fun n ↦ G k n * ((q : ℂ) * w (n + 1))]
      simp_rw [Equiv.subRight_apply, sub_add_cancel]
      rw [← h1.tsum_sub h2]
      exact tsum_congr fun j ↦ by dsimp only [D]; ring
    have hD_sum : Summable (fun k : ℤ ↦ ‖∑' j : ℤ, D k j * w j‖ ^ 2) := by
      simpa only [hD_eq] using hG_sum
    obtain ⟨hD_diag, hD_dec, hD_dom⟩ :=
      diagDominant_bounds_for_D hβ hαβ hq0 hq1 hg hsupp hq hL_ge hlam_step hm x
    have hD_low := hlow_gen D (lamRowSelection hβ hαβ hlam_step hm x) hD_diag hD_dec hD_dom w
      hw_sum hD_sum
    simp_rw [hD_eq] at hD_low
    have h1q_pos : 0 < 1 + q := by linarith
    have hlow_v : L_low * ∑' n : ℤ, ‖v n‖ ^ 2 ≤ ∑' k : ℤ, ‖∑' n : ℤ, G k n * v n‖ ^ 2 := by
      rw [hq_norm] at hw_norm
      have hdiv : (∑' n : ℤ, ‖v n‖ ^ 2) / (1 + q) ^ 2 ≤ ∑' m : ℤ, ‖w m‖ ^ 2 :=
        (div_le_iff₀' (sq_pos_of_pos h1q_pos)).mpr hw_norm
      calc
        L_low * ∑' n : ℤ, ‖v n‖ ^ 2 = ε ^ 2 * ((∑' n : ℤ, ‖v n‖ ^ 2) / (1 + q) ^ 2) := by
            dsimp only [L_low]; rw [div_pow]; ring
        _ ≤ ε ^ 2 * ∑' m : ℤ, ‖w m‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv (sq_nonneg ε)
        _ ≤ ∑' k : ℤ, ‖∑' n : ℤ, G k n * v n‖ ^ 2 := hD_low
    exact ⟨hG_row, hG_sum, hlow_v, hG_up⟩
  have hLR : L_low ≤ R_up := by
    let v₀ : ℤ → ℂ := fun n ↦ if n = 0 then 1 else 0
    have hv₀ : Summable (fun n : ℤ ↦ ‖v₀ n‖ ^ 2) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [v₀, Finset.mem_singleton.not.mp hn]
    have hv₀_sum : ∑' n : ℤ, ‖v₀ n‖ ^ 2 = 1 := by
      rw [tsum_eq_single (0 : ℤ) fun n hn ↦ by simp [v₀, hn]]; simp [v₀]
    obtain ⟨_, _, h1, h2⟩ := hbound_x 0 v₀ hv₀
    rw [hv₀_sum, mul_one] at h1 h2
    exact h1.trans h2
  rw [semiIrregular_ronShen_prod_iff hg_mem hβ hmono.injective]
  refine ⟨L_low / β, R_up / β, div_pos (sq_pos_of_pos (div_pos hε (by linarith))) hβ,
    div_le_div_of_nonneg_right hLR hβ.le, .of_forall fun x v hv ↦ ?_⟩
  rw [mul_div_cancel₀ _ hβ.ne', mul_div_cancel₀ _ hβ.ne']
  exact hbound_x x v hv

/-! ### Non-lattice witness and gap sharpness -/

/-- Concrete non-lattice joint-satisfiability witness: `g(x) = exp (-x) * 1_{[0, ∞)}(x)` forms a
Gabor set frame over the genuinely non-lattice product set
`(Set.range lam) ×ˢ (Set.range fun n : ℤ ↦ (n : ℝ))` with alternating-step shifts
`lam n = n / 2 + (if Even n then 0 else 1 / 8)` (steps `5 / 8` and `3 / 8` in `(0, 1]`,
`lam (n + 2) - lam n = 1`). -/
theorem isGaborSetFrame_exp_neg_nonLattice :
    ((fun n : ℤ ↦ (n : ℝ) / 2 + if Even n then 0 else 1 / 8) 1 -
        (fun n : ℤ ↦ (n : ℝ) / 2 + if Even n then 0 else 1 / 8) 0 ≠
      (fun n : ℤ ↦ (n : ℝ) / 2 + if Even n then 0 else 1 / 8) 2 -
        (fun n : ℤ ↦ (n : ℝ) / 2 + if Even n then 0 else 1 / 8) 1) ∧
    IsGaborSetFrame (fun x : ℝ ↦ ((if 0 ≤ x then Real.exp (-x) else 0 : ℝ) : ℂ))
      (Set.range (fun n : ℤ ↦ (n : ℝ) / 2 + if Even n then 0 else 1 / 8) ×ˢ
        Set.range fun n : ℤ ↦ (n : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-x) else 0
  let lam : ℤ → ℝ := fun n ↦ (n : ℝ) / 2 + if Even n then 0 else 1 / 8
  have hneq : lam 1 - lam 0 ≠ lam 2 - lam 1 := by
    have h0 : Even (0 : ℤ) := by decide
    have h1 : ¬ Even (1 : ℤ) := by decide
    have h2 : Even (2 : ℤ) := by decide
    dsimp only [lam]
    simp only [h0, h1, h2, ↓reduceIte, Int.cast_zero, zero_div, add_zero, Int.cast_one,
      Int.cast_ofNat]
    norm_num
  have hg_eq : g = fun x : ℝ ↦ if 0 ≤ x then Real.exp (-(1 : ℝ) * x) else 0 := funext fun x ↦ by
    dsimp only [g]; simp only [neg_mul, one_mul]
  have hg_sd : IsStablyDecreasing g := by
    rw [hg_eq]; exact (isStablyDecreasing_exp_neg_mul_indicator_Ici zero_lt_one).1
  have hsupp : ∀ x < 0, g x = 0 := fun x hx ↦ by dsimp only [g]; exact ite_eq_right hx.not_ge
  have hmeas : AEStronglyMeasurable g volume :=
    (Measurable.ite measurableSet_Ici (Real.continuous_exp.comp continuous_neg).measurable
      measurable_const).aestronglyMeasurable
  have hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume := hg_sd.memLp_two hmeas hsupp
  have hL : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (Real.exp (-1))) := by
    have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
      rw [← Set.Ici_inter_Iio]
      exact Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    have hev : g =ᶠ[𝓝[<] (1 : ℝ)] fun x ↦ Real.exp (-x) :=
      Filter.eventually_of_mem hmem fun x hx ↦ by dsimp only [g]; exact ite_eq_left hx.1
    exact ((Real.continuous_exp.comp continuous_neg).continuousWithinAt).congr' hev.symm
  have hstep : ∀ n : ℤ, 0 < lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ 1 := fun n ↦ by
    dsimp only [lam]
    rcases Int.even_or_odd n with hn | hn
    · have hne : ¬ Even (n + 1) := by rwa [Int.even_add_one, not_not]
      simp only [hn, hne, ↓reduceIte, Int.cast_add, Int.cast_one]
      constructor <;> linarith
    · have he : Even (n + 1) := Int.even_add_one.mpr (Int.not_even_iff_odd.mpr hn)
      have hne : ¬ Even n := Int.not_even_iff_odd.mpr hn
      simp only [hne, he, ↓reduceIte, Int.cast_add, Int.cast_one]
      constructor <;> linarith
  have hsep : ∃ m : ℕ, ∀ n : ℤ, 1 ≤ lam (n + (m : ℤ)) - lam n := ⟨2, fun n ↦ by
    dsimp only [lam]
    have he : Even (n + ((2 : ℕ) : ℤ)) ↔ Even n := by simp
    by_cases hn : Even n
    · rw [ite_eq_left (he.mpr hn), ite_eq_left hn]
      push_cast
      linarith
    · rw [ite_eq_right (mt he.mp hn), ite_eq_right hn]
      push_cast
      linarith⟩
  have hframe := gaborSetFrame_semiIrregular_stablyDecreasing zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) * 1 ≤ 1) hg_mem hsupp hg_sd (Real.exp_pos (-1)) hL hstep hsep
  refine ⟨hneq, ?_⟩
  simpa only [one_mul] using hframe

/-- Gap-sharpness witness: for `g(x) = exp (-x) * 1_{[0, 1]}(x)` (which is stably decreasing with
support `[0, 1]` and positive left limit `exp (-1)` at `1⁻`), violating the step bound
`lam (n + 1) - lam n ≤ 1` with `lam n = 2 * n` yields a non-frame over `(2ℤ) × ℤ` because
`1_{(1, 2)}` is nonzero in `L²(ℝ, ℂ)` and orthogonal to every atom. -/
theorem not_isGaborSetFrame_exp_neg_indicator_Icc_two_one :
    ¬ IsGaborSetFrame
        (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0 : ℝ) : ℂ))
        (Set.range (fun n : ℤ ↦ (2 : ℝ) * n) ×ˢ Set.range fun n : ℤ ↦ (n : ℝ)) := by
  intro h
  obtain ⟨hg, hf⟩ := isGaborSetFrame_iff.mp h
  obtain ⟨A, B, hframe⟩ := isGaborSetFrameLp_iff.mp hf
  let φ : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioo (1 : ℝ) 2) measurableSet_Ioo
      (by rw [Real.volume_Ioo]; norm_num) (1 : ℂ)
  have hφ_zero : φ = 0 := hframe.eq_zero_of_forall_inner_eq_zero fun ⟨p, hp⟩ ↦ by
    obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := hp
    rw [gaborSetLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp p.1 p.2 hg,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo (a := (1 : ℝ)) (b := 2))
        (hμs := by rw [Real.volume_Ioo]; norm_num) (c := (1 : ℂ))] with x hx hφ
    simp only [Pi.zero_apply, RCLike.inner_apply, hx,
      show (φ : ℝ → ℂ) x = Set.indicator (Set.Ioo (1 : ℝ) 2) (fun _ ↦ (1 : ℂ)) x from hφ,
      timeFreqShiftFun_apply]
    by_cases hx12 : (1 : ℝ) < x ∧ x < 2
    · have hnot : ¬ (0 ≤ x - p.1 ∧ x - p.1 ≤ 1) := fun ⟨h0, h1⟩ ↦ by
        rw [← hk] at h0 h1
        dsimp only at h0 h1
        have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith [hx12.1])
        have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hx12.2])
        omega
      simp only [Set.mem_Icc, hnot, ↓reduceIte, Complex.ofReal_zero, mul_zero, map_zero]
    · simp only [Set.indicator_apply, Set.mem_Ioo, hx12, ↓reduceIte, zero_mul]
  have hnorm : ‖φ‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ioo]
    norm_num
  rw [hφ_zero, norm_zero] at hnorm
  exact zero_ne_one hnorm

end Papers.arxiv_2505_14207
