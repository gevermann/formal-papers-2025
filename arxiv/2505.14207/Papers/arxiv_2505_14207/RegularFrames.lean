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

public import PaperLib.Analysis.Gabor.Density
public import PaperLib.Analysis.Gabor.IrregularRonShen
public import PaperLib.Analysis.Gabor.MatrixLowerBound
public import Papers.arxiv_2505_14207.Basic

/-!
# Regular Gabor Frames for Stably Decreasing Windows (`arXiv:2505.14207`)

Full frame-set classification for regular Gabor systems $\mathcal{G}(g; \alpha, \beta)$ generated
by stably decreasing windows $g \in L^2(\mathbb{R})$ supported on $[0, \infty)$:
- if $x_0 = \sup \{x \ge 0 : g(x) > 0\} = \infty$, $\mathcal{G}(g; \alpha, \beta)$ is a frame iff
  $\alpha \beta \le 1$;
- if $x_0 < \infty$ and $\lim_{x \to x_0^-} g(x) > 0$, it is a frame iff $\alpha \beta \le 1$ and
  $\alpha \le x_0$;
- if $x_0 < \infty$ and $\lim_{x \to x_0^-} g(x) = 0$, it is a frame iff $\alpha \beta \le 1$ and
  $\alpha < x_0$.

Also includes the Ron--Shen matrix criterion, the exponentially decaying diagonal-dominance lower
bound, and concrete frame-set characterizations and witnesses for $(1 - x)\mathbf{1}_{[0, 1]}(x)$,
$e^{-x}\mathbf{1}_{[0, 1]}(x)$, and $e^{-c x}\mathbf{1}_{[0, \infty)}(x)$ ($c > 0$).

## Main declarations

- Criteria (`Papers.arxiv_2505_14207`): `ronShen_criterion`, `diagonal_dominance_lower_bound`.
- Main classification (`Papers.arxiv_2505_14207`):
  `gaborFrame_stablyDecreasing_iff_unbounded`, `gaborFrame_stablyDecreasing_iff_pos_limit`,
  `gaborFrame_stablyDecreasing_iff_zero_limit`,
  `mem_gaborFrameSet_stablyDecreasing_iff_unbounded`,
  `mem_gaborFrameSet_stablyDecreasing_iff_pos_limit`,
  `mem_gaborFrameSet_stablyDecreasing_iff_zero_limit`.
- Concrete witnesses (`Papers.arxiv_2505_14207`): `gaborFrame_one_sub_indicator_Icc_iff`,
  `mem_gaborFrameSet_one_sub_indicator_Icc_iff`,
  `mem_gaborFrameSet_one_sub_indicator_Icc_half_two`,
  `not_isGaborFrame_one_sub_indicator_Icc_one_one`,
  `gaborFrame_exp_neg_indicator_Icc_iff`, `mem_gaborFrameSet_exp_neg_indicator_Icc_iff`,
  `mem_gaborFrameSet_exp_neg_indicator_Icc_one_one`,
  `not_isGaborFrame_exp_neg_indicator_Icc_three_halves_half`,
  `gaborFrame_exp_neg_mul_indicator_Ici_iff`,
  `mem_gaborFrameSet_exp_neg_mul_indicator_Ici_iff`,
  `mem_gaborFrameSet_exp_neg_mul_indicator_Ici_two_half`,
  `not_isGaborFrame_exp_neg_mul_indicator_Ici_two_one`.

## Source correspondence

From `GF_on_semiaxis.tex`:
- `\label{RS}`: `ronShen_criterion`.
- `\label{domth}`: `diagonal_dominance_lower_bound`.
- `\label{mainth}`: `gaborFrame_stablyDecreasing_iff_unbounded`,
  `gaborFrame_stablyDecreasing_iff_pos_limit`, `gaborFrame_stablyDecreasing_iff_zero_limit`,
  `mem_gaborFrameSet_stablyDecreasing_iff_unbounded`,
  `mem_gaborFrameSet_stablyDecreasing_iff_pos_limit`,
  `mem_gaborFrameSet_stablyDecreasing_iff_zero_limit`.
- Section 1 benchmark examples (lines 253--254):
  `gaborFrame_one_sub_indicator_Icc_iff`, `mem_gaborFrameSet_one_sub_indicator_Icc_iff`,
  `mem_gaborFrameSet_one_sub_indicator_Icc_half_two`,
  `not_isGaborFrame_one_sub_indicator_Icc_one_one`,
  `gaborFrame_exp_neg_indicator_Icc_iff`, `mem_gaborFrameSet_exp_neg_indicator_Icc_iff`,
  `mem_gaborFrameSet_exp_neg_indicator_Icc_one_one`,
  `not_isGaborFrame_exp_neg_indicator_Icc_three_halves_half`,
  `gaborFrame_exp_neg_mul_indicator_Ici_iff`,
  `mem_gaborFrameSet_exp_neg_mul_indicator_Ici_iff`,
  `mem_gaborFrameSet_exp_neg_mul_indicator_Ici_two_half`,
  `not_isGaborFrame_exp_neg_mul_indicator_Ici_two_one`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_14207

open Gabor

/-! ### Ron--Shen criterion and diagonal-dominance lower bound -/

/-- **Ron--Shen frame criterion**: for `g ∈ L²(ℝ, ℂ)` and `α, β > 0`, the regular Gabor system
`𝒢(g, α, β)` is a frame if and only if there exist `A, B > 0` such that for almost every `x ∈ ℝ`
and all `v ∈ ℓ²(ℤ, ℂ)`, `A * ‖v‖₂ ≤ ‖G_x v‖₂ ≤ B * ‖v‖₂`. -/
theorem ronShen_criterion {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame g α β ↔
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun m : ℤ ↦ ‖v m‖ ^ 2) →
        (∀ n : ℤ, Summable fun m : ℤ ↦ g (x - α * n + (m : ℝ) / β) * v m) ∧
        Summable (fun n : ℤ ↦ ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ∧
        A * Real.sqrt (∑' m : ℤ, ‖v m‖ ^ 2) ≤
          Real.sqrt (∑' n : ℤ, ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ∧
        Real.sqrt (∑' n : ℤ, ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ≤
          B * Real.sqrt (∑' m : ℤ, ‖v m‖ ^ 2) :=
  isGaborFrame_iff_ronShen_matrix hg hα hβ

/-- **Exponentially decaying diagonally dominant infinite-matrix lower bound**: for `0 < δ`,
`0 < C`, and `0 < lam < 1`, there exists `ε > 0` depending only on `(δ, C, lam)` such that every
doubly infinite complex matrix `d : ℤ → ℤ → ℂ` satisfying `δ ≤ ‖d n n‖`,
`‖d n m‖ ≤ C * lam ^ (m - n).natAbs`, and `∑'_{m ≠ n} ‖d n m‖ ≤ lam * ‖d n n‖` obeys
`ε ^ 2 * ∑' n, ‖v n‖ ^ 2 ≤ ∑' n, ‖matrixAction d v n‖ ^ 2` for all `v ∈ ℓ²(ℤ, ℂ)`. -/
theorem diagonal_dominance_lower_bound {δ C lam : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ ε > 0, ∀ (d : ℤ → ℤ → ℂ), (∀ n : ℤ, δ ≤ ‖d n n‖) →
      (∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs) →
      (∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖d n m‖) ≤ lam * ‖d n n‖) →
      ∀ (v : ℤ → ℂ), Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
      (∀ n : ℤ, Summable (fun m : ℤ ↦ d n m * v m)) ∧
      Summable (fun n : ℤ ↦ ‖matrixAction d v n‖ ^ 2) ∧
      ε ^ 2 * (∑' n : ℤ, ‖v n‖ ^ 2) ≤ ∑' n : ℤ, ‖matrixAction d v n‖ ^ 2 :=
  exists_lower_bound_of_expDecay_diagDominant hδ hC hlam0 hlam1

/-! ### Private helpers for the main frame-set characterization -/

private lemma stablyDecreasing_iter_le {g : ℝ → ℝ} {s q : ℝ}
    (hq0 : 0 < q) (hq : ∀ y : ℝ, 0 ≤ y → g (y + s) ≤ q * g y)
    {y : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) (k : ℕ) :
    g (y + (k : ℝ) * s) ≤ q ^ k * g y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hyk : 0 ≤ y + (k : ℝ) * s := add_nonneg hy (mul_nonneg (Nat.cast_nonneg k) hs)
    calc
      g (y + ((k + 1 : ℕ) : ℝ) * s) = g ((y + (k : ℝ) * s) + s) := by push_cast; ring_nf
      _ ≤ q * g (y + (k : ℝ) * s) := hq (y + (k : ℝ) * s) hyk
      _ ≤ q * (q ^ k * g y) := mul_le_mul_of_nonneg_left ih hq0.le
      _ = q ^ (k + 1) * g y := by ring

private lemma summable_norm_stablyDecreasing_shift {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hsupp : ∀ x < 0, g x = 0) {s q : ℝ} (hs : 0 < s) (hq0 : 0 < q) (hq1 : q < 1)
    (hq : ∀ y : ℝ, 0 ≤ y → g (y + s) ≤ q * g y) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖(g (t + (k : ℝ) * s) : ℂ)‖) ∧
      (∑' k : ℤ, ‖(g (t + (k : ℝ) * s) : ℂ)‖) ≤ g 0 / (1 - q) := by
  let k₀ : ℤ := ⌈-t / s⌉
  have hk₀_le : 0 ≤ t + (k₀ : ℝ) * s := by
    have hce : -t / s ≤ (k₀ : ℝ) := Int.le_ceil (-t / s)
    linarith [(div_le_iff₀ hs).mp hce]
  let maj : ℤ → ℝ := fun k ↦ if 0 ≤ k then g 0 * q ^ k.toNat else 0
  have hshift_nonneg : ∀ k : ℤ, ‖(g (t + ((k₀ + k : ℤ) : ℝ) * s) : ℂ)‖ ≤ maj k := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hk : 0 ≤ k
    · have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      have harg : t + ((k₀ + k : ℤ) : ℝ) * s = (t + (k₀ : ℝ) * s) + (k.toNat : ℝ) * s := by
        push_cast; rw [hk_eq]; ring
      have hy : 0 ≤ t + ((k₀ + k : ℤ) : ℝ) * s := by
        rw [harg]; exact add_nonneg hk₀_le (mul_nonneg (Nat.cast_nonneg _) hs.le)
      dsimp only [maj]
      rw [ite_eq_left hk, abs_of_nonneg (hg.nonneg hy), harg]
      refine (stablyDecreasing_iter_le hq0 hq hk₀_le hs.le k.toNat).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hg.le_of_le le_rfl hk₀_le) (pow_nonneg hq0.le _)
    · have hk_lt : k₀ + k < k₀ := by omega
      have hlt_ce : ((k₀ + k : ℤ) : ℝ) < -t / s := Int.lt_ceil.mp hk_lt
      have hxneg : t + ((k₀ + k : ℤ) : ℝ) * s < 0 := by linarith [(lt_div_iff₀ hs).mp hlt_ce]
      dsimp only [maj]
      rw [ite_eq_right hk, hsupp _ hxneg, abs_zero]
  have hmaj_pos : Summable (fun n : ℕ ↦ maj n) := by
    have hnat : Summable (fun n : ℕ ↦ g 0 * q ^ n) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left (g 0)
    exact hnat.congr fun n ↦ by simp [maj]
  have hmaj_neg : Summable (fun n : ℕ ↦ maj (-((n : ℤ) + 1))) :=
    summable_zero.congr fun n ↦ by dsimp only [maj]; rw [ite_eq_right (by omega)]
  have hmaj : Summable maj := Summable.of_nat_of_neg_add_one hmaj_pos hmaj_neg
  have hsum_shift : Summable (fun k : ℤ ↦ ‖(g (t + ((k₀ + k : ℤ) : ℝ) * s) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hshift_nonneg hmaj
  have hsum : Summable (fun k : ℤ ↦ ‖(g (t + (k : ℝ) * s) : ℂ)‖) :=
    (Equiv.addLeft k₀).summable_iff.mp hsum_shift
  refine ⟨hsum, ?_⟩
  have htsum_maj : ∑' k : ℤ, maj k = g 0 / (1 - q) := by
    rw [tsum_of_nat_of_neg_add_one hmaj_pos hmaj_neg]
    have hneg_zero : ∑' n : ℕ, maj (-((n : ℤ) + 1)) = 0 := by
      simp_rw [show ∀ n : ℕ, maj (-((n : ℤ) + 1)) = 0 from fun n ↦ by
        dsimp only [maj]; rw [ite_eq_right (by omega)], tsum_zero]
    have hpos_eq : ∑' n : ℕ, maj n = g 0 / (1 - q) := by
      simp_rw [show ∀ n : ℕ, maj n = g 0 * q ^ n from fun n ↦ by simp [maj], tsum_mul_left,
        tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
    rw [hpos_eq, hneg_zero, add_zero]
  calc
    ∑' k : ℤ, ‖(g (t + (k : ℝ) * s) : ℂ)‖
        = ∑' k : ℤ, ‖(g (t + ((k₀ + k : ℤ) : ℝ) * s) : ℂ)‖ :=
          ((Equiv.addLeft k₀).tsum_eq (fun k : ℤ ↦ ‖(g (t + (k : ℝ) * s) : ℂ)‖)).symm
    _ ≤ ∑' k : ℤ, maj k := hsum_shift.tsum_le_tsum hshift_nonneg hmaj
    _ = g 0 / (1 - q) := htsum_maj

private lemma schur_bounds_stablyDecreasing {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hsupp : ∀ x < 0, g x = 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ R₁ R₂ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ ∀ x : ℝ,
      (∀ n : ℤ, Summable (fun m : ℤ ↦ ‖(g (x - α * n + (m : ℝ) / β) : ℂ)‖) ∧
        (∑' m : ℤ, ‖(g (x - α * n + (m : ℝ) / β) : ℂ)‖) ≤ R₁) ∧
      (∀ m : ℤ, Summable (fun n : ℤ ↦ ‖(g (x - α * n + (m : ℝ) / β) : ℂ)‖) ∧
        (∑' n : ℤ, ‖(g (x - α * n + (m : ℝ) / β) : ℂ)‖) ≤ R₂) := by
  obtain ⟨q_β, hqβ0, hqβ1, hqβ⟩ := (isStablyDecreasing_iff.mp hg).2 β⁻¹ (inv_pos.mpr hβ)
  obtain ⟨q_α, hqα0, hqα1, hqα⟩ := (isStablyDecreasing_iff.mp hg).2 α hα
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  refine ⟨g 0 / (1 - q_β) + 1, g 0 / (1 - q_α) + 1,
    add_pos_of_nonneg_of_pos (div_nonneg hg0 (sub_pos.mpr hqβ1).le) zero_lt_one,
    add_pos_of_nonneg_of_pos (div_nonneg hg0 (sub_pos.mpr hqα1).le) zero_lt_one, fun x ↦ ⟨?_, ?_⟩⟩
  · intro n
    obtain ⟨hs, hle⟩ := summable_norm_stablyDecreasing_shift hg hsupp (inv_pos.mpr hβ) hqβ0 hqβ1
      hqβ (x - α * n)
    refine ⟨hs.congr fun m ↦ by simp only [div_eq_mul_inv], ?_⟩
    simpa only [div_eq_mul_inv] using hle.trans (le_add_of_nonneg_right zero_le_one)
  · intro m
    obtain ⟨hs, hle⟩ := summable_norm_stablyDecreasing_shift hg hsupp hα hqα0 hqα1
      hqα (x + (m : ℝ) / β)
    have hcomp : (fun n : ℤ ↦ ‖(g (x - α * n + (m : ℝ) / β) : ℂ)‖) =
        fun n : ℤ ↦ ‖(g ((x + (m : ℝ) / β) + ((Equiv.neg ℤ n : ℤ) : ℝ) * α) : ℂ)‖ :=
      funext fun n ↦ by simp only [Equiv.neg_apply, Int.cast_neg]; ring_nf
    refine ⟨hcomp ▸ (Equiv.neg ℤ).summable_iff.mpr hs, ?_⟩
    rw [hcomp, (Equiv.neg ℤ).tsum_eq (fun y : ℤ ↦ ‖(g (x + (m : ℝ) / β + (y : ℝ) * α) : ℂ)‖)]
    exact hle.trans (le_add_of_nonneg_right zero_le_one)

private lemma rowSel_strictMono {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (x : ℝ) : StrictMono (fun k : ℤ ↦ ⌊(x + (k : ℝ) / β) / α⌋) := by
  intro k₁ k₂ hk
  have hk1 : ((k₁ : ℤ) + 1 : ℤ) ≤ k₂ := by omega
  have h1le : 1 ≤ (α * β)⁻¹ := one_le_inv₀ (mul_pos hα hβ) |>.mpr hαβ
  have hreal : (x + (k₁ : ℝ) / β) / α + 1 ≤ (x + (k₂ : ℝ) / β) / α := by
    have hk_real : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk1
    have hinv : (1 : ℝ) ≤ β⁻¹ / α := by
      simpa only [mul_inv, inv_div, div_eq_mul_inv, mul_comm] using h1le
    have hdiv : (k₁ : ℝ) / β + β⁻¹ ≤ (k₂ : ℝ) / β := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_one_mul]
      exact mul_le_mul_of_nonneg_right hk_real (inv_pos.mpr hβ).le
    calc
      (x + (k₁ : ℝ) / β) / α + 1
          ≤ (x + (k₁ : ℝ) / β) / α + β⁻¹ / α := by gcongr
      _ = (x + ((k₁ : ℝ) / β + β⁻¹)) / α := by ring
      _ ≤ (x + (k₂ : ℝ) / β) / α := by gcongr
  have hlt_fl : ⌊(x + (k₁ : ℝ) / β) / α⌋ < ⌊(x + (k₁ : ℝ) / β) / α + 1⌋ := by
    rw [Int.floor_add_one]; omega
  exact hlt_fl.trans_le (Int.floor_mono hreal)

private lemma telescoping_diag_dom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℕ → ℝ}
    (ha0 : ∀ j : ℕ, 0 ≤ a j) :
    ∀ N : ℕ, (∑ j ∈ Finset.range N, (q * a j - a (j + 1))) ≤ q * a 0 := by
  have hsub : ∀ M : ℕ,
      (∑ j ∈ Finset.range (M + 1), (q * a j - a (j + 1))) ≤ q * a 0 - a (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hM : (q - 1) * a (M + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (ha0 (M + 1))
      linarith
  intro N
  rcases N with _ | M
  · simp [mul_nonneg hq0.le (ha0 0)]
  · exact (hsub M).trans (sub_le_self _ (ha0 (M + 1)))

private lemma rowSel_offDiag_le {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {D : ℤ → ℤ → ℂ} {r : ℤ ↪ ℤ} {x α : ℝ}
    (hτ : ∀ k : ℤ, 0 ≤ x - α * (r k : ℝ) + (k : ℝ) / β)
    (hD_lt : ∀ k m : ℤ, m < k → D (r k) m = 0)
    (hD_diag_eq : ∀ k : ℤ, D (r k) k = (g (x - α * (r k : ℝ) + (k : ℝ) / β) : ℂ))
    (hD_succ_norm : ∀ (k : ℤ) (j : ℕ), ‖D (r k) (k + ((j + 1 : ℕ) : ℤ))‖ =
      q * g ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹) -
        g ((x - α * (r k : ℝ) + (k : ℝ) / β) + ((j + 1 : ℕ) : ℝ) * β⁻¹))
    (hD_dec : ∀ k m : ℤ, ‖D (r k) m‖ ≤ g 0 * q ^ (m - k).natAbs) (k : ℤ) :
    (∑' m : ℤ, if m = k then 0 else ‖D (r k) m‖) ≤ q * ‖D (r k) k‖ := by
  have hrow_sum : Summable (fun m : ℤ ↦ ‖D (r k) m‖) :=
    (summable_norm_row_of_expDecay hq0.le hq1 hD_dec k).1
  have hs_off : Summable (fun m : ℤ ↦ if m = k then 0 else ‖D (r k) m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hrow_sum
  refine hs_off.tsum_le_of_sum_le fun s ↦ ?_
  let N : ℕ := s.sup (fun m ↦ (m - k).toNat)
  let T : Finset ℤ := (Finset.range N).image (fun j : ℕ ↦ k + ((j + 1 : ℕ) : ℤ))
  have hsum_s_le : (∑ m ∈ s, if m = k then 0 else ‖D (r k) m‖) ≤
      ∑ m ∈ T, ‖D (r k) m‖ := by
    have hsplit : (∑ m ∈ s, if m = k then 0 else ‖D (r k) m‖) =
        ∑ m ∈ s.filter (fun m ↦ k < m), ‖D (r k) m‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun m ↦ k < m)]
      have hle_zero : ∑ m ∈ s.filter (fun m ↦ ¬ k < m),
          (if m = k then 0 else ‖D (r k) m‖) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmk : m ≤ k := not_lt.mp (Finset.mem_filter.mp hm).2
        rcases eq_or_lt_of_le hmk with rfl | hm_lt
        · simp
        · simp [hm_lt.ne, hD_lt k m hm_lt]
      rw [hle_zero, add_zero]
      exact Finset.sum_congr rfl fun m hm ↦ by
        have hmk : k < m := (Finset.mem_filter.mp hm).2
        simp [hmk.ne']
    rw [hsplit]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
    intro m hm
    have hms : m ∈ s := (Finset.mem_filter.mp hm).1
    have hmk : k < m := (Finset.mem_filter.mp hm).2
    let j : ℕ := (m - k - 1).toNat
    have hj_lt : j < N := by
      have hle : (m - k).toNat ≤ N := Finset.le_sup (f := fun m ↦ (m - k).toNat) hms
      omega
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    have hj_eq : (j : ℤ) = m - k - 1 := Int.toNat_of_nonneg (by omega)
    omega
  have hinj : Function.Injective (fun j : ℕ ↦ k + ((j + 1 : ℕ) : ℤ)) := fun a b hab ↦ by
    have h1 : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := add_left_cancel hab
    exact Nat.succ.inj (Int.ofNat.inj h1)
  have hT_eq : ∑ m ∈ T, ‖D (r k) m‖ =
      ∑ j ∈ Finset.range N, ‖D (r k) (k + ((j + 1 : ℕ) : ℤ))‖ :=
    Finset.sum_image fun a _ b _ hab ↦ hinj hab
  let a : ℕ → ℝ := fun j ↦ g ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹)
  have ha0 : ∀ j : ℕ, 0 ≤ a j := fun j ↦
    hg.nonneg (add_nonneg (hτ k) (mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hβ).le))
  have ha_start : a 0 = ‖D (r k) k‖ := by
    rw [hD_diag_eq k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg (hτ k))]
    simp [a]
  calc
    (∑ m ∈ s, if m = k then 0 else ‖D (r k) m‖)
        ≤ ∑ j ∈ Finset.range N, ‖D (r k) (k + ((j + 1 : ℕ) : ℤ))‖ := hsum_s_le.trans_eq hT_eq
    _ = ∑ j ∈ Finset.range N, (q * a j - a (j + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ hD_succ_norm k j
    _ ≤ q * a 0 := telescoping_diag_dom hq0 hq1 ha0 N
    _ = q * ‖D (r k) k‖ := by rw [ha_start]

private lemma rowSel_diag_dom_matrix {g : ℝ → ℝ} (hg : IsStablyDecreasing g)
    (hsupp : ∀ x < 0, g x = 0) {α β δ q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (hδ_low : ∀ τ : ℝ, 0 ≤ τ → τ < α → δ ≤ g τ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ y : ℝ, 0 ≤ y → g (y + β⁻¹) ≤ q * g y)
    (x : ℝ) :
    let D : ℤ → ℤ → ℂ := fun n m ↦
      (g (x - α * n + (m : ℝ) / β) : ℂ) - (q : ℂ) * (g (x - α * n + ((m - 1 : ℤ) : ℝ) / β) : ℂ)
    let r : ℤ ↪ ℤ := ⟨fun k ↦ ⌊(x + (k : ℝ) / β) / α⌋, (rowSel_strictMono hα hβ hαβ x).injective⟩
    (∀ k : ℤ, δ ≤ ‖D (r k) k‖) ∧
      (∀ k m : ℤ, ‖D (r k) m‖ ≤ g 0 * q ^ (m - k).natAbs) ∧
      (∀ k : ℤ, (∑' m : ℤ, if m = k then 0 else ‖D (r k) m‖) ≤ q * ‖D (r k) k‖) := by
  intro D r
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  have hτ : ∀ k : ℤ, 0 ≤ x - α * (r k : ℝ) + (k : ℝ) / β ∧
      x - α * (r k : ℝ) + (k : ℝ) / β < α := fun k ↦ by
    have hfl1 : α * (r k : ℝ) ≤ x + (k : ℝ) / β := by
      dsimp only [r]
      rw [mul_comm]
      exact (le_div_iff₀ hα).mp (Int.floor_le ((x + (k : ℝ) / β) / α))
    have hfl2 : x + (k : ℝ) / β < α * (r k : ℝ) + α := by
      dsimp only [r]
      rw [mul_comm, ← add_one_mul]
      exact (div_lt_iff₀ hα).mp (Int.lt_floor_add_one ((x + (k : ℝ) / β) / α))
    exact ⟨by linarith, by linarith⟩
  have hαβ_inv : α ≤ β⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hβ).mpr hαβ
  have hD_lt : ∀ k m : ℤ, m < k → D (r k) m = 0 := fun k m hm ↦ by
    have hmk1 : ((m - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : m - k ≤ -1)
    have hmk2 : ((m - 1 - k : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (by omega : m - 1 - k ≤ -2)
    have harg1 : x - α * (r k : ℝ) + (m : ℝ) / β < 0 := by
      have h1 : (m : ℝ) / β ≤ (k : ℝ) / β - β⁻¹ := by
        have hle := mul_le_mul_of_nonneg_right hmk1 (inv_pos.mpr hβ).le
        simp only [Int.cast_sub, ← div_eq_mul_inv, sub_div, neg_div] at hle
        rw [← one_div]
        linarith
      linarith [(hτ k).2]
    have harg2 : x - α * (r k : ℝ) + ((m - 1 : ℤ) : ℝ) / β < 0 := by
      have h2 : ((m - 1 : ℤ) : ℝ) / β ≤ (k : ℝ) / β - 2 * β⁻¹ := by
        have hle := mul_le_mul_of_nonneg_right hmk2 (inv_pos.mpr hβ).le
        simp only [Int.cast_sub, Int.cast_one, ← div_eq_mul_inv, sub_div] at hle
        rw [Int.cast_sub, Int.cast_one, sub_div, one_div]
        rw [show (-2 : ℝ) / β = -(2 * β⁻¹) by ring, one_div] at hle
        linarith
      linarith [(hτ k).2, inv_pos.mpr hβ]
    simp only [D, hsupp _ harg1, hsupp _ harg2, Complex.ofReal_zero, mul_zero, sub_zero]
  have hD_diag_eq : ∀ k : ℤ, D (r k) k = (g (x - α * (r k : ℝ) + (k : ℝ) / β) : ℂ) := fun k ↦ by
    have harg_prev : x - α * (r k : ℝ) + ((k - 1 : ℤ) : ℝ) / β < 0 := by
      have h1 : ((k - 1 : ℤ) : ℝ) / β = (k : ℝ) / β - β⁻¹ := by push_cast; ring
      linarith [(hτ k).2, h1]
    simp only [D, hsupp _ harg_prev, Complex.ofReal_zero, mul_zero, sub_zero]
  have hD_diag : ∀ k : ℤ, δ ≤ ‖D (r k) k‖ := fun k ↦ by
    rw [hD_diag_eq k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg (hτ k).1)]
    exact hδ_low _ (hτ k).1 (hτ k).2
  have hD_succ : ∀ (k : ℤ) (j : ℕ), D (r k) (k + ((j + 1 : ℕ) : ℤ)) =
      ((g ((x - α * (r k : ℝ) + (k : ℝ) / β) + ((j + 1 : ℕ) : ℝ) * β⁻¹) -
        q * g ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹) : ℝ) : ℂ) := fun k j ↦ by
    dsimp only [D]
    push_cast
    have he1 : x - α * (r k : ℝ) + ((k : ℝ) + ((j : ℝ) + 1)) / β =
        (x - α * (r k : ℝ) + (k : ℝ) / β) + ((j : ℝ) + 1) * β⁻¹ := by ring
    have he2 : x - α * (r k : ℝ) + ((k : ℝ) + ((j : ℝ) + 1) - 1) / β =
        (x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹ := by ring
    rw [he1, he2]
  have hD_succ_norm : ∀ (k : ℤ) (j : ℕ), ‖D (r k) (k + ((j + 1 : ℕ) : ℤ))‖ =
      q * g ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹) -
        g ((x - α * (r k : ℝ) + (k : ℝ) / β) + ((j + 1 : ℕ) : ℝ) * β⁻¹) := fun k j ↦ by
    rw [hD_succ k j, Complex.norm_real, Real.norm_eq_abs]
    have hyj : 0 ≤ (x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹ :=
      add_nonneg (hτ k).1 (mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hβ).le)
    have hstep : g ((x - α * (r k : ℝ) + (k : ℝ) / β) + ((j + 1 : ℕ) : ℝ) * β⁻¹) ≤
        q * g ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] using
        hq ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹) hyj
    rw [abs_of_nonpos (sub_nonpos.mpr hstep), neg_sub]
  have hD_dec : ∀ k m : ℤ, ‖D (r k) m‖ ≤ g 0 * q ^ (m - k).natAbs := fun k m ↦ by
    rcases lt_trichotomy m k with hm | hmk | hm
    · rw [hD_lt k m hm, norm_zero]
      exact mul_nonneg hg0 (pow_nonneg hq0.le _)
    · subst hmk
      rw [sub_self, Int.natAbs_zero, pow_zero, mul_one, hD_diag_eq m, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hg.nonneg (hτ m).1)]
      exact hg.le_of_le le_rfl (hτ m).1
    · let j : ℕ := (m - k - 1).toNat
      have hm_eq : m = k + ((j + 1 : ℕ) : ℤ) := by
        have h1 : (j : ℤ) = m - k - 1 := Int.toNat_of_nonneg (by omega)
        omega
      have hnat : (k + ((j + 1 : ℕ) : ℤ) - k).natAbs = j + 1 := by omega
      rw [hm_eq, hnat, hD_succ_norm k j]
      have hyj1 : 0 ≤ (x - α * (r k : ℝ) + (k : ℝ) / β) + ((j + 1 : ℕ) : ℝ) * β⁻¹ :=
        add_nonneg (hτ k).1 (mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hβ).le)
      refine (sub_le_self _ (hg.nonneg hyj1)).trans ?_
      have hiter := stablyDecreasing_iter_le hq0 hq (hτ k).1 (inv_pos.mpr hβ).le j
      calc
        q * g ((x - α * (r k : ℝ) + (k : ℝ) / β) + (j : ℝ) * β⁻¹)
            ≤ q * (q ^ j * g (x - α * (r k : ℝ) + (k : ℝ) / β)) :=
              mul_le_mul_of_nonneg_left hiter hq0.le
        _ ≤ q * (q ^ j * g 0) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hg.le_of_le le_rfl (hτ k).1) (pow_nonneg hq0.le _))
                hq0.le
        _ = g 0 * q ^ (j + 1) := by ring
  exact ⟨hD_diag, hD_dec, fun k ↦ rowSel_offDiag_le hg hβ hq0 hq1 (fun j ↦ (hτ j).1) hD_lt
    hD_diag_eq hD_succ_norm hD_dec k⟩

private lemma isGaborFrame_of_stablyDecreasing_pos_on_Ico {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (hδ : 0 < δ) (hδ_low : ∀ τ : ℝ, 0 ≤ τ → τ < α → δ ≤ g τ) :
    IsGaborFrame (fun x ↦ (g x : ℂ)) α β := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hschur⟩ := schur_bounds_stablyDecreasing hg hsupp hα hβ
  obtain ⟨q, hq0, hq1, hq⟩ := (isStablyDecreasing_iff.mp hg).2 β⁻¹ (inv_pos.mpr hβ)
  have hg0_pos : 0 < g 0 := hδ.trans_le (hδ_low 0 le_rfl hα)
  obtain ⟨ε, hε, hlow_sel⟩ :=
    exists_lower_bound_of_rowSelection_expDecay_diagDominant hδ hg0_pos hq0 hq1
  let B : ℝ := Real.sqrt (R₁ * R₂)
  have hB : 0 < B := Real.sqrt_pos.mpr (mul_pos hR₁ hR₂)
  let A : ℝ := ε / (1 + q)
  have hA : 0 < A := div_pos hε (by linarith)
  refine (ronShen_criterion hg_mem hα hβ).mpr ⟨A, B, hA, hB, .of_forall fun x v hv ↦ ?_⟩
  let G : ℤ → ℤ → ℂ := fun n m ↦ (g (x - α * n + (m : ℝ) / β) : ℂ)
  obtain ⟨hrow_G, hcol_G⟩ := hschur x
  obtain ⟨hGv_row, hGv_sum, hGv_up⟩ :=
    summable_matrixAction_sq_of_schur hR₁.le hrow_G hcol_G hv
  simp_rw [matrixAction_apply] at hGv_sum hGv_up
  refine ⟨hGv_row, hGv_sum, ?_, ?_⟩
  · obtain ⟨w, hw_sum, hw_eq, hw_norm⟩ :=
      exists_shift_sub_eq_of_summable_sq (q := (q : ℂ)) (by simpa [abs_of_pos hq0] using hq1) hv
    have hw_shift_sum : Summable (fun m : ℤ ↦ ‖w (m + 1)‖ ^ 2) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hw_sum
    have hGw_row : ∀ n : ℤ, Summable (fun m : ℤ ↦ G n m * w m) :=
      (summable_matrixAction_sq_of_schur hR₁.le hrow_G hcol_G hw_sum).1
    have hGw1_row : ∀ n : ℤ, Summable (fun m : ℤ ↦ G n m * w (m + 1)) :=
      (summable_matrixAction_sq_of_schur hR₁.le hrow_G hcol_G hw_shift_sum).1
    let D : ℤ → ℤ → ℂ := fun n m ↦ G n m - (q : ℂ) * G n (m - 1)
    have hGv_eq_Dw : ∀ n : ℤ, (∑' m : ℤ, G n m * v m) = ∑' m : ℤ, D n m * w m := fun n ↦ by
      have h1 : (∑' m : ℤ, G n m * v m) =
          (∑' m : ℤ, G n m * w m) - (q : ℂ) * ∑' m : ℤ, G n m * w (m + 1) := by
        rw [← tsum_mul_left, ← (hGw_row n).tsum_sub ((hGw1_row n).mul_left (q : ℂ))]
        exact tsum_congr fun m ↦ by rw [← hw_eq m]; ring
      have hshift_eq : (∑' m : ℤ, G n m * w (m + 1)) = ∑' m : ℤ, G n (m - 1) * w m := by
        rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ ↦ G n (m - 1) * w m)]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
      have hGprev_sum : Summable (fun m : ℤ ↦ G n (m - 1) * w m) := by
        rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
        simpa only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right] using hGw1_row n
      rw [h1, hshift_eq, ← tsum_mul_left, ← (hGw_row n).tsum_sub (hGprev_sum.mul_left (q : ℂ))]
      exact tsum_congr fun m ↦ by dsimp only [D]; ring
    let r : ℤ ↪ ℤ := ⟨fun k ↦ ⌊(x + (k : ℝ) / β) / α⌋, (rowSel_strictMono hα hβ hαβ x).injective⟩
    obtain ⟨hD_diag, hD_dec, hD_dom⟩ :=
      rowSel_diag_dom_matrix hg hsupp hα hβ hαβ hδ_low hq0 hq1 hq x
    have hlow_w := hlow_sel D r hD_diag hD_dec hD_dom w hw_sum
      (hGv_sum.congr fun n ↦ by rw [← hGv_eq_Dw n])
    have hlow_v : A ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2) ≤ ∑' n : ℤ, ‖∑' m : ℤ, G n m * v m‖ ^ 2 := by
      have h1q : 0 < 1 + q := by linarith
      have hnorm_v : (1 + q)⁻¹ ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2) ≤ ∑' m : ℤ, ‖w m‖ ^ 2 := by
        have hw' : ∑' m : ℤ, ‖v m‖ ^ 2 ≤ (1 + q) ^ 2 * ∑' m : ℤ, ‖w m‖ ^ 2 := by
          simpa [abs_of_pos hq0] using hw_norm
        calc
          (1 + q)⁻¹ ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2)
              ≤ (1 + q)⁻¹ ^ 2 * ((1 + q) ^ 2 * ∑' m : ℤ, ‖w m‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hw' (sq_nonneg _)
          _ = ∑' m : ℤ, ‖w m‖ ^ 2 := by field_simp [h1q.ne']
      calc
        A ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2)
            = ε ^ 2 * ((1 + q)⁻¹ ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2)) := by
              dsimp only [A]; rw [div_eq_mul_inv]; ring
        _ ≤ ε ^ 2 * (∑' m : ℤ, ‖w m‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_v (sq_nonneg _)
        _ ≤ ∑' n : ℤ, ‖∑' m : ℤ, D n m * w m‖ ^ 2 := hlow_w
        _ = ∑' n : ℤ, ‖∑' m : ℤ, G n m * v m‖ ^ 2 := tsum_congr fun n ↦ by rw [hGv_eq_Dw n]
    have hmul : (A * Real.sqrt (∑' m : ℤ, ‖v m‖ ^ 2)) ^ 2 ≤
        ∑' n : ℤ, ‖∑' m : ℤ, G n m * v m‖ ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hmul
  · have hmul : (∑' n : ℤ, ‖∑' m : ℤ, G n m * v m‖ ^ 2) ≤
        (B * Real.sqrt (∑' m : ℤ, ‖v m‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (mul_pos hR₁ hR₂).le]
      exact hGv_up
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hB.le (Real.sqrt_nonneg _), hmul⟩

private lemma not_isGaborFrame_of_posSupportSup_lt {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀)
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) {α β : ℝ} (hα : x₀ < α) :
    ¬ IsGaborFrame (fun x ↦ (g x : ℂ)) α β := by
  intro hf
  obtain ⟨hg', hframe⟩ := isGaborFrame_iff.mp hf
  obtain ⟨_, _, hframe⟩ := isGaborFrameLp_iff.mp hframe
  rw [MemLp.toLp_congr hg' hg_mem .rfl] at hframe
  have hα_pos : 0 < α := hx₀_nn.trans_lt hα
  have hvol_ne : volume (Set.Ioo x₀ α) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioo hvol_ne (1 : ℂ)
  have hf_zero : f = 0 := hframe.eq_zero_of_forall_inner_eq_zero fun ⟨k, m⟩ ↦ by
    rw [gaborSystemLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (α * (k : ℝ)) (β * (m : ℝ)) hg_mem,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo (a := x₀) (b := α))
        (hμs := hvol_ne) (c := (1 : ℂ))] with x hx hf
    dsimp only [f]
    rw [hx, hf, timeFreqShiftFun_apply, RCLike.inner_apply]
    by_cases hx_mem : x ∈ Set.Ioo x₀ α
    · have hg_zero : g (x - α * (k : ℝ)) = 0 := by
        by_cases hk : k ≤ 0
        · have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          have harg_gt : x₀ < x - α * (k : ℝ) := by nlinarith [hx_mem.1]
          have harg_nn : 0 ≤ x - α * (k : ℝ) := hx₀_nn.trans harg_gt.le
          have hsup_lt : posSupportSup g < ENNReal.ofReal (x - α * (k : ℝ)) := by
            rw [hx₀]
            exact (ENNReal.ofReal_lt_ofReal_iff (hx₀_nn.trans_lt harg_gt)).mpr harg_gt
          exact hg.eq_zero_of_posSupportSup_lt harg_nn hsup_lt
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have harg_neg : x - α * (k : ℝ) < 0 := by nlinarith [hx_mem.2]
          exact hsupp _ harg_neg
      rw [hg_zero, Complex.ofReal_zero, mul_zero, map_zero, mul_zero, Pi.zero_apply]
    · rw [Set.indicator_of_notMem hx_mem, zero_mul, Pi.zero_apply]
  have hf_norm : ‖f‖ = Real.sqrt (α - x₀) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.le),
      norm_one, one_mul, ENNReal.toReal_ofNat, one_div, Real.sqrt_eq_rpow]
  have hpos : 0 < Real.sqrt (α - x₀) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  rw [hf_zero, norm_zero] at hf_norm
  linarith

private lemma hasSum_inner_sq_indicator_Ioo {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) {x₀ β ε : ℝ} (hβ : 0 < β) (hε_β : ε < β⁻¹)
    (hvol_ne : volume (Set.Ioo (x₀ - ε) x₀) ≠ ⊤) :
    let s : Set ℝ := Set.Ioo (x₀ - ε) x₀
    let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioo hvol_ne (1 : ℂ)
    let h_func : ℝ → ℂ := s.indicator (fun x ↦ (g x : ℂ))
    MemLp h_func 2 (volume.restrict (Set.Ioc (x₀ - β⁻¹) x₀)) ∧
      HasSum (fun m : ℤ ↦
        ‖⟪gaborSystemLp (hg_mem.toLp (fun x ↦ (g x : ℂ))) x₀ β (0, m), f⟫_ℂ‖ ^ 2)
        (β⁻¹ * ∫ x in (x₀ - β⁻¹)..x₀, ‖h_func x‖ ^ 2 ∂volume) := by
  intro s f h_func
  let a : ℝ := x₀ - β⁻¹
  have hab : a < x₀ := by linarith [inv_pos.mpr hβ]
  have hba : x₀ - a = β⁻¹ := by dsimp only [a]; ring
  have hs_sub : s ⊆ Set.Ioc a x₀ := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  have hinner_zero : ∀ m : ℤ,
      ⟪gaborSystemLp (hg_mem.toLp (fun x ↦ (g x : ℂ))) x₀ β (0, m), f⟫_ℂ =
        (β⁻¹ : ℝ) • fourierCoeffOn hab h_func m := by
    intro m
    rw [fourierCoeffOn_eq_integral, hba, one_div, inv_inv, smul_smul, inv_mul_cancel₀ hβ.ne',
      one_smul, intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc,
      gaborSystemLp_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (x₀ * (0 : ℤ)) (β * (m : ℝ)) hg_mem,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo (a := x₀ - ε) (b := x₀))
        (hμs := hvol_ne) (c := (1 : ℂ))] with x hx hf
    dsimp only [f]
    rw [hx, hf, timeFreqShiftFun_apply, RCLike.inner_apply, Int.cast_zero, mul_zero, sub_zero]
    by_cases hxs : x ∈ s
    · have hxioc : x ∈ Set.Ioc a x₀ := hs_sub hxs
      rw [Set.indicator_of_mem hxioc, Set.indicator_of_mem (by simpa [s] using hxs)]
      dsimp only [h_func]
      rw [Set.indicator_of_mem hxs, one_mul, map_mul, Complex.conj_ofReal, smul_eq_mul]
      congr 1
      rw [← Complex.exp_conj, fourier_coe_apply]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg]
      push_cast; field_simp [hβ.ne']
    · rw [Set.indicator_of_notMem (by simpa [s] using hxs), zero_mul]
      by_cases hxioc : x ∈ Set.Ioc a x₀
      · rw [Set.indicator_of_mem hxioc]
        dsimp only [h_func]
        rw [Set.indicator_of_notMem hxs, smul_zero]
      · rw [Set.indicator_of_notMem hxioc]
  have hmem_loc : MemLp h_func 2 (volume.restrict (Set.Ioc a x₀)) :=
    (hg_mem.restrict _).norm.mono'
      (hg_mem.aestronglyMeasurable.indicator measurableSet_Ioo).restrict
      (.of_forall fun x ↦ by dsimp only [h_func]; by_cases hxs : x ∈ s <;> simp [hxs])
  refine ⟨hmem_loc, ?_⟩
  have hP := hasSum_sq_fourierCoeffOn hab hmem_loc
  rw [hba, inv_inv, smul_eq_mul] at hP
  have hnorm_eq : ∀ m : ℤ,
      ‖⟪gaborSystemLp (hg_mem.toLp (fun x ↦ (g x : ℂ))) x₀ β (0, m), f⟫_ℂ‖ ^ 2 =
        (β⁻¹) ^ 2 * ‖fourierCoeffOn hab h_func m‖ ^ 2 := fun m ↦ by
    rw [hinner_zero m, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hβ).le, mul_pow]
  simp_rw [hnorm_eq]
  have hm := hP.mul_left ((β⁻¹) ^ 2)
  have hfac : (β⁻¹) ^ 2 * (β * ∫ x in a..x₀, ‖h_func x‖ ^ 2 ∂volume) =
      β⁻¹ * ∫ x in a..x₀, ‖h_func x‖ ^ 2 ∂volume := by
    field_simp [hβ.ne']
  rwa [hfac] at hm

private lemma not_isGaborFrame_at_endpoint_zero_limit {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {x₀ β : ℝ} (hx₀_pos : 0 < x₀) (hβ : 0 < β)
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) (hL : Tendsto g (𝓝[<] x₀) (𝓝 0)) :
    ¬ IsGaborFrame (fun x ↦ (g x : ℂ)) x₀ β := by
  intro hf
  obtain ⟨hg', hframe⟩ := isGaborFrame_iff.mp hf
  obtain ⟨A, B, hframe⟩ := isGaborFrameLp_iff.mp hframe
  rw [MemLp.toLp_congr hg' hg_mem .rfl] at hframe
  obtain ⟨hA, _, hfx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
  let r : ℝ := Real.sqrt (β * A / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_mem : {t : ℝ | dist (g t) 0 < r} ∈ 𝓝[<] x₀ := Metric.tendsto_nhds.mp hL r hr_pos
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp hr_mem
  let ε : ℝ := min (δ₁ / 2) (min (x₀ / 2) (β⁻¹ / 2))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_δ : ε < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hε_x₀ : ε < x₀ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hx₀_pos))
  have hε_β : ε < β⁻¹ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr hβ)))
  let s : Set ℝ := Set.Ioo (x₀ - ε) x₀
  have hvol_ne : volume s ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioo hvol_ne (1 : ℂ)
  have hf_norm_sq : ‖f‖ ^ 2 = ε := by
    have hnorm : ‖f‖ = Real.sqrt ε := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simp only [Measure.real, Real.volume_Ioo, show x₀ - (x₀ - ε) = ε by ring,
        ENNReal.toReal_ofReal hε_pos.le, norm_one, one_mul, ENNReal.toReal_ofNat, one_div,
        Real.sqrt_eq_rpow]
    rw [hnorm, Real.sq_sqrt hε_pos.le]
  have hother_zero : ∀ {k : ℤ} (m : ℤ), k ≠ 0 →
      ⟪gaborSystemLp (hg_mem.toLp (fun x ↦ (g x : ℂ))) x₀ β (k, m), f⟫_ℂ = 0 := by
    intro k m hk
    rw [gaborSystemLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (x₀ * (k : ℝ)) (β * (m : ℝ)) hg_mem,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo (a := x₀ - ε) (b := x₀))
        (hμs := hvol_ne) (c := (1 : ℂ))] with x hx hf
    dsimp only [f]
    rw [hx, hf, timeFreqShiftFun_apply, RCLike.inner_apply]
    by_cases hxs : x ∈ s
    · have hg_zero : g (x - x₀ * (k : ℝ)) = 0 := by
        rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
        · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          have harg_gt : x₀ < x - x₀ * (k : ℝ) := by nlinarith [hxs.1, hε_x₀]
          have harg_nn : 0 ≤ x - x₀ * (k : ℝ) := hx₀_pos.le.trans harg_gt.le
          have hsup_lt : posSupportSup g < ENNReal.ofReal (x - x₀ * (k : ℝ)) := by
            rw [hx₀]
            exact (ENNReal.ofReal_lt_ofReal_iff (hx₀_pos.trans harg_gt)).mpr harg_gt
          exact hg.eq_zero_of_posSupportSup_lt harg_nn hsup_lt
        · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have harg_neg : x - x₀ * (k : ℝ) < 0 := by nlinarith [hxs.2]
          exact hsupp _ harg_neg
      rw [hg_zero, Complex.ofReal_zero, mul_zero, map_zero, mul_zero, Pi.zero_apply]
    · rw [Set.indicator_of_notMem (by simpa [s] using hxs), zero_mul, Pi.zero_apply]
  let a : ℝ := x₀ - β⁻¹
  have hab : a < x₀ := by linarith [inv_pos.mpr hβ]
  let h_func : ℝ → ℂ := s.indicator (fun x ↦ (g x : ℂ))
  have hs_sub : s ⊆ Set.Ioc a x₀ := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  obtain ⟨hmem_loc, hrow0⟩ := hasSum_inner_sq_indicator_Ioo hg_mem hβ hε_β hvol_ne
  have hint_le : ∫ x in a..x₀, ‖h_func x‖ ^ 2 ∂volume ≤ (β * A / 2) * ε := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    have hbound : ∀ x : ℝ, (Set.Ioc a x₀).indicator (fun y ↦ ‖h_func y‖ ^ 2) x ≤
        s.indicator (fun _ ↦ β * A / 2) x := fun x ↦ by
      by_cases hxs : x ∈ s
      · have hxioc : x ∈ Set.Ioc a x₀ := hs_sub hxs
        rw [Set.indicator_of_mem hxioc, Set.indicator_of_mem hxs]
        dsimp only [h_func]
        rw [Set.indicator_of_mem hxs, Complex.norm_real, Real.norm_eq_abs]
        have hx_ball : x ∈ Metric.ball x₀ δ₁ ∩ Set.Iio x₀ := by
          refine ⟨Metric.mem_ball.mpr ?_, hxs.2⟩
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxs.2), neg_sub]
          linarith [hxs.1]
        have hdist : dist (g x) 0 < r := hball hx_ball
        rw [Real.dist_eq, sub_zero] at hdist
        have hsq := pow_le_pow_left₀ (abs_nonneg (g x)) hdist.le 2
        simpa only [sq_abs, r, Real.sq_sqrt (by positivity : 0 ≤ β * A / 2)] using hsq
      · by_cases hxioc : x ∈ Set.Ioc a x₀
        · rw [Set.indicator_of_mem hxioc, Set.indicator_of_notMem hxs]
          dsimp only [h_func]
          rw [Set.indicator_of_notMem hxs, norm_zero, zero_pow two_ne_zero]
        · rw [Set.indicator_of_notMem hxioc, Set.indicator_of_notMem hxs]
    have hint1 : Integrable (fun x ↦ (Set.Ioc a x₀).indicator (fun y ↦ ‖h_func y‖ ^ 2) x) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hmem_loc.norm.integrable_sq
    have hint2 : Integrable (fun x ↦ s.indicator (fun _ ↦ β * A / 2) x) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const hvol_ne)
    refine (integral_mono hint1 hint2 hbound).trans_eq ?_
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Real.volume_Ioo, show x₀ - (x₀ - ε) = ε by ring,
      ENNReal.toReal_ofReal hε_pos.le]
    ring
  have hfx_f := hfx f
  have hsum_collapse :
      ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp (hg_mem.toLp (fun x ↦ (g x : ℂ))) x₀ β km, f⟫_ℂ‖ ^ 2 =
        ∑' m : ℤ, ‖⟪gaborSystemLp (hg_mem.toLp (fun x ↦ (g x : ℂ))) x₀ β (0, m), f⟫_ℂ‖ ^ 2 := by
    rw [hfx_f.1.tsum_prod]
    refine tsum_eq_single (0 : ℤ) fun k hk ↦ ?_
    simp_rw [hother_zero _ hk, norm_zero, zero_pow two_ne_zero, tsum_zero]
  have hlow := hfx_f.2.1
  rw [hf_norm_sq, hsum_collapse, hrow0.tsum_eq] at hlow
  have hup : β⁻¹ * ∫ x in a..x₀, ‖h_func x‖ ^ 2 ∂volume ≤ (A / 2) * ε := by
    calc
      β⁻¹ * ∫ x in a..x₀, ‖h_func x‖ ^ 2 ∂volume
          ≤ β⁻¹ * ((β * A / 2) * ε) := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hβ).le
      _ = (A / 2) * ε := by field_simp [hβ.ne']
  linarith [mul_pos hA hε_pos]

/-! ### Main classification theorem -/

/-- **Main classification, unbounded-support case**: if `g : ℝ → ℝ` has complexification in
`L²(ℝ, ℂ)`, vanishes on `(-∞, 0)`, is stably decreasing on `[0, ∞)`, and satisfies
`posSupportSup g = ⊤`, then for `α, β > 0` the Gabor system `𝒢(g, α, β)` is a frame if and only
if `α * β ≤ 1`. -/
theorem gaborFrame_stablyDecreasing_iff_unbounded {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) (hx₀ : posSupportSup g = ⊤) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    IsGaborFrame (fun x ↦ (g x : ℂ)) α β ↔ α * β ≤ 1 := by
  refine ⟨fun hf ↦ hf.mul_le_one, fun hαβ ↦ ?_⟩
  have hlt : ENNReal.ofReal α < posSupportSup g := by rw [hx₀]; exact ENNReal.ofReal_lt_top
  have hδ : 0 < g α := hg.pos_of_lt_posSupportSup hα.le hlt
  exact isGaborFrame_of_stablyDecreasing_pos_on_Ico hg_mem hsupp hg hα hβ hαβ hδ
    fun τ hτ0 hτα ↦ hg.le_of_le hτ0 hτα.le

/-- **Main classification, positive-limit case**: if `g : ℝ → ℝ` has complexification in
`L²(ℝ, ℂ)`, vanishes on `(-∞, 0)`, is stably decreasing on `[0, ∞)`, satisfies
`posSupportSup g = ENNReal.ofReal x₀` (`0 ≤ x₀`), and `Tendsto g (𝓝[<] x₀) (𝓝 L)` with `0 < L`,
then for `α, β > 0` the Gabor system `𝒢(g, α, β)` is a frame if and only if `α * β ≤ 1` and
`α ≤ x₀`. -/
theorem gaborFrame_stablyDecreasing_iff_pos_limit {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {x₀ L : ℝ} (hx₀_nn : 0 ≤ x₀)
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) (hL_pos : 0 < L)
    (hL : Tendsto g (𝓝[<] x₀) (𝓝 L)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame (fun x ↦ (g x : ℂ)) α β ↔ α * β ≤ 1 ∧ α ≤ x₀ := by
  constructor
  · intro hf
    refine ⟨hf.mul_le_one, ?_⟩
    by_contra! hx₀_lt
    exact not_isGaborFrame_of_posSupportSup_lt hg_mem hsupp hg hx₀_nn hx₀ hx₀_lt hf
  · rintro ⟨hαβ, hαx₀⟩
    obtain ⟨L', _, hL', hL'_le⟩ := hg.exists_tendsto_left hsupp hx₀
    have hL_eq : L = L' := tendsto_nhds_unique hL hL'
    rw [← hL_eq] at hL'_le
    exact isGaborFrame_of_stablyDecreasing_pos_on_Ico hg_mem hsupp hg hα hβ hαβ hL_pos
      fun τ hτ0 hτα ↦ hL'_le τ hτ0 (hτα.trans_le hαx₀)

/-- **Main classification, zero-limit case**: if `g : ℝ → ℝ` has complexification in `L²(ℝ, ℂ)`,
vanishes on `(-∞, 0)`, is stably decreasing on `[0, ∞)`, satisfies
`posSupportSup g = ENNReal.ofReal x₀` (`0 ≤ x₀`), and `Tendsto g (𝓝[<] x₀) (𝓝 0)`, then for
`α, β > 0` the Gabor system `𝒢(g, α, β)` is a frame if and only if `α * β ≤ 1` and `α < x₀`. -/
theorem gaborFrame_stablyDecreasing_iff_zero_limit {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀)
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) (hL : Tendsto g (𝓝[<] x₀) (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame (fun x ↦ (g x : ℂ)) α β ↔ α * β ≤ 1 ∧ α < x₀ := by
  constructor
  · intro hf
    refine ⟨hf.mul_le_one, ?_⟩
    by_contra! hx₀_le
    rcases eq_or_lt_of_le hx₀_le with rfl | hx₀_lt
    · exact not_isGaborFrame_at_endpoint_zero_limit hg_mem hsupp hg hα hβ hx₀ hL hf
    · exact not_isGaborFrame_of_posSupportSup_lt hg_mem hsupp hg hx₀_nn hx₀ hx₀_lt hf
  · rintro ⟨hαβ, hαx₀⟩
    have hx₀_pos : 0 < x₀ := hα.trans hαx₀
    have hlt : ENNReal.ofReal α < posSupportSup g := by
      rw [hx₀]
      exact (ENNReal.ofReal_lt_ofReal_iff hx₀_pos).mpr hαx₀
    have hδ : 0 < g α := hg.pos_of_lt_posSupportSup hα.le hlt
    exact isGaborFrame_of_stablyDecreasing_pos_on_Ico hg_mem hsupp hg hα hβ hαβ hδ
      fun τ hτ0 hτα ↦ hg.le_of_le hτ0 hτα.le

/-- Frame-set characterization (unbounded-support case): `p ∈ gaborFrameSet g` if and only if
`0 < p.1`, `0 < p.2`, and `p.1 * p.2 ≤ 1`. -/
theorem mem_gaborFrameSet_stablyDecreasing_iff_unbounded {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) (hx₀ : posSupportSup g = ⊤) {p : ℝ × ℝ} :
    p ∈ gaborFrameSet (fun x ↦ (g x : ℂ)) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 := by
  rw [mem_gaborFrameSet_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  exact gaborFrame_stablyDecreasing_iff_unbounded hg_mem hsupp hg hx₀ h1 h2

/-- Frame-set characterization (positive-limit case): `p ∈ gaborFrameSet g` if and only if
`0 < p.1`, `0 < p.2`, `p.1 * p.2 ≤ 1`, and `p.1 ≤ x₀`. -/
theorem mem_gaborFrameSet_stablyDecreasing_iff_pos_limit {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {x₀ L : ℝ} (hx₀_nn : 0 ≤ x₀)
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) (hL_pos : 0 < L)
    (hL : Tendsto g (𝓝[<] x₀) (𝓝 L)) {p : ℝ × ℝ} :
    p ∈ gaborFrameSet (fun x ↦ (g x : ℂ)) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 ∧ p.1 ≤ x₀ := by
  rw [mem_gaborFrameSet_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  exact gaborFrame_stablyDecreasing_iff_pos_limit hg_mem hsupp hg hx₀_nn hx₀ hL_pos hL h1 h2

/-- Frame-set characterization (zero-limit case): `p ∈ gaborFrameSet g` if and only if
`0 < p.1`, `0 < p.2`, `p.1 * p.2 ≤ 1`, and `p.1 < x₀`. -/
theorem mem_gaborFrameSet_stablyDecreasing_iff_zero_limit {g : ℝ → ℝ}
    (hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 volume) (hsupp : ∀ x < 0, g x = 0)
    (hg : IsStablyDecreasing g) {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀)
    (hx₀ : posSupportSup g = ENNReal.ofReal x₀) (hL : Tendsto g (𝓝[<] x₀) (𝓝 0))
    {p : ℝ × ℝ} :
    p ∈ gaborFrameSet (fun x ↦ (g x : ℂ)) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 ∧ p.1 < x₀ := by
  rw [mem_gaborFrameSet_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  exact gaborFrame_stablyDecreasing_iff_zero_limit hg_mem hsupp hg hx₀_nn hx₀ hL h1 h2

/-! ### Concrete Section 1 benchmark witnesses -/

/-- Frame characterization for `(1 - x) * 1_{[0, 1]}(x)` at `α, β > 0`: it generates a Gabor
frame if and only if `α * β ≤ 1` and `α < 1`. -/
theorem gaborFrame_one_sub_indicator_Icc_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0 : ℝ) : ℂ)) α β ↔
      α * β ≤ 1 ∧ α < 1 := by
  obtain ⟨hg, hx₀, hL⟩ := isStablyDecreasing_one_sub_indicator_Icc
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0)
      volume :=
    (Measurable.ite measurableSet_Icc (by fun_prop) measurable_const).aestronglyMeasurable
  have hsupp : ∀ x < 0, (if x ∈ Set.Icc (0 : ℝ) 1 then (1 : ℝ) - x else 0) = 0 := fun x hx ↦ by
    simp [show x ∉ Set.Icc (0 : ℝ) 1 from fun h ↦ hx.not_ge h.1]
  exact gaborFrame_stablyDecreasing_iff_zero_limit (hg.memLp_two hmeas hsupp) hsupp hg
    zero_le_one hx₀ hL hα hβ

/-- Full frame-set characterization for `(1 - x) * 1_{[0, 1]}(x)`. -/
theorem mem_gaborFrameSet_one_sub_indicator_Icc_iff {p : ℝ × ℝ} :
    p ∈ gaborFrameSet
        (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0 : ℝ) : ℂ)) ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 ∧ p.1 < 1 := by
  rw [mem_gaborFrameSet_iff]
  exact and_congr_right fun h1 ↦ and_congr_right fun h2 ↦
    gaborFrame_one_sub_indicator_Icc_iff h1 h2

/-- Positive critical-density witness for `(1 - x) * 1_{[0, 1]}(x)` at `(1 / 2, 2)`. -/
theorem mem_gaborFrameSet_one_sub_indicator_Icc_half_two :
    ((1 / 2 : ℝ), (2 : ℝ)) ∈
      gaborFrameSet (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0 : ℝ) : ℂ)) :=
  mem_gaborFrameSet_one_sub_indicator_Icc_iff.mpr (by norm_num)

/-- Boundary negative witness: `(1 - x) * 1_{[0, 1]}(x)` fails to generate a Gabor frame at
`(1, 1)` because its left limit at `1⁻` is `0`. -/
theorem not_isGaborFrame_one_sub_indicator_Icc_one_one :
    ¬ IsGaborFrame (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0 : ℝ) : ℂ)) 1 1 := by
  rw [gaborFrame_one_sub_indicator_Icc_iff zero_lt_one zero_lt_one]
  norm_num

/-- Frame characterization for `exp (-x) * 1_{[0, 1]}(x)` at `α, β > 0`: it generates a Gabor frame
if and only if `α * β ≤ 1` and `α ≤ 1`. -/
theorem gaborFrame_exp_neg_indicator_Icc_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame
        (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0 : ℝ) : ℂ)) α β ↔
      α * β ≤ 1 ∧ α ≤ 1 := by
  obtain ⟨hg, hx₀, hL, hL_pos⟩ := isStablyDecreasing_exp_neg_indicator_Icc
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0)
      volume :=
    (Measurable.ite measurableSet_Icc (by fun_prop) measurable_const).aestronglyMeasurable
  have hsupp : ∀ x < 0, (if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0) = 0 := fun x hx ↦ by
    simp [show x ∉ Set.Icc (0 : ℝ) 1 from fun h ↦ hx.not_ge h.1]
  exact gaborFrame_stablyDecreasing_iff_pos_limit (hg.memLp_two hmeas hsupp) hsupp hg
    zero_le_one hx₀ hL_pos hL hα hβ

/-- Full frame-set characterization for `exp (-x) * 1_{[0, 1]}(x)`. -/
theorem mem_gaborFrameSet_exp_neg_indicator_Icc_iff {p : ℝ × ℝ} :
    p ∈ gaborFrameSet
        (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0 : ℝ) : ℂ)) ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 ∧ p.1 ≤ 1 := by
  rw [mem_gaborFrameSet_iff]
  exact and_congr_right fun h1 ↦ and_congr_right fun h2 ↦
    gaborFrame_exp_neg_indicator_Icc_iff h1 h2

/-- Boundary critical-density positive witness: `exp (-x) * 1_{[0, 1]}(x)` generates a Gabor frame
at `(1, 1)` because its left limit at `1⁻` is `exp (-1) > 0`. -/
theorem mem_gaborFrameSet_exp_neg_indicator_Icc_one_one :
    ((1 : ℝ), (1 : ℝ)) ∈
      gaborFrameSet (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0 : ℝ) : ℂ)) :=
  mem_gaborFrameSet_exp_neg_indicator_Icc_iff.mpr (by norm_num)

/-- Negative witness: `exp (-x) * 1_{[0, 1]}(x)` fails to generate a Gabor frame at `(3 / 2, 1 / 2)`
because `3 / 2 > 1` exceeds the support length even though `α * β = 3 / 4 ≤ 1`. -/
theorem not_isGaborFrame_exp_neg_indicator_Icc_three_halves_half :
    ¬ IsGaborFrame
      (fun x : ℝ ↦ ((if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (-x) else 0 : ℝ) : ℂ))
      (3 / 2) (1 / 2) := by
  rw [gaborFrame_exp_neg_indicator_Icc_iff (by norm_num) (by norm_num)]
  norm_num

/-- Frame characterization for the one-sided exponential `exp (-c * x) * 1_{[0, ∞)}(x)` (`c > 0`)
at `α, β > 0`: it generates a Gabor frame if and only if `α * β ≤ 1`. -/
theorem gaborFrame_exp_neg_mul_indicator_Ici_iff {c : ℝ} (hc : 0 < c) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame (fun x : ℝ ↦ ((if 0 ≤ x then Real.exp (-c * x) else 0 : ℝ) : ℂ)) α β ↔
      α * β ≤ 1 := by
  obtain ⟨hg, hx₀⟩ := isStablyDecreasing_exp_neg_mul_indicator_Ici hc
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-c * x) else 0) volume :=
    (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable
  have hsupp : ∀ x < 0, (if 0 ≤ x then Real.exp (-c * x) else 0) = 0 := fun x hx ↦ by
    simp [hx.not_ge]
  exact gaborFrame_stablyDecreasing_iff_unbounded (hg.memLp_two hmeas hsupp) hsupp hg hx₀ hα hβ

/-- Full frame-set characterization for `exp (-c * x) * 1_{[0, ∞)}(x)` (`c > 0`). -/
theorem mem_gaborFrameSet_exp_neg_mul_indicator_Ici_iff {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} :
    p ∈ gaborFrameSet (fun x : ℝ ↦ ((if 0 ≤ x then Real.exp (-c * x) else 0 : ℝ) : ℂ)) ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ 1 := by
  rw [mem_gaborFrameSet_iff]
  exact and_congr_right fun h1 ↦ and_congr_right fun h2 ↦
    gaborFrame_exp_neg_mul_indicator_Ici_iff hc h1 h2

/-- Positive critical-density witness: for `c > 0`, `exp (-c * x) * 1_{[0, ∞)}(x)` generates a
Gabor frame at `(2, 1 / 2)`. -/
theorem mem_gaborFrameSet_exp_neg_mul_indicator_Ici_two_half {c : ℝ} (hc : 0 < c) :
    ((2 : ℝ), (1 / 2 : ℝ)) ∈
      gaborFrameSet (fun x : ℝ ↦ ((if 0 ≤ x then Real.exp (-c * x) else 0 : ℝ) : ℂ)) :=
  (mem_gaborFrameSet_exp_neg_mul_indicator_Ici_iff hc).mpr (by norm_num)

/-- Supercritical negative witness: for `c > 0`, `exp (-c * x) * 1_{[0, ∞)}(x)` fails to generate
a Gabor frame at `(2, 1)`. -/
theorem not_isGaborFrame_exp_neg_mul_indicator_Ici_two_one {c : ℝ} (hc : 0 < c) :
    ¬ IsGaborFrame (fun x : ℝ ↦ ((if 0 ≤ x then Real.exp (-c * x) else 0 : ℝ) : ℂ)) 2 1 := by
  rw [gaborFrame_exp_neg_mul_indicator_Ici_iff hc (by norm_num) zero_lt_one]
  norm_num

end Papers.arxiv_2505_14207
