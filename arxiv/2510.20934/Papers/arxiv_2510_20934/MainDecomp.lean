module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircleExtension.Expansion
public import Papers.arxiv_2510_20934.ExceptionStructure
public import Papers.arxiv_2510_20934.QuadratureTail

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Push
import Papers.arxiv_2510_20934.MainDecompExc
import Papers.arxiv_2510_20934.MainDecompTriv

/-!
# Section 3 Decomposition and Conditional Trigonometric Polynomial Deficit Bound

This module formalizes the Section 3 algebraic and combinatorial decomposition of the sextic
Fourier extension integral on the circle for finite spectra $S \subseteq A_{\lambda, q}$ with
lacunary constant $> 3$, together with the conditional quantitative $L^6(\mathbb{R}^2)$ deficit
bound under the Lemma 7 bounds on `sexticF`, under standard Lean axioms:

1. **Parametric algebraic inequality (`basic_ineq_param`, Eq. (6))**:
   $r^3 s \le \frac{b}{2b - 2} r^4 + \frac{1}{2b - 2} s^4 + \frac{b - 3}{2b - 2} r^2 s^2$
   for all $r, s \in \mathbb{R}$ and $b > 1$.
2. **Symmetric zero-containing extension**: extending a finite spectral support $S$ to
   $S' = \{0\} \cup S \cup (-S)$ with zero-extended coefficients preserves `circleTrigPoly` and the
   off-zero $\ell^6$ sum.
3. **Required sextic ratio bounds (`SexticFRequiredBounds`)**: collects the Lemma 7 lower bounds on
   `sexticF` together with $F(1, 1, 4) > 17.3$ and $F(2, 2, 8) > 17.3$ needed for Systems (7)–(11).
4. **Conditional trigonometric polynomial deficit bound**:
   `integral_norm_pow_six_circleFourierExt_circleTrigPoly_deficit_of_bounds` proves the sharp
   $L^6(\mathbb{R}^2)$ extension inequality with off-zero spectral deficit
   $(2\pi)^7 (\frac{1}{16} \mathcal{I}(0, 0, 0)) \sum_{k \in S \setminus \{0\}} \|c_k\|^6$.

## Main declarations

- `Papers.arxiv_2510_20934.basic_ineq_param`.
- `Papers.arxiv_2510_20934.symmZeroSpec`, `Papers.arxiv_2510_20934.symmZeroCoeff`,
  `Papers.arxiv_2510_20934.symmZeroSpec_subset_lacunarySpec`,
  `Papers.arxiv_2510_20934.circleTrigPoly_symmZero`,
  `Papers.arxiv_2510_20934.sum_erase_zero_norm_pow_six_symmZero`.
- `Papers.arxiv_2510_20934.SexticFRequiredBounds`,
  `Papers.arxiv_2510_20934.sexticFRequiredBounds_iff`.
- `Papers.arxiv_2510_20934` main theorem:
  `integral_norm_pow_six_circleFourierExt_circleTrigPoly_deficit_of_bounds`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`), Section 3, Eq. (6), and Systems (7)–(11).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

open MeasureTheory
open scoped ComplexConjugate Pointwise Real

local instance instFactTwoPiPosMainDecomp : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Parametric algebraic inequality (Eq. (6)) -/

/-- Basic parametric algebraic inequality:
for `r s b : ℝ` with `1 < b`,
`r^3 * s ≤ b / (2 * b - 2) * r^4 + 1 / (2 * b - 2) * s^4 + (b - 3) / (2 * b - 2) * r^2 * s^2`. -/
theorem basic_ineq_param {r s b : ℝ} (hb : 1 < b) :
    r ^ 3 * s ≤
      b / (2 * b - 2) * r ^ 4 + 1 / (2 * b - 2) * s ^ 4 +
        (b - 3) / (2 * b - 2) * r ^ 2 * s ^ 2 := by
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hden : 0 < 2 * b - 2 := by linarith
  have hsq : 0 ≤ (r - s) ^ 2 * ((b - 1) * r ^ 2 + (r + s) ^ 2) := by positivity
  rw [← sub_nonneg]
  have hid :
      b / (2 * b - 2) * r ^ 4 + 1 / (2 * b - 2) * s ^ 4 +
          (b - 3) / (2 * b - 2) * r ^ 2 * s ^ 2 - r ^ 3 * s =
        ((r - s) ^ 2 * ((b - 1) * r ^ 2 + (r + s) ^ 2)) / (2 * b - 2) := by
    field_simp [hden.ne']
    ring
  rw [hid]
  exact div_nonneg hsq hden.le

/-! ### Symmetric zero-containing extension of finite spectrum -/

/-- Symmetric zero-containing extension `S' = insert 0 (S ∪ S.image (-·))` of a finite spectrum
`S : Finset ℤ`. -/
def symmZeroSpec (S : Finset ℤ) : Finset ℤ :=
  insert 0 (S ∪ S.image (-·))

/-- Zero-extended Fourier coefficient sequence outside `S`. -/
def symmZeroCoeff (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k ∈ S then c k else 0

/-- Unfolding formula for `symmZeroSpec`. -/
theorem symmZeroSpec_def (S : Finset ℤ) :
    symmZeroSpec S = insert 0 (S ∪ S.image (-·)) := by rfl

/-- Unfolding formula for `symmZeroCoeff`. -/
theorem symmZeroCoeff_def (S : Finset ℤ) (c : ℤ → ℂ) :
    symmZeroCoeff S c = fun k ↦ if k ∈ S then c k else 0 := by rfl

/-- Application formula for `symmZeroCoeff`. -/
@[simp] theorem symmZeroCoeff_apply (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    symmZeroCoeff S c k = if k ∈ S then c k else 0 := by rfl

/-- Every element of `S` belongs to `symmZeroSpec S`. -/
theorem subset_symmZeroSpec (S : Finset ℤ) : S ⊆ symmZeroSpec S := by
  intro k hk
  simp [symmZeroSpec_def, hk]

/-- `0` belongs to `symmZeroSpec S`. -/
theorem zero_mem_symmZeroSpec (S : Finset ℤ) : (0 : ℤ) ∈ symmZeroSpec S := by
  simp [symmZeroSpec_def]

/-- `symmZeroSpec S` is closed under negation. -/
theorem neg_mem_symmZeroSpec {S : Finset ℤ} {k : ℤ} (hk : k ∈ symmZeroSpec S) :
    -k ∈ symmZeroSpec S := by
  simp only [symmZeroSpec_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hk ⊢
  rcases hk with rfl | hk | ⟨a, ha, rfl⟩
  · left; simp
  · right; right; exact ⟨k, hk, rfl⟩
  · right; left; simpa using ha

/-- If `S ⊆ lacunarySpec lam` and `IsLacunaryThree lam`, then
`symmZeroSpec S ⊆ lacunarySpec lam`. -/
theorem symmZeroSpec_subset_lacunarySpec {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S : Finset ℤ} (hS : (S : Set ℤ) ⊆ lacunarySpec lam) :
    (symmZeroSpec S : Set ℤ) ⊆ lacunarySpec lam := by
  intro k hk
  simp only [Finset.mem_coe, symmZeroSpec_def, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image] at hk
  rcases hk with rfl | hk | ⟨a, ha, rfl⟩
  · exact zero_mem_lacunarySpec hlam
  · exact hS hk
  · exact neg_mem_lacunarySpec (hS ha)

/-- Extending `S` to `symmZeroSpec S` with `symmZeroCoeff S c` preserves `circleTrigPoly`. -/
theorem circleTrigPoly_symmZero (S : Finset ℤ) (c : ℤ → ℂ) :
    circleTrigPoly (symmZeroSpec S) (symmZeroCoeff S c) = circleTrigPoly S c := by
  ext w
  simp only [circleTrigPoly_apply]
  refine (Finset.sum_subset (subset_symmZeroSpec S) fun k _ hk ↦ ?_).symm.trans ?_
  · simp [symmZeroCoeff_apply, hk]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [symmZeroCoeff_apply, hk]

/-- Extending `S` to `symmZeroSpec S` with `symmZeroCoeff S c` preserves the off-zero
$\ell^6$ sum. -/
theorem sum_erase_zero_norm_pow_six_symmZero (S : Finset ℤ) (c : ℤ → ℂ) :
    ∑ k ∈ (symmZeroSpec S).erase 0, ‖symmZeroCoeff S c k‖ ^ 6 =
      ∑ k ∈ S.erase 0, ‖c k‖ ^ 6 := by
  have hsub : S.erase 0 ⊆ (symmZeroSpec S).erase 0 :=
    Finset.erase_subset_erase 0 (subset_symmZeroSpec S)
  refine (Finset.sum_subset hsub fun k _ hk ↦ ?_).symm.trans ?_
  · have hnot : k ∉ S := fun hkS ↦
      hk (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ‹_›).1, hkS⟩)
    simp [symmZeroCoeff_apply, hnot]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [symmZeroCoeff_apply, (Finset.mem_erase.mp hk).2]

/-! ### Required bounds on `sexticF` (Lemma 7 + `(1, 1, 4)` and `(2, 2, 8)`) -/

/-- The exact collection of lower bounds on `sexticF` from Lemma 7 together with the two explicit
bounds `17.3 < sexticF 1 1 4` and `17.3 < sexticF 2 2 8` required by Systems (7)–(11). -/
def SexticFRequiredBounds (lam : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (5 : ℝ) ≤ sexticF n 0 0) ∧
  (∀ n : ℕ, 1 ≤ n → (794 / 100 : ℝ) < sexticF n n 0) ∧
  (∀ n : ℕ, 3 ≤ n → (108 / 10 : ℝ) < sexticF n n 0) ∧
  (∀ n : ℕ, 1 ≤ n → (32 / 10 : ℝ) < sexticF n n n) ∧
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m → (n, m) ≠ (1, 2) → (10 : ℝ) < sexticF n n m) ∧
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m → n ∈ Set.range lam → m ∈ Set.range lam →
    (132 / 10 : ℝ) < sexticF n n m) ∧
  (∀ n m k : ℕ, k < m → m < n → (n, m, k) ≠ (3, 2, 0) → (18 : ℝ) < sexticF n m k) ∧
  (∀ n m k : ℕ, k < m → m < n → n ∈ Set.range lam → m ∈ Set.range lam → k ∈ Set.range lam →
    (21 : ℝ) < sexticF n m k) ∧
  ((173 / 10 : ℝ) < sexticF 1 1 4 ∧ (173 / 10 : ℝ) < sexticF 2 2 8)

/-- Unfolding characterization of `SexticFRequiredBounds`. -/
@[simp] theorem sexticFRequiredBounds_iff (lam : ℕ → ℕ) :
    SexticFRequiredBounds lam ↔
      (∀ n : ℕ, 1 ≤ n → (5 : ℝ) ≤ sexticF n 0 0) ∧
      (∀ n : ℕ, 1 ≤ n → (794 / 100 : ℝ) < sexticF n n 0) ∧
      (∀ n : ℕ, 3 ≤ n → (108 / 10 : ℝ) < sexticF n n 0) ∧
      (∀ n : ℕ, 1 ≤ n → (32 / 10 : ℝ) < sexticF n n n) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m → (n, m) ≠ (1, 2) → (10 : ℝ) < sexticF n n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≠ m → n ∈ Set.range lam → m ∈ Set.range lam →
        (132 / 10 : ℝ) < sexticF n n m) ∧
      (∀ n m k : ℕ, k < m → m < n → (n, m, k) ≠ (3, 2, 0) → (18 : ℝ) < sexticF n m k) ∧
      (∀ n m k : ℕ, k < m → m < n → n ∈ Set.range lam → m ∈ Set.range lam →
        k ∈ Set.range lam → (21 : ℝ) < sexticF n m k) ∧
      ((173 / 10 : ℝ) < sexticF 1 1 4 ∧ (173 / 10 : ℝ) < sexticF 2 2 8) := by
  rfl

/-! ### Conditional trigonometric polynomial $L^6(\mathbb{R}^2)$ deficit bound -/

/-- **Conditional Section 3 trigonometric polynomial deficit bound**: assuming `IsLacunaryThree lam`
and `SexticFRequiredBounds lam`, every trigonometric polynomial `circleTrigPoly S c` with finite
frequency support `S ⊆ lacunarySpec lam` satisfies the sharp circle Fourier extension inequality
with quantitative off-zero $\ell^6$ spectral deficit
`(2 * π) ^ 7 * ((1 / 16) * besselSexticDiag 0 0 0) * ∑ k ∈ S.erase 0, ‖c k‖ ^ 6`. -/
theorem integral_norm_pow_six_circleFourierExt_circleTrigPoly_deficit_of_bounds
    {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam) (hF : SexticFRequiredBounds lam)
    {S : Finset ℤ} (hS : (S : Set ℤ) ⊆ lacunarySpec lam) (c : ℤ → ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6) +
        (2 * π) ^ 7 * ((1 / 16 : ℝ) * Real.besselSexticDiag 0 0 0) *
          ∑ k ∈ S.erase 0, ‖c k‖ ^ 6 ≤
      (2 * π) ^ 4 * (∫ r in Set.Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖circleTrigPoly S c w‖ ^ 2) ^ 3 := by
  classical
  rcases sexticFRequiredBounds_iff lam |>.mp hF with
    ⟨hF_n00, hF_nn0_1, hF_nn0_3, hF_nnn, _, hF_nnm_lac, _, hF_nmk_lac, hF_114, hF_228⟩
  let S' : Finset ℤ := symmZeroSpec S
  let c' : ℤ → ℂ := symmZeroCoeff S c
  let g : ℤ → ℝ := fun k ↦ ‖c' k‖ ^ 2
  set I₀ : ℝ := Real.besselSexticDiag 0 0 0
  have h0 : (0 : ℤ) ∈ S' := zero_mem_symmZeroSpec S
  have hneg : ∀ k ∈ S', -k ∈ S' := fun _ hk ↦ neg_mem_symmZeroSpec hk
  have hS' : (S' : Set ℤ) ⊆ lacunarySpec lam := symmZeroSpec_subset_lacunarySpec hlam hS
  have htrig : circleTrigPoly S' c' = circleTrigPoly S c := circleTrigPoly_symmZero S c
  have hdef6 : ∑ k ∈ S'.erase 0, ‖c' k‖ ^ 6 = ∑ k ∈ S.erase 0, ‖c k‖ ^ 6 :=
    sum_erase_zero_norm_pow_six_symmZero S c
  rw [← htrig, ← hdef6]
  have hI₀_eq : (∫ r in Set.Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) = I₀ := by
    dsimp [I₀]
    rw [Real.besselSexticDiag_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [Int.cast_zero]; ring
  rw [hI₀_eq]
  have hexp : ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (circleTrigPoly S' c') x‖ ^ 6 =
      (2 * π) ^ 7 * ∑ D ∈ S' + S' + S',
        ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u := by
    rw [integral_norm_pow_six_circleFourierExt_circleTrigPoly_eq_re_sum]
    simp_rw [tripleFiber_def, l6Term_apply, Real.besselSexticIntegral_def]
  have hsplitD : ∑ D ∈ S' + S' + S',
        ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u =
      (∑ D ∈ S', ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u) +
      (∑ D ∈ (S' + S' + S').filter (· ∉ S'),
        ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u) := by
    have hsubS : S' ⊆ S' + S' + S' := fun D hD ↦ by
      have h1 : D + 0 ∈ S' + S' := Finset.add_mem_add hD h0
      have h2 : D + 0 + 0 ∈ S' + S' + S' := Finset.add_mem_add h1 h0
      simpa using h2
    have hfilt : (S' + S' + S').filter (· ∈ S') = S' := by
      ext D; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hsubS h
    rw [← Finset.sum_filter_add_sum_filter_not (S' + S' + S') (· ∈ S'), hfilt]
  have htriv := sum_triv_l6Term_le hlam h0 hneg hS' c'
  have hexc := sum_exc_l6Term_le hlam hS' c'
  have hB1 : 21 * (∑ t ∈ tripleDistinctSet S', diagTerm c' t) ≤
      I₀ * ∑ t ∈ tripleDistinctSet S', g t.1 * g t.2.1 * g t.2.2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rcases mem_tripleDistinctSet.mp ht with ⟨ht1, ht2, ht3, h12, h13, h23⟩
    have h21 : (21 : ℝ) ≤ sexticF t.1 t.2.1 t.2.2 :=
      (lt_sexticF_of_distinct hF_nmk_lac (hS' ht1) (hS' ht2) (hS' ht3) h12 h13 h23).le
    have hbd := mul_besselSexticDiag_le_zero_of_le_sexticF h21
    have hnn : 0 ≤ g t.1 * g t.2.1 * g t.2.2 := by dsimp [g]; positivity
    simpa only [diagTerm_apply, g, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hbd hnn
  have hB2 : diagTerm c' (0, 0, 0) = I₀ * g 0 ^ 3 := by
    simp only [diagTerm_apply, g, I₀]; ring
  have hB3 : 15 * (∑ n ∈ S'.erase 0, diagTerm c' (n, 0, 0)) ≤
      I₀ * (3 * ∑ n ∈ S'.erase 0, g n * g 0 ^ 2) := by
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Finset.mem_erase.mp hn).1)
    have h5 : (5 : ℝ) ≤ sexticF n 0 0 := by
      rw [← sexticF_natAbs n 0 0]; simpa using hF_n00 n.natAbs hn0
    have hbd := mul_besselSexticDiag_le_zero_of_le_sexticF h5
    have hnn : 0 ≤ 3 * (g n * g 0 ^ 2) := by dsimp [g]; positivity
    have hm := mul_le_mul_of_nonneg_left hbd hnn
    rw [diagTerm_apply]
    dsimp only [g, I₀] at hm ⊢
    linear_combination hm
  have hB4 : (6741 / 283 : ℝ) * (∑ n ∈ S'.erase 0,
        ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0) ≤
      I₀ * (3 * ∑ n ∈ S'.erase 0, g n * g (-n) * g 0) := by
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Finset.mem_erase.mp hn).1)
    have h794 : (2247 / 283 : ℝ) ≤ sexticF n n 0 := by
      have h1 : (794 / 100 : ℝ) < sexticF n n 0 := by
        rw [← sexticF_natAbs n n 0]; simpa using hF_nn0_1 n.natAbs hn0
      linarith
    have hbd := mul_besselSexticDiag_le_zero_of_le_sexticF h794
    have hnn : 0 ≤ 3 * (g n * g (-n) * g 0) := by dsimp [g]; positivity
    have hm := mul_le_mul_of_nonneg_left hbd hnn
    dsimp only [g, I₀] at hm ⊢
    linear_combination hm
  have hB5 : (3447 / 283 : ℝ) * (∑ n ∈ S'.erase 0, diagTerm c' (n, n, 0)) +
        (∑ n ∈ S'.erase 0,
          3 * (if n.natAbs < 3 then (96 / 25 : ℝ) else 6) * diagTerm c' (n, n, 0)) ≤
      I₀ * (3 * ∑ n ∈ S'.erase 0, g n ^ 2 * g 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Finset.mem_erase.mp hn).1)
    have hnn : 0 ≤ 3 * (g n ^ 2 * g 0) := by dsimp [g]; positivity
    by_cases hlt3 : n.natAbs < 3
    · have h1 : (55893 / 7075 : ℝ) ≤ sexticF n n 0 := by
        have h' : (794 / 100 : ℝ) < sexticF n n 0 := by
          rw [← sexticF_natAbs n n 0]; simpa using hF_nn0_1 n.natAbs hn0
        linarith
      have hm := mul_le_mul_of_nonneg_left (mul_besselSexticDiag_le_zero_of_le_sexticF h1) hnn
      simp only [hlt3, ↓reduceIte, diagTerm_apply, g, I₀] at hm ⊢
      linear_combination hm
    · have hge3 : 3 ≤ n.natAbs := by omega
      have h1 : (2847 / 283 : ℝ) ≤ sexticF n n 0 := by
        have h' : (108 / 10 : ℝ) < sexticF n n 0 := by
          rw [← sexticF_natAbs n n 0]; simpa using hF_nn0_3 n.natAbs hge3
        linarith
      have hm := mul_le_mul_of_nonneg_left (mul_besselSexticDiag_le_zero_of_le_sexticF h1) hnn
      simp only [hlt3, ↓reduceIte, diagTerm_apply, g, I₀] at hm ⊢
      linear_combination hm
  have hB6 : 3 * (∑ n ∈ S'.erase 0, diagTerm c' (n, n, n)) +
        ((1 / 16 : ℝ) * I₀) * (∑ n ∈ S'.erase 0, ‖c' n‖ ^ 6) ≤
      I₀ * ∑ n ∈ S'.erase 0, g n ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Finset.mem_erase.mp hn).1)
    have h32 : (32 / 10 : ℝ) ≤ sexticF n n n := by
      rw [← sexticF_natAbs n n n]; exact (hF_nnn n.natAbs hn0).le
    have hbd := mul_besselSexticDiag_le_zero_of_le_sexticF h32
    have hnn : 0 ≤ (15 / 16 : ℝ) * ‖c' n‖ ^ 6 := by positivity
    have hm := mul_le_mul_of_nonneg_left hbd hnn
    have hg3 : g n ^ 3 = ‖c' n‖ ^ 6 := by dsimp [g]; ring
    rw [hg3, diagTerm_apply]
    dsimp only [I₀]
    linear_combination hm
  have hB7 : 9 * (∑ n ∈ S'.erase 0,
        ‖c' n‖ ^ 4 * ‖c' (-n)‖ ^ 2 * Real.besselSexticDiag n n n) ≤
      I₀ * (3 * ∑ n ∈ S'.erase 0, g n ^ 2 * g (-n)) := by
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Finset.mem_erase.mp hn).1)
    have h3 : (3 : ℝ) ≤ sexticF n n n := by
      have h' : (32 / 10 : ℝ) < sexticF n n n := by
        rw [← sexticF_natAbs n n n]; exact hF_nnn n.natAbs hn0
      linarith
    have hm := mul_le_mul_of_nonneg_left (mul_besselSexticDiag_le_zero_of_le_sexticF h3)
      (by dsimp [g]; positivity : 0 ≤ 3 * (g n ^ 2 * g (-n)))
    dsimp only [g, I₀] at hm ⊢
    linear_combination hm
  have hB8 : 27 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          ‖c' n₁‖ ^ 2 * ‖c' n₂‖ ^ 2 * ‖c' (-n₂)‖ ^ 2 * Real.besselSexticDiag n₁ n₂ n₂) ≤
      I₀ * (3 * ∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), g n₁ * g n₂ * g (-n₂)) := by
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n₁ hn₁ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n₂ hn₂ ↦ ?_
    rcases Finset.mem_erase.mp hn₁ with ⟨hn₁0, hn₁S⟩
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂e, hne_abs⟩
    rcases Finset.mem_erase.mp hn₂e with ⟨hn₂0, hn₂S⟩
    have h9 : (9 : ℝ) ≤ sexticF n₁ n₂ n₂ := by
      rw [sexticF_comm_left_right n₁ n₂ n₂, ← sexticF_natAbs n₂ n₂ n₁]
      have h132 := hF_nnm_lac n₂.natAbs n₁.natAbs
        (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn₂0))
        (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn₁0)) hne_abs
        (natAbs_mem_range_of_mem_lacunarySpec (hS' hn₂S))
        (natAbs_mem_range_of_mem_lacunarySpec (hS' hn₁S))
      linarith
    have hm := mul_le_mul_of_nonneg_left (mul_besselSexticDiag_le_zero_of_le_sexticF h9)
      (by dsimp [g]; positivity : 0 ≤ 3 * (g n₁ * g n₂ * g (-n₂)))
    dsimp only [g, I₀] at hm ⊢
    linear_combination hm
  have hB9 : 9 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), diagTerm c' (n₁, n₁, n₂)) +
      (∑ n₁ ∈ S'.erase 0, ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        3 * (if (n₁.natAbs = 1 ∧ n₂.natAbs = 4) ∨ (n₁.natAbs = 2 ∧ n₂.natAbs = 8)
          then (96 / 7 : ℝ) else 9) * diagTerm c' (n₁, n₁, n₂)) ≤
      I₀ * (3 * ∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), g n₁ ^ 2 * g n₂) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n₁ hn₁ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun n₂ hn₂ ↦ ?_
    rcases Finset.mem_erase.mp hn₁ with ⟨hn₁0, hn₁S⟩
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂e, hne_abs⟩
    rcases Finset.mem_erase.mp hn₂e with ⟨hn₂0, hn₂S⟩
    have hnn : 0 ≤ 3 * (g n₁ ^ 2 * g n₂) := by dsimp [g]; positivity
    by_cases hsp : (n₁.natAbs = 1 ∧ n₂.natAbs = 4) ∨ (n₁.natAbs = 2 ∧ n₂.natAbs = 8)
    · have h173 : (117 / 7 : ℝ) ≤ sexticF n₁ n₁ n₂ := by
        rw [← sexticF_natAbs n₁ n₁ n₂]
        rcases hsp with ⟨h1, h4⟩ | ⟨h2, h8⟩
        · rw [h1, h4]; linarith [hF_114]
        · rw [h2, h8]; linarith [hF_228]
      have hm := mul_le_mul_of_nonneg_left (mul_besselSexticDiag_le_zero_of_le_sexticF h173) hnn
      simp only [hsp, ↓reduceIte, diagTerm_apply, g, I₀] at hm ⊢
      linear_combination hm
    · have h12 : (12 : ℝ) ≤ sexticF n₁ n₁ n₂ := by
        rw [← sexticF_natAbs n₁ n₁ n₂]
        have h132 := hF_nnm_lac n₁.natAbs n₂.natAbs
          (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn₁0))
          (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn₂0)) hne_abs.symm
          (natAbs_mem_range_of_mem_lacunarySpec (hS' hn₁S))
          (natAbs_mem_range_of_mem_lacunarySpec (hS' hn₂S))
        linarith
      have hm := mul_le_mul_of_nonneg_left (mul_besselSexticDiag_le_zero_of_le_sexticF h12) hnn
      simp only [hsp, ↓reduceIte, diagTerm_apply, g, I₀] at hm ⊢
      linear_combination hm
  have hcube := sum_cube_eq_nine_buckets h0 hneg g
  have hsum_all :
      (∑ D ∈ S' + S' + S', ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u) +
        ((1 / 16 : ℝ) * I₀) * (∑ n ∈ S'.erase 0, ‖c' n‖ ^ 6) ≤
      I₀ * (∑ k ∈ S', g k) ^ 3 := by
    rw [hsplitD, hcube]
    linarith [htriv, hexc, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9]
  have hplanch : (∫ w : AddCircle (2 * π), ‖circleTrigPoly S' c' w‖ ^ 2) ^ 3 =
      (2 * π) ^ 3 * (∑ k ∈ S', g k) ^ 3 := by
    rw [integral_norm_sq_circleTrigPoly]; dsimp [g]; ring
  rw [hexp, hplanch]
  have h2pi7 : (0 : ℝ) ≤ (2 * π) ^ 7 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum_all h2pi7
  linarith [hscaled, show (2 * π) ^ 4 * I₀ * ((2 * π) ^ 3 * (∑ k ∈ S', g k) ^ 3) =
    (2 * π) ^ 7 * (I₀ * (∑ k ∈ S', g k) ^ 3) by ring,
    show (2 * π) ^ 7 * (∑ D ∈ S' + S' + S', ∑ t ∈ tripleFiber S' D,
        ∑ u ∈ tripleFiber S' D, l6Term c' t u +
        (1 / 16 * I₀) * ∑ n ∈ S'.erase 0, ‖c' n‖ ^ 6) =
      (2 * π) ^ 7 * (∑ D ∈ S' + S' + S', ∑ t ∈ tripleFiber S' D,
        ∑ u ∈ tripleFiber S' D, l6Term c' t u) +
      (2 * π) ^ 7 * (1 / 16 * I₀) * ∑ n ∈ S'.erase 0, ‖c' n‖ ^ 6 by ring]

end Papers.arxiv_2510_20934
