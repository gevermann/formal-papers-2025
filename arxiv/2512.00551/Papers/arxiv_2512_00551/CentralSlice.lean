module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "The Linear Slicing Method
   for Equal Sums of Like Powers: Modular and Geometric Constraints", arXiv:2512.00551
   (2025-12-06), https://arxiv.org/abs/2512.00551. Original paper copyright (c) 2025 Valery
   Asiryan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Central Slice Uniqueness and Quantitative Separation

Formalization (under standard Lean axioms) of Sections 2 and 3 of Valery Asiryan,
*The Linear Slicing Method for Equal Sums of Like Powers: Modular and Geometric Constraints*
(`arXiv:2512.00551`, `ak+bk=ck+dk.tex`, lines 145–276).

Given a slice sum $S \in \mathbb{R}$, we study symmetrized convex slice sums
$F(x) = \varphi(x) + \varphi(S - x)$ on the symmetrized domain $D = I \cap (S - I)$ and their
specialization to the power-sum slice $f_S(x) = x^k + (S - x)^k$ on $[0, S]$ for real $k > 1$.
Strict convexity forces strict monotonicity on each half of the slice and qualitative uniqueness up
to permutation $\{x_1, S - x_1\} = \{x_2, S - x_2\}$. On integer slices $a + b = c + d = S \ge 2$
with integer exponent $k \ge 2$, discrete strict convexity yields the quantitative separation
\[
  |a^k + b^k - c^k - d^k| \ge k(k - 1)\,\lfloor S / 2 \rfloor^{k - 2} \ge C_k\, S^{k - 2},
  \qquad C_k = k(k - 1)\,3^{2 - k}.
\]

## Main declarations

- **Symmetrized slice domains and convex sums**:
  - `Papers.arxiv_2512_00551.symmDomain`, `Papers.arxiv_2512_00551.symmDomain_def`,
    `Papers.arxiv_2512_00551.mem_symmDomain_iff`,
    `Papers.arxiv_2512_00551.symmDomain_eq_inter_image`,
    `Papers.arxiv_2512_00551.sub_mem_symmDomain_iff`,
    `Papers.arxiv_2512_00551.convex_symmDomain`,
    `Papers.arxiv_2512_00551.half_mem_symmDomain`,
    `Papers.arxiv_2512_00551.symmDomain_Ici_zero`.
  - `Papers.arxiv_2512_00551.symmConvexSum`, `Papers.arxiv_2512_00551.symmConvexSum_def`,
    `Papers.arxiv_2512_00551.symmConvexSum_apply`,
    `Papers.arxiv_2512_00551.symmConvexSum_sub_self`,
    `Papers.arxiv_2512_00551.symmConvexSum_half`.
  - `Papers.arxiv_2512_00551.strictConvexOn_symmConvexSum`,
    `Papers.arxiv_2512_00551.strictAntiOn_symmConvexSum`,
    `Papers.arxiv_2512_00551.strictMonoOn_symmConvexSum`,
    `Papers.arxiv_2512_00551.pair_eq_of_symmConvexSum_eq`,
    `Papers.arxiv_2512_00551.symmConvexSum_central_uniqueness`.
- **Power-sum central slices and qualitative uniqueness**:
  - `Papers.arxiv_2512_00551.powerSlice`, `Papers.arxiv_2512_00551.powerSlice_def`,
    `Papers.arxiv_2512_00551.powerSlice_apply`,
    `Papers.arxiv_2512_00551.powerSlice_eq_symmConvexSum`,
    `Papers.arxiv_2512_00551.powerSlice_sub_self`, `Papers.arxiv_2512_00551.powerSlice_zero`,
    `Papers.arxiv_2512_00551.powerSlice_self`, `Papers.arxiv_2512_00551.powerSlice_half`,
    `Papers.arxiv_2512_00551.powerSlice_natCast`,
    `Papers.arxiv_2512_00551.two_mul_half_rpow_le_powerSlice`,
    `Papers.arxiv_2512_00551.powerSlice_le_rpow`.
  - `Papers.arxiv_2512_00551.strictAntiOn_powerSlice`,
    `Papers.arxiv_2512_00551.strictMonoOn_powerSlice`,
    `Papers.arxiv_2512_00551.pair_eq_of_powerSlice_eq`,
    `Papers.arxiv_2512_00551.powerSlice_central_uniqueness`.
  - `Papers.arxiv_2512_00551.pair_eq_of_rpow_add_eq_of_add_eq`,
    `Papers.arxiv_2512_00551.pair_eq_of_nat_rpow_add_eq_of_add_eq`,
    `Papers.arxiv_2512_00551.pair_eq_of_pow_add_eq_of_add_eq`,
    `Papers.arxiv_2512_00551.pair_eq_of_two_rpow_add_eq`.
- **Discrete convexity and quantitative central separation**:
  - `Papers.arxiv_2512_00551.sub_lt_sub_of_strictConvexOn`,
    `Papers.arxiv_2512_00551.strictMonoOn_sub_arithProg_of_strictConvexOn`,
    `Papers.arxiv_2512_00551.strictMonoOn_nat_sub_arithProg_of_strictConvexOn`.
  - `Papers.arxiv_2512_00551.sepConst`, `Papers.arxiv_2512_00551.sepConst_def`,
    `Papers.arxiv_2512_00551.sepConst_two`, `Papers.arxiv_2512_00551.sepConst_three`,
    `Papers.arxiv_2512_00551.sepConst_pos`.
  - `Papers.arxiv_2512_00551.quantitative_central_separation_nat`,
    `Papers.arxiv_2512_00551.quantitative_central_separation`,
    `Papers.arxiv_2512_00551.quantitative_central_separation_sharp_two_two`,
    `Papers.arxiv_2512_00551.quantitative_central_separation_sharp_three_two`,
    `Papers.arxiv_2512_00551.quantitative_central_separation_sharp_three_three`.

## Source correspondence

- Section 3 (`\label{sec:general-convex}`, lines 260–276):
  `Papers.arxiv_2512_00551.symmDomain`, `Papers.arxiv_2512_00551.symmConvexSum`,
  `Papers.arxiv_2512_00551.strictConvexOn_symmConvexSum`,
  `Papers.arxiv_2512_00551.strictAntiOn_symmConvexSum`,
  `Papers.arxiv_2512_00551.strictMonoOn_symmConvexSum`,
  `Papers.arxiv_2512_00551.pair_eq_of_symmConvexSum_eq`,
  `Papers.arxiv_2512_00551.symmConvexSum_central_uniqueness`.
- Section 2.1 (`\label{sec:central}`, lines 150–181):
  `Papers.arxiv_2512_00551.powerSlice`, `Papers.arxiv_2512_00551.strictAntiOn_powerSlice`,
  `Papers.arxiv_2512_00551.strictMonoOn_powerSlice`,
  `Papers.arxiv_2512_00551.pair_eq_of_powerSlice_eq`,
  `Papers.arxiv_2512_00551.powerSlice_central_uniqueness`,
  `Papers.arxiv_2512_00551.pair_eq_of_rpow_add_eq_of_add_eq`,
  `Papers.arxiv_2512_00551.pair_eq_of_nat_rpow_add_eq_of_add_eq`,
  `Papers.arxiv_2512_00551.pair_eq_of_pow_add_eq_of_add_eq`,
  `Papers.arxiv_2512_00551.pair_eq_of_two_rpow_add_eq`.
- Section 2.2 (`\label{lem:discrete-convex}`, lines 183–258):
  `Papers.arxiv_2512_00551.sub_lt_sub_of_strictConvexOn`,
  `Papers.arxiv_2512_00551.strictMonoOn_sub_arithProg_of_strictConvexOn`,
  `Papers.arxiv_2512_00551.strictMonoOn_nat_sub_arithProg_of_strictConvexOn`,
  `Papers.arxiv_2512_00551.sepConst`,
  `Papers.arxiv_2512_00551.quantitative_central_separation_nat`,
  `Papers.arxiv_2512_00551.quantitative_central_separation`,
  `Papers.arxiv_2512_00551.quantitative_central_separation_sharp_two_two`,
  `Papers.arxiv_2512_00551.quantitative_central_separation_sharp_three_two`,
  `Papers.arxiv_2512_00551.quantitative_central_separation_sharp_three_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00551

/-! ### Symmetrized domains and strictly convex slice sums -/

/-- Given a domain `I ⊆ ℝ` and a slice sum `S ∈ ℝ`, the symmetrized slice domain
`{x ∈ ℝ | x ∈ I ∧ S - x ∈ I}`, i.e., `I ∩ (S - I)`. -/
def symmDomain (I : Set ℝ) (S : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ I ∧ S - x ∈ I}

/-- Explicit set-builder unfolding of `symmDomain`. -/
theorem symmDomain_def (I : Set ℝ) (S : ℝ) :
    symmDomain I S = {x : ℝ | x ∈ I ∧ S - x ∈ I} := by
  unfold symmDomain
  rfl

@[simp, grind =]
theorem mem_symmDomain_iff {I : Set ℝ} {S x : ℝ} :
    x ∈ symmDomain I S ↔ x ∈ I ∧ S - x ∈ I :=
  Iff.rfl

/-- Representation of `symmDomain I S` as the intersection `I ∩ (S - I)` where `S - I` is the
image of `I` under `x ↦ S - x`. -/
theorem symmDomain_eq_inter_image (I : Set ℝ) (S : ℝ) :
    symmDomain I S = I ∩ ((fun x ↦ S - x) '' I) := by
  ext x
  simp only [mem_symmDomain_iff, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hx, hSx⟩
    exact ⟨hx, S - x, hSx, by ring⟩
  · rintro ⟨hx, y, hy, rfl⟩
    refine ⟨hx, ?_⟩
    have h : S - (S - y) = y := by ring
    rwa [h]

/-- Reflection invariance of `symmDomain I S` under `x ↦ S - x`. -/
theorem sub_mem_symmDomain_iff {I : Set ℝ} {S x : ℝ} :
    S - x ∈ symmDomain I S ↔ x ∈ symmDomain I S := by
  simp only [mem_symmDomain_iff]
  have h : S - (S - x) = x := by ring
  rw [h, and_comm]

/-- If `I ⊆ ℝ` is convex, then the symmetrized slice domain `symmDomain I S` is convex for any
slice sum `S ∈ ℝ`. -/
theorem convex_symmDomain {I : Set ℝ} (hI : Convex ℝ I) (S : ℝ) :
    Convex ℝ (symmDomain I S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_symmDomain_iff] at hx hy ⊢
  refine ⟨hI hx.1 hy.1 ha hb hab, ?_⟩
  have hlin : S - (a • x + b • y) = a • (S - x) + b • (S - y) := by
    simp only [smul_eq_mul]
    calc
      S - (a * x + b * y) = (a + b) * S - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (S - x) + b * (S - y) := by ring
  rw [hlin]
  exact hI hx.2 hy.2 ha hb hab

/-- Whenever `symmDomain I S` is nonempty and `I` is convex, the slice midpoint `S / 2` belongs to
`symmDomain I S`. -/
theorem half_mem_symmDomain {I : Set ℝ} {S : ℝ} (hI : Convex ℝ I)
    (hne : (symmDomain I S).Nonempty) : S / 2 ∈ symmDomain I S := by
  rcases hne with ⟨x, hx⟩
  have hSx : S - x ∈ symmDomain I S := sub_mem_symmDomain_iff.2 hx
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (S - x) = S / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [← hmid]
  exact convex_symmDomain hI S hx hSx (by positivity) (by positivity) (by norm_num)

/-- The symmetrized domain of `[0, ∞)` at slice sum `S` is `[0, S]`. -/
@[simp]
theorem symmDomain_Ici_zero (S : ℝ) :
    symmDomain (Set.Ici 0) S = Set.Icc 0 S := by
  ext x
  simp [sub_nonneg]

/-- Given `φ : ℝ → ℝ` and a slice sum `S ∈ ℝ`, the symmetrized slice function
`x ↦ φ x + φ (S - x)`. -/
def symmConvexSum (φ : ℝ → ℝ) (S x : ℝ) : ℝ :=
  φ x + φ (S - x)

/-- Function-level unfolding of `symmConvexSum`. -/
theorem symmConvexSum_def (φ : ℝ → ℝ) (S : ℝ) :
    symmConvexSum φ S = fun x ↦ φ x + φ (S - x) := by
  unfold symmConvexSum
  rfl

@[simp, grind =]
theorem symmConvexSum_apply (φ : ℝ → ℝ) (S x : ℝ) :
    symmConvexSum φ S x = φ x + φ (S - x) := by
  unfold symmConvexSum
  rfl

/-- Symmetry of `symmConvexSum φ S` under reflection `x ↦ S - x` across `S / 2`. -/
theorem symmConvexSum_sub_self (φ : ℝ → ℝ) (S x : ℝ) :
    symmConvexSum φ S (S - x) = symmConvexSum φ S x := by
  simp only [symmConvexSum_apply]
  have h : S - (S - x) = x := by ring
  rw [h, add_comm]

/-- Evaluation of `symmConvexSum φ S` at the slice midpoint `S / 2`. -/
theorem symmConvexSum_half (φ : ℝ → ℝ) (S : ℝ) :
    symmConvexSum φ S (S / 2) = 2 * φ (S / 2) := by
  simp only [symmConvexSum_apply]
  have h : S - S / 2 = S / 2 := by ring
  rw [h]
  ring

/-- If `φ` is strictly convex on `I ⊆ ℝ`, then `x ↦ φ x + φ (S - x)` is strictly convex on
`symmDomain I S`. -/
theorem strictConvexOn_symmConvexSum {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) (S : ℝ) :
    StrictConvexOn ℝ (symmDomain I S) (symmConvexSum φ S) := by
  refine ⟨convex_symmDomain hφ.1 S, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  rw [mem_symmDomain_iff] at hx hy
  have hSxy : S - x ≠ S - y := by
    intro heq
    apply hxy
    linarith
  have hlin : S - (a * x + b * y) = a * (S - x) + b * (S - y) := by
    calc
      S - (a * x + b * y) = (a + b) * S - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (S - x) + b * (S - y) := by ring
  have h1 := hφ.2 hx.1 hy.1 hxy ha hb hab
  have h2 := hφ.2 hx.2 hy.2 hSxy ha hb hab
  simp only [symmConvexSum_apply, smul_eq_mul] at h1 h2 ⊢
  rw [hlin]
  linarith

/-- If `φ` is strictly convex on `I ⊆ ℝ`, then `symmConvexSum φ S` is strictly decreasing on
`symmDomain I S ∩ (-∞, S / 2]`. -/
theorem strictAntiOn_symmConvexSum {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) (S : ℝ) :
    StrictAntiOn (symmConvexSum φ S) (symmDomain I S ∩ Set.Iic (S / 2)) := by
  intro x hx y hy hxy
  rcases hx with ⟨hxD, hxle⟩
  rcases hy with ⟨_, hyle⟩
  rw [Set.mem_Iic] at hxle hyle
  rw [mem_symmDomain_iff] at hxD
  have hd : 0 < S - 2 * x := by linarith
  have hne : x ≠ S - x := by linarith
  let s : ℝ := (S - x - y) / (S - 2 * x)
  let t : ℝ := (y - x) / (S - 2 * x)
  have hs : 0 < s := div_pos (by linarith) hd
  have ht : 0 < t := div_pos (by linarith) hd
  have hst : s + t = 1 := by
    dsimp [s, t]
    rw [← add_div, div_eq_iff hd.ne']
    ring
  have hy_comb : s • x + t • (S - x) = y := by
    simp only [smul_eq_mul, s, t, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  have hSy_comb : t • x + s • (S - x) = S - y := by
    simp only [smul_eq_mul, s, t, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  have h1 := hφ.2 hxD.1 hxD.2 hne hs ht hst
  have h2 := hφ.2 hxD.1 hxD.2 hne ht hs (by linarith)
  rw [hy_comb] at h1
  rw [hSy_comb] at h2
  simp only [symmConvexSum_apply, smul_eq_mul] at h1 h2 ⊢
  have hsum : (s + t) * φ x + (t + s) * φ (S - x) = φ x + φ (S - x) := by
    rw [hst, add_comm t s, hst, one_mul, one_mul]
  linarith

/-- If `φ` is strictly convex on `I ⊆ ℝ`, then `symmConvexSum φ S` is strictly increasing on
`symmDomain I S ∩ [S / 2, ∞)`. -/
theorem strictMonoOn_symmConvexSum {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) (S : ℝ) :
    StrictMonoOn (symmConvexSum φ S) (symmDomain I S ∩ Set.Ici (S / 2)) := by
  intro x hx y hy hxy
  have hSx : S - x ∈ symmDomain I S ∩ Set.Iic (S / 2) := by
    refine ⟨sub_mem_symmDomain_iff.2 hx.1, ?_⟩
    have hx2 := hx.2
    rw [Set.mem_Ici] at hx2
    rw [Set.mem_Iic]
    linarith
  have hSy : S - y ∈ symmDomain I S ∩ Set.Iic (S / 2) := by
    refine ⟨sub_mem_symmDomain_iff.2 hy.1, ?_⟩
    have hy2 := hy.2
    rw [Set.mem_Ici] at hy2
    rw [Set.mem_Iic]
    linarith
  have hlt : S - y < S - x := by linarith
  have hanti := strictAntiOn_symmConvexSum hφ S hSy hSx hlt
  rwa [symmConvexSum_sub_self, symmConvexSum_sub_self] at hanti

private lemma min_sub_self_props {I : Set ℝ} {φ : ℝ → ℝ} {S x : ℝ}
    (hx : x ∈ symmDomain I S) :
    min x (S - x) ∈ symmDomain I S ∩ Set.Iic (S / 2) ∧
      symmConvexSum φ S (min x (S - x)) = symmConvexSum φ S x ∧
      ({min x (S - x), S - min x (S - x)} : Set ℝ) = {x, S - x} := by
  rcases le_total x (S - x) with hle | hle
  · rw [min_eq_left hle]
    exact ⟨⟨hx, by rw [Set.mem_Iic]; linarith⟩, rfl, rfl⟩
  · rw [min_eq_right hle]
    refine ⟨⟨sub_mem_symmDomain_iff.2 hx, by rw [Set.mem_Iic]; linarith⟩,
      symmConvexSum_sub_self φ S x, ?_⟩
    have h : S - (S - x) = x := by ring
    rw [h, Set.pair_comm]

/-- If `φ` is strictly convex on `I ⊆ ℝ`, equality of `symmConvexSum φ S` at two points
`x₁, x₂ ∈ symmDomain I S` forces `{x₁, S - x₁} = {x₂, S - x₂}`. -/
theorem pair_eq_of_symmConvexSum_eq {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) {S x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ symmDomain I S) (hx₂ : x₂ ∈ symmDomain I S)
    (heq : symmConvexSum φ S x₁ = symmConvexSum φ S x₂) :
    ({x₁, S - x₁} : Set ℝ) = {x₂, S - x₂} := by
  obtain ⟨hm₁, hv₁, hp₁⟩ := min_sub_self_props (φ := φ) hx₁
  obtain ⟨hm₂, hv₂, hp₂⟩ := min_sub_self_props (φ := φ) hx₂
  have hmin_eq : min x₁ (S - x₁) = min x₂ (S - x₂) :=
    (strictAntiOn_symmConvexSum hφ S).injOn hm₁ hm₂ (by rw [hv₁, hv₂, heq])
  rw [← hp₁, ← hp₂, hmin_eq]

/-- General central-slice monotonicity and uniqueness for a strictly convex function `φ` on a
convex domain `I ⊆ ℝ`: `F(x) = φ(x) + φ(S - x)` is strictly decreasing on
`symmDomain I S ∩ (-∞, S / 2]`, strictly increasing on `symmDomain I S ∩ [S / 2, ∞)`, and
`F(x₁) = F(x₂)` on `symmDomain I S` implies `{x₁, S - x₁} = {x₂, S - x₂}`. -/
theorem symmConvexSum_central_uniqueness {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) (S : ℝ) :
    StrictAntiOn (symmConvexSum φ S) (symmDomain I S ∩ Set.Iic (S / 2)) ∧
      StrictMonoOn (symmConvexSum φ S) (symmDomain I S ∩ Set.Ici (S / 2)) ∧
      ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ symmDomain I S → x₂ ∈ symmDomain I S →
        symmConvexSum φ S x₁ = symmConvexSum φ S x₂ →
        ({x₁, S - x₁} : Set ℝ) = {x₂, S - x₂} :=
  ⟨strictAntiOn_symmConvexSum hφ S, strictMonoOn_symmConvexSum hφ S,
    fun _ _ hx₁ hx₂ heq ↦ pair_eq_of_symmConvexSum_eq hφ hx₁ hx₂ heq⟩

/-! ### Qualitative uniqueness on the power-sum central slice -/

/-- For real exponent `k` and slice sum `S`, the power-sum slice function
`f_S(x) = x ^ k + (S - x) ^ k`. -/
noncomputable def powerSlice (k S x : ℝ) : ℝ :=
  x ^ k + (S - x) ^ k

/-- Function-level unfolding of `powerSlice`. -/
theorem powerSlice_def (k S : ℝ) :
    powerSlice k S = fun x ↦ x ^ k + (S - x) ^ k := by
  unfold powerSlice
  rfl

@[simp, grind =]
theorem powerSlice_apply (k S x : ℝ) :
    powerSlice k S x = x ^ k + (S - x) ^ k := by
  unfold powerSlice
  rfl

/-- Identification of `powerSlice k S` with `symmConvexSum (fun x ↦ x ^ k) S`. -/
theorem powerSlice_eq_symmConvexSum (k S : ℝ) :
    powerSlice k S = symmConvexSum (fun x : ℝ ↦ x ^ k) S := by
  unfold powerSlice symmConvexSum
  rfl

/-- Symmetry of `powerSlice k S` under reflection `x ↦ S - x`. -/
theorem powerSlice_sub_self (k S x : ℝ) :
    powerSlice k S (S - x) = powerSlice k S x :=
  symmConvexSum_sub_self (fun x : ℝ ↦ x ^ k) S x

/-- Evaluation of `powerSlice k S` at `x = 0` for `k > 0`. -/
theorem powerSlice_zero {k : ℝ} (hk : 0 < k) (S : ℝ) :
    powerSlice k S 0 = S ^ k := by
  simp [Real.zero_rpow hk.ne']

/-- Evaluation of `powerSlice k S` at `x = S` for `k > 0`. -/
theorem powerSlice_self {k : ℝ} (hk : 0 < k) (S : ℝ) :
    powerSlice k S S = S ^ k := by
  simp [Real.zero_rpow hk.ne']

/-- Evaluation of `powerSlice k S` at the midpoint `S / 2`. -/
theorem powerSlice_half (k S : ℝ) :
    powerSlice k S (S / 2) = 2 * (S / 2) ^ k :=
  symmConvexSum_half (fun x : ℝ ↦ x ^ k) S

/-- Compatibility of `powerSlice` at a natural-number exponent `k : ℕ` with algebraic powers. -/
theorem powerSlice_natCast (k : ℕ) (S x : ℝ) :
    powerSlice (k : ℝ) S x = x ^ k + (S - x) ^ k := by
  simp [Real.rpow_natCast]

/-- For real `k > 1` and `S ≥ 0`, `powerSlice k S` is strictly decreasing on `[0, S / 2]`. -/
theorem strictAntiOn_powerSlice {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    StrictAntiOn (powerSlice k S) (Set.Icc 0 (S / 2)) := by
  have hdom : Set.Icc 0 (S / 2) = symmDomain (Set.Ici 0) S ∩ Set.Iic (S / 2) := by
    rw [symmDomain_Ici_zero]
    ext x
    simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun ⟨h0, h2⟩ ↦ ⟨⟨h0, h2.trans (half_le_self hS)⟩, h2⟩,
      fun ⟨⟨h0, _⟩, h2⟩ ↦ ⟨h0, h2⟩⟩
  rw [powerSlice_eq_symmConvexSum, hdom]
  exact strictAntiOn_symmConvexSum (strictConvexOn_rpow hk) S

/-- For real `k > 1` and `S ≥ 0`, `powerSlice k S` is strictly increasing on `[S / 2, S]`. -/
theorem strictMonoOn_powerSlice {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    StrictMonoOn (powerSlice k S) (Set.Icc (S / 2) S) := by
  have hdom : Set.Icc (S / 2) S = symmDomain (Set.Ici 0) S ∩ Set.Ici (S / 2) := by
    rw [symmDomain_Ici_zero]
    ext x
    simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici]
    exact ⟨fun ⟨h2, h1⟩ ↦ ⟨⟨(div_nonneg hS zero_le_two).trans h2, h1⟩, h2⟩,
      fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩⟩
  rw [powerSlice_eq_symmConvexSum, hdom]
  exact strictMonoOn_symmConvexSum (strictConvexOn_rpow hk) S

/-- On `[0, S]` with real `k > 1`, `powerSlice k S` attains its minimum `2 * (S / 2) ^ k` at
`S / 2`. -/
theorem two_mul_half_rpow_le_powerSlice {k S x : ℝ} (hk : 1 < k) (hx : x ∈ Set.Icc 0 S) :
    2 * (S / 2) ^ k ≤ powerSlice k S x := by
  have hS : 0 ≤ S := hx.1.trans hx.2
  rw [← powerSlice_half]
  rcases le_total x (S / 2) with hle | hle
  · exact (strictAntiOn_powerSlice hk hS).antitoneOn
      ⟨hx.1, hle⟩ ⟨by positivity, le_rfl⟩ hle
  · exact (strictMonoOn_powerSlice hk hS).monotoneOn
      ⟨le_rfl, by linarith⟩ ⟨hle, hx.2⟩ hle

/-- On `[0, S]` with real `k > 1`, `powerSlice k S` is bounded above by its endpoint value
`S ^ k`. -/
theorem powerSlice_le_rpow {k S x : ℝ} (hk : 1 < k) (hx : x ∈ Set.Icc 0 S) :
    powerSlice k S x ≤ S ^ k := by
  have hS : 0 ≤ S := hx.1.trans hx.2
  have hk0 : 0 < k := zero_lt_one.trans hk
  rcases le_total x (S / 2) with hle | hle
  · rw [← powerSlice_zero hk0 S]
    exact (strictAntiOn_powerSlice hk hS).antitoneOn
      ⟨le_rfl, by positivity⟩ ⟨hx.1, hle⟩ hx.1
  · rw [← powerSlice_self hk0 S]
    exact (strictMonoOn_powerSlice hk hS).monotoneOn
      ⟨hle, hx.2⟩ ⟨by linarith, le_rfl⟩ hx.2

/-- For real `k > 1`, if `x₁, x₂ ∈ [0, S]` satisfy `powerSlice k S x₁ = powerSlice k S x₂`, then
`{x₁, S - x₁} = {x₂, S - x₂}`. -/
theorem pair_eq_of_powerSlice_eq {k S x₁ x₂ : ℝ} (hk : 1 < k)
    (hx₁ : x₁ ∈ Set.Icc 0 S) (hx₂ : x₂ ∈ Set.Icc 0 S)
    (heq : powerSlice k S x₁ = powerSlice k S x₂) :
    ({x₁, S - x₁} : Set ℝ) = {x₂, S - x₂} := by
  rw [← symmDomain_Ici_zero] at hx₁ hx₂
  rw [powerSlice_eq_symmConvexSum] at heq
  exact pair_eq_of_symmConvexSum_eq (strictConvexOn_rpow hk) hx₁ hx₂ heq

/-- Central-slice monotonicity and qualitative uniqueness for `powerSlice k S` when `k > 1` and
`S ≥ 0`: `powerSlice k S` is strictly decreasing on `[0, S / 2]`, strictly increasing on
`[S / 2, S]`, and equal values on `[0, S]` force `{x₁, S - x₁} = {x₂, S - x₂}`. -/
theorem powerSlice_central_uniqueness {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    StrictAntiOn (powerSlice k S) (Set.Icc 0 (S / 2)) ∧
      StrictMonoOn (powerSlice k S) (Set.Icc (S / 2) S) ∧
      ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Set.Icc 0 S → x₂ ∈ Set.Icc 0 S →
        powerSlice k S x₁ = powerSlice k S x₂ →
        ({x₁, S - x₁} : Set ℝ) = {x₂, S - x₂} :=
  ⟨strictAntiOn_powerSlice hk hS, strictMonoOn_powerSlice hk hS,
    fun _ _ hx₁ hx₂ heq ↦ pair_eq_of_powerSlice_eq hk hx₁ hx₂ heq⟩

/-- For real `k > 1` and non-negative reals `a, b, c, d ≥ 0`, if `a ^ k + b ^ k = c ^ k + d ^ k`
and `a + b = c + d`, then `{a, b} = {c, d}`. -/
theorem pair_eq_of_rpow_add_eq_of_add_eq {k a b c d : ℝ} (hk : 1 < k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hsum : a + b = c + d) :
    ({a, b} : Set ℝ) = {c, d} := by
  have hb_eq : a + b - a = b := by ring
  have hd_eq : a + b - c = d := by linarith
  have hslice : powerSlice k (a + b) a = powerSlice k (a + b) c := by
    simp only [powerSlice_apply, hb_eq, hd_eq, hpow]
  have hpair := pair_eq_of_powerSlice_eq hk ⟨ha, by linarith⟩ ⟨hc, by linarith⟩ hslice
  rwa [hb_eq, hd_eq] at hpair

/-- For real exponent `k > 1` and non-negative integers `a, b, c, d : ℕ`, if
`a ^ k + b ^ k = c ^ k + d ^ k` (over `ℝ`) and `a + b = c + d`, then `{a, b} = {c, d}`. -/
theorem pair_eq_of_nat_rpow_add_eq_of_add_eq {k : ℝ} (hk : 1 < k) {a b c d : ℕ}
    (hpow : (a : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k)
    (hsum : a + b = c + d) :
    ({a, b} : Set ℕ) = {c, d} := by
  have hsum_real : (a : ℝ) + (b : ℝ) = (c : ℝ) + (d : ℝ) := by exact_mod_cast hsum
  have hpair := pair_eq_of_rpow_add_eq_of_add_eq hk (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    (Nat.cast_nonneg c) (Nat.cast_nonneg d) hpow hsum_real
  rw [Set.pair_eq_pair_iff] at hpair ⊢
  exact_mod_cast hpair

/-- For integer exponent `k > 1` and non-negative integers `a, b, c, d : ℕ`, if
`a ^ k + b ^ k = c ^ k + d ^ k` and `a + b = c + d`, then `{a, b} = {c, d}`. -/
theorem pair_eq_of_pow_add_eq_of_add_eq {k a b c d : ℕ} (hk : 1 < k)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hsum : a + b = c + d) :
    ({a, b} : Set ℕ) = {c, d} := by
  have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow_real : (a : ℝ) ^ (k : ℝ) + (b : ℝ) ^ (k : ℝ) =
      (c : ℝ) ^ (k : ℝ) + (d : ℝ) ^ (k : ℝ) := by
    simp only [Real.rpow_natCast]
    exact_mod_cast hpow
  exact pair_eq_of_nat_rpow_add_eq_of_add_eq hk_real hpow_real hsum

/-- For real exponents `0 < m < k` and non-negative reals `a, b, c, d ≥ 0`, if
`a ^ m + b ^ m = c ^ m + d ^ m` and `a ^ k + b ^ k = c ^ k + d ^ k`, then `{a, b} = {c, d}`. -/
theorem pair_eq_of_two_rpow_add_eq {m k a b c d : ℝ} (hm : 0 < m) (hmk : m < k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm_eq : a ^ m + b ^ m = c ^ m + d ^ m)
    (hk_eq : a ^ k + b ^ k = c ^ k + d ^ k) :
    ({a, b} : Set ℝ) = {c, d} := by
  have hp : 1 < k / m := (one_lt_div hm).2 hmk
  have hmul : ∀ {x : ℝ}, 0 ≤ x → (x ^ m) ^ (k / m) = x ^ k := by
    intro x hx
    rw [← Real.rpow_mul hx, mul_div_cancel₀ k hm.ne']
  have hpow_div : (a ^ m) ^ (k / m) + (b ^ m) ^ (k / m) =
      (c ^ m) ^ (k / m) + (d ^ m) ^ (k / m) := by
    rw [hmul ha, hmul hb, hmul hc, hmul hd, hk_eq]
  have hpair := pair_eq_of_rpow_add_eq_of_add_eq hp
    (Real.rpow_nonneg ha m) (Real.rpow_nonneg hb m)
    (Real.rpow_nonneg hc m) (Real.rpow_nonneg hd m) hpow_div hm_eq
  have hinj : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ m = y ^ m → x = y := by
    intro x y hx hy heq
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ = x ^ (m * m⁻¹) := by rw [mul_inv_cancel₀ hm.ne']
      _ = (x ^ m) ^ m⁻¹ := Real.rpow_mul hx m m⁻¹
      _ = (y ^ m) ^ m⁻¹ := by rw [heq]
      _ = y ^ (m * m⁻¹) := (Real.rpow_mul hy m m⁻¹).symm
      _ = y ^ (1 : ℝ) := by rw [mul_inv_cancel₀ hm.ne']
      _ = y := Real.rpow_one y
  rw [Set.pair_eq_pair_iff] at hpair ⊢
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hinj ha hc h1, hinj hb hd h2⟩
  · exact Or.inr ⟨hinj ha hd h1, hinj hb hc h2⟩

/-! ### Discrete strict convexity and quantitative central separation -/

/-- Three-point discrete convexity inequality: if `φ` is strictly convex on `I ⊆ ℝ`, `h ≠ 0`, and
`x - h, x + h ∈ I`, then `φ x - φ (x - h) < φ (x + h) - φ x`. -/
theorem sub_lt_sub_of_strictConvexOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) {x h : ℝ} (hh : h ≠ 0)
    (hx_sub : x - h ∈ I) (hx_add : x + h ∈ I) :
    φ x - φ (x - h) < φ (x + h) - φ x := by
  have hne : x - h ≠ x + h := by
    intro heq
    apply hh
    linarith
  have hmid : (1 / 2 : ℝ) • (x - h) + (1 / 2 : ℝ) • (x + h) = x := by
    simp only [smul_eq_mul]
    ring
  have hconv := hφ.2 hx_sub hx_add hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  linarith

private lemma mem_of_arithProg_endpoints {I : Set ℝ} (hI : Convex ℝ I) {x₀ h : ℝ}
    {a b k : ℤ} (ha : x₀ + (a : ℝ) * h ∈ I) (hb : x₀ + (b : ℝ) * h ∈ I)
    (hak : a ≤ k) (hkb : k ≤ b) :
    x₀ + (k : ℝ) * h ∈ I := by
  rcases eq_or_lt_of_le (hak.trans hkb) with rfl | hab
  · obtain rfl : a = k := le_antisymm hak hkb
    exact ha
  · have hd : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
      have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
    have hak' : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
    have hkb' : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
    let u : ℝ := ((b : ℝ) - (k : ℝ)) / ((b : ℝ) - (a : ℝ))
    let v : ℝ := ((k : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
    have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
    have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
    have huv : u + v = 1 := by
      dsimp [u, v]
      rw [← add_div, div_eq_iff hd.ne']
      ring
    have hcomb : u • (x₀ + (a : ℝ) * h) + v • (x₀ + (b : ℝ) * h) = x₀ + (k : ℝ) * h := by
      simp only [smul_eq_mul, u, v, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
      ring
    rw [← hcomb]
    exact hI ha hb hu hv huv

/-- Discrete strict convexity along an integer arithmetic progression `x_n = x₀ + n h` (`h ≠ 0`):
if `φ` is strictly convex on `I ⊆ ℝ` and `x_n, x_{n+1} ∈ I` for every `n ∈ J`, then the forward
differences `n ↦ φ(x_{n+1}) - φ(x_n)` are strictly increasing on `J`. -/
theorem strictMonoOn_sub_arithProg_of_strictConvexOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) {x₀ h : ℝ} (hh : h ≠ 0) {J : Set ℤ}
    (hJ : ∀ n ∈ J, x₀ + (n : ℝ) * h ∈ I ∧ x₀ + ((n + 1 : ℤ) : ℝ) * h ∈ I) :
    StrictMonoOn (fun n : ℤ ↦ φ (x₀ + ((n + 1 : ℤ) : ℝ) * h) - φ (x₀ + (n : ℝ) * h)) J := by
  intro m hm n hn hmn
  have hpt : ∀ k : ℤ, m ≤ k → k ≤ n + 1 → x₀ + (k : ℝ) * h ∈ I := fun k hmk hkn ↦
    mem_of_arithProg_endpoints hφ.1 (hJ m hm).1 (hJ n hn).2 hmk hkn
  obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.add_one_le_iff.2 hmn)
  have hstep : ∀ t : ℕ, m + 1 + (t : ℤ) ≤ n →
      φ (x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h) - φ (x₀ + ((m + (t : ℤ) : ℤ) : ℝ) * h) <
        φ (x₀ + ((m + (t : ℤ) + 2 : ℤ) : ℝ) * h) - φ (x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h) := by
    intro t ht
    have hmid_sub : x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h - h =
        x₀ + ((m + (t : ℤ) : ℤ) : ℝ) * h := by push_cast; ring
    have hmid_add : x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h + h =
        x₀ + ((m + (t : ℤ) + 2 : ℤ) : ℝ) * h := by push_cast; ring
    have h_in_sub : x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h - h ∈ I := by
      rw [hmid_sub]
      exact hpt (m + (t : ℤ)) (by omega) (by omega)
    have h_in_add : x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h + h ∈ I := by
      rw [hmid_add]
      exact hpt (m + (t : ℤ) + 2) (by omega) (by omega)
    have hlt := sub_lt_sub_of_strictConvexOn hφ hh h_in_sub h_in_add
    rwa [hmid_sub, hmid_add] at hlt
  have hind : ∀ t : ℕ, m + 1 + (t : ℤ) ≤ n →
      φ (x₀ + ((m + 1 : ℤ) : ℝ) * h) - φ (x₀ + (m : ℝ) * h) <
        φ (x₀ + ((m + (t : ℤ) + 2 : ℤ) : ℝ) * h) - φ (x₀ + ((m + (t : ℤ) + 1 : ℤ) : ℝ) * h) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simpa using hstep 0 ht
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans (by simpa [add_assoc] using hstep (t + 1) ht)
  have hfinal := hind d (by omega)
  have h1 : m + (d : ℤ) + 1 = n := by omega
  have h2 : m + (d : ℤ) + 2 = n + 1 := by omega
  rwa [h1, h2] at hfinal

/-- Natural-indexed specialization of discrete strict convexity on `{0, 1, …, N - 1}`: if `φ` is
strictly convex on `I ⊆ ℝ`, `h ≠ 0`, and the endpoints `x₀` and `x₀ + N h` lie in `I`, then
`n ↦ φ(x₀ + (n + 1) h) - φ(x₀ + n h)` is strictly increasing on `Set.Iio N`. -/
theorem strictMonoOn_nat_sub_arithProg_of_strictConvexOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ I φ) {x₀ h : ℝ} (hh : h ≠ 0) {N : ℕ}
    (hx₀ : x₀ ∈ I) (hxN : x₀ + (N : ℝ) * h ∈ I) :
    StrictMonoOn (fun n : ℕ ↦ φ (x₀ + ((n + 1 : ℕ) : ℝ) * h) - φ (x₀ + (n : ℝ) * h))
      (Set.Iio N) := by
  have h0 : x₀ + ((0 : ℤ) : ℝ) * h ∈ I := by simpa using hx₀
  have hN : x₀ + ((N : ℤ) : ℝ) * h ∈ I := by simpa using hxN
  have hZ := strictMonoOn_sub_arithProg_of_strictConvexOn hφ (x₀ := x₀) hh
    (J := (Nat.cast : ℕ → ℤ) '' Set.Iio N) ?_
  · intro a ha b hb hab
    have haZ : (a : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' Set.Iio N := ⟨a, ha, rfl⟩
    have hbZ : (b : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' Set.Iio N := ⟨b, hb, rfl⟩
    have habZ : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
    have hlt := hZ haZ hbZ habZ
    push_cast at hlt ⊢
    exact hlt
  · rintro _ ⟨n, hn, rfl⟩
    rw [Set.mem_Iio] at hn
    exact ⟨mem_of_arithProg_endpoints hφ.1 h0 hN (by omega) (by omega),
      mem_of_arithProg_endpoints hφ.1 h0 hN (by omega) (by omega)⟩

/-- Quantitative separation constant `C_k = k (k - 1) 3 ^ (2 - k)` on the central slice
for integer exponents `k ≥ 2`. -/
noncomputable def sepConst (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) * (3 : ℝ) ^ (2 - (k : ℤ))

/-- Explicit formula for `sepConst`. -/
theorem sepConst_def (k : ℕ) :
    sepConst k = (k : ℝ) * ((k : ℝ) - 1) * (3 : ℝ) ^ (2 - (k : ℤ)) := by
  unfold sepConst
  rfl

@[simp]
theorem sepConst_two : sepConst 2 = 2 := by
  rw [sepConst_def]
  norm_num

@[simp]
theorem sepConst_three : sepConst 3 = 2 := by
  rw [sepConst_def]
  norm_num

/-- Positivity of the quantitative separation constant `sepConst k` for all `k ≥ 2`. -/
theorem sepConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < sepConst k := by
  rw [sepConst_def]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact mul_pos (mul_pos (by linarith) (by linarith)) (zpow_pos (by norm_num) _)

private lemma pow_second_diff_lower_bound (m r : ℕ) :
    2 * (m + 1) ^ (r + 1) ≤ (m + 2) ^ (r + 1) + m ^ (r + 1) ∧
      m ^ (r + 1) + 2 * (r + 1) * (m + 1) ^ r ≤ (m + 2) ^ (r + 1) ∧
      2 * (m + 1) ^ (r + 2) + (r + 2) * (r + 1) * (m + 1) ^ r ≤
        (m + 2) ^ (r + 2) + m ^ (r + 2) := by
  induction r with
  | zero =>
    refine ⟨by ring_nf; omega, by ring_nf; omega, ?_⟩
    ring_nf
    omega
  | succ r ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have hp0 : 2 * (m + 1) ^ (r + 2) ≤ (m + 2) ^ (r + 2) + m ^ (r + 2) := by
      have hnonneg : 0 ≤ (r + 2) * (r + 1) * (m + 1) ^ r := Nat.zero_le _
      omega
    have hp1 : m ^ (r + 2) + 2 * (r + 2) * (m + 1) ^ (r + 1) ≤ (m + 2) ^ (r + 2) := by
      have hmul1 : (m + 1) * (m ^ (r + 1) + 2 * (r + 1) * (m + 1) ^ r) ≤
          (m + 1) * (m + 2) ^ (r + 1) := Nat.mul_le_mul_left (m + 1) ih1
      have hid1 : (m + 1) * (m ^ (r + 1) + 2 * (r + 1) * (m + 1) ^ r) =
          m ^ (r + 2) + m ^ (r + 1) + 2 * (r + 1) * (m + 1) ^ (r + 1) := by ring
      have hid2 : (m + 1) * (m + 2) ^ (r + 1) + (m + 2) ^ (r + 1) = (m + 2) ^ (r + 2) := by ring
      have hlin : (m ^ (r + 2) + m ^ (r + 1) + 2 * (r + 1) * (m + 1) ^ (r + 1)) +
          2 * (m + 1) ^ (r + 1) ≤ (m + 1) * (m + 2) ^ (r + 1) +
          ((m + 2) ^ (r + 1) + m ^ (r + 1)) := by
        rw [← hid1]
        exact Nat.add_le_add hmul1 ih0
      have hid3 : 2 * (r + 1) * (m + 1) ^ (r + 1) + 2 * (m + 1) ^ (r + 1) =
          2 * (r + 2) * (m + 1) ^ (r + 1) := by ring
      linarith
    have hp2 : 2 * (m + 1) ^ (r + 3) + (r + 3) * (r + 2) * (m + 1) ^ (r + 1) ≤
        (m + 2) ^ (r + 3) + m ^ (r + 3) := by
      have hmul2 : (m + 1) * (2 * (m + 1) ^ (r + 2) + (r + 2) * (r + 1) * (m + 1) ^ r) ≤
          (m + 1) * ((m + 2) ^ (r + 2) + m ^ (r + 2)) := Nat.mul_le_mul_left (m + 1) ih2
      have hidL : (m + 1) * (2 * (m + 1) ^ (r + 2) + (r + 2) * (r + 1) * (m + 1) ^ r) +
          (m ^ (r + 2) + 2 * (r + 2) * (m + 1) ^ (r + 1)) =
          2 * (m + 1) ^ (r + 3) + (r + 3) * (r + 2) * (m + 1) ^ (r + 1) + m ^ (r + 2) := by
        ring
      have hidR : (m + 1) * ((m + 2) ^ (r + 2) + m ^ (r + 2)) + (m + 2) ^ (r + 2) =
          (m + 2) ^ (r + 3) + m ^ (r + 3) + m ^ (r + 2) := by ring
      have hsum := Nat.add_le_add hmul2 hp1
      rw [hidL, hidR] at hsum
      omega
    exact ⟨hp0, hp1, hp2⟩

private lemma central_last_step_bound {k S : ℕ} (hk : 2 ≤ k) (hS : 2 ≤ S) :
    (S / 2) ^ k + (S - S / 2) ^ k + k * (k - 1) * (S / 2) ^ (k - 2) ≤
      (S / 2 - 1) ^ k + (S - (S / 2 - 1)) ^ k := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  have hn1 : 1 ≤ S / 2 := Nat.div_pos hS (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, S / 2 = m + 1 := ⟨S / 2 - 1, (Nat.sub_add_cancel hn1).symm⟩
  have hmod : S % 2 = 0 ∨ S % 2 = 1 := Nat.mod_two_eq_zero_or_one S
  have hdiv : 2 * (S / 2) + S % 2 = S := Nat.div_add_mod S 2
  simp only [Nat.add_sub_cancel]
  rcases hmod with h0 | h1
  · have hsub1 : S - S / 2 = m + 1 := by omega
    have hsub2 : S / 2 - 1 = m := by omega
    have hsub3 : S - (S / 2 - 1) = m + 2 := by omega
    rw [hsub3, hsub1, hsub2, hm, show r + 2 - 1 = r + 1 by omega]
    have hb := (pow_second_diff_lower_bound m r).2.2
    linarith
  · have hsub1 : S - S / 2 = m + 2 := by omega
    have hsub2 : S / 2 - 1 = m := by omega
    have hsub3 : S - (S / 2 - 1) = m + 3 := by omega
    rw [hsub3, hsub1, hsub2, hm, show r + 2 - 1 = r + 1 by omega]
    have hb1 := (pow_second_diff_lower_bound m r).2.2
    have hb2 := (pow_second_diff_lower_bound (m + 1) r).2.2
    simp only [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl] at hb2
    have hnonneg : 0 ≤ (r + 2) * (r + 1) * (m + 2) ^ r := Nat.zero_le _
    linarith

private lemma min_pair_rep {a b S : ℕ} (hab : a + b = S) (k : ℕ) :
    min a b ≤ S / 2 ∧
      ({a, b} : Set ℕ) = {min a b, S - min a b} ∧
      a ^ k + b ^ k = (min a b) ^ k + (S - min a b) ^ k := by
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle]
    have hsub : S - a = b := by omega
    exact ⟨by omega, by rw [hsub], by rw [hsub]⟩
  · rw [min_eq_right hle]
    have hsub : S - b = a := by omega
    exact ⟨by omega, by rw [hsub, Set.pair_comm], by rw [hsub, add_comm]⟩

private lemma slice_ordered_separation {k S x y : ℕ} (hk : 2 ≤ k) (hS : 2 ≤ S)
    (hxy : x < y) (hy : y ≤ S / 2) :
    y ^ k + (S - y) ^ k + k * (k - 1) * (S / 2) ^ (k - 2) ≤
      x ^ k + (S - x) ^ k := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by
    have hk' : 1 < k := by omega
    exact_mod_cast hk'
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hconv : StrictConvexOn ℝ (Set.Icc 0 (S : ℝ)) (powerSlice (k : ℝ) (S : ℝ)) := by
    rw [← symmDomain_Ici_zero, powerSlice_eq_symmConvexSum]
    exact strictConvexOn_symmConvexSum (strictConvexOn_rpow hk1) (S : ℝ)
  have hmono := strictMonoOn_nat_sub_arithProg_of_strictConvexOn hconv (x₀ := 0) (h := 1)
    one_ne_zero (N := S / 2) ⟨le_rfl, hS0⟩ ⟨by positivity, by
      have hle : S / 2 ≤ S := Nat.div_le_self S 2
      have hle' : ((S / 2 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hle
      linarith⟩
  have hanti := strictAntiOn_powerSlice hk1 hS0
  have hn1 : 1 ≤ S / 2 := Nat.div_pos hS (by norm_num)
  have hy1 : 1 ≤ y := by omega
  have hxy_pred : x ≤ y - 1 := by omega
  have hx_mem : (x : ℝ) ∈ Set.Icc 0 ((S : ℝ) / 2) := ⟨Nat.cast_nonneg x, by
    have hx2 : 2 * x ≤ S := by omega
    have hx2' : (2 : ℝ) * (x : ℝ) ≤ (S : ℝ) := by exact_mod_cast hx2
    linarith⟩
  have hyp_mem : ((y - 1 : ℕ) : ℝ) ∈ Set.Icc 0 ((S : ℝ) / 2) := ⟨Nat.cast_nonneg _, by
    have hy2 : 2 * (y - 1) ≤ S := by omega
    have hy2' : (2 : ℝ) * ((y - 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hy2
    linarith⟩
  have hstep1 : powerSlice (k : ℝ) (S : ℝ) ((y - 1 : ℕ) : ℝ) ≤
      powerSlice (k : ℝ) (S : ℝ) (x : ℝ) :=
    hanti.antitoneOn hx_mem hyp_mem (by exact_mod_cast hxy_pred)
  have hstep2 : powerSlice (k : ℝ) (S : ℝ) ((S / 2 - 1 : ℕ) : ℝ) -
      powerSlice (k : ℝ) (S : ℝ) ((S / 2 : ℕ) : ℝ) ≤
      powerSlice (k : ℝ) (S : ℝ) ((y - 1 : ℕ) : ℝ) -
      powerSlice (k : ℝ) (S : ℝ) (y : ℝ) := by
    have hdiff := hmono.monotoneOn (a := y - 1) (b := S / 2 - 1)
      (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) (by omega)
    simp only [zero_add, mul_one, Nat.sub_add_cancel hy1, Nat.sub_add_cancel hn1] at hdiff
    linarith
  have hreal_gap : powerSlice (k : ℝ) (S : ℝ) ((S / 2 - 1 : ℕ) : ℝ) -
      powerSlice (k : ℝ) (S : ℝ) ((S / 2 : ℕ) : ℝ) ≤
      powerSlice (k : ℝ) (S : ℝ) (x : ℝ) - powerSlice (k : ℝ) (S : ℝ) (y : ℝ) := by
    linarith
  have heval : ∀ {t : ℕ}, t ≤ S →
      powerSlice (k : ℝ) (S : ℝ) (t : ℝ) = ((t ^ k + (S - t) ^ k : ℕ) : ℝ) := by
    intro t ht
    rw [powerSlice_natCast, ← Nat.cast_sub ht]
    push_cast
    rfl
  rw [heval (by omega), heval (by omega), heval (by omega), heval (by omega)] at hreal_gap
  have hnat_ineq : ((S / 2 : ℕ) ^ k + (S - S / 2) ^ k : ℕ) +
      (x ^ k + (S - x) ^ k) ≥
      (y ^ k + (S - y) ^ k) + ((S / 2 - 1) ^ k + (S - (S / 2 - 1)) ^ k) := by
    have hr : (((y ^ k + (S - y) ^ k) + ((S / 2 - 1) ^ k + (S - (S / 2 - 1)) ^ k) : ℕ) : ℝ) ≤
        ((((S / 2 : ℕ) ^ k + (S - S / 2) ^ k) + (x ^ k + (S - x) ^ k) : ℕ) : ℝ) := by
      push_cast at hreal_gap ⊢
      linarith
    exact_mod_cast hr
  have hlast := central_last_step_bound hk hS
  omega

/-- Exact integer quantitative separation on the central slice: for integer `k ≥ 2` and
non-negative integers `a, b, c, d` with `a + b = c + d = S ≥ 2` and `{a, b} ≠ {c, d}`,
`|a ^ k + b ^ k - c ^ k - d ^ k| ≥ k (k - 1) ⌊S / 2⌋ ^ (k - 2)`. -/
theorem quantitative_central_separation_nat {k a b c d S : ℕ} (hk : 2 ≤ k) (hS : 2 ≤ S)
    (hab : a + b = S) (hcd : c + d = S) (hne : ({a, b} : Set ℕ) ≠ {c, d}) :
    k * (k - 1) * (S / 2) ^ (k - 2) ≤ Int.natAbs ((a ^ k + b ^ k : ℤ) - c ^ k - d ^ k) := by
  obtain ⟨hxa, hpa, hvala⟩ := min_pair_rep hab k
  obtain ⟨hxc, hpc, hvalc⟩ := min_pair_rep hcd k
  have hmin_ne : min a b ≠ min c d := by
    intro heq
    apply hne
    rw [hpa, hpc, heq]
  have hexpr : ((a ^ k + b ^ k : ℤ) - c ^ k - d ^ k) =
      ((a ^ k + b ^ k : ℕ) : ℤ) - ((c ^ k + d ^ k : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hexpr, hvala, hvalc]
  rcases lt_or_gt_of_ne hmin_ne with hlt | hgt
  · have hsep := slice_ordered_separation hk hS hlt hxc
    omega
  · have hsep := slice_ordered_separation hk hS hgt hxa
    omega

/-- Quantitative separation chain on the central slice over `ℝ`: for integer `k ≥ 2` and
non-negative integers `a, b, c, d` with `a + b = c + d = S ≥ 2` and `{a, b} ≠ {c, d}`,
`sepConst k * S ^ (k - 2) ≤ k (k - 1) ⌊S / 2⌋ ^ (k - 2) ≤ |a ^ k + b ^ k - c ^ k - d ^ k|`. -/
theorem quantitative_central_separation {k a b c d S : ℕ} (hk : 2 ≤ k) (hS : 2 ≤ S)
    (hab : a + b = S) (hcd : c + d = S) (hne : ({a, b} : Set ℕ) ≠ {c, d}) :
    sepConst k * (S : ℝ) ^ (k - 2) ≤
        (k : ℝ) * ((k : ℝ) - 1) * ((S / 2 : ℕ) : ℝ) ^ (k - 2) ∧
      (k : ℝ) * ((k : ℝ) - 1) * ((S / 2 : ℕ) : ℝ) ^ (k - 2) ≤
        |(a : ℝ) ^ k + (b : ℝ) ^ k - (c : ℝ) ^ k - (d : ℝ) ^ k| := by
  constructor
  · have hdiv_nat : S ≤ 3 * (S / 2) := by omega
    have hdiv_real : (S : ℝ) / 3 ≤ ((S / 2 : ℕ) : ℝ) := by
      have hcast : (S : ℝ) ≤ 3 * ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
      linarith
    have hpow : ((S : ℝ) / 3) ^ (k - 2) ≤ ((S / 2 : ℕ) : ℝ) ^ (k - 2) :=
      pow_le_pow_left₀ (by positivity) hdiv_real (k - 2)
    have hzpow : (3 : ℝ) ^ (2 - (k : ℤ)) * (S : ℝ) ^ (k - 2) = ((S : ℝ) / 3) ^ (k - 2) := by
      have hexp : (2 : ℤ) - (k : ℤ) = -(((k - 2 : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_neg, zpow_natCast, div_pow, div_eq_inv_mul]
    have hk_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact mul_nonneg (by linarith) (by linarith)
    calc
      sepConst k * (S : ℝ) ^ (k - 2)
          = (k : ℝ) * ((k : ℝ) - 1) * ((3 : ℝ) ^ (2 - (k : ℤ)) * (S : ℝ) ^ (k - 2)) := by
            rw [sepConst_def, mul_assoc]
      _ = (k : ℝ) * ((k : ℝ) - 1) * ((S : ℝ) / 3) ^ (k - 2) := by rw [hzpow]
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) * ((S / 2 : ℕ) : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_left hpow hk_nonneg
  · have hnat := quantitative_central_separation_nat hk hS hab hcd hne
    have hcast : ((k * (k - 1) * (S / 2) ^ (k - 2) : ℕ) : ℝ) ≤
        ((Int.natAbs ((a ^ k + b ^ k : ℤ) - c ^ k - d ^ k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hk1 : 1 ≤ k := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_pow,
      Nat.cast_natAbs, Int.cast_abs] at hcast
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast] using hcast

/-- Sharpness and non-vacuity of quantitative central separation at `(k, S) = (2, 2)` with
unordered pairs `{0, 2}` and `{1, 1}`: both inequalities in `quantitative_central_separation` hold
with equality at common value `2`. -/
theorem quantitative_central_separation_sharp_two_two :
    ({(0 : ℕ), 2} : Set ℕ) ≠ {1, 1} ∧
      sepConst 2 * (2 : ℝ) ^ (2 - 2) = 2 ∧
      2 * (2 - 1) * (2 / 2) ^ (2 - 2) = 2 ∧
      Int.natAbs (((0 : ℕ) ^ 2 + 2 ^ 2 : ℤ) - 1 ^ 2 - 1 ^ 2) = 2 := by
  refine ⟨?_, by simp, by norm_num, by decide⟩
  intro heq
  have hmem : (0 : ℕ) ∈ ({1, 1} : Set ℕ) := heq ▸ Set.mem_insert 0 {2}
  simp at hmem

/-- Sharpness and non-vacuity at `(k, S) = (3, 2)` with unordered pairs `{0, 2}` and `{1, 1}`: the
integer floor bound `k (k - 1) ⌊S / 2⌋ ^ (k - 2) = 6` is attained with equality. -/
theorem quantitative_central_separation_sharp_three_two :
    ({(0 : ℕ), 2} : Set ℕ) ≠ {1, 1} ∧
      sepConst 3 * (2 : ℝ) ^ (3 - 2) = 4 ∧
      3 * (3 - 1) * (2 / 2) ^ (3 - 2) = 6 ∧
      Int.natAbs (((0 : ℕ) ^ 3 + 2 ^ 3 : ℤ) - 1 ^ 3 - 1 ^ 3) = 6 := by
  refine ⟨?_, by simp; norm_num, by norm_num, by decide⟩
  intro heq
  have hmem : (0 : ℕ) ∈ ({1, 1} : Set ℕ) := heq ▸ Set.mem_insert 0 {2}
  simp at hmem

/-- Sharpness and non-vacuity at `(k, S) = (3, 3)` with unordered pairs `{0, 3}` and `{1, 2}`: the
first inequality `sepConst 3 * 3 ^ 1 = 3 * (3 - 1) * ⌊3 / 2⌋ ^ 1 = 6` holds with equality while
`|0 ^ 3 + 3 ^ 3 - 1 ^ 3 - 2 ^ 3| = 18`. -/
theorem quantitative_central_separation_sharp_three_three :
    ({(0 : ℕ), 3} : Set ℕ) ≠ {1, 2} ∧
      sepConst 3 * (3 : ℝ) ^ (3 - 2) =
        (3 : ℝ) * ((3 : ℝ) - 1) * ((3 / 2 : ℕ) : ℝ) ^ (3 - 2) ∧
      (3 : ℝ) * ((3 : ℝ) - 1) * ((3 / 2 : ℕ) : ℝ) ^ (3 - 2) = 6 ∧
      Int.natAbs (((0 : ℕ) ^ 3 + 3 ^ 3 : ℤ) - 1 ^ 3 - 2 ^ 3) = 18 := by
  refine ⟨?_, by simp; norm_num, by norm_num, by decide⟩
  intro heq
  have hmem : (0 : ℕ) ∈ ({1, 2} : Set ℕ) := heq ▸ Set.mem_insert 0 {3}
  simp at hmem

end Papers.arxiv_2512_00551
end
