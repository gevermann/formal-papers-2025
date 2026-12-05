module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2512_06937.EuclideanSubring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Round

/-!
# Classification and Structural Properties of Discrete Euclidean Subrings of $\mathbb{C}$

This module proves the complete five-ring classification of discrete Euclidean subrings
$\Gamma \le \mathbb{C}$ spanning $\mathbb{C}$ over $\mathbb{R}$, together with their structural
consequences: covering radius bound $r_0(\Gamma) < 1$, conjugation invariance, integrality of
squared norms, norm lower bounds and unit characterization, lattice finiteness in balls, nearest
lattice points, and density of the quotient subfield $K \subseteq \mathbb{C}$.

## Main declarations

* `Papers.arxiv_2512_06937.isDiscreteEuclideanSubring_iff`: complete classification proving that
  a subring $\Gamma \le \mathbb{C}$ satisfies `IsDiscreteEuclideanSubring Γ` if and only if
  $\Gamma$ is one of `gaussianIntSubring`, `zSqrtTwoISubring`, `eisensteinIntSubring`,
  `zHalfOneAddSqrtSevenISubring`, or `zHalfOneAddSqrtElevenISubring`.
* `Papers.arxiv_2512_06937.coveringRadius_lt_one`: every discrete Euclidean subring $\Gamma$ has
  covering radius $r_0(\Gamma) < 1$.
* `Papers.arxiv_2512_06937.exists_mem_norm_sub_lt_one`,
  `Papers.arxiv_2512_06937.exists_mem_pos_norm_sub_lt_of_not_mem`: approximation of arbitrary
  $z \in \mathbb{C}$ within distance $1$, and of $z \notin K$ within $0 < \|z - a\| < r$ for
  $r > r_0(\Gamma)$.
* `Papers.arxiv_2512_06937.ofReal_mem_iff_exists_int`: $\Gamma \cap \mathbb{R} = \mathbb{Z}$.
* `Papers.arxiv_2512_06937.star_mem`,
  `Papers.arxiv_2512_06937.star_mem_quotientSubfield`: closure of $\Gamma$ and $K$ under complex
  conjugation.
* `Papers.arxiv_2512_06937.exists_nat_normSq`,
  `Papers.arxiv_2512_06937.one_le_norm_of_ne_zero`,
  `Papers.arxiv_2512_06937.norm_gt_one_cases`,
  `Papers.arxiv_2512_06937.isUnit_iff_norm_eq_one`: squared norms in $\mathbb{N}$, unit norm
  lower bound for nonzero elements, norm trichotomy above $1$, and unit characterization
  $\|a\| = 1$.
* `Papers.arxiv_2512_06937.finite_setOf_norm_sub_le`,
  `Papers.arxiv_2512_06937.finite_invScale_inter_closedBall`,
  `Papers.arxiv_2512_06937.exists_mem_norm_sub_eq_infDist`,
  `Papers.arxiv_2512_06937.dense_quotientSubfield`: finiteness of $\Gamma$ and $k^{-1}\Gamma$ in
  closed balls, existence of nearest lattice points, and density of $K$ in $\mathbb{C}$.

## Source correspondence

* `Section:Prelim` (opening paragraphs): complete five-ring classification of discrete Euclidean
  subrings $\Gamma \le \mathbb{C}$ spanning $\mathbb{C}$, covering radius $r_0(\Gamma) < 1$,
  existence of approximation sequences for $z \in \mathbb{C} \setminus K$, and nearest-point
  selection in $\Gamma$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex

/-! ### 1. Classification helpers and five-ring classification -/

private lemma exists_im_ne_zero_of_span_eq_top {Γ : Subring ℂ}
    (hspan : Submodule.span ℝ (Γ : Set ℂ) = ⊤) :
    ∃ ω : ℂ, ω ∈ Γ ∧ ω.im ≠ 0 := by
  by_contra! h
  have hle : Submodule.span ℝ (Γ : Set ℂ) ≤ LinearMap.ker imLm :=
    Submodule.span_le.mpr fun z hz ↦ h z hz
  have hI : Complex.I ∈ Submodule.span ℝ (Γ : Set ℂ) := by simp [hspan]
  have hI0 : Complex.I.im = 0 := hle hI
  simp at hI0

private lemma exists_pos_ball_trivial_of_discrete (Γ : Subring ℂ) [DiscreteTopology Γ] :
    ∃ ε > 0, ∀ z ∈ Γ, ‖z‖ < ε → z = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({(0 : Γ)} : Set Γ)) 0 rfl
  refine ⟨ε, hε, fun z hz hnorm ↦ ?_⟩
  have heq : (⟨z, hz⟩ : Γ) = 0 :=
    hball (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hnorm)
  simpa using congrArg Subtype.val heq

private lemma isClosed_of_discrete (Γ : Subring ℂ) [DiscreteTopology Γ] :
    IsClosed (Γ : Set ℂ) := by
  obtain ⟨ε, hε, h0⟩ := exists_pos_ball_trivial_of_discrete Γ
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨γ, hγ, hdist⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
  by_cases hne : z = γ
  · exact hne ▸ hγ
  · exfalso
    obtain ⟨γ', hγ', hdist'⟩ := Metric.mem_closure_iff.mp hz
      (min (ε / 2) (dist z γ)) (lt_min (half_pos hε) (dist_pos.mpr hne))
    have hdiff : ‖γ' - γ‖ < ε := by
      calc ‖γ' - γ‖ = dist γ' γ := (dist_eq_norm γ' γ).symm
        _ ≤ dist γ' z + dist z γ := dist_triangle γ' z γ
        _ = dist z γ' + dist z γ := by rw [dist_comm γ' z]
        _ < ε / 2 + ε / 2 := add_lt_add (hdist'.trans_le (min_le_left _ _)) hdist
        _ = ε := add_halves ε
    have heq : γ' = γ := sub_eq_zero.mp (h0 _ (Γ.sub_mem hγ' hγ) hdiff)
    subst heq
    exact (hdist'.trans_le (min_le_right _ _)).ne rfl

private lemma finite_setOf_norm_sub_le_of_discrete (Γ : Subring ℂ) [DiscreteTopology Γ]
    (z : ℂ) (R : ℝ) :
    {a : Γ | ‖z - (a : ℂ)‖ ≤ R}.Finite := by
  have hcomp : IsCompact ((Subtype.val : Γ → ℂ) ⁻¹' Metric.closedBall z R) :=
    (isClosed_of_discrete Γ).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall z R)
  have heq : {a : Γ | ‖z - (a : ℂ)‖ ≤ R} = (Subtype.val : Γ → ℂ) ⁻¹' Metric.closedBall z R := by
    ext a; simp [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  rw [heq]
  exact hcomp.finite_of_discrete

private lemma ofReal_mem_exists_int_of_discrete (Γ : Subring ℂ) [DiscreteTopology Γ]
    {x : ℝ} (hx : (x : ℂ) ∈ Γ) :
    ∃ m : ℤ, x = m := by
  obtain ⟨ε, hε, h0⟩ := exists_pos_ball_trivial_of_discrete Γ
  let m : ℤ := ⌊x⌋
  let r : ℝ := x - m
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le x)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hrmem : (r : ℂ) ∈ Γ := by
    have heq : (r : ℂ) = (x : ℂ) - (m : ℂ) := by simp [r]
    rw [heq]; exact Γ.sub_mem hx (intCast_mem Γ m)
  by_cases hrz : r = 0
  · exact ⟨m, sub_eq_zero.mp hrz⟩
  · exfalso
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr1
    have hpow_norm : ‖(r : ℂ) ^ k‖ < ε := by
      simpa [norm_pow, Complex.norm_real, abs_of_pos hrpos] using hk
    have hrk : r ^ k = 0 := by exact_mod_cast h0 _ (Γ.pow_mem hrmem k) hpow_norm
    exact (pow_pos hrpos k).ne' hrk

private lemma exists_min_pos_im_basis {Γ : Subring ℂ} [DiscreteTopology Γ]
    (hspan : Submodule.span ℝ (Γ : Set ℂ) = ⊤) :
    ∃ τ : ℂ, τ ∈ Γ ∧ 0 < τ.im ∧ τ.re ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ α ∈ Γ, ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * τ) ∧
      Γ = Subring.closure {τ} := by
  obtain ⟨w, hw, hwim⟩ := exists_im_ne_zero_of_span_eq_top hspan
  let w₁ : ℂ := if 0 < w.im then w else -w
  have hw₁_mem : w₁ ∈ Γ := by dsimp [w₁]; split_ifs <;> [exact hw; exact Γ.neg_mem hw]
  have hw₁_im : 0 < w₁.im := by
    dsimp [w₁]; split_ifs with h
    · exact h
    · exact neg_im w ▸ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hwim)
  let w₂ : ℂ := w₁ - (⌊w₁.re⌋ : ℂ)
  have hw₂_mem : w₂ ∈ Γ := Γ.sub_mem hw₁_mem (intCast_mem Γ _)
  have hw₂_im : 0 < w₂.im := by simpa [w₂] using hw₁_im
  have hw₂_re : w₂.re ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le w₁.re), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one w₁.re)⟩
  let S : Set Γ := {a : Γ | 0 < (a : ℂ).im ∧ (a : ℂ).im ≤ w₂.im ∧ (a : ℂ).re ∈ Set.Ico (0 : ℝ) 1}
  have hS_ne : S.Nonempty := ⟨⟨w₂, hw₂_mem⟩, hw₂_im, le_rfl, hw₂_re⟩
  have hS_fin : S.Finite := by
    refine (finite_setOf_norm_sub_le_of_discrete Γ 0 (1 + w₂.im)).subset fun a ha ↦ ?_
    rcases ha with ⟨haim, hale, hare0, hare1⟩
    simp only [Set.mem_ofPred_eq, zero_sub, norm_neg]
    calc ‖(a : ℂ)‖ ≤ |(a : ℂ).re| + |(a : ℂ).im| := norm_le_abs_re_add_abs_im (a : ℂ)
      _ = (a : ℂ).re + (a : ℂ).im := by rw [abs_of_nonneg hare0, abs_of_pos haim]
      _ ≤ 1 + w₂.im := by linarith
  classical
  obtain ⟨τg, hτS, hτmin⟩ :=
    Finset.exists_min_image hS_fin.toFinset (fun a : Γ ↦ (a : ℂ).im)
      (hS_fin.toFinset_nonempty.mpr hS_ne)
  rcases hS_fin.mem_toFinset.mp hτS with ⟨hτ_im, hτ_le, hτ_re⟩
  have hmin_all : ∀ z ∈ Γ, 0 < z.im → (τg : ℂ).im ≤ z.im := by
    intro z hz hzim
    by_cases hle : z.im ≤ w₂.im
    · let z' : ℂ := z - (⌊z.re⌋ : ℂ)
      have hz'_mem : z' ∈ Γ := Γ.sub_mem hz (intCast_mem Γ _)
      have hz'S : (⟨z', hz'_mem⟩ : Γ) ∈ hS_fin.toFinset := by
        rw [hS_fin.mem_toFinset]
        exact ⟨by simpa [z'] using hzim, by simpa [z'] using hle,
          sub_nonneg.mpr (Int.floor_le z.re), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one z.re)⟩
      simpa [z'] using hτmin ⟨z', hz'_mem⟩ hz'S
    · linarith
  have hdecomp : ∀ α ∈ Γ, ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * (τg : ℂ) := by
    intro α hα
    let n : ℤ := ⌊α.im / (τg : ℂ).im⌋
    let β : ℂ := α - (n : ℂ) * (τg : ℂ)
    have hβ_mem : β ∈ Γ := Γ.sub_mem hα (Γ.mul_mem (intCast_mem Γ n) τg.2)
    have hβ_im_eq : β.im = (τg : ℂ).im * (α.im / (τg : ℂ).im - n) := by
      simp [β]; field_simp [hτ_im.ne']
    have hβ_im_nonneg : 0 ≤ β.im :=
      hβ_im_eq ▸ mul_nonneg hτ_im.le (sub_nonneg.mpr (Int.floor_le _))
    have hβ_im_lt : β.im < (τg : ℂ).im := by
      rw [hβ_im_eq]
      nlinarith [sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (α.im / (τg : ℂ).im))]
    have hβ_im_zero : β.im = 0 := by
      by_contra hne
      exact (hmin_all β hβ_mem (lt_of_le_of_ne hβ_im_nonneg (Ne.symm hne))).not_gt hβ_im_lt
    have hβ_real : (β.re : ℂ) = β := Complex.ext rfl (by simp [hβ_im_zero])
    obtain ⟨m, hm⟩ := ofReal_mem_exists_int_of_discrete Γ (hβ_real ▸ hβ_mem)
    refine ⟨m, n, ?_⟩
    have hβ_eq : β = (m : ℂ) := by rw [← hβ_real, hm]; push_cast; rfl
    linear_combination hβ_eq
  refine ⟨(τg : ℂ), τg.2, hτ_im, hτ_re, hdecomp, le_antisymm ?_ ?_⟩
  · intro α hα
    obtain ⟨m, n, rfl⟩ := hdecomp α hα
    exact Subring.add_mem _ (intCast_mem _ m)
      (Subring.mul_mem _ (intCast_mem _ n) (Subring.subset_closure rfl))
  · exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr τg.2)

private lemma odd_sq_ge_one (t : ℤ) (ht : t % 2 ≠ 0) : (1 : ℤ) ≤ t ^ 2 := by
  have hne : t ≠ 0 := by omega
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith

private lemma half_generator_eq {τ : ℂ} {d : ℝ} (hτ_re : τ.re = 1 / 2) (hτ_im : 0 < τ.im)
    (hsq : (2 * τ.im) ^ 2 = d) :
    τ = (1 + (Real.sqrt d : ℂ) * Complex.I) / 2 := by
  have hy : 2 * τ.im = Real.sqrt d := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * τ.im), hsq]
  apply Complex.ext
  · simp [hτ_re, add_div]
  · simp [add_div]; linarith

/-- Complete classification of discrete Euclidean subrings of $\mathbb{C}$ spanning $\mathbb{C}$:
a subring $\Gamma \le \mathbb{C}$ satisfies `IsDiscreteEuclideanSubring Γ` if and only if $\Gamma$
is one of $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{2}\,i]$, $\mathbb{Z}[\frac{1}{2}(1 + \sqrt{3}\,i)]$,
$\mathbb{Z}[\frac{1}{2}(1 + \sqrt{7}\,i)]$, or $\mathbb{Z}[\frac{1}{2}(1 + \sqrt{11}\,i)]$. -/
theorem isDiscreteEuclideanSubring_iff (Γ : Subring ℂ) :
    IsDiscreteEuclideanSubring Γ ↔
      Γ = gaussianIntSubring ∨ Γ = zSqrtTwoISubring ∨ Γ = eisensteinIntSubring ∨
        Γ = zHalfOneAddSqrtSevenISubring ∨ Γ = zHalfOneAddSqrtElevenISubring := by
  constructor
  · intro hΓ
    obtain ⟨τ, hτ, hτ_im, ⟨hτ_re0, hτ_re1⟩, hdecomp, hΓ_eq⟩ :=
      exists_min_pos_im_basis hΓ.span_eq_top
    obtain ⟨a, b, hτ_sq⟩ := hdecomp (τ ^ 2) (Γ.pow_mem hτ 2)
    have hb_eq : 2 * τ.re = b := by
      have him := congrArg im hτ_sq
      simp only [sq, mul_im, add_im, intCast_im, zero_add, intCast_re] at him
      nlinarith
    have hb0 : (0 : ℤ) ≤ b := by exact_mod_cast (show (0 : ℝ) ≤ b by linarith)
    have hb2 : b < 2 := by exact_mod_cast (show (b : ℝ) < 2 by linarith)
    have hb_cases : b = 0 ∨ b = 1 := by omega
    have hre_sq : τ.re ^ 2 - τ.im ^ 2 = a + b * τ.re := by
      have hre := congrArg re hτ_sq
      simp only [sq, mul_re, add_re, intCast_re, intCast_im, zero_mul, sub_zero] at hre
      linarith
    have htwo_mem : (2 : ℂ) ∈ quotientSubfield Γ := by simp
    rcases hb_cases with rfl | rfl
    · have hτ_re : τ.re = 0 := by simpa using hb_eq
      let d : ℤ := -a
      have hy_sq : τ.im ^ 2 = d := by dsimp [d]; push_cast; nlinarith [hre_sq, hτ_re]
      have hd_pos : (1 : ℤ) ≤ d := by
        have : (0 : ℤ) < d := by exact_mod_cast (show (0 : ℝ) < d by nlinarith [hτ_im])
        omega
      have hz_mem : (1 + τ) / 2 ∈ quotientSubfield Γ :=
        (quotientSubfield Γ).div_mem
          ((quotientSubfield Γ).add_mem (quotientSubfield Γ).one_mem
            (subring_le_quotientSubfield Γ hτ)) htwo_mem
      obtain ⟨γ, hγ⟩ := hΓ.exists_norm_sub_lt_one ((1 + τ) / 2) hz_mem
      obtain ⟨m, n, hγ_eq⟩ := hdecomp (γ : ℂ) γ.2
      have hnsq_lt : Complex.normSq ((1 + τ) / 2 - (γ : ℂ)) < 1 := by
        rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg ((1 + τ) / 2 - (γ : ℂ))]
      have hnsq_val : 4 * Complex.normSq ((1 + τ) / 2 - (γ : ℂ)) =
          (((1 - 2 * m) ^ 2 + (1 - 2 * n) ^ 2 * d : ℤ) : ℝ) := by
        have hre_diff : ((1 + τ) / 2 - (γ : ℂ)).re = (1 - 2 * (m : ℝ)) / 2 := by
          simp [hγ_eq, hτ_re, add_div]; ring
        have him_diff : ((1 + τ) / 2 - (γ : ℂ)).im = (1 - 2 * (n : ℝ)) / 2 * τ.im := by
          simp [hγ_eq, hτ_re, add_div]; ring
        rw [normSq_apply, hre_diff, him_diff]; push_cast
        calc 4 * ((1 - 2 * (m : ℝ)) / 2 * ((1 - 2 * m) / 2) +
              (1 - 2 * (n : ℝ)) / 2 * τ.im * ((1 - 2 * n) / 2 * τ.im))
            = (1 - 2 * (m : ℝ)) ^ 2 + (1 - 2 * (n : ℝ)) ^ 2 * τ.im ^ 2 := by ring
          _ = (1 - 2 * (m : ℝ)) ^ 2 + (1 - 2 * (n : ℝ)) ^ 2 * d := by rw [hy_sq]
      have hineq_int : (1 - 2 * m) ^ 2 + (1 - 2 * n) ^ 2 * d < 4 := by
        exact_mod_cast (show (((1 - 2 * m) ^ 2 + (1 - 2 * n) ^ 2 * d : ℤ) : ℝ) < 4 by linarith)
      have hm_odd : (1 : ℤ) ≤ (1 - 2 * m) ^ 2 := odd_sq_ge_one _ (by omega)
      have hn_odd : (1 : ℤ) ≤ (1 - 2 * n) ^ 2 := odd_sq_ge_one _ (by omega)
      have hd_cases : d = 1 ∨ d = 2 := by
        have : d < 3 := by nlinarith
        omega
      rcases hd_cases with hd1 | hd2
      · left
        have hy : τ.im = 1 := by
          have : τ.im ^ 2 = 1 := by simpa [hd1] using hy_sq
          nlinarith [hτ_im]
        have hτ_eq : τ = Complex.I := Complex.ext (by simp [hτ_re]) (by simp [hy])
        rw [hΓ_eq, hτ_eq, gaussianIntSubring_def]
      · right; left
        have hy : τ.im = Real.sqrt 2 := by rw [← Real.sqrt_sq hτ_im.le, hy_sq, hd2]; norm_num
        have hτ_eq : τ = (Real.sqrt 2 : ℂ) * Complex.I :=
          Complex.ext (by simp [hτ_re]) (by simp [hy])
        rw [hΓ_eq, hτ_eq, zSqrtTwoISubring_def]
    · have hτ_re : τ.re = 1 / 2 := by simp only [Int.cast_one] at hb_eq; linarith
      let k : ℤ := -a
      have hy_sq : 4 * τ.im ^ 2 = 4 * (k : ℝ) - 1 := by
        dsimp [k]; push_cast; nlinarith [hre_sq, hτ_re]
      have hk_pos : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < 4 * k - 1 := by
          exact_mod_cast (show (0 : ℝ) < 4 * (k : ℝ) - 1 by nlinarith [hτ_im])
        omega
      have hz_mem : τ / 2 ∈ quotientSubfield Γ :=
        (quotientSubfield Γ).div_mem (subring_le_quotientSubfield Γ hτ) htwo_mem
      obtain ⟨γ, hγ⟩ := hΓ.exists_norm_sub_lt_one (τ / 2) hz_mem
      obtain ⟨m, n, hγ_eq⟩ := hdecomp (γ : ℂ) γ.2
      have hnsq_lt : Complex.normSq (τ / 2 - (γ : ℂ)) < 1 := by
        rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (τ / 2 - (γ : ℂ))]
      have hnsq_val : 16 * Complex.normSq (τ / 2 - (γ : ℂ)) =
          (((1 - 2 * n - 4 * m) ^ 2 + (1 - 2 * n) ^ 2 * (4 * k - 1) : ℤ) : ℝ) := by
        have hre_diff : (τ / 2 - (γ : ℂ)).re = (1 - 2 * (n : ℝ) - 4 * (m : ℝ)) / 4 := by
          simp [hγ_eq, hτ_re]; ring
        have him_diff : (τ / 2 - (γ : ℂ)).im = (1 - 2 * (n : ℝ)) / 2 * τ.im := by
          simp [hγ_eq, hτ_re]; ring
        rw [normSq_apply, hre_diff, him_diff]; push_cast
        calc 16 * ((1 - 2 * (n : ℝ) - 4 * m) / 4 * ((1 - 2 * n - 4 * m) / 4) +
              (1 - 2 * (n : ℝ)) / 2 * τ.im * ((1 - 2 * n) / 2 * τ.im))
            = (1 - 2 * (n : ℝ) - 4 * m) ^ 2 + (1 - 2 * (n : ℝ)) ^ 2 * (4 * τ.im ^ 2) := by ring
          _ = (1 - 2 * (n : ℝ) - 4 * m) ^ 2 +
              (1 - 2 * (n : ℝ)) ^ 2 * (4 * (k : ℝ) - 1) := by rw [hy_sq]
      have hineq_int : (1 - 2 * n - 4 * m) ^ 2 + (1 - 2 * n) ^ 2 * (4 * k - 1) < 16 := by
        exact_mod_cast (show
          (((1 - 2 * n - 4 * m) ^ 2 + (1 - 2 * n) ^ 2 * (4 * k - 1) : ℤ) : ℝ) < 16 by linarith)
      have hm_odd : (1 : ℤ) ≤ (1 - 2 * n - 4 * m) ^ 2 := odd_sq_ge_one _ (by omega)
      have hn_odd : (1 : ℤ) ≤ (1 - 2 * n) ^ 2 := odd_sq_ge_one _ (by omega)
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by
        have : k < 4 := by nlinarith
        omega
      rcases hk_cases with hk1 | hk2 | hk3
      · right; right; left
        have hsq : (2 * τ.im) ^ 2 = 3 := by
          have hk' : (k : ℝ) = 1 := by exact_mod_cast hk1
          linarith
        rw [hΓ_eq, half_generator_eq hτ_re hτ_im hsq, eisensteinIntSubring_def]
      · right; right; right; left
        have hsq : (2 * τ.im) ^ 2 = 7 := by
          have hk' : (k : ℝ) = 2 := by exact_mod_cast hk2
          linarith
        rw [hΓ_eq, half_generator_eq hτ_re hτ_im hsq, zHalfOneAddSqrtSevenISubring_def]
      · right; right; right; right
        have hsq : (2 * τ.im) ^ 2 = 11 := by
          have hk' : (k : ℝ) = 3 := by exact_mod_cast hk3
          linarith
        rw [hΓ_eq, half_generator_eq hτ_re hτ_im hsq, zHalfOneAddSqrtElevenISubring_def]
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> infer_instance

/-! ### 2. Consequences of `IsDiscreteEuclideanSubring Γ` -/

/-- Every discrete Euclidean subring $\Gamma \le \mathbb{C}$ has covering radius strictly less
than $1$. -/
theorem coveringRadius_lt_one (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    coveringRadius Γ < 1 := by
  rcases (isDiscreteEuclideanSubring_iff Γ).mp ‹_› with rfl | rfl | rfl | rfl | rfl
  · exact coveringRadius_gaussianIntSubring_lt_one
  · exact coveringRadius_zSqrtTwoISubring_lt_one
  · exact coveringRadius_eisensteinIntSubring_lt_one
  · exact coveringRadius_zHalfOneAddSqrtSevenISubring_lt_one
  · exact coveringRadius_zHalfOneAddSqrtElevenISubring_lt_one

/-- For every complex number $z \in \mathbb{C}$, there exists $a \in \Gamma$ with
$\|z - a\| < 1$. -/
theorem exists_mem_norm_sub_lt_one (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (z : ℂ) :
    ∃ a : Γ, ‖z - (a : ℂ)‖ < 1 :=
  exists_mem_norm_sub_lt_of_coveringRadius_lt IsDiscreteEuclideanSubring.span_eq_top
    (coveringRadius_lt_one Γ) z

/-- For $z \notin K$ and $r > r_0(\Gamma)$, there exists $a \in \Gamma$ with
$0 < \|z - a\| < r$. -/
theorem exists_mem_pos_norm_sub_lt_of_not_mem {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {z : ℂ} {r : ℝ} (hz : z ∉ quotientSubfield Γ) (hr : coveringRadius Γ < r) :
    ∃ a : Γ, 0 < ‖z - (a : ℂ)‖ ∧ ‖z - (a : ℂ)‖ < r := by
  obtain ⟨a, ha⟩ :=
    exists_mem_norm_sub_lt_of_coveringRadius_lt IsDiscreteEuclideanSubring.span_eq_top hr z
  exact ⟨a, norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
    hz (heq ▸ coe_mem_quotientSubfield Γ a)), ha⟩

/-- The real numbers belonging to $\Gamma$ are precisely the rational integers $\mathbb{Z}$. -/
theorem ofReal_mem_iff_exists_int (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x : ℝ) :
    (x : ℂ) ∈ Γ ↔ ∃ m : ℤ, x = m := by
  refine ⟨ofReal_mem_exists_int_of_discrete Γ, ?_⟩
  rintro ⟨m, rfl⟩
  exact_mod_cast intCast_mem Γ m

private lemma star_mem_closure_rect (c : ℝ) {z : ℂ}
    (hz : z ∈ Subring.closure {(c : ℂ) * Complex.I}) :
    starRingEnd ℂ z ∈ Subring.closure {(c : ℂ) * Complex.I} := by
  have hle : Subring.closure {(c : ℂ) * Complex.I} ≤
      (Subring.closure {(c : ℂ) * Complex.I}).comap (starRingEnd ℂ) := by
    rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, Subring.mem_comap]
    have hconj : starRingEnd ℂ ((c : ℂ) * Complex.I) = -((c : ℂ) * Complex.I) := by simp
    rw [hconj]
    exact Subring.neg_mem _ (Subring.subset_closure rfl)
  exact hle hz

private lemma star_mem_closure_half (c : ℝ) {z : ℂ}
    (hz : z ∈ Subring.closure {(1 + (c : ℂ) * Complex.I) / 2}) :
    starRingEnd ℂ z ∈ Subring.closure {(1 + (c : ℂ) * Complex.I) / 2} := by
  have hle : Subring.closure {(1 + (c : ℂ) * Complex.I) / 2} ≤
      (Subring.closure {(1 + (c : ℂ) * Complex.I) / 2}).comap (starRingEnd ℂ) := by
    rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, Subring.mem_comap]
    have hconj : starRingEnd ℂ ((1 + (c : ℂ) * Complex.I) / 2) =
        1 - (1 + (c : ℂ) * Complex.I) / 2 := by simp [map_div₀, map_ofNat]; ring
    rw [hconj]
    exact Subring.sub_mem _ (Subring.one_mem _) (Subring.subset_closure rfl)
  exact hle hz

/-- Every discrete Euclidean subring $\Gamma \le \mathbb{C}$ is closed under complex
conjugation. -/
theorem star_mem (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] {z : ℂ} (hz : z ∈ Γ) :
    starRingEnd ℂ z ∈ Γ := by
  rcases (isDiscreteEuclideanSubring_iff Γ).mp ‹_› with rfl | rfl | rfl | rfl | rfl
  · rw [gaussianIntSubring_def] at hz ⊢
    have hz1 : z ∈ Subring.closure {((1 : ℝ) : ℂ) * Complex.I} := by simpa using hz
    simpa using star_mem_closure_rect 1 hz1
  · rw [zSqrtTwoISubring_def] at hz ⊢
    exact star_mem_closure_rect (Real.sqrt 2) hz
  · rw [eisensteinIntSubring_def] at hz ⊢
    exact star_mem_closure_half (Real.sqrt 3) hz
  · rw [zHalfOneAddSqrtSevenISubring_def] at hz ⊢
    exact star_mem_closure_half (Real.sqrt 7) hz
  · rw [zHalfOneAddSqrtElevenISubring_def] at hz ⊢
    exact star_mem_closure_half (Real.sqrt 11) hz

/-- The quotient subfield $K$ of $\Gamma$ is closed under complex conjugation. -/
theorem star_mem_quotientSubfield (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] {z : ℂ}
    (hz : z ∈ quotientSubfield Γ) :
    starRingEnd ℂ z ∈ quotientSubfield Γ := by
  obtain ⟨p, q, hq, rfl⟩ := mem_quotientSubfield_iff.mp hz
  rw [map_div₀]
  refine mem_quotientSubfield_iff.mpr ⟨⟨starRingEnd ℂ (p : ℂ), star_mem Γ p.2⟩,
    ⟨starRingEnd ℂ (q : ℂ), star_mem Γ q.2⟩, fun h0 ↦ hq (Subtype.ext ?_), rfl⟩
  exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp (congrArg Subtype.val h0)

/-- The complex squared norm `Complex.normSq` of any element of $\Gamma$ is a natural number. -/
theorem exists_nat_normSq (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (a : Γ) :
    ∃ n : ℕ, Complex.normSq (a : ℂ) = n := by
  have hmem : ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ∈ Γ := by
    rw [← mul_conj (a : ℂ)]
    exact Γ.mul_mem a.2 (star_mem Γ a.2)
  obtain ⟨m, hm⟩ := (ofReal_mem_iff_exists_int Γ (Complex.normSq (a : ℂ))).mp hmem
  have hm0 : 0 ≤ m := by exact_mod_cast (hm ▸ normSq_nonneg (a : ℂ))
  exact ⟨m.toNat, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg hm0).symm⟩

/-- Every nonzero element of $\Gamma$ has complex norm at least $1$. -/
theorem one_le_norm_of_ne_zero {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {a : Γ}
    (ha : a ≠ 0) : 1 ≤ ‖(a : ℂ)‖ := by
  obtain ⟨n, hn⟩ := exists_nat_normSq Γ a
  have hpos : 0 < n := by
    exact_mod_cast (hn ▸ normSq_pos.mpr (Subtype.coe_ne_coe.mpr ha) : (0 : ℝ) < n)
  have hsq : 1 ≤ ‖(a : ℂ)‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, hn]; exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [norm_nonneg (a : ℂ)]

/-- Any element $a \in \Gamma$ with $\|a\| > 1$ satisfies $\|a\| = \sqrt{2}$, $\|a\| = \sqrt{3}$,
or $\|a\| \ge 2$. -/
theorem norm_gt_one_cases {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {a : Γ}
    (ha : 1 < ‖(a : ℂ)‖) :
    ‖(a : ℂ)‖ = Real.sqrt 2 ∨ ‖(a : ℂ)‖ = Real.sqrt 3 ∨ 2 ≤ ‖(a : ℂ)‖ := by
  obtain ⟨n, hn⟩ := exists_nat_normSq Γ a
  have hnorm_eq : ‖(a : ℂ)‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg (a : ℂ)), ← normSq_eq_norm_sq, hn]
  have hn_gt : 1 < n := by
    exact_mod_cast (show 1 < (n : ℝ) by rw [← hn, normSq_eq_norm_sq]; nlinarith)
  have hcases : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases hcases with rfl | rfl | hn4
  · exact Or.inl (by simpa using hnorm_eq)
  · exact Or.inr (Or.inl (by simpa using hnorm_eq))
  · right; right
    rw [hnorm_eq, ← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn4)

/-- An element $a \in \Gamma$ is a unit in $\Gamma$ if and only if $\|a\| = 1$. -/
theorem isUnit_iff_norm_eq_one {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {a : Γ} :
    IsUnit a ↔ ‖(a : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : 1 ≤ ‖((u : Γ) : ℂ)‖ := one_le_norm_of_ne_zero (Units.ne_zero u)
    have h2 : 1 ≤ ‖((↑u⁻¹ : Γ) : ℂ)‖ := one_le_norm_of_ne_zero (Units.ne_zero u⁻¹)
    have hmul : ‖((u : Γ) : ℂ)‖ * ‖((↑u⁻¹ : Γ) : ℂ)‖ = 1 := by
      rw [← norm_mul]
      have hcoe : ((u : Γ) : ℂ) * ((↑u⁻¹ : Γ) : ℂ) = 1 := by exact_mod_cast u.mul_inv
      simp [hcoe]
    nlinarith
  · intro hnorm
    refine IsUnit.of_mul_eq_one ⟨starRingEnd ℂ (a : ℂ), star_mem Γ a.2⟩ (Subtype.ext ?_)
    change (a : ℂ) * starRingEnd ℂ (a : ℂ) = 1
    rw [mul_conj, normSq_eq_norm_sq, hnorm]; simp

/-- Every closed ball around $z \in \mathbb{C}$ contains only finitely many elements of
$\Gamma$. -/
theorem finite_setOf_norm_sub_le (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (z : ℂ) (R : ℝ) :
    {a : Γ | ‖z - (a : ℂ)‖ ≤ R}.Finite :=
  finite_setOf_norm_sub_le_of_discrete Γ z R

/-- For any positive integer $k > 0$ and radius $R$, the scaled lattice $k^{-1} \Gamma$ meets
`Metric.closedBall 0 R` in a finite set. -/
theorem finite_invScale_inter_closedBall (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    {k : ℕ} (hk : 0 < k) (R : ℝ) :
    ({w : ℂ | ∃ a : Γ, w = (a : ℂ) / (k : ℂ)} ∩ Metric.closedBall 0 R).Finite := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ((finite_setOf_norm_sub_le Γ 0 (R * k)).image
    (fun a : Γ ↦ (a : ℂ) / (k : ℂ))).subset ?_
  rintro w ⟨⟨a, rfl⟩, hw⟩
  refine ⟨a, ?_, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_natCast] at hw
  simp only [Set.mem_ofPred_eq, zero_sub, norm_neg]
  exact (div_le_iff₀ hk_pos).mp hw

/-- Every complex number $z \in \mathbb{C}$ admits a nearest point in $\Gamma$ realizing
`Metric.infDist z (Γ : Set ℂ)`. -/
theorem exists_mem_norm_sub_eq_infDist (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (z : ℂ) :
    ∃ a : Γ, ‖z - (a : ℂ)‖ = Metric.infDist z (Γ : Set ℂ) := by
  obtain ⟨γ, hγ, hdist⟩ :=
    (isClosed_of_discrete Γ).exists_infDist_eq_dist ⟨0, Γ.zero_mem⟩ z
  exact ⟨⟨γ, hγ⟩, by rw [← dist_eq_norm, hdist]⟩

/-- The quotient subfield $K$ of $\Gamma$ is dense in $\mathbb{C}$. -/
theorem dense_quotientSubfield (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    Dense (quotientSubfield Γ : Set ℂ) := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : (0 : ℝ) < k := (div_pos one_pos hε).trans hk
  obtain ⟨a, ha⟩ := exists_mem_norm_sub_lt_one Γ ((k : ℂ) * z)
  refine ⟨(a : ℂ) / (k : ℂ), ?_,
    (quotientSubfield Γ).div_mem (coe_mem_quotientSubfield Γ a)
      (natCast_mem (quotientSubfield Γ) k)⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hk_pos).ne'
  have hdiff : z - (a : ℂ) / (k : ℂ) = ((k : ℂ) * z - (a : ℂ)) / (k : ℂ) := by field_simp
  rw [hdiff, norm_div, Complex.norm_natCast]
  calc ‖(k : ℂ) * z - (a : ℂ)‖ / (k : ℝ) < 1 / (k : ℝ) := by gcongr
    _ < ε := (div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _))

end Papers.arxiv_2512_06937

end
