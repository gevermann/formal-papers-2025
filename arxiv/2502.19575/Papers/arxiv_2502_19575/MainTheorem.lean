module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Polynomial Continued
   Fractions for Algebraic Numbers", arXiv:2502.19575, https://arxiv.org/abs/2502.19575.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2502_19575.Defs
public import Papers.arxiv_2502_19575.HypergeometricCF

import PaperLib.Algebra.ContinuedFractions.Equivalence
import Mathlib.Algebra.ContinuedFractions.Euler
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2502_19575.CubicRatio
import Papers.arxiv_2502_19575.CubicRoots

/-!
# Polynomial Continued Fractions for Cubic Algebraic Numbers and Rational Powers

Formalizes the main theorems (Theorem 1.2 / Theorem 3.1 parts (1) and (2), `\label{thm1}`) and
Proposition 5.1 of Henri Cohen's *Polynomial Continued Fractions for Algebraic Numbers*
(`arXiv:2502.19575`).

## Main declarations

- `trinomial_root_isOfContinuedFractionType`: every real root $v$ of $x^3 - cx + c = 0$ with
  $c \in \mathbb{Q}$, $c > 27/4$, $c \ne 27/2$ lies in $\mathcal{C}$, proved via the $\phi_c$
  recursion without assuming the unproved inequality $C(c) > c$ from `main.tex:300`.
- `cubic_algNum_isOfContinuedFractionType`: every real cubic algebraic number $u$ belongs to
  $\mathcal{C}$ (Theorem 1.2 / Theorem 3.1(1)).
- `cubicHypergeomSeries_eulerCF_asymptotic`: exact error asymptotics
  $S(c) - p_n/q_n \sim C / ((4c/27)^n n^{3/2})$ for Euler's continued fraction of $S(c)$.
- `cubic_algNum_exists_asymptotic_cf`: for every real cubic algebraic number $u$ and any $B$,
  there exists a polynomial continued fraction converging to $u$ with error
  $u - p_n/q_n \sim C / (E^n n^{3/2})$ and $|E| > \max(B, 1)$ (Theorem 3.1(2)).
- `rat_rpow_rat_isHypergeometricSum`: binomial hypergeometric representation of $u^a$ for
  rational $u > 0$ and $a \in \mathbb{Q}$ (Proposition 5.1).
- `rat_rpow_rat_isOfContinuedFractionType`: $u^a \in \mathcal{C}$ for rational $u > 0$ and
  $a \in \mathbb{Q}$ (Proposition 5.1).

## Source correspondence

From `main.tex` (`arXiv:2502.19575`):
- Theorem 1.2 (lines 94–97) and Theorem 3.1(1) (`\label{thm1}`, lines 270, 278–303):
  `trinomial_root_isOfContinuedFractionType`, `cubic_algNum_isOfContinuedFractionType`.
- Theorem 3.1(2) (`\label{thm1}`, lines 271–275, 307–314):
  `cubicHypergeomSeries_eulerCF_asymptotic`, `cubic_algNum_exists_asymptotic_cf`.
- Proposition 5.1 (lines 418–430):
  `rat_rpow_rat_isHypergeometricSum`, `rat_rpow_rat_isOfContinuedFractionType`.

## Formalization notes

In `main.tex:300` (proof of Theorem 3.1(1)), Cohen states "$C > c > 27/2$" for
$C = 27c^2/(2c-27)^2$, which fails for $c \ge 27$ (e.g., $c = 54 \implies C = 12 < 27/2 < 54$).
Our proof of `trinomial_root_isOfContinuedFractionType` handles both $27/4 < C < 27/2$ and
$C > 27/2$ without using that false inequality; see `Papers/arxiv_2502_19575/README.md`
(Formalization Notes).
-/

public section

namespace Papers.arxiv_2502_19575

open Asymptotics Filter Finset Polynomial Topology
open scoped Matrix Nat

/-! ### Möbius inversion helper and trinomial root membership in `𝒞` -/

private lemma mobius_inv_eq (M : Matrix.GeneralLinearGroup (Fin 2) ℚ) {x : ℝ}
    (hx : (M.val 1 0 : ℝ) * x + (M.val 1 1 : ℝ) ≠ 0) :
    let y : ℝ :=
      ((M.val 0 0 : ℚ) * x + (M.val 0 1 : ℚ)) / ((M.val 1 0 : ℚ) * x + (M.val 1 1 : ℚ))
    ((M⁻¹.val 1 0 : ℚ) : ℝ) * y + ((M⁻¹.val 1 1 : ℚ) : ℝ) ≠ 0 ∧
      (((M⁻¹.val 0 0 : ℚ) : ℝ) * y + ((M⁻¹.val 0 1 : ℚ) : ℝ)) /
          (((M⁻¹.val 1 0 : ℚ) : ℝ) * y + ((M⁻¹.val 1 1 : ℚ) : ℝ)) =
        x := by
  intro y
  have hmul : M⁻¹.val * M.val = 1 := by
    change (M⁻¹ * M).val = (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).val
    rw [inv_mul_cancel]
  have h00 : (M⁻¹.val 0 0 : ℝ) * (M.val 0 0 : ℝ) + (M⁻¹.val 0 1 : ℝ) * (M.val 1 0 : ℝ) = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0) hmul
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    exact_mod_cast h
  have h01 : (M⁻¹.val 0 0 : ℝ) * (M.val 0 1 : ℝ) + (M⁻¹.val 0 1 : ℝ) * (M.val 1 1 : ℝ) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 1) hmul
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)] at h
    exact_mod_cast h
  have h10 : (M⁻¹.val 1 0 : ℝ) * (M.val 0 0 : ℝ) + (M⁻¹.val 1 1 : ℝ) * (M.val 1 0 : ℝ) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 1 0) hmul
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)] at h
    exact_mod_cast h
  have h11 : (M⁻¹.val 1 0 : ℝ) * (M.val 0 1 : ℝ) + (M⁻¹.val 1 1 : ℝ) * (M.val 1 1 : ℝ) = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 1 1) hmul
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    exact_mod_cast h
  have hden_eq : ((M⁻¹.val 1 0 : ℚ) : ℝ) * y + ((M⁻¹.val 1 1 : ℚ) : ℝ) =
      ((M.val 1 0 : ℝ) * x + (M.val 1 1 : ℝ))⁻¹ := by
    dsimp [y]
    have hmul_den : (((M⁻¹.val 1 0 : ℚ) : ℝ) *
          (((M.val 0 0 : ℚ) * x + (M.val 0 1 : ℚ)) /
            ((M.val 1 0 : ℚ) * x + (M.val 1 1 : ℚ))) +
          ((M⁻¹.val 1 1 : ℚ) : ℝ)) *
        ((M.val 1 0 : ℝ) * x + (M.val 1 1 : ℝ)) = 1 := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hx]
      linear_combination x * h10 + h11
    exact eq_inv_of_mul_eq_one_left hmul_den
  have hnum_eq : ((M⁻¹.val 0 0 : ℚ) : ℝ) * y + ((M⁻¹.val 0 1 : ℚ) : ℝ) =
      x / ((M.val 1 0 : ℝ) * x + (M.val 1 1 : ℝ)) := by
    dsimp [y]
    rw [eq_div_iff hx, add_mul, mul_assoc, div_mul_cancel₀ _ hx]
    linear_combination x * h00 + h01
  have hden_ne : ((M⁻¹.val 1 0 : ℚ) : ℝ) * y + ((M⁻¹.val 1 1 : ℚ) : ℝ) ≠ 0 := by
    rw [hden_eq]
    exact inv_ne_zero hx
  refine ⟨hden_ne, ?_⟩
  rw [hnum_eq, hden_eq, div_inv_eq_mul, div_mul_cancel₀ _ hx]

private lemma mobius_inv_isOfContinuedFractionType (M : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    {x : ℝ} (hx : (M.val 1 0 : ℝ) * x + (M.val 1 1 : ℝ) ≠ 0)
    (hy : IsOfContinuedFractionType
      (((M.val 0 0 : ℚ) * x + (M.val 0 1 : ℚ)) / ((M.val 1 0 : ℚ) * x + (M.val 1 1 : ℚ)))) :
    IsOfContinuedFractionType x := by
  obtain ⟨hden, heq⟩ := mobius_inv_eq M hx
  have hmob := mobius_mem_continuedFractionType M⁻¹ hy hden
  rwa [heq] at hmob

private lemma phiParam_rat_bounds {c : ℚ} (hc1 : 27 / 4 < c) (hc2 : c ≠ 27 / 2) :
    let c₁ : ℚ := 27 * c ^ 2 / (2 * c - 27) ^ 2
    27 / 4 < c₁ ∧ c₁ ≠ 27 / 2 ∧ (c₁ : ℝ) = phiParam (c : ℝ) ∧
      (27 / 4 : ℝ) < phiParam (c : ℝ) := by
  intro c₁
  have hc1_real : (27 / 4 : ℝ) < (c : ℝ) := by
    have hlt := (Rat.cast_lt (K := ℝ)).mpr hc1
    norm_num at hlt
    exact hlt
  have hc2_real : (c : ℝ) ≠ 27 / 2 := by
    intro h0
    apply hc2
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h0
  have hc1_eq : (c₁ : ℝ) = phiParam (c : ℝ) := by
    dsimp [c₁]
    rw [phiParam_def]
    push_cast
    rfl
  have hphi_gt : (27 / 4 : ℝ) < phiParam (c : ℝ) := phiParam_gt_quarter hc1_real hc2_real
  have hgt : 27 / 4 < c₁ := by
    have hgtQ : ((27 / 4 : ℚ) : ℝ) < (c₁ : ℝ) := by
      norm_num
      rwa [hc1_eq]
    exact Rat.cast_lt.mp hgtQ
  have hne : c₁ ≠ 27 / 2 := by
    intro h0
    apply phiParam_rat_ne_half c hc2
    rw [← hc1_eq, h0]
    push_cast
    rfl
  exact ⟨hgt, hne, hc1_eq, hphi_gt⟩

private lemma phiGL_isOfCFType_of_image {c : ℚ} (hc1 : 27 / 4 < c) (hc2 : c ≠ 27 / 2) {v : ℝ}
    (hv0 : v ≠ 0) (hphi : IsOfContinuedFractionType (phiTransform (c : ℝ) v)) :
    IsOfContinuedFractionType v := by
  have hc0 : c ≠ 0 := by linarith
  let M := phiGL c hc0 hc2
  have hden : (M.val 1 0 : ℝ) * v + (M.val 1 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) * (c : ℝ) - 27 ≠ 0 := by
      intro h0
      apply hc2
      apply Rat.cast_injective (α := ℝ)
      push_cast
      linarith
    simp only [M, phiGL_val, phiMatrix_apply, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_zero]
    rw [add_zero]
    exact mul_ne_zero h2 hv0
  have heq :
      (((M.val 0 0 : ℚ) * v + (M.val 0 1 : ℚ)) / ((M.val 1 0 : ℚ) * v + (M.val 1 1 : ℚ))) =
        phiTransform (c : ℝ) v :=
    phiGL_apply_eq c hc0 hc2 v
  apply mobius_inv_isOfContinuedFractionType M hden
  rwa [heq]

private lemma trinomial_root_gt_one_isOfCFType {c : ℚ} (hc1 : 27 / 4 < c) (hc2 : c ≠ 27 / 2)
    {v : ℝ} (hv : v ^ 3 - (c : ℝ) * v + (c : ℝ) = 0) (hv1 : 1 < v) :
    IsOfContinuedFractionType v := by
  have hc1_real : (27 / 4 : ℝ) < (c : ℝ) := by
    have hlt := (Rat.cast_lt (K := ℝ)).mpr hc1
    norm_num at hlt
    exact hlt
  obtain ⟨β₁, β₂, β₃, hβ₁_lt, hβ₂_gt, hβ₂_lt, hβ₃_gt, hβ₁, hβ₂, hβ₃, hfac⟩ :=
    exists_three_roots_trinomial hc1_real
  rcases (trinomial_root_iff_of_three_roots hfac v).mp hv with rfl | rfl | rfl
  · linarith
  · have heq := cubicHypergeomSeries_eq_middle_root hc1_real hβ₁_lt hβ₂_gt hβ₂_lt hβ₃_gt hfac
    have hc_abs : 27 / 4 < |c| := by rwa [abs_of_pos (by linarith)]
    rw [← heq]
    exact cubicHypergeomSeries_isOfContinuedFractionType hc_abs
  · obtain ⟨hc₁_gt, _, hc₁_eq, hc₁_real⟩ := phiParam_rat_bounds hc1 hc2
    let c₁ : ℚ := 27 * c ^ 2 / (2 * c - 27) ^ 2
    obtain ⟨γ₁, γ₂, γ₃, hγ₁_lt, hγ₂_gt, hγ₂_lt, hγ₃_gt, _, _, _, hγfac⟩ :=
      exists_three_roots_trinomial hc₁_real
    have hphi_eq : phiTransform (c : ℝ) v = γ₂ := by
      rcases lt_or_gt_of_ne hc2 with hc_lt | hc_gt
      · have hc_ltR : (c : ℝ) < 27 / 2 := by
          have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_lt
          norm_num at hlt
          exact hlt
        exact (phiTransform_roots_of_lt_half hc1_real hc_ltR hβ₁_lt hβ₂_gt hβ₂_lt hβ₃_gt
          hβ₁ hβ₂ hβ₃ hγ₁_lt hγ₂_gt hγ₂_lt hγ₃_gt hγfac).2.2
      · have hc_gtR : (27 / 2 : ℝ) < (c : ℝ) := by
          have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_gt
          norm_num at hlt
          exact hlt
        exact (phiTransform_roots_of_gt_half hc_gtR hβ₁_lt hβ₂_gt hβ₂_lt hβ₃_gt
          hβ₁ hβ₂ hβ₃ hγ₁_lt hγ₂_gt hγ₂_lt hγ₃_gt hγfac).2.2
    have hc₁_abs : 27 / 4 < |c₁| := by rwa [abs_of_pos (by linarith)]
    have hγ₂_eq : cubicHypergeomSeries (c₁ : ℝ) = γ₂ := by
      rw [hc₁_eq]
      exact cubicHypergeomSeries_eq_middle_root hc₁_real hγ₁_lt hγ₂_gt hγ₂_lt hγ₃_gt hγfac
    have hphi_cf : IsOfContinuedFractionType (phiTransform (c : ℝ) v) := by
      rw [hphi_eq, ← hγ₂_eq]
      exact cubicHypergeomSeries_isOfContinuedFractionType hc₁_abs
    exact phiGL_isOfCFType_of_image hc1 hc2 (by linarith) hphi_cf

private lemma trinomial_root_gt_half_isOfCFType {c : ℚ} (hc_gt : 27 / 2 < c)
    {v : ℝ} (hv : v ^ 3 - (c : ℝ) * v + (c : ℝ) = 0) : IsOfContinuedFractionType v := by
  have hc1 : 27 / 4 < c := by linarith
  have hc2 : c ≠ 27 / 2 := hc_gt.ne'
  have hc_gtR : (27 / 2 : ℝ) < (c : ℝ) := by
    have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_gt
    norm_num at hlt
    exact hlt
  have hc1_real : (27 / 4 : ℝ) < (c : ℝ) := by linarith
  obtain ⟨β₁, β₂, β₃, hβ₁_lt, hβ₂_gt, hβ₂_lt, hβ₃_gt, hβ₁, hβ₂, hβ₃, hfac⟩ :=
    exists_three_roots_trinomial hc1_real
  rcases (trinomial_root_iff_of_three_roots hfac v).mp hv with rfl | rfl | rfl
  · obtain ⟨hc₁_gt, hc₁_ne, hc₁_eq, hc₁_real⟩ := phiParam_rat_bounds hc1 hc2
    let c₁ : ℚ := 27 * c ^ 2 / (2 * c - 27) ^ 2
    obtain ⟨γ₁, γ₂, γ₃, hγ₁_lt, hγ₂_gt, hγ₂_lt, hγ₃_gt, _, _, hγ₃, hγfac⟩ :=
      exists_three_roots_trinomial hc₁_real
    have hphi_eq : phiTransform (c : ℝ) v = γ₃ :=
      (phiTransform_roots_of_gt_half hc_gtR hβ₁_lt hβ₂_gt hβ₂_lt hβ₃_gt
        hβ₁ hβ₂ hβ₃ hγ₁_lt hγ₂_gt hγ₂_lt hγ₃_gt hγfac).1
    have hγ₃_cub : γ₃ ^ 3 - (c₁ : ℝ) * γ₃ + (c₁ : ℝ) = 0 := by rwa [hc₁_eq]
    have hphi_cf : IsOfContinuedFractionType (phiTransform (c : ℝ) v) := by
      rw [hphi_eq]
      exact trinomial_root_gt_one_isOfCFType hc₁_gt hc₁_ne hγ₃_cub (by linarith)
    exact phiGL_isOfCFType_of_image hc1 hc2 (by linarith) hphi_cf
  · exact trinomial_root_gt_one_isOfCFType hc1 hc2 hv (by linarith)
  · exact trinomial_root_gt_one_isOfCFType hc1 hc2 hv (by linarith)

private lemma trinomial_root_isOfCFType_of_pow_lt :
    ∀ (n : ℕ) (c : ℚ) (v : ℝ),
      27 / 4 < c → c ≠ 27 / 2 → 1 < (4 : ℚ) ^ n * ((4 / 27 : ℚ) * c - 1) →
      v ^ 3 - (c : ℝ) * v + (c : ℝ) = 0 → IsOfContinuedFractionType v := by
  intro n
  induction n with
  | zero =>
    intro c v _ _ hpow hv
    have hc_gt : 27 / 2 < c := by
      rw [pow_zero, one_mul] at hpow
      linarith
    exact trinomial_root_gt_half_isOfCFType hc_gt hv
  | succ n ih =>
    intro c v hc1 hc2 hpow hv
    rcases lt_or_gt_of_ne hc2 with hc_lt | hc_gt
    · have hc1_real : (27 / 4 : ℝ) < (c : ℝ) := by
        have hlt := (Rat.cast_lt (K := ℝ)).mpr hc1
        norm_num at hlt
        exact hlt
      have hc_ltR : (c : ℝ) < 27 / 2 := by
        have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_lt
        norm_num at hlt
        exact hlt
      obtain ⟨β₁, β₂, β₃, hβ₁_lt, hβ₂_gt, hβ₂_lt, hβ₃_gt, hβ₁, hβ₂, hβ₃, hfac⟩ :=
        exists_three_roots_trinomial hc1_real
      rcases (trinomial_root_iff_of_three_roots hfac v).mp hv with rfl | rfl | rfl
      · obtain ⟨hc₁_gt, hc₁_ne, hc₁_eq, hc₁_real⟩ := phiParam_rat_bounds hc1 hc2
        let c₁ : ℚ := 27 * c ^ 2 / (2 * c - 27) ^ 2
        obtain ⟨γ₁, γ₂, γ₃, hγ₁_lt, hγ₂_gt, hγ₂_lt, hγ₃_gt, hγ₁, _, _, hγfac⟩ :=
          exists_three_roots_trinomial hc₁_real
        have hphi_eq : phiTransform (c : ℝ) v = γ₁ :=
          (phiTransform_roots_of_lt_half hc1_real hc_ltR hβ₁_lt hβ₂_gt hβ₂_lt hβ₃_gt
            hβ₁ hβ₂ hβ₃ hγ₁_lt hγ₂_gt hγ₂_lt hγ₃_gt hγfac).1
        have hγ₁_cub : γ₁ ^ 3 - (c₁ : ℝ) * γ₁ + (c₁ : ℝ) = 0 := by rwa [hc₁_eq]
        set t : ℚ := (4 / 27 : ℚ) * c - 1
        have ht_pos : 0 < t := by dsimp [t]; linarith
        have ht_lt1 : t < 1 := by dsimp [t]; linarith
        have h1mt_pos : 0 < 1 - t := by linarith
        have h1mt_sq_lt1 : (1 - t) ^ 2 < 1 := by nlinarith
        have hden_ne : 2 * c - 27 ≠ 0 := by linarith
        have hden_sq : (2 * c - 27) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
        have hc₁_mul : ((4 / 27 : ℚ) * c₁ - 1) * (2 * c - 27) ^ 2 = 27 * (4 * c - 27) := by
          dsimp [c₁]
          rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden_sq]
          ring
        have h1mt_sq : (1 - t) ^ 2 = (4 / 729 : ℚ) * (2 * c - 27) ^ 2 := by
          dsimp [t]
          ring
        have hid : ((4 / 27 : ℚ) * c₁ - 1) * (1 - t) ^ 2 = 4 * t := by
          rw [h1mt_sq,
            show ((4 / 27 : ℚ) * c₁ - 1) * ((4 / 729 : ℚ) * (2 * c - 27) ^ 2) =
              (4 / 729 : ℚ) * (((4 / 27 : ℚ) * c₁ - 1) * (2 * c - 27) ^ 2) by ring,
            hc₁_mul]
          dsimp [t]
          ring
        have hsq_pos : 0 < (1 - t) ^ 2 := sq_pos_of_ne_zero h1mt_pos.ne'
        have ht₁_pos : 0 < (4 / 27 : ℚ) * c₁ - 1 := by
          have hmul_pos : 0 < ((4 / 27 : ℚ) * c₁ - 1) * (1 - t) ^ 2 := by rw [hid]; linarith
          exact pos_of_mul_pos_left hmul_pos hsq_pos.le
        have ht₁_gt : 4 * t < (4 / 27 : ℚ) * c₁ - 1 := by
          rw [← hid]
          simpa only [mul_one] using mul_lt_mul_of_pos_left h1mt_sq_lt1 ht₁_pos
        have hpow₁ : 1 < (4 : ℚ) ^ n * ((4 / 27 : ℚ) * c₁ - 1) := by
          have h4n_pos : (0 : ℚ) < 4 ^ n := by positivity
          calc (1 : ℚ) < 4 ^ (n + 1) * t := hpow
            _ = 4 ^ n * (4 * t) := by rw [pow_succ]; ring
            _ < 4 ^ n * ((4 / 27 : ℚ) * c₁ - 1) := mul_lt_mul_of_pos_left ht₁_gt h4n_pos
        have hphi_cf : IsOfContinuedFractionType (phiTransform (c : ℝ) v) := by
          rw [hphi_eq]
          exact ih c₁ γ₁ hc₁_gt hc₁_ne hpow₁ hγ₁_cub
        exact phiGL_isOfCFType_of_image hc1 hc2 (by linarith) hphi_cf
      · exact trinomial_root_gt_one_isOfCFType hc1 hc2 hv (by linarith)
      · exact trinomial_root_gt_one_isOfCFType hc1 hc2 hv (by linarith)
    · exact trinomial_root_gt_half_isOfCFType hc_gt hv

/-- Every real root $v$ of $x^3 - cx + c = 0$ with rational parameter $c > 27/4$, $c \ne 27/2$
is of continued fraction type ($v \in \mathcal{C}$). -/
theorem trinomial_root_isOfContinuedFractionType {c : ℚ} (hc1 : 27 / 4 < c) (hc2 : c ≠ 27 / 2)
    {v : ℝ} (hv : v ^ 3 - (c : ℝ) * v + (c : ℝ) = 0) :
    IsOfContinuedFractionType v := by
  have ht_pos : (0 : ℚ) < (4 / 27 : ℚ) * c - 1 := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((4 / 27 : ℚ) * c - 1)⁻¹) (by norm_num : (1 : ℚ) < 4)
  have hpow : 1 < (4 : ℚ) ^ n * ((4 / 27 : ℚ) * c - 1) := by
    rw [inv_lt_comm₀ ht_pos (by positivity)] at hn
    calc (1 : ℚ) = ((4 : ℚ) ^ n)⁻¹ * (4 : ℚ) ^ n := (inv_mul_cancel₀ (by positivity)).symm
      _ < ((4 / 27 : ℚ) * c - 1) * (4 : ℚ) ^ n := mul_lt_mul_of_pos_right hn (by positivity)
      _ = (4 : ℚ) ^ n * ((4 / 27 : ℚ) * c - 1) := mul_comm _ _
  exact trinomial_root_isOfCFType_of_pow_lt n c v hc1 hc2 hpow hv

/-! ### Main existence theorem for cubic algebraic numbers (part 1) -/

/-- Every real cubic algebraic number $u$ is of continued fraction type ($u \in \mathcal{C}$). -/
theorem cubic_algNum_isOfContinuedFractionType {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) : IsOfContinuedFractionType u := by
  obtain ⟨vK, c, hv_not_rat, hmin_v, hc_abs, hpos, hneg⟩ :=
    exists_middle_trinomial_generator hu hdeg (27 / 2)
  have hv_cub : (vK : ℝ) ^ 3 - (c : ℝ) * (vK : ℝ) + (c : ℝ) = 0 := by
    have h0 := minpoly.aeval ℚ (vK : ℝ)
    rw [hmin_v] at h0
    simpa [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast] using h0
  have hv_cf : IsOfContinuedFractionType (vK : ℝ) := by
    rcases lt_or_gt_of_ne (minpoly_discr_ne_zero hu hdeg) with hdisc_neg | hdisc_pos
    · have hc_lt : c < -27 / 4 := hneg hdisc_neg
      have hc_ltR : (c : ℝ) < -27 / 4 := by
        have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_lt
        norm_num at hlt
        linarith
      have heq := (cubicHypergeomSeries_unique_real_root_of_lt hc_ltR).2 (vK : ℝ) hv_cub
      have hc_abs' : 27 / 4 < |c| := by linarith
      rw [heq]
      exact cubicHypergeomSeries_isOfContinuedFractionType hc_abs'
    · have hc1 : 27 / 4 < c := (hpos hdisc_pos).1
      have hc2 : c ≠ 27 / 2 := by
        have h0 : 0 < c := by linarith
        rw [abs_of_pos h0] at hc_abs
        exact hc_abs.ne'
      exact trinomial_root_isOfContinuedFractionType hc1 hc2 hv_cub
  have hu_not_rat : u ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨q, rfl⟩
    have hdvd := minpoly.dvd ℚ (algebraMap ℚ ℝ q)
      (by simp : Polynomial.aeval (algebraMap ℚ ℝ q) (Polynomial.X - Polynomial.C q) = 0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero q)
    rw [Polynomial.natDegree_X_sub_C] at hle
    omega
  obtain ⟨M, hM⟩ := exists_mobius_eq_of_cubicField hu hdeg vK hv_not_rat
  have hden := mobius_den_ne_zero_of_not_rat M hu_not_rat
  apply mobius_inv_isOfContinuedFractionType M hden
  rwa [← hM]

/-! ### Remainder asymptotics for Euler's continued fraction of $S(c)$ -/

private lemma cubicHypergeomTerm_ne_zero {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    cubicHypergeomTerm c m ≠ 0 := by
  rw [cubicHypergeomTerm_def]
  have hch : 0 < Nat.choose (3 * m) m := Nat.choose_pos (by omega)
  positivity

private lemma cubicHypergeomTerm_eq_factorial (c : ℝ) (m : ℕ) :
    cubicHypergeomTerm c m =
      ((3 * m)! : ℝ) / ((m ! : ℝ) * ((2 * m)! : ℝ) * (2 * (m : ℝ) + 1)) * c⁻¹ ^ m := by
  rw [cubicHypergeomTerm_def]
  have hch_nat : Nat.choose (3 * m) m * (m ! * (2 * m)!) = (3 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rw [mul_assoc] at h
    rwa [show 3 * m - m = 2 * m by omega] at h
  have hch_real : (Nat.choose (3 * m) m : ℝ) * ((m ! : ℝ) * ((2 * m)! : ℝ)) = ((3 * m)! : ℝ) := by
    exact_mod_cast hch_nat
  have hden_ne : (m ! : ℝ) * ((2 * m)! : ℝ) ≠ 0 := by positivity
  have hch_div : (Nat.choose (3 * m) m : ℝ) = ((3 * m)! : ℝ) / ((m ! : ℝ) * ((2 * m)! : ℝ)) :=
    eq_div_of_mul_eq hden_ne hch_real
  rw [hch_div]
  field_simp

private lemma cubicHypergeomTerm_ratio {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    cubicHypergeomTerm c (m + 1) / cubicHypergeomTerm c m =
      (3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2)) /
        (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3) * c) := by
  rw [cubicHypergeomTerm_eq_factorial, cubicHypergeomTerm_eq_factorial]
  have hfac1 : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac2 : ((2 * (m + 1))! : ℝ) = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hfac3 : ((3 * (m + 1))! : ℝ) =
      (3 * (m : ℝ) + 3) * (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1) * ((3 * m)! : ℝ) := by
    rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    ring
  rw [hfac1, hfac2, hfac3, pow_succ]
  push_cast
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2m_ne : ((2 * m)! : ℝ) ≠ 0 := by positivity
  have h3m_ne : ((3 * m)! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma cubicHypergeomTerm_tail_ratio_eq {c : ℝ} (hc : c ≠ 0) (n k : ℕ) :
    cubicHypergeomTerm c (n + 1 + k) / cubicHypergeomTerm c (n + 1) =
      ∏ j ∈ Finset.range k,
        (3 * (3 * ((n + 1 + j : ℕ) : ℝ) + 1) * (3 * ((n + 1 + j : ℕ) : ℝ) + 2)) /
          (2 * (((n + 1 + j : ℕ) : ℝ) + 1) * (2 * ((n + 1 + j : ℕ) : ℝ) + 3) * c) := by
  induction k with
  | zero =>
    rw [add_zero, div_self (cubicHypergeomTerm_ne_zero hc (n + 1)), Finset.prod_range_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, ← add_assoc]
    have hstep := cubicHypergeomTerm_ratio hc (n + 1 + k)
    have hne : cubicHypergeomTerm c (n + 1 + k) ≠ 0 := cubicHypergeomTerm_ne_zero hc _
    have hne1 : cubicHypergeomTerm c (n + 1) ≠ 0 := cubicHypergeomTerm_ne_zero hc _
    calc cubicHypergeomTerm c (n + 1 + k + 1) / cubicHypergeomTerm c (n + 1)
        = (cubicHypergeomTerm c (n + 1 + k) / cubicHypergeomTerm c (n + 1)) *
            (cubicHypergeomTerm c (n + 1 + k + 1) / cubicHypergeomTerm c (n + 1 + k)) := by
          field_simp
      _ = (cubicHypergeomTerm c (n + 1 + k) / cubicHypergeomTerm c (n + 1)) *
            ((3 * (3 * ((n + 1 + k : ℕ) : ℝ) + 1) * (3 * ((n + 1 + k : ℕ) : ℝ) + 2)) /
              (2 * (((n + 1 + k : ℕ) : ℝ) + 1) * (2 * ((n + 1 + k : ℕ) : ℝ) + 3) * c)) := by
          rw [hstep]

private lemma cubicHypergeomTerm_ratio_abs_le {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    |(3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2)) /
        (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3) * c)| ≤
      27 / (4 * |c|) := by
  have hnum_nonneg : 0 ≤ 3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) := by positivity
  have hden_pos : 0 < 2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3) := by positivity
  rw [abs_div, abs_of_nonneg hnum_nonneg, abs_mul, abs_of_pos hden_pos]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) * 4 ≤
      27 * (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by nlinarith
  nlinarith [abs_pos.mpr hc]

private lemma tendsto_cubicHypergeomTerm_ratio {c : ℝ} (hc : c ≠ 0) :
    Tendsto
      (fun m : ℕ ↦
        (3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2)) /
          (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3) * c))
      atTop (𝓝 (27 / (4 * c))) := by
  have h1m : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2m : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h1m.const_mul (2 : ℝ)
  have h3m : Tendsto (fun m : ℕ ↦ (3 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h1m.const_mul (3 : ℝ)
  have hnum : Tendsto (fun m : ℕ ↦ 3 * (3 + 1 / (m : ℝ)) * (3 + 2 / (m : ℝ))) atTop
      (𝓝 (3 * (3 + 0) * (3 + 0))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add h1m)).mul (tendsto_const_nhds.add h2m)
  have hden : Tendsto (fun m : ℕ ↦ 2 * (1 + 1 / (m : ℝ)) * (2 + 3 / (m : ℝ)) * c) atTop
      (𝓝 (2 * (1 + 0) * (2 + 0) * c)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add h1m)).mul
      (tendsto_const_nhds.add h3m)).mul tendsto_const_nhds
  have hlim : Tendsto
      (fun m : ℕ ↦
        (3 * (3 + 1 / (m : ℝ)) * (3 + 2 / (m : ℝ))) /
          (2 * (1 + 1 / (m : ℝ)) * (2 + 3 / (m : ℝ)) * c))
      atTop (𝓝 (27 / (4 * c))) := by
    convert hnum.div hden (by simp [hc]) using 2
    ring
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  field_simp

private lemma cubicHypergeomTerm_isEquivalent {c : ℝ} (hc : c ≠ 0) :
    cubicHypergeomTerm c ~[atTop]
      fun m : ℕ ↦
        Real.sqrt (3 / (16 * Real.pi)) * ((27 / (4 * c)) ^ m / (m : ℝ) ^ (3 / 2 : ℝ)) := by
  have h2_tend : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h3_tend : Tendsto (fun m : ℕ ↦ 3 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hf1 := Stirling.factorial_isEquivalent_stirling
  have hf2 := Stirling.factorial_isEquivalent_stirling.comp_tendsto h2_tend
  have hf3 := Stirling.factorial_isEquivalent_stirling.comp_tendsto h3_tend
  have hlin : (fun m : ℕ ↦ 2 * (m : ℝ) + 1) ~[atTop] fun m : ℕ ↦ 2 * (m : ℝ) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have h1m : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      simpa [one_div, mul_comm, mul_assoc] using this
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add h1m
    simp only [add_zero] at hadd
    refine hadd.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    simp [Pi.div_apply]
    field_simp
  have hcomb := (hf3.div ((hf1.mul hf2).mul hlin)).mul
    (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ c⁻¹ ^ m))
  refine (hcomb.congr_left ?_).congr_right ?_
  · refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
    dsimp [Function.comp_def]
    rw [cubicHypergeomTerm_eq_factorial]
  · refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hrpow : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hpow3 : (((3 * m : ℕ) : ℝ) / Real.exp 1) ^ (3 * m) =
        27 ^ m * ((m : ℝ) / Real.exp 1) ^ (3 * m) := by
      push_cast
      rw [show 3 * (m : ℝ) / Real.exp 1 = 3 * ((m : ℝ) / Real.exp 1) by ring, mul_pow,
        pow_mul 3 3 m]
      norm_num
    have hpow2 : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
        4 ^ m * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
      push_cast
      rw [show 2 * (m : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring, mul_pow,
        pow_mul 2 2 m]
      norm_num
    have hsqrt3 : Real.sqrt (2 * ((3 * m : ℕ) : ℝ) * Real.pi) =
        Real.sqrt 3 * Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi := by
      push_cast
      rw [show 2 * (3 * (m : ℝ)) * Real.pi = (3 * 2) * (m : ℝ) * Real.pi by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
    have hsqrt2 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ) * Real.pi) =
        2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi := by
      push_cast
      rw [show 2 * (2 * (m : ℝ)) * Real.pi = 4 * (m : ℝ) * Real.pi by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsqrt1 : Real.sqrt (2 * (m : ℝ) * Real.pi) =
        Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsqrtC : Real.sqrt (3 / (16 * Real.pi)) = Real.sqrt 3 / (4 * Real.sqrt Real.pi) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp [Function.comp_def]
    rw [hpow3, hpow2, hsqrt3, hsqrt2, hsqrt1, hsqrtC, hrpow]
    have hme_ne : ((m : ℝ) / Real.exp 1) ≠ 0 := by positivity
    have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hpow_comb : ((m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ (2 * m) =
        ((m : ℝ) / Real.exp 1) ^ (3 * m) := by
      rw [← pow_add, show m + 2 * m = 3 * m by omega]
    have hdiv_pow : (27 / (4 * c)) ^ m = (27 : ℝ) ^ m / (4 : ℝ) ^ m * c⁻¹ ^ m := by
      rw [div_pow, mul_pow, inv_eq_one_div, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hdiv_pow]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqrtm_ne : Real.sqrt (m : ℝ) ≠ 0 := by positivity
    have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    have hpow3m_ne : ((m : ℝ) / Real.exp 1) ^ (3 * m) ≠ 0 := pow_ne_zero _ hme_ne
    have h4m_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    calc Real.sqrt 3 * Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi *
            (27 ^ m * ((m : ℝ) / Real.exp 1) ^ (3 * m)) /
          (Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi * ((m : ℝ) / Real.exp 1) ^ m *
            (2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi *
              (4 ^ m * ((m : ℝ) / Real.exp 1) ^ (2 * m))) * (2 * (m : ℝ))) * c⁻¹ ^ m
        = Real.sqrt 3 * Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi *
            (27 ^ m * ((m : ℝ) / Real.exp 1) ^ (3 * m)) /
          (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt Real.pi *
            (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
            4 * (m : ℝ) * 4 ^ m *
            (((m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ (2 * m))) * c⁻¹ ^ m := by
          ring
      _ = Real.sqrt 3 * Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi *
            (27 ^ m * ((m : ℝ) / Real.exp 1) ^ (3 * m)) /
          (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt Real.pi * (m : ℝ) * 4 * (m : ℝ) * 4 ^ m *
            ((m : ℝ) / Real.exp 1) ^ (3 * m)) * c⁻¹ ^ m := by
          rw [hsq_m, hpow_comb]
      _ = Real.sqrt 3 / (4 * Real.sqrt Real.pi) *
            (27 ^ m / 4 ^ m * c⁻¹ ^ m / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
          field_simp
          rw [Real.sq_sqrt hm_pos.le]

private lemma rpow_succ_isEquivalent_rpow :
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    simpa using h1n.rpow_const (Or.inl one_ne_zero)
  refine hrpow.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfrac : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    push_cast
    field_simp
  simp only [Pi.div_apply]
  rw [← Real.div_rpow (by positivity) hn_pos.le, hfrac]

/-- Explicit error asymptotics for Euler's polynomial continued fraction `cubicEulerCF c`
converging to $S(c)$ when $|c| > 27/4$:
$$S(c) - \frac{p_n}{q_n} \sim \frac{C}{(4c/27)^n \, n^{3/2}}, \qquad
C = \frac{27}{4c - 27}\sqrt{\frac{3}{16\pi}}.$$ -/
theorem cubicHypergeomSeries_eulerCF_asymptotic {c : ℚ} (hc : 27 / 4 < |c|) :
    let E : ℝ := 4 * (c : ℝ) / 27
    let C : ℝ := (27 / (4 * (c : ℝ) - 27)) * Real.sqrt (3 / (16 * Real.pi))
    1 < |E| ∧ C ≠ 0 ∧
      (fun n : ℕ ↦ cubicHypergeomSeries (c : ℝ) - ((cubicEulerCF c).convs n : ℝ)) ~[atTop]
        (fun n : ℕ ↦ C / (E ^ n * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  intro E C
  have hc_ne : c ≠ 0 := abs_pos.mp (by linarith)
  have hc_real_abs : 27 / 4 < |(c : ℝ)| := by
    have hlt : ((27 / 4 : ℚ) : ℝ) < ((|c| : ℚ) : ℝ) := Rat.cast_lt.mpr hc
    simpa using hlt
  have hcR_ne : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc_ne
  have h4c27_ne : 4 * (c : ℝ) - 27 ≠ 0 := by
    intro h0
    have heq : (c : ℝ) = 27 / 4 := by linarith
    rw [heq] at hc_real_abs
    norm_num at hc_real_abs
  have hE_gt1 : 1 < |E| := by
    dsimp [E]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (3 / (16 * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))
  have hC_ne : C ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) h4c27_ne) hsqrt_pos.ne'
  refine ⟨hE_gt1, hC_ne, ?_⟩
  have hsum := summable_cubicHypergeomSeries hc_real_abs
  have hrem_eq : ∀ n : ℕ,
      cubicHypergeomSeries (c : ℝ) - ((cubicEulerCF c).convs n : ℝ) =
        cubicHypergeomTerm (c : ℝ) (n + 1) *
          ∑' k : ℕ, cubicHypergeomTerm (c : ℝ) (n + 1 + k) /
            cubicHypergeomTerm (c : ℝ) (n + 1) := by
    intro n
    have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
    rw [cubicHypergeomSeries_def]
    have hconv : ((cubicEulerCF c).convs n : ℝ) =
        ∑ i ∈ Finset.range (n + 1), cubicHypergeomTerm (c : ℝ) i := by
      rw [cubicEulerCF_convs_eq_partialSum hc_ne n]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cubicHypergeomTerm_eq_raneyTerm, raneyTerm_def]
    have hshift : (∑' k : ℕ, cubicHypergeomTerm (c : ℝ) (k + (n + 1))) =
        ∑' k : ℕ, cubicHypergeomTerm (c : ℝ) (n + 1 + k) := by
      refine tsum_congr fun k ↦ ?_
      rw [add_comm k (n + 1)]
    have hsub : (∑' m : ℕ, cubicHypergeomTerm (c : ℝ) m) - ((cubicEulerCF c).convs n : ℝ) =
        ∑' k : ℕ, cubicHypergeomTerm (c : ℝ) (n + 1 + k) := by
      rw [hconv, ← hshift]
      linarith
    rw [hsub, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hne := cubicHypergeomTerm_ne_zero hcR_ne (n + 1)
    field_simp
  let bound : ℕ → ℝ := fun k ↦ (27 / (4 * |(c : ℝ)|)) ^ k
  have hbound_nonneg : 0 ≤ 27 / (4 * |(c : ℝ)|) := by positivity
  have hbound_lt1 : 27 / (4 * |(c : ℝ)|) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hbound_sum : Summable bound := summable_geometric_of_lt_one hbound_nonneg hbound_lt1
  have hratio_tend := tendsto_cubicHypergeomTerm_ratio hcR_ne
  have hpw_tend : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦
        cubicHypergeomTerm (c : ℝ) (n + 1 + k) / cubicHypergeomTerm (c : ℝ) (n + 1))
        atTop (𝓝 ((27 / (4 * (c : ℝ))) ^ k)) := by
    intro k
    have hprod_tend :
        Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range k,
          (3 * (3 * ((n + 1 + j : ℕ) : ℝ) + 1) * (3 * ((n + 1 + j : ℕ) : ℝ) + 2)) /
            (2 * (((n + 1 + j : ℕ) : ℝ) + 1) * (2 * ((n + 1 + j : ℕ) : ℝ) + 3) * (c : ℝ)))
          atTop (𝓝 ((27 / (4 * (c : ℝ))) ^ k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.prod_range_succ, pow_succ]
        have hshift_tend : Tendsto (fun n : ℕ ↦ n + 1 + k) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
        exact ih.mul (hratio_tend.comp hshift_tend)
    refine hprod_tend.congr fun n ↦ ?_
    exact (cubicHypergeomTerm_tail_ratio_eq hcR_ne n k).symm
  have hbound_le : ∀ᶠ n in atTop, ∀ k : ℕ,
      ‖cubicHypergeomTerm (c : ℝ) (n + 1 + k) / cubicHypergeomTerm (c : ℝ) (n + 1)‖ ≤
        bound k := by
    refine eventually_atTop.mpr ⟨0, fun n _ k ↦ ?_⟩
    rw [cubicHypergeomTerm_tail_ratio_eq hcR_ne n k, Real.norm_eq_abs, Finset.abs_prod]
    dsimp [bound]
    have hpow_prod : (27 / (4 * |(c : ℝ)|)) ^ k =
        ∏ _j ∈ Finset.range k, (27 / (4 * |(c : ℝ)|)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun j _ ↦ cubicHypergeomTerm_ratio_abs_le hcR_ne (n + 1 + j)
  have htsum_tend :
      Tendsto
        (fun n : ℕ ↦
          ∑' k : ℕ, cubicHypergeomTerm (c : ℝ) (n + 1 + k) / cubicHypergeomTerm (c : ℝ) (n + 1))
        atTop (𝓝 (∑' k : ℕ, (27 / (4 * (c : ℝ))) ^ k)) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hpw_tend hbound_le
  have hgeom_val : ∑' k : ℕ, (27 / (4 * (c : ℝ))) ^ k = 4 * (c : ℝ) / (4 * (c : ℝ) - 27) := by
    have hnorm : ‖27 / (4 * (c : ℝ))‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (by norm_num)]
      exact hbound_lt1
    rw [tsum_geometric_of_norm_lt_one hnorm]
    field_simp
  rw [hgeom_val] at htsum_tend
  have htsum_equiv :
      (fun n : ℕ ↦
        ∑' k : ℕ, cubicHypergeomTerm (c : ℝ) (n + 1 + k) /
          cubicHypergeomTerm (c : ℝ) (n + 1)) ~[atTop]
        fun _ : ℕ ↦ 4 * (c : ℝ) / (4 * (c : ℝ) - 27) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have hconst_ne : 4 * (c : ℝ) / (4 * (c : ℝ) - 27) ≠ 0 := div_ne_zero (by positivity) h4c27_ne
    have hdiv := htsum_tend.div tendsto_const_nhds hconst_ne
    rwa [div_self hconst_ne] at hdiv
  have hterm_succ :=
    (cubicHypergeomTerm_isEquivalent hcR_ne).comp_tendsto (tendsto_add_atTop_nat 1)
  have hterm_simp :
      (fun n : ℕ ↦
        Real.sqrt (3 / (16 * Real.pi)) *
          ((27 / (4 * (c : ℝ))) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ~[atTop]
        fun n : ℕ ↦
          Real.sqrt (3 / (16 * Real.pi)) * (27 / (4 * (c : ℝ))) /
            (E ^ n * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hden_eq :
        (fun n : ℕ ↦
          Real.sqrt (3 / (16 * Real.pi)) *
            ((27 / (4 * (c : ℝ))) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) =
          fun n : ℕ ↦
            (Real.sqrt (3 / (16 * Real.pi)) * (27 / (4 * (c : ℝ))) / E ^ n) /
              ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      ext n
      have hE_inv : (27 : ℝ) / (4 * (c : ℝ)) = E⁻¹ := by dsimp [E]; rw [inv_div]
      rw [pow_succ', hE_inv, inv_pow]
      ring
    rw [hden_eq]
    have heq := (Asymptotics.IsEquivalent.refl
      (u := fun n : ℕ ↦ Real.sqrt (3 / (16 * Real.pi)) * (27 / (4 * (c : ℝ))) / E ^ n)).div
      rpow_succ_isEquivalent_rpow
    refine heq.congr_right (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    simp only [Pi.div_apply]
    ring
  have hprod_equiv := (hterm_succ.trans hterm_simp).mul htsum_equiv
  refine (hprod_equiv.congr_left ?_).congr_right ?_
  · refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
    exact (hrem_eq n).symm
  · refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
    dsimp [C]
    field_simp

/-! ### Main existence theorem with error rate (part 2) -/

private lemma rpow_pred_isEquivalent_rpow :
    (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ~[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) := by
  have hsub : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
  have heq := rpow_succ_isEquivalent_rpow.comp_tendsto hsub
  refine heq.symm.congr_right (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  dsimp [Function.comp_def]
  rw [Nat.sub_add_cancel hm]

/-- For every real cubic algebraic number $u$ and any bound $B$, there exists a polynomial
continued fraction `g` converging to $u$ with error $u - p_n/q_n \sim C / (E^n n^{3/2})$,
$|E| > \max(B, 1)$, and $C \ne 0$. -/
theorem cubic_algNum_exists_asymptotic_cf {u : ℝ} (hu : IsIntegral ℚ u)
    (hdeg : (minpoly ℚ u).natDegree = 3) (B : ℝ) :
    ∃ (E C : ℝ) (g : GenContFract ℚ),
      B < |E| ∧ 1 < |E| ∧ C ≠ 0 ∧ IsPolynomialType g ∧
        (∀ᶠ n in atTop, g.dens n ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 u) ∧
        (fun n : ℕ ↦ u - (g.convs n : ℝ)) ~[atTop]
          (fun n : ℕ ↦ C / (E ^ n * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  obtain ⟨B_rat, hB_rat⟩ := exists_rat_gt ((27 / 4 : ℝ) * max (|B| + 1) 2)
  obtain ⟨vK, c, hv_not_rat, hmin_v, hc_abs, hpos, hneg⟩ :=
    exists_middle_trinomial_generator hu hdeg B_rat
  have hc_abs_real : (27 / 4 : ℝ) * max (|B| + 1) 2 < |(c : ℝ)| := by
    have h1 : (B_rat : ℝ) < ((|c| : ℚ) : ℝ) := Rat.cast_lt.mpr hc_abs
    simpa using lt_trans hB_rat h1
  have hc_quarter : 27 / 4 < |c| := by
    have hq : ((27 / 4 : ℚ) : ℝ) < ((|c| : ℚ) : ℝ) := by
      norm_num
      calc (27 / 4 : ℝ) < (27 / 4 : ℝ) * 2 := by norm_num
        _ ≤ (27 / 4 : ℝ) * max (|B| + 1) 2 := by
          gcongr; exact le_max_right _ _
        _ < |(c : ℝ)| := hc_abs_real
    exact Rat.cast_lt.mp hq
  have hv_cub : (vK : ℝ) ^ 3 - (c : ℝ) * (vK : ℝ) + (c : ℝ) = 0 := by
    have h0 := minpoly.aeval ℚ (vK : ℝ)
    rw [hmin_v] at h0
    simpa [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast] using h0
  have hv_eq_S : (vK : ℝ) = cubicHypergeomSeries (c : ℝ) := by
    rcases lt_or_gt_of_ne (minpoly_discr_ne_zero hu hdeg) with hdisc_neg | hdisc_pos
    · have hc_lt : c < -27 / 4 := hneg hdisc_neg
      have hc_ltR : (c : ℝ) < -27 / 4 := by
        have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_lt
        norm_num at hlt
        linarith
      exact (cubicHypergeomSeries_unique_real_root_of_lt hc_ltR).2 (vK : ℝ) hv_cub
    · obtain ⟨hc_gt, hv_gt, hv_lt⟩ := hpos hdisc_pos
      have hc_gtR : (27 / 4 : ℝ) < (c : ℝ) := by
        have hlt := (Rat.cast_lt (K := ℝ)).mpr hc_gt
        norm_num at hlt
        exact hlt
      have hv_abs_lt : |(vK : ℝ)| < 3 / 2 := abs_lt.mpr ⟨by linarith, hv_lt⟩
      exact cubicHypergeomSeries_eq_of_abs_lt hc_gtR hv_cub hv_abs_lt
  let E₀ : ℝ := 4 * (c : ℝ) / 27
  let C₀ : ℝ := (27 / (4 * (c : ℝ) - 27)) * Real.sqrt (3 / (16 * Real.pi))
  obtain ⟨hE₀_gt1, hC₀_ne, hasymp₀⟩ := cubicHypergeomSeries_eulerCF_asymptotic hc_quarter
  have hE₀_gt_B : B < |E₀| := by
    have hle : |B| + 1 ≤ max (|B| + 1) 2 := le_max_left _ _
    have hE_abs : |E₀| = (4 / 27 : ℝ) * |(c : ℝ)| := by
      dsimp [E₀]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 27)]
      ring
    calc B ≤ |B| := le_abs_self B
      _ < |B| + 1 := lt_add_one _
      _ ≤ max (|B| + 1) 2 := hle
      _ < (4 / 27 : ℝ) * |(c : ℝ)| := by linarith
      _ = |E₀| := hE_abs.symm
  have hu_not_rat : u ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨q, rfl⟩
    have hdvd := minpoly.dvd ℚ (algebraMap ℚ ℝ q)
      (by simp : Polynomial.aeval (algebraMap ℚ ℝ q) (Polynomial.X - Polynomial.C q) = 0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero q)
    rw [Polynomial.natDegree_X_sub_C] at hle
    omega
  have hu_ne0 : u ≠ 0 := fun h0 ↦ hu_not_rat ⟨0, by simp [h0]⟩
  obtain ⟨M₀, hM₀⟩ := exists_mobius_eq_of_cubicField hu hdeg vK hv_not_rat
  have hden₀ := mobius_den_ne_zero_of_not_rat M₀ hu_not_rat
  obtain ⟨hden_inv, hM_inv⟩ := mobius_inv_eq M₀ hden₀
  let M : Matrix.GeneralLinearGroup (Fin 2) ℚ := M₀⁻¹
  set v : ℝ := cubicHypergeomSeries (c : ℝ)
  have hv_not_rat' : v ∉ Set.range (algebraMap ℚ ℝ) := by
    rw [← hv_eq_S]
    exact hv_not_rat
  have hv_ne0 : v ≠ 0 := fun h0 ↦ hv_not_rat' ⟨0, by simp [h0]⟩
  have hv_alt : v =
      ((M₀.val 0 0 : ℚ) * u + (M₀.val 0 1 : ℚ)) / ((M₀.val 1 0 : ℚ) * u + (M₀.val 1 1 : ℚ)) := by
    rw [← hv_eq_S, hM₀]
  have hu_eq : u =
      ((M.val 0 0 : ℚ) * v + (M.val 0 1 : ℚ)) / ((M.val 1 0 : ℚ) * v + (M.val 1 1 : ℚ)) := by
    rw [hv_alt]
    exact hM_inv.symm
  have hden : (M.val 1 0 : ℝ) * v + (M.val 1 1 : ℝ) ≠ 0 := by
    rw [hv_alt]
    exact hden_inv
  set a : ℚ := M.val 0 0
  set b : ℚ := M.val 0 1
  set c₀ : ℚ := M.val 1 0
  set d : ℚ := M.val 1 1
  have hdet : a * d - b * c₀ ≠ 0 := by
    have hunit : IsUnit M.val.det := Units.isUnit (Matrix.GeneralLinearGroup.det M)
    rw [Matrix.det_fin_two] at hunit
    exact hunit.ne_zero
  let g₀ := cubicEulerCF c
  have hg₀_poly : IsPolynomialType g₀ := cubicEulerCF_isPolynomialType hc_quarter
  have hg₀_tend : Tendsto (fun n : ℕ ↦ (g₀.convs n : ℝ)) atTop (𝓝 v) :=
    tendsto_cubicEulerCF_convs hc_quarter
  have hB_ev := eventually_dens_ne_zero_of_tendsto_ne_zero hv_ne0 hg₀_tend
  rcases eq_or_ne c₀ 0 with hc0 | hc₀_ne
  · have hd_ne : d ≠ 0 := fun hd0 ↦ by
      rw [hc0, hd0, mul_zero, mul_zero, sub_zero] at hdet
      exact hdet rfl
    have ha_ne : a ≠ 0 := fun ha0 ↦ by
      rw [ha0, hc0, zero_mul, mul_zero, sub_zero] at hdet
      exact hdet rfl
    set r : ℚ := a / d
    set q : ℚ := b / d
    have hr_ne : r ≠ 0 := div_ne_zero ha_ne hd_ne
    let g := shiftHeadCF q (scaleFirstCF r g₀)
    have hg_poly : IsPolynomialType g :=
      isPolynomialType_shiftHeadCF (isPolynomialType_scaleFirstCF hr_ne hg₀_poly)
    have hconv_ev : ∀ᶠ n in atTop, (g.convs n : ℝ) = (r : ℝ) * (g₀.convs n : ℝ) + (q : ℝ) := by
      filter_upwards [hB_ev] with n hBn
      have hBs : (scaleFirstCF r g₀).dens n ≠ 0 := by
        rw [(scaleFirstCF_nums_dens r g₀ n).2]
        exact hBn
      rw [shiftHeadCF_convs_of_dens_ne_zero q (scaleFirstCF r g₀) hBs,
        scaleFirstCF_convs_of_dens_ne_zero r g₀ hBn, add_comm q]
      push_cast
      rfl
    have hu_aff : u = (r : ℝ) * v + (q : ℝ) := by
      rw [hu_eq, hc0]
      dsimp [r, q]
      push_cast
      rw [zero_mul, zero_add]
      ring
    have hg_tend : Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 u) := by
      have hlim : Tendsto (fun n : ℕ ↦ (r : ℝ) * (g₀.convs n : ℝ) + (q : ℝ)) atTop (𝓝 u) := by
        rw [hu_aff]
        exact (tendsto_const_nhds.mul hg₀_tend).add tendsto_const_nhds
      exact hlim.congr' (hconv_ev.mono fun n hn ↦ hn.symm)
    have hrem : (fun n : ℕ ↦ u - (g.convs n : ℝ)) ~[atTop]
        fun n : ℕ ↦ ((r : ℝ) * C₀) / (E₀ ^ n * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have heq := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (r : ℝ))).mul hasymp₀
      refine (heq.congr_left ?_).congr_right ?_
      · filter_upwards [hconv_ev] with n hn
        simp only [Pi.mul_apply]
        rw [hn, hu_aff]
        ring
      · refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
        dsimp [C₀, E₀]
        ring
    refine ⟨E₀, (r : ℝ) * C₀, g, hE₀_gt_B, hE₀_gt1,
      mul_ne_zero (Rat.cast_ne_zero.mpr hr_ne) hC₀_ne, hg_poly,
      eventually_dens_ne_zero_of_tendsto_ne_zero hu_ne0 hg_tend, hg_tend, hrem⟩
  · have hc₀R_ne : (c₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc₀_ne
    set h' : ℚ := a / c₀
    set b' : ℚ := -(a * d - b * c₀) / c₀ ^ 2
    set δ : ℚ := d / c₀
    have hb'_ne : b' ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hc₀_ne)
    let g := prependCF h' b' δ g₀
    have hg_poly : IsPolynomialType g := isPolynomialType_prependCF hb'_ne hg₀_poly
    have hvδ_ne : v + (δ : ℝ) ≠ 0 := by
      intro h0
      apply hden
      have hcd : (c₀ : ℝ) * v + (d : ℝ) = (c₀ : ℝ) * (v + (δ : ℝ)) := by
        dsimp [δ]
        push_cast
        rw [mul_add, mul_div_cancel₀ _ hc₀R_ne]
      change (c₀ : ℝ) * v + (d : ℝ) = 0
      rw [hcd, h0, mul_zero]
    have hu_frac : u = (h' : ℝ) + (b' : ℝ) / (v + (δ : ℝ)) := by
      rw [hu_eq]
      dsimp [h', b', δ]
      push_cast
      have hvd_eq : v + (d : ℝ) / (c₀ : ℝ) = ((c₀ : ℝ) * v + (d : ℝ)) / (c₀ : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hc₀R_ne]
      rw [div_eq_iff hden, add_mul, hvd_eq]
      have h1 : (a : ℝ) / (c₀ : ℝ) * ((c₀ : ℝ) * v + (d : ℝ)) =
          (a : ℝ) * v + (a : ℝ) * (d : ℝ) / (c₀ : ℝ) := by
        calc (a : ℝ) / (c₀ : ℝ) * ((c₀ : ℝ) * v + (d : ℝ))
            = (a : ℝ) * v * ((c₀ : ℝ) / (c₀ : ℝ)) + (a : ℝ) * (d : ℝ) / (c₀ : ℝ) := by ring
          _ = (a : ℝ) * v + (a : ℝ) * (d : ℝ) / (c₀ : ℝ) := by rw [div_self hc₀R_ne, mul_one]
      have h2 : -((a : ℝ) * (d : ℝ) - (b : ℝ) * (c₀ : ℝ)) / (c₀ : ℝ) ^ 2 /
            (((c₀ : ℝ) * v + (d : ℝ)) / (c₀ : ℝ)) * ((c₀ : ℝ) * v + (d : ℝ)) =
          -((a : ℝ) * (d : ℝ) - (b : ℝ) * (c₀ : ℝ)) / (c₀ : ℝ) := by
        rw [div_div_eq_mul_div, div_mul_cancel₀ _ hden]
        calc -((a : ℝ) * (d : ℝ) - (b : ℝ) * (c₀ : ℝ)) / (c₀ : ℝ) ^ 2 * (c₀ : ℝ)
            = -((a : ℝ) * (d : ℝ) - (b : ℝ) * (c₀ : ℝ)) / (c₀ : ℝ) *
                ((c₀ : ℝ) / (c₀ : ℝ)) := by ring
          _ = -((a : ℝ) * (d : ℝ) - (b : ℝ) * (c₀ : ℝ)) / (c₀ : ℝ) := by
                rw [div_self hc₀R_ne, mul_one]
      rw [h1, h2,
        show (a : ℝ) * v + (a : ℝ) * (d : ℝ) / (c₀ : ℝ) +
            -((a : ℝ) * (d : ℝ) - (b : ℝ) * (c₀ : ℝ)) / (c₀ : ℝ) =
          (a : ℝ) * v + (b : ℝ) * (c₀ : ℝ) / (c₀ : ℝ) by ring,
        mul_div_cancel_right₀ _ hc₀R_ne]
    have hsum_tend : Tendsto (fun n : ℕ ↦ (g₀.convs n : ℝ) + (δ : ℝ)) atTop
        (𝓝 (v + (δ : ℝ))) := hg₀_tend.add tendsto_const_nhds
    have hsum_ne_ev : ∀ᶠ n in atTop, g₀.convs n + δ ≠ 0 := by
      filter_upwards [hsum_tend.eventually_ne hvδ_ne] with n hn h0
      apply hn
      exact_mod_cast h0
    have hconv_succ_ev : ∀ᶠ n in atTop,
        (g.convs (n + 1) : ℝ) = (h' : ℝ) + (b' : ℝ) / ((g₀.convs n : ℝ) + (δ : ℝ)) := by
      filter_upwards [hB_ev, hsum_ne_ev] with n hBn hsn
      rw [prependCF_convs_succ h' b' δ g₀ hBn hsn]
      push_cast
      rfl
    have hg_tend : Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 u) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1, hu_frac]
      have hlim : Tendsto (fun n : ℕ ↦ (h' : ℝ) + (b' : ℝ) / ((g₀.convs n : ℝ) + (δ : ℝ))) atTop
          (𝓝 ((h' : ℝ) + (b' : ℝ) / (v + (δ : ℝ)))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div hsum_tend hvδ_ne)
      exact hlim.congr' (hconv_succ_ev.mono fun n hn ↦ hn.symm)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hconv_succ_ev
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsum_tend.eventually_ne hvδ_ne)
    have hconv_ev : ∀ᶠ m in atTop,
        (g.convs m : ℝ) = (h' : ℝ) + (b' : ℝ) / ((g₀.convs (m - 1) : ℝ) + (δ : ℝ)) ∧
          (g₀.convs (m - 1) : ℝ) + (δ : ℝ) ≠ 0 := by
      refine eventually_atTop.mpr ⟨max N₁ N₂ + 1, fun m hm ↦ ?_⟩
      have hm1 : 1 ≤ m := by omega
      have hkm : max N₁ N₂ ≤ m - 1 := by omega
      have h1 := hN₁ (m - 1) (le_trans (le_max_left _ _) hkm)
      have h2 := hN₂ (m - 1) (le_trans (le_max_right _ _) hkm)
      rw [Nat.sub_add_cancel hm1] at h1
      exact ⟨h1, h2⟩
    have hsub_tend : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
    have hasymp_shift := hasymp₀.comp_tendsto hsub_tend
    have hpref_tend :
        Tendsto (fun m : ℕ ↦ -(b' : ℝ) / ((v + (δ : ℝ)) * ((g₀.convs (m - 1) : ℝ) + (δ : ℝ))))
          atTop (𝓝 (-(b' : ℝ) / (v + (δ : ℝ)) ^ 2)) := by
      have hden_tend : Tendsto
          (fun m : ℕ ↦ (v + (δ : ℝ)) * ((g₀.convs (m - 1) : ℝ) + (δ : ℝ)))
          atTop (𝓝 ((v + (δ : ℝ)) ^ 2)) := by
        simpa [sq] using tendsto_const_nhds.mul (hsum_tend.comp hsub_tend)
      exact tendsto_const_nhds.div hden_tend (pow_ne_zero 2 hvδ_ne)
    have hb'R_ne : (b' : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb'_ne
    have hpref_ne : -(b' : ℝ) / (v + (δ : ℝ)) ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hb'R_ne) (pow_ne_zero 2 hvδ_ne)
    have hpref_equiv :
        (fun m : ℕ ↦ -(b' : ℝ) / ((v + (δ : ℝ)) * ((g₀.convs (m - 1) : ℝ) + (δ : ℝ)))) ~[atTop]
          fun _ : ℕ ↦ -(b' : ℝ) / (v + (δ : ℝ)) ^ 2 := by
      apply Asymptotics.isEquivalent_of_tendsto_one
      have hdiv := hpref_tend.div tendsto_const_nhds hpref_ne
      rwa [div_self hpref_ne] at hdiv
    have hE₀_ne : E₀ ≠ 0 := fun h0 ↦ by
      change 1 < |E₀| at hE₀_gt1
      rw [h0, abs_zero] at hE₀_gt1
      linarith
    have hasymp_shift2 :
        (fun m : ℕ ↦ C₀ / (E₀ ^ (m - 1) * ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ~[atTop]
          fun m : ℕ ↦ (C₀ * E₀) / (E₀ ^ m * (m : ℝ) ^ (3 / 2 : ℝ)) := by
      have hpow_equiv : (fun m : ℕ ↦ E₀ ^ (m - 1)) ~[atTop] fun m : ℕ ↦ E₀ ^ m / E₀ := by
        refine (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ E₀ ^ m / E₀)).congr_left
          (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
        dsimp only
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
        exact mul_div_cancel_right₀ _ hE₀_ne
      have hden_equiv := hpow_equiv.mul rpow_pred_isEquivalent_rpow
      have hdiv := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ C₀)).div hden_equiv
      refine hdiv.congr_right (eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩)
      simp only [Pi.div_apply, Pi.mul_apply]
      rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    let C : ℝ := (-(b' : ℝ) / (v + (δ : ℝ)) ^ 2) * (C₀ * E₀)
    have hC_ne : C ≠ 0 := mul_ne_zero hpref_ne (mul_ne_zero hC₀_ne hE₀_ne)
    have hmul := hpref_equiv.mul (hasymp_shift.trans hasymp_shift2)
    have hrem : (fun m : ℕ ↦ u - (g.convs m : ℝ)) ~[atTop]
        fun m : ℕ ↦ C / (E₀ ^ m * (m : ℝ) ^ (3 / 2 : ℝ)) := by
      refine (hmul.congr_left ?_).congr_right ?_
      · filter_upwards [hconv_ev] with m ⟨h1, h2⟩
        simp only [Pi.mul_apply, Function.comp_def]
        rw [h1, hu_frac, add_sub_add_left_eq_sub, div_sub_div _ _ hvδ_ne h2]
        ring
      · refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
        dsimp [C]
        ring
    refine ⟨E₀, C, g, hE₀_gt_B, hE₀_gt1, hC_ne, hg_poly,
      eventually_dens_ne_zero_of_tendsto_ne_zero hu_ne0 hg_tend, hg_tend, hrem⟩

/-! ### Rational powers of positive rationals (Proposition 5.1) -/

private lemma ratCast_choose_real (a : ℚ) (n : ℕ) :
    ((Ring.choose a n : ℚ) : ℝ) = Ring.choose (a : ℝ) n :=
  Ring.map_choose (algebraMap ℚ ℝ) a n

private lemma ring_choose_succ_rat (a : ℚ) (n : ℕ) :
    Ring.choose a (n + 1) = (a - (n : ℚ)) / ((n : ℚ) + 1) * Ring.choose a n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp only [pow_one, pow_zero, nsmul_eq_mul, smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n ! : ℚ) ≠ 0 := by positivity
  field_simp

private lemma rat_ne_natCast_of_one_lt_den {a : ℚ} (ha : 1 < a.den) (k : ℕ) : a ≠ (k : ℚ) := by
  intro heq
  have hden := congrArg Rat.den heq
  rw [Rat.den_natCast] at hden
  omega

/-- For any rational numbers $u > 0$ and $a \in \mathbb{Q}$, there exist rationals $f > 0$ and
$z = u f^{a.\mathrm{den}} - 1 \in (0, 1)$ such that
$u^a = f^{-a.\mathrm{num}} \sum_{n \ge 0} \binom{a}{n} z^n$. -/
theorem rat_rpow_rat_isHypergeometricSum {u a : ℚ} (hu : 0 < u) :
    ∃ (f z : ℚ), 0 < f ∧ 0 < z ∧ z < 1 ∧ z = u * f ^ a.den - 1 ∧
      Summable (fun n : ℕ ↦ Ring.choose (a : ℝ) n * (z : ℝ) ^ n) ∧
      (u : ℝ) ^ (a : ℝ) = (f : ℝ) ^ (-a.num) * ∑' n : ℕ, Ring.choose (a : ℝ) n * (z : ℝ) ^ n := by
  have huR : (0 : ℝ) < (u : ℝ) := Rat.cast_pos.mpr hu
  have hd_pos : 0 < a.den := a.den_pos
  have hdR_pos : (0 : ℝ) < (a.den : ℝ) := by positivity
  let lo : ℝ := (u : ℝ)⁻¹ ^ ((1 : ℝ) / (a.den : ℝ))
  let hi : ℝ := (2 / (u : ℝ)) ^ ((1 : ℝ) / (a.den : ℝ))
  have hlo_pos : 0 < lo := by dsimp [lo]; positivity
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]
    refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right (by norm_num) huR
  obtain ⟨f, hf_gt, hf_lt⟩ := exists_rat_btwn hlo_lt_hi
  have hf_posR : (0 : ℝ) < (f : ℝ) := lt_trans hlo_pos hf_gt
  have hf_pos : 0 < f := Rat.cast_pos.mp hf_posR
  have hlo_pow : lo ^ a.den = (u : ℝ)⁻¹ := by
    dsimp [lo]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : (1 : ℝ) / (a.den : ℝ) * (a.den : ℝ) = 1 := div_mul_cancel₀ 1 hdR_pos.ne'
    rw [h1, Real.rpow_one]
  have hhi_pow : hi ^ a.den = 2 / (u : ℝ) := by
    dsimp [hi]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : (1 : ℝ) / (a.den : ℝ) * (a.den : ℝ) = 1 := div_mul_cancel₀ 1 hdR_pos.ne'
    rw [h1, Real.rpow_one]
  have huinv_lt : (u : ℝ)⁻¹ < (f : ℝ) ^ a.den := by
    rw [← hlo_pow]
    exact pow_lt_pow_left₀ hf_gt hlo_pos.le a.den_nz
  have hfpow_lt : (f : ℝ) ^ a.den < 2 / (u : ℝ) := by
    rw [← hhi_pow]
    exact pow_lt_pow_left₀ hf_lt hf_posR.le a.den_nz
  let z : ℚ := u * f ^ a.den - 1
  have hz_posR : (0 : ℝ) < (z : ℝ) := by
    dsimp [z]
    push_cast
    have h1 : 1 < (u : ℝ) * (f : ℝ) ^ a.den := by
      have := mul_lt_mul_of_pos_left huinv_lt huR
      rwa [mul_inv_cancel₀ huR.ne'] at this
    linarith
  have hz_lt1R : (z : ℝ) < 1 := by
    dsimp [z]
    push_cast
    have h2 : (u : ℝ) * (f : ℝ) ^ a.den < 2 := by
      have := mul_lt_mul_of_pos_left hfpow_lt huR
      rwa [mul_div_cancel₀ _ huR.ne'] at this
    linarith
  have hz_pos : 0 < z := Rat.cast_pos.mp hz_posR
  have hz_lt1 : z < 1 := by
    have hlt : (z : ℝ) < ((1 : ℚ) : ℝ) := by simpa using hz_lt1R
    exact Rat.cast_lt.mp hlt
  have hz_eball : (z : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      abs_of_pos hz_posR]
    exact hz_lt1R
  have hhasSum :
      HasSum (fun n : ℕ ↦ Ring.choose (a : ℝ) n * (z : ℝ) ^ n) ((1 + (z : ℝ)) ^ (a : ℝ)) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (a : ℝ))).hasSum_sub hz_eball
    refine h.congr_fun fun n ↦ ?_
    rw [binomialSeries_apply]
    simp only [sub_zero, List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h1z_eq : 1 + (z : ℝ) = (u : ℝ) * (f : ℝ) ^ a.den := by
    dsimp [z]
    push_cast
    ring
  have hpow_id : (1 + (z : ℝ)) ^ (a : ℝ) = (u : ℝ) ^ (a : ℝ) * (f : ℝ) ^ a.num := by
    rw [h1z_eq, Real.mul_rpow huR.le (pow_nonneg hf_posR.le _), ← Real.rpow_natCast (f : ℝ) a.den,
      ← Real.rpow_mul hf_posR.le]
    have hmul : (a.den : ℝ) * (a : ℝ) = (a.num : ℝ) := by
      have hq : (a.den : ℚ) * a = (a.num : ℚ) := by
        have hda : (a.den : ℚ) ≠ 0 := by positivity
        conv_lhs => arg 2; rw [← Rat.num_div_den a]
        exact mul_div_cancel₀ (a.num : ℚ) hda
      exact_mod_cast hq
    rw [hmul, Real.rpow_intCast]
  have hf_pow_ne : (f : ℝ) ^ a.num ≠ 0 := zpow_ne_zero _ hf_posR.ne'
  refine ⟨f, z, hf_pos, hz_pos, hz_lt1, rfl, hhasSum.summable, ?_⟩
  rw [hhasSum.tsum_eq, hpow_id, zpow_neg]
  field_simp

private lemma seq_get?_ofStream {α : Type*} (f : ℕ → α) (n : ℕ) :
    (Stream'.Seq.ofStream f).get? n = some (f n) := rfl

/-- For any rational numbers $u > 0$ and $a \in \mathbb{Q}$, $u^a \in \mathcal{C}$. -/
theorem rat_rpow_rat_isOfContinuedFractionType {u a : ℚ} (hu : 0 < u) :
    IsOfContinuedFractionType ((u : ℝ) ^ (a : ℝ)) := by
  by_cases ha1 : a.den = 1
  · have ha_int : a = (a.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den a]
      rw [ha1, Nat.cast_one, div_one]
    have hr_eq : (u : ℝ) ^ (a : ℝ) = ((u ^ a.num : ℚ) : ℝ) := by
      conv_lhs => rw [ha_int, Rat.cast_intCast, Real.rpow_intCast]
      rw [Rat.cast_zpow]
    rw [hr_eq]
    exact ratCast_isOfContinuedFractionType (u ^ a.num)
  · have ha_den : 1 < a.den := Nat.lt_of_le_of_ne a.den_pos (Ne.symm ha1)
    have ha_ne_nat : ∀ k : ℕ, a ≠ (k : ℚ) := rat_ne_natCast_of_one_lt_den ha_den
    have ha_ne0 : a ≠ 0 := ha_ne_nat 0
    obtain ⟨f, z, hf_pos, hz_pos, hz_lt1, _, hsum, hval⟩ :=
      rat_rpow_rat_isHypergeometricSum (u := u) (a := a) hu
    let ρ : ℕ → ℚ := fun n ↦ (a - (n : ℚ)) / ((n : ℚ) + 1) * z
    let cSeq : ℕ → ℚ := fun n ↦ (n + 1 : ℚ)
    let g_eul : GenContFract ℚ := GenContFract.euler (1 : ℚ) (Stream'.Seq.ofStream ρ)
    let g₁ : GenContFract ℚ := g_eul.equivTransform cSeq
    let g : GenContFract ℚ := scaleFirstCF (f ^ (-a.num)) g₁
    have hg₁_poly : IsPolynomialType g₁ := by
      let A : Polynomial ℚ := Polynomial.C (1 - z) * Polynomial.X + Polynomial.C ((a + 1) * z)
      let B : Polynomial ℚ := -Polynomial.X * (Polynomial.C a - Polynomial.X) * Polynomial.C z
      rw [isPolynomialType_iff, isGeneralizedCF_iff]
      refine ⟨⟨?_, ?_⟩, A, B, 1, fun n hn ↦ ?_⟩
      · intro n
        cases n with
        | zero =>
          refine ⟨1, a * z, ?_, mul_ne_zero ha_ne0 hz_pos.ne'⟩
          simp only [g₁, g_eul, GenContFract.equivTransform_s_zero, GenContFract.euler_s_zero,
            seq_get?_ofStream, Option.map_some, Option.some.injEq, GenContFract.Pair.mk.injEq]
          dsimp [cSeq, ρ]
          constructor <;> ring
        | succ k =>
          refine ⟨((k : ℚ) + 2) + (a - ((k : ℚ) + 1)) * z,
            -(((k : ℚ) + 1) * (a - ((k : ℚ) + 1)) * z), ?_, ?_⟩
          · simp only [g₁, g_eul, GenContFract.equivTransform_s_succ, GenContFract.euler_s_succ,
              seq_get?_ofStream, Option.map_some, Option.some.injEq, GenContFract.Pair.mk.injEq]
            dsimp [cSeq, ρ]
            push_cast
            have hk2 : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
            constructor <;> field_simp
            ring
          · have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
            have hak : a - ((k : ℚ) + 1) ≠ 0 := by
              have hne := ha_ne_nat (k + 1)
              push_cast at hne
              exact sub_ne_zero.mpr hne
            exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk1 hak) hz_pos.ne')
      · rw [eventually_atTop]
        have h1z_pos : 0 < 1 - z := sub_pos.mpr hz_lt1
        obtain ⟨N, hN⟩ := exists_nat_gt (-(a + 1) * z / (1 - z))
        refine ⟨N + 1, fun n hn aₙ bₙ hs ↦ ?_⟩
        cases n with
        | zero => omega
        | succ k =>
          simp only [g₁, g_eul, GenContFract.equivTransform_s_succ, GenContFract.euler_s_succ,
            seq_get?_ofStream, Option.map_some, Option.some.injEq,
            GenContFract.Pair.mk.injEq] at hs
          have haₙ_eq : aₙ = (1 - z) * ((k + 2 : ℕ) : ℚ) + (a + 1) * z := by
            rw [← hs.2]
            dsimp [cSeq, ρ]
            push_cast
            have hk2 : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
            field_simp
            ring
          rw [haₙ_eq]
          have hk2_gt : (-(a + 1) * z / (1 - z)) < ((k + 2 : ℕ) : ℚ) := by
            have h1 : (N : ℚ) ≤ ((k + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : N ≤ k + 2)
            exact lt_of_lt_of_le hN h1
          have hmul := mul_lt_mul_of_pos_left hk2_gt h1z_pos
          rw [mul_div_cancel₀ _ h1z_pos.ne'] at hmul
          linarith
      · cases n with
        | zero => omega
        | succ k =>
          simp only [g₁, g_eul, GenContFract.equivTransform_s_succ, GenContFract.euler_s_succ,
            seq_get?_ofStream, Option.map_some, Option.some.injEq, GenContFract.Pair.mk.injEq]
          dsimp [cSeq, ρ, A, B]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          push_cast
          have hk2 : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
          constructor <;> field_simp
          ring
    have hg_poly : IsPolynomialType g :=
      isPolynomialType_scaleFirstCF (zpow_ne_zero _ hf_pos.ne') hg₁_poly
    have hprod_ρ : ∀ i : ℕ,
        ∏ j ∈ Finset.range (i + 1), ρ j = Ring.choose a (i + 1) * z ^ (i + 1) := by
      intro i
      induction i with
      | zero =>
        rw [Finset.prod_range_one]
        dsimp [ρ]
        rw [Ring.choose_one_right]
        simp
      | succ i ih =>
        rw [Finset.prod_range_succ, ih, ring_choose_succ_rat a (i + 1)]
        dsimp [ρ]
        push_cast
        rw [pow_succ']
        ring
    have hg_convs : ∀ n : ℕ, (g.convs n : ℝ) =
        (f : ℝ) ^ (-a.num) * ∑ i ∈ Finset.range (n + 1), Ring.choose (a : ℝ) i * (z : ℝ) ^ i := by
      intro n
      have hcSeq_ne : ∀ k : ℕ, cSeq k ≠ 0 := fun k ↦ by dsimp [cSeq]; positivity
      have hg_eul_not_term : ∀ m : ℕ, ¬g_eul.TerminatedAt m := by
        intro m
        rw [GenContFract.terminatedAt_euler, Stream'.Seq.TerminatedAt]
        change (Stream'.Seq.ofStream ρ).get? m ≠ none
        rw [seq_get?_ofStream]
        simp
      have hg₁_dens_ne : g₁.dens n ≠ 0 := by
        have hvalid : n = 0 ∨ ¬g_eul.TerminatedAt (n - 1) := by
          rcases eq_or_ne n 0 with rfl | hn0
          · exact Or.inl rfl
          · exact Or.inr (hg_eul_not_term (n - 1))
        rw [show g₁ = g_eul.equivTransform cSeq from rfl,
          GenContFract.dens_equivTransform cSeq hvalid,
          (GenContFract.isEuler_euler (h := (1 : ℚ)) (ρ := Stream'.Seq.ofStream ρ)).dens_eq_one,
          mul_one]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hcSeq_ne j
      have hconvs_eq : g.convs n = f ^ (-a.num) * g₁.convs n :=
        scaleFirstCF_convs_of_dens_ne_zero (f ^ (-a.num)) g₁ hg₁_dens_ne
      have hg₁_convs : g₁.convs n = ∑ i ∈ Finset.range (n + 1), Ring.choose a i * z ^ i := by
        rw [show g₁ = g_eul.equivTransform cSeq from rfl,
          GenContFract.convs_equivTransform_eq hcSeq_ne,
          GenContFract.convs_euler, Finset.sum_range_succ']
        simp only [Ring.choose_zero_right, pow_zero, mul_one]
        rw [add_comm 1]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hget : ∀ j : ℕ, ((Stream'.Seq.ofStream ρ).get? j).getD 0 = ρ j := fun _ ↦ rfl
        simp_rw [hget]
        exact hprod_ρ i
      rw [hconvs_eq, hg₁_convs]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ratCast_choose_real]
    have hg_tend : Tendsto (fun n : ℕ ↦ (g.convs n : ℝ)) atTop (𝓝 ((u : ℝ) ^ (a : ℝ))) := by
      simp_rw [hg_convs]
      rw [hval]
      exact tendsto_const_nhds.mul
        ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    exact (isOfContinuedFractionType_iff _).mpr
      ⟨g, hg_poly,
        eventually_dens_ne_zero_of_tendsto_ne_zero
          (Real.rpow_pos_of_pos (Rat.cast_pos.mpr hu) (a : ℝ)).ne' hg_tend,
        hg_tend⟩

end Papers.arxiv_2502_19575
