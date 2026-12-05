module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14773.ZeroDimBound

import PaperLib.RingTheory.MvPolynomial.ProjectiveBezout
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unconditional Projective Bézout Bound (`≤ 48`) for `dim(V) = 0`

Formalizes the projective Bézout upper bound `≤ 48` of Section 5, Subsection 5.2
(`Case dim(V) = 0`, lines 505–547) of Francesco Colangelo, *"Configurations in the Euclidean
plane associated to a system of equations"* (`arXiv:2506.14773v1`):

1. Non-vanishing of the leading coefficient `elimPolyHTopCoeff` of `elimPolyH` under
   `NoThreeCirclesCommonPoint`: `elimPolyHTopCoeff_ne_zero_of_noThreeCirclesCommonPoint`.
2. Leading homogeneous components of `elimPolyH` (degree `6`) and `elimQuadC` (degree `2`), and
   finiteness of their projective common zeros at infinity: `homogeneousComponent_six_elimPolyH`,
   `totalDegree_elimQuadC_le`, `homogeneousComponent_two_elimQuadC`.
3. Unconditional Bézout bound `≤ 48` on `gammaBarAlgebraicSet`, complex solutions of System (*),
   and real solutions of System (*) via
   `MvPolynomial.ncard_affineCommonZeros_le_of_finite_at_infinity`:
   `ncard_gammaBarAlgebraicSet_le_48`, `ncard_complexSystemSolutions_le_48`,
   `ncard_realSystemSolutions_le_48`.
-/

public section

namespace Papers.arxiv_2506_14773

private lemma elimPolyHTopCoeff_eq_real_mul (c₁ c₂ kA kB kC : ℝ)
    (hc₂ : c₂ ≠ 0) (hkA : kA ≠ 0) (hkB : kB ≠ 0) (hkC : kC ≠ 0) :
    let y₁ : ℝ := (kA⁻¹ - kB⁻¹ + 1) / 2
    let y₂ : ℝ := ((kA⁻¹ - kC⁻¹ + (c₁ ^ 2 + c₂ ^ 2)) - c₁ * (kA⁻¹ - kB⁻¹ + 1)) / (2 * c₂)
    elimPolyHTopCoeff c₁ c₂ kA kB kC =
      ((4 * c₂ ^ 2 * (kA * kB * kC) ^ 2 * (y₁ ^ 2 + y₂ ^ 2 - kA⁻¹) : ℝ) : ℂ) := by
  dsimp only
  have hreal :
      c₂ ^ 2 * kC ^ 2 * (kB - kA + kA * kB) ^ 2 +
          ((kC - kA + (c₁ ^ 2 + c₂ ^ 2) * kA * kC) * kB - c₁ * (kB - kA + kA * kB) * kC) ^ 2 -
        4 * c₂ ^ 2 * kA * kB ^ 2 * kC ^ 2 =
      4 * c₂ ^ 2 * (kA * kB * kC) ^ 2 *
        (((kA⁻¹ - kB⁻¹ + 1) / 2) ^ 2 +
          (((kA⁻¹ - kC⁻¹ + (c₁ ^ 2 + c₂ ^ 2)) - c₁ * (kA⁻¹ - kB⁻¹ + 1)) / (2 * c₂)) ^ 2 -
          kA⁻¹) := by
    field_simp
    ring
  rw [elimPolyHTopCoeff_def]
  exact_mod_cast hreal

/-- Under `c₂ ≠ 0`, `kA, kB, kC ≠ 0`, and `NoThreeCirclesCommonPoint` on
`normConfigPoints c₁ c₂ d₁ d₂`, the leading coefficient `elimPolyHTopCoeff c₁ c₂ kA kB kC` of
`elimPolyH` is non-zero. -/
theorem elimPolyHTopCoeff_ne_zero_of_noThreeCirclesCommonPoint
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) (hkA : kA ≠ 0) (hkB : kB ≠ 0) (hkC : kC ≠ 0)
    (hC : NoThreeCirclesCommonPoint (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD]) :
    elimPolyHTopCoeff c₁ c₂ kA kB kC ≠ 0 := by
  intro htop
  rw [elimPolyHTopCoeff_eq_real_mul c₁ c₂ kA kB kC hc₂ hkA hkB hkC, Complex.ofReal_eq_zero] at htop
  have hscale : 4 * c₂ ^ 2 * (kA * kB * kC) ^ 2 ≠ 0 := by positivity
  have hy0 : ((kA⁻¹ - kB⁻¹ + 1) / 2) ^ 2 +
      (((kA⁻¹ - kC⁻¹ + (c₁ ^ 2 + c₂ ^ 2)) - c₁ * (kA⁻¹ - kB⁻¹ + 1)) / (2 * c₂)) ^ 2 -
      kA⁻¹ = 0 := (mul_eq_zero.mp htop).resolve_left hscale
  set y₁ : ℝ := (kA⁻¹ - kB⁻¹ + 1) / 2
  set y₂ : ℝ := ((kA⁻¹ - kC⁻¹ + (c₁ ^ 2 + c₂ ^ 2)) - c₁ * (kA⁻¹ - kB⁻¹ + 1)) / (2 * c₂)
  set Q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y₁, y₂]
  have h0 : ‖Q - normConfigPoints c₁ c₂ d₁ d₂ 0‖ ^ 2 = kA⁻¹ := by
    rw [norm_sub_sq_eq_coords]
    change (y₁ - 0) ^ 2 + (y₂ - 0) ^ 2 = kA⁻¹
    linarith
  have h1 : ‖Q - normConfigPoints c₁ c₂ d₁ d₂ 1‖ ^ 2 = kB⁻¹ := by
    rw [norm_sub_sq_eq_coords]
    change (y₁ - 1) ^ 2 + (y₂ - 0) ^ 2 = kB⁻¹
    have hdiff : (y₁ - 1) ^ 2 + (y₂ - 0) ^ 2 - kB⁻¹ =
        (y₁ ^ 2 + y₂ ^ 2 - kA⁻¹) + (kA⁻¹ - kB⁻¹ + 1 - 2 * y₁) := by ring
    have hy1 : kA⁻¹ - kB⁻¹ + 1 - 2 * y₁ = 0 := by dsimp [y₁]; ring
    linarith
  have h2 : ‖Q - normConfigPoints c₁ c₂ d₁ d₂ 2‖ ^ 2 = kC⁻¹ := by
    rw [norm_sub_sq_eq_coords]
    change (y₁ - c₁) ^ 2 + (y₂ - c₂) ^ 2 = kC⁻¹
    have hdiff : (y₁ - c₁) ^ 2 + (y₂ - c₂) ^ 2 - kC⁻¹ =
        (y₁ ^ 2 + y₂ ^ 2 - kA⁻¹) + c₁ * (kA⁻¹ - kB⁻¹ + 1 - 2 * y₁) +
          ((kA⁻¹ - kC⁻¹ + (c₁ ^ 2 + c₂ ^ 2)) - c₁ * (kA⁻¹ - kB⁻¹ + 1) - 2 * c₂ * y₂) := by
      ring
    have hy1 : kA⁻¹ - kB⁻¹ + 1 - 2 * y₁ = 0 := by dsimp [y₁]; ring
    have hy2 : (kA⁻¹ - kC⁻¹ + (c₁ ^ 2 + c₂ ^ 2)) - c₁ * (kA⁻¹ - kB⁻¹ + 1) - 2 * c₂ * y₂ = 0 := by
      dsimp [y₂]; field_simp; ring
    have hsub : (y₁ - c₁) ^ 2 + (y₂ - c₂) ^ 2 - kC⁻¹ = 0 := by
      linear_combination hdiff + hy0 + c₁ * hy1 + hy2
    exact sub_eq_zero.mp hsub
  have hc0 : Q ∈ configCircle (normConfigPoints c₁ c₂ d₁ d₂ 0) ((![kA, kB, kC, kD] : Fin 4 →
    ℝ) 0) :=
    by rw [mem_configCircle_iff, h0]; exact mul_inv_cancel₀ hkA
  have hc1 : Q ∈ configCircle (normConfigPoints c₁ c₂ d₁ d₂ 1) ((![kA, kB, kC, kD] : Fin 4 →
    ℝ) 1) :=
    by rw [mem_configCircle_iff, h1]; exact mul_inv_cancel₀ hkB
  have hc2 : Q ∈ configCircle (normConfigPoints c₁ c₂ d₁ d₂ 2) ((![kA, kB, kC, kD] : Fin 4 →
    ℝ) 2) :=
    by rw [mem_configCircle_iff, h2]; exact mul_inv_cancel₀ hkC
  exact hC.not_mem_three (by decide) (by decide) (by decide) hc0 hc1 hc2

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℂ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (le_max_left _ _) ((MvPolynomial.totalDegree_neg q).le.trans (le_max_right _ _)))

/-- The degree-`6` homogeneous component of `elimPolyH c₁ c₂ kA kB kC` is the single monomial
`elimPolyHTopCoeff c₁ c₂ kA kB kC * X₀^2 X₁^2 X₂^2`. -/
theorem homogeneousComponent_six_elimPolyH (c₁ c₂ kA kB kC : ℝ) :
    MvPolynomial.homogeneousComponent 6 (elimPolyH c₁ c₂ kA kB kC) =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2)
        (elimPolyHTopCoeff c₁ c₂ kA kB kC) := by
  let m₂₂₂ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2
  ext b
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
  split_ifs with hsum heq heq
  · subst heq
    exact coeff_elimPolyH_top c₁ c₂ kA kB kC
  · by_cases hb : b ∈ (elimPolyH c₁ c₂ kA kB kC).support
    · have hb0 := (MvPolynomial.le_degreeOf_of_mem_support 0 hb).trans
        (degreeOf_elimPolyH_le_two c₁ c₂ kA kB kC 0)
      have hb1 := (MvPolynomial.le_degreeOf_of_mem_support 1 hb).trans
        (degreeOf_elimPolyH_le_two c₁ c₂ kA kB kC 1)
      have hb2 := (MvPolynomial.le_degreeOf_of_mem_support 2 hb).trans
        (degreeOf_elimPolyH_le_two c₁ c₂ kA kB kC 2)
      have hdeg : b.degree = b 0 + b 1 + b 2 := by
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ b.support)
            (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
          Fin.sum_univ_three]
      rw [hdeg] at hsum
      exfalso
      apply heq
      ext i
      have h0 : m₂₂₂ 0 = 2 := by simp [m₂₂₂]
      have h1 : m₂₂₂ 1 = 2 := by simp [m₂₂₂]
      have h2 : m₂₂₂ 2 = 2 := by simp [m₂₂₂]
      match i with
      | 0 => change m₂₂₂ 0 = b 0; rw [h0]; omega
      | 1 => change m₂₂₂ 1 = b 1; rw [h1]; omega
      | 2 => change m₂₂₂ 2 = b 2; rw [h2]; omega
    · exact MvPolynomial.notMem_support_iff.mp hb
  · subst heq
    have hm : m₂₂₂.degree = 6 := by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ m₂₂₂.support)
          (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_three]
      have h0 : m₂₂₂ 0 = 2 := by simp [m₂₂₂]
      have h1 : m₂₂₂ 1 = 2 := by simp [m₂₂₂]
      have h2 : m₂₂₂ 2 = 2 := by simp [m₂₂₂]
      rw [h0, h1, h2]
    exact absurd hm hsum
  · rfl

/-- `elimQuadC c₁ c₂` has total degree at most `2`. -/
theorem totalDegree_elimQuadC_le (c₁ c₂ : ℝ) :
    (elimQuadC c₁ c₂).totalDegree ≤ 2 := by
  have hC : ∀ a : ℂ, (MvPolynomial.C a : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := fun a ↦ by
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  let ι : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hlin : (MvPolynomial.rename ι (elimQuadCLinear c₁ c₂)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_rename_le ι _).trans ?_
    change (MvPolynomial.C (-2 : ℂ) *
      (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (c₁ : ℂ) *
          (MvPolynomial.X (1 : Fin 2) - 1 - MvPolynomial.X (0 : Fin 2)))).totalDegree ≤ 1
    refine (totalDegree_C_mul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hC _) (by simp))
    · exact (totalDegree_C_mul_le _ _).trans
        ((totalDegree_sub_le_max _ _).trans (max_le ((totalDegree_sub_le_max _ _).trans
          (max_le (by simp) (by simp))) (by simp)))
  have hconst : (MvPolynomial.rename ι (elimQuadCConst c₁ c₂)).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_rename_le ι _).trans ?_
    change ((-MvPolynomial.C (c₂ : ℂ) *
        (MvPolynomial.X (1 : Fin 2) - 1 - MvPolynomial.X (0 : Fin 2))) ^ 2 +
      (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (c₁ : ℂ) *
          (MvPolynomial.X (1 : Fin 2) - 1 - MvPolynomial.X (0 : Fin 2))) ^ 2 -
      MvPolynomial.C (4 * (c₂ : ℂ) ^ 2) * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 2
    have hs : (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.X 1 - 1 - MvPolynomial.X 0)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hC _) (by simp))
      · exact (totalDegree_C_mul_le _ _).trans
          ((totalDegree_sub_le_max _ _).trans (max_le ((totalDegree_sub_le_max _ _).trans
            (max_le (by simp) (by simp))) (by simp)))
    have h1 : (-MvPolynomial.C (c₂ : ℂ) * (MvPolynomial.X (1 : Fin 2) - 1 -
        MvPolynomial.X 0)).totalDegree ≤ 1 := by
      rw [← map_neg]
      exact (totalDegree_C_mul_le _ _).trans
        ((totalDegree_sub_le_max _ _).trans (max_le ((totalDegree_sub_le_max _ _).trans
          (max_le (by simp) (by simp))) (by simp)))
    refine (totalDegree_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_pow _ _).trans (by omega))
          ((MvPolynomial.totalDegree_pow _ _).trans (by omega)))
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
  change (MvPolynomial.X 2 ^ 2 +
    MvPolynomial.rename ι (elimQuadCLinear c₁ c₂) * MvPolynomial.X 2 +
    MvPolynomial.rename ι (elimQuadCConst c₁ c₂)).totalDegree ≤ 2
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hconst)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)

/-- The degree-`2` homogeneous component of `elimQuadC c₁ c₂`. -/
theorem homogeneousComponent_two_elimQuadC (c₁ c₂ : ℝ) :
    MvPolynomial.homogeneousComponent 2 (elimQuadC c₁ c₂) =
      (MvPolynomial.X 2 -
        (MvPolynomial.X 0 + MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.X 1 - MvPolynomial.X 0))) ^ 2 +
        MvPolynomial.C (c₂ : ℂ) ^ 2 * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 := by
  let x₀ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
  have hren0 : ∀ h : 2 ≤ 3, MvPolynomial.X (Fin.castLE h (0 : Fin 2)) = x₀ := fun _ ↦ rfl
  have hren1 : ∀ h : 2 ≤ 3, MvPolynomial.X (Fin.castLE h (1 : Fin 2)) = x₁ := fun _ ↦ rfl
  let a₁ : ℂ := ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - (c₁ : ℂ)
  let rem : MvPolynomial (Fin 3) ℂ :=
    2 * MvPolynomial.C a₁ * (x₀ + MvPolynomial.C (c₁ : ℂ) * (x₁ - x₀) - x₂) -
      2 * MvPolynomial.C ((c₂ : ℂ) ^ 2) * (x₁ - x₀) -
      4 * MvPolynomial.C ((c₂ : ℂ) ^ 2) * x₀ +
      MvPolynomial.C (a₁ ^ 2 + (c₂ : ℂ) ^ 2)
  have hsplit : elimQuadC c₁ c₂ =
      ((x₂ - (x₀ + MvPolynomial.C (c₁ : ℂ) * (x₁ - x₀))) ^ 2 +
        MvPolynomial.C (c₂ : ℂ) ^ 2 * (x₁ - x₀) ^ 2) + rem := by
    change x₂ ^ 2 +
        MvPolynomial.rename (Fin.castLE (by decide))
          (MvPolynomial.C (-2 : ℂ) *
            (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + MvPolynomial.X 0 +
              MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.X 1 - 1 - MvPolynomial.X 0))) * x₂ +
        MvPolynomial.rename (Fin.castLE (by decide))
          ((-MvPolynomial.C (c₂ : ℂ) * (MvPolynomial.X 1 - 1 - MvPolynomial.X 0)) ^ 2 +
            (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + MvPolynomial.X 0 +
              MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.X 1 - 1 - MvPolynomial.X 0)) ^ 2 -
            MvPolynomial.C (4 * (c₂ : ℂ) ^ 2) * MvPolynomial.X 0) = _
    dsimp only [rem, a₁]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one,
      MvPolynomial.rename_C, MvPolynomial.rename_X, hren0, hren1]
    simp only [map_ofNat]
    ring
  have hhom2 :
      ((x₂ - (x₀ + MvPolynomial.C (c₁ : ℂ) * (x₁ - x₀))) ^ 2 +
        MvPolynomial.C (c₂ : ℂ) ^ 2 * (x₁ - x₀) ^ 2).IsHomogeneous 2 := by
    have hA : (x₂ - (x₀ + MvPolynomial.C (c₁ : ℂ) * (x₁ - x₀))).IsHomogeneous 1 := by
      refine (MvPolynomial.isHomogeneous_X ℂ 2).sub ((MvPolynomial.isHomogeneous_X ℂ 0).add ?_)
      exact ((MvPolynomial.isHomogeneous_X ℂ 1).sub (MvPolynomial.isHomogeneous_X ℂ 0)).C_mul _
    have hB : (x₁ - x₀).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℂ 1).sub (MvPolynomial.isHomogeneous_X ℂ 0)
    rw [← map_pow MvPolynomial.C]
    exact (hA.pow 2).add ((hB.pow 2).C_mul _)
  have hdeg1 : rem.totalDegree < 2 := by
    have ht1 : (2 * MvPolynomial.C a₁ *
        (x₀ + MvPolynomial.C (c₁ : ℂ) * (x₁ - x₀) - x₂)).totalDegree ≤ 1 := by
      rw [← map_ofNat MvPolynomial.C, ← map_mul]
      refine (totalDegree_C_mul_le _ _).trans
        ((totalDegree_sub_le_max _ _).trans (max_le ?_ (by simp [x₂])))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by simp [x₀]) ((totalDegree_C_mul_le _ _).trans
          ((totalDegree_sub_le_max _ _).trans (max_le (by simp [x₁]) (by simp [x₀])))))
    have ht2 : (2 * MvPolynomial.C ((c₂ : ℂ) ^ 2) * (x₁ - x₀)).totalDegree ≤ 1 := by
      rw [← map_ofNat MvPolynomial.C, ← map_mul]
      exact (totalDegree_C_mul_le _ _).trans
        ((totalDegree_sub_le_max _ _).trans (max_le (by simp [x₁]) (by simp [x₀])))
    have ht3 : (4 * MvPolynomial.C ((c₂ : ℂ) ^ 2) * x₀).totalDegree ≤ 1 := by
      rw [← map_ofNat MvPolynomial.C, ← map_mul]
      exact (totalDegree_C_mul_le _ _).trans (by simp [x₀])
    have hle : rem.totalDegree ≤ 1 := by
      dsimp only [rem]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_sub_le_max _ _).trans (max_le ?_ ht3)
        exact (totalDegree_sub_le_max _ _).trans (max_le ht1 ht2)
      · rw [MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
    omega
  rw [hsplit, map_add, MvPolynomial.homogeneousComponent_eq_self hhom2,
    MvPolynomial.homogeneousComponent_eq_zero _ _ hdeg1, add_zero]

private lemma finite_at_infinity_aux
    {c₁ c₂ kA kB kC : ℝ} (hc₂ : c₂ ≠ 0) (htop : elimPolyHTopCoeff c₁ c₂ kA kB kC ≠ 0) :
    ∃ S_inf : Finset (Fin 3 → ℂ), ∀ y : Fin 3 → ℂ, y ≠ 0 →
      MvPolynomial.eval y (MvPolynomial.homogeneousComponent 6 (elimPolyH c₁ c₂ kA kB kC)) = 0 →
      MvPolynomial.eval y (MvPolynomial.homogeneousComponent 2 (elimQuadC c₁ c₂)) = 0 →
      ∃ q ∈ S_inf, ∃ c : ℂ, y = c • q := by
  classical
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  let wPos : ℂ := (c₁ : ℂ) + Complex.I * (c₂ : ℂ)
  let wNeg : ℂ := (c₁ : ℂ) - Complex.I * (c₂ : ℂ)
  have hwPos : wPos ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [wPos, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, Complex.zero_im] at him
    exact hc₂ him
  have hwNeg : wNeg ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [wNeg, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub, neg_eq_zero,
      Complex.zero_im] at him
    exact hc₂ him
  let S_inf : Finset (Fin 3 → ℂ) :=
    { ![0, 1, wPos], ![0, 1, wNeg],
      ![1, 0, 1 - wPos], ![1, 0, 1 - wNeg],
      ![1, -((1 - wPos) / wPos), 0], ![1, -((1 - wNeg) / wNeg), 0] }
  refine ⟨S_inf, fun y hy_ne hH hQ ↦ ?_⟩
  let m₂₂₂ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2
  change MvPolynomial.eval y (MvPolynomial.homogeneousComponent 6 (elimPolyH c₁ c₂ kA kB kC)) =
    0 at hH
  rw [homogeneousComponent_six_elimPolyH] at hH
  change MvPolynomial.eval y (MvPolynomial.monomial m₂₂₂ (elimPolyHTopCoeff c₁ c₂ kA kB kC)) =
    0 at hH
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three] at hH
  have hexp0 : m₂₂₂ 0 = 2 := by simp [m₂₂₂]
  have hexp1 : m₂₂₂ 1 = 2 := by simp [m₂₂₂]
  have hexp2 : m₂₂₂ 2 = 2 := by simp [m₂₂₂]
  rw [hexp0, hexp1, hexp2] at hH
  have hprod0 : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 := by
    have h012 : y 0 ^ 2 * y 1 ^ 2 * y 2 ^ 2 = 0 := by
      rcases mul_eq_zero.mp hH with htop0 | h0
      · exact absurd htop0 htop
      · exact h0
    rcases mul_eq_zero.mp h012 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact Or.inl (sq_eq_zero_iff.mp h0)
      · exact Or.inr (Or.inl (sq_eq_zero_iff.mp h1))
    · exact Or.inr (Or.inr (sq_eq_zero_iff.mp h2))
  rw [homogeneousComponent_two_elimQuadC] at hQ
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at hQ
  have hsq : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  rcases hprod0 with hy0 | hy1 | hy2
  · have hy1_ne : y 1 ≠ 0 := by
      intro hy1
      have hQ' := hQ
      rw [hy0, hy1] at hQ'
      have hy2sq : y 2 ^ 2 = 0 := by linear_combination hQ'
      have hy2 : y 2 = 0 := sq_eq_zero_iff.mp hy2sq
      exact hy_ne (funext fun i ↦ by fin_cases i <;> simp [hy0, hy1, hy2])
    have hfac : (y 2 - wPos * y 1) * (y 2 - wNeg * y 1) = 0 := by
      dsimp only [wPos, wNeg]
      rw [hy0] at hQ
      linear_combination hQ - (c₂ : ℂ) ^ 2 * y 1 ^ 2 * hsq
    rcases mul_eq_zero.mp hfac with h | h
    · refine ⟨![0, 1, wPos], by simp [S_inf], y 1, ?_⟩
      ext i; fin_cases i <;> simp [hy0, sub_eq_zero.mp h, mul_comm]
    · refine ⟨![0, 1, wNeg], by simp [S_inf], y 1, ?_⟩
      ext i; fin_cases i <;> simp [hy0, sub_eq_zero.mp h, mul_comm]
  · have hy0_ne : y 0 ≠ 0 := by
      intro hy0
      have hQ' := hQ
      rw [hy0, hy1] at hQ'
      have hy2sq : y 2 ^ 2 = 0 := by linear_combination hQ'
      have hy2 : y 2 = 0 := sq_eq_zero_iff.mp hy2sq
      exact hy_ne (funext fun i ↦ by fin_cases i <;> simp [hy0, hy1, hy2])
    have hfac : (y 2 - (1 - wPos) * y 0) * (y 2 - (1 - wNeg) * y 0) = 0 := by
      dsimp only [wPos, wNeg]
      rw [hy1] at hQ
      linear_combination hQ - (c₂ : ℂ) ^ 2 * y 0 ^ 2 * hsq
    rcases mul_eq_zero.mp hfac with h | h
    · refine ⟨![1, 0, 1 - wPos], by simp [S_inf], y 0, ?_⟩
      ext i; fin_cases i <;> simp [hy1, sub_eq_zero.mp h, mul_comm]
    · refine ⟨![1, 0, 1 - wNeg], by simp [S_inf], y 0, ?_⟩
      ext i; fin_cases i <;> simp [hy1, sub_eq_zero.mp h, mul_comm]
  · have hy0_ne : y 0 ≠ 0 := by
      intro hy0
      have hQ' := hQ
      rw [hy0, hy2] at hQ'
      have hfac : wPos * wNeg * y 1 ^ 2 = 0 := by
        dsimp only [wPos, wNeg]
        linear_combination hQ' - (c₂ : ℂ) ^ 2 * y 1 ^ 2 * hsq
      have hy1 : y 1 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hwPos hwNeg))
      exact hy_ne (funext fun i ↦ by fin_cases i <;> simp [hy0, hy1, hy2])
    have hfac : (wPos * y 1 + (1 - wPos) * y 0) * (wNeg * y 1 + (1 - wNeg) * y 0) = 0 := by
      dsimp only [wPos, wNeg]
      rw [hy2] at hQ
      linear_combination hQ - (c₂ : ℂ) ^ 2 * (y 1 - y 0) ^ 2 * hsq
    rcases mul_eq_zero.mp hfac with h | h
    · have hy1_eq : y 1 = y 0 * -((1 - wPos) / wPos) := by
        apply mul_left_cancel₀ hwPos
        calc wPos * y 1 = -((1 - wPos) * y 0) := eq_neg_of_add_eq_zero_left h
          _ = wPos * (y 0 * -((1 - wPos) / wPos)) := by field_simp [hwPos]
      refine ⟨![1, -((1 - wPos) / wPos), 0], by simp [S_inf], y 0, ?_⟩
      ext i; fin_cases i <;> simp [hy2, hy1_eq]
    · have hy1_eq : y 1 = y 0 * -((1 - wNeg) / wNeg) := by
        apply mul_left_cancel₀ hwNeg
        calc wNeg * y 1 = -((1 - wNeg) * y 0) := eq_neg_of_add_eq_zero_left h
          _ = wNeg * (y 0 * -((1 - wNeg) / wNeg)) := by field_simp [hwNeg]
      refine ⟨![1, -((1 - wNeg) / wNeg), 0], by simp [S_inf], y 0, ?_⟩
      ext i; fin_cases i <;> simp [hy2, hy1_eq]

private lemma eval_elimPolyFReduced_eq_mul_eval_elimPolyF_local
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {u : Fin 3 → ℂ} {g₃ : ℂ}
    (hL : (c₂ : ℂ) * g₃ = MvPolynomial.eval u (elimLinearDNumer c₁ c₂ d₁ d₂)) :
    MvPolynomial.eval u (elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD) =
      (c₂ : ℂ) * MvPolynomial.eval ![u 0, u 1, u 2, g₃] (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) := by
  have hv0 : (![u 0, u 1, u 2, g₃] : Fin 4 → ℂ) 0 = u 0 := rfl
  have hv1 : (![u 0, u 1, u 2, g₃] : Fin 4 → ℂ) 1 = u 1 := rfl
  have hv2 : (![u 0, u 1, u 2, g₃] : Fin 4 → ℂ) 2 = u 2 := rfl
  have hv3 : (![u 0, u 1, u 2, g₃] : Fin 4 → ℂ) 3 = g₃ := rfl
  change MvPolynomial.eval u
    (MvPolynomial.C (c₂ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
        ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
          (-MvPolynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) *
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kD : ℂ) * elimLinearDNumer c₁ c₂ d₁ d₂ - MvPolynomial.C (c₂ : ℂ)) +
            elimLinearDNumer c₁ c₂ d₁ d₂ * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
            MvPolynomial.X 0 *
              (MvPolynomial.C (kD : ℂ) * elimLinearDNumer c₁ c₂ d₁ d₂ - MvPolynomial.C (c₂ : ℂ))) +
          MvPolynomial.C (d₁ : ℂ) *
            (MvPolynomial.C (kD : ℂ) * elimLinearDNumer c₁ c₂ d₁ d₂ - MvPolynomial.C (c₂ : ℂ)) *
            (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
              MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))) -
      MvPolynomial.C (d₂ : ℂ) *
        (MvPolynomial.C (kD : ℂ) * elimLinearDNumer c₁ c₂ d₁ d₂ - MvPolynomial.C (c₂ : ℂ)) *
        ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
          (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) +
            MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
            MvPolynomial.X 0 * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) +
          MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
            (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
              MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)))) =
    (c₂ : ℂ) * MvPolynomial.eval ![u 0, u 1, u 2, g₃]
      (MvPolynomial.C (c₂ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
          ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
            (-MvPolynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) *
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
              (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) +
              MvPolynomial.X 3 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
              MvPolynomial.X 0 * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1)) +
            MvPolynomial.C (d₁ : ℂ) * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) *
              (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
                MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
                (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                  (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))) -
        MvPolynomial.C (d₂ : ℂ) * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) *
          ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
            (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
              (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) +
              MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
              MvPolynomial.X 0 * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) +
            MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
              (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
                MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
                (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                  (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))))
  simp only [map_add, map_sub, map_mul, map_neg, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, hv0, hv1, hv2, hv3, ← hL]
  ring

/-- Unconditional Bézout upper bound `≤ 48` on the cardinality of `gammaBarAlgebraicSet` under
`NoThreeCollinear P`, `NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`. -/
theorem ncard_gammaBarAlgebraicSet_le_48
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    let c₁ := (normalizeSimil P (P 2)) 0
    let c₂ := (normalizeSimil P (P 2)) 1
    let d₁ := (normalizeSimil P (P 3)) 0
    let d₂ := (normalizeSimil P (P 3)) 1
    (gammaBarAlgebraicSet c₁ c₂ d₁ d₂
      (normalizeK P k 0) (normalizeK P k 1) (normalizeK P k 2) (normalizeK P k 3)).ncard ≤ 48 := by
  dsimp only
  have h01 : P 0 ≠ P 1 := hP.injective.ne (by decide)
  have hc₂ : (normalizeSimil P (P 2)) 1 ≠ 0 := normalizeSimil_apply_two_one_ne_zero hP
  let c₁ := (normalizeSimil P (P 2)) 0
  let c₂ := (normalizeSimil P (P 2)) 1
  let d₁ := (normalizeSimil P (P 3)) 0
  let d₂ := (normalizeSimil P (P 3)) 1
  let kA := normalizeK P k 0
  let kB := normalizeK P k 1
  let kC := normalizeK P k 2
  let kD := normalizeK P k 3
  have hk_norm : ∀ i : Fin 4, normalizeK P k i ≠ 0 := fun i ↦ by
    rw [normalizeK_apply]
    exact mul_ne_zero (norm_sub_sq_ne_zero h01.symm) (hk i)
  have hP'_eq : normConfigPoints c₁ c₂ d₁ d₂ = normalizeSimil P ∘ P :=
    (normConfigPoints_of_normalizeSimil h01).symm
  have hk'_eq : (![kA, kB, kC, kD] : Fin 4 → ℝ) = normalizeK P k := by
    ext i; fin_cases i <;> rfl
  have hC' : NoThreeCirclesCommonPoint (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] :=
    hP'_eq ▸ hk'_eq ▸ noThreeCirclesCommonPoint_normalizeSimil h01 hC
  have htop : elimPolyHTopCoeff c₁ c₂ kA kB kC ≠ 0 :=
    elimPolyHTopCoeff_ne_zero_of_noThreeCirclesCommonPoint hc₂
      (hk_norm 0) (hk_norm 1) (hk_norm 2) hC'
  let d : Fin 3 → ℕ := ![6, 4, 2]
  have hd : ∀ i : Fin 3, 1 ≤ d i := fun i ↦ by fin_cases i <;> decide
  let f : Fin 3 → MvPolynomial (Fin 3) ℂ :=
    ![elimPolyH c₁ c₂ kA kB kC, elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD, elimQuadC c₁ c₂]
  have hf : ∀ i : Fin 3, (f i).totalDegree ≤ d i := fun i ↦ by
    fin_cases i
    · exact totalDegree_elimPolyH_le c₁ c₂ kA kB kC
    · exact totalDegree_elimPolyFReduced_le c₁ c₂ d₁ d₂ kA kB kC kD
    · exact totalDegree_elimQuadC_le c₁ c₂
  let Z₃ : Set (Fin 3 → ℂ) := {u : Fin 3 → ℂ | ∀ i : Fin 3, MvPolynomial.eval u (f i) = 0}
  let π₃ : (Fin 4 → ℂ) → (Fin 3 → ℂ) := fun g ↦ ![g 0, g 1, g 2]
  have hπ_maps : Set.MapsTo π₃ (gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD) Z₃ := by
    intro g hg i
    fin_cases i
    · exact hg.1
    · exact eval_elimPolyFReduced_eq_zero_of_mem_gammaBarAlgebraicSet hg
    · exact (eval_elimQuadC_eq_gammaQuadRel c₁ c₂ (g 0) (g 1) (g 2)).trans hg.2.2.2
  have hZ₃_sub : Z₃ ⊆ π₃ '' gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD := by
    intro u hu
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    let g₃ : ℂ := MvPolynomial.eval u (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ)
    let g : Fin 4 → ℂ := ![u 0, u 1, u 2, g₃]
    have hu_eq : ![g 0, g 1, g 2] = u := by ext i; fin_cases i <;> rfl
    have hdet : (gammaMatrix (normConfigPoints c₁ c₂ d₁ d₂)
        ![g 0, g 1 - 1, g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ),
          g 3 - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)]).det = 0 := by
      rw [det_gammaMatrix_normConfig_eq_zero_iff, hu_eq]
      change (c₂ : ℂ) * g₃ = _
      dsimp only [g₃]
      exact mul_div_cancel₀ _ hc₂C
    have hH : MvPolynomial.eval ![g 0, g 1, g 2] (elimPolyH c₁ c₂ kA kB kC) = 0 := by
      rw [hu_eq]; exact hu 0
    have hQ : gammaQuadRel (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![c₁, c₂])
        (g 0) (g 1 - 1) (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [← eval_elimQuadC_eq_gammaQuadRel, hu_eq]; exact hu 2
    have hF : MvPolynomial.eval g (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) = 0 := by
      have hFred : MvPolynomial.eval ![g 0, g 1, g 2] (elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD) =
        0 := by
        rw [hu_eq]; exact hu 1
      have hL := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g).mp hdet
      rw [hu_eq] at hL
      have hscaled := eval_elimPolyFReduced_eq_mul_eval_elimPolyF_local (c₁ := c₁) (c₂ := c₂)
        (d₁ := d₁) (d₂ := d₂) (kA := kA) (kB := kB) (kC := kC) (kD := kD)
        (u := u) (g₃ := g 3) hL
      have hg4 : ![u 0, u 1, u 2, g 3] = g := by ext i; fin_cases i <;> rfl
      rw [hg4, ← hu_eq] at hscaled
      rw [hscaled] at hFred
      exact (mul_eq_zero.mp hFred).resolve_left hc₂C
    exact ⟨g, ⟨hH, hF, hdet, hQ⟩, hu_eq⟩
  have hfin_alg := finite_gammaBarAlgebraicSet hP hC hk
  have hZ₃_fin : Z₃.Finite := (hfin_alg.image π₃).subset hZ₃_sub
  obtain ⟨S_inf, hS_inf⟩ := finite_at_infinity_aux hc₂ htop
  have hinf : ∃ S_inf : Finset (Fin 3 → ℂ), ∀ y : Fin 3 → ℂ, y ≠ 0 →
      (∀ i : Fin 3, MvPolynomial.eval y (MvPolynomial.homogeneousComponent (d i) (f i)) = 0) →
      ∃ q ∈ S_inf, ∃ c : ℂ, y = c • q :=
    ⟨S_inf, fun y hy_ne hy_hom ↦ hS_inf y hy_ne (hy_hom 0) (hy_hom 2)⟩
  have hbez := MvPolynomial.ncard_affineCommonZeros_le_of_finite_at_infinity hd hf hZ₃_fin hinf
  have hprod : (∏ i : Fin 3, d i) = 48 := by decide
  rw [hprod] at hbez
  exact (Set.ncard_le_ncard_of_injOn π₃ hπ_maps (injOn_proj3_gammaBarAlgebraicSet hc₂)
    hZ₃_fin).trans hbez

/-- **Theorem 5.7 (`\label{prop081224}`)**: Under `NoThreeCollinear P`,
`NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`, System (*) has at most `48` complex
solutions. -/
theorem ncard_complexSystemSolutions_le_48
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k XY.1 XY.2}.ncard ≤ 48 :=
  (ncard_complexSystemSolutions_le_of_gammaBarAlgebraicSet hP
    (finite_gammaBarAlgebraicSet hP hC hk) (ncard_gammaBarAlgebraicSet_le_48 hP hC hk)).2

/-- **Main Theorem 1.1 (`\label{main}`)**: Under `NoThreeCollinear P`,
`NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`, System (*) has at most `48` real
solutions. -/
theorem ncard_realSystemSolutions_le_48
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    {XY : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      IsRealSystemSolution P k XY.1 XY.2}.ncard ≤ 48 := by
  let SolR := {XY : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
    IsRealSystemSolution P k XY.1 XY.2}
  let SolC := {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k XY.1 XY.2}
  let emb : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
    fun XY ↦ (embedRealPlane XY.1, embedRealPlane XY.2)
  have hemb_inj : Function.Injective emb :=
    embedRealPlane_injective.prodMap embedRealPlane_injective
  have hemb_maps : Set.MapsTo emb SolR SolC := fun XY hXY ↦
    isComplexSystemSolution_embedRealPlane_iff.mpr hXY
  have hSolC_fin : SolC.Finite :=
    (ncard_complexSystemSolutions_le_of_gammaBarAlgebraicSet hP
      (finite_gammaBarAlgebraicSet hP hC hk) (ncard_gammaBarAlgebraicSet_le_48 hP hC hk)).1
  exact (Set.ncard_le_ncard_of_injOn emb hemb_maps hemb_inj.injOn hSolC_fin).trans
    (ncard_complexSystemSolutions_le_48 hP hC hk)

end Papers.arxiv_2506_14773
