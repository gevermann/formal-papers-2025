module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.ReinhardtBergman
public import Papers.arxiv_2505_20489.HartogsPolarNorm
public import Papers.arxiv_2505_20489.NumeratorPolynomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Pseudoconvexity, Reinhardt Powers, and Effective Bergman Kernel Formula on $\mathbb{H}_{m/n}$

This module proves that every generalized Hartogs triangle $\mathbb{H}_\gamma$ ($\gamma > 0$) is
pseudoconvex and equals its own $m$-th Reinhardt power $\mathbb{H}_\gamma^{(m)}$ and Reinhardt
multiplication shadow $\widetilde{\mathbb{H}}_\gamma$, establishing the holomorphic factorization
$K_\gamma(z, w) = k_\gamma(z \odot \bar{w})$ and exact zero-set correspondence between $K_\gamma$
and $k_\gamma$. Using the exact polar-coordinate $L^2$-norms of Bergman monomials and a modular
reindexing of the $L^2$-allowable lattice $\mathcal{S}_2(\mathbb{H}_{m/n})$, it then proves the
effective rational Bergman kernel formula and five-term numerator decomposition together with the
Almughrabi double-series representation and diagonal zero-set reduction to $Q_{m,n}$ from Luke D.
Edholm and Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on a class of
quotient domains* (`main.tex`, `arXiv:2505.20489`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20489.isWeaklyRelativelyComplete_hartogsTriangle`,
  `isPseudoconvex_hartogsTriangle`: weak relative completeness and pseudoconvexity of
  $\mathbb{H}_\gamma$ ($\gamma > 0$).
* `reinhardtPower_hartogsTriangle`, `reinhardtMulShadow_hartogsTriangle`,
  `reinhardtProdMap_mem_hartogsTriangle`: invariance $\mathbb{H}_\gamma^{(m)} = \mathbb{H}_\gamma$
  and $\widetilde{\mathbb{H}}_\gamma = \mathbb{H}_\gamma$.
* `bergmanKernel_hartogsTriangle_eq_reinhardtHolomorphicFactor`,
  `exists_bergmanKernel_hartogsTriangle_eq_zero_iff`: holomorphic factorization
  $K_\gamma(z, w) = k_\gamma(z \odot \bar{w})$ and zero-set equivalence.
* `hartogsTriangle_rat_denom_ne_zero`, `reinhardtHolomorphicFactor_hartogsTriangle_rat`,
  `bergmanKernel_hartogsTriangle_rat`, `bergmanKernel_hartogsTriangle_rat_five_terms`: effective
  rational formula for $k_{m/n}$ and $K_{m/n}$ and its five-term decomposition.
* `bergmanKernel_hartogsTriangle_rat_almughrabi`,
  `bergmanKernel_hartogsTriangle_rat_almughrabi_tsum`: finite-box and $\mathbb{Z}^2$-sum
  Almughrabi formulas in terms of $D_m$.
* `reinhardtHolomorphicFactor_hartogsTriangle_rat_eq_zero_iff`,
  `reinhardtHolomorphicFactor_hartogsTriangle_rat_diag_eq_zero_iff`,
  `exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root`: zero-set equivalence with
  $P_{m,n}$ and diagonal reduction to roots of $Q_{m,n}$ in $\mathbb{D}^*$.
* `bergmanKernel_hartogsTriangle_three_halves_witness`: concrete non-vacuity witness at
  $\gamma = 3/2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* Section 2.1 (`main.tex:491-495`): `isWeaklyRelativelyComplete_hartogsTriangle`,
  `isPseudoconvex_hartogsTriangle`.
* `\label{P:gen-Hartogs-are-their-own-Reinhardt-powers}` (`main.tex:627-637`):
  `reinhardtPower_hartogsTriangle`, `reinhardtMulShadow_hartogsTriangle`,
  `reinhardtProdMap_mem_hartogsTriangle`,
  `bergmanKernel_hartogsTriangle_eq_reinhardtHolomorphicFactor`,
  `exists_bergmanKernel_hartogsTriangle_eq_zero_iff`.
* `\label{T:Bergman-kernel-formula}` (`main.tex:271-299`):
  `reinhardtHolomorphicFactor_hartogsTriangle_rat`, `bergmanKernel_hartogsTriangle_rat`,
  `bergmanKernel_hartogsTriangle_rat_five_terms`.
* `\label{T:Almugh-formula}` (`main.tex:423-433`):
  `bergmanKernel_hartogsTriangle_rat_almughrabi`,
  `bergmanKernel_hartogsTriangle_rat_almughrabi_tsum`.
* Section 1.2.1 (`main.tex:323-348`):
  `reinhardtHolomorphicFactor_hartogsTriangle_rat_eq_zero_iff`,
  `reinhardtHolomorphicFactor_hartogsTriangle_rat_diag_eq_zero_iff`,
  `exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2505_20489

/-! ### 1. Pseudoconvexity and Reinhardt Powers of `hartogsTriangle γ` -/

/-- For `γ > 0`, `WithLp.ofLp '' hartogsTriangle γ` is weakly relatively complete. -/
theorem isWeaklyRelativelyComplete_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) :
    Complex.IsWeaklyRelativelyComplete (WithLp.ofLp '' hartogsTriangle γ) := by
  rw [Complex.isWeaklyRelativelyComplete_iff_update]
  intro j ⟨w, hw, hwj⟩ z hz
  rw [Complex.mem_image_ofLp_iff] at hw hz ⊢
  fin_cases j
  · change WithLp.toLp 2 (Function.update z 0 0) ∈ hartogsTriangle γ
    have heq : WithLp.toLp 2 (Function.update z 0 0) =
        WithLp.toLp 2 ![0, (WithLp.toLp 2 z) 1] :=
      PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    rw [heq]
    exact hartogsTriangle_zero_coord0 hγ hz
  · exact absurd hwj (hartogsTriangle_coord1_ne_zero hw)

/-- For `γ > 0`, the generalized Hartogs triangle `hartogsTriangle γ` is pseudoconvex. -/
theorem isPseudoconvex_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) :
    Complex.IsPseudoconvex (hartogsTriangle γ) :=
  (Complex.isPseudoconvex_euclideanSpace_iff_isLogConvex_and_isWeaklyRelativelyComplete
    (isOpen_hartogsTriangle hγ) (isConnected_hartogsTriangle hγ)
    (isReinhardt_hartogsTriangle γ)).mpr
    ⟨isLogConvex_hartogsTriangle γ, isWeaklyRelativelyComplete_hartogsTriangle hγ⟩

/-- Every generalized Hartogs triangle `hartogsTriangle γ` (`γ > 0`) equals its own `m`-th
Reinhardt power for every `m > 0`. -/
theorem reinhardtPower_hartogsTriangle {m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    Complex.reinhardtPower m (hartogsTriangle γ) = hartogsTriangle γ := by
  ext z
  rw [Complex.mem_reinhardtPower_iff, mem_hartogsTriangle_iff, mem_hartogsTriangle_iff]
  have hminv : 0 < m⁻¹ := inv_pos.mpr hm
  have hnorm0 : ‖((‖z 0‖ ^ m⁻¹ : ℝ) : ℂ)‖ = ‖z 0‖ ^ m⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hnorm1 : ‖((‖z 1‖ ^ m⁻¹ : ℝ) : ℂ)‖ = ‖z 1‖ ^ m⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hcomm : (‖z 0‖ ^ m⁻¹) ^ γ = (‖z 0‖ ^ γ) ^ m⁻¹ := by
    by_cases hz0 : z 0 = 0
    · simp only [hz0, norm_zero, Real.zero_rpow hminv.ne', Real.zero_rpow hγ.ne']
    · rw [← Real.rpow_mul (norm_nonneg _), mul_comm m⁻¹ γ, Real.rpow_mul (norm_nonneg _)]
  change ‖((‖z 0‖ ^ m⁻¹ : ℝ) : ℂ)‖ ^ γ < ‖((‖z 1‖ ^ m⁻¹ : ℝ) : ℂ)‖ ∧
      ‖((‖z 1‖ ^ m⁻¹ : ℝ) : ℂ)‖ < 1 ↔ _
  rw [hnorm0, hnorm1, hcomm]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(Real.rpow_lt_rpow_iff (Real.rpow_nonneg (norm_nonneg _) γ) (norm_nonneg _) hminv).mp
      h1, (Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one hminv).mp ?_⟩
    simpa [Real.one_rpow] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨(Real.rpow_lt_rpow_iff (Real.rpow_nonneg (norm_nonneg _) γ) (norm_nonneg _) hminv).mpr
      h1, ?_⟩
    simpa [Real.one_rpow] using
      (Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one hminv).mpr h2

/-- For `γ > 0`, the Reinhardt multiplication shadow of `hartogsTriangle γ` coincides with
`hartogsTriangle γ`. -/
theorem reinhardtMulShadow_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) :
    Complex.reinhardtMulShadow (hartogsTriangle γ) = hartogsTriangle γ := by
  rw [Complex.reinhardtMulShadow_eq_reinhardtPower_two (isOpen_hartogsTriangle hγ)
    (isConnected_hartogsTriangle hγ) (isReinhardt_hartogsTriangle γ)
    (isPseudoconvex_hartogsTriangle hγ), reinhardtPower_hartogsTriangle two_pos hγ]

/-- For `γ > 0`, the coordinatewise conjugate product `reinhardtProdMap z w` of any two points
`z, w ∈ hartogsTriangle γ` again lies in `hartogsTriangle γ`. -/
theorem reinhardtProdMap_mem_hartogsTriangle {γ : ℝ} (hγ : 0 < γ)
    {z w : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ hartogsTriangle γ) (hw : w ∈ hartogsTriangle γ) :
    Complex.reinhardtProdMap z w ∈ hartogsTriangle γ := by
  rw [← reinhardtMulShadow_hartogsTriangle hγ, Complex.mem_reinhardtMulShadow_iff]
  exact ⟨z, hz, w, hw, rfl⟩

/-- Factorization of the Bergman kernel on `hartogsTriangle γ` (`γ > 0`) through its holomorphic
factor `Complex.reinhardtHolomorphicFactor`. -/
theorem bergmanKernel_hartogsTriangle_eq_reinhardtHolomorphicFactor {γ : ℝ} (hγ : 0 < γ)
    {z w : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ hartogsTriangle γ) (hw : w ∈ hartogsTriangle γ) :
    Complex.bergmanKernel volume (hartogsTriangle γ) z w =
      Complex.reinhardtHolomorphicFactor (hartogsTriangle γ) (Complex.reinhardtProdMap z w) :=
  Complex.bergmanKernel_eq_reinhardtHolomorphicFactor (isOpen_hartogsTriangle hγ)
    (isConnected_hartogsTriangle hγ) (isReinhardt_hartogsTriangle γ) hz hw

/-- Zero-set equivalence between the Bergman kernel `K_γ` on `ℍ_γ × ℍ_γ` and its holomorphic factor
`k_γ` on `ℍ_γ` for every `γ > 0`. -/
theorem exists_bergmanKernel_hartogsTriangle_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) :
    (∃ z ∈ hartogsTriangle γ, ∃ w ∈ hartogsTriangle γ,
        Complex.bergmanKernel volume (hartogsTriangle γ) z w = 0) ↔
      ∃ p ∈ hartogsTriangle γ, Complex.reinhardtHolomorphicFactor (hartogsTriangle γ) p = 0 := by
  simpa only [reinhardtPower_hartogsTriangle two_pos hγ] using
    Complex.exists_bergmanKernel_eq_zero_iff_exists_reinhardtHolomorphicFactor_eq_zero
      (isOpen_hartogsTriangle hγ) (isConnected_hartogsTriangle hγ)
      (isReinhardt_hartogsTriangle γ) (isPseudoconvex_hartogsTriangle hγ)

/-! ### 2. Denominator Nonvanishing and Polar-Series Evaluation Helpers -/

/-- Nonvanishing of the rational kernel denominator factors `1 - p 1` and `p 1 ^ n - p 0 ^ m` on
`hartogsTriangle (m / n)` for `0 < n` and `0 < m`. -/
theorem hartogsTriangle_rat_denom_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ hartogsTriangle ((m : ℝ) / n)) :
    1 - p 1 ≠ 0 ∧ p 1 ^ n - p 0 ^ m ≠ 0 ∧
      (m : ℂ) * (Real.pi : ℂ) ^ 2 * (1 - p 1) ^ 2 * (p 1 ^ n - p 0 ^ m) ^ 2 ≠ 0 := by
  have hp' := mem_hartogsTriangle_iff.mp hp
  have h1mt : 1 - p 1 ≠ 0 := by
    intro h0
    have ht1 : p 1 = 1 := (sub_eq_zero.mp h0).symm
    rw [ht1, norm_one] at hp'
    exact lt_irrefl 1 hp'.2
  have hpow_lt : ‖p 0‖ ^ m < ‖p 1‖ ^ n := by
    have hsm : ‖p 0‖ ^ m = (‖p 0‖ ^ ((m : ℝ) / n)) ^ n := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [← Real.rpow_natCast (‖p 0‖ ^ ((m : ℝ) / n)) n, ← Real.rpow_mul (norm_nonneg _),
        div_mul_cancel₀ _ hnR, Real.rpow_natCast]
    rw [hsm]
    exact pow_lt_pow_left₀ hp'.1 (Real.rpow_nonneg (norm_nonneg _) _) hn.ne'
  have htn_sub : p 1 ^ n - p 0 ^ m ≠ 0 := by
    intro h0
    have heq : p 1 ^ n = p 0 ^ m := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_pow] at hnorm
    linarith
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact ⟨h1mt, htn_sub, mul_ne_zero (mul_ne_zero (mul_ne_zero hmC (pow_ne_zero 2 hpiC))
    (pow_ne_zero 2 h1mt)) (pow_ne_zero 2 htn_sub)⟩

private def baseExpB (m n r : ℕ) : ℤ :=
  if r = m - 1 then -(n : ℤ) else -ceilL m n (r : ℤ)

private def baseCoeffC (m n r : ℕ) : ℤ :=
  if r = m - 1 then (m : ℤ) else kappaIdx m n (r : ℤ) + 1

private lemma baseExpB_linear_eq {m n r : ℕ} (hm : 0 < m) (hr : r < m) :
    (n : ℤ) * ((r : ℤ) + 1) + (m : ℤ) * (baseExpB m n r + 1) = baseCoeffC m n r := by
  by_cases h : r = m - 1
  · simp only [baseExpB, baseCoeffC, h, ↓reduceIte]
    have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    rw [hcast]
    ring
  · simp only [baseExpB, baseCoeffC, h, ↓reduceIte, kappaIdx_def]
    ring

private lemma baseCoeffC_bounds {m n r : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) (hr : r < m) :
    1 ≤ baseCoeffC m n r ∧ baseCoeffC m n r ≤ m := by
  by_cases h : r = m - 1
  · simp only [baseCoeffC, h, ↓reduceIte]; omega
  · simp only [baseCoeffC, h, ↓reduceIte]
    have hκ := Set.mem_Icc.mp (kappaIdx_mem_Icc_of_mem_left hm hcop (j := (r : ℤ))
      ⟨Int.natCast_nonneg r, by omega⟩)
    omega

private lemma mem_l2Allowable_hartogsTriangle_rat_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (α : Fin 2 → ℤ) :
    α ∈ Complex.l2Allowable (hartogsTriangle ((m : ℝ) / n)) ↔
      0 ≤ α 0 ∧ (0 : ℤ) < (n : ℤ) * (α 0 + 1) + (m : ℤ) * (α 1 + 1) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mem_l2Allowable_hartogsTriangle_iff (div_pos hmR hnR)]
  refine and_congr_right fun _ ↦ ?_
  have hrew : (α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / ((m : ℝ) / n) =
      (((n : ℤ) * (α 0 + 1) + (m : ℤ) * (α 1 + 1) : ℤ) : ℝ) / (m : ℝ) := by
    push_cast
    field_simp [hmR.ne', hnR.ne']
    ring
  rw [hrew, div_pos_iff_of_pos_right hmR, Int.cast_pos]

private def allowableEquiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (Fin m × ℕ × ℕ) ≃ Complex.l2Allowable (hartogsTriangle ((m : ℝ) / n)) where
  toFun p :=
    let r := p.1
    let q := p.2.1
    let k := p.2.2
    ⟨![((q * m + r.1 : ℕ) : ℤ), baseExpB m n r.1 - (q : ℤ) * n + (k : ℤ)], by
      rw [mem_l2Allowable_hartogsTriangle_rat_iff hm hn]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.natCast_nonneg, true_and]
      have hlin := baseExpB_linear_eq (n := n) hm r.2
      have hcb := baseCoeffC_bounds hm hcop r.2
      have hcalc : (n : ℤ) * (((q * m + r.1 : ℕ) : ℤ) + 1) +
          (m : ℤ) * (baseExpB m n r.1 - (q : ℤ) * n + (k : ℤ) + 1) =
          baseCoeffC m n r.1 + (m : ℤ) * (k : ℤ) := by
        push_cast; linarith
      rw [hcalc]
      nlinarith⟩
  invFun α :=
    let a : ℕ := (α.1 0).toNat
    let r : Fin m := ⟨a % m, Nat.mod_lt a hm⟩
    let q : ℕ := a / m
    let k : ℕ := (α.1 1 + (q : ℤ) * n - baseExpB m n r.1).toNat
    (r, q, k)
  left_inv := fun ⟨r, q, k⟩ ↦ by
    have hmod : (q * m + r.1) % m = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    have hdiv : (q * m + r.1) / m = q := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
    ext
    · simp only [Matrix.cons_val_zero, Int.toNat_natCast, hmod]
    · simp only [Matrix.cons_val_zero, Int.toNat_natCast, hdiv]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.toNat_natCast, hmod, hdiv]
      omega
  right_inv α := by
    obtain ⟨hα0, hpos⟩ := (mem_l2Allowable_hartogsTriangle_rat_iff hm hn α.1).mp α.2
    let a : ℕ := (α.1 0).toNat
    have ha : (a : ℤ) = α.1 0 := Int.toNat_of_nonneg hα0
    have hda : (a / m) * m + a % m = a := by
      rw [mul_comm]; exact Nat.div_add_mod a m
    have hlin := baseExpB_linear_eq (n := n) hm (Nat.mod_lt a hm)
    have hcb := baseCoeffC_bounds hm hcop (Nat.mod_lt a hm)
    have hcalc : (n : ℤ) * (α.1 0 + 1) + (m : ℤ) * (α.1 1 + 1) =
        baseCoeffC m n (a % m) + (m : ℤ) * (α.1 1 + ((a / m : ℕ) : ℤ) * n -
          baseExpB m n (a % m)) := by
      have ha' : α.1 0 = ((a / m : ℕ) : ℤ) * m + ((a % m : ℕ) : ℤ) := by
        rw [← ha]; exact_mod_cast hda.symm
      rw [ha']; linarith
    have hk_nn : 0 ≤ α.1 1 + ((a / m : ℕ) : ℤ) * n - baseExpB m n (a % m) := by
      nlinarith
    apply Subtype.ext
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Matrix.cons_val_zero]
      change (((a / m) * m + a % m : ℕ) : ℤ) = α.1 0
      rw [hda, ha]
    · simp only [Matrix.cons_val_one]
      change baseExpB m n (a % m) - ((a / m : ℕ) : ℤ) * n +
          ((α.1 1 + ((a / m : ℕ) : ℤ) * n - baseExpB m n (a % m)).toNat : ℤ) = α.1 1
      rw [Int.toNat_of_nonneg hk_nn]
      ring

private lemma hasSum_linear_geometric {w : ℂ} (hw : ‖w‖ < 1) (a b : ℂ) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) * a + b) * w ^ k) ((b + (a - b) * w) / (1 - w) ^ 2) := by
  have h1mw : 1 - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl 1 hw
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hw).mul_left a
  have h2 := (hasSum_geometric_of_norm_lt_one hw).mul_left b
  have hsum := h1.add h2
  have hfun : (fun k : ℕ ↦ a * ((k : ℂ) * w ^ k) + b * w ^ k) =
      fun k : ℕ ↦ ((k : ℂ) * a + b) * w ^ k := funext fun k ↦ by ring
  have hval : a * (w / (1 - w) ^ 2) + b * (1 - w)⁻¹ = (b + (a - b) * w) / (1 - w) ^ 2 := by
    field_simp [h1mw]; ring
  rwa [hfun, hval] at hsum

private lemma summable_norm_linear_geometric {w : ℂ} (hw : ‖w‖ < 1) (a b : ℂ) :
    Summable fun k : ℕ ↦ ‖((k : ℂ) * a + b) * w ^ k‖ := by
  have hwR : ‖‖w‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg w)]
  have hdom : Summable fun k : ℕ ↦ ‖a‖ * ((k : ℝ) * ‖w‖ ^ k) + ‖b‖ * ‖w‖ ^ k :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hwR).summable.mul_left ‖a‖).add
      ((hasSum_geometric_of_lt_one (norm_nonneg w) hw).summable.mul_left ‖b‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  rw [norm_mul, norm_pow]
  calc ‖(k : ℂ) * a + b‖ * ‖w‖ ^ k
      ≤ (‖(k : ℂ) * a‖ + ‖b‖) * ‖w‖ ^ k :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (norm_nonneg w) k)
    _ = ‖a‖ * ((k : ℝ) * ‖w‖ ^ k) + ‖b‖ * ‖w‖ ^ k := by
        rw [norm_mul, Complex.norm_natCast]; ring

private lemma hasSum_prod_mul_of_norm {f g : ℕ → ℂ} {S T : ℂ}
    (hf : HasSum f S) (hg : HasSum g T)
    (hfn : Summable fun i ↦ ‖f i‖) (hgn : Summable fun j ↦ ‖g j‖) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (S * T) := by
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖ := by
    simpa only [norm_mul] using Summable.mul_of_nonneg hfn hgn (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)
  have hprod : Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 := hprod_norm.of_norm
  have hval : ∑' p : ℕ × ℕ, f p.1 * g p.2 = S * T := by
    rw [← tsum_mul_tsum_of_summable_norm hfn hgn, hf.tsum_eq, hg.tsum_eq]
  rw [← hval]
  exact hprod.hasSum

private lemma hasSum_fin_prod {m : ℕ} {F : Fin m × ℕ × ℕ → ℂ} {V : Fin m → ℂ}
    (hV : ∀ r : Fin m, HasSum (fun qk : ℕ × ℕ ↦ F (r, qk)) (V r)) :
    HasSum F (∑ r : Fin m, V r) := by
  have hslice (r : Fin m) :
      HasSum (fun x : Fin m × ℕ × ℕ ↦ if x.1 = r then F x else 0) (V r) := by
    refine (Function.Injective.hasSum_iff (g := fun qk : ℕ × ℕ ↦ (r, qk))
      (fun _ _ h ↦ (Prod.mk.inj h).2) ?_).mp (by simpa [Function.comp_def] using hV r)
    rintro ⟨r', qk⟩ hnot
    have hne : r' ≠ r := fun heq ↦ hnot ⟨qk, by simp [heq]⟩
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin m))) fun r _ ↦ hslice r
  refine hsum.congr_fun fun x ↦ ?_
  simp

private lemma eval₂_pTerm_sum_piece {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    {s t : ℂ} (ht : t ≠ 0) {j : ℕ} (hj : j < m - 1) :
    let u : ℂ := s ^ m / t ^ n
    (s ^ j * t ^ (baseExpB m n j)) *
        ((((j : ℂ) + 1) + ((m : ℂ) - ((j : ℂ) + 1)) * u) / (1 - u) ^ 2) *
        (((baseCoeffC m n j : ℂ) + ((m : ℂ) - (baseCoeffC m n j : ℂ)) * t) / (1 - t) ^ 2) =
      ((((j + 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℂ) * s ^ j *
          t ^ (2 * (n : ℤ) - ceilL m n j).toNat +
        (((j + 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℂ) * s ^ j *
          t ^ (2 * (n : ℤ) + 1 - ceilL m n j).toNat +
        (((m - j - 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℂ) * s ^ (j + m) *
          t ^ ((n : ℤ) - ceilL m n j).toNat +
        (((m - j - 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℂ) * s ^ (j + m) *
          t ^ ((n : ℤ) + 1 - ceilL m n j).toNat) /
      ((1 - t) ^ 2 * (t ^ n - s ^ m) ^ 2) := by
  intro u
  have hne_last : j ≠ m - 1 := by omega
  have hB : baseExpB m n j = -ceilL m n j := by simp [baseExpB, hne_last]
  have hC : baseCoeffC m n j = kappaIdx m n j + 1 := by simp [baseCoeffC, hne_last]
  have hL_le : ceilL m n j ≤ n :=
    (ceilL_mono m n (by omega : (j : ℤ) ≤ (m : ℤ) - 2)).trans (ceilL_sub_two hn hmn).le
  have hpow1 : t ^ (-ceilL m n j) * t ^ (2 * n) = t ^ (2 * (n : ℤ) - ceilL m n j).toNat := by
    rw [← zpow_natCast t (2 * n), ← zpow_add₀ ht, ← zpow_natCast]
    congr 1
    omega
  have hpow2 : t ^ (-ceilL m n j) * t ^ (2 * n) * t =
      t ^ (2 * (n : ℤ) + 1 - ceilL m n j).toNat := by
    rw [hpow1, ← pow_succ]
    congr 1
    omega
  have hpow3 : t ^ (-ceilL m n j) * t ^ n = t ^ ((n : ℤ) - ceilL m n j).toNat := by
    rw [← zpow_natCast t n, ← zpow_add₀ ht, ← zpow_natCast]
    congr 1
    omega
  have hpow4 : t ^ (-ceilL m n j) * t ^ n * t = t ^ ((n : ℤ) + 1 - ceilL m n j).toNat := by
    rw [hpow3, ← pow_succ]
    congr 1
    omega
  have htn_ne : t ^ n ≠ 0 := pow_ne_zero n ht
  have hfrac : (((j : ℂ) + 1) + ((m : ℂ) - ((j : ℂ) + 1)) * u) / (1 - u) ^ 2 =
      (((j : ℂ) + 1) * t ^ (2 * n) + ((m : ℂ) - (j : ℂ) - 1) * s ^ m * t ^ n) /
        (t ^ n - s ^ m) ^ 2 := by
    have h1mu : 1 - u = (t ^ n - s ^ m) / t ^ n := by
      dsimp only [u]; field_simp [htn_ne]
    have hnum : ((j : ℂ) + 1) + ((m : ℂ) - ((j : ℂ) + 1)) * u =
        (((j : ℂ) + 1) * t ^ n + ((m : ℂ) - (j : ℂ) - 1) * s ^ m) / t ^ n := by
      dsimp only [u]; field_simp [htn_ne]; ring
    rw [h1mu, hnum, div_pow, div_div_div_eq]
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, pow_add]
    rw [h2n]
    by_cases hts : t ^ n - s ^ m = 0
    · simp [hts]
    · field_simp [htn_ne, hts]
  rw [hB, hC, hfrac, show s ^ (j + m) = s ^ j * s ^ m from pow_add s j m,
    ← hpow1, ← hpow2, ← hpow3, ← hpow4]
  rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, mul_comm ((t ^ n - s ^ m) ^ 2)]
  congr 1
  push_cast
  ring

/-! ### 3. Effective Bergman Kernel Formula and Almughrabi Representation -/

/-- Effective rational formula for the holomorphic factor `Complex.reinhardtHolomorphicFactor` on
`hartogsTriangle (m / n)` for coprime `0 < n < m`. -/
theorem reinhardtHolomorphicFactor_hartogsTriangle_rat {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {p : EuclideanSpace ℂ (Fin 2)}
    (hp : p ∈ hartogsTriangle ((m : ℝ) / n)) :
    Complex.reinhardtHolomorphicFactor (hartogsTriangle ((m : ℝ) / n)) p =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![p 0, p 1] (numPolyP m n) /
        ((m : ℂ) * (Real.pi : ℂ) ^ 2 * (1 - p 1) ^ 2 * (p 1 ^ n - p 0 ^ m) ^ 2) := by
  have hm : 0 < m := hn.trans hmn
  have hγ : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  let s : ℂ := p 0
  let t : ℂ := p 1
  have ht_pos : 0 < ‖t‖ := hartogsTriangle_coord1_norm_pos hp
  have ht_ne : t ≠ 0 := hartogsTriangle_coord1_ne_zero hp
  have ht_lt : ‖t‖ < 1 := (mem_hartogsTriangle_iff.mp hp).2
  have htn_ne : t ^ n ≠ 0 := pow_ne_zero n ht_ne
  let u : ℂ := s ^ m / t ^ n
  have hu_lt : ‖u‖ < 1 := by
    have hp1 := (mem_hartogsTriangle_iff.mp hp).1
    have hsm : ‖s‖ ^ m = (‖s‖ ^ ((m : ℝ) / n)) ^ n := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [← Real.rpow_natCast (‖s‖ ^ ((m : ℝ) / n)) n, ← Real.rpow_mul (norm_nonneg _),
        div_mul_cancel₀ _ hnR, Real.rpow_natCast]
    have hpow_lt : ‖s‖ ^ m < ‖t‖ ^ n := by
      rw [hsm]; exact pow_lt_pow_left₀ hp1 (Real.rpow_nonneg (norm_nonneg _) _) hn.ne'
    dsimp only [u]
    rw [norm_div, norm_pow, norm_pow]
    exact (div_lt_one (pow_pos ht_pos n)).mpr hpow_lt
  have hden := hartogsTriangle_rat_denom_ne_zero hm hn hp
  have h1mt : 1 - t ≠ 0 := hden.1
  have hts : t ^ n - s ^ m ≠ 0 := hden.2.1
  let e := allowableEquiv hm hn hcop
  let cden : ℂ := (m : ℂ) * (Real.pi : ℂ) ^ 2
  have hcden_ne : cden ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero))
  let F : Fin m × ℕ × ℕ → ℂ := fun x ↦
    Complex.laurentMonomial (e x).1 p /
      ((‖Complex.bergmanMonomial (hartogsTriangle ((m : ℝ) / n)) (e x)‖ ^ 2 : ℝ) : ℂ)
  have hF_eq (r : Fin m) (q k : ℕ) :
      F (r, q, k) =
        (s ^ r.1 * t ^ (baseExpB m n r.1) / cden) *
          ((((q : ℂ) * m + ((r.1 : ℂ) + 1)) * u ^ q) *
            (((k : ℂ) * m + (baseCoeffC m n r.1 : ℂ)) * t ^ k)) := by
    dsimp only [F]
    rw [norm_sq_bergmanMonomial_hartogsTriangle hγ (e (r, q, k)),
      Complex.laurentMonomial_apply, Fin.prod_univ_two]
    change (s ^ ((q * m + r.1 : ℕ) : ℤ) * t ^ (baseExpB m n r.1 - (q : ℤ) * n + (k : ℤ))) /
      (((Real.pi ^ 2 / ((((q * m + r.1 : ℕ) : ℝ) + 1) *
        ((((baseExpB m n r.1 - (q : ℤ) * n + (k : ℤ) : ℤ) : ℝ) + 1) +
          (((q * m + r.1 : ℕ) : ℝ) + 1) / ((m : ℝ) / n)))) : ℝ) : ℂ) = _
    have hlinZ : (n : ℤ) * (((q * m + r.1 : ℕ) : ℤ) + 1) +
        (m : ℤ) * (baseExpB m n r.1 - (q : ℤ) * n + (k : ℤ) + 1) =
        (k : ℤ) * m + baseCoeffC m n r.1 := by
      have hlin := baseExpB_linear_eq (n := n) hm r.2
      push_cast; linarith
    have hlinC : (baseExpB m n r.1 : ℂ) - (q : ℂ) * n + (k : ℂ) + 1 +
        ((q : ℂ) * m + (r.1 : ℂ) + 1) / ((m : ℂ) / n) =
        ((k : ℂ) * m + (baseCoeffC m n r.1 : ℂ)) / (m : ℂ) := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hlinC' : (n : ℂ) * ((q : ℂ) * m + (r.1 : ℂ) + 1) +
          (m : ℂ) * ((baseExpB m n r.1 : ℂ) - (q : ℂ) * n + (k : ℂ) + 1) =
          (k : ℂ) * m + (baseCoeffC m n r.1 : ℂ) := by
        have hcast := congrArg (Int.cast (R := ℂ)) hlinZ
        push_cast at hcast
        exact hcast
      field_simp [hmC, hnC]
      linear_combination hlinC'
    have hmon : s ^ ((q * m + r.1 : ℕ) : ℤ) * t ^ (baseExpB m n r.1 - (q : ℤ) * n + (k : ℤ)) =
        s ^ r.1 * t ^ (baseExpB m n r.1) * u ^ q * t ^ k := by
      rw [zpow_natCast, pow_add, pow_mul, zpow_add₀ ht_ne, zpow_sub₀ ht_ne, zpow_natCast,
        show ((q : ℤ) * n) = ((q * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, mul_comm q n,
        pow_mul]
      dsimp only [u]
      rw [div_pow]
      field_simp [pow_ne_zero q htn_ne]
      ring
    rw [hmon]
    push_cast
    rw [hlinC]
    dsimp only [cden]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hmC, hpiC]
    ring
  let V : ℕ → ℂ := fun r ↦
    (s ^ r * t ^ (baseExpB m n r) / cden) *
      ((((r : ℂ) + 1) + ((m : ℂ) - ((r : ℂ) + 1)) * u) / (1 - u) ^ 2) *
      (((baseCoeffC m n r : ℂ) + ((m : ℂ) - (baseCoeffC m n r : ℂ)) * t) / (1 - t) ^ 2)
  have hV_sum (r : Fin m) : HasSum (fun qk : ℕ × ℕ ↦ F (r, qk)) (V r.1) := by
    have hprod := hasSum_prod_mul_of_norm
      (hasSum_linear_geometric hu_lt (m : ℂ) ((r.1 : ℂ) + 1))
      (hasSum_linear_geometric ht_lt (m : ℂ) (baseCoeffC m n r.1 : ℂ))
      (summable_norm_linear_geometric hu_lt (m : ℂ) ((r.1 : ℂ) + 1))
      (summable_norm_linear_geometric ht_lt (m : ℂ) (baseCoeffC m n r.1 : ℂ))
    have hmul := hprod.mul_left (s ^ r.1 * t ^ (baseExpB m n r.1) / cden)
    have hsum_val : (s ^ r.1 * t ^ (baseExpB m n r.1) / cden) *
        ((((r.1 : ℂ) + 1) + ((m : ℂ) - ((r.1 : ℂ) + 1)) * u) / (1 - u) ^ 2 *
          (((baseCoeffC m n r.1 : ℂ) + ((m : ℂ) - (baseCoeffC m n r.1 : ℂ)) * t) /
            (1 - t) ^ 2)) = V r.1 := by
      dsimp only [V]; ring
    rw [← hsum_val]
    exact hmul.congr_fun fun qk ↦ hF_eq r qk.1 qk.2
  have hsum_F : HasSum F (∑ r : Fin m, V r.1) := hasSum_fin_prod hV_sum
  have htsum_eq : Complex.reinhardtHolomorphicFactor (hartogsTriangle ((m : ℝ) / n)) p =
      ∑ r : Fin m, V r.1 := by
    rw [Complex.reinhardtHolomorphicFactor_def, ← e.tsum_eq]
    exact hsum_F.tsum_eq
  rw [htsum_eq, numPolyP_eq_pTerm hn hmn hcop]
  conv_lhs =>
    rw [Fin.sum_univ_eq_sum_range V m, show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
  have hV_last : V (m - 1) =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm0 m n) /
        (cden * (1 - t) ^ 2 * (t ^ n - s ^ m) ^ 2) := by
    have hB : baseExpB m n (m - 1) = -(n : ℤ) := by simp [baseExpB]
    have hC : baseCoeffC m n (m - 1) = (m : ℤ) := by simp [baseCoeffC]
    have hm1 : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
      have : (m - 1) + 1 = m := by omega
      exact_mod_cast this
    have h1mu : 1 - u = (t ^ n - s ^ m) / t ^ n := by dsimp only [u]; field_simp [htn_ne]
    dsimp only [V]
    rw [hB, hC, hm1, h1mu, pTerm0_def]
    simp only [Int.cast_natCast, sub_self, zero_mul, add_zero, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Complex.coe_algebraMap,
      Complex.ofReal_pow, Complex.ofReal_natCast, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, show t ^ (-(n : ℤ)) = (t ^ n)⁻¹ by rw [zpow_neg, zpow_natCast]]
    field_simp [hcden_ne, h1mt, hts, htn_ne]
  have hV_init : ∑ j ∈ Finset.range (m - 1), V j =
      (MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm1 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm2 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm3 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm4 m n)) /
        (cden * (1 - t) ^ 2 * (t ^ n - s ^ m) ^ 2) := by
    have hpiece (j : ℕ) (hj : j ∈ Finset.range (m - 1)) :
        V j = ((((j + 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℂ) * s ^ j *
            t ^ (2 * (n : ℤ) - ceilL m n j).toNat +
          (((j + 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℂ) * s ^ j *
            t ^ (2 * (n : ℤ) + 1 - ceilL m n j).toNat +
          (((m - j - 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℂ) * s ^ (j + m) *
            t ^ ((n : ℤ) - ceilL m n j).toNat +
          (((m - j - 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℂ) * s ^ (j + m) *
            t ^ ((n : ℤ) + 1 - ceilL m n j).toNat) /
          (cden * (1 - t) ^ 2 * (t ^ n - s ^ m) ^ 2) := by
      have hstep := eval₂_pTerm_sum_piece (s := s) hn hmn ht_ne (Finset.mem_range.mp hj)
      dsimp only [V]
      have hlhs :
          (s ^ j * t ^ (baseExpB m n j) / cden) *
            ((((j : ℂ) + 1) + ((m : ℂ) - ((j : ℂ) + 1)) * u) / (1 - u) ^ 2) *
            (((baseCoeffC m n j : ℂ) + ((m : ℂ) - (baseCoeffC m n j : ℂ)) * t) / (1 - t) ^ 2) =
          ((s ^ j * t ^ (baseExpB m n j)) *
            ((((j : ℂ) + 1) + ((m : ℂ) - ((j : ℂ) + 1)) * u) / (1 - u) ^ 2) *
            (((baseCoeffC m n j : ℂ) + ((m : ℂ) - (baseCoeffC m n j : ℂ)) * t) / (1 - t) ^ 2)) /
            cden := by ring
      rw [hlhs, hstep, div_div]
      congr 1; ring
    rw [Finset.sum_congr rfl hpiece, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [pTerm1_def, pTerm2_def, pTerm3_def, pTerm4_def]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Complex.coe_algebraMap,
      Complex.ofReal_intCast, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hV_last, hV_init, ← add_div]
  simp only [MvPolynomial.eval₂_add, cden]
  congr 1
  ring

/-- **Effective Bergman kernel formula on rational Hartogs triangles**: for coprime `0 < n < m`
and `z, w ∈ hartogsTriangle (m / n)`, setting `s = z 0 * conj (w 0)` and `t = z 1 * conj (w 1)`,
`K_{m/n}(z, w) = P_{m,n}(s, t) / (m * π² * (1 - t)² * (tⁿ - sᵐ)²)`. -/
theorem bergmanKernel_hartogsTriangle_rat {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle ((m : ℝ) / n)) (hw : w ∈ hartogsTriangle ((m : ℝ) / n)) :
    let s : ℂ := z 0 * conj (w 0)
    let t : ℂ := z 1 * conj (w 1)
    Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (numPolyP m n) /
        ((m : ℂ) * (Real.pi : ℂ) ^ 2 * (1 - t) ^ 2 * (t ^ n - s ^ m) ^ 2) := by
  have hγ : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr (hn.trans hmn)) (Nat.cast_pos.mpr hn)
  rw [bergmanKernel_hartogsTriangle_eq_reinhardtHolomorphicFactor hγ hz hw,
    reinhardtHolomorphicFactor_hartogsTriangle_rat hn hmn hcop
      (reinhardtProdMap_mem_hartogsTriangle hγ hz hw)]
  simp only [Complex.reinhardtProdMap_apply]

/-- Five-term explicit decomposition of the Bergman kernel on `hartogsTriangle (m / n)` for coprime
`0 < n < m`. -/
theorem bergmanKernel_hartogsTriangle_rat_five_terms {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle ((m : ℝ) / n)) (hw : w ∈ hartogsTriangle ((m : ℝ) / n)) :
    let s : ℂ := z 0 * conj (w 0)
    let t : ℂ := z 1 * conj (w 1)
    Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w =
      (MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm0 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm1 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm2 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm3 m n) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (pTerm4 m n)) /
      ((m : ℂ) * (Real.pi : ℂ) ^ 2 * (1 - t) ^ 2 * (t ^ n - s ^ m) ^ 2) := by
  dsimp only
  rw [bergmanKernel_hartogsTriangle_rat hn hmn hcop hz hw, numPolyP_eq_pTerm hn hmn hcop]
  simp only [MvPolynomial.eval₂_add]

/-- Finite-box Almughrabi formula for the Bergman kernel on `hartogsTriangle (m / n)` over
`0 ≤ β₁ ≤ 2m - 2` and `0 ≤ β₂ ≤ 2n`. -/
theorem bergmanKernel_hartogsTriangle_rat_almughrabi {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle ((m : ℝ) / n)) (hw : w ∈ hartogsTriangle ((m : ℝ) / n)) :
    let s : ℂ := z 0 * conj (w 0)
    let t : ℂ := z 1 * conj (w 1)
    Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w =
      (∑ β₁ ∈ Finset.Icc 0 (2 * m - 2), ∑ β₂ ∈ Finset.Icc 0 (2 * n),
        ((coeffC m n β₁ β₂ : ℤ) : ℂ) * s ^ β₁ * t ^ β₂) /
      ((Real.pi : ℂ) ^ 2 * (m : ℂ) * (t ^ n - s ^ m) ^ 2 * (1 - t) ^ 2) := by
  have hm : 0 < m := hn.trans hmn
  dsimp only
  rw [bergmanKernel_hartogsTriangle_rat hn hmn hcop hz hw, eval₂_complex_numPolyP]
  have hIcc1 : Finset.Icc 0 (2 * m - 2) = Finset.range (2 * m - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hIcc2 : Finset.Icc 0 (2 * n) = Finset.range (2 * n + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc1, hIcc2]
  congr 1
  ring

/-- Infinite-lattice (`ℤ × ℤ`) Almughrabi formula for the Bergman kernel on
`hartogsTriangle (m / n)` in terms of the tent function `coeffD`. -/
theorem bergmanKernel_hartogsTriangle_rat_almughrabi_tsum {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle ((m : ℝ) / n)) (hw : w ∈ hartogsTriangle ((m : ℝ) / n)) :
    let s : ℂ := z 0 * conj (w 0)
    let t : ℂ := z 1 * conj (w 1)
    Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w =
      ∑' β : ℤ × ℤ,
        (((coeffD m β.1 * coeffD m ((m : ℤ) * β.2 + n * β.1 + m + n - 1 - 2 * m * n) : ℤ) : ℂ) *
          s ^ β.1 * t ^ β.2) /
        ((Real.pi : ℂ) ^ 2 * (m : ℂ) * (t ^ n - s ^ m) ^ 2 * (1 - t) ^ 2) := by
  have hm : 0 < m := hn.trans hmn
  intro s t
  let D : ℂ := (Real.pi : ℂ) ^ 2 * (m : ℂ) * (t ^ n - s ^ m) ^ 2 * (1 - t) ^ 2
  let S : Finset (ℤ × ℤ) := Finset.Icc 0 (2 * (m : ℤ) - 2) ×ˢ Finset.Icc 0 (2 * (n : ℤ))
  have hzero : ∀ β : ℤ × ℤ, β ∉ S →
      (((coeffD m β.1 * coeffD m ((m : ℤ) * β.2 + n * β.1 + m + n - 1 - 2 * m * n) : ℤ) : ℂ) *
        s ^ β.1 * t ^ β.2) / D = 0 := by
    intro ⟨β₁, β₂⟩ hnot
    have hc0 : coeffC m n β₁ β₂ = 0 := by
      by_contra hne
      have hb := coeffC_ne_zero_bounds hne
      exact hnot (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩,
        Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩)
    have hd0 : coeffD m β₁ * coeffD m ((m : ℤ) * β₂ + n * β₁ + m + n - 1 - 2 * m * n) = 0 := by
      simpa [coeffC_def, kappaPair_def] using hc0
    rw [hd0, Int.cast_zero, zero_mul, zero_mul, zero_div]
  rw [tsum_eq_sum hzero, ← Finset.sum_div, Finset.sum_product,
    bergmanKernel_hartogsTriangle_rat_almughrabi hn hmn hcop hz hw]
  congr 1
  have hcast1 : ((2 * m - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 := by omega
  have hcast2 : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by omega
  refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
    (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Int.natCast_nonneg k, by have := Finset.mem_Icc.mp hk; omega⟩))
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun b hb ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hb
      exact ⟨b.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
        Int.toNat_of_nonneg hb.1⟩)
    (fun k _ ↦ ?_)
  refine Finset.sum_nbij (fun l : ℕ ↦ (l : ℤ))
    (fun l hl ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Int.natCast_nonneg l, by have := Finset.mem_Icc.mp hl; omega⟩))
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun b hb ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hb
      exact ⟨b.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
        Int.toNat_of_nonneg hb.1⟩)
    (fun l _ ↦ ?_)
  rw [coeffC_def, kappaPair_def, zpow_natCast, zpow_natCast]

/-! ### 4. Zero-Set Reduction to `numPolyP` and `diagPolyQ` -/

/-- For coprime `0 < n < m` and `p ∈ hartogsTriangle (m / n)`, the holomorphic Bergman factor
`k_{m/n}(p)` vanishes if and only if `P_{m,n}(p 0, p 1) = 0`. -/
theorem reinhardtHolomorphicFactor_hartogsTriangle_rat_eq_zero_iff {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n) {p : EuclideanSpace ℂ (Fin 2)}
    (hp : p ∈ hartogsTriangle ((m : ℝ) / n)) :
    Complex.reinhardtHolomorphicFactor (hartogsTriangle ((m : ℝ) / n)) p = 0 ↔
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![p 0, p 1] (numPolyP m n) = 0 := by
  rw [reinhardtHolomorphicFactor_hartogsTriangle_rat hn hmn hcop hp, div_eq_zero_iff]
  exact or_iff_left (hartogsTriangle_rat_denom_ne_zero (hn.trans hmn) hn hp).2.2

/-- Diagonal zero-set equivalence: on the oblique punctured disc `obliquePuncturedDisc`, zeros of
the holomorphic Bergman factor `k_{m/n}` correspond exactly to roots of `diagPolyQ m n` in the
punctured unit disc `0 < ‖s‖ ∧ ‖s‖ < 1`. -/
theorem reinhardtHolomorphicFactor_hartogsTriangle_rat_diag_eq_zero_iff {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n) {p : EuclideanSpace ℂ (Fin 2)}
    (hp : p ∈ obliquePuncturedDisc) :
    Complex.reinhardtHolomorphicFactor (hartogsTriangle ((m : ℝ) / n)) p = 0 ↔
      (0 < ‖p 0‖ ∧ ‖p 0‖ < 1) ∧ ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot (p 0) := by
  have hγ1 : (1 : ℝ) < (m : ℝ) / n := by
    rw [one_lt_div (Nat.cast_pos.mpr hn)]
    exact_mod_cast hmn
  have hp_mem : p ∈ hartogsTriangle ((m : ℝ) / n) :=
    obliquePuncturedDisc_subset_hartogsTriangle hγ1 hp
  have hp' := mem_obliquePuncturedDisc_iff.mp hp
  have hs_ne : p 0 ≠ 0 := by simpa using hp'.2.2
  have hs_pos : 0 < ‖p 0‖ := norm_pos_iff.mpr hs_ne
  have hs_lt : ‖p 0‖ < 1 := by simpa [Metric.mem_ball] using hp'.2.1
  rw [reinhardtHolomorphicFactor_hartogsTriangle_rat_eq_zero_iff hn hmn hcop hp_mem,
    ← hp'.1, eval₂_complex_self_numPolyP_eq_zero_iff hn hmn hcop hs_ne]
  exact ⟨fun h ↦ ⟨⟨hs_pos, hs_lt⟩, h⟩, fun h ↦ h.2⟩

/-- Any root `s` of `diagPolyQ m n` in the punctured unit disc `0 < ‖s‖ < 1` produces an interior
zero `(z, w) ∈ ℍ_{m/n} × ℍ_{m/n}` of the Bergman kernel `K_{m/n}`. -/
theorem exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n) {s : ℂ} (hs_pos : 0 < ‖s‖) (hs_lt : ‖s‖ < 1)
    (hroot : ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot s) :
    ∃ z ∈ hartogsTriangle ((m : ℝ) / n), ∃ w ∈ hartogsTriangle ((m : ℝ) / n),
      Complex.bergmanKernel volume (hartogsTriangle ((m : ℝ) / n)) z w = 0 := by
  have hγ : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr (hn.trans hmn)) (Nat.cast_pos.mpr hn)
  have hγ1 : (1 : ℝ) < (m : ℝ) / n := by
    rw [one_lt_div (Nat.cast_pos.mpr hn)]
    exact_mod_cast hmn
  let p : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![s, s]
  have hp_diag : p ∈ obliquePuncturedDisc := by
    rw [mem_obliquePuncturedDisc_iff]
    refine ⟨rfl, ?_, ?_⟩
    · simpa [p, Metric.mem_ball] using hs_lt
    · simpa [p] using norm_pos_iff.mp hs_pos
  have hp_mem : p ∈ hartogsTriangle ((m : ℝ) / n) :=
    obliquePuncturedDisc_subset_hartogsTriangle hγ1 hp_diag
  rw [exists_bergmanKernel_hartogsTriangle_eq_zero_iff hγ]
  refine ⟨p, hp_mem, (reinhardtHolomorphicFactor_hartogsTriangle_rat_diag_eq_zero_iff
    hn hmn hcop hp_diag).mpr ⟨⟨hs_pos, hs_lt⟩, ?_⟩⟩
  simpa [p] using hroot

/-! ### 5. Concrete Non-Vacuity Witness at `γ = 3 / 2` -/

/-- Concrete non-vacuity witness for `bergmanKernel_hartogsTriangle_rat` at `m = 3`, `n = 2`:
at `z = w = (1/2, 1/2) ∈ hartogsTriangle (3/2)`, the Bergman kernel equals `1024 / (27 * π²)`,
and `hartogsTriangle (3/2)` admits an interior Bergman kernel zero. -/
theorem bergmanKernel_hartogsTriangle_three_halves_witness :
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
    z ∈ hartogsTriangle ((3 : ℝ) / 2) ∧
      Complex.bergmanKernel volume (hartogsTriangle ((3 : ℝ) / 2)) z z =
        1024 / (27 * (Real.pi : ℂ) ^ 2) ∧
      ∃ a ∈ hartogsTriangle ((3 : ℝ) / 2), ∃ b ∈ hartogsTriangle ((3 : ℝ) / 2),
        Complex.bergmanKernel volume (hartogsTriangle ((3 : ℝ) / 2)) a b = 0 := by
  intro z
  have hz_diag : z ∈ obliquePuncturedDisc := by
    rw [mem_obliquePuncturedDisc_iff]
    refine ⟨rfl, ?_, ?_⟩
    · simp [z, Metric.mem_ball]; norm_num
    · simp [z]
  have hz_mem : z ∈ hartogsTriangle ((3 : ℝ) / 2) :=
    obliquePuncturedDisc_subset_hartogsTriangle (by norm_num : (1 : ℝ) < (3 : ℝ) / 2) hz_diag
  have hk_val : Complex.bergmanKernel volume (hartogsTriangle ((3 : ℝ) / 2)) z z =
      1024 / (27 * (Real.pi : ℂ) ^ 2) := by
    have hK := bergmanKernel_hartogsTriangle_rat (m := 3) (n := 2) (by decide) (by decide)
      (by decide) hz_mem hz_mem
    dsimp only at hK
    have hst : z 0 * conj (z 0) = (1 / 4 : ℂ) ∧ z 1 * conj (z 1) = (1 / 4 : ℂ) := by
      have hconj : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        simpa using Complex.conj_ofReal (1 / 2 : ℝ)
      refine ⟨?_, ?_⟩
      · change (1 / 2 : ℂ) * conj (1 / 2 : ℂ) = 1 / 4; rw [hconj]; norm_num
      · change (1 / 2 : ℂ) * conj (1 / 2 : ℂ) = 1 / 4; rw [hconj]; norm_num
    have hcast : ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
    rw [hcast, hst.1, hst.2] at hK
    rw [hK, eval₂_complex_self_numPolyP (m := 3) (n := 2) (by decide) (by decide) (by decide),
      diagPolyQ_three_two]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Nat.reduceMul, Nat.reduceSub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
    push_cast
    field_simp [hpi]
    norm_num
  have hzero : ∃ a ∈ hartogsTriangle ((3 : ℝ) / 2), ∃ b ∈ hartogsTriangle ((3 : ℝ) / 2),
      Complex.bergmanKernel volume (hartogsTriangle ((3 : ℝ) / 2)) a b = 0 := by
    obtain ⟨s, hs, hroot⟩ := numPolyP_witness_three_two.2.2.2.2.2.2.2.1
    have hs_lt : ‖s‖ < 1 := by simpa [Metric.mem_ball] using hs.1
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr (by simpa using hs.2)
    simpa only [Nat.cast_ofNat] using
      exists_bergmanKernel_hartogsTriangle_rat_eq_zero_of_diagPolyQ_root (m := 3) (n := 2)
        (by decide) (by decide) (by decide) hs_pos hs_lt hroot
  exact ⟨hz_mem, hk_val, hzero⟩

end Papers.arxiv_2505_20489
