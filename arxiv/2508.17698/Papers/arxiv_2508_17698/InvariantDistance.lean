module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kojin, Shuhei Kuwahara, Michio Seto,
   "Indefinite structure of the Bergman kernel on the open unit disk", arXiv:2508.17698 (v1),
   https://arxiv.org/abs/2508.17698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17698.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic

import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.Herglotz
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Invariant Distance and the Bergman–Schur Class on the Open Unit Disk

Formalizes Section 2 of Kenta Kojin, Shuhei Kuwahara, and Michio Seto, *Indefinite structure of
the Bergman kernel on the open unit disk* (`arXiv:2508.17698v1`,
`seto_20250822_arxiv.tex`, lines 206–334):

- The Bergman invariant distance `bergmanDist`
  ($\rho(\lambda, \mu) = \sqrt{1 - |k(\lambda, \mu)|^2 / (k(\lambda, \lambda) k(\mu, \mu))}$),
  its closed form $\sqrt{2 X^2 - X^4}$ in terms of the pseudo-hyperbolic expression
  $X = |(\lambda - \mu) / (1 - \overline{\mu}\lambda)|$, the triangle inequality on $\mathbb{D}$,
  and the metric space carrier `BergmanDisk`.
- Holomorphic disk automorphisms `IsDiskAutomorphism`, the Schur class `schurClass`
  ($\mathcal{S}$), unimodular constants `IsUnimodularConstOnDisk`, invariance of `bergmanDist`
  under disk automorphisms, and the Schwarz–Pick contraction and isometry rigidity for
  `bergmanDist`.
- The two-point kernel identity relating $1 - \rho(\lambda, \mu)^2$ to `phiMap` and `kInner`,
  the determinant formula `det_bergmanPickMatrix`, and the positivity characterization of the
  $2 \times 2$ Pick matrix `bergmanPickMatrix` ($M_\Phi$).
- Positive semidefiniteness of the Szegő–Pick kernel for every $f \in \mathcal{S}$, the classes
  `bergmanSchurClass` ($\mathcal{S}_B$) and `invSchurClass` ($\mathcal{S}^{-1}$), and the
  decomposition $\mathcal{S}_B = \mathcal{S} \cup \mathcal{S}^{-1}$ together with strict
  properness witnesses.

## Main declarations

* `bergmanDist`, `bergmanDist_eq_sqrt_norm`,
  `bergmanDist_eq_sqrt_pseudoHyperbolic`, `bergmanDist_sq`,
  `bergmanDist_triangle`, `BergmanDisk`: invariant distance
  $\rho$ on $\mathbb{D}$ and its `MetricSpace` structure.
* `IsDiskAutomorphism`, `isDiskAutomorphism_iff_standard`,
  `bergmanDist_map_eq_of_isDiskAutomorphism`: disk automorphisms and
  $\rho$-invariance.
* `schurClass`, `IsUnimodularConstOnDisk`,
  `bergmanDist_apply_le_of_mem_schurClass`,
  `bergmanDist_isometry_iff_isDiskAutomorphism`: Schur class $\mathcal{S}$ and
  Schwarz–Pick contraction and rigidity for $\rho$.
* `one_sub_bergmanDist_sq`, `det_bergmanPickMatrix`,
  `bergmanPickMatrix_posSemidef_iff`: Pick matrix determinant and positivity
  criterion.
* `posSemidef_szegoPickKernel_of_mem_schurClass`,
  `bergmanSchurClass`, `invSchurClass`,
  `bergmanSchurClass_eq_schurClass_union_invSchurClass`: Szegő–Pick kernel
  positivity and exact characterization $\mathcal{S}_B = \mathcal{S} \cup \mathcal{S}^{-1}$.

## Source correspondence

* Section 2, lines 207–217 & : `bergmanDist`, `bergmanDist_eq_sqrt_norm`,
  `bergmanDist_eq_sqrt_pseudoHyperbolic`, `bergmanDist_triangle`, `BergmanDisk`,
  `bergmanDist_map_eq_of_isDiskAutomorphism`.
* Section 2, lines 218–245 & : `schurClass`, `IsUnimodularConstOnDisk`,
  `IsDiskAutomorphism`, `bergmanDist_apply_le_of_mem_schurClass`,
  `bergmanDist_isometry_iff_isDiskAutomorphism`.
* Section 2, lines 249–281,  & : `one_sub_bergmanDist_sq`,
  `det_bergmanPickMatrix`, `bergmanPickMatrix_posSemidef_iff`.
* Section 2, lines 285–332 & : `posSemidef_szegoPickKernel_of_mem_schurClass`,
  `bergmanSchurClass`, `invSchurClass`, `bergmanSchurClass_eq_schurClass_union_invSchurClass`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2508_17698

/-! ### Invariant Distance $\rho$ on $\mathbb{D}$ -/

/-- The invariant distance
$\rho(\lambda, \mu) = \sqrt{1 - \frac{|k(\lambda, \mu)|^2}{k(\lambda, \lambda) k(\mu, \mu)}}$
associated with the Bergman kernel on the open unit disk $\mathbb{D}$. -/
def bergmanDist (lam mu : ℂ) : ℝ :=
  Real.sqrt
    (1 - ‖bergmanKernelDisk lam mu‖ ^ 2 /
      ((bergmanKernelDisk lam lam).re * (bergmanKernelDisk mu mu).re))

/-- Definitional expansion of `bergmanDist`. -/
theorem bergmanDist_def (lam mu : ℂ) :
    bergmanDist lam mu =
      Real.sqrt
        (1 - ‖bergmanKernelDisk lam mu‖ ^ 2 /
          ((bergmanKernelDisk lam lam).re * (bergmanKernelDisk mu mu).re)) := by
  rfl

/-- `bergmanDist` is nonnegative for all complex arguments. -/
theorem bergmanDist_nonneg (lam mu : ℂ) : 0 ≤ bergmanDist lam mu :=
  Real.sqrt_nonneg _

/-- `bergmanDist` is symmetric in its two arguments. -/
theorem bergmanDist_comm (lam mu : ℂ) : bergmanDist lam mu = bergmanDist mu lam := by
  rw [bergmanDist_def, bergmanDist_def, ← bergmanKernelDisk_conj_symm mu lam, norm_conj,
    mul_comm (bergmanKernelDisk lam lam).re]

private lemma bergmanKernel_ratio_eq_one_sub_pseudoHyperbolicExpr_sq {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    ‖bergmanKernelDisk lam mu‖ ^ 2 /
        ((bergmanKernelDisk lam lam).re * (bergmanKernelDisk mu mu).re) =
      (1 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2) ^ 2 := by
  have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hmu_lt : ‖mu‖ < 1 := mem_ball_zero_iff.mp hmu
  have ha : 0 < 1 - ‖lam‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hlam_lt
  have hb : 0 < 1 - ‖mu‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hmu_lt
  have hden : 0 < ‖1 - conj mu * lam‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hlam_lt.le hmu_lt
  have hklam : (bergmanKernelDisk lam lam).re = ((1 - ‖lam‖ ^ 2) ^ 2)⁻¹ := by
    rw [bergmanKernelDisk_self, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hkmu : (bergmanKernelDisk mu mu).re = ((1 - ‖mu‖ ^ 2) ^ 2)⁻¹ := by
    rw [bergmanKernelDisk_self, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hklm : ‖bergmanKernelDisk lam mu‖ ^ 2 = (‖1 - conj mu * lam‖ ^ 4)⁻¹ := by
    rw [bergmanKernelDisk_def, norm_inv, norm_pow, inv_pow]
    ring
  have hpoinc := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub lam mu
  rw [hklm, hklam, hkmu, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
  have h1 : 1 - (‖lam - mu‖ / ‖1 - conj mu * lam‖) ^ 2 =
      ((1 - ‖lam‖ ^ 2) * (1 - ‖mu‖ ^ 2)) / ‖1 - conj mu * lam‖ ^ 2 := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 hden.ne'), hpoinc]
  rw [h1]
  field_simp [ha.ne', hb.ne', hden.ne']

/-- Explicit pseudo-hyperbolic formula for `bergmanDist` on $\mathbb{D}$:
$\rho(\lambda, \mu) = \sqrt{2 X^2 - X^4}$ with $X = `TauCeti.pseudoHyperbolicExpr` \lambda \mu$. -/
theorem bergmanDist_eq_sqrt_pseudoHyperbolic {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    bergmanDist lam mu =
      Real.sqrt
        (2 * TauCeti.pseudoHyperbolicExpr lam mu ^ 2 -
          TauCeti.pseudoHyperbolicExpr lam mu ^ 4) := by
  rw [bergmanDist_def, bergmanKernel_ratio_eq_one_sub_pseudoHyperbolicExpr_sq hlam hmu]
  congr 1
  ring

/-- Explicit norm formula for `bergmanDist` on $\mathbb{D}$:
$\rho(\lambda, \mu) = \sqrt{2 \left|\frac{\lambda - \mu}{1 - \overline{\mu}\lambda}\right|^2 -
\left|\frac{\lambda - \mu}{1 - \overline{\mu}\lambda}\right|^4}$. -/
theorem bergmanDist_eq_sqrt_norm {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    bergmanDist lam mu =
      Real.sqrt
        (2 * ‖(lam - mu) / (1 - conj mu * lam)‖ ^ 2 -
          ‖(lam - mu) / (1 - conj mu * lam)‖ ^ 4) := by
  rw [bergmanDist_eq_sqrt_pseudoHyperbolic hlam hmu, TauCeti.pseudoHyperbolicExpr_def]

/-- Squared invariant distance identity on $\mathbb{D}$:
$\rho(\lambda, \mu)^2 = 2 X^2 - X^4$ where $X = `TauCeti.pseudoHyperbolicExpr` \lambda \mu$. -/
theorem bergmanDist_sq {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    bergmanDist lam mu ^ 2 =
      2 * TauCeti.pseudoHyperbolicExpr lam mu ^ 2 -
        TauCeti.pseudoHyperbolicExpr lam mu ^ 4 := by
  have hlt : TauCeti.pseudoHyperbolicExpr lam mu < 1 :=
    TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam hmu
  have hnn : 0 ≤ TauCeti.pseudoHyperbolicExpr lam mu :=
    TauCeti.pseudoHyperbolicExpr_nonneg lam mu
  rw [bergmanDist_eq_sqrt_pseudoHyperbolic hlam hmu]
  refine Real.sq_sqrt ?_
  have h2 : 0 ≤ 2 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (TauCeti.pseudoHyperbolicExpr lam mu)) h2]

/-- On the open unit disk $\mathbb{D}$, `bergmanDist` is strictly bounded above by $1$. -/
theorem bergmanDist_lt_one {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    bergmanDist lam mu < 1 := by
  have hlt : TauCeti.pseudoHyperbolicExpr lam mu < 1 :=
    TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam hmu
  have hnn : 0 ≤ TauCeti.pseudoHyperbolicExpr lam mu :=
    TauCeti.pseudoHyperbolicExpr_nonneg lam mu
  have hsq : bergmanDist lam mu ^ 2 < 1 ^ 2 := by
    rw [bergmanDist_sq hlam hmu]
    have hpos : 0 < (1 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2) ^ 2 :=
      sq_pos_of_pos (by nlinarith)
    linarith
  exact (sq_lt_sq₀ (bergmanDist_nonneg lam mu) zero_le_one).mp hsq

/-- On the open unit disk $\mathbb{D}$, `bergmanDist` vanishes if and only if the two points
coincide. -/
theorem bergmanDist_eq_zero_iff {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    bergmanDist lam mu = 0 ↔ lam = mu := by
  have hlt : TauCeti.pseudoHyperbolicExpr lam mu < 1 :=
    TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam hmu
  have hnn : 0 ≤ TauCeti.pseudoHyperbolicExpr lam mu :=
    TauCeti.pseudoHyperbolicExpr_nonneg lam mu
  rw [← sq_eq_zero_iff, bergmanDist_sq hlam hmu,
    show 2 * TauCeti.pseudoHyperbolicExpr lam mu ^ 2 - TauCeti.pseudoHyperbolicExpr lam mu ^ 4 =
      TauCeti.pseudoHyperbolicExpr lam mu ^ 2 *
        (2 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2) by ring,
    mul_eq_zero, or_iff_left (by nlinarith), sq_eq_zero_iff]
  exact TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hlam hmu

@[simp]
theorem bergmanDist_self {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    bergmanDist lam lam = 0 :=
  (bergmanDist_eq_zero_iff hlam hlam).mpr rfl

/-- Order equivalence between `bergmanDist` and `TauCeti.pseudoHyperbolicExpr` on $\mathbb{D}$,
reflecting strict monotonicity of $t \mapsto \sqrt{2 t^2 - t^4}$ on $[0, 1)$. -/
theorem bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le {lam₁ mu₁ lam₂ mu₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hmu₁ : mu₁ ∈ ball (0 : ℂ) 1)
    (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hmu₂ : mu₂ ∈ ball (0 : ℂ) 1) :
    bergmanDist lam₁ mu₁ ≤ bergmanDist lam₂ mu₂ ↔
      TauCeti.pseudoHyperbolicExpr lam₁ mu₁ ≤ TauCeti.pseudoHyperbolicExpr lam₂ mu₂ := by
  set X₁ := TauCeti.pseudoHyperbolicExpr lam₁ mu₁
  set X₂ := TauCeti.pseudoHyperbolicExpr lam₂ mu₂
  have hX₁_nn : 0 ≤ X₁ := TauCeti.pseudoHyperbolicExpr_nonneg lam₁ mu₁
  have hX₂_nn : 0 ≤ X₂ := TauCeti.pseudoHyperbolicExpr_nonneg lam₂ mu₂
  have hX₁_lt : X₁ < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam₁ hmu₁
  have hX₂_lt : X₂ < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam₂ hmu₂
  rw [← sq_le_sq₀ (bergmanDist_nonneg lam₁ mu₁) (bergmanDist_nonneg lam₂ mu₂),
    bergmanDist_sq hlam₁ hmu₁, bergmanDist_sq hlam₂ hmu₂]
  have hpos : 0 < 2 - X₁ ^ 2 - X₂ ^ 2 := by nlinarith
  have hfac : (2 * X₂ ^ 2 - X₂ ^ 4) - (2 * X₁ ^ 2 - X₁ ^ 4) =
      (X₂ ^ 2 - X₁ ^ 2) * (2 - X₁ ^ 2 - X₂ ^ 2) := by ring
  constructor
  · intro hle
    have hsub : 0 ≤ (X₂ ^ 2 - X₁ ^ 2) * (2 - X₁ ^ 2 - X₂ ^ 2) := by linarith
    have hsq : X₁ ^ 2 ≤ X₂ ^ 2 := by nlinarith
    exact (sq_le_sq₀ hX₁_nn hX₂_nn).mp hsq
  · intro hle
    have hsq : X₁ ^ 2 ≤ X₂ ^ 2 := (sq_le_sq₀ hX₁_nn hX₂_nn).mpr hle
    have hsub : 0 ≤ (X₂ ^ 2 - X₁ ^ 2) * (2 - X₁ ^ 2 - X₂ ^ 2) :=
      mul_nonneg (by linarith) hpos.le
    linarith

/-- Equality equivalence between `bergmanDist` and `TauCeti.pseudoHyperbolicExpr` on
$\mathbb{D}$. -/
theorem bergmanDist_eq_bergmanDist_iff_pseudoHyperbolicExpr_eq {lam₁ mu₁ lam₂ mu₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hmu₁ : mu₁ ∈ ball (0 : ℂ) 1)
    (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1) (hmu₂ : mu₂ ∈ ball (0 : ℂ) 1) :
    bergmanDist lam₁ mu₁ = bergmanDist lam₂ mu₂ ↔
      TauCeti.pseudoHyperbolicExpr lam₁ mu₁ = TauCeti.pseudoHyperbolicExpr lam₂ mu₂ := by
  rw [le_antisymm_iff, le_antisymm_iff,
    bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le hlam₁ hmu₁ hlam₂ hmu₂,
    bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le hlam₂ hmu₂ hlam₁ hmu₁]

private lemma mul_sqrt_two_sub_sq_mono {u v : ℝ} (hu₀ : 0 ≤ u) (hv₁ : v ≤ 1) (huv : u ≤ v) :
    u * Real.sqrt (2 - u ^ 2) ≤ v * Real.sqrt (2 - v ^ 2) := by
  have hv₀ : 0 ≤ v := hu₀.trans huv
  have hu₂ : 0 ≤ 2 - u ^ 2 := by nlinarith
  have hv₂ : 0 ≤ 2 - v ^ 2 := by nlinarith
  have hL : 0 ≤ u * Real.sqrt (2 - u ^ 2) := mul_nonneg hu₀ (Real.sqrt_nonneg _)
  have hR : 0 ≤ v * Real.sqrt (2 - v ^ 2) := mul_nonneg hv₀ (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ hL hR, mul_pow, mul_pow, Real.sq_sqrt hu₂, Real.sq_sqrt hv₂]
  have hsq : u ^ 2 ≤ v ^ 2 := (sq_le_sq₀ hu₀ hv₀).mpr huv
  have hsum : 0 ≤ 2 - u ^ 2 - v ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) hsum]

private lemma subadditive_mul_sqrt_two_sub_sq {a b c : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hc₀ : 0 ≤ c) (hcab : c ≤ a + b) :
    c * Real.sqrt (2 - c ^ 2) ≤ a * Real.sqrt (2 - a ^ 2) + b * Real.sqrt (2 - b ^ 2) := by
  by_cases hmax : c ≤ max a b
  · rcases le_max_iff.mp hmax with hca | hcb
    · have h1 := mul_sqrt_two_sub_sq_mono hc₀ ha₁ hca
      have h2 : 0 ≤ b * Real.sqrt (2 - b ^ 2) := mul_nonneg hb₀ (Real.sqrt_nonneg _)
      linarith
    · have h1 := mul_sqrt_two_sub_sq_mono hc₀ hb₁ hcb
      have h2 : 0 ≤ a * Real.sqrt (2 - a ^ 2) := mul_nonneg ha₀ (Real.sqrt_nonneg _)
      linarith
  · push Not at hmax
    obtain ⟨hac, hbc⟩ := max_lt_iff.mp hmax
    have hsq_a : a ^ 2 ≤ c ^ 2 := (sq_le_sq₀ ha₀ hc₀).mpr hac.le
    have hsq_b : b ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hb₀ hc₀).mpr hbc.le
    have hsqrt_a : Real.sqrt (2 - c ^ 2) ≤ Real.sqrt (2 - a ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt_b : Real.sqrt (2 - c ^ 2) ≤ Real.sqrt (2 - b ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    calc
      c * Real.sqrt (2 - c ^ 2)
          ≤ (a + b) * Real.sqrt (2 - c ^ 2) :=
            mul_le_mul_of_nonneg_right hcab (Real.sqrt_nonneg _)
      _ = a * Real.sqrt (2 - c ^ 2) + b * Real.sqrt (2 - c ^ 2) := add_mul a b _
      _ ≤ a * Real.sqrt (2 - a ^ 2) + b * Real.sqrt (2 - b ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hsqrt_a ha₀)
              (mul_le_mul_of_nonneg_left hsqrt_b hb₀)

private lemma bergmanDist_eq_mul_sqrt {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    bergmanDist lam mu =
      TauCeti.pseudoHyperbolicExpr lam mu *
        Real.sqrt (2 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2) := by
  have hnn : 0 ≤ TauCeti.pseudoHyperbolicExpr lam mu :=
    TauCeti.pseudoHyperbolicExpr_nonneg lam mu
  rw [bergmanDist_eq_sqrt_pseudoHyperbolic hlam hmu,
    show 2 * TauCeti.pseudoHyperbolicExpr lam mu ^ 2 -
        TauCeti.pseudoHyperbolicExpr lam mu ^ 4 =
      TauCeti.pseudoHyperbolicExpr lam mu ^ 2 *
        (2 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]

/-- Triangle inequality for `bergmanDist` on the open unit disk $\mathbb{D}$. -/
theorem bergmanDist_triangle {x y z : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanDist x z ≤ bergmanDist x y + bergmanDist y z := by
  rw [bergmanDist_eq_mul_sqrt hx hz, bergmanDist_eq_mul_sqrt hx hy, bergmanDist_eq_mul_sqrt hy hz]
  exact subadditive_mul_sqrt_two_sub_sq
    (TauCeti.pseudoHyperbolicExpr_nonneg x y)
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hx hy).le
    (TauCeti.pseudoHyperbolicExpr_nonneg y z)
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hy hz).le
    (TauCeti.pseudoHyperbolicExpr_nonneg x z)
    (TauCeti.pseudoHyperbolicExpr_triangle
      (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hy))

/-- Type synonym for the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ equipped
with the invariant Bergman distance `bergmanDist`. -/
@[expose] def BergmanDisk : Type :=
  ↥(ball (0 : ℂ) 1)

namespace BergmanDisk

/-- Canonical equivalence between `BergmanDisk` and the Euclidean open unit disk subtype
`↥(ball (0 : ℂ) 1)`. -/
@[expose] def equivBall : BergmanDisk ≃ ↥(ball (0 : ℂ) 1) :=
  Equiv.refl _

@[simp]
theorem equivBall_apply (x : BergmanDisk) : equivBall x = x :=
  rfl

@[simp]
theorem equivBall_symm_apply (x : ↥(ball (0 : ℂ) 1)) : equivBall.symm x = x :=
  rfl

/-- `MetricSpace` structure on the open unit disk `BergmanDisk` with distance `bergmanDist`. -/
instance instMetricSpace : MetricSpace BergmanDisk where
  dist x y := bergmanDist x.1 y.1
  dist_self x := bergmanDist_self x.2
  dist_comm x y := bergmanDist_comm x.1 y.1
  dist_triangle x y z := bergmanDist_triangle x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := Subtype.ext ((bergmanDist_eq_zero_iff x.2 y.2).mp h)

@[simp, grind =]
theorem dist_eq (x y : BergmanDisk) : dist x y = bergmanDist x.1 y.1 :=
  rfl

end BergmanDisk

/-! ### Automorphisms of $\mathbb{D}$, Schur Class $\mathcal{S}$, and Schwarz–Pick Contraction -/

/-- A function $f : \mathbb{C} \to \mathbb{C}$ is an automorphism of the open unit disk
$\mathbb{D}$ if it is holomorphic on $\mathbb{D}$ and admits a two-sided holomorphic inverse on
$\mathbb{D}$ with both maps preserving $\mathbb{D}$. -/
def IsDiskAutomorphism (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      LeftInvOn g f (ball (0 : ℂ) 1) ∧
      RightInvOn g f (ball (0 : ℂ) 1)

/-- Definitional expansion of `IsDiskAutomorphism`. -/
theorem isDiskAutomorphism_def (f : ℂ → ℂ) :
    IsDiskAutomorphism f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
          MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
          MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
          LeftInvOn g f (ball (0 : ℂ) 1) ∧
          RightInvOn g f (ball (0 : ℂ) 1) := by
  rfl

@[simp, grind =]
theorem isDiskAutomorphism_iff (f : ℂ → ℂ) :
    IsDiskAutomorphism f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
          MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
          MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
          LeftInvOn g f (ball (0 : ℂ) 1) ∧
          RightInvOn g f (ball (0 : ℂ) 1) := by
  rfl

/-- Every disk automorphism is holomorphic on $\mathbb{D}$. -/
theorem IsDiskAutomorphism.differentiableOn {f : ℂ → ℂ} (hf : IsDiskAutomorphism f) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  hf.1

/-- Every disk automorphism maps $\mathbb{D}$ into itself. -/
theorem IsDiskAutomorphism.mapsTo {f : ℂ → ℂ} (hf : IsDiskAutomorphism f) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  obtain ⟨_, _, _, hmaps, _, _, _⟩ := hf
  exact hmaps

/-- The identity map is an automorphism of $\mathbb{D}$. -/
theorem isDiskAutomorphism_id : IsDiskAutomorphism id :=
  ⟨differentiableOn_id, id, differentiableOn_id, mapsTo_id _, mapsTo_id _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Classification of holomorphic automorphisms of $\mathbb{D}$ via standard Möbius–rotation
automorphisms `TauCeti.unitDiscStandardAutomorphismEquiv`. -/
theorem isDiskAutomorphism_iff_standard {f : ℂ → ℂ} :
    IsDiskAutomorphism f ↔
      ∃ (u : Circle) (a : Complex.UnitDisc),
        ∀ z : Complex.UnitDisc,
          f z = (TauCeti.unitDiscStandardAutomorphismEquiv u a z : ℂ) := by
  constructor
  · rintro ⟨hf, g, hg, hfmaps, hgmaps, hgf, hfg⟩
    obtain ⟨u, a, _, hfa⟩ :=
      TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
        hf hg hfmaps hgmaps hgf hfg
    exact ⟨u, a, hfa⟩
  · rintro ⟨u, a, hfa⟩
    set F : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - conj (a : ℂ) * z))
    have hF_eq : EqOn f F (ball (0 : ℂ) 1) := fun w hw ↦ by
      let z : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
      have hz := hfa z
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hz
      simpa only [z, F, Complex.UnitDisc.coe_mk] using hz
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
      (TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a).congr hF_eq
    have hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      TauCeti.mapsTo_ball_of_forall_unitDisc_coe_eq fun z ↦ (hfa z).symm
    let g : ℂ → ℂ := fun w ↦
      (((u⁻¹ : Circle) : ℂ) * w - (-(a : ℂ))) /
        (1 - conj (-(a : ℂ)) * (((u⁻¹ : Circle) : ℂ) * w))
    have hnega : ‖(-(a : ℂ))‖ < 1 := by simpa only [norm_neg] using a.norm_lt_one
    have hrot_maps : MapsTo (fun w : ℂ ↦ ((u⁻¹ : Circle) : ℂ) * w)
        (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_ball_zero_iff.mp hw
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnega).comp
        (differentiableOn_id.const_mul _) hrot_maps
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnega).comp hrot_maps
    have hg_coe : ∀ z : Complex.UnitDisc,
        g z = ((TauCeti.unitDiscStandardAutomorphismEquiv u a).symm z : ℂ) := fun z ↦ by
      rw [TauCeti.unitDiscStandardAutomorphismEquiv_symm]
      simp only [Equiv.trans_apply, MulAction.toPerm_apply, TauCeti.unitDiscMoebiusEquiv_apply,
        TauCeti.coe_unitDiscMoebius, Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_neg, g]
    refine ⟨hf_diff, g, hg_diff, hf_maps, hg_maps, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · let z : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
      have hfz : f z = (TauCeti.unitDiscStandardAutomorphismEquiv u a z : ℂ) := hfa z
      have hgz := hg_coe (TauCeti.unitDiscStandardAutomorphismEquiv u a z)
      rw [Equiv.symm_apply_apply] at hgz
      simpa only [z, Complex.UnitDisc.coe_mk, ← hfz] using hgz
    · let z : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
      have hgz : g z = ((TauCeti.unitDiscStandardAutomorphismEquiv u a).symm z : ℂ) := hg_coe z
      have hfz := hfa ((TauCeti.unitDiscStandardAutomorphismEquiv u a).symm z)
      rw [Equiv.apply_symm_apply] at hfz
      simpa only [z, Complex.UnitDisc.coe_mk, ← hgz] using hfz

/-- Automorphism invariance of `bergmanDist`: every holomorphic automorphism of $\mathbb{D}$
preserves $\rho$. -/
theorem bergmanDist_map_eq_of_isDiskAutomorphism {f : ℂ → ℂ} (hf : IsDiskAutomorphism f)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanDist (f z) (f w) = bergmanDist z w := by
  obtain ⟨hfd, g, hgd, hfmaps, hgmaps, hgf, _⟩ := hf
  rw [bergmanDist_eq_bergmanDist_iff_pseudoHyperbolicExpr_eq (hfmaps hz) (hfmaps hw) hz hw]
  exact TauCeti.pseudoHyperbolicExpr_map_eq hfd hfmaps hgd hgmaps hgf hz hw

/-- The Schur class $\mathcal{S}$ of holomorphic functions on $\mathbb{D}$ bounded in modulus by
$1$. -/
def schurClass : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∀ lam ∈ ball (0 : ℂ) 1, ‖f lam‖ ≤ 1}

@[simp, grind =]
theorem mem_schurClass_iff {f : ℂ → ℂ} :
    f ∈ schurClass ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∀ lam ∈ ball (0 : ℂ) 1, ‖f lam‖ ≤ 1 := by
  rfl

/-- Supremum characterization of the Schur class $\mathcal{S} = \{f \in \mathrm{Hol}(\mathbb{D}) :
\sup_{\lambda \in \mathbb{D}} |f(\lambda)| \le 1\}$, explicitly guarding `sSup` on `ℝ` with
`BddAbove`. -/
theorem mem_schurClass_iff_sSup {f : ℂ → ℂ} :
    f ∈ schurClass ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        BddAbove ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) ∧
        sSup ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) ≤ 1 := by
  rw [mem_schurClass_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hbdd, hsup⟩ lam hlam ↦ ?_⟩
  · have hbdd : BddAbove ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) :=
      ⟨1, by rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam⟩
    have hne : ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1).Nonempty :=
      (nonempty_ball.mpr zero_lt_one).image _
    exact ⟨hbdd, csSup_le hne (by rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam)⟩
  · exact (le_csSup hbdd ⟨lam, hlam, rfl⟩).trans hsup

/-- Predicate stating that $f$ restricts on $\mathbb{D}$ to a constant of modulus $1$. -/
def IsUnimodularConstOnDisk (f : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (Function.const ℂ c) (ball (0 : ℂ) 1)

/-- Definitional expansion of `IsUnimodularConstOnDisk`. -/
theorem isUnimodularConstOnDisk_def (f : ℂ → ℂ) :
    IsUnimodularConstOnDisk f ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (Function.const ℂ c) (ball (0 : ℂ) 1) := by
  rfl

@[simp, grind =]
theorem isUnimodularConstOnDisk_iff (f : ℂ → ℂ) :
    IsUnimodularConstOnDisk f ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (Function.const ℂ c) (ball (0 : ℂ) 1) := by
  rfl

/-- By the maximum modulus principle, every Schur function $f \in \mathcal{S}$ that is not a
unimodular constant on $\mathbb{D}$ maps $\mathbb{D}$ strictly into $\mathbb{D}$. -/
theorem mapsTo_ball_of_mem_schurClass_of_not_isUnimodularConstOnDisk {f : ℂ → ℂ}
    (hf : f ∈ schurClass) (hnc : ¬ IsUnimodularConstOnDisk f) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  rcases (hf.2 z hz).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hmax : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) z := fun w hw ↦ by
      simp only [Function.comp_apply]
      rw [heq]
      exact hf.2 w hw
    have heqOn : EqOn f (Function.const ℂ (f z)) (ball (0 : ℂ) 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hf.1 hz hmax
    exact hnc ⟨f z, heq, heqOn⟩

/-- Every disk automorphism belongs to the Schur class $\mathcal{S}$. -/
theorem IsDiskAutomorphism.mem_schurClass {f : ℂ → ℂ} (hf : IsDiskAutomorphism f) :
    f ∈ schurClass :=
  ⟨hf.differentiableOn, fun _ hlam ↦ (mem_ball_zero_iff.mp (hf.mapsTo hlam)).le⟩

/-- No disk automorphism is a unimodular constant on $\mathbb{D}$. -/
theorem IsDiskAutomorphism.not_isUnimodularConstOnDisk {f : ℂ → ℂ} (hf : IsDiskAutomorphism f) :
    ¬ IsUnimodularConstOnDisk f := by
  rintro ⟨c, hc, heq⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hlt : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hf.mapsTo h0)
  rw [heq h0, Function.const_apply, hc] at hlt
  exact lt_irrefl 1 hlt

/-- Schwarz–Pick contraction for the invariant distance $\rho$: if $f \in \mathcal{S}$ is not a
unimodular constant on $\mathbb{D}$, then $\rho(f(z), f(w)) \le \rho(z, w)$ for all
$z, w \in \mathbb{D}$. -/
theorem bergmanDist_apply_le_of_mem_schurClass {f : ℂ → ℂ} (hf : f ∈ schurClass)
    (hnc : ¬ IsUnimodularConstOnDisk f) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanDist (f z) (f w) ≤ bergmanDist z w := by
  have hmaps := mapsTo_ball_of_mem_schurClass_of_not_isUnimodularConstOnDisk hf hnc
  rw [bergmanDist_le_bergmanDist_iff_pseudoHyperbolicExpr_le (hmaps hz) (hmaps hw) hz hw]
  exact TauCeti.pseudoHyperbolicExpr_map_le hf.1 hmaps hz hw

/-- Schwarz–Pick isometry rigidity for $\rho$: a function $f \in \mathcal{S}$ that is not a
unimodular constant on $\mathbb{D}$ is isometric with respect to $\rho$ on $\mathbb{D}$ if and only
if $f$ is an automorphism of $\mathbb{D}$. -/
theorem bergmanDist_isometry_iff_isDiskAutomorphism {f : ℂ → ℂ} (hf : f ∈ schurClass)
    (hnc : ¬ IsUnimodularConstOnDisk f) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      bergmanDist (f z) (f w) = bergmanDist z w) ↔
      IsDiskAutomorphism f := by
  refine ⟨fun hiso ↦ ?_, fun hauto z hz w hw ↦
    bergmanDist_map_eq_of_isDiskAutomorphism hauto hz hw⟩
  have hmaps := mapsTo_ball_of_mem_schurClass_of_not_isUnimodularConstOnDisk hf hnc
  have hz₀ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hw₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have heq : TauCeti.pseudoHyperbolicExpr (f (1 / 2)) (f 0) =
      TauCeti.pseudoHyperbolicExpr (1 / 2) 0 :=
    (bergmanDist_eq_bergmanDist_iff_pseudoHyperbolicExpr_eq
      (hmaps hz₀) (hmaps hw₀) hz₀ hw₀).mp (hiso (1 / 2) hz₀ 0 hw₀)
  obtain ⟨g, hgd, hgmaps, hgf, hfg⟩ :=
    TauCeti.exists_differentiableOn_mapsTo_invOn_of_pseudoHyperbolicExpr_map_eq
      hf.1 hmaps hz₀ hw₀ hne heq
  exact ⟨hf.1, g, hgd, hmaps, hgmaps, hgf, hfg⟩

/-! ### Two-Point Pick Matrix $M_\Phi$ and Distance Inequality -/

/-- Fundamental kernel-defect identity on $\mathbb{D}$:
$\frac{(1 - \langle \Phi(\lambda), \Phi(\lambda) \rangle_{\mathcal{K}})
(1 - \langle \Phi(\mu), \Phi(\mu) \rangle_{\mathcal{K}})}
{|1 - \langle \Phi(\lambda), \Phi(\mu) \rangle_{\mathcal{K}}|^2} = 1 - \rho(\lambda, \mu)^2$. -/
theorem one_sub_bergmanDist_sq {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    ((1 - kInner (phiMap lam) (phiMap lam)).re *
        (1 - kInner (phiMap mu) (phiMap mu)).re) /
        ‖1 - kInner (phiMap lam) (phiMap mu)‖ ^ 2 =
      1 - bergmanDist lam mu ^ 2 := by
  have ha : 0 < (1 - ‖lam‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam))
  have hb : 0 < (1 - ‖mu‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hmu))
  have hc : 0 < ‖1 - kInner (phiMap lam) (phiMap mu)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_kInner_phiMap_ne_zero hlam hmu))
  have hre_lam : (1 - kInner (phiMap lam) (phiMap lam)).re = (1 - ‖lam‖ ^ 2) ^ 2 := by
    rw [one_sub_kInner_phiMap_self, Complex.ofReal_re]
  have hre_mu : (1 - kInner (phiMap mu) (phiMap mu)).re = (1 - ‖mu‖ ^ 2) ^ 2 := by
    rw [one_sub_kInner_phiMap_self, Complex.ofReal_re]
  have hk_lam : (bergmanKernelDisk lam lam).re = ((1 - ‖lam‖ ^ 2) ^ 2)⁻¹ := by
    rw [bergmanKernelDisk_self, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hk_mu : (bergmanKernelDisk mu mu).re = ((1 - ‖mu‖ ^ 2) ^ 2)⁻¹ := by
    rw [bergmanKernelDisk_self, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hk_lm : ‖bergmanKernelDisk lam mu‖ ^ 2 = (‖1 - kInner (phiMap lam) (phiMap mu)‖ ^ 2)⁻¹ := by
    rw [bergmanKernelDisk_eq_inv_one_sub_kInner, norm_inv, inv_pow]
  have hrad_nn : 0 ≤ 1 - ‖bergmanKernelDisk lam mu‖ ^ 2 /
      ((bergmanKernelDisk lam lam).re * (bergmanKernelDisk mu mu).re) := by
    rw [bergmanKernel_ratio_eq_one_sub_pseudoHyperbolicExpr_sq hlam hmu]
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hlam hmu
    have hnn := TauCeti.pseudoHyperbolicExpr_nonneg lam mu
    set Y : ℝ := 1 - TauCeti.pseudoHyperbolicExpr lam mu ^ 2
    have hY₀ : 0 ≤ Y := by nlinarith
    have hY₁ : Y ≤ 1 := by nlinarith
    nlinarith
  rw [bergmanDist_def, Real.sq_sqrt hrad_nn, hre_lam, hre_mu, hk_lam, hk_mu, hk_lm]
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

/-- Determinant identity for the $2 \times 2$ Pick matrix `bergmanPickMatrix` on $\mathbb{D}$:
$\det M_\Phi(\lambda_1, \lambda_2; \mu_1, \mu_2) =
\frac{|1 - \langle \Phi(\mu_1), \Phi(\mu_2) \rangle_{\mathcal{K}}|^2
(\rho(\lambda_1, \lambda_2)^2 - \rho(\mu_1, \mu_2)^2)}
{(1 - \langle \Phi(\lambda_1), \Phi(\lambda_1) \rangle_{\mathcal{K}})
(1 - \langle \Phi(\lambda_2), \Phi(\lambda_2) \rangle_{\mathcal{K}})}$. -/
theorem det_bergmanPickMatrix {lam₁ lam₂ mu₁ mu₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1)
    (hmu₁ : mu₁ ∈ ball (0 : ℂ) 1) (hmu₂ : mu₂ ∈ ball (0 : ℂ) 1) :
    (bergmanPickMatrix lam₁ lam₂ mu₁ mu₂).det =
      ((‖1 - kInner (phiMap mu₁) (phiMap mu₂)‖ ^ 2 *
          (bergmanDist lam₁ lam₂ ^ 2 - bergmanDist mu₁ mu₂ ^ 2) : ℝ) : ℂ) /
        ((1 - kInner (phiMap lam₁) (phiMap lam₁)) *
          (1 - kInner (phiMap lam₂) (phiMap lam₂))) := by
  have ha₁ : 0 < (1 - ‖lam₁‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam₁))
  have ha₂ : 0 < (1 - ‖lam₂‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam₂))
  have hc_lam : 0 < ‖1 - kInner (phiMap lam₁) (phiMap lam₂)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_kInner_phiMap_ne_zero hlam₁ hlam₂))
  have hc_mu : 0 < ‖1 - kInner (phiMap mu₁) (phiMap mu₂)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_kInner_phiMap_ne_zero hmu₁ hmu₂))
  have h10 : bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ 1 0 =
      conj (bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ 0 1) := by
    have hH := (bergmanPickMatrix_isHermitian lam₁ lam₂ mu₁ mu₂).apply 1 0
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using hH.symm
  rw [Matrix.det_fin_two, h10, Complex.mul_conj', ← Complex.ofReal_pow,
    bergmanPickMatrix_apply_zero_zero, bergmanPickMatrix_apply_one_one,
    bergmanPickMatrix_apply_zero_one, norm_div, div_pow,
    one_sub_kInner_phiMap_self mu₁, one_sub_kInner_phiMap_self mu₂,
    one_sub_kInner_phiMap_self lam₁, one_sub_kInner_phiMap_self lam₂]
  have hid_lam := one_sub_bergmanDist_sq hlam₁ hlam₂
  have hid_mu := one_sub_bergmanDist_sq hmu₁ hmu₂
  rw [one_sub_kInner_phiMap_self lam₁, one_sub_kInner_phiMap_self lam₂,
    Complex.ofReal_re, Complex.ofReal_re] at hid_lam
  rw [one_sub_kInner_phiMap_self mu₁, one_sub_kInner_phiMap_self mu₂,
    Complex.ofReal_re, Complex.ofReal_re] at hid_mu
  have hprod_mu : (1 - ‖mu₁‖ ^ 2) ^ 2 * (1 - ‖mu₂‖ ^ 2) ^ 2 =
      (1 - bergmanDist mu₁ mu₂ ^ 2) * ‖1 - kInner (phiMap mu₁) (phiMap mu₂)‖ ^ 2 :=
    (div_eq_iff hc_mu.ne').mp hid_mu
  have hinv_lam : (‖1 - kInner (phiMap lam₁) (phiMap lam₂)‖ ^ 2)⁻¹ =
      (1 - bergmanDist lam₁ lam₂ ^ 2) / ((1 - ‖lam₁‖ ^ 2) ^ 2 * (1 - ‖lam₂‖ ^ 2) ^ 2) := by
    rw [← hid_lam]
    have h1 : 1 - ‖lam₁‖ ^ 2 ≠ 0 :=
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam₁)).ne'
    have h2 : 1 - ‖lam₂‖ ^ 2 ≠ 0 :=
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam₂)).ne'
    field_simp [h1, h2, hc_lam.ne']
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  rw [div_mul_div_comm, hprod_mu, div_eq_mul_inv (‖1 - kInner (phiMap mu₁) (phiMap mu₂)‖ ^ 2),
    hinv_lam]
  ring

private lemma complex_ofReal_nonneg_iff {r : ℝ} : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
    Complex.ofReal_im, and_true]

/-- Positivity characterization for the $2 \times 2$ Pick matrix $M_\Phi$: for
$\lambda_1, \lambda_2, \mu_1, \mu_2 \in \mathbb{D}$, $M_\Phi(\lambda_1, \lambda_2; \mu_1, \mu_2)$
is positive semidefinite if and only if $\rho(\mu_1, \mu_2) \le \rho(\lambda_1, \lambda_2)$. -/
theorem bergmanPickMatrix_posSemidef_iff {lam₁ lam₂ mu₁ mu₂ : ℂ}
    (hlam₁ : lam₁ ∈ ball (0 : ℂ) 1) (hlam₂ : lam₂ ∈ ball (0 : ℂ) 1)
    (hmu₁ : mu₁ ∈ ball (0 : ℂ) 1) (hmu₂ : mu₂ ∈ ball (0 : ℂ) 1) :
    (bergmanPickMatrix lam₁ lam₂ mu₁ mu₂).PosSemidef ↔
      bergmanDist mu₁ mu₂ ≤ bergmanDist lam₁ lam₂ := by
  rw [(bergmanPickMatrix_isHermitian lam₁ lam₂ mu₁ mu₂).posSemidef_iff_trace_nonneg_and_det_nonneg]
  have ha₁ : 0 < (1 - ‖lam₁‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam₁))
  have ha₂ : 0 < (1 - ‖lam₂‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hlam₂))
  have hc_mu : 0 < ‖1 - kInner (phiMap mu₁) (phiMap mu₂)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_kInner_phiMap_ne_zero hmu₁ hmu₂))
  have htr : 0 ≤ (bergmanPickMatrix lam₁ lam₂ mu₁ mu₂).trace := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
      bergmanPickMatrix_apply_zero_zero, bergmanPickMatrix_apply_one_one,
      one_sub_kInner_phiMap_self mu₁, one_sub_kInner_phiMap_self mu₂,
      one_sub_kInner_phiMap_self lam₁, one_sub_kInner_phiMap_self lam₂,
      ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_add,
      complex_ofReal_nonneg_iff]
    positivity
  rw [and_iff_right htr, det_bergmanPickMatrix hlam₁ hlam₂ hmu₁ hmu₂,
    one_sub_kInner_phiMap_self lam₁, one_sub_kInner_phiMap_self lam₂,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, complex_ofReal_nonneg_iff,
    div_nonneg_iff, or_iff_left (by intro ⟨_, h⟩; linarith [mul_pos ha₁ ha₂])]
  constructor
  · rintro ⟨hnum, _⟩
    have hsub : 0 ≤ bergmanDist lam₁ lam₂ ^ 2 - bergmanDist mu₁ mu₂ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (bergmanDist_nonneg mu₁ mu₂) (bergmanDist_nonneg lam₁ lam₂)).mp
      (by linarith)
  · intro hle
    have hsq : bergmanDist mu₁ mu₂ ^ 2 ≤ bergmanDist lam₁ lam₂ ^ 2 :=
      (sq_le_sq₀ (bergmanDist_nonneg mu₁ mu₂) (bergmanDist_nonneg lam₁ lam₂)).mpr hle
    exact ⟨mul_nonneg hc_mu.le (by linarith), (mul_pos ha₁ ha₂).le⟩

/-! ### Szegő–Pick Kernel Positivity and Characterization of $\mathcal{S}_B$ -/

private lemma continuous_circle_coe : Continuous fun ζ : Circle ↦ (ζ : ℂ) :=
  continuous_subtype_val

private lemma conj_ne_zero_of_ne_zero {w : ℂ} (hw : w ≠ 0) : conj w ≠ 0 := by
  rwa [← RCLike.star_def, star_ne_zero]

private lemma circle_coe_sub_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (ζ : Circle) :
    (ζ : ℂ) - w ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [← h, Circle.norm_coe] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_ne_zero_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hu
    exact lt_irrefl 1 hu

private lemma cayley_re_nonneg {u : ℂ} (hu : ‖u‖ < 1) :
    0 ≤ ((1 + u) / (1 - u)).re := by
  have hne : 1 - u ≠ 0 := one_sub_ne_zero_of_norm_lt_one hu
  have hnorm_pos : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hdiv : (1 + u) / (1 - u) = ((1 + u) * conj (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (1 - u),
      mul_div_mul_right _ _ (conj_ne_zero_of_ne_zero hne)]
  rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
  have hre : ((1 + u) * conj (1 - u)).re = 1 - ‖u‖ ^ 2 := by
    rw [map_sub, map_one,
      show (1 + u) * (1 - conj u) = 1 - u * conj u + (u - conj u) by ring,
      Complex.mul_conj', Complex.add_re, Complex.sub_re, Complex.one_re,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sub_re, Complex.conj_re, sub_self, add_zero]
  rw [hre]
  have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  positivity

private lemma herglotz_kernel_avg_eq (z lam : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (hlam : lam ∈ ball (0 : ℂ) 1) (ζ : Circle) :
    (((ζ : ℂ) + z) / ((ζ : ℂ) - z) + conj (((ζ : ℂ) + lam) / ((ζ : ℂ) - lam))) / 2 =
      (1 - z * conj lam) / (((ζ : ℂ) - z) * conj ((ζ : ℂ) - lam)) := by
  have hζz : (ζ : ℂ) - z ≠ 0 := circle_coe_sub_ne_zero hz ζ
  have hζlam : conj ((ζ : ℂ) - lam) ≠ 0 :=
    conj_ne_zero_of_ne_zero (circle_coe_sub_ne_zero hlam ζ)
  have hζ1 : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
  rw [map_div₀, map_add, map_sub] at *
  field_simp [hζz, hζlam]
  linear_combination 2 * hζ1

private lemma szegoPickKernel_integral_eq_of_herglotz {f : ℂ → ℂ} {μ : Measure Circle}
    [IsFiniteMeasure μ]
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (b : ℝ)
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, (1 + f w) / (1 - f w) = μ.herglotzTransform w + b * I)
    (z lam : ball (0 : ℂ) 1) :
    (1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ)) =
      ∫ ζ : Circle,
        ((1 - f z) / ((ζ : ℂ) - z)) * conj ((1 - f lam) / ((ζ : ℂ) - lam)) ∂μ := by
  have h1fz : 1 - f z ≠ 0 := one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps z.2))
  have h1flam : 1 - conj (f lam) ≠ 0 := by
    simpa only [map_sub, map_one] using
      conj_ne_zero_of_ne_zero (one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps lam.2)))
  have hden : 1 - (z : ℂ) * conj (lam : ℂ) ≠ 0 := by
    rw [mul_comm]
    exact one_sub_conj_mul_ne_zero z.2 lam.2
  have hcayley : 1 - f z * conj (f lam) =
      (1 - f z) * (1 - conj (f lam)) *
        (((1 + f z) / (1 - f z) + conj ((1 + f lam) / (1 - f lam))) / 2) := by
    rw [map_div₀, map_add, map_sub, map_one]
    field_simp [h1fz, h1flam]
    ring
  have hsum_herg : ((1 + f z) / (1 - f z) + conj ((1 + f lam) / (1 - f lam))) / 2 =
      (μ.herglotzTransform z + conj (μ.herglotzTransform lam)) / 2 := by
    rw [hrep z z.2, hrep lam lam.2, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hint_z : Integrable (fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z)) μ :=
    ((continuous_circle_coe.add continuous_const).div
      (continuous_circle_coe.sub continuous_const) (circle_coe_sub_ne_zero z.2)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_lam_conj : Integrable (fun ζ : Circle ↦ conj (((ζ : ℂ) + lam) / ((ζ : ℂ) - lam))) μ :=
    (Complex.continuous_conj.comp ((continuous_circle_coe.add continuous_const).div
      (continuous_circle_coe.sub continuous_const) (circle_coe_sub_ne_zero lam.2))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hherg_int : (μ.herglotzTransform z + conj (μ.herglotzTransform lam)) / 2 =
      (1 - (z : ℂ) * conj (lam : ℂ)) *
        ∫ ζ : Circle, (((ζ : ℂ) - z) * conj ((ζ : ℂ) - lam))⁻¹ ∂μ := by
    rw [Measure.herglotzTransform_def, Measure.herglotzTransform_def, ← integral_conj,
      ← integral_add hint_z hint_lam_conj, ← integral_div]
    have hcongr : (fun ζ : Circle ↦
        (((ζ : ℂ) + z) / ((ζ : ℂ) - z) + conj (((ζ : ℂ) + lam) / ((ζ : ℂ) - lam))) / 2) =
        fun ζ : Circle ↦
          (1 - (z : ℂ) * conj (lam : ℂ)) * (((ζ : ℂ) - z) * conj ((ζ : ℂ) - lam))⁻¹ := by
      ext ζ
      rw [herglotz_kernel_avg_eq z lam z.2 lam.2 ζ, div_eq_mul_inv]
    rw [hcongr, integral_const_mul]
  rw [hcayley, hsum_herg, hherg_int]
  have hcancel :
      (1 - f z) * (1 - conj (f lam)) *
          ((1 - (z : ℂ) * conj (lam : ℂ)) *
            ∫ ζ : Circle, (((ζ : ℂ) - z) * conj ((ζ : ℂ) - lam))⁻¹ ∂μ) /
          (1 - (z : ℂ) * conj (lam : ℂ)) =
        ((1 - f z) * conj (1 - f lam)) *
          ∫ ζ : Circle, (((ζ : ℂ) - z) * conj ((ζ : ℂ) - lam))⁻¹ ∂μ := by
    rw [map_sub, map_one]
    field_simp [hden]
  rw [hcancel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [map_div₀, mul_inv]
  ring

/-- Szegő–Pick kernel positivity (Schur's theorem): for every function $f \in \mathcal{S}$, the
kernel $(z, \lambda) \mapsto \frac{1 - f(z)\overline{f(\lambda)}}{1 - z\overline{\lambda}}$ is
positive semidefinite on $\mathbb{D} \times \mathbb{D}$. -/
theorem posSemidef_szegoPickKernel_of_mem_schurClass {f : ℂ → ℂ} (hf : f ∈ schurClass) :
    (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ))).PosSemidef := by
  by_cases huc : IsUnimodularConstOnDisk f
  · obtain ⟨c, hc, hfc⟩ := huc
    have hzero : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ))) = 0 := by
      ext z lam
      rw [Matrix.of_apply, Matrix.zero_apply, hfc z.2, hfc lam.2, Function.const_apply,
        Function.const_apply, Complex.mul_conj', hc, Complex.ofReal_one, one_pow, sub_self,
        zero_div]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  · have hmaps := mapsTo_ball_of_mem_schurClass_of_not_isUnimodularConstOnDisk hf huc
    have h1fw : ∀ w ∈ ball (0 : ℂ) 1, 1 - f w ≠ 0 := fun w hw ↦
      one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hw))
    let G : ℂ → ℂ := fun w ↦ (1 + f w) / (1 - f w)
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      ((differentiableOn_const 1).add hf.1).div ((differentiableOn_const 1).sub hf.1) h1fw
    have hG_re : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (G w).re := fun w hw ↦
      cayley_re_nonneg (mem_ball_zero_iff.mp (hmaps hw))
    obtain ⟨μ, hμ, hG_rep⟩ :=
      TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hG_diff hG_re
    let _ : IsFiniteMeasure μ := hμ
    change Matrix.PosSemidef fun z lam : ball (0 : ℂ) 1 ↦
      (1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ))
    refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun z lam ↦ ?_, fun {ι} _ v x ↦ ?_⟩
    · simp only [RCLike.star_def, map_div₀, map_sub, map_one, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    · let h : ι → Circle → ℂ := fun i ζ ↦
        conj (x i) * ((1 - f (v i)) / ((ζ : ℂ) - v i))
      have hh_cont : ∀ i, Continuous (h i) := fun i ↦
        continuous_const.mul (continuous_const.div
          (continuous_circle_coe.sub continuous_const) (circle_coe_sub_ne_zero (v i).2))
      have hh_int : ∀ i j, Integrable (fun ζ : Circle ↦ h i ζ * conj (h j ζ)) μ := fun i j ↦
        ((hh_cont i).mul (Complex.continuous_conj.comp (hh_cont j))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hterm : ∀ i j,
          star (x i) * ((1 - f (v i) * conj (f (v j))) / (1 - (v i : ℂ) * conj (v j : ℂ))) * x j =
            ∫ ζ : Circle, h i ζ * conj (h j ζ) ∂μ := fun i j ↦ by
        rw [szegoPickKernel_integral_eq_of_herglotz hmaps (G 0).im hG_rep (v i) (v j),
          RCLike.star_def, mul_comm (_ * _ : ℂ) (x j), ← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        simp only [h, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      simp_rw [hterm]
      have hsum1 : ∀ i, (∑ j, ∫ ζ : Circle, h i ζ * conj (h j ζ) ∂μ) =
          ∫ ζ : Circle, ∑ j, h i ζ * conj (h j ζ) ∂μ := fun i ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hh_int i j).symm
      simp_rw [hsum1]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hh_int i j]
      have hnorm : (fun ζ : Circle ↦ ∑ i, ∑ j, h i ζ * conj (h j ζ)) =
          fun ζ : Circle ↦ RCLike.ofReal (K := ℂ) (‖∑ i, h i ζ‖ ^ 2) := by
        ext ζ
        have hprod : (∑ i, ∑ j, h i ζ * conj (h j ζ)) =
            (∑ i, h i ζ) * conj (∑ j, h j ζ) := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum Finset.univ _ _).symm
        rw [hprod, Complex.mul_conj', ← Complex.ofReal_pow]
        rfl
      rw [hnorm, integral_ofReal, RCLike.ofReal_nonneg]
      exact integral_nonneg fun ζ ↦ sq_nonneg _

/-- The Bergman–Schur class $\mathcal{S}_B$ consisting of holomorphic functions $f$ on $\mathbb{D}$
such that $(z, \lambda) \mapsto
\frac{1 - \langle \Phi(f(z)), \Phi(f(\lambda)) \rangle_{\mathcal{K}}}
{1 - \langle \Phi(z), \Phi(\lambda) \rangle_{\mathcal{K}}}$ is positive semidefinite on
$\mathbb{D} \times \mathbb{D}$. -/
def bergmanSchurClass : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
      (1 - kInner (phiMap (f z)) (phiMap (f lam))) /
        (1 - kInner (phiMap z) (phiMap lam))).PosSemidef}

@[simp, grind =]
theorem mem_bergmanSchurClass_iff {f : ℂ → ℂ} :
    f ∈ bergmanSchurClass ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
          (1 - kInner (phiMap (f z)) (phiMap (f lam))) /
            (1 - kInner (phiMap z) (phiMap lam))).PosSemidef := by
  rfl

/-- The reciprocal Schur class $\mathcal{S}^{-1}$ consisting of holomorphic functions $f$ on
$\mathbb{D}$ with $|f(\lambda)| \ge 1$ for all $\lambda \in \mathbb{D}$. -/
def invSchurClass : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∀ lam ∈ ball (0 : ℂ) 1, 1 ≤ ‖f lam‖}

@[simp, grind =]
theorem mem_invSchurClass_iff {f : ℂ → ℂ} :
    f ∈ invSchurClass ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∀ lam ∈ ball (0 : ℂ) 1, 1 ≤ ‖f lam‖ := by
  rfl

/-- Infimum characterization of the reciprocal Schur class
$\mathcal{S}^{-1} = \{f \in \mathrm{Hol}(\mathbb{D}) : \inf_{\lambda \in \mathbb{D}} |f(\lambda)|
\ge 1\}$, explicitly guarding `sInf` on `ℝ` with `BddBelow` and nonemptiness. -/
theorem mem_invSchurClass_iff_sInf {f : ℂ → ℂ} :
    f ∈ invSchurClass ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        BddBelow ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) ∧
        1 ≤ sInf ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) := by
  rw [mem_invSchurClass_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hbdd, hinf⟩ lam hlam ↦ ?_⟩
  · have hbdd : BddBelow ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) :=
      ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact norm_nonneg (f lam)⟩
    have hne : ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1).Nonempty :=
      (nonempty_ball.mpr zero_lt_one).image _
    exact ⟨hbdd, le_csInf hne (by rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam)⟩
  · exact hinf.trans (csInf_le hbdd ⟨lam, hlam, rfl⟩)

private lemma mem_schurClass_or_invSchurClass_of_mem_bergmanSchurClass {f : ℂ → ℂ}
    (hf : f ∈ bergmanSchurClass) : f ∈ schurClass ∪ invSchurClass := by
  obtain ⟨hfd, hpsd⟩ := hf
  by_cases hex : ∃ lam ∈ ball (0 : ℂ) 1, ‖f lam‖ = 1
  · obtain ⟨lam₀, hlam₀, hflam₀⟩ := hex
    refine Or.inl ⟨hfd, fun mu hmu ↦ ?_⟩
    let v : Fin 2 → ball (0 : ℂ) 1 := ![⟨lam₀, hlam₀⟩, ⟨mu, hmu⟩]
    set B : Matrix (Fin 2) (Fin 2) ℂ :=
      (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner (phiMap (f z)) (phiMap (f lam))) /
          (1 - kInner (phiMap z) (phiMap lam))).submatrix v v
    have hsub : B.PosSemidef := hpsd.submatrix v
    have hdet := hsub.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    have h00 : B 0 0 = 0 := by
      simp only [B, Matrix.submatrix_apply, Matrix.of_apply, v, Matrix.cons_val_zero]
      rw [one_sub_kInner_phiMap_self (f lam₀), hflam₀, one_pow, sub_self, sq, mul_zero,
        Complex.ofReal_zero, zero_div]
    have h10 : B 1 0 = conj (B 0 1) := by
      have hH := hsub.isHermitian.apply 1 0
      simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using hH.symm
    rw [h00, zero_mul, zero_sub, h10, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, complex_ofReal_nonneg_iff] at hdet
    have h01_norm : ‖B 0 1‖ = 0 := by nlinarith [sq_nonneg ‖B 0 1‖]
    have h01_eq : (1 - kInner (phiMap (f lam₀)) (phiMap (f mu))) /
        (1 - kInner (phiMap lam₀) (phiMap mu)) = 0 := by
      simpa only [B, Matrix.submatrix_apply, Matrix.of_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_eq_zero] using h01_norm
    have hnum0 : 1 - kInner (phiMap (f lam₀)) (phiMap (f mu)) = 0 :=
      (div_eq_zero_iff.mp h01_eq).resolve_right (one_sub_kInner_phiMap_ne_zero hlam₀ hmu)
    rw [one_sub_kInner_phiMap, sq_eq_zero_iff, sub_eq_zero] at hnum0
    have hnorm_prod : ‖f lam₀ * conj (f mu)‖ = 1 := by rw [← hnum0, norm_one]
    rw [norm_mul, Complex.norm_conj, hflam₀, one_mul] at hnorm_prod
    exact hnorm_prod.le
  · push Not at hex
    have hconn : IsPreconnected ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image _ hfd.continuousOn.norm
    have hord : OrdConnected ((fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1) :=
      isPreconnected_iff_ordConnected.mp hconn
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rcases lt_or_gt_of_ne (hex 0 h0) with hlt0 | hgt0
    · refine Or.inl ⟨hfd, fun lam hlam ↦ ?_⟩
      by_contra! hgt
      have hmem1 : (1 : ℝ) ∈ (fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1 :=
        hord.out ⟨0, h0, rfl⟩ ⟨lam, hlam, rfl⟩ ⟨hlt0.le, hgt.le⟩
      obtain ⟨w, hw, hfw⟩ := hmem1
      exact hex w hw hfw
    · refine Or.inr ⟨hfd, fun lam hlam ↦ ?_⟩
      by_contra! hlt
      have hmem1 : (1 : ℝ) ∈ (fun lam ↦ ‖f lam‖) '' ball (0 : ℂ) 1 :=
        hord.out ⟨lam, hlam, rfl⟩ ⟨0, h0, rfl⟩ ⟨hlt.le, hgt0.le⟩
      obtain ⟨w, hw, hfw⟩ := hmem1
      exact hex w hw hfw

/-- Exact characterization of the Bergman–Schur class:
$\mathcal{S}_B = \mathcal{S} \cup \mathcal{S}^{-1}$. -/
theorem bergmanSchurClass_eq_schurClass_union_invSchurClass :
    bergmanSchurClass = schurClass ∪ invSchurClass := by
  ext f
  refine ⟨mem_schurClass_or_invSchurClass_of_mem_bergmanSchurClass, ?_⟩
  rintro (hf | hf)
  · refine ⟨hf.1, ?_⟩
    have hsz := (posSemidef_szegoPickKernel_of_mem_schurClass hf).hadamard_pow 2
    have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner (phiMap (f z)) (phiMap (f lam))) /
          (1 - kInner (phiMap z) (phiMap lam))) =
        fun z lam : ball (0 : ℂ) 1 ↦
          ((Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
            (1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ))) z lam) ^ 2 := by
      ext z lam
      rw [Matrix.of_apply, Matrix.of_apply, one_sub_kInner_phiMap, one_sub_kInner_phiMap, div_pow]
    rw [heq]
    exact hsz
  · refine ⟨hf.1, ?_⟩
    have hf_ne : ∀ lam ∈ ball (0 : ℂ) 1, f lam ≠ 0 := fun lam hlam h0 ↦ by
      have h1 := hf.2 lam hlam
      rw [h0, norm_zero] at h1
      linarith
    let g : ℂ → ℂ := fun z ↦ (f z)⁻¹
    have hg : g ∈ schurClass :=
      ⟨hf.1.inv hf_ne, fun lam hlam ↦ by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (hf.2 lam hlam)⟩
    have hsz := posSemidef_szegoPickKernel_of_mem_schurClass hg
    have hrk : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        star (conj (f z)) * conj (f lam)).PosSemidef :=
      TauCeti.posSemidef_rankOne (fun z : ball (0 : ℂ) 1 ↦ conj (f z))
    have hprod := (hsz.hadamard hrk).hadamard_pow 2
    have heq : (Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
        (1 - kInner (phiMap (f z)) (phiMap (f lam))) /
          (1 - kInner (phiMap z) (phiMap lam))) =
        fun z lam : ball (0 : ℂ) 1 ↦
          (((Matrix.of fun z lam : ball (0 : ℂ) 1 ↦
            (1 - g z * conj (g lam)) / (1 - (z : ℂ) * conj (lam : ℂ))) ⊙
            Matrix.of fun a b : ball (0 : ℂ) 1 ↦ star (conj (f a)) * conj (f b)) z lam) ^ 2 := by
      ext z lam
      rw [Matrix.of_apply, Matrix.hadamard_apply, Matrix.of_apply, Matrix.of_apply,
        one_sub_kInner_phiMap, one_sub_kInner_phiMap]
      have hfz : f z ≠ 0 := hf_ne z z.2
      have hflam : conj (f lam) ≠ 0 := conj_ne_zero_of_ne_zero (hf_ne lam lam.2)
      have hid : ((1 - g z * conj (g lam)) / (1 - (z : ℂ) * conj (lam : ℂ)) *
          (star (conj (f z)) * conj (f lam))) =
          -(1 - f z * conj (f lam)) / (1 - (z : ℂ) * conj (lam : ℂ)) := by
        simp only [g, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, map_inv₀]
        rw [div_mul_eq_mul_div]
        congr 1
        field_simp [hfz, hflam]
        ring
      rw [hid, neg_div, neg_pow, even_two.neg_one_pow, one_mul, div_pow]
    rw [heq]
    exact hprod

/-- Witness that $\mathcal{S} \subsetneq \mathcal{S}_B$: the constant map $z \mapsto 2$ lies in
$\mathcal{S}_B \setminus \mathcal{S}$. -/
theorem const_two_mem_bergmanSchurClass_diff_schurClass :
    (fun _ : ℂ ↦ (2 : ℂ)) ∈ bergmanSchurClass \ schurClass := by
  rw [bergmanSchurClass_eq_schurClass_union_invSchurClass]
  refine ⟨Or.inr ⟨differentiableOn_const 2, fun _ _ ↦ by norm_num⟩, fun h ↦ ?_⟩
  have h0 := h.2 0 (mem_ball_self zero_lt_one)
  norm_num at h0

/-- Witness that $\mathcal{S}^{-1} \subsetneq \mathcal{S}_B$: the identity map $z \mapsto z$ lies
in $\mathcal{S}_B \setminus \mathcal{S}^{-1}$. -/
theorem id_mem_bergmanSchurClass_diff_invSchurClass :
    (id : ℂ → ℂ) ∈ bergmanSchurClass \ invSchurClass := by
  rw [bergmanSchurClass_eq_schurClass_union_invSchurClass]
  refine ⟨Or.inl ⟨differentiableOn_id, fun _ hlam ↦ (mem_ball_zero_iff.mp hlam).le⟩, fun h ↦ ?_⟩
  have h0 := h.2 0 (mem_ball_self zero_lt_one)
  simp only [id_eq, norm_zero] at h0
  linarith

end Papers.arxiv_2508_17698

end
