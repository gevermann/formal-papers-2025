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
public import PaperLib.Analysis.Complex.DiskSpace.BergmanHilbert
public import PaperLib.Analysis.ReproducingKernel.KreinSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Indefinite Kernel on $\mathbb{B}_2$ and Reproducing Kernel Krein Space Embedding

Formalizes Section 4 (`\section{Indefinite kernel}`, lines 494–588) of Kenta Kojin, Shuhei
Kuwahara, and Michio Seto, *Indefinite structure of the Bergman kernel on the open unit disk*
(`arXiv:2508.17698v1`, `seto_20250822_arxiv.tex`):

- The indefinite kernel `indefiniteKernel`
  ($K(\mathbf{z}, \boldsymbol{\lambda}) = (1 - \langle \mathbf{z},
  \boldsymbol{\lambda} \rangle_{\mathcal{K}})^{-1}$), its pullback identity
  $K(\Phi(z), \Phi(\lambda)) = k(z, \lambda)$, the open Euclidean unit ball `unitBallC2`
  ($\mathbb{B}_2 \subseteq \Omega$), absolute summability on $\mathbb{B}_2 \times \mathbb{B}_2$,
  and binomial parity decomposition into even and odd powers of $z_2 \overline{\lambda_2}$.
- The positive semidefinite kernels `kPlusKernel` ($K_+$) and `kMinusKernel` ($K_-$) on
  $\mathbb{B}_2 \times \mathbb{B}_2$, their explicit $\ell^2(\mathbb{N} \times \mathbb{N})$ Gram
  realizations `xiPlus` and `xiMinus`, operator-valued kernel matrices `kPlusMatrix` and
  `kMinusMatrix`, and generated reproducing kernel Hilbert spaces `HPlusSpace` ($\mathcal{H}_+$)
  and `HMinusSpace` ($\mathcal{H}_-$).
- Coordinate parity under `ballFlip` ($(z_1, z_2) \mapsto (z_1, -z_2)$), trivial intersection
  $\mathcal{H}_+ \cap \mathcal{H}_- = \{0\}$ (`injective_diffGenerator_hPlus_hMinus`), and the
  reproducing kernel Krein space `KKreinSpace` ($\mathcal{K}_K(\mathbb{B}_2)$) with reproducing
  kernel $K(\mathbf{z}, \boldsymbol{\lambda}) = K_+(\mathbf{z}, \boldsymbol{\lambda}) -
  K_-(\mathbf{z}, \boldsymbol{\lambda})$ and concrete indefinite vectors.
- Unitary restriction of $L_a^2(\mathbb{D})$ to concentric subdisks $r\mathbb{D}$ and the
  unconditional linear Krein-isometric embedding
  $V : L_a^2(\mathbb{D})|_{r\mathbb{D}} \to \mathcal{K}_K(\mathbb{B}_2)$ sending
  $k_\lambda \mapsto K_{\Phi(\lambda)}$ (`exists_linear_kreinIsometry_restrictedBergman`).

## Main declarations

* `indefiniteKernel`, `indefiniteKernel_phiMap`, `unitBallC2`, `unitBallC2_subset_omegaBall`,
  `norm_abs_kInner_le_norm_mul`, `hasSum_indefiniteKernel`, `kInner_pow_eq_even_sub_odd`:
  indefinite kernel on $\mathbb{C}^2$, inclusion $\mathbb{B}_2 \subseteq \Omega$, and geometric
  binomial expansion on $\mathbb{B}_2 \times \mathbb{B}_2$.
* `kPlusKernel`, `kMinusKernel`, `indefiniteKernel_eq_kPlusKernel_sub_kMinusKernel`,
  `xiPlus`, `xiMinus`, `kPlusMatrix`, `kMinusMatrix`, `posSemidef_kPlusMatrix`,
  `posSemidef_kMinusMatrix`, `HPlusSpace`, `HMinusSpace`: even/odd positive semidefinite kernels
  and their reproducing kernel Hilbert spaces.
* `ballFlip`, `hPlusSpace_ballFlip`, `hMinusSpace_ballFlip`,
  `injective_diffGenerator_hPlus_hMinus`, `KKreinSpace`, `kreinKernel_kKreinSpace`,
  `kreinScalarKer_kKreinSpace_apply`, `kreinInnerLeft_kreinScalarKer_kKreinSpace`,
  `exists_indefinite_vectors_kKreinSpace`: $z_2$-parity disjointness and reproducing kernel Krein
  space structure on $\mathcal{K}_K(\mathbb{B}_2)$.
* `phiMapBall`, `phiMapBall_mem_unitBallC2_iff`, `phiMapBall_mapsTo_unitBallC2`,
  `vanishingSubmodule_ball_eq_bot`, `kernel_restrictedBergman_ball`,
  `exists_polarized_kreinIsometry_restrictedBergman`,
  `exists_linear_kreinIsometry_restrictedBergman`, `exists_linear_kreinIsometry_diskBergman`,
  `exists_linear_kreinIsometry_diskBergman_half`: concentric disk restriction and Krein-isometric
  embedding of $L_a^2(\mathbb{D})|_{r\mathbb{D}}$ and $L_a^2(\mathbb{D})$ into
  $\mathcal{K}_K(\mathbb{B}_2)$.

## Source correspondence

* Section 4, lines 496–522: `indefiniteKernel`, `indefiniteKernel_phiMap`, `unitBallC2`,
  `unitBallC2_subset_omegaBall`, `norm_abs_kInner_le_norm_mul`, `abs_kInner_pow_le_of_norm_sq_le`,
  `summable_abs_kInner_pow`, `hasSum_indefiniteKernel`, `kInner_pow_eq_even_sub_odd`.
* Section 4, lines 523–549: `kPlusKernel`, `kMinusKernel`,
  `indefiniteKernel_eq_kPlusKernel_sub_kMinusKernel`, `kPlusKernel_add_kMinusKernel`, `xiPlus`,
  `xiMinus`, `kPlusMatrix`, `kMinusMatrix`, `posSemidef_kPlusMatrix`, `posSemidef_kMinusMatrix`,
  `HPlusSpace`, `HMinusSpace`, `ballFlip`, `hPlusSpace_ballFlip`, `hMinusSpace_ballFlip`,
  `injective_diffGenerator_hPlus_hMinus`, `KKreinSpace`.
* Section 4, lines 550–588 (Theorem 4.1 and Remark 4.2): `kreinKernel_kKreinSpace`,
  `kreinScalarKer_kKreinSpace_apply`, `kreinInnerLeft_kreinScalarKer_kKreinSpace`,
  `kreinInner_kreinScalarKer_kKreinSpace`, `exists_indefinite_vectors_kKreinSpace`, `phiMapBall`,
  `phiMapBall_mem_unitBallC2_iff`, `phiMapBall_mapsTo_unitBallC2`, `le_one_of_mapsTo_phiMapBall`,
  `vanishingSubmodule_ball_eq_bot`, `kernel_restrictedBergman_ball`,
  `exists_polarized_kreinIsometry_restrictedBergman`,
  `exists_linear_kreinIsometry_restrictedBergman`, `exists_linear_kreinIsometry_diskBergman`,
  `exists_linear_kreinIsometry_diskBergman_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2508_17698

/-! ### Indefinite Kernel $K(\mathbf{z}, \boldsymbol{\lambda})$ and Euclidean Ball $\mathbb{B}_2$ -/

/-- The indefinite kernel
$K(\mathbf{z}, \boldsymbol{\lambda}) = (1 - \langle \mathbf{z},
\boldsymbol{\lambda} \rangle_{\mathcal{K}})^{-1}$ on $\mathbb{C}^2 \times \mathbb{C}^2$. -/
def indefiniteKernel (z lam : Fin 2 → ℂ) : ℂ := (1 - kInner z lam)⁻¹

/-- Definitional formula for `indefiniteKernel`. -/
theorem indefiniteKernel_def (z lam : Fin 2 → ℂ) :
    indefiniteKernel z lam = (1 - kInner z lam)⁻¹ := by rfl

/-- Hermitian conjugate symmetry of `indefiniteKernel`. -/
theorem indefiniteKernel_conj_symm (z lam : Fin 2 → ℂ) :
    conj (indefiniteKernel z lam) = indefiniteKernel lam z := by
  rw [indefiniteKernel_def, indefiniteKernel_def, map_inv₀, map_sub, map_one, kInner_conj_symm]

/-- `indefiniteKernel z lam` is nonzero whenever `kInner z lam ≠ 1`. -/
theorem indefiniteKernel_ne_zero {z lam : Fin 2 → ℂ} (h : kInner z lam ≠ 1) :
    indefiniteKernel z lam ≠ 0 := inv_ne_zero (sub_ne_zero.mpr h.symm)

/-- Pulling `indefiniteKernel` back along `phiMap` recovers the Bergman kernel on $\mathbb{D}$:
$K(\Phi(z), \Phi(\lambda)) = k(z, \lambda)$. -/
@[simp] theorem indefiniteKernel_phiMap (z lam : ℂ) :
    indefiniteKernel (phiMap z) (phiMap lam) = bergmanKernelDisk z lam :=
  (bergmanKernelDisk_eq_inv_one_sub_kInner z lam).symm

/-- The open Euclidean unit ball
$\mathbb{B}_2 = \{\mathbf{z} \in \mathbb{C}^2 : |z_1|^2 + |z_2|^2 < 1\}$. -/
abbrev unitBallC2 : Set (EuclideanSpace ℂ (Fin 2)) :=
  Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1

private lemma norm_sq_euclideanSpace_two (z : EuclideanSpace ℂ (Fin 2)) :
    ‖z‖ ^ 2 = ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Coordinate characterization of membership in `unitBallC2`:
`z ∈ unitBallC2 ↔ ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 < 1`. -/
theorem mem_unitBallC2_iff_norm_sq {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ unitBallC2 ↔ ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 < 1 := by
  rw [mem_ball_zero_iff, ← norm_sq_euclideanSpace_two]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩

/-- The origin belongs to `unitBallC2`. -/
theorem zero_mem_unitBallC2 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ unitBallC2 :=
  mem_ball_self zero_lt_one

/-- Inclusion $\mathbb{B}_2 \subseteq \Omega$: every point in the open Euclidean unit ball lies in
the hyperbolic ball `omegaBall`. -/
theorem unitBallC2_subset_omegaBall : ∀ z ∈ unitBallC2, z.ofLp ∈ omegaBall := fun z hz ↦ by
  rw [mem_omegaBall_iff_norm]; nlinarith [mem_unitBallC2_iff_norm_sq.mp hz, sq_nonneg ‖z.ofLp 1‖]

/-- Two-coordinate Cauchy–Schwarz majorant
$|z_1 \overline{\lambda_1}| + |z_2 \overline{\lambda_2}| \le
\|\mathbf{z}\| \|\boldsymbol{\lambda}\|$ on `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_abs_kInner_le_norm_mul (z lam : EuclideanSpace ℂ (Fin 2)) :
    ‖z.ofLp 0 * conj (lam.ofLp 0)‖ + ‖z.ofLp 1 * conj (lam.ofLp 1)‖ ≤ ‖z‖ * ‖lam‖ := by
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have hsq : (‖z.ofLp 0‖ * ‖lam.ofLp 0‖ + ‖z.ofLp 1‖ * ‖lam.ofLp 1‖) ^ 2 ≤ (‖z‖ * ‖lam‖) ^ 2 := by
    rw [mul_pow, norm_sq_euclideanSpace_two z, norm_sq_euclideanSpace_two lam]
    nlinarith [sq_nonneg (‖z.ofLp 0‖ * ‖lam.ofLp 1‖ - ‖z.ofLp 1‖ * ‖lam.ofLp 0‖)]
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg lam), norm_nonneg (z.ofLp 0),
    norm_nonneg (lam.ofLp 0), norm_nonneg (z.ofLp 1), norm_nonneg (lam.ofLp 1)]

/-- Uniform geometric majorant
$(|z_1 \overline{\lambda_1}| + |z_2 \overline{\lambda_2}|)^n \le r^n$ when
$|z_1|^2 + |z_2|^2 \le r$ and $|\lambda_1|^2 + |\lambda_2|^2 \le r$. -/
theorem abs_kInner_pow_le_of_norm_sq_le {z lam : EuclideanSpace ℂ (Fin 2)} {r : ℝ}
    (hz : ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 ≤ r)
    (hlam : ‖lam.ofLp 0‖ ^ 2 + ‖lam.ofLp 1‖ ^ 2 ≤ r) (n : ℕ) :
    (‖z.ofLp 0 * conj (lam.ofLp 0)‖ + ‖z.ofLp 1 * conj (lam.ofLp 1)‖) ^ n ≤ r ^ n := by
  have hr0 : 0 ≤ r := le_trans (by positivity) hz
  have hsq : (‖z‖ * ‖lam‖) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow, norm_sq_euclideanSpace_two z, norm_sq_euclideanSpace_two lam, sq r]
    exact mul_le_mul hz hlam (by positivity) hr0
  have h1 : ‖z‖ * ‖lam‖ ≤ r := by nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg lam)]
  exact pow_le_pow_left₀ (by positivity) ((norm_abs_kInner_le_norm_mul z lam).trans h1) n

/-- On `unitBallC2 × unitBallC2`, the modulus sum
`‖z.ofLp 0 * conj (lam.ofLp 0)‖ + ‖z.ofLp 1 * conj (lam.ofLp 1)‖` is strictly less than `1`. -/
theorem norm_abs_kInner_lt_one {z lam : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ unitBallC2) (hlam : lam ∈ unitBallC2) :
    ‖z.ofLp 0 * conj (lam.ofLp 0)‖ + ‖z.ofLp 1 * conj (lam.ofLp 1)‖ < 1 :=
  (norm_abs_kInner_le_norm_mul z lam).trans_lt
    (by nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hlam,
      norm_nonneg z, norm_nonneg lam])

/-- On `unitBallC2 × unitBallC2`, `‖kInner z.ofLp lam.ofLp‖ < 1`. -/
theorem norm_kInner_lt_one_of_mem_unitBallC2 {z lam : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ unitBallC2) (hlam : lam ∈ unitBallC2) : ‖kInner z.ofLp lam.ofLp‖ < 1 := by
  rw [kInner_def]; exact (norm_sub_le _ _).trans_lt (norm_abs_kInner_lt_one hz hlam)

/-- Summability of the absolute geometric series
`∑' n, (‖z.ofLp 0 * conj (lam.ofLp 0)‖ + ‖z.ofLp 1 * conj (lam.ofLp 1)‖) ^ n` on
`unitBallC2 × unitBallC2`. -/
theorem summable_abs_kInner_pow {z lam : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ unitBallC2) (hlam : lam ∈ unitBallC2) :
    Summable (fun n : ℕ ↦ (‖z.ofLp 0 * conj (lam.ofLp 0)‖ + ‖z.ofLp 1 * conj (lam.ofLp 1)‖) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (norm_abs_kInner_lt_one hz hlam)

/-- Geometric power-series expansion
$K(\mathbf{z}, \boldsymbol{\lambda}) = \sum_{n=0}^\infty \langle \mathbf{z},
\boldsymbol{\lambda} \rangle_{\mathcal{K}}^n$ on $\mathbb{B}_2 \times \mathbb{B}_2$. -/
theorem hasSum_indefiniteKernel {z lam : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ unitBallC2) (hlam : lam ∈ unitBallC2) :
    HasSum (fun n : ℕ ↦ kInner z.ofLp lam.ofLp ^ n) (indefiniteKernel z.ofLp lam.ofLp) := by
  rw [indefiniteKernel_def]
  exact hasSum_geometric_of_norm_lt_one (norm_kInner_lt_one_of_mem_unitBallC2 hz hlam)

private lemma sum_range_split_parity {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (n + 1), f k =
      (∑ l ∈ Finset.range (n / 2 + 1), f (2 * l)) +
        ∑ l ∈ Finset.Icc 1 ((n + 1) / 2), f (2 * l - 1) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  congr 1
  · refine Finset.sum_nbij' (fun k ↦ k / 2) (fun l ↦ 2 * l) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro l hl
      simp only [Finset.mem_range, Finset.mem_filter] at hl ⊢
      exact ⟨by omega, even_two_mul l⟩
    · intro k hk; obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hk).2; omega
    · intro _ _; omega
    · intro k hk; obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hk).2; congr 1; omega
  · refine Finset.sum_nbij' (fun k ↦ k / 2 + 1) (fun l ↦ 2 * l - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hk
      obtain ⟨m, rfl⟩ := hk.2; rw [Finset.mem_Icc]; omega
    · intro l hl
      rw [Finset.mem_Icc] at hl
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd]
      exact ⟨by omega, ⟨l - 1, by omega⟩⟩
    · intro k hk
      simp only [Finset.mem_filter, Nat.not_even_iff_odd] at hk
      obtain ⟨m, rfl⟩ := hk.2; omega
    · intro l hl; rw [Finset.mem_Icc] at hl; omega
    · intro k hk
      simp only [Finset.mem_filter, Nat.not_even_iff_odd] at hk
      obtain ⟨m, rfl⟩ := hk.2; congr 1; omega

/-- Binomial parity decomposition of $\langle \mathbf{u}, \mathbf{v} \rangle_{\mathcal{K}}^n$ into
even and odd powers of $u_2 \overline{v_2}$. -/
theorem kInner_pow_eq_even_sub_odd (u v : Fin 2 → ℂ) (n : ℕ) :
    kInner u v ^ n =
      (∑ l ∈ Finset.range (n / 2 + 1),
          (n.choose (2 * l) : ℂ) * (u 0 * conj (v 0)) ^ (n - 2 * l) *
            (u 1 * conj (v 1)) ^ (2 * l)) -
        ∑ l ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose (2 * l - 1) : ℂ) * (u 0 * conj (v 0)) ^ (n - (2 * l - 1)) *
            (u 1 * conj (v 1)) ^ (2 * l - 1) := by
  set a : ℂ := u 0 * conj (v 0)
  set b : ℂ := u 1 * conj (v 1)
  have hpow : kInner u v ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a ^ (n - k) * (-b) ^ k := by
    rw [kInner_def, show a - b = (-b) + a by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpow, sum_range_split_parity, sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [(even_two_mul l).neg_pow]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hodd : Odd (2 * l - 1) := ⟨l - 1, by omega⟩
    rw [hodd.neg_pow]; ring

/-! ### Even and Odd Kernels $K_+, K_-$, $\ell^2(\mathbb{N} \times \mathbb{N})$ Gram Realization,
and Spaces $\mathcal{H}_+, \mathcal{H}_-$ -/

/-- Even-degree kernel $K_+(\mathbf{z}, \boldsymbol{\lambda})$ on $\mathbb{B}_2 \times \mathbb{B}_2$
collecting all terms of even degree in $z_2 \overline{\lambda_2}$. -/
def kPlusKernel (z lam : unitBallC2) : ℂ :=
  ∑' n : ℕ, ∑ l ∈ Finset.range (n / 2 + 1),
    (n.choose (2 * l) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - 2 * l) *
      (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l)

/-- Definitional expansion of `kPlusKernel`. -/
theorem kPlusKernel_def (z lam : unitBallC2) :
    kPlusKernel z lam =
      ∑' n : ℕ, ∑ l ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * l) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - 2 * l) *
          (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l) := by
  rfl

/-- Odd-degree kernel $K_-(\mathbf{z}, \boldsymbol{\lambda})$ on $\mathbb{B}_2 \times \mathbb{B}_2$
collecting all terms of odd degree in $z_2 \overline{\lambda_2}$. -/
def kMinusKernel (z lam : unitBallC2) : ℂ :=
  ∑' n : ℕ, ∑ l ∈ Finset.Icc 1 ((n + 1) / 2),
    (n.choose (2 * l - 1) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - (2 * l - 1)) *
      (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l - 1)

/-- Definitional expansion of `kMinusKernel`. -/
theorem kMinusKernel_def (z lam : unitBallC2) :
    kMinusKernel z lam =
      ∑' n : ℕ, ∑ l ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * l - 1) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - (2 * l - 1)) *
          (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l - 1) := by
  rfl

private lemma even_odd_real_sum_eq_add_pow (a b : ℝ) (n : ℕ) :
    (∑ l ∈ Finset.range (n / 2 + 1), (n.choose (2 * l) : ℝ) * a ^ (n - 2 * l) * b ^ (2 * l)) +
      (∑ l ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * l - 1) : ℝ) * a ^ (n - (2 * l - 1)) * b ^ (2 * l - 1)) =
      (a + b) ^ n := by
  rw [← sum_range_split_parity n (fun k ↦ (n.choose k : ℝ) * a ^ (n - k) * b ^ k),
    show a + b = b + a by ring, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma summable_kPlusKernel_series (z lam : unitBallC2) :
    Summable fun n : ℕ ↦ ∑ l ∈ Finset.range (n / 2 + 1),
      (n.choose (2 * l) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - 2 * l) *
        (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l) := by
  set a : ℝ := ‖z.1.ofLp 0 * conj (lam.1.ofLp 0)‖
  set b : ℝ := ‖z.1.ofLp 1 * conj (lam.1.ofLp 1)‖
  refine Summable.of_norm_bounded (summable_abs_kInner_pow z.2 lam.2) fun n ↦ ?_
  rw [← even_odd_real_sum_eq_add_pow a b n]
  refine (norm_sum_le _ _).trans ((le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]

private lemma summable_kMinusKernel_series (z lam : unitBallC2) :
    Summable fun n : ℕ ↦ ∑ l ∈ Finset.Icc 1 ((n + 1) / 2),
      (n.choose (2 * l - 1) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - (2 * l - 1)) *
        (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l - 1) := by
  set a : ℝ := ‖z.1.ofLp 0 * conj (lam.1.ofLp 0)‖
  set b : ℝ := ‖z.1.ofLp 1 * conj (lam.1.ofLp 1)‖
  refine Summable.of_norm_bounded (summable_abs_kInner_pow z.2 lam.2) fun n ↦ ?_
  rw [← even_odd_real_sum_eq_add_pow a b n]
  refine (norm_sum_le _ _).trans ((le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]

/-- Decomposition of the indefinite kernel on $\mathbb{B}_2 \times \mathbb{B}_2$ as the difference
$K(\mathbf{z}, \boldsymbol{\lambda}) = K_+(\mathbf{z}, \boldsymbol{\lambda}) -
K_-(\mathbf{z}, \boldsymbol{\lambda})$. -/
theorem indefiniteKernel_eq_kPlusKernel_sub_kMinusKernel (z lam : unitBallC2) :
    indefiniteKernel z.1.ofLp lam.1.ofLp = kPlusKernel z lam - kMinusKernel z lam := by
  rw [← (hasSum_indefiniteKernel z.2 lam.2).tsum_eq, kPlusKernel_def, kMinusKernel_def,
    ← (summable_kPlusKernel_series z lam).tsum_sub (summable_kMinusKernel_series z lam)]
  exact tsum_congr fun n ↦ kInner_pow_eq_even_sub_odd z.1.ofLp lam.1.ofLp n

/-- The sum $K_+(\mathbf{z}, \boldsymbol{\lambda}) + K_-(\mathbf{z}, \boldsymbol{\lambda})$ equals
the Drury–Arveson kernel $(1 - (z_1 \overline{\lambda_1} + z_2 \overline{\lambda_2}))^{-1}$ on
$\mathbb{B}_2 \times \mathbb{B}_2$. -/
theorem kPlusKernel_add_kMinusKernel (z lam : unitBallC2) :
    kPlusKernel z lam + kMinusKernel z lam =
      (1 - (z.1.ofLp 0 * conj (lam.1.ofLp 0) + z.1.ofLp 1 * conj (lam.1.ofLp 1)))⁻¹ := by
  set w : ℂ := z.1.ofLp 0 * conj (lam.1.ofLp 0) + z.1.ofLp 1 * conj (lam.1.ofLp 1)
  have hw : ‖w‖ < 1 := (norm_add_le _ _).trans_lt (norm_abs_kInner_lt_one z.2 lam.2)
  rw [kPlusKernel_def, kMinusKernel_def,
    ← (summable_kPlusKernel_series z lam).tsum_add (summable_kMinusKernel_series z lam),
    ← (hasSum_geometric_of_norm_lt_one hw).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← sum_range_split_parity n
    (fun k ↦ (n.choose k : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - k) *
      (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ k),
    show w = z.1.ofLp 1 * conj (lam.1.ofLp 1) + z.1.ofLp 0 * conj (lam.1.ofLp 0) by ring, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private def evenIndexEquiv : ℕ × ℕ ≃ Σ n : ℕ, ↥(Finset.range (n / 2 + 1)) where
  toFun pl := ⟨pl.1 + 2 * pl.2, ⟨pl.2, Finset.mem_range.mpr (by omega)⟩⟩
  invFun nl := (nl.1 - 2 * nl.2.1, nl.2.1)
  left_inv _ := Prod.ext (by dsimp; omega) rfl
  right_inv := fun ⟨n, ⟨l, hl⟩⟩ ↦ by
    rw [Finset.mem_range] at hl; ext <;> [ (dsimp; omega); rfl ]

private def oddIndexEquiv : ℕ × ℕ ≃ Σ n : ℕ, ↥(Finset.Icc 1 ((n + 1) / 2)) where
  toFun pl := ⟨pl.1 + 2 * pl.2 + 1, ⟨pl.2 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  invFun nl := (nl.1 - (2 * nl.2.1 - 1), nl.2.1 - 1)
  left_inv _ := Prod.ext (by dsimp; omega) rfl
  right_inv := fun ⟨n, ⟨l, hl⟩⟩ ↦ by
    rw [Finset.mem_Icc] at hl; ext <;> (dsimp; omega)

private def xiPlusRaw (z : unitBallC2) (pl : ℕ × ℕ) : ℂ :=
  ((Real.sqrt (Nat.choose (pl.1 + 2 * pl.2) (2 * pl.2)) : ℝ) : ℂ) *
    conj (z.1.ofLp 0) ^ pl.1 * conj (z.1.ofLp 1) ^ (2 * pl.2)

private def xiMinusRaw (z : unitBallC2) (pl : ℕ × ℕ) : ℂ :=
  ((Real.sqrt (Nat.choose (pl.1 + 2 * pl.2 + 1) (2 * pl.2 + 1)) : ℝ) : ℂ) *
    conj (z.1.ofLp 0) ^ pl.1 * conj (z.1.ofLp 1) ^ (2 * pl.2 + 1)

private lemma conj_xiTerm_mul (z lam : unitBallC2) (p m : ℕ) :
    conj (((Real.sqrt (Nat.choose (p + m) m) : ℝ) : ℂ) *
        conj (z.1.ofLp 0) ^ p * conj (z.1.ofLp 1) ^ m) *
      (((Real.sqrt (Nat.choose (p + m) m) : ℝ) : ℂ) *
        conj (lam.1.ofLp 0) ^ p * conj (lam.1.ofLp 1) ^ m) =
      (Nat.choose (p + m) m : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ p *
        (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ m := by
  simp only [map_mul, map_pow, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hsq : ((Real.sqrt (Nat.choose (p + m) m) : ℝ) : ℂ) *
      ((Real.sqrt (Nat.choose (p + m) m) : ℝ) : ℂ) = (Nat.choose (p + m) m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [mul_pow, mul_pow]
  linear_combination
    (z.1.ofLp 0 ^ p * conj (lam.1.ofLp 0) ^ p * z.1.ofLp 1 ^ m * conj (lam.1.ofLp 1) ^ m) * hsq

private lemma summable_even_double_norm (z lam : unitBallC2) :
    Summable fun pl : ℕ × ℕ ↦ ‖conj (xiPlusRaw z pl) * xiPlusRaw lam pl‖ := by
  rw [← evenIndexEquiv.symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  set a : ℝ := ‖z.1.ofLp 0 * conj (lam.1.ofLp 0)‖
  set b : ℝ := ‖z.1.ofLp 1 * conj (lam.1.ofLp 1)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_abs_kInner_pow z.2 lam.2)
  rw [tsum_fintype, Finset.univ_eq_attach, ← even_odd_real_sum_eq_add_pow a b n,
    ← (Finset.range (n / 2 + 1)).sum_attach
      (fun l ↦ (n.choose (2 * l) : ℝ) * a ^ (n - 2 * l) * b ^ (2 * l))]
  refine (le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hn : n - 2 * l.1 + 2 * l.1 = n := by have := Finset.mem_range.mp l.2; omega
  change ‖conj (xiPlusRaw z (n - 2 * l.1, l.1)) * xiPlusRaw lam (n - 2 * l.1, l.1)‖ = _
  rw [xiPlusRaw, xiPlusRaw, conj_xiTerm_mul, hn, norm_mul, norm_mul, Complex.norm_natCast,
    norm_pow, norm_pow]

private lemma summable_odd_double_norm (z lam : unitBallC2) :
    Summable fun pl : ℕ × ℕ ↦ ‖conj (xiMinusRaw z pl) * xiMinusRaw lam pl‖ := by
  rw [← oddIndexEquiv.symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  set a : ℝ := ‖z.1.ofLp 0 * conj (lam.1.ofLp 0)‖
  set b : ℝ := ‖z.1.ofLp 1 * conj (lam.1.ofLp 1)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_abs_kInner_pow z.2 lam.2)
  rw [tsum_fintype, Finset.univ_eq_attach, ← even_odd_real_sum_eq_add_pow a b n,
    ← (Finset.Icc 1 ((n + 1) / 2)).sum_attach
      (fun l ↦ (n.choose (2 * l - 1) : ℝ) * a ^ (n - (2 * l - 1)) * b ^ (2 * l - 1))]
  refine (le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hl := Finset.mem_Icc.mp l.2
  have hl1 : 2 * (l.1 - 1) + 1 = 2 * l.1 - 1 := by omega
  have hn : n - (2 * l.1 - 1) + (2 * (l.1 - 1) + 1) = n := by omega
  change ‖conj (xiMinusRaw z (n - (2 * l.1 - 1), l.1 - 1)) *
    xiMinusRaw lam (n - (2 * l.1 - 1), l.1 - 1)‖ = _
  rw [xiMinusRaw, xiMinusRaw, show n - (2 * l.1 - 1) + 2 * (l.1 - 1) + 1 =
    n - (2 * l.1 - 1) + (2 * (l.1 - 1) + 1) by omega, conj_xiTerm_mul, hn, hl1, norm_mul,
    norm_mul, Complex.norm_natCast, norm_pow, norm_pow]

private lemma memℓp_xiPlusRaw (z : unitBallC2) : Memℓp (xiPlusRaw z) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (summable_even_double_norm z z).congr fun pl ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_conj, sq]

private lemma memℓp_xiMinusRaw (z : unitBallC2) : Memℓp (xiMinusRaw z) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (summable_odd_double_norm z z).congr fun pl ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_conj, sq]

/-- Feature vector $\xi_+(\mathbf{z}) \in \ell^2(\mathbb{N} \times \mathbb{N})$ realizing the even
kernel $K_+(\mathbf{z}, \boldsymbol{\lambda})$ as a Hilbert inner product. -/
def xiPlus (z : unitBallC2) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  ⟨xiPlusRaw z, memℓp_xiPlusRaw z⟩

/-- Coordinate formula for `xiPlus z` at `(p, l)`. -/
@[simp, grind =]
theorem xiPlus_apply (z : unitBallC2) (p l : ℕ) :
    xiPlus z (p, l) =
      ((Real.sqrt (Nat.choose (p + 2 * l) (2 * l)) : ℝ) : ℂ) *
        conj (z.1.ofLp 0) ^ p * conj (z.1.ofLp 1) ^ (2 * l) := by
  rfl

/-- Feature vector $\xi_-(\mathbf{z}) \in \ell^2(\mathbb{N} \times \mathbb{N})$ realizing the odd
kernel $K_-(\mathbf{z}, \boldsymbol{\lambda})$ as a Hilbert inner product. -/
def xiMinus (z : unitBallC2) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  ⟨xiMinusRaw z, memℓp_xiMinusRaw z⟩

/-- Coordinate formula for `xiMinus z` at `(p, l)`. -/
@[simp, grind =]
theorem xiMinus_apply (z : unitBallC2) (p l : ℕ) :
    xiMinus z (p, l) =
      ((Real.sqrt (Nat.choose (p + 2 * l + 1) (2 * l + 1)) : ℝ) : ℂ) *
        conj (z.1.ofLp 0) ^ p * conj (z.1.ofLp 1) ^ (2 * l + 1) := by
  rfl

/-- Gram identity $\langle \xi_+(\mathbf{z}), \xi_+(\boldsymbol{\lambda}) \rangle_{\ell^2} =
K_+(\mathbf{z}, \boldsymbol{\lambda})$ on $\mathbb{B}_2 \times \mathbb{B}_2$. -/
theorem inner_xiPlus_xiPlus (z lam : unitBallC2) :
    ⟪xiPlus z, xiPlus lam⟫_ℂ = kPlusKernel z lam := by
  rw [lp.inner_eq_tsum]
  have hs : Summable fun s : (Σ n : ℕ, ↥(Finset.range (n / 2 + 1))) ↦
      ⟪xiPlus z (evenIndexEquiv.symm s), xiPlus lam (evenIndexEquiv.symm s)⟫_ℂ :=
    evenIndexEquiv.symm.summable_iff.mpr (lp.summable_inner (xiPlus z) (xiPlus lam))
  rw [← evenIndexEquiv.symm.tsum_eq, hs.tsum_sigma, kPlusKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach,
    ← (Finset.range (n / 2 + 1)).sum_attach (fun l ↦
      (n.choose (2 * l) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - 2 * l) *
        (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hn : n - 2 * l.1 + 2 * l.1 = n := by have := Finset.mem_range.mp l.2; omega
  change ⟪xiPlusRaw z (n - 2 * l.1, l.1), xiPlusRaw lam (n - 2 * l.1, l.1)⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm, xiPlusRaw, xiPlusRaw, conj_xiTerm_mul, hn]

/-- Gram identity $\langle \xi_-(\mathbf{z}), \xi_-(\boldsymbol{\lambda}) \rangle_{\ell^2} =
K_-(\mathbf{z}, \boldsymbol{\lambda})$ on $\mathbb{B}_2 \times \mathbb{B}_2$. -/
theorem inner_xiMinus_xiMinus (z lam : unitBallC2) :
    ⟪xiMinus z, xiMinus lam⟫_ℂ = kMinusKernel z lam := by
  rw [lp.inner_eq_tsum]
  have hs : Summable fun s : (Σ n : ℕ, ↥(Finset.Icc 1 ((n + 1) / 2))) ↦
      ⟪xiMinus z (oddIndexEquiv.symm s), xiMinus lam (oddIndexEquiv.symm s)⟫_ℂ :=
    oddIndexEquiv.symm.summable_iff.mpr (lp.summable_inner (xiMinus z) (xiMinus lam))
  rw [← oddIndexEquiv.symm.tsum_eq, hs.tsum_sigma, kMinusKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach,
    ← (Finset.Icc 1 ((n + 1) / 2)).sum_attach (fun l ↦
      (n.choose (2 * l - 1) : ℂ) * (z.1.ofLp 0 * conj (lam.1.ofLp 0)) ^ (n - (2 * l - 1)) *
        (z.1.ofLp 1 * conj (lam.1.ofLp 1)) ^ (2 * l - 1))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := Finset.mem_Icc.mp l.2
  have hl1 : 2 * (l.1 - 1) + 1 = 2 * l.1 - 1 := by omega
  have hn : n - (2 * l.1 - 1) + (2 * (l.1 - 1) + 1) = n := by omega
  change ⟪xiMinusRaw z (n - (2 * l.1 - 1), l.1 - 1),
    xiMinusRaw lam (n - (2 * l.1 - 1), l.1 - 1)⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm, xiMinusRaw, xiMinusRaw,
    show n - (2 * l.1 - 1) + 2 * (l.1 - 1) + 1 =
      n - (2 * l.1 - 1) + (2 * (l.1 - 1) + 1) by omega, conj_xiTerm_mul, hn, hl1]

/-- Hermitian conjugate symmetry of `kPlusKernel`. -/
theorem kPlusKernel_conj_symm (z lam : unitBallC2) :
    conj (kPlusKernel z lam) = kPlusKernel lam z := by
  rw [← inner_xiPlus_xiPlus, ← inner_xiPlus_xiPlus, inner_conj_symm]

/-- Hermitian conjugate symmetry of `kMinusKernel`. -/
theorem kMinusKernel_conj_symm (z lam : unitBallC2) :
    conj (kMinusKernel z lam) = kMinusKernel lam z := by
  rw [← inner_xiMinus_xiMinus, ← inner_xiMinus_xiMinus, inner_conj_symm]

/-- Operator-valued kernel matrix on $\mathbb{B}_2 \times \mathbb{B}_2$ induced by `kPlusKernel`. -/
def kPlusMatrix : Matrix unitBallC2 unitBallC2 (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun z lam ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (kPlusKernel z lam)

/-- Evaluation of `kPlusMatrix z lam` at a scalar `c`. -/
@[simp, grind =] theorem kPlusMatrix_apply (z lam : unitBallC2) (c : ℂ) :
    kPlusMatrix z lam c = c * kPlusKernel z lam := by rfl

/-- Operator-valued kernel matrix on $\mathbb{B}_2 \times \mathbb{B}_2$ induced by
`kMinusKernel`. -/
def kMinusMatrix : Matrix unitBallC2 unitBallC2 (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun z lam ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (kMinusKernel z lam)

/-- Evaluation of `kMinusMatrix z lam` at a scalar `c`. -/
@[simp, grind =] theorem kMinusMatrix_apply (z lam : unitBallC2) (c : ℂ) :
    kMinusMatrix z lam c = c * kMinusKernel z lam := by rfl

private lemma posSemidef_smulRight_of_gram {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {k : X → X → ℂ} (ξ : X → E)
    (hk : ∀ x y : X, ⟪ξ x, ξ y⟫_ℂ = k x y) :
    (Matrix.of fun x y ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (k x y)).PosSemidef := by
  let M : Matrix X X (ℂ →L[ℂ] ℂ) :=
    Matrix.of fun x y ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (k x y)
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y; refine ext_inner_right ℂ fun w ↦ ?_
    rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪(1 : ℂ), w * k y x⟫_ℂ = ⟪(1 : ℂ) * k x y, w⟫_ℂ
    rw [RCLike.inner_apply, RCLike.inner_apply, ← hk y x, ← hk x y, map_one, one_mul, mul_one,
      inner_conj_symm]
  · have hterm : ∀ (x x' : X) (w w' : ℂ), ⟪M x' x w, w'⟫_ℂ = ⟪w • ξ x, w' • ξ x'⟫_ℂ :=
      fun x x' w w' ↦ by
        change ⟪w * k x' x, w'⟫_ℂ = ⟪w • ξ x, w' • ξ x'⟫_ℂ
        rw [RCLike.inner_apply, ← hk x' x, map_mul, inner_conj_symm, inner_smul_left,
          inner_smul_right]; ring
    have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) =
        ⟪vv.sum fun x w ↦ w • ξ x, vv.sum fun x' w' ↦ w' • ξ x'⟫_ℂ := by
      simp_rw [hterm, Finsupp.sum, sum_inner, inner_sum]
    rw [hsum]; exact inner_self_nonneg

/-- Positive semidefiniteness of `kPlusMatrix` on $\mathbb{B}_2 \times \mathbb{B}_2$. -/
theorem posSemidef_kPlusMatrix : kPlusMatrix.PosSemidef :=
  posSemidef_smulRight_of_gram xiPlus inner_xiPlus_xiPlus

/-- Positive semidefiniteness of `kMinusMatrix` on $\mathbb{B}_2 \times \mathbb{B}_2$. -/
theorem posSemidef_kMinusMatrix : kMinusMatrix.PosSemidef :=
  posSemidef_smulRight_of_gram xiMinus inner_xiMinus_xiMinus

/-- `Fact` instance registering `posSemidef_kPlusMatrix`. -/
instance instFactPosSemidefKPlusMatrix : Fact kPlusMatrix.PosSemidef := ⟨posSemidef_kPlusMatrix⟩

/-- `Fact` instance registering `posSemidef_kMinusMatrix`. -/
instance instFactPosSemidefKMinusMatrix : Fact kMinusMatrix.PosSemidef := ⟨posSemidef_kMinusMatrix⟩

/-- The reproducing kernel Hilbert space $\mathcal{H}_+$ on $\mathbb{B}_2$ generated by $K_+$. -/
abbrev HPlusSpace : Type := RKHS.OfKernel kPlusMatrix

/-- The reproducing kernel Hilbert space $\mathcal{H}_-$ on $\mathbb{B}_2$ generated by $K_-$. -/
abbrev HMinusSpace : Type := RKHS.OfKernel kMinusMatrix

/-- Pointwise evaluation of `RKHS.kerFun HPlusSpace lam c` at `z`. -/
theorem kerFun_hPlusSpace_apply (lam z : unitBallC2) (c : ℂ) :
    RKHS.kerFun HPlusSpace lam c z = c * kPlusKernel z lam := by
  rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, kPlusMatrix_apply]

/-- Pointwise evaluation of `RKHS.kerFun HMinusSpace lam c` at `z`. -/
theorem kerFun_hMinusSpace_apply (lam z : unitBallC2) (c : ℂ) :
    RKHS.kerFun HMinusSpace lam c z = c * kMinusKernel z lam := by
  rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, kMinusMatrix_apply]

/-! ### $z_2$-Parity Disjointness and Krein Space $\mathcal{K}_K(\mathbb{B}_2)$ -/

/-- Second-coordinate sign involution $(z_1, z_2) \mapsto (z_1, -z_2)$ on $\mathbb{B}_2$. -/
def ballFlip (z : unitBallC2) : unitBallC2 :=
  ⟨WithLp.toLp 2 ![z.1.ofLp 0, -z.1.ofLp 1], by
    rw [mem_unitBallC2_iff_norm_sq]; simpa [norm_neg] using mem_unitBallC2_iff_norm_sq.mp z.2⟩

/-- First coordinate of `ballFlip z`. -/
@[simp, grind =] theorem ballFlip_ofLp_zero (z : unitBallC2) :
    (ballFlip z).1.ofLp 0 = z.1.ofLp 0 := by rfl

/-- Second coordinate of `ballFlip z`. -/
@[simp, grind =] theorem ballFlip_ofLp_one (z : unitBallC2) :
    (ballFlip z).1.ofLp 1 = -z.1.ofLp 1 := by rfl

/-- Involutivity of `ballFlip` on `unitBallC2`. -/
@[simp] theorem ballFlip_ballFlip (z : unitBallC2) : ballFlip (ballFlip z) = z := by
  ext i; fin_cases i <;> simp [ballFlip]

/-- Evenness of $K_+(\mathbf{z}, \boldsymbol{\lambda})$ in the second coordinate of $\mathbf{z}$. -/
theorem kPlusKernel_ballFlip_left (z lam : unitBallC2) :
    kPlusKernel (ballFlip z) lam = kPlusKernel z lam := by
  rw [kPlusKernel_def, kPlusKernel_def]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ballFlip_ofLp_zero, ballFlip_ofLp_one, neg_mul, (even_two_mul l).neg_pow]

/-- Oddness of $K_-(\mathbf{z}, \boldsymbol{\lambda})$ in the second coordinate of $\mathbf{z}$. -/
theorem kMinusKernel_ballFlip_left (z lam : unitBallC2) :
    kMinusKernel (ballFlip z) lam = -kMinusKernel z lam := by
  rw [kMinusKernel_def, kMinusKernel_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hodd : Odd (2 * l - 1) := ⟨l - 1, by omega⟩
  rw [ballFlip_ofLp_zero, ballFlip_ofLp_one, neg_mul, hodd.neg_pow]; ring

/-- Every function in $\mathcal{H}_+$ is even in $z_2$: `fp (ballFlip z) = fp z`. -/
theorem hPlusSpace_ballFlip (fp : HPlusSpace) (z : unitBallC2) : fp (ballFlip z) = fp z := by
  let S : Submodule ℂ HPlusSpace :=
    Submodule.span ℂ {RKHS.kerFun HPlusSpace lam v | (lam : unitBallC2) (v : ℂ)}
  have hdense : Dense (S : Set HPlusSpace) :=
    S.dense_iff_topologicalClosure_eq_top.mpr (RKHS.kerFun_dense HPlusSpace)
  have hspan : Set.EqOn (RKHS.eval HPlusSpace (ballFlip z)) (RKHS.eval HPlusSpace z) S :=
    fun _ hg ↦ Submodule.span_induction
      (p := fun x _ ↦ RKHS.eval HPlusSpace (ballFlip z) x = RKHS.eval HPlusSpace z x)
      (by rintro _ ⟨lam, v, rfl⟩
          simp only [RKHS.eval_apply, kerFun_hPlusSpace_apply, kPlusKernel_ballFlip_left])
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun _ _ _ hx ↦ by rw [map_smul, map_smul, hx]) hg
  simpa only [RKHS.eval_apply] using congrFun (Continuous.ext_on hdense
    (RKHS.eval HPlusSpace (ballFlip z)).continuous (RKHS.eval HPlusSpace z).continuous hspan) fp

/-- Every function in $\mathcal{H}_-$ is odd in $z_2$: `fm (ballFlip z) = -fm z`. -/
theorem hMinusSpace_ballFlip (fm : HMinusSpace) (z : unitBallC2) : fm (ballFlip z) = -fm z := by
  let S : Submodule ℂ HMinusSpace :=
    Submodule.span ℂ {RKHS.kerFun HMinusSpace lam v | (lam : unitBallC2) (v : ℂ)}
  have hdense : Dense (S : Set HMinusSpace) :=
    S.dense_iff_topologicalClosure_eq_top.mpr (RKHS.kerFun_dense HMinusSpace)
  have hspan : Set.EqOn (RKHS.eval HMinusSpace (ballFlip z)) (-RKHS.eval HMinusSpace z) S :=
    fun _ hg ↦ Submodule.span_induction
      (p := fun x _ ↦ RKHS.eval HMinusSpace (ballFlip z) x = (-RKHS.eval HMinusSpace z) x)
      (by rintro _ ⟨lam, v, rfl⟩
          rw [FunLike.coe_neg, Pi.neg_apply, RKHS.eval_apply, RKHS.eval_apply,
            kerFun_hMinusSpace_apply, kerFun_hMinusSpace_apply, kMinusKernel_ballFlip_left,
            mul_neg])
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun _ _ _ hx ↦ by rw [map_smul, map_smul, hx]) hg
  simpa only [FunLike.coe_neg, Pi.neg_apply, RKHS.eval_apply] using congrFun
    (Continuous.ext_on hdense (RKHS.eval HMinusSpace (ballFlip z)).continuous
      (-RKHS.eval HMinusSpace z).continuous hspan) fm

/-- Injectivity of the difference map $\Delta : (F_+, F_-) \mapsto F_+ - F_-$ from
$\mathcal{H}_+ \oplus \mathcal{H}_-$ into functions on $\mathbb{B}_2$, equivalently
$\mathcal{H}_+ \cap \mathcal{H}_- = \{0\}$. -/
theorem injective_diffGenerator_hPlus_hMinus :
    Function.Injective (RKHS.diffGenerator HPlusSpace HMinusSpace) := by
  rw [RKHS.injective_diffGenerator_iff]
  intro fp fm hfg
  have hfp0 : ∀ z : unitBallC2, fp z = 0 := fun z ↦ by
    have h2 : (2 : ℂ) * fp z = 0 := by
      calc (2 : ℂ) * fp z = fp (ballFlip z) + fp z := by rw [hPlusSpace_ballFlip fp z]; ring
        _ = fm (ballFlip z) + fm z := by rw [congrFun hfg (ballFlip z), congrFun hfg z]
        _ = 0 := by rw [hMinusSpace_ballFlip fm z]; ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨RKHS.ext fun z ↦ ?_, RKHS.ext fun z ↦ ?_⟩
  · rw [hfp0 z, RKHS.coe_zero, Pi.zero_apply]
  · rw [← congrFun hfg z, hfp0 z, RKHS.coe_zero, Pi.zero_apply]

/-- `Fact` instance registering `injective_diffGenerator_hPlus_hMinus`. -/
instance instFactInjectiveDiffGeneratorHPlusHMinus :
    Fact (Function.Injective (RKHS.diffGenerator HPlusSpace HMinusSpace)) :=
  ⟨injective_diffGenerator_hPlus_hMinus⟩

/-- The reproducing kernel Krein space $\mathcal{K}_K(\mathbb{B}_2) = \mathrm{ran}\,\Delta$ on the
open unit ball $\mathbb{B}_2 \subseteq \mathbb{C}^2$. -/
abbrev KKreinSpace : Type := RKHS.DiffSpace HPlusSpace HMinusSpace

/-- Explicit evaluation of the operator-valued Krein kernel of `KKreinSpace`:
`RKHS.kreinKernel KKreinSpace z lam 1 = indefiniteKernel z.1.ofLp lam.1.ofLp`. -/
theorem kreinKernel_kKreinSpace (z lam : unitBallC2) :
    RKHS.kreinKernel KKreinSpace z lam 1 = indefiniteKernel z.1.ofLp lam.1.ofLp := by
  rw [RKHS.kreinKernel_diffSpace, Matrix.sub_apply, FunLike.coe_sub, Pi.sub_apply,
    RKHS.OfKernel.kernel_ofKernel, RKHS.OfKernel.kernel_ofKernel, kPlusMatrix_apply,
    kMinusMatrix_apply, one_mul, one_mul, indefiniteKernel_eq_kPlusKernel_sub_kMinusKernel]

/-- Pointwise formula for the scalar Krein reproducing kernel section $K_{\boldsymbol{\lambda}}$ in
`KKreinSpace`: `K_lam(z) = indefiniteKernel z.1.ofLp lam.1.ofLp`. -/
theorem kreinScalarKer_kKreinSpace_apply (lam z : unitBallC2) :
    RKHS.kreinScalarKer KKreinSpace lam z = indefiniteKernel z.1.ofLp lam.1.ofLp := by
  rw [RKHS.kreinScalarKer_apply, kreinKernel_kKreinSpace]

/-- Reproducing identity $\langle F, K_{\boldsymbol{\lambda}} \rangle_\Delta =
F(\boldsymbol{\lambda})$ for every $F \in \mathcal{K}_K(\mathbb{B}_2)$ and
$\boldsymbol{\lambda} \in \mathbb{B}_2$. -/
theorem kreinInnerLeft_kreinScalarKer_kKreinSpace (F : KKreinSpace) (lam : unitBallC2) :
    InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace F
      (RKHS.kreinScalarKer KKreinSpace lam) = F lam :=
  RKHS.kreinInnerLeft_kreinScalarKer lam F

/-- Conjugate-first reproducing identity in `KKreinSpace`. -/
theorem kreinInner_kreinScalarKer_kKreinSpace (lam : unitBallC2) (F : KKreinSpace) :
    InnerProductSpace.KreinSpace.kreinInner KKreinSpace
      (RKHS.kreinScalarKer KKreinSpace lam) F = F lam :=
  RKHS.kreinInner_kreinScalarKer lam F

/-- Genuine indefiniteness of $\mathcal{K}_K(\mathbb{B}_2)$: there exist simultaneously a strictly
positive vector in `posSubmodule KKreinSpace`, a strictly negative vector in
`negSubmodule KKreinSpace`, and a nonzero isotropic vector whose Krein self-inner product
vanishes. -/
theorem exists_indefinite_vectors_kKreinSpace :
    ∃ (up um u0 : KKreinSpace),
      up ∈ InnerProductSpace.KreinSpace.posSubmodule KKreinSpace ∧
      0 < (InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace up up).re ∧
      um ∈ InnerProductSpace.KreinSpace.negSubmodule KKreinSpace ∧
      (InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace um um).re < 0 ∧
      u0 ≠ 0 ∧
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace u0 u0 = 0 := by
  let z0 : unitBallC2 := ⟨0, zero_mem_unitBallC2⟩
  let z1 : unitBallC2 := ⟨WithLp.toLp 2 ![0, (1 / 2 : ℂ)], by
    rw [mem_unitBallC2_iff_norm_sq]; norm_num⟩
  let ep : HPlusSpace := RKHS.kerFun HPlusSpace z0 1
  let em : HMinusSpace := RKHS.kerFun HMinusSpace z1 1
  have hxi0_ne : xiPlus z0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ x (0, 0)) h0; simp [z0] at hval
  have hxi1_ne : xiMinus z1 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ x (0, 0)) h0
    norm_num [xiMinus_apply, z1] at hval
  have hep_inner : ⟪ep, ep⟫_ℂ = ((‖xiPlus z0‖ ^ 2 : ℝ) : ℂ) := by
    rw [RKHS.kerFun_inner, kerFun_hPlusSpace_apply, one_mul, RCLike.inner_apply, map_one, mul_one,
      ← inner_xiPlus_xiPlus, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hem_inner : ⟪em, em⟫_ℂ = ((‖xiMinus z1‖ ^ 2 : ℝ) : ℂ) := by
    rw [RKHS.kerFun_inner, kerFun_hMinusSpace_apply, one_mul, RCLike.inner_apply, map_one, mul_one,
      ← inner_xiMinus_xiMinus, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hep_pos : 0 < ‖xiPlus z0‖ := norm_pos_iff.mpr hxi0_ne
  have hem_pos : 0 < ‖xiMinus z1‖ := norm_pos_iff.mpr hxi1_ne
  have hep_ne : ep ≠ 0 := fun h0 ↦ by
    have h := hep_inner
    rw [h0, inner_zero_left, eq_comm, Complex.ofReal_eq_zero] at h; nlinarith
  refine ⟨RKHS.diffMk ep 0, RKHS.diffMk 0 em,
    RKHS.diffMk (((‖xiPlus z0‖ : ℂ))⁻¹ • ep) (((‖xiMinus z1‖ : ℂ))⁻¹ • em),
    RKHS.mem_posSubmodule_diffMk_iff.mpr rfl, ?_,
    RKHS.mem_negSubmodule_diffMk_iff.mpr rfl, ?_, ?_, ?_⟩
  · rw [RKHS.kreinInnerLeft_diffMk, hep_inner, inner_zero_left, sub_zero, Complex.ofReal_re]
    positivity
  · rw [RKHS.kreinInnerLeft_diffMk, inner_zero_left, hem_inner, zero_sub, Complex.neg_re,
      Complex.ofReal_re]
    linarith [sq_pos_of_pos hem_pos]
  · intro h0
    have hfst := (RKHS.diffMk_eq_diffMk_iff.mp (h0.trans RKHS.diffMk_zero.symm)).1
    exact hep_ne ((smul_eq_zero.mp hfst).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hep_pos.ne')))
  · rw [RKHS.kreinInnerLeft_diffMk, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, hep_inner, hem_inner, map_inv₀, map_inv₀, Complex.conj_ofReal,
      Complex.conj_ofReal]
    have hnorm_cancel : ∀ {r : ℝ}, 0 < r →
        ((r : ℂ))⁻¹ * (((r : ℂ))⁻¹ * ((r ^ 2 : ℝ) : ℂ)) = 1 := fun {r} hr ↦ by
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      push_cast; field_simp [hne]
    rw [hnorm_cancel hep_pos, hnorm_cancel hem_pos, sub_self]

/-! ### Concentric Disk Restriction $L_a^2(\mathbb{D})|_{r\mathbb{D}}$ and Krein Isometric
Embedding -/

/-- The embedding $\Phi : \mathbb{C} \to \mathbb{C}^2$ viewed in `EuclideanSpace ℂ (Fin 2)`. -/
def phiMapBall (lam : ℂ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (phiMap lam)

/-- Underlying coordinate tuple of `phiMapBall lam`. -/
@[simp, grind =] theorem phiMapBall_ofLp (lam : ℂ) : (phiMapBall lam).ofLp = phiMap lam := by rfl

/-- Squared Euclidean norm `‖phiMapBall lam‖ ^ 2 = 2 * ‖lam‖ ^ 2 + ‖lam‖ ^ 4`. -/
theorem norm_sq_phiMapBall (lam : ℂ) :
    ‖phiMapBall lam‖ ^ 2 = 2 * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 := by
  rw [norm_sq_euclideanSpace_two, phiMapBall_ofLp, phiMap_apply_zero, phiMap_apply_one, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt zero_le_two]
  ring

/-- `phiMapBall lam` lies in `unitBallC2` if and only if `2 * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 < 1`. -/
theorem phiMapBall_mem_unitBallC2_iff {lam : ℂ} :
    phiMapBall lam ∈ unitBallC2 ↔ 2 * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 < 1 := by
  rw [mem_unitBallC2_iff_norm_sq, ← norm_sq_euclideanSpace_two, norm_sq_phiMapBall]

/-- Whenever `0 < r` and `2 * r ^ 2 + r ^ 4 ≤ 1`, `phiMapBall` maps `Metric.ball (0 : ℂ) r` into
`unitBallC2`. -/
theorem phiMapBall_mapsTo_unitBallC2 {r : ℝ} (hr0 : 0 < r) (hr : 2 * r ^ 2 + r ^ 4 ≤ 1) :
    Set.MapsTo phiMapBall (Metric.ball (0 : ℂ) r) unitBallC2 := by
  intro lam hlam
  rw [phiMapBall_mem_unitBallC2_iff]
  have hlt : ‖lam‖ < r := mem_ball_zero_iff.mp hlam
  have hsq : ‖lam‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg lam]
  have hpow4 : ‖lam‖ ^ 4 < r ^ 4 := by
    calc ‖lam‖ ^ 4 = (‖lam‖ ^ 2) ^ 2 := by ring
      _ < (r ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖lam‖, sq_pos_of_pos hr0]
      _ = r ^ 4 := by ring
  linarith

/-- Any radius `r` mapping `Metric.ball (0 : ℂ) r` into `unitBallC2` under `phiMapBall` satisfies
`r ≤ 1`. -/
theorem le_one_of_mapsTo_phiMapBall {r : ℝ}
    (hr : ∀ lam ∈ Metric.ball (0 : ℂ) r, phiMapBall lam ∈ unitBallC2) : r ≤ 1 := by
  by_contra! hgt
  have hmem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r := by rw [mem_ball_zero_iff, norm_one]; exact hgt
  have hball := phiMapBall_mem_unitBallC2_iff.mp (hr 1 hmem)
  rw [norm_one] at hball; norm_num at hball

/-- Concrete admissible subdisk radius $r = 1 / 2$: `phiMapBall` maps
`Metric.ball (0 : ℂ) (1 / 2)` into `unitBallC2`. -/
theorem phiMapBall_mapsTo_unitBallC2_half :
    ∀ lam ∈ Metric.ball (0 : ℂ) (1 / 2), phiMapBall lam ∈ unitBallC2 :=
  phiMapBall_mapsTo_unitBallC2 (by norm_num) (by norm_num)

/-- Vanishing subspace triviality $I(r\mathbb{D}) = \{0\}$ for every concentric open subdisk
$r\mathbb{D} \subseteq \mathbb{D}$ (`0 < r ≤ 1`). -/
theorem vanishingSubmodule_ball_eq_bot {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Complex.DiskBergmanSpace.vanishingSubmodule (Metric.ball (0 : ℂ) r) = ⊥ :=
  Complex.DiskBergmanSpace.vanishingSubmodule_eq_bot isOpen_ball ⟨0, mem_ball_self hr0⟩
    (ball_subset_ball hr1)

/-- The reproducing kernel of `RestrictedBergman (Metric.ball (0 : ℂ) r)` agrees with the
restriction $k|_{r\mathbb{D} \times r\mathbb{D}}$ of `bergmanKernelDisk`. -/
theorem kernel_restrictedBergman_ball {r : ℝ} [Fact (0 < r)] [Fact (r ≤ 1)]
    (z lam : Metric.ball (0 : ℂ) r) :
    RKHS.kernel (Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r)) z lam 1 =
      bergmanKernelDisk z.1 lam.1 := by
  rw [Complex.DiskBergmanSpace.kernel_restrictedBergman, bergmanKernelDisk_def, Complex.star_def]

private lemma eq_zero_of_tsum_pow_eq_zero {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun m : ℕ ↦ ‖a m‖ * R ^ m)
    (h0 : ∀ t : ℝ, 0 < t → t ≤ R → ∑' m : ℕ, a m * (t : ℂ) ^ m = 0) :
    ∀ n : ℕ, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra han
    have han_pos : 0 < ‖a n‖ := norm_pos_iff.mpr han
    have hs_tail : Summable fun k : ℕ ↦ ‖a (k + (1 + n))‖ * R ^ (k + (1 + n)) :=
      (summable_nat_add_iff (1 + n)).mpr hs
    set M : ℝ := ∑' k : ℕ, ‖a (k + (1 + n))‖ * R ^ (k + (1 + n))
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
    have hbound : ∀ t : ℝ, 0 < t → t ≤ R → ‖a n‖ ≤ t / R ^ (1 + n) * M := by
      intro t ht0 htR
      have hst : Summable fun m : ℕ ↦ a m * (t : ℂ) ^ m :=
        Summable.of_norm_bounded hs fun m ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htR m) (norm_nonneg _)
      have hsplit1 := hst.sum_add_tsum_nat_add n
      rw [h0 t ht0 htR, Finset.sum_eq_zero fun m hm ↦ by
        rw [ih m (Finset.mem_range.mp hm), zero_mul], zero_add] at hsplit1
      have hsplit2 := ((summable_nat_add_iff n).mpr hst).sum_add_tsum_nat_add 1
      rw [hsplit1, Finset.sum_range_one, zero_add,
        tsum_congr fun k ↦ by rw [add_assoc k 1 n]] at hsplit2
      have hsub : a n * (t : ℂ) ^ n =
          -(∑' k : ℕ, a (k + (1 + n)) * (t : ℂ) ^ (k + (1 + n))) :=
        eq_neg_of_add_eq_zero_left hsplit2
      have hst_tail_norm :
          Summable fun k : ℕ ↦ ‖a (k + (1 + n)) * (t : ℂ) ^ (k + (1 + n))‖ :=
        ((summable_nat_add_iff (1 + n)).mpr hst).norm
      have hnorm_an : t ^ n * ‖a n‖ ≤ t ^ n * (t / R ^ (1 + n) * M) := by
        have h1 : t ^ n * ‖a n‖ = ‖a n * (t : ℂ) ^ n‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_comm]
        rw [h1, hsub, norm_neg, ← mul_assoc, ← tsum_mul_left]
        refine (norm_tsum_le_tsum_norm hst_tail_norm).trans
          (hst_tail_norm.tsum_le_tsum (fun k ↦ ?_) (hs_tail.mul_left _))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        have hR_ne : R ^ (1 + n) ≠ 0 := (pow_pos hR (1 + n)).ne'
        have hpow_eq :
            (t ^ n * (t / R ^ (1 + n))) * (‖a (k + (1 + n))‖ * R ^ (k + (1 + n))) =
              ‖a (k + (1 + n))‖ * (t ^ (1 + n) * R ^ k) := by
          rw [pow_add R k (1 + n), pow_add t 1 n, pow_one]; field_simp [hR_ne]
        rw [hpow_eq, pow_add t k (1 + n), mul_comm (t ^ k)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htR k) (pow_nonneg ht0.le _))
          (norm_nonneg _)
      exact le_of_mul_le_mul_left hnorm_an (pow_pos ht0 n)
    set t₀ : ℝ := min R (R ^ (1 + n) * (‖a n‖ / (2 * (M + 1))))
    have ht₀_pos : 0 < t₀ := lt_min hR (mul_pos (pow_pos hR _) (div_pos han_pos (by linarith)))
    have ht₀_div : t₀ / R ^ (1 + n) ≤ ‖a n‖ / (2 * (M + 1)) :=
      (div_le_iff₀' (pow_pos hR (1 + n))).mpr (min_le_right _ _)
    have hle := (hbound t₀ ht₀_pos (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right ht₀_div hM_nn)
    have hlt : ‖a n‖ / (2 * (M + 1)) * M < ‖a n‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (M + 1))]; nlinarith
    exact (hle.trans_lt hlt).false

private lemma exists_realTestBallPoint (u v : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2)
    (hv0 : 0 < v) (hv : v ≤ 1 / 2) :
    ∃ z : unitBallC2, ∀ p l : ℕ,
      conj (xiPlus z (p, l)) =
        ((Real.sqrt (Nat.choose (p + 2 * l) (2 * l)) : ℝ) : ℂ) * (u : ℂ) ^ p * (v : ℂ) ^ l := by
  refine ⟨⟨WithLp.toLp 2 ![(u : ℂ), ((Real.sqrt v : ℝ) : ℂ)], ?_⟩, fun p l ↦ ?_⟩
  · rw [mem_unitBallC2_iff_norm_sq]
    have h0 : ‖((u : ℂ))‖ ^ 2 = u ^ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]
    have h1 : ‖((Real.sqrt v : ℝ) : ℂ)‖ ^ 2 = v := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v), Real.sq_sqrt hv0.le]
    change ‖((u : ℂ))‖ ^ 2 + ‖((Real.sqrt v : ℝ) : ℂ)‖ ^ 2 < 1
    rw [h0, h1]; nlinarith
  · rw [xiPlus_apply]
    change conj (((Real.sqrt (Nat.choose (p + 2 * l) (2 * l)) : ℝ) : ℂ) *
      conj (u : ℂ) ^ p * conj ((Real.sqrt v : ℝ) : ℂ) ^ (2 * l)) = _
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    congr 1
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hv0.le]

private lemma eq_zero_of_forall_inner_xiPlus_eq_zero {c : lp (fun _ : ℕ × ℕ ↦ ℂ) 2}
    (hc : ∀ z : unitBallC2, ⟪xiPlus z, c⟫_ℂ = 0) : c = 0 := by
  let g : ℕ → ℕ → ℂ := fun p l ↦
    ((Real.sqrt (Nat.choose (p + 2 * l) (2 * l)) : ℝ) : ℂ) * c (p, l)
  obtain ⟨zMax, hzMax⟩ :=
    exists_realTestBallPoint (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num) le_rfl
  have hinner_max : Summable fun pl : ℕ × ℕ ↦ (⟪xiPlus zMax pl, c pl⟫_ℂ : ℂ) :=
    lp.summable_inner (xiPlus zMax) c
  have hmax_sum : Summable fun pl : ℕ × ℕ ↦
      ‖g pl.1 pl.2‖ * (1 / 2 : ℝ) ^ pl.1 * (1 / 2 : ℝ) ^ pl.2 := by
    refine hinner_max.norm.congr fun pl ↦ ?_
    rw [RCLike.inner_apply, hzMax pl.1 pl.2]
    have hnorm_half : ‖(((1 / 2 : ℝ) : ℂ))‖ = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hrew : c pl *
        (((Real.sqrt (Nat.choose (pl.1 + 2 * pl.2) (2 * pl.2)) : ℝ) : ℂ) *
          ((1 / 2 : ℝ) : ℂ) ^ pl.1 * ((1 / 2 : ℝ) : ℂ) ^ pl.2) =
        g pl.1 pl.2 * ((1 / 2 : ℝ) : ℂ) ^ pl.1 * ((1 / 2 : ℝ) : ℂ) ^ pl.2 := by
      dsimp [g]; ring
    rw [hrew, norm_mul, norm_mul, norm_pow, norm_pow, hnorm_half]
  have hmax_swap : Summable fun idx : ℕ × ℕ ↦
      ‖g idx.2 idx.1‖ * (1 / 2 : ℝ) ^ idx.2 * (1 / 2 : ℝ) ^ idx.1 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hmax_sum
  obtain ⟨hsum_p_half, hsum_l_outer⟩ :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).mp hmax_swap
  have hsum_p : ∀ l : ℕ, Summable fun p : ℕ ↦ ‖g p l‖ * (1 / 2 : ℝ) ^ p := fun l ↦ by
    refine ((hsum_p_half l).mul_right ((2 : ℝ) ^ l)).congr fun p ↦ ?_
    have hpow : (1 / 2 : ℝ) ^ l * (2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc (‖g p l‖ * (1 / 2 : ℝ) ^ p), hpow, mul_one]
  have hinner_zero : ∀ (l : ℕ) (u : ℝ), 0 < u → u ≤ 1 / 2 →
      ∑' p : ℕ, g p l * (u : ℂ) ^ p = 0 := by
    intro l₀ u hu0 hu
    let F : ℕ → ℂ := fun l ↦ ∑' p : ℕ, g p l * (u : ℂ) ^ p
    have hF_sum : Summable fun l : ℕ ↦ ‖F l‖ * (1 / 2 : ℝ) ^ l := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hsum_l_outer
      have hp_u : Summable fun p : ℕ ↦ ‖g p l * (u : ℂ) ^ p‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu p) (norm_nonneg _))
          (hsum_p l)
      refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hp_u) (by positivity)).trans ?_
      rw [← tsum_mul_right]
      refine (hp_u.mul_right _).tsum_le_tsum (fun p ↦ ?_) (hsum_p_half l)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu p) (norm_nonneg _))
        (by positivity)
    have hF_eval : ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∑' l : ℕ, F l * (v : ℂ) ^ l = 0 := by
      intro v hv0 hv
      obtain ⟨zv, hzv⟩ := exists_realTestBallPoint u v hu0 hu hv0 hv
      have hprod_sum : Summable fun idx : ℕ × ℕ ↦
          g idx.2 idx.1 * (u : ℂ) ^ idx.2 * (v : ℂ) ^ idx.1 :=
        Summable.of_norm_bounded hmax_swap fun idx ↦ by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hu0.le, Real.norm_of_nonneg hv0.le]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu idx.2) (norm_nonneg _))
            (pow_le_pow_left₀ hv0.le hv idx.1) (pow_nonneg hv0.le _) (by positivity)
      have h0 := hc zv
      rw [lp.inner_eq_tsum, ← (Equiv.prodComm ℕ ℕ).tsum_eq] at h0
      have hcongr : (∑' idx : ℕ × ℕ, ⟪xiPlus zv ((Equiv.prodComm ℕ ℕ) idx),
          c ((Equiv.prodComm ℕ ℕ) idx)⟫_ℂ) =
          ∑' idx : ℕ × ℕ, g idx.2 idx.1 * (u : ℂ) ^ idx.2 * (v : ℂ) ^ idx.1 := by
        refine tsum_congr fun idx ↦ ?_
        change ⟪xiPlus zv (idx.2, idx.1), c (idx.2, idx.1)⟫_ℂ = _
        rw [RCLike.inner_apply, hzv idx.2 idx.1]; dsimp [g]; ring
      rw [hcongr, hprod_sum.tsum_prod] at h0
      rw [← h0]; exact tsum_congr fun l ↦ tsum_mul_right.symm
    exact eq_zero_of_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hF_sum hF_eval l₀
  have hg_zero : ∀ p l : ℕ, g p l = 0 := fun p l ↦
    eq_zero_of_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) (hsum_p l) (hinner_zero l) p
  ext ⟨p, l⟩
  have hgpl := hg_zero p l
  dsimp [g] at hgpl
  have hchoose_pos : (0 : ℝ) < Nat.choose (p + 2 * l) (2 * l) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact (mul_eq_zero.mp hgpl).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hchoose_pos).ne')

private def LpPlusModel : Type := lp (fun _ : ℕ × ℕ ↦ ℂ) 2

private instance instNormedAddCommGroupLpPlusModel : NormedAddCommGroup LpPlusModel :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ × ℕ ↦ ℂ) 2))

private instance instInnerProductSpaceLpPlusModel : InnerProductSpace ℂ LpPlusModel :=
  inferInstanceAs (InnerProductSpace ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2))

private instance instCompleteSpaceLpPlusModel : CompleteSpace LpPlusModel :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2))

private def toLpPlusEquiv : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] LpPlusModel :=
  LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)

private instance instRKHSLpPlusModel : RKHS ℂ LpPlusModel unitBallC2 ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : unitBallC2 ↦
    (innerSL ℂ (xiPlus z)).comp toLpPlusEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  coeCLM_injective c₁ c₂ h := toLpPlusEquiv.symm.injective <| sub_eq_zero.mp <|
    eq_zero_of_forall_inner_xiPlus_eq_zero fun z ↦ by
      have hz : ⟪xiPlus z, toLpPlusEquiv.symm c₁⟫_ℂ = ⟪xiPlus z, toLpPlusEquiv.symm c₂⟫_ℂ :=
        congrFun h z
      rw [inner_sub_right, hz, sub_self]

private lemma lpPlusModel_apply (c : LpPlusModel) (z : unitBallC2) :
    c z = ⟪xiPlus z, toLpPlusEquiv.symm c⟫_ℂ := by rfl

private lemma kerFun_lpPlusModel (y : unitBallC2) (v : ℂ) :
    RKHS.kerFun LpPlusModel y v = toLpPlusEquiv (v • xiPlus y) := by
  refine ext_inner_right ℂ fun c ↦ ?_
  rw [RKHS.kerFun_inner, lpPlusModel_apply, RCLike.inner_apply,
    ← toLpPlusEquiv.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    inner_smul_left, mul_comm]

private lemma kernel_lpPlusModel : RKHS.kernel LpPlusModel = RKHS.kernel HPlusSpace := by
  ext z lam
  rw [← RKHS.kerFun_apply, kerFun_lpPlusModel, lpPlusModel_apply,
    LinearIsometryEquiv.symm_apply_apply, one_smul, inner_xiPlus_xiPlus,
    RKHS.OfKernel.kernel_ofKernel, kPlusMatrix_apply, one_mul]

private def isoPlus : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] HPlusSpace :=
  toLpPlusEquiv.trans (RKHS.equiv kernel_lpPlusModel)

private lemma isoPlus_apply_eval (c : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (z : unitBallC2) :
    isoPlus c z = ⟪xiPlus z, c⟫_ℂ := by
  change RKHS.equiv kernel_lpPlusModel (toLpPlusEquiv c) z = _
  rw [congrFun (RKHS.coe_equiv kernel_lpPlusModel (toLpPlusEquiv c)) z, lpPlusModel_apply,
    LinearIsometryEquiv.symm_apply_apply]

private def ePlus (p l : ℕ) : HPlusSpace := isoPlus (lp.single 2 (p, l) (1 : ℂ))

private lemma inner_ePlus (p l p' l' : ℕ) :
    ⟪ePlus p l, ePlus p' l'⟫_ℂ = if p = p' ∧ l = l' then 1 else 0 := by
  rw [ePlus, ePlus, isoPlus.inner_map_map, lp.inner_single_left, lp.coeFn_single]
  by_cases h : (p, l) = (p', l')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
  · have h' : ¬ (p = p' ∧ l = l') := fun ⟨hp, hl⟩ ↦ h (Prod.ext hp hl)
    rw [Pi.single_eq_of_ne h, inner_zero_right]; simp only [h', ↓reduceIte]

private lemma ePlus_apply (p l : ℕ) (z : unitBallC2) :
    ePlus p l z = ((Real.sqrt (Nat.choose (p + 2 * l) (2 * l)) : ℝ) : ℂ) *
        z.1.ofLp 0 ^ p * z.1.ofLp 1 ^ (2 * l) := by
  rw [ePlus, isoPlus_apply_eval, lp.inner_single_right, RCLike.inner_apply, one_mul, xiPlus_apply]
  simp only [map_mul, map_pow, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]

private def zetaVec (k : ℕ) : HPlusSpace :=
  (((Real.sqrt (1 + 16 * (Nat.choose (2 * k + 4) (2 * k) : ℝ)) : ℝ) : ℂ))⁻¹ •
    (ePlus 4 k - ((4 * Real.sqrt (Nat.choose (2 * k + 4) (2 * k)) : ℝ) : ℂ) • ePlus 0 (k + 1))

private lemma inner_ePlus_zero_zetaVec (n k : ℕ) (hk : 1 ≤ k) :
    ⟪ePlus n 0, zetaVec k⟫_ℂ = 0 := by
  rw [zetaVec, inner_smul_right, inner_sub_right, inner_smul_right, inner_ePlus, inner_ePlus]
  have h1 : ¬ (n = 4 ∧ 0 = k) := by omega
  have h2 : ¬ (n = 0 ∧ 0 = k + 1) := by omega
  simp only [h1, h2, ↓reduceIte]; ring

private lemma inner_zetaVec (k k' : ℕ) :
    ⟪zetaVec k, zetaVec k'⟫_ℂ = if k = k' then 1 else 0 := by
  rw [zetaVec, zetaVec, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_ePlus, inner_ePlus, inner_ePlus, inner_ePlus]
  have h40 : ¬ (4 = 0 ∧ k = k' + 1) := by omega
  have h04 : ¬ (0 = 4 ∧ k + 1 = k') := by omega
  simp only [h40, h04, ↓reduceIte]
  by_cases hkk : k = k'
  · subst hkk
    simp only [and_self, ↓reduceIte, mul_zero, sub_zero, zero_sub, sub_neg_eq_add, mul_one,
      map_inv₀, Complex.conj_ofReal]
    set B : ℝ := (Nat.choose (2 * k + 4) (2 * k) : ℝ)
    have hden_pos : 0 < 1 + 16 * B := by positivity
    have hsqrt_ne : ((Real.sqrt (1 + 16 * B) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hden_pos).ne'
    have hnum : (1 : ℂ) + ((4 * Real.sqrt B : ℝ) : ℂ) * ((4 * Real.sqrt B : ℝ) : ℂ) =
        ((1 + 16 * B : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,
        show (4 * Real.sqrt B) * (4 * Real.sqrt B) = 16 * (Real.sqrt B * Real.sqrt B) by ring,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    have hden : ((Real.sqrt (1 + 16 * B) : ℝ) : ℂ) * ((Real.sqrt (1 + 16 * B) : ℝ) : ℂ) =
        ((1 + 16 * B : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hden_pos.le]
    rw [hnum, ← hden]; field_simp [hsqrt_ne]
  · simp [hkk]

private lemma zetaVec_apply_phiMapBall (k : ℕ) {lam : ℂ} (hlam : phiMapBall lam ∈ unitBallC2) :
    zetaVec k ⟨phiMapBall lam, hlam⟩ = 0 := by
  rw [zetaVec, RKHS.coe_smul, Pi.smul_apply, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul,
    Pi.smul_apply, ePlus_apply, ePlus_apply]
  change _ • (_ * (phiMap lam 0) ^ 4 * (phiMap lam 1) ^ (2 * k) -
    _ • (_ * (phiMap lam 0) ^ 0 * (phiMap lam 1) ^ (2 * (k + 1)))) = 0
  rw [phiMap_apply_zero, phiMap_apply_one, zero_add, Nat.choose_self, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, pow_zero, one_mul, one_mul, add_comm 4 (2 * k)]
  have hsqrt4 : (((Real.sqrt 2 : ℝ) : ℂ) * lam) ^ 4 = 4 * lam ^ 4 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
    calc (((Real.sqrt 2 : ℝ) : ℂ) * lam) ^ 4
        = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 * lam ^ 4 := by ring
      _ = 4 * lam ^ 4 := by rw [h2]; norm_num
  rw [hsqrt4, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← pow_mul,
    ← pow_mul]
  have hsub : ((Real.sqrt (Nat.choose (2 * k + 4) (2 * k)) : ℝ) : ℂ) * (4 * lam ^ 4) *
        lam ^ (2 * (2 * k)) -
      4 * ((Real.sqrt (Nat.choose (2 * k + 4) (2 * k)) : ℝ) : ℂ) *
        lam ^ (2 * (2 * (k + 1))) = 0 := by
    have hexp : 4 + 2 * (2 * k) = 2 * (2 * (k + 1)) := by omega
    calc ((Real.sqrt (Nat.choose (2 * k + 4) (2 * k)) : ℝ) : ℂ) * (4 * lam ^ 4) *
            lam ^ (2 * (2 * k)) -
          4 * ((Real.sqrt (Nat.choose (2 * k + 4) (2 * k)) : ℝ) : ℂ) *
            lam ^ (2 * (2 * (k + 1)))
        = 4 * ((Real.sqrt (Nat.choose (2 * k + 4) (2 * k)) : ℝ) : ℂ) *
            (lam ^ (4 + 2 * (2 * k)) - lam ^ (2 * (2 * (k + 1)))) := by rw [pow_add]; ring
      _ = 0 := by rw [hexp, sub_self, mul_zero]
  rw [hsub, mul_zero]

private def psiVec : ℕ → HPlusSpace
  | 0 => ePlus 0 0
  | n + 1 => ((Real.sqrt ((n + 2 : ℝ) / 2 ^ (n + 1)) : ℝ) : ℂ) • ePlus (n + 1) 0 +
      ((Real.sqrt (1 - (n + 2 : ℝ) / 2 ^ (n + 1)) : ℝ) : ℂ) • zetaVec (n + 1)

private lemma ratio_le_one_succ (n : ℕ) : (n + 2 : ℝ) / 2 ^ (n + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; exact_mod_cast (Nat.lt_two_pow_self : n + 2 ≤ 2 ^ (n + 1))

private lemma orthonormal_psiVec : Orthonormal ℂ psiVec := by
  rw [orthonormal_iff_ite]; intro i j
  cases i with
  | zero =>
    cases j with
    | zero => rw [psiVec, inner_ePlus]; simp
    | succ m =>
      rw [psiVec, psiVec, inner_add_right, inner_smul_right, inner_smul_right, inner_ePlus,
        inner_ePlus_zero_zetaVec 0 (m + 1) (by omega)]; simp
  | succ n =>
    cases j with
    | zero =>
      rw [psiVec, psiVec, ← inner_conj_symm, inner_add_right, inner_smul_right, inner_smul_right,
        inner_ePlus, inner_ePlus_zero_zetaVec 0 (n + 1) (by omega)]; simp
    | succ m =>
      have hz1 : ⟪zetaVec (n + 1), ePlus (m + 1) 0⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_ePlus_zero_zetaVec (m + 1) (n + 1) (by omega), map_zero]
      rw [psiVec, psiVec, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_ePlus, inner_ePlus_zero_zetaVec (n + 1) (m + 1) (by omega), hz1, inner_zetaVec]
      by_cases hnm : n = m
      · subst hnm
        simp only [and_self, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
          Real.mul_self_sqrt (sub_nonneg.mpr (ratio_le_one_succ n)), ← Complex.ofReal_add]
        push_cast; ring
      · simp [hnm]

private lemma psiVec_apply_phiMapBall (k : ℕ) {lam : ℂ} (hlam : phiMapBall lam ∈ unitBallC2) :
    psiVec k ⟨phiMapBall lam, hlam⟩ = ((Real.sqrt (k + 1) : ℝ) : ℂ) * lam ^ k := by
  cases k with
  | zero => rw [psiVec, ePlus_apply]; simp
  | succ n =>
    rw [psiVec, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, Pi.smul_apply, RKHS.coe_smul,
      Pi.smul_apply, zetaVec_apply_phiMapBall, smul_zero, add_zero, ePlus_apply]
    change _ • (_ * (phiMap lam 0) ^ (n + 1) * (phiMap lam 1) ^ 0) = _
    rw [pow_zero, mul_one, mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, one_mul, phiMap_apply_zero, mul_pow, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; congr 1
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (n + 1) 2, pow_mul,
      Real.sq_sqrt zero_le_two, div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
    push_cast; ring

private def bergmanToHPlus : Complex.DiskBergmanSpace 2 →ₗᵢ[ℂ] HPlusSpace :=
  orthonormal_psiVec.orthogonalFamily.linearIsometry.comp
    Complex.DiskBergmanSpace.orthonormalBasis.repr.toLinearIsometry

private lemma bergmanToHPlus_apply_phiMapBall (f : Complex.DiskBergmanSpace 2) {lam : ℂ}
    (hlam_disk : lam ∈ Metric.ball (0 : ℂ) 1) (hlam : phiMapBall lam ∈ unitBallC2) :
    bergmanToHPlus f ⟨phiMapBall lam, hlam⟩ = f lam := by
  rw [bergmanToHPlus]
  change (orthonormal_psiVec.orthogonalFamily.linearIsometry
    (Complex.DiskBergmanSpace.orthonormalBasis.repr f)) ⟨phiMapBall lam, hlam⟩ = f lam
  set c := Complex.DiskBergmanSpace.orthonormalBasis.repr f
  have hs1 := (orthonormal_psiVec.orthogonalFamily.hasSum_linearIsometry c).mapL
    (RKHS.eval HPlusSpace ⟨phiMapBall lam, hlam⟩)
  have hs2 := (Complex.DiskBergmanSpace.orthonormalBasis.hasSum_repr f).mapL
    (Complex.DiskBergmanSpace.evalCLM 2 lam hlam_disk)
  rw [Complex.DiskBergmanSpace.evalCLM_apply] at hs2
  have hcongr :
      (fun k : ℕ ↦ (RKHS.eval HPlusSpace ⟨phiMapBall lam, hlam⟩)
        (LinearIsometry.toSpanSingleton ℂ HPlusSpace (orthonormal_psiVec.1 k) (c k))) =
      fun k : ℕ ↦ (Complex.DiskBergmanSpace.evalCLM 2 lam hlam_disk)
        (c k • Complex.DiskBergmanSpace.orthonormalBasis k) := by
    funext k
    rw [LinearIsometry.toSpanSingleton_apply, map_smul, map_smul, RKHS.eval_apply,
      Complex.DiskBergmanSpace.evalCLM_apply, psiVec_apply_phiMapBall k hlam,
      Complex.DiskBergmanSpace.orthonormalBasis_apply_of_mem k hlam_disk]
  rw [hcongr] at hs1
  simpa only [RKHS.eval_apply] using hs1.unique hs2

/-- Polarized Krein-isometric linear embedding of the restricted Bergman space
$L_a^2(\mathbb{D})|_{r\mathbb{D}}$ into $\mathcal{K}_K(\mathbb{B}_2)$ sending every restricted
Bergman kernel section $k_\lambda$ ($\lambda \in r\mathbb{D}$) to $K_{\Phi(\lambda)}$. -/
theorem exists_polarized_kreinIsometry_restrictedBergman {r : ℝ} [Fact (0 < r)] [Fact (r ≤ 1)]
    (hr : ∀ lam ∈ Metric.ball (0 : ℂ) r, phiMapBall lam ∈ unitBallC2) :
    ∃ V : Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r) →ₗ[ℂ] KKreinSpace,
      (∀ lam : Metric.ball (0 : ℂ) r,
        V (RKHS.kerFun (Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r))
            lam 1) =
          RKHS.kreinScalarKer KKreinSpace ⟨phiMapBall lam.1, hr lam.1 lam.2⟩) ∧
      (∀ f g : Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r),
        InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (V f) (V g) = ⟪g, f⟫_ℂ) ∧
      (∀ f g : Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r),
        InnerProductSpace.KreinSpace.kreinInner KKreinSpace (V f) (V g) = ⟪f, g⟫_ℂ) ∧
      Function.Injective V := by
  classical
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  let RB := Complex.DiskBergmanSpace.RestrictedBergman U
  let kVec : U → RB := fun lam ↦ RKHS.kerFun RB lam 1
  let KVec : U → KKreinSpace := fun lam ↦
    RKHS.kreinScalarKer KKreinSpace ⟨phiMapBall lam.1, hr lam.1 lam.2⟩
  have hli : LinearIndependent ℂ kVec :=
    Complex.DiskBergmanSpace.linearIndependent_kerFun_restrictedBergman
  let S : Submodule ℂ RB := Submodule.span ℂ (Set.range kVec)
  let bS : Module.Basis U ℂ S := Module.Basis.span hli
  have hbS : ∀ lam : U, ((bS lam : S) : RB) = kVec lam :=
    fun lam ↦ congrArg Subtype.val (Module.Basis.span_apply hli lam)
  let V₀ : S →ₗ[ℂ] KKreinSpace := bS.constr ℂ KVec
  have hV₀_gen : ∀ lam : U, V₀ (bS lam) = KVec lam := bS.constr_basis ℂ KVec
  let Wcts : RB →ₗ[ℂ] KKreinSpace :=
    { toFun := fun g ↦
        RKHS.diffMk (bergmanToHPlus ((Complex.DiskBergmanSpace.restrictUnitary U).symm g)) 0
      map_add' := fun _ _ ↦ by rw [map_add, map_add, ← RKHS.diffMk_add, add_zero]
      map_smul' := fun _ _ ↦ by
        rw [map_smul, map_smul, RingHom.id_apply, ← RKHS.diffMk_smul, smul_zero] }
  have hSS_gen : ∀ lam mu : U,
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (KVec lam) (KVec mu) =
        ⟪kVec mu, kVec lam⟫_ℂ := fun lam mu ↦ by
    dsimp [KVec, kVec]
    rw [RKHS.kreinInnerLeft_kreinScalarKer, kreinScalarKer_kKreinSpace_apply,
      phiMapBall_ofLp, phiMapBall_ofLp, indefiniteKernel_phiMap, bergmanKernelDisk_def,
      RKHS.kerFun_inner, RKHS.kerFun_apply, Complex.DiskBergmanSpace.kernel_restrictedBergman,
      RCLike.inner_apply, map_one, mul_one, Complex.star_def]
  have hSS_left : ∀ (lam : U) (s₂ : S),
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (KVec lam) (V₀ s₂) =
        ⟪(s₂ : RB), kVec lam⟫_ℂ := fun lam s₂ ↦
    DFunLike.congr_fun (f := (InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace
        (KVec lam)).comp V₀)
      (g := ((innerₛₗ ℂ).flip (kVec lam)).comp S.subtype)
      (bS.ext fun mu ↦ by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, innerₛₗ_apply_apply,
          Submodule.coe_subtype, hV₀_gen mu, hbS mu, hSS_gen lam mu]) s₂
  have hSS : ∀ s₁ s₂ : S,
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (V₀ s₁) (V₀ s₂) =
        ⟪(s₂ : RB), (s₁ : RB)⟫_ℂ := fun s₁ s₂ ↦
    DFunLike.congr_fun
      (f := ((InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace).flip (V₀ s₂)).comp V₀)
      (g := (innerₛₗ ℂ (s₂ : RB)).comp S.subtype)
      (bS.ext fun lam ↦ by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, innerₛₗ_apply_apply,
          Submodule.coe_subtype, hV₀_gen lam, hbS lam, hSS_left lam s₂]) s₁
  have hWS : ∀ (g : RB) (s : S),
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (Wcts g) (V₀ s) =
        ⟪(s : RB), g⟫_ℂ := fun g s ↦
    DFunLike.congr_fun
      (f := (InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (Wcts g)).comp V₀)
      (g := ((innerₛₗ ℂ).flip g).comp S.subtype)
      (bS.ext fun lam ↦ by
        have hlam_disk : (lam : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
          ball_subset_ball (Fact.out : r ≤ 1) lam.2
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, innerₛₗ_apply_apply,
          Submodule.coe_subtype, hV₀_gen lam, hbS lam]
        dsimp [KVec, Wcts, kVec]
        rw [RKHS.kreinInnerLeft_kreinScalarKer, RKHS.diffMk_apply, RKHS.coe_zero, Pi.zero_apply,
          sub_zero, bergmanToHPlus_apply_phiMapBall _ hlam_disk (hr lam.1 lam.2),
          Complex.DiskBergmanSpace.restrictUnitary_symm_apply, RKHS.kerFun_inner,
          RCLike.inner_apply, map_one, mul_one]) s
  have hSW_cross : ∀ (s : S) (g : RB),
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (V₀ s) (Wcts g) =
        ⟪g, (s : RB)⟫_ℂ := fun s g ↦ by
    rw [← InnerProductSpace.KreinSpace.conj_kreinInnerLeft, hWS g s, inner_conj_symm]
  have hWW : ∀ g₁ g₂ : RB,
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (Wcts g₁) (Wcts g₂) =
        ⟪g₂, g₁⟫_ℂ := fun g₁ g₂ ↦ by
    dsimp [Wcts]
    rw [RKHS.kreinInnerLeft_diffMk, inner_zero_left, sub_zero, bergmanToHPlus.inner_map_map,
      (Complex.DiskBergmanSpace.restrictUnitary U).symm.inner_map_map]
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  let e := S.prodEquivOfIsCompl W hSW
  let V : RB →ₗ[ℂ] KKreinSpace := (V₀.coprod (Wcts.comp W.subtype)).comp e.symm.toLinearMap
  have hV_pair : ∀ (s : S) (w : W), V ((s : RB) + (w : RB)) = V₀ s + Wcts w := fun s w ↦ by
    have he : e (s, w) = (s : RB) + (w : RB) := rfl
    rw [← he]
    change (V₀.coprod (Wcts.comp W.subtype)) (e.symm (e (s, w))) = _
    rw [e.symm_apply_apply, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.coe_subtype]
  have hV_ker : ∀ lam : U, V (kVec lam) = KVec lam := fun lam ↦ by
    rw [← hbS lam, show ((bS lam : S) : RB) = ((bS lam : S) : RB) + ((0 : W) : RB) by simp,
      hV_pair (bS lam) 0, Submodule.coe_zero, map_zero, add_zero, hV₀_gen lam]
  have hV_inner : ∀ f g : RB,
      InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (V f) (V g) = ⟪g, f⟫_ℂ := by
    intro f g
    set sf : S := (e.symm f).1; set wf : W := (e.symm f).2
    set sg : S := (e.symm g).1; set wg : W := (e.symm g).2
    have hf : f = (sf : RB) + (wf : RB) := (e.apply_symm_apply f).symm
    have hg : g = (sg : RB) + (wg : RB) := (e.apply_symm_apply g).symm
    rw [hf, hg, hV_pair sf wf, hV_pair sg wg]
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right,
      hSS sf sg, hWS wf sg, hSW_cross sf wg, hWW wf wg]
    ring
  refine ⟨V, hV_ker, hV_inner, fun f g ↦ ?_, fun f g hfg ↦ ?_⟩
  · rw [← InnerProductSpace.KreinSpace.kreinInnerLeft_eq_kreinInner_flip, hV_inner g f]
  · have h0 : V (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    have hnorm0 : ⟪f - g, f - g⟫_ℂ = 0 := by rw [← hV_inner (f - g) (f - g), h0]; simp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)

/-- The restricted Bergman space $L_a^2(\mathbb{D})|_{r\mathbb{D}}$ embeds linearly and
Krein-isometrically into $\mathcal{K}_K(\mathbb{B}_2)$ whenever $\Phi(r\mathbb{D}) \subseteq
\mathbb{B}_2$, mapping $k_\lambda \mapsto K_{\Phi(\lambda)}$ for all $\lambda \in r\mathbb{D}$ and
satisfying $\langle V f, V f \rangle_\Delta = \langle f, f \rangle$ for all
$f \in L_a^2(\mathbb{D})|_{r\mathbb{D}}$. -/
theorem exists_linear_kreinIsometry_restrictedBergman {r : ℝ} [Fact (0 < r)] [Fact (r ≤ 1)]
    (hr : ∀ lam ∈ Metric.ball (0 : ℂ) r, phiMapBall lam ∈ unitBallC2) :
    ∃ V : Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r) →ₗ[ℂ] KKreinSpace,
      (∀ lam : Metric.ball (0 : ℂ) r,
        V (RKHS.kerFun (Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r))
            lam 1) =
          RKHS.kreinScalarKer KKreinSpace ⟨phiMapBall lam.1, hr lam.1 lam.2⟩) ∧
      (∀ f : Complex.DiskBergmanSpace.RestrictedBergman (Metric.ball (0 : ℂ) r),
        InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (V f) (V f) = ⟪f, f⟫_ℂ) := by
  obtain ⟨V, hker, hinner, _, _⟩ := exists_polarized_kreinIsometry_restrictedBergman hr
  exact ⟨V, hker, fun f ↦ hinner f f⟩

/-- Composing `exists_linear_kreinIsometry_restrictedBergman` with the unitary restriction
$L_a^2(\mathbb{D}) \xrightarrow{\sim} L_a^2(\mathbb{D})|_{r\mathbb{D}}$ yields a linear
Krein-isometric embedding of `Complex.DiskBergmanSpace 2` into `KKreinSpace` sending every Bergman
reproducing kernel section $k_\lambda$ ($\lambda \in r\mathbb{D}$) to $K_{\Phi(\lambda)}$. -/
theorem exists_linear_kreinIsometry_diskBergman {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ lam ∈ Metric.ball (0 : ℂ) r, phiMapBall lam ∈ unitBallC2) :
    ∃ W : Complex.DiskBergmanSpace 2 →ₗ[ℂ] KKreinSpace,
      (∀ (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) r),
        W (Complex.DiskBergmanSpace.reproducingKernel lam
            (ball_subset_ball (le_one_of_mapsTo_phiMapBall hr) hlam)) =
          RKHS.kreinScalarKer KKreinSpace ⟨phiMapBall lam, hr lam hlam⟩) ∧
      (∀ f : Complex.DiskBergmanSpace 2,
        InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (W f) (W f) = ⟪f, f⟫_ℂ) := by
  let _ : Fact (0 < r) := ⟨hr0⟩
  let _ : Fact (r ≤ 1) := ⟨le_one_of_mapsTo_phiMapBall hr⟩
  obtain ⟨V, hker, hinner⟩ := exists_linear_kreinIsometry_restrictedBergman hr
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  refine ⟨V.comp (Complex.DiskBergmanSpace.restrictUnitary U).toLinearEquiv.toLinearMap,
    fun lam hlam ↦ ?_, fun f ↦ ?_⟩
  · have hk := Complex.DiskBergmanSpace.kerFun_restrictedBergman (U := U) ⟨lam, hlam⟩
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, ← hk] using hker ⟨lam, hlam⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, hinner,
      (Complex.DiskBergmanSpace.restrictUnitary U).inner_map_map]

/-- Unconditional concrete Krein-isometric linear embedding of $L_a^2(\mathbb{D})$ into
$\mathcal{K}_K(\mathbb{B}_2)$ specialized to the subdisk radius $r = 1 / 2$. -/
theorem exists_linear_kreinIsometry_diskBergman_half :
    ∃ W : Complex.DiskBergmanSpace 2 →ₗ[ℂ] KKreinSpace,
      (∀ (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) (1 / 2)),
        W (Complex.DiskBergmanSpace.reproducingKernel lam
            (ball_subset_ball (le_one_of_mapsTo_phiMapBall phiMapBall_mapsTo_unitBallC2_half)
              hlam)) =
          RKHS.kreinScalarKer KKreinSpace
            ⟨phiMapBall lam, phiMapBall_mapsTo_unitBallC2_half lam hlam⟩) ∧
      (∀ f : Complex.DiskBergmanSpace 2,
        InnerProductSpace.KreinSpace.kreinInnerLeft KKreinSpace (W f) (W f) = ⟪f, f⟫_ℂ) :=
  exists_linear_kreinIsometry_diskBergman (by norm_num) phiMapBall_mapsTo_unitBallC2_half

end Papers.arxiv_2508_17698
