module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer and Peter Balazs,
   "On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay",
   arXiv:2501.09603 (v1), https://arxiv.org/abs/2501.09603 (2025-01-16). Original paper copyright
   (c) 2025 Lukas Köhldorfer and Peter Balazs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09603.Hulanicki
public import Papers.arxiv_2501_09603.JaffardAlgebra

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Inverse-Closedness of the Jaffard Algebra and Wiener Pair Property

This module completes Section 2.2 of the paper and establishes the main theorem: for every
relatively separated subset $X \subseteq \mathbb{R}^d$, complex Hilbert space $\mathcal{H}$, and
decay exponent $s > d$, the Jaffard Banach `⋆`-algebra $\mathcal{J}_s(X; \mathcal{B}(\mathcal{H}))$
is continuously embedded in $\mathcal{B}(\ell^2(X; \mathcal{H}))$, satisfies the quadratic
interpolation inequality with exponent $\gamma = 1 - \frac{d}{s} \in (0, 1]$, and is inverse-closed
and symmetric in $\mathcal{B}(\ell^2(X; \mathcal{H}))$ (the operator-valued Wiener pair /
Jaffard's Lemma). It concludes with a non-degenerate intended-domain witness on the infinite
lattice $X = \mathbb{Z} \subseteq \mathbb{R}^1$ and infinite-dimensional Hilbert space
$\mathcal{H} = \ell^2(\mathbb{N}; \mathbb{C})$.

All declarations reside in `namespace Papers.arxiv_2501_09603`.

## Main declarations

* **Continuous embedding into $\mathcal{B}(\ell^2(X; \mathcal{H}))$ (Lemma 2.9)**:
  - `exists_opNorm_toLp2StarAlgHom_le`, `exists_opNorm_toLp2StarAlgHom_le_norm`,
    `exists_opNorm_jaffardToLpCLM_two_le`, `exists_opNorm_jaffardClass_toLp2_le`: Gelfand-formula
    and $C^*$-identity proof of $\|A\|_{\mathcal{B}(\ell^2(X; \mathcal{H}))} \le C
    \|A\|_{\mathcal{J}_s}$ (and $\le C \vert\!\Vert A \Vert\!\vert_{\mathcal{J}_s}$).
* **Quadratic off-diagonal interpolation inequality (Lemma 2.11)**:
  - `exists_norm_sq_le_jaffardSpace`, `exists_norm_sq_le_jaffardClass`,
    `exists_norm_sq_le_jaffardAlgebra`, `exists_algebraNorm_sq_le_jaffardAlgebra`:
    $\|A^2\|_{\mathcal{J}_s} \le C \|A\|_{\mathcal{J}_s}^{2 - \gamma}
    \|A\|_{\mathcal{B}(\ell^2(X; \mathcal{H}))}^\gamma$ for $\gamma = 1 - \frac{d}{s} > 0$.
* **Inverse-closedness, symmetry, and Wiener pair property (Theorem 2.12)**:
  - `spectralRadius_le_toLp2`, `spectralRadius_toLp2_eq`: spectral radius invariance via
    Brandenburg's trick.
  - `isInverseClosedHom_toLp2StarAlgHom`, `isSymmetricStarAlgebra_jaffardAlgebra`,
    `isSymmetricStarAlgebra_jaffardClass`, `isInverseClosedSubalgebra_jaffardStarSubalgebra`,
    `isSymmetricStarAlgebra_jaffardStarSubalgebra`, `spectrum_toLp2StarAlgHom`,
    `spectrum_star_mul_self_subset_Ici_jaffardAlgebra`,
    `spectrum_star_mul_self_subset_Ici_jaffardClass`: inverse-closedness, spectral invariance, and
    symmetry of $\mathcal{J}_s$ in $\mathcal{B}(\ell^2(X; \mathcal{H}))$ via Hulanicki's Lemma.
  - `memJaffard_lpMatrixEntry_inv_of_isUnit`,
    `exists_jaffardSpace_inv_of_isUnit_jaffardToLpCLM`: the Wiener pair property
    $A \in \mathcal{J}_s,\, \exists A^{-1} \in \mathcal{B}(\ell^2(X; \mathcal{H})) \implies
    A^{-1} \in \mathcal{J}_s$.
* **Non-degenerate intended-domain witness**:
  - `witnessShiftJaffard`, `witnessPerturbedShift`: non-normal bilateral shift perturbation on
    `intLattice 1` with entries in $\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$, together with
    `witnessPerturbedShift_offDiag_ne_zero`, `witnessPerturbedShift_not_normal`,
    `isUnit_toLp2StarAlgHom_witnessPerturbedShift`, `isUnit_witnessPerturbedShift`, and
    `memJaffard_lpMatrixEntry_inv_witnessPerturbedShift`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`):
- Section 2.2 (`lines 289–310`): Lemma 2.9
  (`exists_opNorm_toLp2StarAlgHom_le`, `exists_opNorm_jaffardToLpCLM_two_le`).
- Section 2.2 (`lines 337–379`): Lemma 2.11
  (`exists_norm_sq_le_jaffardSpace`, `exists_norm_sq_le_jaffardClass`,
  `exists_norm_sq_le_jaffardAlgebra`).
- Section 2.2 (`lines 383–407`) and
  Section 1 (`lines 139–141`): Theorem 2.12 and Wiener pair property.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09603

open StarAlgebra
open scoped ENNReal

/-! ### Section 1: Continuous Embedding into `B(ℓ^2(X; H))` (Lemma 2.9) -/

section ContinuousEmbedding

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous `ℓ^2` embedding (`JaffardAlgebra` form with respect to the Jaffard norm): for
relatively separated `X ⊆ ℝ^d` and `s > d`, there exists `C > 0` such that
`‖toLp2StarAlgHom hX hs A‖ ≤ C * ‖A.toJaffardSpace‖` for all `A : JaffardAlgebra hX H hs`,
proved via the `C⋆`-identity and Gelfand's spectral-radius bound. -/
theorem exists_opNorm_toLp2StarAlgHom_le (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardAlgebra hX H hs,
      ‖toLp2StarAlgHom (H := H) hX hs A‖ ≤ C * ‖A.toJaffardSpace‖ := by
  obtain ⟨K₁, hK₁, _, _, hnorm⟩ :=
    JaffardAlgebra.exists_norm_equiv (hX := hX) (H := H) (hs := hs)
  refine ⟨K₁⁻¹, inv_pos.mpr hK₁, fun A ↦ ?_⟩
  let φ := toLp2StarAlgHom (H := H) hX hs
  let T := φ A
  have hnorm_le : ∀ B : JaffardAlgebra hX H hs, ‖B‖ ≤ K₁⁻¹ * ‖B.toJaffardSpace‖ := fun B ↦
    (le_inv_mul_iff₀ hK₁).mpr (hnorm B).1
  have hT_sq : ‖T‖ ^ 2 = ‖star T * T‖ := by
    rw [sq, CStarRing.norm_star_mul_self]
  have hT_spec : ‖star T * T‖ = (spectralRadius ℂ (star T * T)).toReal :=
    ((IsSelfAdjoint.star_mul_self T).toReal_spectralRadius_complex_eq_norm).symm
  have hstar_mul : star T * T = φ (star A * A) := by
    dsimp [T]
    rw [← map_star, ← map_mul]
  have hrad_le : spectralRadius ℂ (φ (star A * A)) ≤ spectralRadius ℂ (star A * A) :=
    NonUnitalAlgHom.spectralRadius_apply_le φ.toNonUnitalAlgHom (star A * A)
  have hfin : spectralRadius ℂ (star A * A) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (star A * A))
  have hrad_toReal :
      (spectralRadius ℂ (star T * T)).toReal ≤ (spectralRadius ℂ (star A * A)).toReal := by
    rw [hstar_mul]
    exact ENNReal.toReal_mono hfin hrad_le
  have hgelf_le : (spectralRadius ℂ (star A * A)).toReal ≤ ‖star A * A‖ := by
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg (star A * A))]
    exact _root_.gelfandRadius_le_norm (star A * A)
  have hstarA_norm : ‖(star A).toJaffardSpace‖ = ‖A.toJaffardSpace‖ := by
    rw [JaffardAlgebra.toJaffardSpace_star, norm_star]
  have hsq_le : ‖T‖ ^ 2 ≤ (K₁⁻¹ * ‖A.toJaffardSpace‖) ^ 2 := by
    calc
      ‖T‖ ^ 2 = ‖star T * T‖ := hT_sq
      _ = (spectralRadius ℂ (star T * T)).toReal := hT_spec
      _ ≤ (spectralRadius ℂ (star A * A)).toReal := hrad_toReal
      _ ≤ ‖star A * A‖ := hgelf_le
      _ ≤ ‖star A‖ * ‖A‖ := norm_mul_le (star A) A
      _ ≤ (K₁⁻¹ * ‖(star A).toJaffardSpace‖) * (K₁⁻¹ * ‖A.toJaffardSpace‖) :=
          mul_le_mul (hnorm_le (star A)) (hnorm_le A) (norm_nonneg _) (by positivity)
      _ = (K₁⁻¹ * ‖A.toJaffardSpace‖) ^ 2 := by rw [hstarA_norm, sq]
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

/-- Continuous `ℓ^2` embedding (`JaffardAlgebra` operator-norm form):
`‖toLp2StarAlgHom hX hs A‖ ≤ C * ‖A‖` for all `A : JaffardAlgebra hX H hs`. -/
theorem exists_opNorm_toLp2StarAlgHom_le_norm (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardAlgebra hX H hs,
      ‖toLp2StarAlgHom (H := H) hX hs A‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_opNorm_toLp2StarAlgHom_le (H := H) hX hs
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  exact (hC A).trans
    (mul_le_mul_of_nonneg_left (JaffardAlgebra.norm_toJaffardSpace_le A) hC_pos.le)

/-- Continuous `ℓ^2` embedding (`JaffardSpace` form):
`‖jaffardToLpCLM hX hs 2 A‖ ≤ C * ‖A‖` for all `A : JaffardSpace X H s`. -/
theorem exists_opNorm_jaffardToLpCLM_two_le (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardSpace X H s, ‖jaffardToLpCLM hX hs 2 A‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_opNorm_toLp2StarAlgHom_le (H := H) hX hs
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  simpa only [toLp2StarAlgHom_apply] using hC ⟨A⟩

/-- Continuous `ℓ^2` embedding (`JaffardClass` form):
`‖jaffardToLpCLM hX hs 2 A.toJaffardSpace‖ ≤ C * ‖A‖` for all `A : JaffardClass hX H hs`. -/
theorem exists_opNorm_jaffardClass_toLp2_le (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardClass hX H hs,
      ‖jaffardToLpCLM hX hs 2 A.toJaffardSpace‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_opNorm_jaffardToLpCLM_two_le (H := H) hX hs
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  simpa only [JaffardClass.norm_toJaffardSpace] using hC A.toJaffardSpace

end ContinuousEmbedding

/-! ### Section 2: Quadratic Off-Diagonal Interpolation Inequality (Lemma 2.11) -/

section QuadraticInterpolation

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Splitting a summable real series indexed by `X` over `nearIndexSet X x τ` and
`farIndexSet X x τ`. -/
private lemma tsum_near_add_tsum_far {X : Set (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) {f : X → ℝ} (hf : Summable f) :
    (∑' n : nearIndexSet X x τ, f n.1) + (∑' n : farIndexSet X x τ, f n.1) = ∑' n : X, f n := by
  have hcompl : ∀ n : X, n ∈ farIndexSet X x τ ↔ n ∈ (nearIndexSet X x τ)ᶜ := fun _ ↦ by
    simp only [mem_farIndexSet_iff, Set.mem_compl_iff, mem_nearIndexSet_iff, not_le]
  have heq :
      (∑' n : farIndexSet X x τ, f n.1) = ∑' n : ↥((nearIndexSet X x τ)ᶜ), f n.1 :=
    (Equiv.subtypeEquivRight hcompl).tsum_eq fun n ↦ f n.1
  rw [heq]
  exact hf.tsum_subtype_add_tsum_subtype_compl (nearIndexSet X x τ)

/-- Generic bound on a `tsum` over `nearIndexSet X x τ` by `ncard * M`. -/
private lemma tsum_nearIndexSet_le_ncard_mul (hX : IsRelativelySeparated X)
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) {f : X → ℝ} {M : ℝ} (hM : ∀ n : X, f n ≤ M) :
    (∑' n : nearIndexSet X x τ, f n.1) ≤ ((nearIndexSet X x τ).ncard : ℝ) * M := by
  have hfin : (nearIndexSet X x τ).Finite := hX.finite_nearIndexSet x τ
  let : Fintype (nearIndexSet X x τ) := hfin.fintype
  rw [tsum_fintype]
  have hsum : (∑ n : nearIndexSet X x τ, f n.1) ≤
      (Fintype.card (nearIndexSet X x τ) : ℝ) * M := by
    calc
      (∑ n : nearIndexSet X x τ, f n.1)
        ≤ ∑ _n : nearIndexSet X x τ, M := Finset.sum_le_sum fun n _ ↦ hM n.1
      _ = (Fintype.card (nearIndexSet X x τ) : ℝ) * M := by simp
  have hcard : Fintype.card (nearIndexSet X x τ) = (nearIndexSet X x τ).ncard :=
    (Nat.card_eq_fintype_card).symm.trans (Nat.card_coe_set_eq (nearIndexSet X x τ))
  rwa [hcard] at hsum

/-- Combined near/far decomposition bound for any sequence `f : X → ℝ` satisfying `0 ≤ f n ≤ tNorm`
and `f n ≤ aNorm * (polyWeight s (x.1 - n.1))⁻¹`, given `τ = (aNorm / tNorm) ^ (1 / s)` and the
near/far estimates at `(x, τ)`. -/
private lemma tsum_split_near_far_le (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (x : X) (τ C₂ aNorm tNorm : ℝ) (ha_pos : 0 < aNorm) (ht_pos : 0 < tNorm)
    (hnear : ((nearIndexSet X x.1 τ).ncard : ℝ) ≤ C₂ * τ ^ (d : ℝ))
    (hfar : (∑' n : farIndexSet X x.1 τ, (polyWeight s (x.1 - n.1.1))⁻¹) ≤
      C₂ * τ ^ ((d : ℝ) - s))
    {f : X → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf_t : ∀ n, f n ≤ tNorm)
    (hf_a : ∀ n, f n ≤ aNorm * (polyWeight s (x.1 - n.1))⁻¹)
    (hτ_eq : τ = (aNorm / tNorm) ^ (1 / s)) :
    (∑' n : X, f n) ≤
      (2 * C₂) * aNorm ^ ((d : ℝ) / s) * tNorm ^ (1 - (d : ℝ) / s) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hsum_f : Summable f :=
    Summable.of_nonneg_of_le hf_nn hf_a
      ((hX.summable_inv_polyWeight_sub hs x.1).mul_left aNorm)
  have hnear_sum : (∑' n : nearIndexSet X x.1 τ, f n.1) ≤ C₂ * τ ^ (d : ℝ) * tNorm :=
    (tsum_nearIndexSet_le_ncard_mul hX x.1 τ hf_t).trans
      (mul_le_mul_of_nonneg_right hnear ht_pos.le)
  have hfar_sum :
      (∑' n : farIndexSet X x.1 τ, f n.1) ≤ aNorm * (C₂ * τ ^ ((d : ℝ) - s)) := by
    have hsub_f : Summable fun n : farIndexSet X x.1 τ ↦ f n.1 :=
      hsum_f.subtype (· ∈ farIndexSet X x.1 τ)
    have hsub_w : Summable fun n : farIndexSet X x.1 τ ↦ (polyWeight s (x.1 - n.1.1))⁻¹ :=
      (hX.summable_inv_polyWeight_sub hs x.1).subtype (· ∈ farIndexSet X x.1 τ)
    calc
      (∑' n : farIndexSet X x.1 τ, f n.1)
        ≤ ∑' n : farIndexSet X x.1 τ, aNorm * (polyWeight s (x.1 - n.1.1))⁻¹ :=
          hsub_f.tsum_le_tsum (fun n ↦ hf_a n.1) (hsub_w.mul_left aNorm)
      _ = aNorm * ∑' n : farIndexSet X x.1 τ, (polyWeight s (x.1 - n.1.1))⁻¹ := tsum_mul_left
      _ ≤ aNorm * (C₂ * τ ^ ((d : ℝ) - s)) := mul_le_mul_of_nonneg_left hfar ha_pos.le
  have hrat_pos : 0 < aNorm / tNorm := div_pos ha_pos ht_pos
  have hpow_d : τ ^ (d : ℝ) * tNorm = aNorm ^ ((d : ℝ) / s) * tNorm ^ (1 - (d : ℝ) / s) := by
    rw [hτ_eq, ← Real.rpow_mul hrat_pos.le, Real.div_rpow ha_pos.le ht_pos.le,
      show (1 / s) * (d : ℝ) = (d : ℝ) / s by ring, Real.rpow_sub ht_pos, Real.rpow_one]
    ring
  have hpow_ds :
      aNorm * τ ^ ((d : ℝ) - s) = aNorm ^ ((d : ℝ) / s) * tNorm ^ (1 - (d : ℝ) / s) := by
    rw [hτ_eq, ← Real.rpow_mul hrat_pos.le,
      show (1 / s) * ((d : ℝ) - s) = (d : ℝ) / s - 1 by field_simp [hs_pos.ne'],
      Real.div_rpow ha_pos.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← mul_assoc]
    have ha_pow : aNorm * aNorm ^ ((d : ℝ) / s - 1) = aNorm ^ ((d : ℝ) / s) := by
      calc
        aNorm * aNorm ^ ((d : ℝ) / s - 1)
          = aNorm ^ (1 : ℝ) * aNorm ^ ((d : ℝ) / s - 1) := by rw [Real.rpow_one]
        _ = aNorm ^ ((1 : ℝ) + ((d : ℝ) / s - 1)) := (Real.rpow_add ha_pos _ _).symm
        _ = aNorm ^ ((d : ℝ) / s) := by ring_nf
    rw [ha_pow, show -((d : ℝ) / s - 1) = 1 - (d : ℝ) / s by ring]
  calc
    (∑' n : X, f n)
      = (∑' n : nearIndexSet X x.1 τ, f n.1) + (∑' n : farIndexSet X x.1 τ, f n.1) :=
        (tsum_near_add_tsum_far x.1 τ hsum_f).symm
    _ ≤ C₂ * τ ^ (d : ℝ) * tNorm + aNorm * (C₂ * τ ^ ((d : ℝ) - s)) :=
        add_le_add hnear_sum hfar_sum
    _ = (2 * C₂) * aNorm ^ ((d : ℝ) / s) * tNorm ^ (1 - (d : ℝ) / s) := by
        rw [show C₂ * τ ^ (d : ℝ) * tNorm + aNorm * (C₂ * τ ^ ((d : ℝ) - s)) =
          C₂ * (τ ^ (d : ℝ) * tNorm) + C₂ * (aNorm * τ ^ ((d : ℝ) - s)) by ring,
          hpow_d, hpow_ds]
        ring

/-- Quadratic off-diagonal interpolation inequality (`JaffardSpace` form): for relatively
separated `X ⊆ ℝ^d` and `s > d`, with `γ = 1 - d / s ∈ (0, 1]`, there exists `C > 0` such that
`‖JaffardSpace.mul hX hs A A‖ ≤ C * ‖A‖ ^ (2 - γ) * ‖jaffardToLpCLM hX hs 2 A‖ ^ γ` for all
`A : JaffardSpace X H s`. -/
theorem exists_norm_sq_le_jaffardSpace (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardSpace X H s,
      ‖JaffardSpace.mul hX hs A A‖ ≤
        C * ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) *
          ‖jaffardToLpCLM hX hs 2 A‖ ^ (1 - (d : ℝ) / s) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hθ_pos : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hγ_pos : 0 < 1 - (d : ℝ) / s := by rw [sub_pos, div_lt_one hs_pos]; exact hs
  have h2γ_pos : 0 < 2 - (1 - (d : ℝ) / s) := by
    have : 0 ≤ (d : ℝ) / s := div_nonneg (Nat.cast_nonneg d) hs_pos.le
    linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_opNorm_jaffardToLpCLM_two_le (H := H) hX hs
  let τ₀ : ℝ := C₁ ^ (-(1 / s)) / 2
  have hτ₀_pos : 0 < τ₀ := div_pos (Real.rpow_pos_of_pos hC₁_pos _) zero_lt_two
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hX.exists_nearIndexSet_ncard_and_tsum_farIndexSet_le hs hτ₀_pos
  refine ⟨(2 : ℝ) ^ (s + 2) * C₂, by positivity, fun A ↦ ?_⟩
  by_cases hA0 : A = 0
  · subst hA0; simp [h2γ_pos.ne', hγ_pos.ne']
  · have ha_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    let T := jaffardToLpCLM hX hs 2 A
    have hT0 : T ≠ 0 := fun h0 ↦
      hA0 (jaffardToLpCLM_injective hX hs 2 (by simpa [T, map_zero] using h0))
    have ht_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    have hratio_ge : C₁⁻¹ ≤ ‖A‖ / ‖T‖ :=
      (le_div_iff₀ ht_pos).mpr ((inv_mul_le_iff₀ hC₁_pos).mpr (hC₁ A))
    let τ : ℝ := (‖A‖ / ‖T‖) ^ (1 / s)
    have hτ_ge : C₁ ^ (-(1 / s)) ≤ τ := by
      rw [Real.rpow_neg hC₁_pos.le, ← Real.inv_rpow hC₁_pos.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hC₁_pos.le) hratio_ge hθ_pos.le
    have hτ_gt : τ₀ < τ := lt_of_lt_of_le (half_lt_self (Real.rpow_pos_of_pos hC₁_pos _)) hτ_ge
    refine (JaffardSpace.norm_le_iff (by positivity)).mpr fun k l ↦ ?_
    obtain ⟨hnear_l, hfar_l⟩ := hC₂ l τ hτ_gt
    obtain ⟨hnear_k, hfar_k⟩ := hC₂ k τ hτ_gt
    have hcol_le :
        (∑' n : X, ‖A n l‖) ≤ (2 * C₂) * ‖A‖ ^ ((d : ℝ) / s) * ‖T‖ ^ (1 - (d : ℝ) / s) := by
      refine tsum_split_near_far_le hX hs l τ C₂ ‖A‖ ‖T‖ ha_pos ht_pos hnear_l hfar_l
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (fun n ↦ ?_) rfl
      · rw [← lpMatrixEntry_jaffardToLpCLM hX hs 2 A n l]; exact norm_lpMatrixEntry_le T n l
      · rw [polyWeight_sub_comm]; exact JaffardSpace.norm_apply_le A n l
    have hrow_le :
        (∑' n : X, ‖A k n‖) ≤ (2 * C₂) * ‖A‖ ^ ((d : ℝ) / s) * ‖T‖ ^ (1 - (d : ℝ) / s) := by
      refine tsum_split_near_far_le hX hs k τ C₂ ‖A‖ ‖T‖ ha_pos ht_pos hnear_k hfar_k
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (fun n ↦ ?_) rfl
      · rw [← lpMatrixEntry_jaffardToLpCLM hX hs 2 A k n]; exact norm_lpMatrixEntry_le T k n
      · exact JaffardSpace.norm_apply_le A k n
    have hsum_col : Summable fun n : X ↦ ‖A n l‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [polyWeight_sub_comm]; exact JaffardSpace.norm_apply_le A n l)
        ((hX.summable_inv_polyWeight_sub hs l.1).mul_left ‖A‖)
    have hsum_row : Summable fun n : X ↦ ‖A k n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ JaffardSpace.norm_apply_le A k n)
        ((hX.summable_inv_polyWeight_sub hs k.1).mul_left ‖A‖)
    have hsum_prod : Summable fun n : X ↦ ‖A k n‖ * ‖A n l‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((hX.summable_mul_one_add_norm_sub_rpow hs k l).mul_left (‖A‖ * ‖A‖))
      calc
        ‖A k n‖ * ‖A n l‖
          ≤ (‖A‖ * (1 + ‖k.1 - n.1‖) ^ (-s)) * (‖A‖ * (1 + ‖n.1 - l.1‖) ^ (-s)) :=
            mul_le_mul (JaffardSpace.norm_apply_le_rpow A k n)
              (JaffardSpace.norm_apply_le_rpow A n l) (norm_nonneg _) (by positivity)
        _ = (‖A‖ * ‖A‖) * ((1 + ‖k.1 - n.1‖) ^ (-s) * (1 + ‖l.1 - n.1‖) ^ (-s)) := by
            rw [norm_sub_rev n.1 l.1]; ring
    have hsum_comp : Summable fun n : X ↦ ‖(A k n).comp (A n l)‖ :=
      JaffardSpace.summable_norm_comp_mul hX hs A A k l
    have hpt_w : ∀ n : X,
        ‖A k n‖ * ‖A n l‖ * polyWeight s (k.1 - l.1) ≤
          (2 : ℝ) ^ s * ‖A‖ * (‖A n l‖ + ‖A k n‖) := fun n ↦ by
      have htri := polyWeight_sub_le_two_rpow_mul_add hs_pos.le k.1 l.1 n.1
      have h1 := JaffardSpace.norm_apply_mul_polyWeight_le A k n
      have h2 := JaffardSpace.norm_apply_mul_polyWeight_le A n l
      calc
        ‖A k n‖ * ‖A n l‖ * polyWeight s (k.1 - l.1)
          ≤ ‖A k n‖ * ‖A n l‖ *
              ((2 : ℝ) ^ s * (polyWeight s (k.1 - n.1) + polyWeight s (n.1 - l.1))) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (2 : ℝ) ^ s * ((‖A k n‖ * polyWeight s (k.1 - n.1)) * ‖A n l‖ +
              ‖A k n‖ * (‖A n l‖ * polyWeight s (n.1 - l.1))) := by ring
        _ ≤ (2 : ℝ) ^ s * (‖A‖ * ‖A n l‖ + ‖A k n‖ * ‖A‖) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (by positivity)
        _ = (2 : ℝ) ^ s * ‖A‖ * (‖A n l‖ + ‖A k n‖) := by ring
    have hmul_est :
        ‖JaffardSpace.mul hX hs A A k l‖ * polyWeight s (k.1 - l.1) ≤
          (2 : ℝ) ^ s * ‖A‖ * ((∑' n : X, ‖A n l‖) + ∑' n : X, ‖A k n‖) := by
      calc
        ‖JaffardSpace.mul hX hs A A k l‖ * polyWeight s (k.1 - l.1)
          = ‖∑' n : X, (A k n).comp (A n l)‖ * polyWeight s (k.1 - l.1) := by
            rw [JaffardSpace.mul_apply]
        _ ≤ (∑' n : X, ‖(A k n).comp (A n l)‖) * polyWeight s (k.1 - l.1) :=
            mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsum_comp) (polyWeight_pos s _).le
        _ ≤ (∑' n : X, ‖A k n‖ * ‖A n l‖) * polyWeight s (k.1 - l.1) :=
            mul_le_mul_of_nonneg_right
              (hsum_comp.tsum_le_tsum
                (fun n ↦ ContinuousLinearMap.opNorm_comp_le (A k n) (A n l)) hsum_prod)
              (polyWeight_pos s _).le
        _ = ∑' n : X, ‖A k n‖ * ‖A n l‖ * polyWeight s (k.1 - l.1) := tsum_mul_right.symm
        _ ≤ ∑' n : X, (2 : ℝ) ^ s * ‖A‖ * (‖A n l‖ + ‖A k n‖) :=
            (hsum_prod.mul_right _).tsum_le_tsum hpt_w ((hsum_col.add hsum_row).mul_left _)
        _ = (2 : ℝ) ^ s * ‖A‖ * ((∑' n : X, ‖A n l‖) + ∑' n : X, ‖A k n‖) := by
            rw [tsum_mul_left, hsum_col.tsum_add hsum_row]
    have hexp_a : ‖A‖ * ‖A‖ ^ ((d : ℝ) / s) = ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) := by
      calc
        ‖A‖ * ‖A‖ ^ ((d : ℝ) / s)
          = ‖A‖ ^ (1 : ℝ) * ‖A‖ ^ ((d : ℝ) / s) := by rw [Real.rpow_one]
        _ = ‖A‖ ^ ((1 : ℝ) + (d : ℝ) / s) := (Real.rpow_add ha_pos _ _).symm
        _ = ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) := by ring_nf
    have hexp_2 : (2 : ℝ) ^ s * 4 = (2 : ℝ) ^ (s + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
    calc
      ‖JaffardSpace.mul hX hs A A k l‖ * polyWeight s (k.1 - l.1)
        ≤ (2 : ℝ) ^ s * ‖A‖ * ((∑' n : X, ‖A n l‖) + ∑' n : X, ‖A k n‖) := hmul_est
      _ ≤ (2 : ℝ) ^ s * ‖A‖ *
            ((4 * C₂) * ‖A‖ ^ ((d : ℝ) / s) * ‖T‖ ^ (1 - (d : ℝ) / s)) :=
          mul_le_mul_of_nonneg_left (by linarith [add_le_add hcol_le hrow_le]) (by positivity)
      _ = ((2 : ℝ) ^ s * 4) * C₂ * (‖A‖ * ‖A‖ ^ ((d : ℝ) / s)) *
            ‖T‖ ^ (1 - (d : ℝ) / s) := by ring
      _ = (2 : ℝ) ^ (s + 2) * C₂ * ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) *
            ‖T‖ ^ (1 - (d : ℝ) / s) := by rw [hexp_2, hexp_a]

/-- Quadratic off-diagonal interpolation inequality (`JaffardAlgebra` form with respect to the
Jaffard norm `‖A.toJaffardSpace‖`). -/
theorem exists_norm_sq_le_jaffardAlgebra (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardAlgebra hX H hs,
      ‖(A ^ 2).toJaffardSpace‖ ≤
        C * ‖A.toJaffardSpace‖ ^ (2 - (1 - (d : ℝ) / s)) *
          ‖toLp2StarAlgHom (H := H) hX hs A‖ ^ (1 - (d : ℝ) / s) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_jaffardSpace (H := H) hX hs
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  rw [sq, JaffardAlgebra.toJaffardSpace_mul, toLp2StarAlgHom_apply]
  exact hC A.toJaffardSpace

/-- Quadratic off-diagonal interpolation inequality (`JaffardAlgebra` operator-norm form). -/
theorem exists_algebraNorm_sq_le_jaffardAlgebra (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardAlgebra hX H hs,
      ‖A ^ 2‖ ≤
        C * ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) *
          ‖toLp2StarAlgHom (H := H) hX hs A‖ ^ (1 - (d : ℝ) / s) := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hnorm⟩ :=
    JaffardAlgebra.exists_norm_equiv (hX := hX) (H := H) (hs := hs)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_jaffardAlgebra (H := H) hX hs
  have h2γ_nn : 0 ≤ 2 - (1 - (d : ℝ) / s) := by
    have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
    have : 0 ≤ (d : ℝ) / s := div_nonneg (Nat.cast_nonneg d) hs_pos.le
    linarith
  refine ⟨K₁⁻¹ * C * K₂ ^ (2 - (1 - (d : ℝ) / s)), by positivity, fun A ↦ ?_⟩
  have hpow : ‖A.toJaffardSpace‖ ^ (2 - (1 - (d : ℝ) / s)) ≤
      K₂ ^ (2 - (1 - (d : ℝ) / s)) * ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) := by
    simpa only [Real.mul_rpow hK₂.le (norm_nonneg A)] using
      Real.rpow_le_rpow (norm_nonneg _) (hnorm A).2 h2γ_nn
  calc
    ‖A ^ 2‖ ≤ K₁⁻¹ * ‖(A ^ 2).toJaffardSpace‖ := (le_inv_mul_iff₀ hK₁).mpr (hnorm (A ^ 2)).1
    _ ≤ K₁⁻¹ * (C * ‖A.toJaffardSpace‖ ^ (2 - (1 - (d : ℝ) / s)) *
          ‖toLp2StarAlgHom (H := H) hX hs A‖ ^ (1 - (d : ℝ) / s)) :=
        mul_le_mul_of_nonneg_left (hC A) (inv_nonneg.mpr hK₁.le)
    _ ≤ K₁⁻¹ * (C * (K₂ ^ (2 - (1 - (d : ℝ) / s)) * ‖A‖ ^ (2 - (1 - (d : ℝ) / s))) *
          ‖toLp2StarAlgHom (H := H) hX hs A‖ ^ (1 - (d : ℝ) / s)) := by gcongr
    _ = K₁⁻¹ * C * K₂ ^ (2 - (1 - (d : ℝ) / s)) * ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) *
          ‖toLp2StarAlgHom (H := H) hX hs A‖ ^ (1 - (d : ℝ) / s) := by ring

/-- Quadratic off-diagonal interpolation inequality (`JaffardClass` form). -/
theorem exists_norm_sq_le_jaffardClass (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardClass hX H hs,
      ‖A ^ 2‖ ≤
        C * ‖A‖ ^ (2 - (1 - (d : ℝ) / s)) *
          ‖jaffardToLpCLM hX hs 2 A.toJaffardSpace‖ ^ (1 - (d : ℝ) / s) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_jaffardSpace (H := H) hX hs
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  cases A with | mk A₀ =>
  have hsq_eq : ((⟨A₀⟩ : JaffardClass hX H hs) ^ 2).toJaffardSpace =
      JaffardSpace.mul hX hs A₀ A₀ := by
    refine JaffardSpace.ext fun k l ↦ ?_
    rw [sq, JaffardClass.mul_apply, JaffardSpace.mul_apply]
  rw [← JaffardClass.norm_toJaffardSpace, hsq_eq, ← JaffardClass.norm_toJaffardSpace]
  exact hC A₀

end QuadraticInterpolation

/-! ### Section 3: Inverse-Closedness, Symmetry, and the Wiener Pair Property -/

section InverseClosed

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral radius domination via Brandenburg's trick:
`spectralRadius ℂ A ≤ spectralRadius ℂ (toLp2StarAlgHom hX hs A)` for all
`A : JaffardAlgebra hX H hs`. -/
theorem spectralRadius_le_toLp2 (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardAlgebra hX H hs) :
    spectralRadius ℂ A ≤ spectralRadius ℂ (toLp2StarAlgHom (H := H) hX hs A) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hγ_pos : 0 < 1 - (d : ℝ) / s := by rw [sub_pos, div_lt_one hs_pos]; exact hs
  have hγ_lt : 1 - (d : ℝ) / s < 2 := by
    have : 0 ≤ (d : ℝ) / s := div_nonneg (Nat.cast_nonneg d) hs_pos.le
    linarith
  obtain ⟨K₁, hK₁, K₂, hK₂, hν⟩ :=
    JaffardAlgebra.exists_norm_equiv (hX := hX) (H := H) (hs := hs)
  obtain ⟨C, hC_pos, hsq⟩ := exists_norm_sq_le_jaffardAlgebra (H := H) hX hs
  exact spectralRadius_le_of_equiv_norm_sq_le (toLp2StarAlgHom (H := H) hX hs).toAlgHom
    hK₁ hK₂ hν hγ_pos hγ_lt hC_pos hsq A

/-- Spectral radius equality `spectralRadius ℂ A = spectralRadius ℂ (toLp2StarAlgHom hX hs A)`
for all `A : JaffardAlgebra hX H hs`. -/
theorem spectralRadius_toLp2_eq (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardAlgebra hX H hs) :
    spectralRadius ℂ A = spectralRadius ℂ (toLp2StarAlgHom (H := H) hX hs A) :=
  le_antisymm (spectralRadius_le_toLp2 hX hs A)
    (NonUnitalAlgHom.spectralRadius_apply_le (toLp2StarAlgHom (H := H) hX hs).toNonUnitalAlgHom A)

/-- For every relatively separated `X ⊆ ℝ^d` and `s > d`, `toLp2StarAlgHom hX hs` is
inverse-closed in `B(ℓ^2(X; H))`. -/
theorem isInverseClosedHom_toLp2StarAlgHom (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    IsInverseClosedHom (toLp2StarAlgHom (H := H) hX hs) :=
  isInverseClosedHom_iff_spectralRadius_le.mpr fun A _ ↦ spectralRadius_le_toLp2 hX hs A

/-- For every relatively separated `X ⊆ ℝ^d` and `s > d`, `JaffardAlgebra hX H hs` is a
symmetric Banach `⋆`-algebra. -/
theorem isSymmetricStarAlgebra_jaffardAlgebra (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    IsSymmetricStarAlgebra (JaffardAlgebra hX H hs) :=
  isSymmetricStarAlgebra_of_isInverseClosedHom (isInverseClosedHom_toLp2StarAlgHom (H := H) hX hs)

/-- For every relatively separated `X ⊆ ℝ^d` and `s > d`, `JaffardClass hX H hs` is a
symmetric unital `⋆`-algebra. -/
theorem isSymmetricStarAlgebra_jaffardClass (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) :
    IsSymmetricStarAlgebra (JaffardClass hX H hs) :=
  (isSymmetricStarAlgebra_jaffardAlgebra (H := H) hX hs).of_starAlgEquiv
    (JaffardAlgebra.toJaffardClassStarAlgEquiv (hX := hX) (H := H) (hs := hs))

/-- The spectrum of `A : JaffardAlgebra hX H hs` agrees with the spectrum of its operator
realization `toLp2StarAlgHom hX hs A` in `B(ℓ^2(X; H))`. -/
theorem spectrum_toLp2StarAlgHom (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardAlgebra hX H hs) :
    spectrum ℂ (toLp2StarAlgHom (H := H) hX hs A) = spectrum ℂ A :=
  (isInverseClosedHom_toLp2StarAlgHom (H := H) hX hs).spectrum_eq A

/-- Nonnegativity of `spectrum ℂ (star A * A)` in `JaffardAlgebra hX H hs` (`s > d`). -/
theorem spectrum_star_mul_self_subset_Ici_jaffardAlgebra (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) (A : JaffardAlgebra hX H hs) :
    spectrum ℂ (star A * A) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ) :=
  spectrum_star_mul_self_subset_Ici_of_isInverseClosedHom
    (isInverseClosedHom_toLp2StarAlgHom (H := H) hX hs) A

/-- Nonnegativity of `spectrum ℂ (star A * A)` in `JaffardClass hX H hs` (`s > d`). -/
theorem spectrum_star_mul_self_subset_Ici_jaffardClass (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) (A : JaffardClass hX H hs) :
    spectrum ℂ (star A * A) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ) :=
  have : IsSymmetricStarAlgebra (JaffardClass hX H hs) :=
    isSymmetricStarAlgebra_jaffardClass (H := H) hX hs
  isSymmetricStarAlgebra_iff_spectrum_star_mul_self_subset_Ici.mp inferInstance A

end InverseClosed

section JaffardStarSubalgebra

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}

/-- The `⋆`-subalgebra `jaffardStarSubalgebra hX H hs` is inverse-closed in
`lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2`. -/
theorem isInverseClosedSubalgebra_jaffardStarSubalgebra (hX : IsRelativelySeparated X)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : ℝ} (hs : (d : ℝ) < s) :
    IsInverseClosedSubalgebra (jaffardStarSubalgebra hX H hs) := by
  rw [isInverseClosedSubalgebra_iff]
  rintro ⟨T, hT⟩ hu
  have hmem : MemJaffard s (lpMatrixEntry T) :=
    (mem_jaffardStarSubalgebra_iff hX hs T).mp hT
  obtain ⟨A₀, hA₀⟩ := (mem_range_jaffardToLpCLM_iff hX hs ENNReal.ofNat_ne_top T).mpr hmem
  let A : JaffardAlgebra hX H hs := ⟨A₀⟩
  have hA : toLp2StarAlgHom (H := H) hX hs A = T := by
    simpa only [toLp2StarAlgHom_apply] using hA₀
  have huA : IsUnit A :=
    isInverseClosedHom_iff.mp (isInverseClosedHom_toLp2StarAlgHom (H := H) hX hs) A
      (by simpa only [hA] using hu)
  obtain ⟨u, hu_eq⟩ := huA
  let B : JaffardAlgebra hX H hs := ↑u⁻¹
  have hB_mem : toLp2StarAlgHom (H := H) hX hs B ∈ jaffardStarSubalgebra hX H hs := by
    rw [mem_jaffardStarSubalgebra_iff,
      ← mem_range_jaffardToLpCLM_iff hX hs (p := 2) ENNReal.ofNat_ne_top]
    exact ⟨B.toJaffardSpace, (toLp2StarAlgHom_apply hX hs B).symm⟩
  refine ⟨⟨⟨T, hT⟩, ⟨toLp2StarAlgHom (H := H) hX hs B, hB_mem⟩, ?_, ?_⟩, rfl⟩
  · ext : 1
    change T * toLp2StarAlgHom (H := H) hX hs B = 1
    rw [← hA, ← hu_eq, ← map_mul, u.mul_inv, map_one]
  · ext : 1
    change toLp2StarAlgHom (H := H) hX hs B * T = 1
    rw [← hA, ← hu_eq, ← map_mul, u.inv_mul, map_one]

/-- `jaffardStarSubalgebra hX H hs` is a symmetric unital `⋆`-subalgebra of `B(ℓ^2(X; H))`. -/
theorem isSymmetricStarAlgebra_jaffardStarSubalgebra (hX : IsRelativelySeparated X)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : ℝ} (hs : (d : ℝ) < s) :
    IsSymmetricStarAlgebra (jaffardStarSubalgebra hX H hs) :=
  isSymmetricStarAlgebra_of_isInverseClosedSubalgebra
    (isInverseClosedSubalgebra_jaffardStarSubalgebra hX H hs)

end JaffardStarSubalgebra

section WienerPair

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Wiener pair property for `B(ℓ^2(X; H))`: if `T ∈ B(ℓ^2(X; H))` has matrix entries in
`MemJaffard s` (`s > d`) and is invertible in `B(ℓ^2(X; H))`, then its inverse `↑hunit.unit⁻¹`
also has matrix entries in `MemJaffard s`. -/
theorem memJaffard_lpMatrixEntry_inv_of_isUnit (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s)
    {T : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2}
    (hT : MemJaffard s (lpMatrixEntry T)) (hunit : IsUnit T) :
    MemJaffard s
      (lpMatrixEntry (↑hunit.unit⁻¹ : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2)) := by
  have hmem : (↑hunit.unit : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) ∈
      jaffardStarSubalgebra hX H hs := by
    rw [hunit.unit_spec, mem_jaffardStarSubalgebra_iff]
    exact hT
  have hinv_mem : (↑hunit.unit⁻¹ : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) ∈
      jaffardStarSubalgebra hX H hs :=
    (isInverseClosedSubalgebra_iff_mem_inv.mp
      (isInverseClosedSubalgebra_jaffardStarSubalgebra hX H hs)) hunit.unit hmem
  rwa [mem_jaffardStarSubalgebra_iff] at hinv_mem

/-- Wiener pair property (`JaffardSpace` matrix inverse form): if `A : JaffardSpace X H s`
(`s > d`) represents an invertible operator `jaffardToLpCLM hX hs 2 A` in `B(ℓ^2(X; H))`, then
there exists `B : JaffardSpace X H s` realizing its operator inverse `↑hunit.unit⁻¹` as a
two-sided matrix inverse of `A` in `JaffardSpace X H s`. -/
theorem exists_jaffardSpace_inv_of_isUnit_jaffardToLpCLM (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) {A : JaffardSpace X H s}
    (hunit : IsUnit (jaffardToLpCLM hX hs 2 A)) :
    ∃ B : JaffardSpace X H s,
      jaffardToLpCLM hX hs 2 B =
        (↑hunit.unit⁻¹ : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) ∧
        JaffardSpace.mul hX hs A B = JaffardSpace.idMatrix ∧
        JaffardSpace.mul hX hs B A = JaffardSpace.idMatrix ∧
        MemJaffard s
          (lpMatrixEntry (↑hunit.unit⁻¹ : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2)) := by
  obtain ⟨U, hU⟩ :=
    isInverseClosedHom_iff.mp (isInverseClosedHom_toLp2StarAlgHom (H := H) hX hs) ⟨A⟩
      (by simpa only [toLp2StarAlgHom_apply] using hunit)
  let B : JaffardSpace X H s := (↑U⁻¹ : JaffardAlgebra hX H hs).toJaffardSpace
  have hB_op : jaffardToLpCLM hX hs 2 B =
      (↑hunit.unit⁻¹ : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) := by
    have hmul1 : jaffardToLpCLM hX hs 2 A * jaffardToLpCLM hX hs 2 B = 1 := by
      have hU_mul : toLp2StarAlgHom (H := H) hX hs (↑U * ↑U⁻¹) = 1 := by
        rw [U.mul_inv, map_one]
      simpa only [map_mul, toLp2StarAlgHom_apply, hU] using hU_mul
    exact (Units.inv_eq_of_mul_eq_one_right (by simpa only [hunit.unit_spec] using hmul1)).symm
  have hAB : JaffardSpace.mul hX hs A B = JaffardSpace.idMatrix := by
    apply jaffardToLpCLM_injective hX hs 2
    rw [jaffardToLpCLM_mul hX hs 2 ENNReal.ofNat_ne_top,
      jaffardToLpCLM_idMatrix hX hs 2 ENNReal.ofNat_ne_top, hB_op]
    have hmul := hunit.unit.mul_inv
    rwa [hunit.unit_spec] at hmul
  have hBA : JaffardSpace.mul hX hs B A = JaffardSpace.idMatrix := by
    apply jaffardToLpCLM_injective hX hs 2
    rw [jaffardToLpCLM_mul hX hs 2 ENNReal.ofNat_ne_top,
      jaffardToLpCLM_idMatrix hX hs 2 ENNReal.ofNat_ne_top, hB_op]
    have hmul := hunit.unit.inv_mul
    rwa [hunit.unit_spec] at hmul
  have hmem : MemJaffard s
      (lpMatrixEntry (↑hunit.unit⁻¹ : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2)) := by
    rw [← hB_op]
    have hEq : lpMatrixEntry (jaffardToLpCLM hX hs 2 B) = fun k l ↦ B k l := by
      funext k l; exact lpMatrixEntry_jaffardToLpCLM hX hs 2 B k l
    rw [hEq]
    exact B.memJaffard
  exact ⟨B, hB_op, hAB, hBA, hmem⟩

end WienerPair

/-! ### Section 4: Non-Degenerate Intended-Domain Witness (`ℤ ⊆ ℝ¹`, `ℓ²(ℕ; ℂ)`) -/

section Witness

private def realVec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma norm_realVec1 (t : ℝ) : ‖realVec1 t‖ = |t| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  simpa [realVec1, Real.norm_eq_abs] using Real.sqrt_sq_eq_abs |t|

private def intPoint (z : ℤ) : intLattice 1 :=
  ⟨realVec1 (z : ℝ), by rw [intLattice_def]; exact ⟨fun _ ↦ z, rfl⟩⟩

private lemma intPoint_injective : Function.Injective intPoint := fun _ _ h ↦
  Int.cast_injective (congr_arg (fun k : intLattice 1 ↦ k.1 0) h)

private lemma add_realVec1_mem_intLattice {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ intLattice 1) (t : ℤ) : v + realVec1 (t : ℝ) ∈ intLattice 1 := by
  rw [intLattice_def] at hv ⊢
  rcases hv with ⟨m, hm⟩
  exact ⟨fun i ↦ m i + t, by ext i; simp [← hm, realVec1, Int.cast_add]⟩

private def succLattice (k : intLattice 1) : intLattice 1 :=
  ⟨k.1 + realVec1 1, by simpa using add_realVec1_mem_intLattice k.2 1⟩

private def predLattice (k : intLattice 1) : intLattice 1 :=
  ⟨k.1 - realVec1 1, by
    have hsub : k.1 - realVec1 1 = k.1 + realVec1 ((-1 : ℤ) : ℝ) := by
      ext i; simp [realVec1, sub_eq_add_neg]
    rw [hsub]
    exact add_realVec1_mem_intLattice k.2 (-1)⟩

private lemma predLattice_succLattice (k : intLattice 1) : predLattice (succLattice k) = k :=
  Subtype.ext (add_sub_cancel_right k.1 (realVec1 1))

private lemma succLattice_predLattice (k : intLattice 1) : succLattice (predLattice k) = k :=
  Subtype.ext (sub_add_cancel k.1 (realVec1 1))

private lemma eq_succLattice_iff (k l : intLattice 1) :
    k = succLattice l ↔ l = predLattice k :=
  ⟨by rintro rfl; exact (predLattice_succLattice l).symm,
   by rintro rfl; exact (succLattice_predLattice k).symm⟩

private lemma succLattice_intPoint (z : ℤ) : succLattice (intPoint z) = intPoint (z + 1) := by
  apply Subtype.ext; ext i; fin_cases i; simp [succLattice, intPoint, realVec1, Int.cast_add]

private lemma predLattice_intPoint (z : ℤ) : predLattice (intPoint z) = intPoint (z - 1) := by
  apply Subtype.ext; ext i; fin_cases i; simp [predLattice, intPoint, realVec1, Int.cast_sub]

private noncomputable def predLatticeEquiv : intLattice 1 ≃ intLattice 1 where
  toFun := predLattice
  invFun := succLattice
  left_inv := succLattice_predLattice
  right_inv := predLattice_succLattice

/-- Non-scalar rank-one operator `E_{0, 1}` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
private noncomputable def witnessEntryOp :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lpSingleCLM ℂ 2 0).comp (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1)

private lemma norm_witnessEntryOp_le_one : ‖witnessEntryOp‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    have := mul_le_mul (norm_lpSingleCLM_le (𝕜 := ℂ) (E := ℂ) (p := 2) 0)
      (norm_evalCLM_le_one (𝕜 := ℂ) (E := ℂ) (p := 2) (ι := ℕ) 1) (norm_nonneg _) zero_le_one
    simpa only [mul_one] using this

private lemma witnessEntryOp_ne_zero : witnessEntryOp ≠ 0 := fun h0 ↦ by
  have hev := congr_arg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    (T (lpSingleCLM ℂ 2 1 (1 : ℂ))) 0) h0
  simp only [witnessEntryOp, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
    lpSingleCLM_apply_self, zero_apply, lp.coeFn_zero, Pi.zero_apply] at hev
  exact one_ne_zero hev

private lemma witnessEntryOp_not_normal :
    (ContinuousLinearMap.adjoint witnessEntryOp).comp witnessEntryOp ≠
      witnessEntryOp.comp (ContinuousLinearMap.adjoint witnessEntryOp) := by
  have hadj_eval :
      ContinuousLinearMap.adjoint (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (1 : ℕ)) =
        lpSingleCLM ℂ (E := ℂ) 2 (1 : ℕ) := by
    rw [← adjoint_lpSingleCLM (H := ℂ) 1, ContinuousLinearMap.adjoint_adjoint]
  have hadj :
      ContinuousLinearMap.adjoint witnessEntryOp =
        (lpSingleCLM ℂ (E := ℂ) 2 (1 : ℕ)).comp (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (0 : ℕ)) := by
    rw [witnessEntryOp, ContinuousLinearMap.adjoint_comp, adjoint_lpSingleCLM, hadj_eval]
  intro heq
  have hev := congr_arg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    (T (lpSingleCLM ℂ 2 0 (1 : ℂ))) 0) heq
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj] at hev
  simp only [witnessEntryOp, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
    lpSingleCLM_apply_self, lpSingleCLM_apply_ne (by decide : (1 : ℕ) ≠ 0), map_zero,
    lp.coeFn_zero, Pi.zero_apply] at hev
  exact zero_ne_one hev

private noncomputable def witnessShiftMatrix (k l : intLattice 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  classical
  exact if k = succLattice l then witnessEntryOp else 0

private lemma witnessShiftMatrix_apply_eq {k l : intLattice 1} (h : k = succLattice l) :
    witnessShiftMatrix k l = witnessEntryOp := by
  dsimp only [witnessShiftMatrix]
  split_ifs
  rfl

private lemma witnessShiftMatrix_apply_ne {k l : intLattice 1} (h : k ≠ succLattice l) :
    witnessShiftMatrix k l = 0 := by
  dsimp only [witnessShiftMatrix]
  split_ifs with heq
  · exact absurd heq h
  · rfl

private lemma witnessShiftMatrix_bound (k l : intLattice 1) :
    ‖witnessShiftMatrix k l‖ * polyWeight 2 (k.1 - l.1) ≤ 4 := by
  by_cases hkl : k = succLattice l
  · rw [witnessShiftMatrix_apply_eq hkl]; subst hkl
    have hpw : polyWeight 2 ((succLattice l).1 - l.1) = 4 := by
      have hdiff : (succLattice l).1 - l.1 = realVec1 1 := by simp [succLattice]
      rw [hdiff, polyWeight_def, norm_realVec1]; norm_num
    rw [hpw]; linarith [norm_witnessEntryOp_le_one]
  · rw [witnessShiftMatrix_apply_ne hkl, norm_zero, zero_mul]; norm_num

/-- Bilateral right shift on `intLattice 1` tensored with the non-scalar operator `witnessEntryOp`
on `lp (fun _ : ℕ ↦ ℂ) 2`, as an element of `JaffardAlgebra`. -/
noncomputable def witnessShiftJaffard :
    JaffardAlgebra (isRelativelySeparated_intLattice 1) (lp (fun _ : ℕ ↦ ℂ) 2)
      (by norm_num : ((1 : ℕ) : ℝ) < 2) :=
  ⟨JaffardSpace.ofBound witnessShiftMatrix witnessShiftMatrix_bound⟩

/-- Perturbed bilateral shift `1 + (1 / 4 : ℂ) • witnessShiftJaffard` on `intLattice 1` with
entries in `B(ℓ^2(ℕ; ℂ))`. -/
noncomputable def witnessPerturbedShift :
    JaffardAlgebra (isRelativelySeparated_intLattice 1) (lp (fun _ : ℕ ↦ ℂ) 2)
      (by norm_num : ((1 : ℕ) : ℝ) < 2) :=
  1 + (1 / 4 : ℂ) • witnessShiftJaffard

/-- The witness `witnessPerturbedShift` has a nonzero off-diagonal operator entry. -/
theorem witnessPerturbedShift_offDiag_ne_zero :
    ∃ k l : intLattice 1, k ≠ l ∧ witnessPerturbedShift k l ≠ 0 := by
  have hne : intPoint 1 ≠ intPoint 0 := fun h ↦ by
    have := intPoint_injective h; norm_num at this
  refine ⟨intPoint 1, intPoint 0, hne, ?_⟩
  have hsucc : intPoint 1 = succLattice (intPoint 0) := by rw [succLattice_intPoint]; rfl
  change (1 + (1 / 4 : ℂ) • witnessShiftJaffard) (intPoint 1) (intPoint 0) ≠ 0
  rw [JaffardAlgebra.add_apply, JaffardAlgebra.one_apply_of_ne hne,
    JaffardAlgebra.smul_apply, zero_add]
  have hentry : witnessShiftJaffard (intPoint 1) (intPoint 0) = witnessEntryOp := by
    change JaffardSpace.ofBound witnessShiftMatrix witnessShiftMatrix_bound
      (intPoint 1) (intPoint 0) = witnessEntryOp
    rw [JaffardSpace.ofBound_apply, witnessShiftMatrix_apply_eq hsucc]
  rw [hentry]
  intro h0
  exact witnessEntryOp_ne_zero <| by
    have h4 := congr_arg ((4 : ℂ) • ·) h0
    simpa [smul_smul] using h4

/-- `witnessPerturbedShift` is non-normal (`star S * S ≠ S * star S`), exhibiting genuine
non-commutativity on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem witnessPerturbedShift_not_normal :
    star witnessPerturbedShift * witnessPerturbedShift ≠
      witnessPerturbedShift * star witnessPerturbedShift := by
  let R := witnessShiftJaffard
  have hR_apply : ∀ k l : intLattice 1, R k l = witnessShiftMatrix k l := fun k l ↦ by
    change JaffardSpace.ofBound witnessShiftMatrix witnessShiftMatrix_bound k l = _
    rw [JaffardSpace.ofBound_apply]
  have hR_not_normal : star R * R ≠ R * star R := fun heq ↦ by
    have h00 := congr_arg (fun A : JaffardAlgebra (isRelativelySeparated_intLattice 1)
      (lp (fun _ : ℕ ↦ ℂ) 2) (by norm_num : ((1 : ℕ) : ℝ) < 2) ↦ A (intPoint 0) (intPoint 0))
      heq
    rw [JaffardAlgebra.mul_apply, JaffardAlgebra.mul_apply] at h00
    have hlhs :
        (∑' n : intLattice 1, ((star R) (intPoint 0) n).comp (R n (intPoint 0))) =
          (ContinuousLinearMap.adjoint witnessEntryOp).comp witnessEntryOp := by
      rw [tsum_eq_single (intPoint 1)]
      · have hsucc : intPoint 1 = succLattice (intPoint 0) := by rw [succLattice_intPoint]; rfl
        rw [JaffardAlgebra.star_apply, hR_apply, witnessShiftMatrix_apply_eq hsucc]
      · intro n hn
        have hne : n ≠ succLattice (intPoint 0) := by rwa [succLattice_intPoint]
        rw [hR_apply, witnessShiftMatrix_apply_ne hne, ContinuousLinearMap.comp_zero]
    have hrhs :
        (∑' n : intLattice 1, (R (intPoint 0) n).comp ((star R) n (intPoint 0))) =
          witnessEntryOp.comp (ContinuousLinearMap.adjoint witnessEntryOp) := by
      rw [tsum_eq_single (intPoint (-1))]
      · have hsucc : intPoint 0 = succLattice (intPoint (-1)) := by
          rw [succLattice_intPoint]; rfl
        rw [JaffardAlgebra.star_apply, hR_apply, witnessShiftMatrix_apply_eq hsucc]
      · intro n hn
        have hne : intPoint 0 ≠ succLattice n := fun h ↦ hn <| by
          have h' := (eq_succLattice_iff (intPoint 0) n).mp h
          rw [predLattice_intPoint] at h'; simpa using h'
        rw [hR_apply, witnessShiftMatrix_apply_ne hne, ContinuousLinearMap.zero_comp]
    rw [hlhs, hrhs] at h00
    exact witnessEntryOp_not_normal h00
  intro heq
  have hstarS : star witnessPerturbedShift = 1 + (1 / 4 : ℂ) • star R := by
    change star (1 + (1 / 4 : ℂ) • R) = _
    rw [star_add, star_one, star_smul, show star (1 / 4 : ℂ) = (1 / 4 : ℂ) by norm_num]
  have hL :
      star witnessPerturbedShift * witnessPerturbedShift =
        1 + (1 / 4 : ℂ) • R + (1 / 4 : ℂ) • star R +
          ((1 / 4 : ℂ) * (1 / 4 : ℂ)) • (star R * R) := by
    rw [hstarS]; change (1 + (1 / 4 : ℂ) • star R) * (1 + (1 / 4 : ℂ) • R) = _
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_smul]; abel
  have hR_eq :
      witnessPerturbedShift * star witnessPerturbedShift =
        1 + (1 / 4 : ℂ) • R + (1 / 4 : ℂ) • star R +
          ((1 / 4 : ℂ) * (1 / 4 : ℂ)) • (R * star R) := by
    rw [hstarS]; change (1 + (1 / 4 : ℂ) • R) * (1 + (1 / 4 : ℂ) • star R) = _
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_smul]; abel
  rw [hL, hR_eq] at heq
  have hc2 : (1 / 4 : ℂ) * (1 / 4 : ℂ) ≠ 0 := by norm_num
  exact hR_not_normal <| by
    have := congr_arg (((1 / 4 : ℂ) * (1 / 4 : ℂ))⁻¹ • ·) (add_left_cancel heq)
    simpa [smul_smul, hc2] using this

/-- Operator norm bound `‖toLp2StarAlgHom _ _ witnessShiftJaffard‖ ≤ 1` on `ℓ^2(ℤ; ℓ^2(ℕ))`. -/
theorem norm_toLp2StarAlgHom_witnessShift_le_one :
    ‖toLp2StarAlgHom (H := lp (fun _ : ℕ ↦ ℂ) 2) (isRelativelySeparated_intLattice 1)
      (by norm_num : ((1 : ℕ) : ℝ) < 2) witnessShiftJaffard‖ ≤ 1 := by
  let hX := isRelativelySeparated_intLattice 1
  have hs : ((1 : ℕ) : ℝ) < 2 := by norm_num
  let T := toLp2StarAlgHom (H := lp (fun _ : ℕ ↦ ℂ) 2) hX hs witnessShiftJaffard
  refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun g ↦ ?_
  rw [one_mul]
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hcoord : ∀ k : intLattice 1, T g k = witnessEntryOp (g (predLattice k)) := fun k ↦ by
    dsimp [T, witnessShiftJaffard]
    rw [toLp2StarAlgHom_apply, jaffardToLpCLM_apply_coord]
    simp only [JaffardSpace.ofBound_apply]
    rw [tsum_eq_single (predLattice k)]
    · rw [witnessShiftMatrix_apply_eq (succLattice_predLattice k).symm]
    · intro l hl
      rw [witnessShiftMatrix_apply_ne (fun h ↦ hl ((eq_succLattice_iff k l).mp h)), zero_apply]
  have hpt : ∀ k : intLattice 1, ‖T g k‖ ^ (2 : ℝ) ≤ ‖g (predLattice k)‖ ^ (2 : ℝ) := fun k ↦ by
    have hle : ‖T g k‖ ≤ ‖g (predLattice k)‖ := by
      rw [hcoord k]
      calc
        ‖witnessEntryOp (g (predLattice k))‖
          ≤ ‖witnessEntryOp‖ * ‖g (predLattice k)‖ := witnessEntryOp.le_opNorm _
        _ ≤ 1 * ‖g (predLattice k)‖ :=
            mul_le_mul_of_nonneg_right norm_witnessEntryOp_le_one (norm_nonneg _)
        _ = ‖g (predLattice k)‖ := one_mul _
    exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
  have hsum_g : Summable fun l : intLattice 1 ↦ ‖g l‖ ^ (2 : ℝ) := by
    simpa only [hp2_eq] using (lp.memℓp g).summable hp2
  have hsum_Tg : Summable fun k : intLattice 1 ↦ ‖T g k‖ ^ (2 : ℝ) := by
    simpa only [hp2_eq] using (lp.memℓp (T g)).summable hp2
  have htsum_le :
      (∑' k : intLattice 1, ‖T g k‖ ^ (2 : ℝ)) ≤ ∑' l : intLattice 1, ‖g l‖ ^ (2 : ℝ) := by
    calc
      (∑' k : intLattice 1, ‖T g k‖ ^ (2 : ℝ))
        ≤ ∑' k : intLattice 1, ‖g (predLattice k)‖ ^ (2 : ℝ) :=
          hsum_Tg.tsum_le_tsum hpt ((predLatticeEquiv.summable_iff).mpr hsum_g)
      _ = ∑' l : intLattice 1, ‖g l‖ ^ (2 : ℝ) :=
          predLatticeEquiv.tsum_eq (fun l : intLattice 1 ↦ ‖g l‖ ^ (2 : ℝ))
  rw [lp.norm_eq_tsum_rpow hp2 (T g), lp.norm_eq_tsum_rpow hp2 g, hp2_eq]
  exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le (by norm_num)

/-- The operator realization `toLp2StarAlgHom _ _ witnessPerturbedShift` is invertible in
`B(ℓ^2(ℤ; ℓ^2(ℕ)))` by Neumann-series perturbation (`‖(1 / 4 : ℂ) • T‖ ≤ 1 / 4 < 1`). -/
theorem isUnit_toLp2StarAlgHom_witnessPerturbedShift :
    IsUnit (toLp2StarAlgHom (H := lp (fun _ : ℕ ↦ ℂ) 2)
      (isRelativelySeparated_intLattice 1) (by norm_num : ((1 : ℕ) : ℝ) < 2)
      witnessPerturbedShift) := by
  let Rop := toLp2StarAlgHom (H := lp (fun _ : ℕ ↦ ℂ) 2)
    (isRelativelySeparated_intLattice 1) (by norm_num : ((1 : ℕ) : ℝ) < 2) witnessShiftJaffard
  have hnorm_lt : ‖(-((1 / 4 : ℂ) • Rop))‖ < 1 := by
    rw [norm_neg, norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    linarith [norm_toLp2StarAlgHom_witnessShift_le_one]
  simpa [witnessPerturbedShift, map_add, map_one, map_smul, Rop, sub_neg_eq_add] using
    IsUnit.one_sub_of_norm_lt_one hnorm_lt

/-- By inverse-closedness of `toLp2StarAlgHom`, `witnessPerturbedShift` is invertible inside
`JaffardAlgebra`. -/
theorem isUnit_witnessPerturbedShift : IsUnit witnessPerturbedShift :=
  isInverseClosedHom_iff.mp
    (isInverseClosedHom_toLp2StarAlgHom
      (H := lp (fun _ : ℕ ↦ ℂ) 2) (isRelativelySeparated_intLattice 1)
      (by norm_num : ((1 : ℕ) : ℝ) < 2))
    witnessPerturbedShift isUnit_toLp2StarAlgHom_witnessPerturbedShift

/-- By the **Wiener Pair Property**, the operator inverse of
`toLp2StarAlgHom _ _ witnessPerturbedShift` in `B(ℓ^2(ℤ; ℓ^2(ℕ)))` satisfies `MemJaffard 2`. -/
theorem memJaffard_lpMatrixEntry_inv_witnessPerturbedShift :
    MemJaffard 2
      (lpMatrixEntry (↑isUnit_toLp2StarAlgHom_witnessPerturbedShift.unit⁻¹ :
        lp (fun _ : intLattice 1 ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2 →L[ℂ]
          lp (fun _ : intLattice 1 ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2)) := by
  have hmem :
      MemJaffard 2
        (lpMatrixEntry (toLp2StarAlgHom (H := lp (fun _ : ℕ ↦ ℂ) 2)
          (isRelativelySeparated_intLattice 1) (by norm_num : ((1 : ℕ) : ℝ) < 2)
          witnessPerturbedShift)) := by
    have hEq :
        lpMatrixEntry (toLp2StarAlgHom (H := lp (fun _ : ℕ ↦ ℂ) 2)
          (isRelativelySeparated_intLattice 1) (by norm_num : ((1 : ℕ) : ℝ) < 2)
          witnessPerturbedShift) =
          fun k l ↦ witnessPerturbedShift.toJaffardSpace k l := by
      funext k l
      rw [toLp2StarAlgHom_apply]
      exact lpMatrixEntry_jaffardToLpCLM (isRelativelySeparated_intLattice 1)
        (by norm_num : ((1 : ℕ) : ℝ) < 2) 2 witnessPerturbedShift.toJaffardSpace k l
    rw [hEq]
    exact witnessPerturbedShift.toJaffardSpace.memJaffard
  exact memJaffard_lpMatrixEntry_inv_of_isUnit
    (isRelativelySeparated_intLattice 1) (by norm_num : ((1 : ℕ) : ℝ) < 2) hmem
    isUnit_toLp2StarAlgHom_witnessPerturbedShift

end Witness

end Papers.arxiv_2501_09603
