module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.SimpleEigenvalue
public import Papers.arxiv_2507_20918.FourierModes

import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Linearized Flame-Front Operator, Spectral Analysis, and Fredholm Index Zero

Formalizes the parameterized linearized coordinate-free flame-front operator
`flameLinearOp c₁ c₃ : (H3Odd × ℝ) →L[ℝ] L2Even` given by $(v, \gamma) \mapsto c_1 v_\sigma +
c_3 v_{\sigma\sigma\sigma} - \gamma$, its Fourier diagonalization on sine and cosine modes,
one-dimensional kernel and codimension-one closed range at critical resonance $c_1 = c_3 k_0^2$
($k_0 \ge 1$, $c_3 \ne 0$), Fredholm index-zero property, and canonical closed topological
complement `flameDomCompl k₀` in Section 3 (`\label{existenceSection}`,
`\label{firstExistenceTheorem}`, `\label{secondExistenceTheorem}`) of Sultan Aitzhan, Benjamin F.
Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Linearized operator and Fourier mode action**:
  - `flameLinearOp`, `flameLinearOp_def`, `flameLinearOp_apply`, `flameLinearOp_sinMode`,
    `cosCoeffEven_zero_flameLinearOp`, `cosCoeffEven_succ_flameLinearOp`.
- **Kernel, closed codimension-one range, and Fredholm index zero**:
  - `ker_flameLinearOp_eq_span`, `range_flameLinearOp_eq_ker`, `range_flameLinearOp_codim_one`,
    `isFredholm_flameLinearOp`, `index_flameLinearOp`.
- **Dual projection and closed domain complement**:
  - `sinModeDual`, `sinModeDual_apply`, `flameDomCompl`, `mem_flameDomCompl_iff`,
    `isClosed_flameDomCompl`, `isCompl_span_sinMode_flameDomCompl`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 3 (`\label{existenceSection}`), proofs of `\label{firstExistenceTheorem}` and
    `\label{secondExistenceTheorem}` (lines 324–395, 455–468): linearization $L(\alpha)$,
    one-dimensional kernel spanned by $(\sin(k_0 \sigma), 0)$, range characterized by vanishing
    $k_0$-th cosine coefficient via weighted $H^3_{\mathrm{odd}}$ inversion, Fredholm index $0$,
    and complementary domain subspace.
-/

public section

noncomputable section

open Bifurcation Set Topology
open scoped Real

namespace Papers.arxiv_2507_20918

/-! ### 1. Linearized Flame-Front Operator and Fourier Action -/

/-- The linearized coordinate-free flame-front operator
`(v, γ) ↦ c₁ v_σ + c₃ v_{σσσ} - γ` mapping `H^3_odd × ℝ →L[ℝ] L^2_even`. -/
def flameLinearOp (c₁ c₃ : ℝ) : (H3Odd × ℝ) →L[ℝ] L2Even :=
  (c₁ • derivH3OddToL2 + c₃ • deriv3H3Odd).comp (ContinuousLinearMap.fst ℝ H3Odd ℝ) -
    constL2Even.comp (ContinuousLinearMap.snd ℝ H3Odd ℝ)

/-- Definitional unfolding of `flameLinearOp`. -/
theorem flameLinearOp_def (c₁ c₃ : ℝ) :
    flameLinearOp c₁ c₃ =
      (c₁ • derivH3OddToL2 + c₃ • deriv3H3Odd).comp (ContinuousLinearMap.fst ℝ H3Odd ℝ) -
        constL2Even.comp (ContinuousLinearMap.snd ℝ H3Odd ℝ) :=
  (rfl)

/-- Pointwise evaluation of `flameLinearOp c₁ c₃` at `(v, γ)`. -/
@[simp, grind =]
theorem flameLinearOp_apply (c₁ c₃ : ℝ) (v : H3Odd) (γ : ℝ) :
    flameLinearOp c₁ c₃ (v, γ) =
      c₁ • derivH3OddToL2 v + c₃ • deriv3H3Odd v - constL2Even γ :=
  (rfl)

/-- Action of `flameLinearOp c₁ c₃` on the `k`-th sine mode `(sinMode k, 0)`. -/
theorem flameLinearOp_sinMode (c₁ c₃ : ℝ) (k : ℕ) :
    flameLinearOp c₁ c₃ (sinMode k, 0) =
      ((k : ℝ) * (c₁ - c₃ * (k : ℝ) ^ 2)) • cosMode k := by
  rw [flameLinearOp_apply, map_zero, sub_zero, derivH3OddToL2_sinMode, deriv3H3Odd_sinMode,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- Zeroth Fourier cosine coefficient of `flameLinearOp c₁ c₃ (v, γ)` equals `-γ`. -/
theorem cosCoeffEven_zero_flameLinearOp (c₁ c₃ : ℝ) (v : H3Odd) (γ : ℝ) :
    cosCoeffEven 0 (flameLinearOp c₁ c₃ (v, γ)) = -γ := by
  rw [flameLinearOp_apply, map_sub, map_add, map_smul, map_smul, cosCoeffEven_derivH3OddToL2,
    cosCoeffEven_deriv3H3Odd, cosCoeffEven_constL2Even]
  simp

/-- `k`-th Fourier cosine coefficient (`k ≥ 1`) of `flameLinearOp c₁ c₃ (v, γ)`. -/
theorem cosCoeffEven_succ_flameLinearOp (c₁ c₃ : ℝ) (v : H3Odd) (γ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    cosCoeffEven k (flameLinearOp c₁ c₃ (v, γ)) =
      (k : ℝ) * (c₁ - c₃ * (k : ℝ) ^ 2) * sinCoeffOdd k v := by
  have hk0 : k ≠ 0 := by omega
  rw [flameLinearOp_apply, map_sub, map_add, map_smul, map_smul, cosCoeffEven_derivH3OddToL2,
    cosCoeffEven_deriv3H3Odd]
  simp only [cosCoeffEven_constL2Even, hk0, ↓reduceIte, sub_zero, smul_eq_mul]
  ring

/-! ### 2. Kernel, Closed Codimension-One Range, and Fredholm Index Zero -/

private lemma exists_pos_cubic_lower_bound_linear {c₁ c₃ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc₃ : c₃ ≠ 0) (hroot : c₁ = c₃ * (k₀ : ℝ) ^ 2) :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → j ≠ k₀ →
      c * (1 + (j : ℝ)) ^ 3 ≤ |(j : ℝ) * (c₁ - c₃ * (j : ℝ) ^ 2)| := by
  let A : ℝ := |c₃|
  have hA : 0 < A := abs_pos.mpr hc₃
  let c₁' : ℝ := 3 / 32
  let c₂' : ℝ := 1 / (1 + 2 * (k₀ : ℝ)) ^ 3
  have hc₂' : 0 < c₂' := by positivity
  let c : ℝ := A * min c₁' c₂'
  refine ⟨c, mul_pos hA (lt_min (by norm_num) hc₂'), fun j hj hne ↦ ?_⟩
  have h_eq : |(j : ℝ) * (c₁ - c₃ * (j : ℝ) ^ 2)| =
      A * (j : ℝ) * |(j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by
    rw [hroot, show (j : ℝ) * (c₃ * (k₀ : ℝ) ^ 2 - c₃ * (j : ℝ) ^ 2) =
      c₃ * (j : ℝ) * (-((j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2)) by ring]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [h_eq]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  rcases le_or_gt (2 * k₀) j with hlarge | hsmall
  · have h2k : 2 * (k₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlarge
    have hsq_diff : (3 / 4 : ℝ) * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2 := by nlinarith
    have hsq_nonneg : 0 ≤ (j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2 := by nlinarith
    have h1j : (1 + (j : ℝ)) ^ 3 ≤ 8 * (j : ℝ) ^ 3 := by
      have hle : 1 + (j : ℝ) ≤ 2 * (j : ℝ) := by linarith
      calc (1 + (j : ℝ)) ^ 3 ≤ (2 * (j : ℝ)) ^ 3 := by gcongr
        _ = 8 * (j : ℝ) ^ 3 := by ring
    have hc_le : c ≤ A * c₁' := mul_le_mul_of_nonneg_left (min_le_left c₁' c₂') hA.le
    calc c * (1 + (j : ℝ)) ^ 3 ≤ A * c₁' * (1 + (j : ℝ)) ^ 3 := by gcongr
      _ ≤ A * c₁' * (8 * (j : ℝ) ^ 3) := by gcongr
      _ = A * (j : ℝ) * ((3 / 4 : ℝ) * (j : ℝ) ^ 2) := by simp only [c₁']; ring
      _ ≤ A * (j : ℝ) * ((j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2) := by gcongr
      _ = A * (j : ℝ) * |(j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by rw [abs_of_nonneg hsq_nonneg]
  · have hjsq_ne : j ^ 2 ≠ k₀ ^ 2 := by
      intro hsq
      exact hne (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
    have hdiff_int_ne : (j : ℤ) ^ 2 - (k₀ : ℤ) ^ 2 ≠ 0 := by
      intro h0
      exact hjsq_ne (by exact_mod_cast sub_eq_zero.mp h0)
    have hdiff_int_ge : (1 : ℤ) ≤ |(j : ℤ) ^ 2 - (k₀ : ℤ) ^ 2| :=
      Int.one_le_abs hdiff_int_ne
    have hdiff_real_ge : (1 : ℝ) ≤ |(j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by
      exact_mod_cast hdiff_int_ge
    have hj_le_2k : (j : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast hsmall.le
    have hcub : (1 + (j : ℝ)) ^ 3 ≤ (1 + 2 * (k₀ : ℝ)) ^ 3 := by gcongr
    have hc2_bound : c₂' * (1 + (j : ℝ)) ^ 3 ≤ 1 := by
      rw [show c₂' * (1 + (j : ℝ)) ^ 3 = (1 + (j : ℝ)) ^ 3 / (1 + 2 * (k₀ : ℝ)) ^ 3 by
        simp only [c₂']; ring]
      exact (div_le_one (by positivity)).mpr hcub
    have hc_le : c ≤ A * c₂' := mul_le_mul_of_nonneg_left (min_le_right c₁' c₂') hA.le
    calc c * (1 + (j : ℝ)) ^ 3 ≤ A * c₂' * (1 + (j : ℝ)) ^ 3 := by gcongr
      _ = A * (c₂' * (1 + (j : ℝ)) ^ 3) := by ring
      _ ≤ A * 1 := by gcongr
      _ = A * 1 * 1 := by ring
      _ ≤ A * (j : ℝ) * |(j : ℝ) ^ 2 - (k₀ : ℝ) ^ 2| := by gcongr

/-- When `c₃ ≠ 0` and `c₁ = c₃ * k₀^2` (`k₀ ≥ 1`), the kernel of `flameLinearOp c₁ c₃` is the
one-dimensional line spanned by `(sinMode k₀, 0)`. -/
theorem ker_flameLinearOp_eq_span {c₁ c₃ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc₃ : c₃ ≠ 0) (hroot : c₁ = c₃ * (k₀ : ℝ) ^ 2) :
    (flameLinearOp c₁ c₃).ker = Submodule.span ℝ {(sinMode k₀, (0 : ℝ))} := by
  ext ⟨v, γ⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  constructor
  · intro hL
    have h0 := congrArg (cosCoeffEven 0) hL
    rw [cosCoeffEven_zero_flameLinearOp, map_zero] at h0
    have hγ : γ = 0 := by linarith
    subst hγ
    refine ⟨sinCoeffOdd k₀ v, ?_⟩
    rw [Prod.smul_mk, smul_zero]
    congr 1
    refine (sub_eq_zero.mp (eq_zero_of_forall_sinCoeffOdd_eq_zero fun j ↦ ?_)).symm
    rw [map_sub, map_smul, smul_eq_mul, sinCoeffOdd_sinMode j hk₀]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [show (0 : ℕ) ≠ k₀ by omega]
    · by_cases hjk : j = k₀
      · subst hjk; simp
      · have hLj := congrArg (cosCoeffEven j) hL
        rw [cosCoeffEven_succ_flameLinearOp c₁ c₃ v 0 hj, map_zero, hroot] at hLj
        have hmult : (j : ℝ) * (c₃ * (k₀ : ℝ) ^ 2 - c₃ * (j : ℝ) ^ 2) ≠ 0 := by
          have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
          have hsub : (k₀ : ℝ) - j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hjk))
          have hadd : (k₀ : ℝ) + j ≠ 0 := by positivity
          rw [show c₃ * (k₀ : ℝ) ^ 2 - c₃ * (j : ℝ) ^ 2 = c₃ * ((k₀ : ℝ) - j) * ((k₀ : ℝ) + j) by
            ring]
          exact mul_ne_zero hj0 (mul_ne_zero (mul_ne_zero hc₃ hsub) hadd)
        have hvj : sinCoeffOdd j v = 0 := (mul_eq_zero.mp hLj).resolve_left hmult
        simp [hjk, hvj]
  · rintro ⟨a, ha⟩
    have hv : a • sinMode k₀ = v := congrArg Prod.fst ha
    have hγ : (0 : ℝ) = γ := by simpa using congrArg Prod.snd ha
    rw [← hv, ← hγ, show (a • sinMode k₀, (0 : ℝ)) = a • (sinMode k₀, (0 : ℝ)) by simp,
      map_smul, flameLinearOp_sinMode, hroot]
    simp

/-- When `c₃ ≠ 0` and `c₁ = c₃ * k₀^2` (`k₀ ≥ 1`), the range of `flameLinearOp c₁ c₃` equals the
kernel of `cosCoeffEven k₀ : L^2_even →L[ℝ] ℝ`. -/
theorem range_flameLinearOp_eq_ker {c₁ c₃ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc₃ : c₃ ≠ 0) (hroot : c₁ = c₃ * (k₀ : ℝ) ^ 2) :
    (flameLinearOp c₁ c₃).range = LinearMap.ker (cosCoeffEven k₀ : L2Even →ₗ[ℝ] ℝ) := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨⟨v, γ⟩, rfl⟩
    change cosCoeffEven k₀ (flameLinearOp c₁ c₃ (v, γ)) = 0
    rw [cosCoeffEven_succ_flameLinearOp c₁ c₃ v γ hk₀, hroot]
    ring
  · intro hw
    obtain ⟨c, hc_pos, hbound⟩ := exists_pos_cubic_lower_bound_linear hk₀ hc₃ hroot
    let b : ℕ → ℝ := fun j ↦
      if j = 0 ∨ j = k₀ then 0 else cosCoeffEven j w / ((j : ℝ) * (c₁ - c₃ * (j : ℝ) ^ 2))
    have hcoeff_sum : Summable fun j : ℕ ↦ ‖w.1.coeff j‖ ^ 2 := by
      have hs := (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff w.1).summable
      have hs' : Summable fun n : ℤ ↦ ‖w.1.coeff n‖ ^ 2 := by
        simpa only [TauCeti.CircleSobolev.weight_zero_left, one_mul] using hs
      exact hs'.comp_injective Nat.cast_injective
    have hb_le : ∀ j : ℕ,
        ((1 + (j : ℝ)) ^ 3 * |b j|) ^ 2 ≤ (2 / c) ^ 2 * ‖w.1.coeff j‖ ^ 2 := by
      intro j
      by_cases hj : j = 0 ∨ j = k₀
      · simp only [b, hj, ↓reduceIte, abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        positivity
      · have hj1 : 1 ≤ j := by omega
        have hjk : j ≠ k₀ := fun h ↦ hj (Or.inr h)
        have hden := hbound j hj1 hjk
        have hc1_pos : 0 < c * (1 + (j : ℝ)) ^ 3 := by positivity
        have hden_pos : 0 < |(j : ℝ) * (c₁ - c₃ * (j : ℝ) ^ 2)| := lt_of_lt_of_le hc1_pos hden
        have hcos_le : |cosCoeffEven j w| ≤ 2 * ‖w.1.coeff j‖ := by
          rw [cosCoeffEven_of_ne_zero (by omega), abs_mul, abs_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
        have hb_bound : (1 + (j : ℝ)) ^ 3 * |b j| ≤ (2 / c) * ‖w.1.coeff j‖ := by
          simp only [b, hj, ↓reduceIte, abs_div]
          rw [← mul_div_assoc, div_le_iff₀ hden_pos]
          calc (1 + (j : ℝ)) ^ 3 * |cosCoeffEven j w|
              ≤ (1 + (j : ℝ)) ^ 3 * (2 * ‖w.1.coeff j‖) := by gcongr
            _ = (2 / c) * ‖w.1.coeff j‖ * (c * (1 + (j : ℝ)) ^ 3) := by field_simp
            _ ≤ (2 / c) * ‖w.1.coeff j‖ * |(j : ℝ) * (c₁ - c₃ * (j : ℝ) ^ 2)| := by gcongr
        calc ((1 + (j : ℝ)) ^ 3 * |b j|) ^ 2
            ≤ ((2 / c) * ‖w.1.coeff j‖) ^ 2 := pow_le_pow_left₀ (by positivity) hb_bound 2
          _ = (2 / c) ^ 2 * ‖w.1.coeff j‖ ^ 2 := by ring
    have hb_sum : Summable fun j : ℕ ↦ ((1 + (j : ℝ)) ^ 3 * |b j|) ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hb_le (hcoeff_sum.mul_left _)
    obtain ⟨v, hv⟩ := exists_h3Odd_of_weighted_coeffs hb_sum
    refine ⟨(v, -cosCoeffEven 0 w),
      sub_eq_zero.mp (eq_zero_of_forall_cosCoeffEven_eq_zero fun j ↦ ?_)⟩
    change cosCoeffEven j (flameLinearOp c₁ c₃ (v, -cosCoeffEven 0 w) - w) = 0
    rw [map_sub]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [cosCoeffEven_zero_flameLinearOp, neg_neg, sub_self]
    · rw [cosCoeffEven_succ_flameLinearOp c₁ c₃ v (-cosCoeffEven 0 w) hj, hv j hj]
      by_cases hjk : j = k₀
      · subst hjk
        simp only [b, or_true, ↓reduceIte, mul_zero, hw, sub_self]
      · have hj0 : j ≠ 0 := by omega
        have hden_ne : (j : ℝ) * (c₁ - c₃ * (j : ℝ) ^ 2) ≠ 0 := by
          have hpos : 0 < c * (1 + (j : ℝ)) ^ 3 := by positivity
          exact abs_pos.mp (lt_of_lt_of_le hpos (hbound j hj hjk))
        simp only [b, hj0, hjk, or_self, ↓reduceIte]
        rw [mul_div_cancel₀ _ hden_ne, sub_self]

/-- Closed range, codimension-one quotient, and cokernel witness `cosMode k₀` for
`flameLinearOp c₁ c₃`. -/
theorem range_flameLinearOp_codim_one {c₁ c₃ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc₃ : c₃ ≠ 0) (hroot : c₁ = c₃ * (k₀ : ℝ) ^ 2) :
    IsClosed ((flameLinearOp c₁ c₃).range : Set L2Even) ∧
      Module.rank ℝ (L2Even ⧸ (flameLinearOp c₁ c₃).range) = 1 ∧
      cosMode k₀ ∉ (flameLinearOp c₁ c₃).range := by
  refine (isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
    (flameLinearOp c₁ c₃) (cosMode k₀)).mpr ?_
  refine ⟨cosCoeffEven k₀, ⟨(range_flameLinearOp_eq_ker hk₀ hc₃ hroot).symm, by simp⟩,
    fun ℓ ⟨hker, hval⟩ ↦ ?_⟩
  ext w
  have hdiff : w - cosCoeffEven k₀ w • cosMode k₀ ∈ (flameLinearOp c₁ c₃).range := by
    rw [range_flameLinearOp_eq_ker hk₀ hc₃ hroot]
    change cosCoeffEven k₀ (w - cosCoeffEven k₀ w • cosMode k₀) = 0
    simp [map_sub, map_smul]
  have hℓ0 : ℓ (w - cosCoeffEven k₀ w • cosMode k₀) = 0 := by
    change w - cosCoeffEven k₀ w • cosMode k₀ ∈ LinearMap.ker (ℓ : L2Even →ₗ[ℝ] ℝ)
    rwa [hker]
  rw [map_sub, map_smul, hval, smul_eq_mul, mul_one, sub_eq_zero] at hℓ0
  exact hℓ0

/-- When `c₃ ≠ 0` and `c₁ = c₃ * k₀^2` (`k₀ ≥ 1`), `flameLinearOp c₁ c₃` is Fredholm. -/
theorem isFredholm_flameLinearOp {c₁ c₃ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc₃ : c₃ ≠ 0) (hroot : c₁ = c₃ * (k₀ : ℝ) ^ 2) :
    (flameLinearOp c₁ c₃).IsFredholm := by
  have hker_rk : Module.rank ℝ (flameLinearOp c₁ c₃).ker = 1 := by
    rw [ker_flameLinearOp_eq_span hk₀ hc₃ hroot]
    refine rank_eq_one ⟨(sinMode k₀, (0 : ℝ)), Submodule.mem_span_singleton_self _⟩
      (by simp [sinMode_ne_zero hk₀]) fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a, Subtype.ext ha⟩
  have hcoker_rk := (range_flameLinearOp_codim_one hk₀ hc₃ hroot).2.1
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
    (FiniteDimensional.of_rank_eq_one hker_rk)
    (FiniteDimensional.of_rank_eq_one hcoker_rk)

/-- When `c₃ ≠ 0` and `c₁ = c₃ * k₀^2` (`k₀ ≥ 1`), `flameLinearOp c₁ c₃` has Fredholm index `0`. -/
theorem index_flameLinearOp {c₁ c₃ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc₃ : c₃ ≠ 0) (hroot : c₁ = c₃ * (k₀ : ℝ) ^ 2) :
    (flameLinearOp c₁ c₃).index = 0 := by
  have hker_rk : Module.rank ℝ (flameLinearOp c₁ c₃).ker = 1 := by
    rw [ker_flameLinearOp_eq_span hk₀ hc₃ hroot]
    refine rank_eq_one ⟨(sinMode k₀, (0 : ℝ)), Submodule.mem_span_singleton_self _⟩
      (by simp [sinMode_ne_zero hk₀]) fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a, Subtype.ext ha⟩
  have hcoker_rk := (range_flameLinearOp_codim_one hk₀ hc₃ hroot).2.1
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    Module.finrank_eq_of_rank_eq (n := 1) (by simpa using hker_rk),
    Module.finrank_eq_of_rank_eq (n := 1) (by simpa using hcoker_rk), sub_self]

/-! ### 3. Dual Projection and Closed Domain Complement -/

/-- Continuous linear functional projecting `(v, γ) ∈ H^3_odd × ℝ` onto its `k₀`-th sine
coefficient `sinCoeffOdd k₀ v`. -/
def sinModeDual (k₀ : ℕ) : (H3Odd × ℝ) →L[ℝ] ℝ :=
  (sinCoeffOdd k₀).comp (ContinuousLinearMap.fst ℝ H3Odd ℝ)

/-- Definitional unfolding of `sinModeDual`. -/
theorem sinModeDual_def (k₀ : ℕ) :
    sinModeDual k₀ = (sinCoeffOdd k₀).comp (ContinuousLinearMap.fst ℝ H3Odd ℝ) :=
  (rfl)

/-- Evaluation of `sinModeDual k₀` at `(v, γ)`. -/
@[simp, grind =]
theorem sinModeDual_apply (k₀ : ℕ) (v : H3Odd) (γ : ℝ) :
    sinModeDual k₀ (v, γ) = sinCoeffOdd k₀ v :=
  (rfl)

/-- Canonical closed complement `{ (v, γ) ∈ H^3_odd × ℝ | sinCoeffOdd k₀ v = 0 }` to
`span ℝ {(sinMode k₀, 0)}`. -/
def flameDomCompl (k₀ : ℕ) : Submodule ℝ (H3Odd × ℝ) :=
  LinearMap.ker (sinModeDual k₀ : (H3Odd × ℝ) →ₗ[ℝ] ℝ)

/-- Definitional unfolding of `flameDomCompl`. -/
theorem flameDomCompl_def (k₀ : ℕ) :
    flameDomCompl k₀ = LinearMap.ker (sinModeDual k₀ : (H3Odd × ℝ) →ₗ[ℝ] ℝ) :=
  (rfl)

/-- Membership characterization for `flameDomCompl k₀`. -/
@[simp, grind =]
theorem mem_flameDomCompl_iff {k₀ : ℕ} {u : H3Odd × ℝ} :
    u ∈ flameDomCompl k₀ ↔ sinCoeffOdd k₀ u.1 = 0 :=
  (Iff.rfl)

/-- `flameDomCompl k₀` is a closed subspace of `H^3_odd × ℝ`. -/
theorem isClosed_flameDomCompl (k₀ : ℕ) :
    IsClosed (flameDomCompl k₀ : Set (H3Odd × ℝ)) :=
  ContinuousLinearMap.isClosed_ker (sinModeDual k₀)

/-- `flameDomCompl k₀` is complementary to `span ℝ {(sinMode k₀, 0)}` for `k₀ ≥ 1`. -/
theorem isCompl_span_sinMode_flameDomCompl {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsCompl (Submodule.span ℝ {(sinMode k₀, (0 : ℝ))}) (flameDomCompl k₀) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro ⟨v, γ⟩ ⟨hsp, hker⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsp
    have hc0 : c = 0 := by
      have h1 : sinModeDual k₀ (c • (sinMode k₀, (0 : ℝ))) = sinModeDual k₀ (v, γ) :=
        congrArg (sinModeDual k₀) hc
      simp only [map_smul, sinModeDual_apply, sinCoeffOdd_sinMode k₀ hk₀, smul_eq_mul, ↓reduceIte,
        mul_one, show sinCoeffOdd k₀ v = 0 from hker] at h1
      exact h1
    subst hc0
    rw [zero_smul] at hc
    exact hc.symm
  · rw [eq_top_iff]
    rintro ⟨v, γ⟩ _
    rw [Submodule.mem_sup]
    refine ⟨sinCoeffOdd k₀ v • (sinMode k₀, (0 : ℝ)),
      Submodule.mem_span_singleton.mpr ⟨sinCoeffOdd k₀ v, rfl⟩,
      (v - sinCoeffOdd k₀ v • sinMode k₀, γ), ?_, ?_⟩
    · simp [map_sub, map_smul, sinCoeffOdd_sinMode k₀ hk₀]
    · ext <;> simp

end Papers.arxiv_2507_20918
