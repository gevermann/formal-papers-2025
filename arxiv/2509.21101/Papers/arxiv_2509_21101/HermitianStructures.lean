
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21101.EqualAndSymmetric

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hermitian, Skew-Hermitian, $*$-Even, and $*$-Odd Structured Condition Numbers

This module formalizes Section 3.2 of Kalita, Prajapati, and Sharma (*On structured condition
number of rational matrix functions*, `arXiv:2509.21101`):

1. **Theorem 3.5** (`\label{thm:herm}`): for a Hermitian RMF $G$ of degree $d \ge 1$ and a
   normalized eigentriplet $(\lambda, x, y)$ satisfying Assumption `(2.1)`,
   - $\kappa^{\mathrm{Herm}}(\lambda, G) = \kappa(\lambda, G) \iff
       x^* y = 0 \lor \lambda \in \mathbb{R}$
     for $\lambda \neq 0$ (`scond_herm_eq_ucond_iff`),
   - $\kappa^{\mathrm{Herm}}(0, G) = \kappa(0, G) \iff
       x^* y = 0 \lor \forall j,\, w_j(0) \in \mathbb{R}$
     (`scond_herm_zero_eq_ucond_iff`),
   - $\frac{1}{2}\kappa(\lambda, G) \le \kappa^{\mathrm{Herm}}(\lambda, G)$
     (`half_ucond_le_scond_herm`).
2. **Theorem 3.6** (`\label{thm:herm1}`): reduction of skew-Hermitian, $*$-even, and $*$-odd
   structured condition numbers to the Hermitian case via $i G(z)$, $G(iz)$, and $i G(iz)$
   (`scond_sherm_eq`, `scond_starEven_eq`, `scond_starOdd_eq`).
3. **Corollary 3.7**: equality characterizations for $\lambda \neq 0$ and $\lambda = 0$ and
   the $\frac{1}{2}\kappa(\lambda, G) \le \kappa^{\mathbb{S}}(\lambda, G)$ lower bound for
   $\mathbb{S} \in \{\mathrm{SHerm}(n)^{d+m+1}, \mathbb{S}_e, \mathbb{S}_o\}$.

## Source correspondence

- Theorem 3.5 (`\label{thm:herm}`): `scond_herm_eq_ucond_iff`, `scond_herm_zero_eq_ucond_iff`,
  `half_ucond_le_scond_herm`.
- Theorem 3.6 (`\label{thm:herm1}`): `scond_sherm_eq`, `scond_starEven_eq`, `scond_starOdd_eq`.
- Corollary 3.7: `scond_sherm_eq_ucond_iff`, `scond_sherm_zero_eq_ucond_iff`,
  `scond_starEven_eq_ucond_iff`, `scond_starEven_zero_eq_ucond_iff`,
  `scond_starOdd_eq_ucond_iff`, `scond_starOdd_zero_eq_ucond_iff`,
  `half_ucond_le_scond_sherm`, `half_ucond_le_scond_starEven`, `half_ucond_le_scond_starOdd`.
-/

@[expose] public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Complex

section ComplexPhaseHelpers

/-- For $v \neq 0$, $\mathrm{Im}(u \cdot \mathrm{csign}(v)) = 0$ if and only if $u = r v$ for
some real scalar $r \in \mathbb{R}$. -/
theorem csign_mul_im_eq_zero_iff {u v : ℂ} (hv : v ≠ 0) :
    (u * csign v).im = 0 ↔ ∃ r : ℝ, u = (r : ℂ) * v := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [csign_of_ne_zero hv, mul_div_assoc', Complex.div_ofReal_im, div_eq_zero_iff]
  simp only [hv_norm, or_false]
  constructor
  · intro him
    have hprod_real : u * star v = ((u * star v).re : ℂ) :=
      Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
    refine ⟨(u * star v).re / ‖v‖ ^ 2, ?_⟩
    have hv_sq : star v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, RCLike.conj_mul]
      norm_cast
    have hv_sq_ne : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hv_norm)
    apply mul_right_cancel₀ hv_sq_ne
    calc u * ((‖v‖ ^ 2 : ℝ) : ℂ)
        = (u * star v) * v := by rw [← hv_sq]; ring
      _ = ((u * star v).re : ℂ) * v := congrArg (· * v) hprod_real
      _ = (((u * star v).re / ‖v‖ ^ 2 : ℝ) : ℂ) * v * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_div]
          field_simp [hv_sq_ne]
  · rintro ⟨r, rfl⟩
    have hv_sq : v * star v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, RCLike.conj_mul]
      norm_cast
    calc ((r : ℂ) * v * star v).im
        = (((r * ‖v‖ ^ 2 : ℝ) : ℂ)).im := by
          rw [mul_assoc, hv_sq, ← Complex.ofReal_mul]
      _ = 0 := Complex.ofReal_im _

end ComplexPhaseHelpers

/-! ### Theorem 3.5 (`\label{thm:herm}`): Hermitian Rational Matrix Functions -/

section Theorem35

variable {d m n : ℕ}

/-- **Theorem 3.5** (`\label{thm:herm}`, $\lambda \neq 0$): For a Hermitian RMF $G$ of degree
$d \ge 1$ and a normalized eigentriplet $(\lambda, x, y)$ with $\lambda \neq 0$ satisfying
Assumption `(2.1)`, $\kappa^{\mathrm{Herm}}(\lambda, G) = \kappa(\lambda, G)$ if and only if
$x^* y = 0$ or $\lambda \in \mathbb{R}$. -/
theorem scond_herm_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (hHerm : G.IsHermitianRMF) (hd : 1 ≤ d) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (hermSet d m n) G lam x y = ucond G lam x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ lam.im = 0 := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hx1
  rw [scond_eq_ucond_iff hermSet_isRealSubspace G hlam hassump htrip]
  constructor
  · rintro ⟨ω, dG, hω, hdGHerm, hdGball, hpoly, hrat⟩
    by_cases hxy : ⟪x, y⟫_ℂ = 0
    · exact Or.inl hxy
    · right
      have him_k : ∀ k : Fin (d + 1), (ω * csign (lam ^ k.1) * ⟪x, y⟫_ℂ).im = 0 := by
        intro k
        have hk := (exists_hermitian_mulVec_eq_iff hx_ne
          ((ω * csign (lam ^ k.1)) • y)).mp ⟨dG.dPoly k, hdGHerm.1 k, hpoly k⟩
        rw [inner_smul_right] at hk
        simpa [mul_assoc] using hk
      have h0 : (ω * ⟪x, y⟫_ℂ).im = 0 := by
        have h0' := him_k ⟨0, Nat.zero_lt_succ d⟩
        simpa using h0'
      have h1 : ((ω * ⟪x, y⟫_ℂ) * csign lam).im = 0 := by
        have h1' : (ω * csign lam * ⟪x, y⟫_ℂ).im = 0 := by
          simpa [mul_assoc] using him_k ⟨1, Nat.lt_succ_of_le hd⟩
        calc ((ω * ⟪x, y⟫_ℂ) * csign lam).im
            = (ω * csign lam * ⟪x, y⟫_ℂ).im := by ring_nf
          _ = 0 := h1'
      obtain ⟨r₁, hr₁⟩ := (csign_mul_im_eq_zero_iff hlam).mp h1
      have hωxy_real : ω * ⟪x, y⟫_ℂ = ((ω * ⟪x, y⟫_ℂ).re : ℂ) :=
        Complex.ext rfl (by simp [h0])
      have hωxy_ne : ω * ⟪x, y⟫_ℂ ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.mp (hω.symm ▸ one_ne_zero)) hxy
      have hr₁_ne : r₁ ≠ 0 := by
        intro hr0
        rw [hr0, Complex.ofReal_zero, zero_mul] at hr₁
        exact hωxy_ne hr₁
      have hlam_real : lam = (((ω * ⟪x, y⟫_ℂ).re / r₁ : ℝ) : ℂ) := by
        have hr₁_ne_c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_ne
        apply mul_left_cancel₀ hr₁_ne_c
        calc (r₁ : ℂ) * lam
            = ω * ⟪x, y⟫_ℂ := hr₁.symm
          _ = ((ω * ⟪x, y⟫_ℂ).re : ℂ) := hωxy_real
          _ = (r₁ : ℂ) * (((ω * ⟪x, y⟫_ℂ).re / r₁ : ℝ) : ℂ) := by
              rw [Complex.ofReal_div]
              field_simp [hr₁_ne_c]
      rw [hlam_real, Complex.ofReal_im]
  · intro hcond
    let ω : ℂ := csign ⟪x, y⟫_ℂ
    have hω : ‖ω‖ = 1 := norm_csign _
    have hωxy : ω * ⟪x, y⟫_ℂ = ((‖⟪x, y⟫_ℂ‖ : ℝ) : ℂ) := by
      by_cases hxy0 : ⟪x, y⟫_ℂ = 0
      · simp [ω, hxy0]
      · dsimp only [ω]
        rw [csign_of_ne_zero hxy0]
        have hnorm_ne : (‖⟪x, y⟫_ℂ‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxy0)
        have hsq : star ⟪x, y⟫_ℂ * ⟪x, y⟫_ℂ = (‖⟪x, y⟫_ℂ‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, RCLike.conj_mul]
          norm_cast
        rw [div_mul_eq_mul_div, hsq, div_eq_iff hnorm_ne, sq]
    have him_all : ∀ z : ℂ, (z.im = 0 ∨ ⟪x, y⟫_ℂ = 0) →
        (⟪x, (ω * csign z) • y⟫_ℂ).im = 0 := by
      intro z hz
      rw [inner_smul_right]
      rcases hz with hzim | hxy0
      · have hcs_im : (csign z).im = 0 := (csign_im_eq_zero_iff z).mpr hzim
        have hcs_real : csign z = ((csign z).re : ℂ) := Complex.ext rfl (by simp [hcs_im])
        have hprod : ω * csign z * ⟪x, y⟫_ℂ =
            (((‖⟪x, y⟫_ℂ‖ * (csign z).re : ℝ)) : ℂ) := by
          calc ω * csign z * ⟪x, y⟫_ℂ
              = (ω * ⟪x, y⟫_ℂ) * csign z := by ring
            _ = ((‖⟪x, y⟫_ℂ‖ : ℝ) : ℂ) * ((csign z).re : ℂ) := by
                conv_lhs => rw [hωxy, hcs_real]
            _ = (((‖⟪x, y⟫_ℂ‖ * (csign z).re : ℝ)) : ℂ) := by rw [Complex.ofReal_mul]
        rw [hprod, Complex.ofReal_im]
      · rw [hxy0, mul_zero, Complex.zero_im]
    have hk_exists : ∀ k : Fin (d + 1),
        ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ‖H‖ ≤ 1 ∧
          H.toEuclideanLin x = (ω * csign (lam ^ k.1)) • y := by
      intro k
      refine exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1 ?_ (him_all _ ?_)
      · rw [norm_smul, norm_mul, hω, norm_csign, mul_one, hy1, mul_one]
      · rcases hcond with hxy0 | hlam_im
        · exact Or.inr hxy0
        · left
          have hlam_real : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [hlam_im])
          rw [hlam_real, ← Complex.ofReal_pow, Complex.ofReal_im]
    have hj_exists : ∀ j : Fin m,
        ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ‖H‖ ≤ 1 ∧
          H.toEuclideanLin x = (ω * csign (G.weight j lam)) • y := by
      intro j
      refine exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1 ?_ (him_all _ ?_)
      · rw [norm_smul, norm_mul, hω, norm_csign, mul_one, hy1, mul_one]
      · rcases hcond with hxy0 | hlam_im
        · exact Or.inr hxy0
        · left
          have hstar_lam : star lam = lam :=
            Complex.ext rfl (by simp [hlam_im])
          have hw_conj : star (G.weight j lam) = G.weight j lam := by
            rw [(hHerm.2 j).1 lam, hstar_lam]
          have himw := congrArg Complex.im hw_conj
          change -(G.weight j lam).im = (G.weight j lam).im at himw
          linarith
    choose Hk hHk_herm hHk_norm hHk_eq using hk_exists
    choose Hj hHj_herm hHj_norm hHj_eq using hj_exists
    exact ⟨ω, ⟨Hk, Hj⟩, hω, ⟨hHk_herm, hHj_herm⟩, ⟨hHk_norm, hHj_norm⟩, hHk_eq, hHj_eq⟩

/-- **Theorem 3.5** (`\label{thm:herm}`, $\lambda = 0$): For a Hermitian RMF $G$ and a
normalized eigentriplet $(0, x, y)$ satisfying Assumption `(2.1)`,
$\kappa^{\mathrm{Herm}}(0, G) = \kappa(0, G)$ if and only if $x^* y = 0$ or $w_j(0) \in \mathbb{R}$
for all $j = 1, \dots, m$. -/
theorem scond_herm_zero_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (hassump : G.SatisfiesAssumption 0) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet 0 x y) :
    scond (hermSet d m n) G 0 x y = ucond G 0 x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ ∀ j : Fin m, (G.weight j 0).im = 0 := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hx1
  rw [scond_zero_eq_ucond_iff hermSet_isRealSubspace G hassump htrip]
  constructor
  · rintro ⟨ω, dG, hω, hdGHerm, hdGball, hpoly0, hrat⟩
    by_cases hxy : ⟪x, y⟫_ℂ = 0
    · exact Or.inl hxy
    · right
      have h0 : (ω * ⟪x, y⟫_ℂ).im = 0 := by
        have h0' := (exists_hermitian_mulVec_eq_iff hx_ne
          (ω • y)).mp ⟨dG.dPoly 0, hdGHerm.1 0, hpoly0⟩
        rw [inner_smul_right] at h0'
        exact h0'
      have hωxy_real : ω * ⟪x, y⟫_ℂ = ((ω * ⟪x, y⟫_ℂ).re : ℂ) :=
        Complex.ext rfl (by simp [h0])
      have hωxy_re_ne : (ω * ⟪x, y⟫_ℂ).re ≠ 0 := by
        intro hre0
        have hprod0 : ω * ⟪x, y⟫_ℂ = 0 := Complex.ext hre0 h0
        exact mul_ne_zero (norm_ne_zero_iff.mp (hω.symm ▸ one_ne_zero)) hxy hprod0
      intro j
      have hj := (exists_hermitian_mulVec_eq_iff hx_ne
        ((ω * csign (G.weight j 0)) • y)).mp ⟨dG.dRat j, hdGHerm.2 j, hrat j⟩
      rw [inner_smul_right] at hj
      have hj' : (((ω * ⟪x, y⟫_ℂ).re : ℂ) * csign (G.weight j 0)).im = 0 := by
        calc (((ω * ⟪x, y⟫_ℂ).re : ℂ) * csign (G.weight j 0)).im
            = ((ω * ⟪x, y⟫_ℂ) * csign (G.weight j 0)).im := by rw [← hωxy_real]
          _ = (ω * csign (G.weight j 0) * ⟪x, y⟫_ℂ).im := by ring_nf
          _ = 0 := hj
      rw [Complex.im_ofReal_mul, mul_eq_zero] at hj'
      exact (csign_im_eq_zero_iff _).mp (hj'.resolve_left hωxy_re_ne)
  · intro hcond
    let ω : ℂ := csign ⟪x, y⟫_ℂ
    have hω : ‖ω‖ = 1 := norm_csign _
    have hωxy : ω * ⟪x, y⟫_ℂ = ((‖⟪x, y⟫_ℂ‖ : ℝ) : ℂ) := by
      by_cases hxy0 : ⟪x, y⟫_ℂ = 0
      · simp [ω, hxy0]
      · dsimp only [ω]
        rw [csign_of_ne_zero hxy0]
        have hnorm_ne : (‖⟪x, y⟫_ℂ‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxy0)
        have hsq : star ⟪x, y⟫_ℂ * ⟪x, y⟫_ℂ = (‖⟪x, y⟫_ℂ‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, RCLike.conj_mul]
          norm_cast
        rw [div_mul_eq_mul_div, hsq, div_eq_iff hnorm_ne, sq]
    have h0_exists :
        ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ‖H‖ ≤ 1 ∧
          H.toEuclideanLin x = ω • y := by
      refine exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1 ?_ ?_
      · rw [norm_smul, hω, hy1, mul_one]
      · rw [inner_smul_right, hωxy, Complex.ofReal_im]
    have hj_exists : ∀ j : Fin m,
        ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ‖H‖ ≤ 1 ∧
          H.toEuclideanLin x = (ω * csign (G.weight j 0)) • y := by
      intro j
      refine exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1 ?_ ?_
      · rw [norm_smul, norm_mul, hω, norm_csign, mul_one, hy1, mul_one]
      · rw [inner_smul_right]
        rcases hcond with hxy0 | hwim
        · rw [hxy0, mul_zero, Complex.zero_im]
        · have hcs_im : (csign (G.weight j 0)).im = 0 :=
            (csign_im_eq_zero_iff _).mpr (hwim j)
          have hcs_real : csign (G.weight j 0) = ((csign (G.weight j 0)).re : ℂ) :=
            Complex.ext rfl (by simp [hcs_im])
          have hprod : ω * csign (G.weight j 0) * ⟪x, y⟫_ℂ =
              (((‖⟪x, y⟫_ℂ‖ * (csign (G.weight j 0)).re : ℝ)) : ℂ) := by
            calc ω * csign (G.weight j 0) * ⟪x, y⟫_ℂ
                = (ω * ⟪x, y⟫_ℂ) * csign (G.weight j 0) := by ring
              _ = ((‖⟪x, y⟫_ℂ‖ : ℝ) : ℂ) * ((csign (G.weight j 0)).re : ℂ) := by
                  conv_lhs => rw [hωxy, hcs_real]
              _ = (((‖⟪x, y⟫_ℂ‖ * (csign (G.weight j 0)).re : ℝ)) : ℂ) := by
                  rw [Complex.ofReal_mul]
          rw [hprod, Complex.ofReal_im]
    obtain ⟨H₀, hH₀_herm, hH₀_norm, hH₀_eq⟩ := h0_exists
    choose Hj hHj_herm hHj_norm hHj_eq using hj_exists
    exact ⟨ω, ⟨fun _ ↦ H₀, Hj⟩, hω, ⟨fun _ ↦ hH₀_herm, hHj_herm⟩,
      ⟨fun _ ↦ hH₀_norm, hHj_norm⟩, hH₀_eq, hHj_eq⟩

/-- **Theorem 3.5** (universal lower bound): For any RMF $G$, any $\lambda \in \mathbb{C}$, and
unit vectors $x, y \in \mathbb{C}^n$,
$\frac{1}{2}\kappa(\lambda, G) \le \kappa^{\mathrm{Herm}}(\lambda, G)$. -/
theorem half_ucond_le_scond_herm (G : RationalMatrixFunction d m n) (lam : ℂ)
    {x y : EuclideanSpace ℂ (Fin n)} (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) :
    (1 / 2 : ℝ) * ucond G lam x y ≤ scond (hermSet d m n) G lam x y := by
  have h0_mem : ∃ H₀ : Matrix (Fin n) (Fin n) ℂ, H₀.IsHermitian ∧ ‖H₀‖ ≤ 1 ∧
      ⟪y, H₀.toEuclideanLin x⟫_ℂ = csign ⟪x, y⟫_ℂ := by
    have hmem : csign ⟪x, y⟫_ℂ ∈ structuredBilinearImage {A | A.IsHermitian} x y := by
      rw [mem_structuredBilinearImage_hermitian_iff hx1 hy1]
      refine ⟨1, 0, by norm_num, ?_⟩
      simp
    simpa [structuredBilinearImage_def] using hmem
  obtain ⟨H₀, hH₀_herm, hH₀_norm, hH₀_inner⟩ := h0_mem
  have ⟨_, hbdd⟩ := scond_set_nonempty_bddAbove hermSet_isRealSubspace.zero_mem G lam hx1 hy1
  let M : ℝ := sSup {r : ℝ | ∃ dG ∈ hermSet d m n, dG.InUnitBall ∧
    r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖}
  have hsign_bound : ∀ (ε : Fin (d + 1) → ℝ) (η : Fin m → ℝ),
      (∀ k, |ε k| = 1) → (∀ j, |η j| = 1) →
      ‖(∑ k : Fin (d + 1), (ε k : ℂ) * lam ^ k.1) +
        ∑ j : Fin m, (η j : ℂ) * G.weight j lam‖ ≤ M := by
    intro ε η hε hη
    let dG : PerturbationTuple d m n := ⟨fun k ↦ (ε k : ℂ) • H₀, fun j ↦ (η j : ℂ) • H₀⟩
    have hdGHerm : dG ∈ hermSet d m n := by
      refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [dG]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hH₀_herm.eq]
      · dsimp only [dG]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hH₀_herm.eq]
    have hdGball : dG.InUnitBall := by
      refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hε k, one_mul]; exact hH₀_norm
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hη j, one_mul]; exact hH₀_norm
    have heval : ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ =
        csign ⟪x, y⟫_ℂ *
          ((∑ k : Fin (d + 1), (ε k : ℂ) * lam ^ k.1) +
            ∑ j : Fin m, (η j : ℂ) * G.weight j lam) := by
      have hsplit : (dG.evalAt G lam).toEuclideanLin x =
          (∑ k : Fin (d + 1), (lam ^ k.1 * (ε k : ℂ)) • H₀.toEuclideanLin x) +
          (∑ j : Fin m, (G.weight j lam * (η j : ℂ)) • H₀.toEuclideanLin x) := by
        apply WithLp.ofLp_injective 2
        ext i
        simp [dG, PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.toLpLin_apply,
          Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hsplit, inner_add_right, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
      simp only [inner_smul_right, hH₀_inner]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, mul_comm _ (csign _)]
      congr 1
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    have hnorm_eq : ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ =
        ‖(∑ k : Fin (d + 1), (ε k : ℂ) * lam ^ k.1) +
          ∑ j : Fin m, (η j : ℂ) * G.weight j lam‖ := by
      rw [heval, norm_mul, norm_csign, one_mul]
    rw [← hnorm_eq]
    exact le_csSup hbdd ⟨dG, hdGHerm, hdGball, rfl⟩
  let εRe : Fin (d + 1) → ℝ := fun k ↦ if 0 ≤ (lam ^ k.1).re then 1 else -1
  let ηRe : Fin m → ℝ := fun j ↦ if 0 ≤ (G.weight j lam).re then 1 else -1
  have hRe_sum : (∑ k : Fin (d + 1), |(lam ^ k.1).re|) +
      ∑ j : Fin m, |(G.weight j lam).re| ≤ M := by
    have hb := hsign_bound εRe ηRe
      (fun k ↦ by dsimp [εRe]; split_ifs <;> norm_num)
      (fun j ↦ by dsimp [ηRe]; split_ifs <;> norm_num)
    have hre_val : ((∑ k : Fin (d + 1), (εRe k : ℂ) * lam ^ k.1) +
        ∑ j : Fin m, (ηRe j : ℂ) * G.weight j lam).re =
        (∑ k : Fin (d + 1), |(lam ^ k.1).re|) + ∑ j : Fin m, |(G.weight j lam).re| := by
      rw [Complex.add_re]
      change Complex.reAddGroupHom (∑ k : Fin (d + 1), (εRe k : ℂ) * lam ^ k.1) +
          Complex.reAddGroupHom (∑ j : Fin m, (ηRe j : ℂ) * G.weight j lam) = _
      rw [map_sum, map_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ((εRe k : ℂ) * lam ^ k.1).re = |(lam ^ k.1).re|
        rw [Complex.re_ofReal_mul]
        dsimp [εRe]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ((ηRe j : ℂ) * G.weight j lam).re = |(G.weight j lam).re|
        rw [Complex.re_ofReal_mul]
        dsimp [ηRe]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
    calc (∑ k : Fin (d + 1), |(lam ^ k.1).re|) + ∑ j : Fin m, |(G.weight j lam).re|
        ≤ |((∑ k : Fin (d + 1), (εRe k : ℂ) * lam ^ k.1) +
            ∑ j : Fin m, (ηRe j : ℂ) * G.weight j lam).re| := by
          rw [hre_val]; exact le_abs_self _
      _ ≤ ‖(∑ k : Fin (d + 1), (εRe k : ℂ) * lam ^ k.1) +
            ∑ j : Fin m, (ηRe j : ℂ) * G.weight j lam‖ := Complex.abs_re_le_norm _
      _ ≤ M := hb
  let εIm : Fin (d + 1) → ℝ := fun k ↦ if 0 ≤ (lam ^ k.1).im then 1 else -1
  let ηIm : Fin m → ℝ := fun j ↦ if 0 ≤ (G.weight j lam).im then 1 else -1
  have hIm_sum : (∑ k : Fin (d + 1), |(lam ^ k.1).im|) +
      ∑ j : Fin m, |(G.weight j lam).im| ≤ M := by
    have hb := hsign_bound εIm ηIm
      (fun k ↦ by dsimp [εIm]; split_ifs <;> norm_num)
      (fun j ↦ by dsimp [ηIm]; split_ifs <;> norm_num)
    have him_val : ((∑ k : Fin (d + 1), (εIm k : ℂ) * lam ^ k.1) +
        ∑ j : Fin m, (ηIm j : ℂ) * G.weight j lam).im =
        (∑ k : Fin (d + 1), |(lam ^ k.1).im|) + ∑ j : Fin m, |(G.weight j lam).im| := by
      rw [Complex.add_im]
      change Complex.imAddGroupHom (∑ k : Fin (d + 1), (εIm k : ℂ) * lam ^ k.1) +
          Complex.imAddGroupHom (∑ j : Fin m, (ηIm j : ℂ) * G.weight j lam) = _
      rw [map_sum, map_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ((εIm k : ℂ) * lam ^ k.1).im = |(lam ^ k.1).im|
        rw [Complex.im_ofReal_mul]
        dsimp [εIm]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ((ηIm j : ℂ) * G.weight j lam).im = |(G.weight j lam).im|
        rw [Complex.im_ofReal_mul]
        dsimp [ηIm]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
    calc (∑ k : Fin (d + 1), |(lam ^ k.1).im|) + ∑ j : Fin m, |(G.weight j lam).im|
        ≤ |((∑ k : Fin (d + 1), (εIm k : ℂ) * lam ^ k.1) +
            ∑ j : Fin m, (ηIm j : ℂ) * G.weight j lam).im| := by
          rw [him_val]; exact le_abs_self _
      _ ≤ ‖(∑ k : Fin (d + 1), (εIm k : ℂ) * lam ^ k.1) +
            ∑ j : Fin m, (ηIm j : ℂ) * G.weight j lam‖ := Complex.abs_im_le_norm _
      _ ≤ M := hb
  have hunstr_le : unstrWeightSum G lam ≤ 2 * M := by
    rw [unstrWeightSum_def]
    have hk_le : ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 ≤
        (∑ k : Fin (d + 1), |(lam ^ k.1).re|) + ∑ k : Fin (d + 1), |(lam ^ k.1).im| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← norm_pow]
      exact Complex.norm_le_abs_re_add_abs_im _
    have hj_le : ∑ j : Fin m, ‖G.weight j lam‖ ≤
        (∑ j : Fin m, |(G.weight j lam).re|) + ∑ j : Fin m, |(G.weight j lam).im| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ Complex.norm_le_abs_re_add_abs_im _
    linarith
  rw [ucond_def, scond_def, scond_def]
  have huniv_le : sSup {r : ℝ | ∃ dG ∈ (Set.univ : Set (PerturbationTuple d m n)),
      dG.InUnitBall ∧ r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖} ≤
      unstrWeightSum G lam := by
    refine csSup_le ⟨0, 0, Set.mem_univ _, PerturbationTuple.zero_inUnitBall, by
      simp [PerturbationTuple.evalAt_zero]⟩ ?_
    rintro r ⟨dG, _, hdGball, rfl⟩
    exact norm_inner_evalAt_le dG hdGball G lam hx1 hy1
  have hden_nonneg : 0 ≤ ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := norm_nonneg _
  calc (1 / 2 : ℝ) * (sSup {r : ℝ | ∃ dG ∈ (Set.univ : Set (PerturbationTuple d m n)),
        dG.InUnitBall ∧ r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖} /
        ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖)
      ≤ (1 / 2 : ℝ) * (unstrWeightSum G lam /
          ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huniv_le hden_nonneg) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((2 * M) / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hunstr_le hden_nonneg) (by norm_num)
    _ = M / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by ring

end Theorem35

/-! ### Theorem 3.6 (`\label{thm:herm1}`) and Corollary 3.7 -/

section Theorem36AndCorollary37

variable {d m n : ℕ}

namespace RationalMatrixFunction

/-- Scalar multiple $i G(z)$ of a rational matrix function. -/
noncomputable def smulI (G : RationalMatrixFunction d m n) : RationalMatrixFunction d m n where
  polyCoeff k := Complex.I • G.polyCoeff k
  ratCoeff j := Complex.I • G.ratCoeff j
  numPoly := G.numPoly
  denPoly := G.denPoly
  denPoly_ne_zero := G.denPoly_ne_zero

@[simp]
theorem smulI_weight (G : RationalMatrixFunction d m n) (j : Fin m) (z : ℂ) :
    G.smulI.weight j z = G.weight j z := rfl

@[simp]
theorem smulI_weightDeriv (G : RationalMatrixFunction d m n) (j : Fin m) (z : ℂ) :
    G.smulI.weightDeriv j z = G.weightDeriv j z := rfl

theorem smulI_eval (G : RationalMatrixFunction d m n) (z : ℂ) :
    G.smulI.eval z = Complex.I • G.eval z := by
  ext r c
  simp only [eval_def, MatrixPolynomial.eval_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, G.smulI_weight]
  dsimp only [smulI]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem smulI_derivEval (G : RationalMatrixFunction d m n) (z : ℂ) :
    G.smulI.derivEval z = Complex.I • G.derivEval z := by
  ext r c
  simp only [derivEval_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, G.smulI_weightDeriv]
  dsimp only [smulI]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isSkewHermitianRMF_iff_smulI_isHermitianRMF (G : RationalMatrixFunction d m n) :
    G.IsSkewHermitianRMF ↔ G.smulI.IsHermitianRMF := by
  simp only [isSkewHermitianRMF_def, isHermitianRMF_def, smulI_weight]
  dsimp only [smulI]
  simp only [isSkewHermitian_iff_isHermitian_I_smul]

private theorem analyticAt_polynomial_eval (p : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ Polynomial.eval w p) z := by
  have heq : (fun w ↦ Polynomial.eval w p) =
      fun w ↦ ∑ k ∈ p.support, p.coeff k * w ^ k := by
    ext w; exact Polynomial.eval_eq_sum
  rw [heq]
  induction p.support using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert a s ha ih =>
    have hsum : (fun w ↦ ∑ k ∈ insert a s, p.coeff k * w ^ k) =
        fun w ↦ p.coeff a * w ^ a + ∑ k ∈ s, p.coeff k * w ^ k := by
      ext w; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (analyticAt_const.mul (analyticAt_id.pow a)).add ih

private theorem analyticAt_det_eval (G : RationalMatrixFunction d m n) {z : ℂ}
    (hpole : ¬ G.IsPole z) : AnalyticAt ℂ (fun w ↦ (G.eval w).det) z := by
  have hentry : ∀ r c : Fin n, AnalyticAt ℂ (fun w ↦ G.eval w r c) z := by
    intro r c
    have heq : (fun w ↦ G.eval w r c) =
        fun w ↦ (∑ k : Fin (d + 1), w ^ k.1 * G.polyCoeff k r c) +
          ∑ j : Fin m, G.weight j w * G.ratCoeff j r c := by
      ext w
      simp [eval_def, MatrixPolynomial.eval_def, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    refine AnalyticAt.add ?_ ?_
    · induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
      | empty => simp [analyticAt_const]
      | insert a s ha ih =>
        have hsum : (fun w ↦ ∑ k ∈ insert a s, w ^ k.1 * G.polyCoeff k r c) =
            fun w ↦ w ^ a.1 * G.polyCoeff a r c + ∑ k ∈ s, w ^ k.1 * G.polyCoeff k r c := by
          ext w; rw [Finset.sum_insert ha]
        rw [hsum]
        exact ((analyticAt_id.pow a.1).mul analyticAt_const).add ih
    · induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp [analyticAt_const]
      | insert a s ha ih =>
        have hsum : (fun w ↦ ∑ j ∈ insert a s, G.weight j w * G.ratCoeff j r c) =
            fun w ↦ G.weight a w * G.ratCoeff a r c + ∑ j ∈ s, G.weight j w * G.ratCoeff j r c := by
          ext w; rw [Finset.sum_insert ha]
        rw [hsum]
        have hden_ne : Polynomial.eval z (G.denPoly a) ≠ 0 := fun h ↦ hpole ⟨a, h⟩
        have hw_ana : AnalyticAt ℂ (G.weight a) z := by
          have hw_eq : G.weight a = fun w ↦
              Polynomial.eval w (G.numPoly a) * (Polynomial.eval w (G.denPoly a))⁻¹ := by
            ext w; simp [weight_def, div_eq_mul_inv]
          rw [hw_eq]
          exact (analyticAt_polynomial_eval (G.numPoly a) z).mul
            ((analyticAt_polynomial_eval (G.denPoly a) z).inv hden_ne)
        exact (hw_ana.mul analyticAt_const).add ih
  have hdet_fun : (fun w ↦ (G.eval w).det) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, G.eval w (σ i) i := by
    ext w; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_fun]
  induction (Finset.univ : Finset (Equiv.Perm (Fin n))) using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert σ s hσ ih =>
    have hsum : (fun w ↦ ∑ τ ∈ insert σ s,
          (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin n, G.eval w (τ i) i) =
        fun w ↦ (Equiv.Perm.sign σ : ℂ) * (∏ i : Fin n, G.eval w (σ i) i) +
          ∑ τ ∈ s, (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin n, G.eval w (τ i) i := by
      ext w; rw [Finset.sum_insert hσ]
    rw [hsum]
    have hprod_ana : AnalyticAt ℂ (fun w ↦ ∏ i : Fin n, G.eval w (σ i) i) z := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [analyticAt_const]
      | insert a t ha ih_t =>
        have hprod : (fun w ↦ ∏ i ∈ insert a t, G.eval w (σ i) i) =
            fun w ↦ G.eval w (σ a) a * ∏ i ∈ t, G.eval w (σ i) i := by
          ext w; rw [Finset.prod_insert ha]
        rw [hprod]
        exact (hentry (σ a) a).mul ih_t
    exact (analyticAt_const.mul hprod_ana).add ih

private theorem analyticOrderAt_eq_one_of_deriv_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hf0 : f z = 0) (hderiv : deriv f z ≠ 0) :
    analyticOrderAt f z = 1 := by
  have hle1 : (1 : ℕ∞) ≤ analyticOrderAt f z :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hf0)
  have hnot2 : ¬ (2 : ℕ∞) ≤ analyticOrderAt f z := by
    intro hge2
    have h1le : (1 : ℕ∞) ≤ analyticOrderAt (deriv f) z :=
      (analyticOrderAt_deriv_ge_iff hf hf0 (n := 1)).mpr hge2
    have h0 : analyticOrderAt (deriv f) z = 0 := hf.deriv.analyticOrderAt_eq_zero.mpr hderiv
    rw [h0] at h1le
    exact absurd h1le (by decide)
  have hlt2 : analyticOrderAt f z < 2 := lt_of_not_ge hnot2
  exact le_antisymm (Order.le_of_lt_add_one hlt2) hle1

theorem smulI_satisfiesAssumption (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hassump : G.SatisfiesAssumption lam) : G.smulI.SatisfiesAssumption lam := by
  refine ⟨?_, hassump.2.1, hassump.2.2⟩
  obtain ⟨⟨z₀, hz₀_pole, hz₀_det⟩, hpole, hord⟩ := hassump.1
  refine ⟨⟨z₀, hz₀_pole, ?_⟩, hpole, ?_⟩
  · rw [smulI_eval, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n Complex.I_ne_zero) hz₀_det
  · have hdet : (fun z ↦ (G.smulI.eval z).det) =
        (fun _ : ℂ ↦ Complex.I ^ n) * (fun z ↦ (G.eval z).det) := by
      ext z
      change (G.smulI.eval z).det = Complex.I ^ n * (G.eval z).det
      rw [smulI_eval, Matrix.det_smul, Fintype.card_fin]
    rw [hdet, analyticOrderAt_mul analyticAt_const (G.analyticAt_det_eval hpole),
      (analyticAt_const.analyticOrderAt_eq_zero).mpr (pow_ne_zero n Complex.I_ne_zero),
      zero_add]
    exact hord

theorem smulI_isEigenTriplet (G : RationalMatrixFunction d m n) {lam : ℂ}
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet lam x y) :
    G.smulI.IsEigenTriplet lam x y := by
  obtain ⟨hreg, hx1, hy1, hGx, hGy⟩ := htrip
  refine ⟨hreg, hx1, hy1, ?_, ?_⟩
  · simp only [smulI_eval, map_smul, LinearMap.smul_apply, hGx, smul_zero]
  · simp only [smulI_eval, Matrix.conjTranspose_smul, map_smul, LinearMap.smul_apply, hGy,
      smul_zero]

/-- Argument-rotated rational matrix function $R(z) = G(iz)$ with rational parity normalization
so that every rational coefficient of $R$ is Hermitian when $G$ is $*$-even. -/
noncomputable def substI (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool) :
    RationalMatrixFunction d m n where
  polyCoeff k := (Complex.I ^ k.1) • G.polyCoeff k
  ratCoeff j := if isEvenWeight j then G.ratCoeff j else (-Complex.I) • G.ratCoeff j
  numPoly j := if isEvenWeight j then (G.numPoly j).comp (Polynomial.monomial 1 Complex.I)
    else Polynomial.C Complex.I * (G.numPoly j).comp (Polynomial.monomial 1 Complex.I)
  denPoly j := (G.denPoly j).comp (Polynomial.monomial 1 Complex.I)
  denPoly_ne_zero j := by
    have hdeg : (Polynomial.monomial 1 Complex.I).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_monomial_eq 1 Complex.I_ne_zero]
      exact one_ne_zero
    intro h
    rcases Polynomial.comp_eq_zero_iff.mp h with h0 | ⟨_, hq⟩
    · exact G.denPoly_ne_zero j h0
    · have h0 : (Polynomial.monomial 1 Complex.I).natDegree = 0 := by
        rw [hq, Polynomial.natDegree_C]
      exact hdeg h0

theorem substI_weight (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool)
    (j : Fin m) (z : ℂ) :
    (G.substI isEvenWeight).weight j z =
      if isEvenWeight j then G.weight j (Complex.I * z)
      else Complex.I * G.weight j (Complex.I * z) := by
  dsimp only [substI, weight]
  split_ifs <;>
    simp [Polynomial.eval_comp, Polynomial.eval_monomial, div_eq_mul_inv, mul_assoc]

theorem substI_eval (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool) (z : ℂ) :
    (G.substI isEvenWeight).eval z = G.eval (Complex.I * z) := by
  ext r c
  simp only [eval_def, MatrixPolynomial.eval_def, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, G.substI_weight]
  dsimp only [substI]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · calc (Complex.I * G.weight j (Complex.I * z)) * ((-Complex.I) * G.ratCoeff j r c)
          = (-(Complex.I * Complex.I)) * (G.weight j (Complex.I * z) * G.ratCoeff j r c) := by ring
        _ = G.weight j (Complex.I * z) * G.ratCoeff j r c := by rw [Complex.I_mul_I]; ring

theorem substI_derivEval (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool)
    {z : ℂ} (hpole : ¬ G.IsPole (Complex.I * z)) :
    (G.substI isEvenWeight).derivEval z = Complex.I • G.derivEval (Complex.I * z) := by
  have hnotpole' : ¬ (G.substI isEvenWeight).IsPole z := by
    rintro ⟨j, hj⟩
    simp only [substI, Polynomial.eval_comp, Polynomial.eval_monomial, pow_one] at hj
    exact hpole ⟨j, hj⟩
  ext r c
  have h1 : HasDerivAt (fun w ↦ (G.substI isEvenWeight).eval w r c)
      ((G.substI isEvenWeight).derivEval z r c) z :=
    (G.substI isEvenWeight).hasDerivAt_eval_apply hnotpole' r c
  have h2 : HasDerivAt (fun w ↦ G.eval (Complex.I * w) r c)
      (Complex.I * G.derivEval (Complex.I * z) r c) z := by
    have hinner : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I z := by
      simpa using HasDerivAt.const_mul Complex.I (hasDerivAt_id z)
    have hcomp := (G.hasDerivAt_eval_apply hpole r c).comp z hinner
    simpa [Function.comp_def, mul_comm] using hcomp
  have heq : (fun w ↦ (G.substI isEvenWeight).eval w r c) =
      (fun w ↦ G.eval (Complex.I * w) r c) :=
    funext fun w ↦ congrFun (congrFun (G.substI_eval isEvenWeight w) r) c
  rw [heq] at h1
  simpa [Matrix.smul_apply, smul_eq_mul] using h1.unique h2

theorem substI_isHermitianRMF_of_isStarEvenRMF (G : RationalMatrixFunction d m n)
    (isEvenWeight : Fin m → Bool) (hEven : G.IsStarEvenRMF)
    (hpar : ∀ j : Fin m, if isEvenWeight j then
      (∀ z : ℂ, star (G.weight j (-z)) = G.weight j (star z)) ∧ (G.ratCoeff j).IsHermitian
    else (∀ z : ℂ, star (G.weight j (-z)) = -G.weight j (star z)) ∧
      IsSkewHermitian (G.ratCoeff j)) :
    (G.substI isEvenWeight).IsHermitianRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ ⟨fun z ↦ ?_, ?_⟩⟩
  · ext r c
    have hk := congrFun (congrFun (hEven.1 k) r) c
    simp only [substI, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def] at hk ⊢
    rw [map_pow, Complex.conj_I, hk]
    have hpow : (-Complex.I) ^ k.1 * (-1 : ℂ) ^ k.1 = Complex.I ^ k.1 := by
      rw [← mul_pow]; ring_nf
    calc (-Complex.I) ^ k.1 * ((-1 : ℂ) ^ k.1 * G.polyCoeff k r c)
        = ((-Complex.I) ^ k.1 * (-1 : ℂ) ^ k.1) * G.polyCoeff k r c := by ring
      _ = Complex.I ^ k.1 * G.polyCoeff k r c := by rw [hpow]
  · rw [substI_weight, substI_weight]
    have hpj := hpar j
    have harg : -star (Complex.I * z) = Complex.I * star z := by
      apply Complex.ext <;> simp
    split_ifs at hpj ⊢ with hev
    · have h1 := hpj.1 (star (Complex.I * z))
      rw [harg, star_star] at h1
      simpa using (congrArg star h1).symm
    · have h1 := hpj.1 (star (Complex.I * z))
      rw [harg, star_star] at h1
      have h2 : G.weight j (Complex.I * star z) = -star (G.weight j (Complex.I * z)) := by
        simpa using congrArg star h1
      rw [star_mul', Complex.star_def, Complex.conj_I]
      have h2' : G.weight j (Complex.I * (starRingEnd ℂ) z) =
          -(starRingEnd ℂ) (G.weight j (Complex.I * z)) := h2
      rw [h2']
      ring
  · have hrj := hpar j
    dsimp only [substI]
    split_ifs at hrj ⊢ with hev
    · exact hrj.2
    · have hIherm := isSkewHermitian_iff_isHermitian_I_smul.mp hrj.2
      have hneg : (-Complex.I) • G.ratCoeff j = -(Complex.I • G.ratCoeff j) := by
        rw [neg_smul]
      rw [hneg]
      exact hIherm.neg

theorem substI_isEigenTriplet (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool)
    {lam : ℂ} {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet lam x y) :
    (G.substI isEvenWeight).IsEigenTriplet (-Complex.I * lam) x y := by
  obtain ⟨hreg, hx1, hy1, hGx, hGy⟩ := htrip
  have harg : Complex.I * (-Complex.I * lam) = lam := by
    calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
      _ = lam := by rw [Complex.I_mul_I]; ring
  refine ⟨?_, hx1, hy1, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    simp only [substI, Polynomial.eval_comp, Polynomial.eval_monomial, pow_one] at hj
    rw [harg] at hj
    exact hreg ⟨j, hj⟩
  · rw [substI_eval, harg]; exact hGx
  · rw [substI_eval, harg]; exact hGy

theorem substI_satisfiesAssumption (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool)
    {lam : ℂ} (hassump : G.SatisfiesAssumption lam) :
    (G.substI isEvenWeight).SatisfiesAssumption (-Complex.I * lam) := by
  obtain ⟨⟨⟨z₀, hz₀_pole, hz₀_det⟩, hpole, hord⟩, hw_ne, _⟩ := hassump
  have harg : Complex.I * (-Complex.I * lam) = lam := by
    calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
      _ = lam := by rw [Complex.I_mul_I]; ring
  have harg_z₀ : Complex.I * (-Complex.I * z₀) = z₀ := by
    calc Complex.I * (-Complex.I * z₀) = -(Complex.I * Complex.I) * z₀ := by ring
      _ = z₀ := by rw [Complex.I_mul_I]; ring
  have hpole' : ¬ (G.substI isEvenWeight).IsPole (-Complex.I * lam) := by
    rintro ⟨j, hj⟩
    simp only [substI, Polynomial.eval_comp, Polynomial.eval_monomial, pow_one] at hj
    rw [harg] at hj
    exact hpole ⟨j, hj⟩
  have hreg' : (G.substI isEvenWeight).IsRegular := by
    refine ⟨-Complex.I * z₀, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      simp only [substI, Polynomial.eval_comp, Polynomial.eval_monomial, pow_one] at hj
      rw [harg_z₀] at hj
      exact hz₀_pole ⟨j, hj⟩
    · rw [substI_eval, harg_z₀]; exact hz₀_det
  refine ⟨⟨hreg', hpole', ?_⟩, ?_, hpole'⟩
  · have hana_orig : AnalyticAt ℂ (fun w ↦ (G.eval w).det) lam := G.analyticAt_det_eval hpole
    have hdet0 : (G.eval lam).det = 0 := by
      by_contra hne
      rw [hana_orig.analyticOrderAt_eq_zero.mpr hne] at hord
      exact absurd hord (by decide)
    have hderiv_orig : deriv (fun w ↦ (G.eval w).det) lam ≠ 0 := by
      intro hd0
      have h1le : (1 : ℕ∞) ≤ analyticOrderAt (deriv fun w ↦ (G.eval w).det) lam :=
        Order.one_le_iff_ne_zero.mpr (hana_orig.deriv.analyticOrderAt_ne_zero.mpr hd0)
      have hge2 : (2 : ℕ∞) ≤ analyticOrderAt (fun w ↦ (G.eval w).det) lam :=
        (analyticOrderAt_deriv_ge_iff hana_orig hdet0 (n := 1)).mp h1le
      rw [hord] at hge2
      exact absurd hge2 (by decide)
    have hana_sub : AnalyticAt ℂ (fun z ↦ ((G.substI isEvenWeight).eval z).det)
        (-Complex.I * lam) :=
      (G.substI isEvenWeight).analyticAt_det_eval hpole'
    have hsub0 : ((G.substI isEvenWeight).eval (-Complex.I * lam)).det = 0 := by
      rw [substI_eval, harg]; exact hdet0
    have hderiv_sub :
        deriv (fun z ↦ ((G.substI isEvenWeight).eval z).det) (-Complex.I * lam) ≠ 0 := by
      have hcomp : (fun z ↦ ((G.substI isEvenWeight).eval z).det) =
          (fun w ↦ (G.eval w).det) ∘ (fun z ↦ Complex.I * z) := by
        ext z; simp [substI_eval]
      have hd_inner : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I (-Complex.I * lam) := by
        simpa using HasDerivAt.const_mul Complex.I (hasDerivAt_id (-Complex.I * lam))
      have hd_outer : HasDerivAt (fun w ↦ (G.eval w).det)
          (deriv (fun w ↦ (G.eval w).det) lam) (Complex.I * (-Complex.I * lam)) := by
        rw [harg]; exact hana_orig.differentiableAt.hasDerivAt
      have hd_tot := hd_outer.comp (-Complex.I * lam) hd_inner
      rw [hcomp, hd_tot.deriv]
      exact mul_ne_zero hderiv_orig Complex.I_ne_zero
    exact analyticOrderAt_eq_one_of_deriv_ne_zero hana_sub hsub0 hderiv_sub
  · intro j
    rw [substI_weight, harg]
    split_ifs
    · exact hw_ne j
    · exact mul_ne_zero Complex.I_ne_zero (hw_ne j)

end RationalMatrixFunction

/-- **Theorem 3.6(1)** (`\label{thm:herm1}`):
$\kappa^{\mathrm{SHerm}}(\lambda, G) = \kappa^{\mathrm{Herm}}(\lambda, i G)$. -/
theorem scond_sherm_eq (G : RationalMatrixFunction d m n) (lam : ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    scond (shermSet d m n) G lam x y = scond (hermSet d m n) G.smulI lam x y := by
  rw [scond_def, scond_def]
  have hden : ‖⟪y, (G.smulI.derivEval lam).toEuclideanLin x⟫_ℂ‖ =
      ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
    rw [G.smulI_derivEval]
    simp [map_smul, inner_smul_right]
  rw [hden]
  congr 2
  refine Set.ext fun r ↦ ?_
  constructor
  · rintro ⟨dG, hdG, hdGball, rfl⟩
    let dH : PerturbationTuple d m n :=
      ⟨fun k ↦ Complex.I • dG.dPoly k, fun j ↦ Complex.I • dG.dRat j⟩
    refine ⟨dH, ?_, ?_, ?_⟩
    · exact ⟨fun k ↦ isSkewHermitian_iff_isHermitian_I_smul.mp (hdG.1 k),
        fun j ↦ isSkewHermitian_iff_isHermitian_I_smul.mp (hdG.2 j)⟩
    · refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
      · change ‖Complex.I • dG.dPoly k‖ ≤ 1
        rw [norm_smul, Complex.norm_I, one_mul]; exact hdGball.1 k
      · change ‖Complex.I • dG.dRat j‖ ≤ 1
        rw [norm_smul, Complex.norm_I, one_mul]; exact hdGball.2 j
    · have heval : dH.evalAt G.smulI lam = Complex.I • dG.evalAt G lam := by
        ext a b
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          RationalMatrixFunction.smulI_weight]
        dsimp only [dH, RationalMatrixFunction.smulI]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [heval]
      simp [map_smul, inner_smul_right]
  · rintro ⟨dH, hdH, hdHball, rfl⟩
    let dG : PerturbationTuple d m n :=
      ⟨fun k ↦ (-Complex.I) • dH.dPoly k, fun j ↦ (-Complex.I) • dH.dRat j⟩
    refine ⟨dG, ?_, ?_, ?_⟩
    · refine ⟨fun k ↦ isSkewHermitian_iff_isHermitian_I_smul.mpr ?_,
        fun j ↦ isSkewHermitian_iff_isHermitian_I_smul.mpr ?_⟩
      · dsimp only [dG]
        rw [smul_smul, show Complex.I * (-Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
          one_smul]
        exact hdH.1 k
      · dsimp only [dG]
        rw [smul_smul, show Complex.I * (-Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
          one_smul]
        exact hdH.2 j
    · refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
      · change ‖(-Complex.I) • dH.dPoly k‖ ≤ 1
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hdHball.1 k
      · change ‖(-Complex.I) • dH.dRat j‖ ≤ 1
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hdHball.2 j
    · have heval : dH.evalAt G.smulI lam = Complex.I • dG.evalAt G lam := by
        ext a b
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          RationalMatrixFunction.smulI_weight]
        dsimp only [dG, RationalMatrixFunction.smulI]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc lam ^ k.1 * dH.dPoly k a b
              = (Complex.I * (-Complex.I)) * (lam ^ k.1 * dH.dPoly k a b) := by
                  rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
            _ = Complex.I * (lam ^ k.1 * (-Complex.I * dH.dPoly k a b)) := by ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc G.weight j lam * dH.dRat j a b
              = (Complex.I * (-Complex.I)) * (G.weight j lam * dH.dRat j a b) := by
                  rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
            _ = Complex.I * (G.weight j lam * (-Complex.I * dH.dRat j a b)) := by ring
      rw [heval]
      simp [map_smul, inner_smul_right]

/-- **Theorem 3.6(2)** (`\label{thm:herm1}`):
$\kappa^{\mathrm{even}_*}(\lambda, G) = \kappa^{\mathrm{Herm}}(\lambda / i, R)$, where
$R(z) = G(iz)$. -/
theorem scond_starEven_eq (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool)
    {lam : ℂ} (hpole : ¬ G.IsPole lam) (x y : EuclideanSpace ℂ (Fin n)) :
    scond (starEvenSet d m n isEvenWeight) G lam x y =
      scond (hermSet d m n) (G.substI isEvenWeight) (-Complex.I * lam) x y := by
  have harg : Complex.I * (-Complex.I * lam) = lam := by
    calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
      _ = lam := by rw [Complex.I_mul_I]; ring
  have hpole' : ¬ G.IsPole (Complex.I * (-Complex.I * lam)) := by rwa [harg]
  rw [scond_def, scond_def]
  have hden : ‖⟪y, ((G.substI isEvenWeight).derivEval (-Complex.I * lam)).toEuclideanLin x⟫_ℂ‖ =
      ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
    rw [G.substI_derivEval isEvenWeight hpole', harg]
    simp [map_smul, inner_smul_right]
  rw [hden]
  congr 2
  refine Set.ext fun r ↦ ?_
  constructor
  · rintro ⟨dG, hdG, hdGball, rfl⟩
    let dH : PerturbationTuple d m n :=
      ⟨fun k ↦ (Complex.I ^ k.1) • dG.dPoly k,
       fun j ↦ if isEvenWeight j then dG.dRat j else (-Complex.I) • dG.dRat j⟩
    refine ⟨dH, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · ext a b
      have hk := congrFun (congrFun (hdG.1 k) a) b
      simp only [dH, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def] at hk ⊢
      rw [map_pow, Complex.conj_I, hk]
      have hpow : (-Complex.I) ^ k.1 * (-1 : ℂ) ^ k.1 = Complex.I ^ k.1 := by
        rw [← mul_pow]; ring_nf
      calc (-Complex.I) ^ k.1 * ((-1 : ℂ) ^ k.1 * dG.dPoly k a b)
          = ((-Complex.I) ^ k.1 * (-1 : ℂ) ^ k.1) * dG.dPoly k a b := by ring
        _ = Complex.I ^ k.1 * dG.dPoly k a b := by rw [hpow]
    · have hrj := hdG.2 j
      dsimp only [dH]
      split_ifs at hrj ⊢
      · exact hrj
      · have hIherm := isSkewHermitian_iff_isHermitian_I_smul.mp hrj
        have hneg : (-Complex.I) • dG.dRat j = -(Complex.I • dG.dRat j) := by
          rw [neg_smul]
        rw [hneg]
        exact hIherm.neg
    · change ‖(Complex.I ^ k.1) • dG.dPoly k‖ ≤ 1
      rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]; exact hdGball.1 k
    · dsimp only [dH]
      split_ifs
      · exact hdGball.2 j
      · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hdGball.2 j
    · congr 4
      ext a b
      simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.add_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, G.substI_weight, harg]
      dsimp only [dH]
      simp only [Matrix.smul_apply, smul_eq_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : (-Complex.I * lam) ^ k.1 * Complex.I ^ k.1 = lam ^ k.1 := by
          rw [← mul_pow]
          have h1 : (-Complex.I * lam) * Complex.I = lam := by
            calc (-Complex.I * lam) * Complex.I = -(Complex.I * Complex.I) * lam := by ring
              _ = lam := by rw [Complex.I_mul_I]; ring
          rw [h1]
        calc lam ^ k.1 * dG.dPoly k a b
            = ((-Complex.I * lam) ^ k.1 * Complex.I ^ k.1) * dG.dPoly k a b := by rw [hpow]
          _ = (-Complex.I * lam) ^ k.1 * (Complex.I ^ k.1 * dG.dPoly k a b) := by ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rfl
        · calc G.weight j lam * dG.dRat j a b
              = (-(Complex.I * Complex.I)) * (G.weight j lam * dG.dRat j a b) := by
                  rw [Complex.I_mul_I]; ring
            _ = (Complex.I * G.weight j lam) * ((-Complex.I) * dG.dRat j a b) := by ring
  · rintro ⟨dH, hdH, hdHball, rfl⟩
    let dG : PerturbationTuple d m n :=
      ⟨fun k ↦ ((-Complex.I) ^ k.1) • dH.dPoly k,
       fun j ↦ if isEvenWeight j then dH.dRat j else Complex.I • dH.dRat j⟩
    refine ⟨dG, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · ext a b
      have hk := congrFun (congrFun (hdH.1 k).eq a) b
      simp only [dG, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def] at hk ⊢
      have hconj : (starRingEnd ℂ) ((-Complex.I) ^ k.1) = Complex.I ^ k.1 := by
        rw [map_pow, map_neg, Complex.conj_I, neg_neg]
      rw [hconj, hk]
      have hpow : (-1 : ℂ) ^ k.1 * (-Complex.I) ^ k.1 = Complex.I ^ k.1 := by
        rw [← mul_pow]; ring_nf
      calc Complex.I ^ k.1 * dH.dPoly k a b
          = ((-1 : ℂ) ^ k.1 * (-Complex.I) ^ k.1) * dH.dPoly k a b := by rw [hpow]
        _ = (-1 : ℂ) ^ k.1 * ((-Complex.I) ^ k.1 * dH.dPoly k a b) := by ring
    · have hrj := hdH.2 j
      dsimp only [dG]
      split_ifs
      · exact hrj
      · refine isSkewHermitian_iff_isHermitian_I_smul.mpr ?_
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        exact hrj.neg
    · change ‖((-Complex.I) ^ k.1) • dH.dPoly k‖ ≤ 1
      rw [norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]; exact hdHball.1 k
    · dsimp only [dG]
      split_ifs
      · exact hdHball.2 j
      · rw [norm_smul, Complex.norm_I, one_mul]; exact hdHball.2 j
    · congr 4
      ext a b
      simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.add_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, G.substI_weight, harg]
      dsimp only [dG]
      simp only [Matrix.smul_apply, smul_eq_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : lam ^ k.1 * (-Complex.I) ^ k.1 = (-Complex.I * lam) ^ k.1 := by
          rw [← mul_pow, mul_comm]
        calc (-Complex.I * lam) ^ k.1 * dH.dPoly k a b
            = (lam ^ k.1 * (-Complex.I) ^ k.1) * dH.dPoly k a b := by rw [hpow]
          _ = lam ^ k.1 * ((-Complex.I) ^ k.1 * dH.dPoly k a b) := by ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rfl
        · simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- **Theorem 3.6(3)** (`\label{thm:herm1}`):
$\kappa^{\mathrm{odd}_*}(\lambda, G) = \kappa^{\mathrm{Herm}}(\lambda / i, i R)$, where
$R(z) = G(iz)$. -/
theorem scond_starOdd_eq (G : RationalMatrixFunction d m n) (isOddWeight : Fin m → Bool)
    {lam : ℂ} (hpole : ¬ G.IsPole lam) (x y : EuclideanSpace ℂ (Fin n)) :
    scond (starOddSet d m n isOddWeight) G lam x y =
      scond (hermSet d m n) (G.smulI.substI fun j ↦ !isOddWeight j) (-Complex.I * lam) x y := by
  have hodd_even : scond (starOddSet d m n isOddWeight) G lam x y =
      scond (starEvenSet d m n fun j ↦ !isOddWeight j) G.smulI lam x y := by
    rw [scond_def, scond_def]
    have hden : ‖⟪y, (G.smulI.derivEval lam).toEuclideanLin x⟫_ℂ‖ =
        ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
      rw [G.smulI_derivEval]
      simp [map_smul, inner_smul_right]
    rw [hden]
    congr 2
    refine Set.ext fun r ↦ ?_
    constructor
    · rintro ⟨dG, hdG, hdGball, rfl⟩
      let dH : PerturbationTuple d m n :=
        ⟨fun k ↦ Complex.I • dG.dPoly k, fun j ↦ Complex.I • dG.dRat j⟩
      refine ⟨dH, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · ext a b
        have hk := congrFun (congrFun (hdG.1 k) a) b
        simp only [dH, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_I] at hk ⊢
        rw [hk, pow_succ']
        ring
      · have hrj := hdG.2 j
        change if (!isOddWeight j) = true then (Complex.I • dG.dRat j).IsHermitian
          else IsSkewHermitian (Complex.I • dG.dRat j)
        cases hpar : isOddWeight j <;> simp only [hpar, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] at hrj ⊢
        · exact isSkewHermitian_iff_isHermitian_I_smul.mp hrj
        · rw [isSkewHermitian_iff_isHermitian_I_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
          exact hrj.neg
      · change ‖Complex.I • dG.dPoly k‖ ≤ 1
        rw [norm_smul, Complex.norm_I, one_mul]; exact hdGball.1 k
      · change ‖Complex.I • dG.dRat j‖ ≤ 1
        rw [norm_smul, Complex.norm_I, one_mul]; exact hdGball.2 j
      · have heval : dH.evalAt G.smulI lam = Complex.I • dG.evalAt G lam := by
          ext a b
          simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def,
            Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            RationalMatrixFunction.smulI_weight]
          dsimp only [dH, RationalMatrixFunction.smulI]
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        rw [heval]
        simp [map_smul, inner_smul_right]
    · rintro ⟨dH, hdH, hdHball, rfl⟩
      let dG : PerturbationTuple d m n :=
        ⟨fun k ↦ (-Complex.I) • dH.dPoly k, fun j ↦ (-Complex.I) • dH.dRat j⟩
      refine ⟨dG, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · ext a b
        have hk := congrFun (congrFun (hdH.1 k) a) b
        simp only [dG, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, map_neg, Complex.conj_I, neg_neg] at hk ⊢
        rw [hk, pow_succ']
        ring
      · have hrj := hdH.2 j
        change if (!isOddWeight j) = true then (dH.dRat j).IsHermitian
          else IsSkewHermitian (dH.dRat j) at hrj
        cases hpar : isOddWeight j <;> simp only [hpar, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] at hrj ⊢
        · refine isSkewHermitian_iff_isHermitian_I_smul.mpr ?_
          dsimp only [dG]
          have hII : Complex.I * (-Complex.I) = 1 := by
            rw [mul_neg, Complex.I_mul_I, neg_neg]
          rw [smul_smul, hII, one_smul]
          exact hrj
        · dsimp only [dG]
          have hneg : (-Complex.I) • dH.dRat j = -(Complex.I • dH.dRat j) := by rw [neg_smul]
          rw [hneg]
          exact (isSkewHermitian_iff_isHermitian_I_smul.mp hrj).neg
      · change ‖(-Complex.I) • dH.dPoly k‖ ≤ 1
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hdHball.1 k
      · change ‖(-Complex.I) • dH.dRat j‖ ≤ 1
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hdHball.2 j
      · have heval : dH.evalAt G.smulI lam = Complex.I • dG.evalAt G lam := by
          ext a b
          simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def,
            Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            RationalMatrixFunction.smulI_weight]
          dsimp only [dG, RationalMatrixFunction.smulI]
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc lam ^ k.1 * dH.dPoly k a b
                = (Complex.I * (-Complex.I)) * (lam ^ k.1 * dH.dPoly k a b) := by
                    rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
              _ = Complex.I * (lam ^ k.1 * (-Complex.I * dH.dPoly k a b)) := by ring
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            calc G.weight j lam * dH.dRat j a b
                = (Complex.I * (-Complex.I)) * (G.weight j lam * dH.dRat j a b) := by
                    rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
              _ = Complex.I * (G.weight j lam * (-Complex.I * dH.dRat j a b)) := by ring
        rw [heval]
        simp [map_smul, inner_smul_right]
  rw [hodd_even, scond_starEven_eq G.smulI (fun j ↦ !isOddWeight j) hpole x y]

/-- Auxiliary bridge: $u_{\mathrm{cond}}(i G, \lambda) = u_{\mathrm{cond}}(G, \lambda)$. -/
private theorem ucond_smulI (G : RationalMatrixFunction d m n) (lam : ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ucond G.smulI lam x y = ucond G lam x y := by
  rw [ucond_def, scond_def, ucond_def, scond_def]
  have hden : ‖⟪y, (G.smulI.derivEval lam).toEuclideanLin x⟫_ℂ‖ =
      ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
    rw [G.smulI_derivEval]; simp [map_smul, inner_smul_right]
  simp only [PerturbationTuple.evalAt_def, G.smulI_weight, hden]

/-- Auxiliary bridge: $u_{\mathrm{cond}}(G.\mathrm{substI}, -i\lambda) =
u_{\mathrm{cond}}(G, \lambda)$. -/
private theorem ucond_substI (G : RationalMatrixFunction d m n) (isEvenWeight : Fin m → Bool)
    {lam : ℂ} (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    ucond (G.substI isEvenWeight) (-Complex.I * lam) x y = ucond G lam x y := by
  rw [ucond_eq _ (G.substI_isEigenTriplet isEvenWeight htrip),
    ucond_eq G htrip]
  have harg : Complex.I * (-Complex.I * lam) = lam := by
    calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
      _ = lam := by rw [Complex.I_mul_I]; ring
  have hnum : unstrWeightSum (G.substI isEvenWeight) (-Complex.I * lam) = unstrWeightSum G lam := by
    rw [unstrWeightSum_def, unstrWeightSum_def]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [G.substI_weight, harg]
      split_ifs
      · rfl
      · rw [norm_mul, Complex.norm_I, one_mul]
  have hden : ‖⟪y, ((G.substI isEvenWeight).derivEval (-Complex.I * lam)).toEuclideanLin x⟫_ℂ‖ =
      ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
    have hpole' : ¬ G.IsPole (Complex.I * (-Complex.I * lam)) := by rw [harg]; exact hassump.2.2
    rw [G.substI_derivEval isEvenWeight hpole', harg]
    simp [map_smul, inner_smul_right]
  rw [hnum, hden]

/-- **Corollary 3.7** (skew-Hermitian, $\lambda \neq 0$): For a skew-Hermitian RMF $G$ of degree
$d \ge 1$ and $\lambda \neq 0$, $\kappa^{\mathrm{SHerm}}(\lambda, G) = \kappa(\lambda, G) \iff
x^* y = 0 \lor \lambda \in \mathbb{R}$. -/
theorem scond_sherm_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (hSHerm : G.IsSkewHermitianRMF) (hd : 1 ≤ d) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (shermSet d m n) G lam x y = ucond G lam x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ lam.im = 0 := by
  rw [scond_sherm_eq, ← ucond_smulI G lam x y]
  exact scond_herm_eq_ucond_iff G.smulI (G.isSkewHermitianRMF_iff_smulI_isHermitianRMF.mp hSHerm)
    hd hlam (G.smulI_satisfiesAssumption hassump) (G.smulI_isEigenTriplet htrip)

/-- **Corollary 3.7** (skew-Hermitian, $\lambda = 0$): For a skew-Hermitian RMF $G$ and
$\lambda = 0$, $\kappa^{\mathrm{SHerm}}(0, G) = \kappa(0, G) \iff
x^* y = 0 \lor \forall j,\, w_j(0) \in \mathbb{R}$. -/
theorem scond_sherm_zero_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (hassump : G.SatisfiesAssumption 0) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet 0 x y) :
    scond (shermSet d m n) G 0 x y = ucond G 0 x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ ∀ j : Fin m, (G.weight j 0).im = 0 := by
  rw [scond_sherm_eq, ← ucond_smulI G 0 x y]
  exact scond_herm_zero_eq_ucond_iff G.smulI (G.smulI_satisfiesAssumption hassump)
    (G.smulI_isEigenTriplet htrip)

/-- **Corollary 3.7** ($*$-even, $\lambda \neq 0$): For a $*$-even RMF $G$ of degree $d \ge 1$
and $\lambda \neq 0$, $\kappa^{\mathrm{even}_*}(\lambda, G) = \kappa(\lambda, G) \iff
x^* y = 0 \lor \lambda \in i\mathbb{R}$. -/
theorem scond_starEven_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (isEvenWeight : Fin m → Bool) (hEven : G.IsStarEvenRMF)
    (hpar : ∀ j : Fin m, if isEvenWeight j then
      (∀ z : ℂ, star (G.weight j (-z)) = G.weight j (star z)) ∧ (G.ratCoeff j).IsHermitian
    else (∀ z : ℂ, star (G.weight j (-z)) = -G.weight j (star z)) ∧
      IsSkewHermitian (G.ratCoeff j))
    (hd : 1 ≤ d) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (starEvenSet d m n isEvenWeight) G lam x y = ucond G lam x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ lam.re = 0 := by
  rw [scond_starEven_eq G isEvenWeight hassump.2.2 x y,
    ← ucond_substI G isEvenWeight hassump htrip]
  have hlam' : -Complex.I * lam ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hlam
  rw [scond_herm_eq_ucond_iff (G.substI isEvenWeight)
    (G.substI_isHermitianRMF_of_isStarEvenRMF isEvenWeight hEven hpar)
    hd hlam' (G.substI_satisfiesAssumption isEvenWeight hassump)
    (G.substI_isEigenTriplet isEvenWeight htrip)]
  simp [Complex.mul_im]

/-- **Corollary 3.7** ($*$-even, $\lambda = 0$): For a $*$-even RMF $G$ at $\lambda = 0$,
$\kappa^{\mathrm{even}_*}(0, G) = \kappa(0, G)$ if and only if $x^* y = 0$ or every weight
satisfies $w_j(0) \in \mathbb{R}$ (when $\overline{w_j(-z)} = w_j(\overline{z})$) and
$w_j(0) \in i\mathbb{R}$ (when $\overline{w_j(-z)} = -w_j(\overline{z})$). -/
theorem scond_starEven_zero_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (isEvenWeight : Fin m → Bool) (hassump : G.SatisfiesAssumption 0)
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet 0 x y) :
    scond (starEvenSet d m n isEvenWeight) G 0 x y = ucond G 0 x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ ∀ j : Fin m,
        if isEvenWeight j then (G.weight j 0).im = 0 else (G.weight j 0).re = 0 := by
  rw [scond_starEven_eq G isEvenWeight hassump.2.2 x y,
    ← ucond_substI G isEvenWeight hassump htrip]
  have h0 : (-Complex.I * (0 : ℂ)) = 0 := by ring
  rw [h0, scond_herm_zero_eq_ucond_iff (G.substI isEvenWeight)
    (by simpa [h0] using G.substI_satisfiesAssumption isEvenWeight hassump)
    (by simpa [h0] using G.substI_isEigenTriplet isEvenWeight htrip)]
  refine or_congr_right (forall_congr' fun j ↦ ?_)
  rw [G.substI_weight]
  simp only [mul_zero]
  split_ifs <;> simp [Complex.mul_im]

/-- **Corollary 3.7** ($*$-odd, $\lambda \neq 0$): For a $*$-odd RMF $G$ of degree $d \ge 1$
and $\lambda \neq 0$, $\kappa^{\mathrm{odd}_*}(\lambda, G) = \kappa(\lambda, G) \iff
x^* y = 0 \lor \lambda \in i\mathbb{R}$. -/
theorem scond_starOdd_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (isOddWeight : Fin m → Bool) (hOdd : G.IsStarOddRMF)
    (hpar : ∀ j : Fin m, if isOddWeight j then
      (∀ z : ℂ, star (G.weight j (-z)) = -G.weight j (star z)) ∧ (G.ratCoeff j).IsHermitian
    else (∀ z : ℂ, star (G.weight j (-z)) = G.weight j (star z)) ∧
      IsSkewHermitian (G.ratCoeff j))
    (hd : 1 ≤ d) {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (starOddSet d m n isOddWeight) G lam x y = ucond G lam x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ lam.re = 0 := by
  have hEven' : G.smulI.IsStarEvenRMF := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · ext a b
      have hk := congrFun (congrFun (hOdd.1 k) a) b
      simp only [RationalMatrixFunction.smulI, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I] at hk ⊢
      rw [hk, pow_succ']
      ring
    · simp only [RationalMatrixFunction.smulI]
      rcases hOdd.2 j with ⟨hw, hH⟩ | ⟨hw, hSH⟩
      · refine Or.inr ⟨hw, isSkewHermitian_iff_isHermitian_I_smul.mpr ?_⟩
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        exact hH.neg
      · exact Or.inl ⟨hw, isSkewHermitian_iff_isHermitian_I_smul.mp hSH⟩
  have hpar' : ∀ j : Fin m, if (!isOddWeight j) = true then
      (∀ z : ℂ, star (G.smulI.weight j (-z)) = G.smulI.weight j (star z)) ∧
        (G.smulI.ratCoeff j).IsHermitian
    else (∀ z : ℂ, star (G.smulI.weight j (-z)) = -G.smulI.weight j (star z)) ∧
      IsSkewHermitian (G.smulI.ratCoeff j) := by
    intro j
    have hpj := hpar j
    simp only [RationalMatrixFunction.smulI]
    cases hparj : isOddWeight j <;> simp only [hparj, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] at hpj ⊢
    · exact ⟨hpj.1, isSkewHermitian_iff_isHermitian_I_smul.mp hpj.2⟩
    · refine ⟨hpj.1, isSkewHermitian_iff_isHermitian_I_smul.mpr ?_⟩
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      exact hpj.2.neg
  have hodd_even : scond (starOddSet d m n isOddWeight) G lam x y =
      scond (starEvenSet d m n fun j ↦ !isOddWeight j) G.smulI lam x y := by
    rw [scond_starOdd_eq G isOddWeight hassump.2.2 x y,
      scond_starEven_eq G.smulI (fun j ↦ !isOddWeight j) hassump.2.2 x y]
  rw [hodd_even, ← ucond_smulI G lam x y]
  exact scond_starEven_eq_ucond_iff G.smulI (fun j ↦ !isOddWeight j) hEven' hpar'
    hd hlam (G.smulI_satisfiesAssumption hassump) (G.smulI_isEigenTriplet htrip)

/-- **Corollary 3.7** ($*$-odd, $\lambda = 0$): For a $*$-odd RMF $G$ at $\lambda = 0$,
$\kappa^{\mathrm{odd}_*}(0, G) = \kappa(0, G)$ if and only if $x^* y = 0$ or every weight
satisfies $w_j(0) \in i\mathbb{R}$ (when $\overline{w_j(-z)} = -w_j(\overline{z})$) and
$w_j(0) \in \mathbb{R}$ (when $\overline{w_j(-z)} = w_j(\overline{z})$). -/
theorem scond_starOdd_zero_eq_ucond_iff (G : RationalMatrixFunction d m n)
    (isOddWeight : Fin m → Bool) (hassump : G.SatisfiesAssumption 0)
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet 0 x y) :
    scond (starOddSet d m n isOddWeight) G 0 x y = ucond G 0 x y ↔
      ⟪x, y⟫_ℂ = 0 ∨ ∀ j : Fin m,
        if isOddWeight j then (G.weight j 0).re = 0 else (G.weight j 0).im = 0 := by
  have hodd_even : scond (starOddSet d m n isOddWeight) G 0 x y =
      scond (starEvenSet d m n fun j ↦ !isOddWeight j) G.smulI 0 x y := by
    rw [scond_starOdd_eq G isOddWeight hassump.2.2 x y,
      scond_starEven_eq G.smulI (fun j ↦ !isOddWeight j) hassump.2.2 x y]
  rw [hodd_even, ← ucond_smulI G 0 x y,
    scond_starEven_zero_eq_ucond_iff G.smulI (fun j ↦ !isOddWeight j)
      (G.smulI_satisfiesAssumption hassump) (G.smulI_isEigenTriplet htrip)]
  refine or_congr_right (forall_congr' fun j ↦ ?_)
  simp only [RationalMatrixFunction.smulI_weight]
  cases isOddWeight j <;> simp

/-- **Corollary 3.7** (skew-Hermitian lower bound):
$\frac{1}{2}\kappa(\lambda, G) \le \kappa^{\mathrm{SHerm}}(\lambda, G)$. -/
theorem half_ucond_le_scond_sherm (G : RationalMatrixFunction d m n) (lam : ℂ)
    {x y : EuclideanSpace ℂ (Fin n)} (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) :
    (1 / 2 : ℝ) * ucond G lam x y ≤ scond (shermSet d m n) G lam x y := by
  rw [scond_sherm_eq, ← ucond_smulI G lam x y]
  exact half_ucond_le_scond_herm G.smulI lam hx1 hy1

/-- **Corollary 3.7** ($*$-even lower bound):
$\frac{1}{2}\kappa(\lambda, G) \le \kappa^{\mathrm{even}_*}(\lambda, G)$. -/
theorem half_ucond_le_scond_starEven (G : RationalMatrixFunction d m n)
    (isEvenWeight : Fin m → Bool) {lam : ℂ} (hpole : ¬ G.IsPole lam)
    {x y : EuclideanSpace ℂ (Fin n)} (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) :
    (1 / 2 : ℝ) * ucond G lam x y ≤ scond (starEvenSet d m n isEvenWeight) G lam x y := by
  rw [scond_starEven_eq G isEvenWeight hpole x y]
  have hu : ucond (G.substI isEvenWeight) (-Complex.I * lam) x y = ucond G lam x y := by
    rw [ucond_def, scond_def, ucond_def, scond_def]
    have harg : Complex.I * (-Complex.I * lam) = lam := by
      calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
        _ = lam := by rw [Complex.I_mul_I]; ring
    have hpole' : ¬ G.IsPole (Complex.I * (-Complex.I * lam)) := by rwa [harg]
    have hden : ‖⟪y, ((G.substI isEvenWeight).derivEval (-Complex.I * lam)).toEuclideanLin x⟫_ℂ‖ =
        ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
      rw [G.substI_derivEval isEvenWeight hpole', harg]
      simp [map_smul, inner_smul_right]
    rw [hden]
    congr 2
    refine Set.ext fun r ↦ ?_
    constructor
    · rintro ⟨dH, _, hdHball, rfl⟩
      let dG : PerturbationTuple d m n :=
        ⟨fun k ↦ ((-Complex.I) ^ k.1) • dH.dPoly k,
         fun j ↦ if isEvenWeight j then dH.dRat j else Complex.I • dH.dRat j⟩
      refine ⟨dG, Set.mem_univ _, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · change ‖((-Complex.I) ^ k.1) • dH.dPoly k‖ ≤ 1
        rw [norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]; exact hdHball.1 k
      · dsimp only [dG]
        split_ifs
        · exact hdHball.2 j
        · rw [norm_smul, Complex.norm_I, one_mul]; exact hdHball.2 j
      · congr 4
        ext a b
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.add_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, G.substI_weight, harg]
        dsimp only [dG]
        simp only [Matrix.smul_apply, smul_eq_mul]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpow : lam ^ k.1 * (-Complex.I) ^ k.1 = (-Complex.I * lam) ^ k.1 := by
            rw [← mul_pow, mul_comm]
          calc (-Complex.I * lam) ^ k.1 * dH.dPoly k a b
              = (lam ^ k.1 * (-Complex.I) ^ k.1) * dH.dPoly k a b := by rw [hpow]
            _ = lam ^ k.1 * ((-Complex.I) ^ k.1 * dH.dPoly k a b) := by ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · rfl
          · simp only [Matrix.smul_apply, smul_eq_mul]; ring
    · rintro ⟨dG, _, hdGball, rfl⟩
      let dH : PerturbationTuple d m n :=
        ⟨fun k ↦ (Complex.I ^ k.1) • dG.dPoly k,
         fun j ↦ if isEvenWeight j then dG.dRat j else (-Complex.I) • dG.dRat j⟩
      refine ⟨dH, Set.mem_univ _, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · change ‖(Complex.I ^ k.1) • dG.dPoly k‖ ≤ 1
        rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]; exact hdGball.1 k
      · dsimp only [dH]
        split_ifs
        · exact hdGball.2 j
        · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hdGball.2 j
      · congr 4
        ext a b
        simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Matrix.add_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, G.substI_weight, harg]
        dsimp only [dH]
        simp only [Matrix.smul_apply, smul_eq_mul]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpow : (-Complex.I * lam) ^ k.1 * Complex.I ^ k.1 = lam ^ k.1 := by
            rw [← mul_pow]
            have h1 : (-Complex.I * lam) * Complex.I = lam := by
              calc (-Complex.I * lam) * Complex.I = -(Complex.I * Complex.I) * lam := by ring
                _ = lam := by rw [Complex.I_mul_I]; ring
            rw [h1]
          calc lam ^ k.1 * dG.dPoly k a b
              = ((-Complex.I * lam) ^ k.1 * Complex.I ^ k.1) * dG.dPoly k a b := by rw [hpow]
            _ = (-Complex.I * lam) ^ k.1 * (Complex.I ^ k.1 * dG.dPoly k a b) := by ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · rfl
          · calc G.weight j lam * dG.dRat j a b
                = (-(Complex.I * Complex.I)) * (G.weight j lam * dG.dRat j a b) := by
                    rw [Complex.I_mul_I]; ring
              _ = (Complex.I * G.weight j lam) * ((-Complex.I) * dG.dRat j a b) := by ring
  rw [← hu]
  exact half_ucond_le_scond_herm (G.substI isEvenWeight) (-Complex.I * lam) hx1 hy1

/-- **Corollary 3.7** ($*$-odd lower bound):
$\frac{1}{2}\kappa(\lambda, G) \le \kappa^{\mathrm{odd}_*}(\lambda, G)$. -/
theorem half_ucond_le_scond_starOdd (G : RationalMatrixFunction d m n)
    (isOddWeight : Fin m → Bool) {lam : ℂ} (hpole : ¬ G.IsPole lam)
    {x y : EuclideanSpace ℂ (Fin n)} (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) :
    (1 / 2 : ℝ) * ucond G lam x y ≤ scond (starOddSet d m n isOddWeight) G lam x y := by
  have hodd_even : scond (starOddSet d m n isOddWeight) G lam x y =
      scond (starEvenSet d m n fun j ↦ !isOddWeight j) G.smulI lam x y := by
    rw [scond_starOdd_eq G isOddWeight hpole x y,
      scond_starEven_eq G.smulI (fun j ↦ !isOddWeight j) hpole x y]
  rw [hodd_even, ← ucond_smulI G lam x y]
  exact half_ucond_le_scond_starEven G.smulI (fun j ↦ !isOddWeight j) hpole hx1 hy1

end Theorem36AndCorollary37

end Papers.arxiv_2509_21101
