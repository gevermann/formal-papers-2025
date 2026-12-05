module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function",
   arXiv:2504.12604 (v1), https://arxiv.org/abs/2504.12604v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12604.Defs
public import Papers.arxiv_2504_12604.LatticeTheta
public import Papers.arxiv_2504_12604.GenusG
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Complete Weight Enumerator MacWilliams Identity via Theta Functions

Formalization of Section III (and Theorems 1 and 2 of Section I) of `arXiv:2504.12604v1`: the
modular inversion transformation for the 1-dimensional coset theta functions $A_j(z)$ (Lemma 1),
the dual lattice identity $\Gamma_C^* = \Gamma_{C^{\bot}}$ (Lemma 3), the expansion
$\vartheta_{\Gamma_C}(z) = W_C(A_0(z), \dots, A_{k-1}(z))$ (Theorem 1), the complete weight
enumerator MacWilliams identity for $k$-ary codes over $\mathbb{Z}_k$ (Theorem 2), and the
self-dual invariance relation (Corollary 1), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_12604.lemma1_cosetTheta_neg_inv`,
  `Papers.arxiv_2504_12604.lemma1_cosetTheta_neg_inv_psiChar`: Modular inversion law for
  $A_j(-1/z)$ (Section III, Lemma 1).
- `Papers.arxiv_2504_12604.lemma3_dual_constructionALattice`: Dual lattice identity
  $\Gamma_C^* = \Gamma_{C^{\bot}}$ (Section III, Lemma 3).
- `Papers.arxiv_2504_12604.theorem1_thetaSeries_constructionALattice`: Theta series of
  $\Gamma_C$ expressed via the complete weight enumerator and coset theta functions (Section I &
  Section III, Theorem 1).
- `Papers.arxiv_2504_12604.theorem2_completeWeightEnum_macWilliams`,
  `Papers.arxiv_2504_12604.theorem2_completeWeightEnum_macWilliams_psiChar`: Complete weight
  enumerator MacWilliams identity evaluated at $(A_0(z), \dots, A_{k-1}(z))$ (Section I &
  Section III, Theorem 2).
- `Papers.arxiv_2504_12604.corollary1_selfDual_completeWeightEnum`: Self-dual code invariance
  under the discrete Fourier matrix (Section III, Corollary 1).

## Source correspondence

- `arXiv:2504.12604v1`, Section III, Lemma 1 (`main.tex:388-426`): `lemma1_cosetTheta_neg_inv`,
  `lemma1_cosetTheta_neg_inv_psiChar`.
- `arXiv:2504.12604v1`, Section III, Lemma 3 (`main.tex:470-484`):
  `lemma3_dual_constructionALattice`.
- `arXiv:2504.12604v1`, Section I & Section III, Theorem 1 (`main.tex:90-94, 488-516`):
  `theorem1_thetaSeries_constructionALattice`.
- `arXiv:2504.12604v1`, Section I & Section III, Theorem 2 (`main.tex:96-99, 518-540`):
  `theorem2_completeWeightEnum_macWilliams`, `theorem2_completeWeightEnum_macWilliams_psiChar`.
- `arXiv:2504.12604v1`, Section III, Corollary 1 (`main.tex:542-557`):
  `corollary1_selfDual_completeWeightEnum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12604

open Module Submodule
open scoped BigOperators FourierTransform MatrixGroups Pointwise Real
open scoped RealInnerProductSpace UpperHalfPlane

section CosetThetaAndLemma1

private noncomputable abbrev oneDLattice : Submodule ℤ ℝ :=
  Submodule.span ℤ {(1 : ℝ)}

private instance instIsZLatticeOneDLattice : IsZLattice ℝ oneDLattice where
  span_top := ZLattice.isUnimodular_span_one.span_eq_top

private theorem covolume_oneDLattice : ZLattice.covolume oneDLattice = 1 :=
  ZLattice.isUnimodular_span_one.covolume_eq_one

private theorem dual_oneDLattice : ZLattice.dual oneDLattice = oneDLattice :=
  ZLattice.isUnimodular_span_one.dual_eq

private def zmodProdIntEquivInt (k : ℕ) [NeZero k] : ZMod k × ℤ ≃ ℤ where
  toFun p := (k : ℤ) * p.2 + (p.1.val : ℤ)
  invFun x := ((x : ZMod k), x / (k : ℤ))
  left_inv := by
    rintro ⟨m, q⟩
    have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hnonneg : (0 : ℤ) ≤ (m.val : ℤ) := Nat.cast_nonneg _
    have hlt : (m.val : ℤ) < (k : ℤ) := Nat.cast_lt.mpr (ZMod.val_lt m)
    ext
    · simp
    · dsimp only
      rw [Int.mul_add_ediv_left _ _ hk0, Int.ediv_eq_zero_of_lt hnonneg hlt, add_zero]
  right_inv x := by
    dsimp only
    rw [ZMod.val_intCast]
    exact Int.mul_ediv_add_emod x (k : ℤ)

private noncomputable def intEquivScaledOneDLattice (c : ℝ) (hc : c ≠ 0) :
    ℤ ≃ (c • oneDLattice : Submodule ℤ ℝ) where
  toFun q := ⟨c * (q : ℝ),
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(q : ℝ), (Submodule.mem_span_singleton (R := ℤ)).mpr ⟨q, by simp [zsmul_eq_mul]⟩,
        by simp [smul_eq_mul]⟩⟩
  invFun y :=
    Classical.choose
      ((Submodule.mem_span_singleton (R := ℤ)).mp
        (Classical.choose_spec ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mp y.2)).1)
  left_inv q := by
    have hmem : c * (q : ℝ) ∈ c • oneDLattice :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(q : ℝ), (Submodule.mem_span_singleton (R := ℤ)).mpr ⟨q, by simp [zsmul_eq_mul]⟩,
          by simp [smul_eq_mul]⟩
    have h1 := Classical.choose_spec ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem)
    have h2 := Classical.choose_spec ((Submodule.mem_span_singleton (R := ℤ)).mp h1.1)
    set m : ℤ := Classical.choose ((Submodule.mem_span_singleton (R := ℤ)).mp h1.1)
    have h3 : c * (m : ℝ) = c * (q : ℝ) := by
      calc
        c * (m : ℝ) = c • (m • (1 : ℝ)) := by simp [zsmul_eq_mul, smul_eq_mul]
        _ = c • Classical.choose ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem) := by
            rw [h2]
        _ = c * (q : ℝ) := h1.2
    exact Int.cast_injective (mul_left_cancel₀ hc h3)
  right_inv y := by
    apply Subtype.ext
    have h1 := Classical.choose_spec ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mp y.2)
    have h2 := Classical.choose_spec ((Submodule.mem_span_singleton (R := ℤ)).mp h1.1)
    set m : ℤ := Classical.choose ((Submodule.mem_span_singleton (R := ℤ)).mp h1.1)
    change c * (m : ℝ) = (y : ℝ)
    calc
      c * (m : ℝ) = c • (m • (1 : ℝ)) := by simp [zsmul_eq_mul, smul_eq_mul]
      _ = c • Classical.choose ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mp y.2) := by
          rw [h2]
      _ = (y : ℝ) := h1.2

private theorem coe_intEquivScaledOneDLattice (c : ℝ) (hc : c ≠ 0) (q : ℤ) :
    ((intEquivScaledOneDLattice c hc q : (c • oneDLattice : Submodule ℤ ℝ)) : ℝ) = c * (q : ℝ) :=
  rfl

/-- Absolute summability of the defining series of the `j`-th coset theta function `A_j(z)`. -/
theorem summable_norm_cosetTheta {k : ℕ} [NeZero k] (j : ZMod k) (z : ℍ) :
    Summable fun m : ℤ ↦
      ‖Complex.exp (Real.pi * Complex.I * (z : ℂ) *
        (((k : ℤ) * m + (j.val : ℤ)) : ℂ) ^ 2 / (k : ℂ))‖ := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hk0 : Real.sqrt (k : ℝ) ≠ 0 := hkpos.ne'
  have : NeZero (Real.sqrt (k : ℝ)) := ⟨hk0⟩
  let L₁ : Submodule ℤ ℝ := Real.sqrt (k : ℝ) • oneDLattice
  let v : ℝ := (j.val : ℝ) / Real.sqrt (k : ℝ)
  have hsum := (ZLattice.summable_norm_thetaCoset L₁ v z).comp_injective
    (intEquivScaledOneDLattice (Real.sqrt (k : ℝ)) hk0).injective
  refine hsum.congr fun m ↦ ?_
  dsimp only [Function.comp_def, v]
  rw [coe_intEquivScaledOneDLattice]
  congr 2
  have hnorm : ‖(j.val : ℝ) / Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) * (m : ℝ)‖ ^ 2 =
      (((k : ℤ) * m + (j.val : ℤ) : ℝ) ^ 2) / (k : ℝ) := by
    rw [Real.norm_eq_abs, sq_abs]
    have hlin : (j.val : ℝ) / Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) * (m : ℝ) =
        ((k : ℝ) * (m : ℝ) + (j.val : ℝ)) / Real.sqrt (k : ℝ) := by
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg k)]
      ring
    rw [hlin, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    push_cast
    ring
  rw [hnorm]
  push_cast
  ring

/-- Summability of the defining series of the `j`-th coset theta function `A_j(z)`. -/
theorem summable_cosetTheta {k : ℕ} [NeZero k] (j : ZMod k) (z : ℍ) :
    Summable fun m : ℤ ↦
      Complex.exp (Real.pi * Complex.I * (z : ℂ) *
        (((k : ℤ) * m + (j.val : ℤ)) : ℂ) ^ 2 / (k : ℂ)) :=
  (summable_norm_cosetTheta j z).of_norm

/-- Symmetry `A_{-j}(z) = A_j(z)` of the 1-dimensional coset theta functions. -/
theorem cosetTheta_neg {k : ℕ} [NeZero k] (j : ZMod k) (z : ℍ) :
    cosetTheta k (-j) z = cosetTheta k j z := by
  by_cases hj : j = 0
  · subst hj
    simp
  have : NeZero j := ⟨hj⟩
  have hval : (-j).val = k - j.val := ZMod.val_neg_of_ne_zero j
  rw [cosetTheta_def, cosetTheta_def]
  simp only [hval]
  let e : ℤ ≃ ℤ :=
    { toFun := fun m ↦ -m - 1
      invFun := fun m ↦ -m - 1
      left_inv := fun m ↦ by ring
      right_inv := fun m ↦ by ring }
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hlt : j.val ≤ k := (ZMod.val_lt j).le
  have hcast : ((k - j.val : ℕ) : ℂ) = (k : ℂ) - (j.val : ℂ) := Nat.cast_sub hlt
  have hem : e m = -m - 1 := rfl
  rw [hem]
  push_cast
  rw [hcast]
  congr 2
  ring

/-- **Lemma 1** (`main.tex:388-426`): Modular inversion transformation for the 1-dimensional coset
theta functions `A_j(z)`,
`A_j(-1 / z) = k^(-1/2) (z / i)^(1/2) ∑_{m=0}^{k-1} exp(2π i j m / k) A_m(z)`. -/
theorem lemma1_cosetTheta_neg_inv {k : ℕ} [NeZero k] (j : ZMod k) (z : ℍ) :
    cosetTheta k j (ModularGroup.S • z) =
      (Real.sqrt (k : ℝ) : ℂ)⁻¹ * ((z : ℂ) / Complex.I) ^ ((1 : ℂ) / 2) *
        ∑ m : ZMod k,
          Complex.exp (2 * Real.pi * Complex.I * ((j.val * m.val : ℕ) : ℂ) / (k : ℂ)) *
            cosetTheta k m z := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hk0 : Real.sqrt (k : ℝ) ≠ 0 := hkpos.ne'
  have hk0C : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hsqR : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  have : NeZero (Real.sqrt (k : ℝ)) := ⟨hk0⟩
  let L₁ : Submodule ℤ ℝ := Real.sqrt (k : ℝ) • oneDLattice
  have hcov : ZLattice.covolume L₁ = Real.sqrt (k : ℝ) := by
    rw [ZLattice.covolume_smul oneDLattice MeasureTheory.volume, Module.finrank_self, pow_one,
      abs_of_nonneg hkpos.le, covolume_oneDLattice, mul_one]
  have hdual : ZLattice.dual L₁ = (Real.sqrt (k : ℝ))⁻¹ • oneDLattice := by
    rw [ZLattice.dual_smul oneDLattice hk0, dual_oneDLattice]
  generalize hσ : ModularGroup.S • z = σ
  have hστ : (σ : ℂ) = -(z : ℂ)⁻¹ := by
    rw [← hσ, UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  have hb : 0 < (-(Real.pi * Complex.I * (σ : ℂ))).re := by
    simpa using mul_pos Real.pi_pos σ.im_pos
  have hg : (SchwartzMap.gaussian hb : ℝ → ℂ) =
      fun x ↦ Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (σ : ℂ)) := by
    ext x
    rw [SchwartzMap.gaussian_apply]
    push_cast
    ring_nf
  have harg : ((z : ℂ) / Complex.I).arg ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
    left
    simpa [Complex.div_I] using z.im_pos.le
  have hF (w : ℝ) :
      𝓕 (SchwartzMap.gaussian hb : ℝ → ℂ) w =
        ((z : ℂ) / Complex.I) ^ ((1 : ℂ) / 2) *
          Complex.exp (Real.pi * Complex.I * (‖w‖ ^ 2 : ℝ) * (z : ℂ)) := by
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    rw [hg, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul σ.im_pos, Module.finrank_self,
      Nat.cast_one, hστ]
    have hratio : -(z : ℂ)⁻¹ / Complex.I = ((z : ℂ) / Complex.I)⁻¹ := by
      field_simp
      ring_nf
      simp [Complex.I_sq]
    have hpow : (((z : ℂ) / Complex.I)⁻¹) ^ (-(1 : ℂ) / 2) =
        ((z : ℂ) / Complex.I) ^ ((1 : ℂ) / 2) := by
      rw [neg_div, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
    have hexp : (-1 : ℂ) / -(z : ℂ)⁻¹ = (z : ℂ) := by
      field_simp
    rw [hratio, hpow, hexp]
  let v : ℝ := (j.val : ℝ) / Real.sqrt (k : ℝ)
  have hLHS : cosetTheta k j σ = ∑' ℓ : L₁, (SchwartzMap.gaussian hb : ℝ → ℂ) (v + ℓ) := by
    rw [cosetTheta_def, ← (intEquivScaledOneDLattice (Real.sqrt (k : ℝ)) hk0).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    rw [hg, coe_intEquivScaledOneDLattice]
    dsimp only [v]
    congr 1
    have hlin : (j.val : ℝ) / Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) * (q : ℝ) =
        ((k : ℝ) * (q : ℝ) + (j.val : ℝ)) / Real.sqrt (k : ℝ) := by
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg k)]
      ring
    have hnorm : ‖(j.val : ℝ) / Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) * (q : ℝ)‖ ^ 2 =
        (((k : ℤ) * q + (j.val : ℤ) : ℝ) ^ 2) / (k : ℝ) := by
      rw [hlin, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      push_cast
      ring
    rw [hnorm]
    push_cast
    ring
  let eDual : ℤ ≃ ZLattice.dual L₁ :=
    (intEquivScaledOneDLattice (Real.sqrt (k : ℝ))⁻¹ (inv_ne_zero hk0)).trans
      (LinearEquiv.ofEq _ _ hdual.symm).toEquiv
  let term : ℤ → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (x : ℂ)) / (k : ℂ)) *
      Complex.exp (Real.pi * Complex.I * (z : ℂ) * (x : ℂ) ^ 2 / (k : ℂ))
  have hRHS_dual :
      (∑' m : ZLattice.dual L₁,
          𝓕 (SchwartzMap.gaussian hb : ℝ → ℂ) m *
            Complex.exp (2 * Real.pi * Complex.I * ⟪v, (m : ℝ)⟫)) =
        ((z : ℂ) / Complex.I) ^ ((1 : ℂ) / 2) * ∑' x : ℤ, term x := by
    rw [← eDual.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    have hm : ((eDual x : ZLattice.dual L₁) : ℝ) = (Real.sqrt (k : ℝ))⁻¹ * (x : ℝ) := rfl
    rw [hm, hF]
    have hnorm_m : ‖(Real.sqrt (k : ℝ))⁻¹ * (x : ℝ)‖ ^ 2 = (x : ℝ) ^ 2 / (k : ℝ) := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k),
        div_eq_inv_mul]
    have hinner : ⟪v, (Real.sqrt (k : ℝ))⁻¹ * (x : ℝ)⟫ = ((j.val : ℝ) * (x : ℝ)) / (k : ℝ) := by
      dsimp only [v]
      rw [RCLike.inner_apply, conj_trivial]
      calc
        (Real.sqrt (k : ℝ))⁻¹ * (x : ℝ) * ((j.val : ℝ) / Real.sqrt (k : ℝ))
          = ((j.val : ℝ) * (x : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = ((j.val : ℝ) * (x : ℝ)) / (k : ℝ) := by rw [hsqR]
    rw [hnorm_m, hinner]
    dsimp only [term]
    push_cast
    ring_nf
  have hsummable_term : Summable term := by
    have : NeZero (Real.sqrt (k : ℝ))⁻¹ := ⟨inv_ne_zero hk0⟩
    have hdual_sum :=
      (ZLattice.summable_norm_thetaCoset ((Real.sqrt (k : ℝ))⁻¹ • oneDLattice) 0 z).comp_injective
        (intEquivScaledOneDLattice (Real.sqrt (k : ℝ))⁻¹ (inv_ne_zero hk0)).injective
    refine hdual_sum.of_norm_bounded fun x ↦ ?_
    dsimp only [term, Function.comp_def]
    rw [coe_intEquivScaledOneDLattice, norm_mul]
    have hunit :
        ‖Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (x : ℂ)) / (k : ℂ))‖ = 1 := by
      have harg_real :
          2 * Real.pi * Complex.I * ((j.val : ℂ) * (x : ℂ)) / (k : ℂ) =
            ((2 * Real.pi * ((j.val : ℝ) * (x : ℝ)) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg_real, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
    have hnorm_x : ‖(0 : ℝ) + (Real.sqrt (k : ℝ))⁻¹ * (x : ℝ)‖ ^ 2 = (x : ℝ) ^ 2 / (k : ℝ) := by
      rw [zero_add, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k),
        div_eq_inv_mul]
    rw [hnorm_x]
    exact le_of_eq (by congr 2; push_cast; ring)
  have hsplit : ∑' x : ℤ, term x =
      ∑ m : ZMod k,
        Complex.exp (2 * Real.pi * Complex.I * ((j.val * m.val : ℕ) : ℂ) / (k : ℂ)) *
          cosetTheta k m z := by
    rw [← (zmodProdIntEquivInt k).tsum_eq]
    have hcomp : Summable (fun p : ZMod k × ℤ ↦ term (zmodProdIntEquivInt k p)) :=
      (zmodProdIntEquivInt k).summable_iff.mpr hsummable_term
    rw [hcomp.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [cosetTheta_def, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hval : zmodProdIntEquivInt k (m, q) = (k : ℤ) * q + (m.val : ℤ) := rfl
    dsimp only [term]
    rw [hval]
    have hphase :
        Complex.exp (2 * Real.pi * Complex.I *
          ((j.val : ℂ) * (((k : ℤ) * q + (m.val : ℤ) : ℤ) : ℂ)) / (k : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((j.val * m.val : ℕ) : ℂ) / (k : ℂ)) := by
      have hexp_eq :
          2 * Real.pi * Complex.I *
              ((j.val : ℂ) * (((k : ℤ) * q + (m.val : ℤ) : ℤ) : ℂ)) / (k : ℂ) =
            2 * Real.pi * Complex.I * ((j.val * m.val : ℕ) : ℂ) / (k : ℂ) +
              (((j.val : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
        ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hphase]
    congr 2
    push_cast
    ring
  rw [hLHS, SchwartzMap.tsum_eq_tsum_dual_fourier, hcov, hRHS_dual, hsplit, ← mul_assoc]

/-- **Lemma 1** (`main.tex:388-426`) expressed in terms of the primitive additive character
`psiChar k (j * m) = exp(2π i j m / k)`. -/
theorem lemma1_cosetTheta_neg_inv_psiChar {k : ℕ} [NeZero k] (j : ZMod k) (z : ℍ) :
    cosetTheta k j (ModularGroup.S • z) =
      (Real.sqrt (k : ℝ) : ℂ)⁻¹ * ((z : ℂ) / Complex.I) ^ ((1 : ℂ) / 2) *
        ∑ m : ZMod k, psiChar k (j * m) * cosetTheta k m z := by
  rw [lemma1_cosetTheta_neg_inv]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← psiChar_apply_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end CosetThetaAndLemma1

section DualLatticeAndThetaSeries

/-- **Lemma 3** (`main.tex:470-484`): The dual lattice of the Construction A lattice
`Γ_C = (1 / √k) ρ⁻¹(C)` is the Construction A lattice `Γ_{C^⊥}` of the dual code. -/
theorem lemma3_dual_constructionALattice {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    ZLattice.dual (constructionALattice C) = constructionALattice (dualCode C) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hk0 : Real.sqrt (k : ℝ) ≠ 0 := hkpos.ne'
  have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  ext x
  rw [ZLattice.mem_dual, mem_constructionALattice_iff]
  constructor
  · intro hx
    have hv_exists : ∀ i : Fin n, ∃ m : ℤ, x.ofLp i * Real.sqrt (k : ℝ) = (m : ℝ) := by
      intro i
      let u : Fin n → ℤ := fun r ↦ (k : ℤ) * (Pi.single i (1 : ℤ) : Fin n → ℤ) r
      have hu : modKHom k n u = 0 := by
        ext r
        simp [u, modKHom_apply]
      have hy : (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n u ∈ constructionALattice C :=
        mem_constructionALattice_iff.mpr ⟨u, hu ▸ C.zero_mem, rfl⟩
      obtain ⟨m, hm⟩ := hx _ hy
      refine ⟨m, ?_⟩
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct] at hm
      have hdot : (intToEuclidean n u).ofLp ⬝ᵥ star x.ofLp = x.ofLp i * (k : ℝ) := by
        simp [dotProduct, star_trivial, u, intToEuclidean_apply, Pi.single_apply, mul_comm]
      rw [hdot] at hm
      calc
        x.ofLp i * Real.sqrt (k : ℝ)
          = (Real.sqrt (k : ℝ))⁻¹ * (x.ofLp i * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ))) := by
            field_simp
        _ = (Real.sqrt (k : ℝ))⁻¹ * (x.ofLp i * (k : ℝ)) := by rw [hsq]
        _ = (m : ℝ) := hm
    choose v hv using hv_exists
    have hxv : (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n v = x := by
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply, ← hv i, mul_comm (x.ofLp i) _,
        inv_mul_cancel_left₀ hk0]
    refine ⟨v, mem_dualCode.mpr fun c hc ↦ ?_, hxv⟩
    let u : Fin n → ℤ := fun i ↦ ((c i).val : ℤ)
    have hu : modKHom k n u = c := by
      ext i
      simp [u, modKHom_apply]
    have hy : (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n u ∈ constructionALattice C :=
      mem_constructionALattice_iff.mpr ⟨u, hu ▸ hc, rfl⟩
    obtain ⟨m, hm⟩ := hx _ hy
    rw [← hxv, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct] at hm
    have hdot : (intToEuclidean n u).ofLp ⬝ᵥ star (intToEuclidean n v).ofLp =
        ((v ⬝ᵥ u : ℤ) : ℝ) := by
      simp only [dotProduct, star_trivial, intToEuclidean_apply, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot, ← mul_assoc, ← mul_inv, hsq] at hm
    have hdvd : (k : ℤ) ∣ v ⬝ᵥ u := by
      refine ⟨m, ?_⟩
      have hR : ((v ⬝ᵥ u : ℤ) : ℝ) = (k : ℝ) * (m : ℝ) := by
        rw [← hm, mul_inv_cancel_left₀ hk0R]
      exact_mod_cast hR
    have hcast : ((v ⬝ᵥ u : ℤ) : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    calc
      codeInner c (modKHom k n v)
        = codeInner (modKHom k n v) c := codeInner_comm c (modKHom k n v)
      _ = ((v ⬝ᵥ u : ℤ) : ZMod k) := by
        rw [← hu]
        simp [codeInner_def, dotProduct, modKHom_apply]
      _ = 0 := hcast
  · rintro ⟨v, hv, rfl⟩ y hy
    obtain ⟨u, hu, rfl⟩ := mem_constructionALattice_iff.mp hy
    have hinner : codeInner (modKHom k n u) (modKHom k n v) = 0 :=
      mem_dualCode.mp hv (modKHom k n u) hu
    have hdvd : (k : ℤ) ∣ v ⬝ᵥ u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [codeInner_def, dotProduct, modKHom_apply, mul_comm] using hinner
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : (intToEuclidean n u).ofLp ⬝ᵥ star (intToEuclidean n v).ofLp =
        ((v ⬝ᵥ u : ℤ) : ℝ) := by
      simp only [dotProduct, star_trivial, intToEuclidean_apply, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot, ← mul_assoc, ← mul_inv, hsq, hm]
    push_cast
    exact inv_mul_cancel_left₀ hk0R _

/-- **Theorem 1** (`main.tex:90-94, 488-516`): The theta series of the Construction A lattice
`Γ_C` equals the complete weight enumerator `W_C` evaluated at `(A_0(z), ..., A_{k-1}(z))`. -/
theorem theorem1_thetaSeries_constructionALattice {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    ZLattice.thetaSeries (constructionALattice C) z =
      completeWeightEnum C (fun j ↦ cosetTheta k j z) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hk0 : Real.sqrt (k : ℝ) ≠ 0 := hkpos.ne'
  have hsqR : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  let sC := (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset
  let liftVec : sC × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun p ↦
    (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n (fun i ↦ ((p.1.1 i).val : ℤ) + (k : ℤ) * p.2 i)
  have hmem (p : sC × (Fin n → ℤ)) : liftVec p ∈ constructionALattice C := by
    refine mem_constructionALattice_iff.mpr
      ⟨fun i ↦ ((p.1.1 i).val : ℤ) + (k : ℤ) * p.2 i, ?_, rfl⟩
    have hmod : modKHom k n (fun i ↦ ((p.1.1 i).val : ℤ) + (k : ℤ) * p.2 i) = p.1.1 := by
      ext i
      simp [modKHom_apply]
    rw [hmod]
    exact (Set.Finite.mem_toFinset _).mp p.1.2
  let e : sC × (Fin n → ℤ) ≃ constructionALattice C :=
    Equiv.ofBijective (fun p ↦ ⟨liftVec p, hmem p⟩)
      ⟨by
        rintro ⟨⟨c₁, hc₁⟩, q₁⟩ ⟨⟨c₂, hc₂⟩, q₂⟩ h
        have hvec : liftVec (⟨c₁, hc₁⟩, q₁) = liftVec (⟨c₂, hc₂⟩, q₂) := congrArg Subtype.val h
        have hint : intToEuclidean n (fun i ↦ ((c₁ i).val : ℤ) + (k : ℤ) * q₁ i) =
            intToEuclidean n (fun i ↦ ((c₂ i).val : ℤ) + (k : ℤ) * q₂ i) :=
          smul_right_injective _ (inv_ne_zero hk0) hvec
        have hfun := intToEuclidean_injective n hint
        have hc : c₁ = c₂ := by
          ext i
          have hi := congr_arg (fun a : ℤ ↦ (a : ZMod k)) (congrFun hfun i)
          simpa using hi
        subst hc
        have hq : q₁ = q₂ := by
          ext i
          have hi := congrFun hfun i
          have hkZ : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
          exact mul_left_cancel₀ hkZ (add_left_cancel hi)
        subst hq
        rfl,
       by
        rintro ⟨x, hx⟩
        obtain ⟨c, hc, q, hq⟩ := mem_constructionALattice_iff_exists_codeword_add.mp hx
        refine ⟨(⟨c, (Set.Finite.mem_toFinset _).mpr hc⟩, q), Subtype.ext hq⟩⟩
  have hnorm (c : Fin n → ZMod k) (q : Fin n → ℤ) :
      ‖(Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n (fun i ↦ ((c i).val : ℤ) + (k : ℤ) * q i)‖ ^ 2 =
        ∑ i : Fin n, (((k : ℤ) * q i + ((c i).val : ℤ) : ℝ) ^ 2) / (k : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    have hdot :
        (intToEuclidean n (fun i ↦ ((c i).val : ℤ) + (k : ℤ) * q i)).ofLp ⬝ᵥ
          star (intToEuclidean n (fun i ↦ ((c i).val : ℤ) + (k : ℤ) * q i)).ofLp =
          ∑ i : Fin n, (((k : ℤ) * q i + ((c i).val : ℤ) : ℝ) ^ 2) := by
      simp only [dotProduct, star_trivial, intToEuclidean_apply, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot, ← mul_assoc, ← mul_inv, hsqR, inv_mul_eq_div, Finset.sum_div]
  let f (c : Fin n → ZMod k) (i : Fin n) (m : ℤ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * (z : ℂ) *
      (((k : ℤ) * m + ((c i).val : ℤ)) : ℂ) ^ 2 / (k : ℂ))
  have hterm (p : sC × (Fin n → ℤ)) :
      Complex.exp (Real.pi * Complex.I * (‖(e p : EuclideanSpace ℝ (Fin n))‖ ^ 2 : ℝ) * (z : ℂ)) =
        ∏ i : Fin n, f p.1.1 i (p.2 i) := by
    change Complex.exp (Real.pi * Complex.I * (‖liftVec p‖ ^ 2 : ℝ) * (z : ℂ)) = _
    dsimp only [liftVec, f]
    rw [hnorm]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  have hsummable_prod (c : Fin n → ZMod k) :
      Summable fun q : Fin n → ℤ ↦ ∏ i : Fin n, f c i (q i) :=
    (TauCeti.summable_norm_prod_of_summable_norm fun i ↦ summable_norm_cosetTheta (c i) z).of_norm
  have hhas_fiber (c₀ : sC) :
      HasSum (fun p : sC × (Fin n → ℤ) ↦ if p.1 = c₀ then ∏ i : Fin n, f p.1.1 i (p.2 i) else 0)
        (∑' q : Fin n → ℤ, ∏ i : Fin n, f c₀.1 i (q i)) := by
    let ι : (Fin n → ℤ) → sC × (Fin n → ℤ) := fun q ↦ (c₀, q)
    have hι : Function.Injective ι := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hι.hasSum_iff]
    · simpa [ι, Function.comp_def] using (hsummable_prod c₀.1).hasSum
    · rintro ⟨c, q⟩ hnot
      have hne : c ≠ c₀ := fun h ↦ hnot ⟨q, Prod.ext h.symm rfl⟩
      simp [hne]
  have hhas_all :
      HasSum (fun p : sC × (Fin n → ℤ) ↦ ∏ i : Fin n, f p.1.1 i (p.2 i))
        (∑ c : sC, ∑' q : Fin n → ℤ, ∏ i : Fin n, f c.1 i (q i)) := by
    have hsum := hasSum_sum (s := (Finset.univ : Finset sC))
      (f := fun (c₀ : sC) (p : sC × (Fin n → ℤ)) ↦
        if p.1 = c₀ then ∏ i : Fin n, f p.1.1 i (p.2 i) else 0)
      fun c₀ _ ↦ hhas_fiber c₀
    refine hsum.congr_fun fun p ↦ ?_
    simp
  calc
    ZLattice.thetaSeries (constructionALattice C) z
      = ∑' ℓ : constructionALattice C,
          Complex.exp (Real.pi * Complex.I * (‖(ℓ : EuclideanSpace ℝ (Fin n))‖ ^ 2 : ℝ) *
            (z : ℂ)) := ZLattice.thetaSeries_apply _ z
    _ = ∑' p : sC × (Fin n → ℤ), ∏ i : Fin n, f p.1.1 i (p.2 i) := by
        rw [← e.tsum_eq]
        exact tsum_congr hterm
    _ = ∑ c : sC, ∑' q : Fin n → ℤ, ∏ i : Fin n, f c.1 i (q i) := hhas_all.tsum_eq
    _ = ∑ c ∈ sC, ∑' q : Fin n → ℤ, ∏ i : Fin n, f c i (q i) :=
        Finset.sum_coe_sort sC (fun c ↦ ∑' q : Fin n → ℤ, ∏ i : Fin n, f c i (q i))
    _ = ∑ c ∈ sC, ∏ i : Fin n, cosetTheta k (c i) z := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← TauCeti.prod_tsum_of_summable_norm fun i ↦ summable_norm_cosetTheta (c i) z]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [cosetTheta_def]
    _ = completeWeightEnum C (fun j ↦ cosetTheta k j z) := by
        rw [completeWeightEnum_def]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := c) (f := fun i ↦ cosetTheta k (c i) z) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hconst :
            ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i = j), cosetTheta k (c i) z =
              ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ c i = j), cosetTheta k j z := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi]
        rw [hconst, Finset.prod_const, symbolWeight_def]

end DualLatticeAndThetaSeries

section MacWilliams1D

/-- **Theorem 2** (`main.tex:96-99, 518-540`): The complete weight enumerator MacWilliams identity
evaluated at the 1-dimensional coset theta functions `A_0(z), ..., A_{k-1}(z)`:
`W_{C^⊥}(A_0(z), ..., A_{k-1}(z)) = |C|⁻¹ W_C(∑_j A_j(z), ..., ∑_j exp(2π i (k-1) j / k) A_j(z))`.
-/
theorem theorem2_completeWeightEnum_macWilliams {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    completeWeightEnum (dualCode C) (fun j ↦ cosetTheta k j z) =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (fun m ↦
          ∑ j : ZMod k,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
              cosetTheta k j z) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hsqrt_ne : (Real.sqrt (k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  have hcard_pos : 0 < Nat.card C := by
    let _ : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨0, C.zero_mem⟩⟩
  have hcard_ne : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hzI_ne : (z : ℂ) / Complex.I ≠ 0 := div_ne_zero z.ne_zero Complex.I_ne_zero
  have hcov_pos : 0 < ZLattice.covolume (constructionALattice C) :=
    ZLattice.covolume_pos (constructionALattice C) MeasureTheory.volume
  have hcov_ne : (ZLattice.covolume (constructionALattice C) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hcov_pos.ne'
  have hcov_eq :
      (ZLattice.covolume (constructionALattice C) : ℂ)⁻¹ =
        (Nat.card C : ℂ) * ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ := by
    have hcovR := covolume_constructionALattice C
    have hcovC :
        (ZLattice.covolume (constructionALattice C) : ℂ) * (Nat.card C : ℂ) =
          (Real.sqrt (k : ℝ) : ℂ) ^ n := by
      exact_mod_cast hcovR
    refine mul_left_cancel₀ hcov_ne ?_
    calc
      (ZLattice.covolume (constructionALattice C) : ℂ) *
          (ZLattice.covolume (constructionALattice C) : ℂ)⁻¹
        = (1 : ℂ) := mul_inv_cancel₀ hcov_ne
      _ = (Real.sqrt (k : ℝ) : ℂ) ^ n * ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ :=
            (mul_inv_cancel₀ (pow_ne_zero n hsqrt_ne)).symm
      _ = ((ZLattice.covolume (constructionALattice C) : ℂ) * (Nat.card C : ℂ)) *
            ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ := by rw [hcovC]
      _ = (ZLattice.covolume (constructionALattice C) : ℂ) *
            ((Nat.card C : ℂ) * ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹) := by ring
  let B : ZMod k → ℂ := fun m ↦
    ∑ j : ZMod k,
      Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
        cosetTheta k j z
  let α : ℂ := (Real.sqrt (k : ℝ) : ℂ)⁻¹ * ((z : ℂ) / Complex.I) ^ ((1 : ℂ) / 2)
  have hα_pow :
      α ^ n = ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ * ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) := by
    dsimp only [α]
    rw [mul_pow, inv_pow, ← Complex.cpow_nat_mul]
    congr 2
    ring
  have hLHS :
      completeWeightEnum C (fun m ↦ cosetTheta k m (ModularGroup.S • z)) =
        ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ * ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
          completeWeightEnum C B := by
    have hfun :
        (fun m : ZMod k ↦ cosetTheta k m (ModularGroup.S • z)) = fun m : ZMod k ↦ α * B m := by
      ext m
      rw [lemma1_cosetTheta_neg_inv]
    rw [hfun, completeWeightEnum_homog, hα_pow]
  have hRHS :
      completeWeightEnum C (fun m ↦ cosetTheta k m (ModularGroup.S • z)) =
        ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ * ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
          ((Nat.card C : ℂ) * completeWeightEnum (dualCode C) (fun j ↦ cosetTheta k j z)) := by
    rw [← theorem1_thetaSeries_constructionALattice C (ModularGroup.S • z),
      prop3_thetaSeries_neg_inv C z, lemma3_dual_constructionALattice C,
      theorem1_thetaSeries_constructionALattice (dualCode C) z, hcov_eq]
    ring
  have hcommon :
      ((Real.sqrt (k : ℝ) : ℂ) ^ n)⁻¹ * ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero n hsqrt_ne))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hzI_ne))
  have hcancel :
      (Nat.card C : ℂ) * completeWeightEnum (dualCode C) (fun j ↦ cosetTheta k j z) =
        completeWeightEnum C B :=
    mul_left_cancel₀ hcommon (hRHS.symm.trans hLHS)
  exact (eq_inv_mul_iff_mul_eq₀ hcard_ne).mpr hcancel

/-- **Theorem 2** (`main.tex:96-99, 518-540`) expressed in terms of `psiChar k (m * j)`. -/
theorem theorem2_completeWeightEnum_macWilliams_psiChar {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    completeWeightEnum (dualCode C) (fun j ↦ cosetTheta k j z) =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (fun m ↦ ∑ j : ZMod k, psiChar k (m * j) * cosetTheta k j z) := by
  rw [theorem2_completeWeightEnum_macWilliams]
  congr 2
  ext m
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← psiChar_apply_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- **Corollary 1** (`main.tex:542-557`): For a `k`-ary self-dual code `C ⊆ (ZMod k)^n`, the
complete weight enumerator evaluated at `(A_0(z), ..., A_{k-1}(z))` is invariant under the
normalized discrete Fourier matrix `k^(-1/2) (exp(2π i m j / k))`. -/
theorem corollary1_selfDual_completeWeightEnum {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (hC : IsSelfDual C) (z : ℍ) :
    completeWeightEnum C (fun j ↦ cosetTheta k j z) =
      completeWeightEnum C (fun m ↦
        (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
          ∑ j : ZMod k,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
              cosetTheta k j z) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hcard_pos : 0 < (Nat.card C : ℝ) := by
    have : Nonempty C := ⟨⟨0, C.zero_mem⟩⟩
    exact_mod_cast Nat.card_pos (α := C)
  have hsq : (Nat.card C : ℝ) ^ 2 = ((Real.sqrt (k : ℝ)) ^ n) ^ 2 := by
    calc
      (Nat.card C : ℝ) ^ 2 = (k : ℝ) ^ n := by exact_mod_cast hC.card_sq
      _ = (Real.sqrt (k : ℝ) ^ 2) ^ n := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
      _ = ((Real.sqrt (k : ℝ)) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
  have hcardR : (Nat.card C : ℝ) = (Real.sqrt (k : ℝ)) ^ n :=
    (sq_eq_sq₀ hcard_pos.le (by positivity)).mp hsq
  have hcardC : (Nat.card C : ℂ) = (Real.sqrt (k : ℝ) : ℂ) ^ n := by
    exact_mod_cast hcardR
  have hdual : dualCode C = C := hC.euclideanDual_eq
  calc
    completeWeightEnum C (fun j ↦ cosetTheta k j z)
      = completeWeightEnum (dualCode C) (fun j ↦ cosetTheta k j z) := by rw [hdual]
    _ = (Nat.card C : ℂ)⁻¹ *
          completeWeightEnum C (fun m ↦
            ∑ j : ZMod k,
              Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
                cosetTheta k j z) := theorem2_completeWeightEnum_macWilliams C z
    _ = ((Real.sqrt (k : ℝ) : ℂ)⁻¹) ^ n *
          completeWeightEnum C (fun m ↦
            ∑ j : ZMod k,
              Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
                cosetTheta k j z) := by
        rw [hcardC, inv_pow]
    _ = completeWeightEnum C (fun m ↦
          (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
            ∑ j : ZMod k,
              Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
                cosetTheta k j z) :=
        (completeWeightEnum_homog C _ _).symm

end MacWilliams1D

end Papers.arxiv_2504_12604
