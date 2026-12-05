module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Hao Xu, Chongjun Ouyang,
   Qiuyun Zou, Hongwen Yang, "Uplink Sum Rate Maximization for Pinching Antenna-Assisted
   Multiuser MISO", arXiv:2504.16577 (v1), https://arxiv.org/abs/2504.16577v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.NonlinearProgramming.FractionalProgramming
public import Papers.arxiv_2504_16577.SystemModel

/-!
# Fractional Programming Reformulations and Matrix Bounds for Uplink PASS

This module formalizes rank-one Woodbury updates, Loewner monotonicity and sum-rate upper
bounds (`sumRateUpperBound`), Section III-A Lemma 1 (`\label{Lemma1}`, Eqs. 6–7), and
Section III-A Lemma 2 (`\label{Lemma2}`, Eqs. 8–9) of Jiarui Zhang, Hao Xu, Chongjun Ouyang,
Qiuyun Zou, and Hongwen Yang, *"Uplink Sum-Rate Maximization for Pinching Antenna-Assisted
Multiuser MISO Communications"*, arXiv:2504.16577v1, under standard Lean axioms.

* **Section 1**: Rank-one Sherman-Morrison (`inv_add_rankOneChannel_eq`), scalar Woodbury,
  `hermitian_completion_of_square`, Loewner monotonicity (`quadInvTerm_add_posSemidef_le`),
  and SIC/nSIC rate bounds (`sumRateUpperBound`).
* **Section 2 (Lemma 1)**: `sicMseTerm`, `optimalAlpha`, `f1Term`, `f1Objective`, bridge
  `f1Objective_eq_lagrangianDualObj`, stationarity, and $\alpha_m > 0$ / $\alpha_m \ge 0$
  equivalences (`lemma1_problem_equivalence_pos`, `sSup_f1Objective_pos_eq_sSup_sumRateSic`).
* **Section 3 (Lemma 2)**: `f2QuadTerm`, `f2Objective`, `optimalBeta`, quadratic equivalences,
  `sSup_f2Objective_pos_eq_sSup_sumRateSic`, and `psic_p2_problem_equivalence{_pos}`.

## Notation normalizations

Eq. (6a) prints $\log(1 + \alpha_k)$ instead of $\log(1 + \alpha_m)$; `f1Objective` sums over
$m$. In Eq. (6b), `AdmissiblePass P` guarantees $p_m^\star = P_{\max} > 0$ and
$\alpha_m^\dagger > 0$ at maximizers of $\mathcal{P}_{\mathrm{sic}}$, yielding both the literal
$\alpha_m > 0$ equivalences and the extended $\alpha_m \ge 0$ equivalences.
-/

public section

namespace Optimization.FractionalProgramming

open scoped BigOperators

/-- Lagrangian dual objective for sum-of-logs fractional programming. -/
noncomputable def lagrangianDualObj {ι : Type*} [Fintype ι] (w a b γ : ι → ℝ) : ℝ :=
  (∑ m : ι, w m * Real.log (1 + γ m)) - (∑ m : ι, w m * γ m) +
    ∑ m : ι, w m * (1 + γ m) * a m / (a m + b m)

/-- Definitional unfolding of `lagrangianDualObj`. -/
theorem lagrangianDualObj_def {ι : Type*} [Fintype ι] (w a b γ : ι → ℝ) :
    lagrangianDualObj w a b γ =
      (∑ m : ι, w m * Real.log (1 + γ m)) - (∑ m : ι, w m * γ m) +
        ∑ m : ι, w m * (1 + γ m) * a m / (a m + b m) := by rfl

private theorem lagrangianDualTerm_eq (w a b γ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hγ : -1 < γ) :
    w * Real.log (1 + γ) - w * γ + w * (1 + γ) * a / (a + b) - w * Real.log (1 + a / b) =
      w * (Real.log ((1 + γ) / (1 + a / b)) - ((1 + γ) / (1 + a / b) - 1)) := by
  have hab : 0 < a + b := by linarith
  have h1r : 0 < 1 + a / b := by positivity
  have h1γ : 0 < 1 + γ := by linarith
  have hlog : Real.log ((1 + γ) / (1 + a / b)) = Real.log (1 + γ) - Real.log (1 + a / b) :=
    Real.log_div h1γ.ne' h1r.ne'
  rw [hlog]
  have halg : -γ + (1 + γ) * a / (a + b) = -((1 + γ) / (1 + a / b) - 1) := by
    field_simp [hab.ne', hb.ne', h1r.ne']
    ring
  linear_combination w * halg

/-- Equality at optimal auxiliary variables `γ m = a m / b m`. -/
theorem lagrangianDualObj_eq_of_eq {ι : Type*} [Fintype ι] (w : ι → ℝ) {a b γ : ι → ℝ}
    (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 < b m) (hγ : ∀ m, γ m = a m / b m) :
    lagrangianDualObj w a b γ = ∑ m : ι, w m * Real.log (1 + a m / b m) := by
  rw [lagrangianDualObj_def]
  have hsum : ∑ m : ι, (w m * Real.log (1 + γ m) - w m * γ m +
        w m * (1 + γ m) * a m / (a m + b m)) =
      ∑ m : ι, w m * Real.log (1 + a m / b m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hγm : -1 < γ m := by rw [hγ m]; have := div_nonneg (ha m) (hb m).le; linarith
    have heq := lagrangianDualTerm_eq (w m) (a m) (b m) (γ m) (ha m) (hb m) hγm
    have hdiv : (1 + γ m) / (1 + a m / b m) = 1 := by
      rw [hγ m]
      have h1r : 0 < 1 + a m / b m := by have := div_nonneg (ha m) (hb m).le; positivity
      exact div_self h1r.ne'
    rw [hdiv, Real.log_one, sub_self, sub_self, mul_zero, sub_eq_zero] at heq
    exact heq
  rw [← hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Upper bound on `lagrangianDualObj` for `γ m > -1`. -/
theorem lagrangianDualObj_le {ι : Type*} [Fintype ι] {w a b γ : ι → ℝ}
    (hw : ∀ m, 0 ≤ w m) (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 < b m) (hγ : ∀ m, -1 < γ m) :
    lagrangianDualObj w a b γ ≤ ∑ m : ι, w m * Real.log (1 + a m / b m) := by
  rw [lagrangianDualObj_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have heq := lagrangianDualTerm_eq (w m) (a m) (b m) (γ m) (ha m) (hb m) (hγ m)
  have hx : 0 < (1 + γ m) / (1 + a m / b m) :=
    div_pos (by linarith [hγ m]) (by have := div_nonneg (ha m) (hb m).le; positivity)
  have hlog : Real.log ((1 + γ m) / (1 + a m / b m)) ≤ (1 + γ m) / (1 + a m / b m) - 1 := by
    linarith [Real.add_one_le_exp (Real.log ((1 + γ m) / (1 + a m / b m))), Real.exp_log hx]
  have hle : w m * (Real.log ((1 + γ m) / (1 + a m / b m)) -
      ((1 + γ m) / (1 + a m / b m) - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw m) (sub_nonpos.mpr hlog)
  linarith

/-- Equality characterization for `lagrangianDualObj` when `γ m > -1`. -/
theorem lagrangianDualObj_eq_iff {ι : Type*} [Fintype ι] {w a b γ : ι → ℝ}
    (hw : ∀ m, 0 ≤ w m) (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 < b m) (hγ : ∀ m, -1 < γ m) :
    lagrangianDualObj w a b γ = ∑ m : ι, w m * Real.log (1 + a m / b m) ↔
      ∀ m, 0 < w m → γ m = a m / b m := by
  have hterm_le : ∀ m : ι, w m * Real.log (1 + γ m) - w m * γ m +
      w m * (1 + γ m) * a m / (a m + b m) ≤ w m * Real.log (1 + a m / b m) := by
    intro m
    have heq := lagrangianDualTerm_eq (w m) (a m) (b m) (γ m) (ha m) (hb m) (hγ m)
    have hx : 0 < (1 + γ m) / (1 + a m / b m) :=
      div_pos (by linarith [hγ m]) (by have := div_nonneg (ha m) (hb m).le; positivity)
    have hlog : Real.log ((1 + γ m) / (1 + a m / b m)) ≤ (1 + γ m) / (1 + a m / b m) - 1 := by
      linarith [Real.add_one_le_exp (Real.log ((1 + γ m) / (1 + a m / b m))), Real.exp_log hx]
    have hle : w m * (Real.log ((1 + γ m) / (1 + a m / b m)) -
        ((1 + γ m) / (1 + a m / b m) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw m) (sub_nonpos.mpr hlog)
    linarith
  rw [lagrangianDualObj_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_eq_sum_iff_of_le (fun m _ ↦ hterm_le m)]
  refine ⟨fun h m hwm ↦ ?_, fun h m _ ↦ ?_⟩
  · have hm := h m (Finset.mem_univ m)
    have heq := lagrangianDualTerm_eq (w m) (a m) (b m) (γ m) (ha m) (hb m) (hγ m)
    rw [hm, sub_self] at heq
    have hzero : Real.log ((1 + γ m) / (1 + a m / b m)) -
        ((1 + γ m) / (1 + a m / b m) - 1) = 0 :=
      (mul_eq_zero.mp heq.symm).resolve_left hwm.ne'
    have hx : 0 < (1 + γ m) / (1 + a m / b m) :=
      div_pos (by linarith [hγ m]) (by have := div_nonneg (ha m) (hb m).le; positivity)
    have hlog0 : Real.log ((1 + γ m) / (1 + a m / b m)) = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      rw [Real.exp_log hx] at hlt
      linarith
    have hx1 : (1 + γ m) / (1 + a m / b m) = 1 := by
      rw [← Real.exp_log hx, hlog0, Real.exp_zero]
    have h1r : 0 < 1 + a m / b m := by have := div_nonneg (ha m) (hb m).le; positivity
    rw [div_eq_one_iff_eq h1r.ne'] at hx1
    linarith
  · rcases eq_or_lt_of_le (hw m) with hw0 | hwm
    · simp [← hw0]
    · have hγm := h m hwm
      have heq := lagrangianDualTerm_eq (w m) (a m) (b m) (γ m) (ha m) (hb m) (hγ m)
      have hdiv : (1 + γ m) / (1 + a m / b m) = 1 := by
        rw [hγm]
        have h1r : 0 < 1 + a m / b m := by have := div_nonneg (ha m) (hb m).le; positivity
        exact div_self h1r.ne'
      rw [hdiv, Real.log_one, sub_self, sub_self, mul_zero, sub_eq_zero] at heq
      exact heq

end Optimization.FractionalProgramming

namespace Papers.arxiv_2504_16577

open Matrix Complex
open scoped BigOperators ComplexOrder Matrix

variable {N M : ℕ}

/-! ### Section 1: Sherman-Morrison Rank-One Update & Loewner / Upper-Bound Matrix Lemmas -/

/-- Adding a nonnegative multiple of $\mathbf{g}\mathbf{g}^{\mathsf{H}}$ preserves `PosDef`. -/
theorem posDef_add_smul_rankOneChannel {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    {pm : ℝ} (hpm : 0 ≤ pm) (g : Fin N → ℂ) : (J + (pm : ℂ) • rankOneChannel g).PosDef :=
  hJ.add_posSemidef ((rankOneChannel_posSemidef g).smul
    (Complex.nonneg_iff.mpr ⟨hpm, (Complex.ofReal_im pm).symm⟩))

private theorem posDef_mulVec_inv_mulVec {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    (v : Fin N → ℂ) : J *ᵥ (J⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J
    ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit), Matrix.one_mulVec]

private theorem star_mulVec_dotProduct {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (u v : Fin N → ℂ) : star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

/-- Rank-one inverse update for $(\mathbf{J} + p_m \mathbf{g}\mathbf{g}^{\mathsf{H}})^{-1}$. -/
theorem inv_add_rankOneChannel_eq {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    {pm : ℝ} (hpm : 0 ≤ pm) (g : Fin N → ℂ) :
    (J + (pm : ℂ) • rankOneChannel g)⁻¹ = J⁻¹ - ((pm / (1 + pm * quadInvTerm J g) : ℝ) : ℂ) •
      Matrix.vecMulVec (J⁻¹ *ᵥ g) (star (J⁻¹ *ᵥ g)) := by
  have hden : 0 < 1 + pm * quadInvTerm J g := by
    linarith [mul_nonneg hpm (quadInvTerm_nonneg hJ.posSemidef g)]
  have hdot : star g ⬝ᵥ (J⁻¹ *ᵥ g) = (quadInvTerm J g : ℂ) :=
    (coe_quadInvTerm_eq hJ.isHermitian g).symm
  rw [rankOneChannel_def, Matrix.sherman_morrison_inv_add_smul_vecMulVec hJ.isUnit (pm : ℂ)
    (by rw [hdot]; exact_mod_cast hden.ne'), hdot, Matrix.star_mulVec, hJ.inv.isHermitian.eq]
  congr 1; congr 1; push_cast; rfl

/-- Power-weighted scalar quadratic-form Woodbury identity. -/
theorem quadInvTerm_add_rankOneChannel {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    {pm : ℝ} (hpm : 0 ≤ pm) (g : Fin N → ℂ) :
    pm * quadInvTerm (J + (pm : ℂ) • rankOneChannel g) g =
      (pm * quadInvTerm J g) / (1 + pm * quadInvTerm J g) := by
  have hne : 1 + pm * quadInvTerm J g ≠ 0 :=
    (by linarith [mul_nonneg hpm (quadInvTerm_nonneg hJ.posSemidef g)] :
      0 < 1 + pm * quadInvTerm J g).ne'
  have hdot1 : star g ⬝ᵥ (J⁻¹ *ᵥ g) = (quadInvTerm J g : ℂ) :=
    (coe_quadInvTerm_eq hJ.isHermitian g).symm
  have hdot2 : star (J⁻¹ *ᵥ g) ⬝ᵥ g = (quadInvTerm J g : ℂ) := by
    rw [star_mulVec_dotProduct hJ.inv.isHermitian g g, hdot1]
  have hreal : quadInvTerm J g - (pm / (1 + pm * quadInvTerm J g)) *
      (quadInvTerm J g * quadInvTerm J g) = quadInvTerm J g / (1 + pm * quadInvTerm J g) := by
    rw [eq_div_iff hne, sub_mul, mul_right_comm _ (quadInvTerm J g * quadInvTerm J g),
      div_mul_cancel₀ _ hne]; ring
  rw [quadInvTerm_def, inv_add_rankOneChannel_eq hJ hpm g, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← rankOneChannel_def, rankOneChannel_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hdot1, hdot2, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, hreal, mul_div_assoc]

/-- Positive-definite linear system equivalence $\mathbf{K}\bm{\beta} = c\mathbf{g}$. -/
theorem posDef_mulVec_eq_smul_iff {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosDef)
    (c : ℝ) (g β : Fin N → ℂ) : K *ᵥ β = (c : ℂ) • g ↔ β = (c : ℂ) • (K⁻¹ *ᵥ g) := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hK g]⟩
  rw [← Matrix.one_mulVec β, ← Matrix.nonsing_inv_mul K
    ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit), ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_smul]

/-- Vanishing criterion for the Hermitian quadratic form of $\mathbf{K} \succ 0$. -/
theorem posDef_quadForm_eq_zero_iff {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosDef)
    (v : Fin N → ℂ) : (star v ⬝ᵥ K *ᵥ v).re = 0 ↔ v = 0 :=
  ⟨fun hzero ↦ by by_contra hv; linarith [quadForm_re_pos hK hv], by rintro rfl; simp⟩

/-- Hermitian completion-of-the-square identity for positive definite $\mathbf{K}$. -/
theorem hermitian_completion_of_square {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosDef)
    (s : ℝ) (g β : Fin N → ℂ) :
    2 * s * (star β ⬝ᵥ g).re - (star β ⬝ᵥ K *ᵥ β).re = s ^ 2 * quadInvTerm K g -
      (star (β - (s : ℂ) • (K⁻¹ *ᵥ g)) ⬝ᵥ K *ᵥ (β - (s : ℂ) • (K⁻¹ *ᵥ g))).re := by
  let βStar : Fin N → ℂ := (s : ℂ) • (K⁻¹ *ᵥ g)
  have hKβ : K *ᵥ βStar = (s : ℂ) • g := by rw [Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hK g]
  have h2 : (star β ⬝ᵥ K *ᵥ βStar).re = s * (star β ⬝ᵥ g).re := by
    rw [hKβ, dotProduct_smul, smul_eq_mul]; simp
  have h3 : (star βStar ⬝ᵥ K *ᵥ β).re = s * (star β ⬝ᵥ g).re := by
    rw [← show star (star β ⬝ᵥ K *ᵥ βStar) = star βStar ⬝ᵥ K *ᵥ β by
      rw [star_dotProduct, star_star, Matrix.star_mulVec, hK.isHermitian.eq,
        Matrix.dotProduct_mulVec], Complex.star_def, Complex.conj_re, h2]
  have h4 : (star βStar ⬝ᵥ K *ᵥ βStar).re = s ^ 2 * quadInvTerm K g := by
    rw [hKβ, show star βStar = (s : ℂ) • star (K⁻¹ *ᵥ g) by ext i; simp [βStar], smul_dotProduct,
      dotProduct_smul, star_mulVec_dotProduct hK.inv.isHermitian g g, smul_eq_mul, smul_eq_mul]
    simp [quadInvTerm_def]; ring
  change 2 * s * (star β ⬝ᵥ g).re - (star β ⬝ᵥ K *ᵥ β).re =
    s ^ 2 * quadInvTerm K g - (star (β - βStar) ⬝ᵥ K *ᵥ (β - βStar)).re
  rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [Complex.sub_re, h2, h3, h4]; ring

/-- Variational upper bound on `quadInvTerm K g`. -/
theorem two_re_sub_quadForm_le_quadInvTerm {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosDef)
    (g β : Fin N → ℂ) : 2 * (star β ⬝ᵥ g).re - (star β ⬝ᵥ K *ᵥ β).re ≤ quadInvTerm K g := by
  have h := hermitian_completion_of_square hK 1 g β
  simp only [mul_one, one_pow, one_mul, Complex.ofReal_one, one_smul] at h
  linarith [quadForm_re_nonneg hK.posSemidef (β - K⁻¹ *ᵥ g)]

/-- Attaining the variational maximum of `quadInvTerm` at $\mathbf{K}^{-1}\mathbf{g}$. -/
theorem two_re_sub_quadForm_at_inv_mulVec {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosDef)
    (g : Fin N → ℂ) : 2 * (star (K⁻¹ *ᵥ g) ⬝ᵥ g).re -
      (star (K⁻¹ *ᵥ g) ⬝ᵥ K *ᵥ (K⁻¹ *ᵥ g)).re = quadInvTerm K g := by
  simpa only [mul_one, one_pow, one_mul, Complex.ofReal_one, one_smul, sub_self,
    Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re, sub_zero] using
    hermitian_completion_of_square hK 1 g (K⁻¹ *ᵥ g)

/-- Loewner antitonicity: `quadInvTerm (J + Δ) g ≤ quadInvTerm J g`. -/
theorem quadInvTerm_add_posSemidef_le {J Δ : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    (hΔ : Δ.PosSemidef) (g : Fin N → ℂ) : quadInvTerm (J + Δ) g ≤ quadInvTerm J g := by
  let β := (J + Δ)⁻¹ *ᵥ g
  have h1 := (two_re_sub_quadForm_at_inv_mulVec (hJ.add_posSemidef hΔ) g).symm
  have h2 : (star β ⬝ᵥ (J + Δ) *ᵥ β).re = (star β ⬝ᵥ J *ᵥ β).re + (star β ⬝ᵥ Δ *ᵥ β).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  linarith [quadForm_re_nonneg hΔ β, two_re_sub_quadForm_le_quadInvTerm hJ g β]

/-- Explicit valuation of `quadInvTerm` on $\sigma^2 \mathbf{I}_N$ when $\sigma > 0$. -/
theorem quadInvTerm_noiseMatrix_eq {σ : ℝ} (hσ : 0 < σ) (g : Fin N → ℂ) :
    quadInvTerm (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) g =
      (σ ^ 2)⁻¹ * ∑ n : Fin N, ‖g n‖ ^ 2 := by
  let K : Matrix (Fin N) (Fin N) ℂ := ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hK : K.PosDef :=
    Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hσ2, (Complex.ofReal_im (σ ^ 2)).symm⟩)
  let β : Fin N → ℂ := (((σ ^ 2)⁻¹ : ℝ) : ℂ) • g
  have hKβ : K *ᵥ β = ((1 : ℝ) : ℂ) • g := by
    ext n; simp only [K, β, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_one, one_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ2.ne']
  have hβ : β = K⁻¹ *ᵥ g := by simpa using (posDef_mulVec_eq_smul_iff hK 1 g β).mp hKβ
  have hval := two_re_sub_quadForm_at_inv_mulVec hK g
  rw [← hβ, hKβ, Complex.ofReal_one, one_smul] at hval
  have hdot : (star β ⬝ᵥ g).re = (σ ^ 2)⁻¹ * ∑ n : Fin N, ‖g n‖ ^ 2 := by
    rw [show star β ⬝ᵥ g = (((σ ^ 2)⁻¹ : ℝ) : ℂ) * (star g ⬝ᵥ g) by
      rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]]
    simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
  linarith

/-- Noise-only upper bound on `quadInvTerm (interferenceMatrix P xPa p S) g`. -/
theorem quadInvTerm_interferenceMatrix_le (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i)
    (g : Fin N → ℂ) :
    quadInvTerm (interferenceMatrix P xPa p S) g ≤ (P.sigma ^ 2)⁻¹ * ∑ n : Fin N, ‖g n‖ ^ 2 := by
  have hΔ : (∑ i ∈ S, (p i : ℂ) • rankOneChannel (effectiveChannel P xPa i)).PosSemidef :=
    Matrix.posSemidef_sum S fun i hi ↦ (rankOneChannel_posSemidef (effectiveChannel P xPa i)).smul
      (Complex.nonneg_iff.mpr ⟨hp i hi, (Complex.ofReal_im (p i)).symm⟩)
  have hK : (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul
      (Complex.pos_iff.mpr ⟨sq_pos_of_pos hsigma, (Complex.ofReal_im (P.sigma ^ 2)).symm⟩)
  rw [show interferenceMatrix P xPa p S =
      (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        ∑ i ∈ S, (p i : ℂ) • rankOneChannel (effectiveChannel P xPa i) by
      rw [interferenceMatrix_def]; abel, ← quadInvTerm_noiseMatrix_eq hsigma g]
  exact quadInvTerm_add_posSemidef_le hK hΔ g

/-- Whenever $d > 0$, each component $\|g_{m,n}\|^2$ is bounded above by $\eta / d^2$. -/
theorem norm_sq_effectiveChannel_le (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (m : Fin M) (n : Fin N) (hd : 0 < P.d) :
    ‖effectiveChannel P xPa m n‖ ^ 2 ≤ pathLossCoeff P / P.d ^ 2 := by
  rw [effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_unitChannel P xPa m n hd, mul_pow,
    Real.sq_sqrt (pathLossCoeff_nonneg P), inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (pathLossCoeff_nonneg P) (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le (le_userPaDist_of_nonneg P xPa m n hd.le) 2)

/-- Uniform upper bound on achievable sum-rates over feasible allocations. -/
noncomputable def sumRateUpperBound (P : UplinkPass N M) : ℝ :=
  (M : ℝ) * Real.log (1 + P.Pmax * ((N : ℝ) * (pathLossCoeff P / P.d ^ 2) / P.sigma ^ 2))
/-- Definitional unfolding of `sumRateUpperBound`. -/
theorem sumRateUpperBound_def (P : UplinkPass N M) : sumRateUpperBound P = (M : ℝ) *
    Real.log (1 + P.Pmax * ((N : ℝ) * (pathLossCoeff P / P.d ^ 2) / P.sigma ^ 2)) := by rfl

/-- Uniform SINR upper bound under MMSE-SIC for any feasible power allocation. -/
theorem sicSinr_le_upperBound (P : UplinkPass N M) (xPa : Fin N → ℝ) {p : Fin M → ℝ}
    (hp : IsFeasiblePower P p) (hsigma : 0 < P.sigma) (hd : 0 < P.d) (m : Fin M) :
    sicSinr P xPa p m ≤ P.Pmax * ((N : ℝ) * (pathLossCoeff P / P.d ^ 2) / P.sigma ^ 2) := by
  rw [sicSinr_def, sicInterferenceMatrix_def]
  have h1 := quadInvTerm_interferenceMatrix_le P xPa p (Finset.univ.filter fun i : Fin M ↦ m < i)
    hsigma (fun i _ ↦ hp.nonneg i) (effectiveChannel P xPa m)
  have h2 : (∑ n : Fin N, ‖effectiveChannel P xPa m n‖ ^ 2) ≤
      (N : ℝ) * (pathLossCoeff P / P.d ^ 2) :=
    (Finset.sum_le_sum fun n _ ↦ norm_sq_effectiveChannel_le P xPa m n hd).trans_eq (by simp)
  have hq := h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg P.sigma)))
  rw [← div_eq_inv_mul] at hq
  exact mul_le_mul (hp.le_Pmax m) hq (quadInvTerm_nonneg (interferenceMatrix_posDef P xPa p _
    hsigma (fun i _ ↦ hp.nonneg i)).posSemidef _) ((hp.nonneg m).trans (hp.le_Pmax m))

/-- For feasible powers and positions, `sumRateSic P xPa p ≤ sumRateUpperBound P`. -/
theorem sumRateSic_le_sumRateUpperBound (P : UplinkPass N M) (xPa : Fin N → ℝ)
    {p : Fin M → ℝ} (hp : IsFeasiblePower P p) (hsigma : 0 < P.sigma) (hd : 0 < P.d) :
    sumRateSic P xPa p ≤ sumRateUpperBound P := by
  rw [sumRateSic_def, sumRateUpperBound_def]
  have hsum : (∑ m : Fin M, Real.log (1 + sicSinr P xPa p m)) ≤ ∑ _m : Fin M,
      Real.log (1 + P.Pmax * ((N : ℝ) * (pathLossCoeff P / P.d ^ 2) / P.sigma ^ 2)) :=
    Finset.sum_le_sum fun m _ ↦ Real.log_le_log
      (by linarith [sicSinr_nonneg P xPa p m hsigma hp.nonneg])
      (by linarith [sicSinr_le_upperBound P xPa hp hsigma hd m])
  exact hsum.trans_eq (by simp)

/-- Loewner dominance of MMSE-SIC SINR over MMSE-nSIC SINR. -/
theorem nsicSinr_le_sicSinr (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) (m : Fin M) :
    nsicSinr P xPa p m ≤ sicSinr P xPa p m := by
  rw [nsicSinr_def, sicSinr_def, nsicInterferenceMatrix_eq_sicInterferenceMatrix_add]
  have hΔ : (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < m),
      (p i : ℂ) • rankOneChannel (effectiveChannel P xPa i)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ (rankOneChannel_posSemidef (effectiveChannel P xPa i)).smul
      (Complex.nonneg_iff.mpr ⟨hp i, (Complex.ofReal_im (p i)).symm⟩)
  exact mul_le_mul_of_nonneg_left
    (quadInvTerm_add_posSemidef_le (sicInterferenceMatrix_posDef P xPa p m hsigma hp) hΔ _) (hp m)

/-- For the first decoded user ($m = 0$), MMSE-nSIC and MMSE-SIC SINRs coincide. -/
theorem nsicSinr_zero_eq_sicSinr_zero (P : UplinkPass N (M + 1)) (xPa : Fin N → ℝ)
    (p : Fin (M + 1) → ℝ) : nsicSinr P xPa p 0 = sicSinr P xPa p 0 := by
  rw [nsicSinr_def, sicSinr_def, nsicInterferenceMatrix_eq_sicInterferenceMatrix_add,
    show Finset.univ.filter (fun i : Fin (M + 1) ↦ i < 0) = ∅ by ext i; simp,
    Finset.sum_empty, add_zero]

/-- Pointwise dominance of MMSE-SIC sum-rate over MMSE-nSIC sum-rate. -/
theorem sumRateNsic_le_sumRateSic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) : sumRateNsic P xPa p ≤ sumRateSic P xPa p := by
  rw [sumRateNsic_def, sumRateSic_def]
  exact Finset.sum_le_sum fun m _ ↦ Real.log_le_log
    (by linarith [nsicSinr_nonneg P xPa p m hsigma hp])
    (by linarith [nsicSinr_le_sicSinr P xPa p hsigma hp m])

/-- Uniform upper bound for MMSE-nSIC sum-rate over feasible power allocations. -/
theorem sumRateNsic_le_sumRateUpperBound (P : UplinkPass N M) (xPa : Fin N → ℝ)
    {p : Fin M → ℝ} (hp : IsFeasiblePower P p) (hsigma : 0 < P.sigma) (hd : 0 < P.d) :
    sumRateNsic P xPa p ≤ sumRateUpperBound P :=
  (sumRateNsic_le_sumRateSic P xPa p hsigma hp.nonneg).trans
    (sumRateSic_le_sumRateUpperBound P xPa hp hsigma hd)

/-! ### Section 2: Section III-A Lemma 1 (`\label{Lemma1}`, Eqs. 6–7) — Lagrangian Dual -/

section Lemma1

variable {P : UplinkPass N M} {xPa : Fin N → ℝ} {p alpha : Fin M → ℝ}

private theorem power_nonneg_of_feasible (h : IsFeasibleAllocation P xPa p) : ∀ m, 0 ≤ p m :=
  ((isFeasibleAllocation_iff P xPa p).mp h).2.nonneg

private theorem sSup_eq_sSup_sumRateSic_of (hP : AdmissiblePass P) {S : Set ℝ}
    (hS_ne : S.Nonempty)
    (hS_le : ∀ r ∈ S, ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r ≤ sumRateSic P xPa p)
    (hS_max : ∀ xPa p, IsFeasibleAllocation P xPa p →
      (∀ x q, IsFeasibleAllocation P x q → sumRateSic P x q ≤ sumRateSic P xPa p) →
        sumRateSic P xPa p ∈ S) :
    sSup S = sSup {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateSic P xPa p} := by
  let S0 : Set ℝ := {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateSic P xPa p}
  obtain ⟨⟨x0, p0⟩, h0⟩ := nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg
  have hS0_bdd : BddAbove S0 := ⟨sumRateUpperBound P, fun _ ⟨x, q, h, hr⟩ ↦ hr ▸
    sumRateSic_le_sumRateUpperBound P x ((isFeasibleAllocation_iff P x q).mp h).2 hP.hsigma hP.hd⟩
  have hS_bdd : BddAbove S := ⟨sumRateUpperBound P, fun r hr ↦ let ⟨x, q, h, hle⟩ := hS_le r hr
    hle.trans (sumRateSic_le_sumRateUpperBound P x ((isFeasibleAllocation_iff P x q).mp h).2
      hP.hsigma hP.hd)⟩
  obtain ⟨xMax, pMax, hMaxFeas, hMaxOpt⟩ := exists_isMaxOn_sumRateSic hP
  exact le_antisymm (csSup_le hS_ne fun _ hr ↦
      let ⟨x, q, h, hle⟩ := hS_le _ hr; hle.trans (le_csSup hS0_bdd ⟨x, q, h, rfl⟩))
    ((csSup_le (s := S0) ⟨sumRateSic P x0 p0, x0, p0, h0, rfl⟩ fun _ ⟨x, q, h, hr⟩ ↦
      hr ▸ hMaxOpt x q h).trans (le_csSup hS_bdd (hS_max xMax pMax hMaxFeas hMaxOpt)))

/-- Auxiliary MMSE-SIC signal-to-total-covariance ratio $\mathcal{A}_m$. -/
noncomputable def sicMseTerm (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (m : Fin M) : ℝ := p m * quadInvTerm (sicTotalMatrix P xPa p m) (effectiveChannel P xPa m)
/-- Definitional unfolding of `sicMseTerm`. -/
theorem sicMseTerm_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    sicMseTerm P xPa p m =
      p m * quadInvTerm (sicTotalMatrix P xPa p m) (effectiveChannel P xPa m) := by rfl

/-- Optimal Lagrangian auxiliary variable $\alpha_m^\dagger$ under MMSE-SIC. -/
noncomputable def optimalAlpha (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) : ℝ := sicSinr P xPa p m
/-- Definitional unfolding of `optimalAlpha`. -/
theorem optimalAlpha_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    optimalAlpha P xPa p m = sicSinr P xPa p m := by rfl

/-- Per-user Lagrangian fractional programming summand $\log(1+\alpha) - \alpha + (1+\alpha)A$. -/
noncomputable def f1Term (A α : ℝ) : ℝ := Real.log (1 + α) - α + (1 + α) * A
/-- Definitional unfolding of `f1Term`. -/
theorem f1Term_def (A α : ℝ) : f1Term A α = Real.log (1 + α) - α + (1 + α) * A := by rfl

/-- Transformed objective function $\mathcal{F}_1(\bm{\alpha}, \mathbf{P}, \bm{\Psi}^p)$. -/
noncomputable def f1Objective (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
    ∑ m : Fin M, (1 + alpha m) * sicMseTerm P xPa p m
/-- Definitional unfolding of `f1Objective`. -/
theorem f1Objective_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) :
    f1Objective P xPa p alpha = (∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
      ∑ m : Fin M, (1 + alpha m) * sicMseTerm P xPa p m := by rfl

/-- Decomposition of $\mathcal{F}_1$ as the sum of per-user terms `f1Term`. -/
theorem f1Objective_eq_sum_f1Term (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) :
    f1Objective P xPa p alpha = ∑ m : Fin M, f1Term (sicMseTerm P xPa p m) (alpha m) := by
  simp only [f1Objective_def, f1Term_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Under $\sigma > 0$ and nonnegative powers, $\alpha_m^\dagger \ge 0$. -/
theorem optimalAlpha_nonneg (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    0 ≤ optimalAlpha P xPa p m := sicSinr_nonneg P xPa p m hsigma hp

/-- Under `AdmissiblePass`, nonnegative powers, and $p_m > 0$, $\alpha_m^\dagger > 0$. -/
theorem optimalAlpha_pos (hP : AdmissiblePass P) (hp : ∀ i, 0 ≤ p i) {m : Fin M} (hpm : 0 < p m) :
    0 < optimalAlpha P xPa p m := by rw [optimalAlpha_def]; exact sicSinr_pos hP xPa p m hp hpm

/-- Woodbury identity $\mathcal{A}_m = \frac{\alpha_m^\dagger}{1 + \alpha_m^\dagger}$. -/
theorem sicMseTerm_eq_optimalAlpha_div (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    sicMseTerm P xPa p m = optimalAlpha P xPa p m / (1 + optimalAlpha P xPa p m) := by
  rw [sicMseTerm_def, sicTotalMatrix_eq_add_rankOne, optimalAlpha_def, sicSinr_def]
  exact quadInvTerm_add_rankOneChannel
    (sicInterferenceMatrix_posDef P xPa p m hsigma hp) (hp m) (effectiveChannel P xPa m)

/-- Under $\sigma > 0$ and nonnegative powers, $\mathcal{A}_m \ge 0$. -/
theorem sicMseTerm_nonneg (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    0 ≤ sicMseTerm P xPa p m := by
  have h0 := optimalAlpha_nonneg (xPa := xPa) hsigma hp m
  rw [sicMseTerm_eq_optimalAlpha_div hsigma hp m]; exact div_nonneg h0 (by linarith)

/-- Under $\sigma > 0$ and nonnegative powers, $\mathcal{A}_m < 1$. -/
theorem sicMseTerm_lt_one (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    sicMseTerm P xPa p m < 1 := by
  have h0 := optimalAlpha_nonneg (xPa := xPa) hsigma hp m
  rw [sicMseTerm_eq_optimalAlpha_div hsigma hp m, div_lt_iff₀ (by linarith)]; linarith

/-- Inverse Woodbury identity $\alpha_m^\dagger = \frac{\mathcal{A}_m}{1 - \mathcal{A}_m}$. -/
theorem optimalAlpha_eq_sicMseTerm_div (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    optimalAlpha P xPa p m = sicMseTerm P xPa p m / (1 - sicMseTerm P xPa p m) := by
  have hpos : 0 < 1 + optimalAlpha P xPa p m := by
    linarith [optimalAlpha_nonneg (xPa := xPa) hsigma hp m]
  rw [sicMseTerm_eq_optimalAlpha_div hsigma hp m, show 1 - optimalAlpha P xPa p m /
      (1 + optimalAlpha P xPa p m) = (1 + optimalAlpha P xPa p m)⁻¹ by
      field_simp [hpos.ne']; ring, div_inv_eq_mul, div_mul_cancel₀ _ hpos.ne']

/-- Bridge from `f1Objective` to `Optimization.FractionalProgramming.lagrangianDualObj`. -/
theorem f1Objective_eq_lagrangianDualObj (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) :
    f1Objective P xPa p alpha = Optimization.FractionalProgramming.lagrangianDualObj
        (fun _ ↦ 1) (sicSinr P xPa p) (fun _ ↦ 1) alpha := by
  rw [f1Objective_def, Optimization.FractionalProgramming.lagrangianDualObj_def]
  simp only [one_mul]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sicMseTerm_eq_optimalAlpha_div hsigma hp m, optimalAlpha_def,
    add_comm (sicSinr P xPa p m) 1, mul_div_assoc]

/-- First derivative of $\alpha \mapsto f_1(A, \alpha)$ on $(-1, \infty)$. -/
theorem hasDerivAt_f1Term {A α : ℝ} (hα : -1 < α) :
    HasDerivAt (f1Term A) ((1 + α)⁻¹ - 1 + A) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 α := by simpa using (hasDerivAt_id α).const_add 1
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - x) ((1 + α)⁻¹ - 1) α := by
    rw [← one_div]; exact (h1.log (by linarith)).sub (hasDerivAt_id α)
  change HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - x + (1 + x) * A) ((1 + α)⁻¹ - 1 + A) α
  exact hsub.add (by simpa using h1.mul_const A)

/-- First-order stationarity characterization for `f1Term A` on $\alpha > -1$ with $A < 1$. -/
theorem f1Term_deriv_eq_zero_iff {A α : ℝ} (hα : -1 < α) (hA : A < 1) :
    (1 + α)⁻¹ - 1 + A = 0 ↔ α = A / (1 - A) := by
  have h1α : 1 + α ≠ 0 := by linarith
  have h1A : 1 - A ≠ 0 := by linarith
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [show 1 + A / (1 - A) = (1 - A)⁻¹ by
    field_simp [h1A]; ring, inv_inv]; ring⟩
  have hmul : 1 = (1 - A) * (1 + α) := by
    rw [← show (1 + α)⁻¹ = 1 - A by linarith, inv_mul_cancel₀ h1α]
  exact mul_left_cancel₀ h1A (by linarith [mul_div_cancel₀ A h1A])

/-- Substituting $\bm{\alpha}^\dagger$ into $\mathcal{F}_1$ gives $\mathcal{R}_{\mathrm{sic}}$. -/
theorem f1Objective_optimalAlpha (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    f1Objective P xPa p (optimalAlpha P xPa p) = sumRateSic P xPa p := by
  rw [f1Objective_eq_lagrangianDualObj hsigma hp, sumRateSic_def]
  simpa only [one_mul, div_one] using
    Optimization.FractionalProgramming.lagrangianDualObj_eq_of_eq (fun _ : Fin M ↦ (1 : ℝ))
      (fun m ↦ sicSinr_nonneg P xPa p m hsigma hp) (fun _ ↦ zero_lt_one)
      (fun m ↦ by simp [optimalAlpha_def])

/-- Upper bound $\mathcal{F}_1 \le \mathcal{R}_{\mathrm{sic}}$ for $\alpha_m > -1$. -/
theorem f1Objective_le_sumRateSic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) : f1Objective P xPa p alpha ≤ sumRateSic P xPa p := by
  rw [f1Objective_eq_lagrangianDualObj hsigma hp, sumRateSic_def]
  simpa only [one_mul, div_one] using
    Optimization.FractionalProgramming.lagrangianDualObj_le (fun _ : Fin M ↦ zero_le_one)
      (fun m ↦ sicSinr_nonneg P xPa p m hsigma hp) (fun _ ↦ zero_lt_one) halpha

/-- Equality characterization $\mathcal{F}_1 = \mathcal{R}_{\mathrm{sic}}$ for $\alpha_m > -1$. -/
theorem f1Objective_eq_sumRateSic_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) :
    f1Objective P xPa p alpha = sumRateSic P xPa p ↔ alpha = optimalAlpha P xPa p := by
  rw [f1Objective_eq_lagrangianDualObj hsigma hp, sumRateSic_def]
  have hiff := Optimization.FractionalProgramming.lagrangianDualObj_eq_iff
    (w := fun _ : Fin M ↦ 1) (a := sicSinr P xPa p) (b := fun _ : Fin M ↦ 1) (γ := alpha)
    (fun _ ↦ zero_le_one) (fun m ↦ sicSinr_nonneg P xPa p m hsigma hp)
    (fun _ ↦ zero_lt_one) halpha
  simp only [one_mul, div_one, zero_lt_one, forall_true_left] at hiff
  exact hiff.trans (by simp [optimalAlpha_def, funext_iff])

/-- Maximum of $\mathcal{F}_1$ over $\bm{\alpha} \ge 0$ equals $\mathcal{R}_{\mathrm{sic}}$. -/
theorem isGreatest_f1Objective_alpha (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    IsGreatest (f1Objective P xPa p '' {alpha : Fin M → ℝ | ∀ m, 0 ≤ alpha m})
      (sumRateSic P xPa p) := by
  refine ⟨⟨optimalAlpha P xPa p, fun m ↦ optimalAlpha_nonneg hsigma hp m,
    f1Objective_optimalAlpha hsigma hp⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩; exact f1Objective_le_sumRateSic hsigma hp fun m ↦ by linarith [ha m]

/-- Converse from $\mathcal{P}_1$ ($\alpha_m > 0$) to $\mathcal{P}_{\mathrm{sic}}$ optimality. -/
theorem lemma1_p1_pos_maximizer_to_psic (hP : AdmissiblePass P)
    {xPaStar : Fin N → ℝ} {pStar alphaStar : Fin M → ℝ}
    (hfeasStar : IsFeasibleAllocation P xPaStar pStar) (halphaStar : ∀ m, 0 < alphaStar m)
    (hopt : ∀ xPa p alpha, IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
      f1Objective P xPa p alpha ≤ f1Objective P xPaStar pStar alphaStar) :
    (∀ xPa p, IsFeasibleAllocation P xPa p → sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) ∧
      alphaStar = optimalAlpha P xPaStar pStar ∧
      f1Objective P xPaStar pStar alphaStar = sumRateSic P xPaStar pStar := by
  obtain ⟨xMax, pMax, hMaxFeas, hMaxOpt⟩ := exists_isMaxOn_sumRateSic hP
  have hle_max : sumRateSic P xMax pMax ≤ f1Objective P xPaStar pStar alphaStar :=
    (f1Objective_optimalAlpha hP.hsigma (power_nonneg_of_feasible hMaxFeas)).symm.trans_le
      (hopt xMax pMax _ hMaxFeas (isMaxOn_sumRateSic_sicSinr_pos hP hMaxFeas hMaxOpt))
  have hle_star := f1Objective_le_sumRateSic (xPa := xPaStar) (p := pStar) (alpha := alphaStar)
    hP.hsigma (power_nonneg_of_feasible hfeasStar) (fun m ↦ by linarith [halphaStar m])
  have heq := le_antisymm hle_star ((hMaxOpt xPaStar pStar hfeasStar).trans hle_max)
  exact ⟨fun xPa p hfeas ↦ (hMaxOpt xPa p hfeas).trans (hle_max.trans hle_star),
    (f1Objective_eq_sumRateSic_iff hP.hsigma (power_nonneg_of_feasible hfeasStar)
      (fun m ↦ by linarith [halphaStar m])).mp heq, heq⟩

/-- Equivalence between $\mathcal{P}_{\mathrm{sic}}$ and $\mathcal{P}_1$ for $\alpha_m > 0$. -/
theorem lemma1_problem_equivalence_pos (hP : AdmissiblePass P)
    (xPaStar : Fin N → ℝ) (pStar : Fin M → ℝ) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p, IsFeasibleAllocation P xPa p → sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∃ alphaStar : Fin M → ℝ, (∀ m, 0 < alphaStar m) ∧ alphaStar = optimalAlpha P xPaStar pStar ∧
        (∀ xPa p alpha, IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
          f1Objective P xPa p alpha ≤ f1Objective P xPaStar pStar alphaStar) ∧
        f1Objective P xPaStar pStar alphaStar = sumRateSic P xPaStar pStar) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, optimalAlpha P xPaStar pStar,
      isMaxOn_sumRateSic_sicSinr_pos hP hfeasStar hopt, rfl, fun xPa p alpha hfeas halpha ↦ ?_,
      f1Objective_optimalAlpha hP.hsigma (power_nonneg_of_feasible hfeasStar)⟩,
    fun ⟨hfeasStar, _, halphaStar, _, hopt, _⟩ ↦
      ⟨hfeasStar, (lemma1_p1_pos_maximizer_to_psic hP hfeasStar halphaStar hopt).1⟩⟩
  rw [f1Objective_optimalAlpha hP.hsigma (power_nonneg_of_feasible hfeasStar)]
  exact (f1Objective_le_sumRateSic hP.hsigma (power_nonneg_of_feasible hfeas)
    (fun m ↦ by linarith [halpha m])).trans (hopt xPa p hfeas)

/-- Value equality between $\mathcal{P}_1$ ($\alpha_m > 0$) and $\mathcal{P}_{\mathrm{sic}}$. -/
theorem sSup_f1Objective_pos_eq_sSup_sumRateSic (hP : AdmissiblePass P) :
    sSup {r : ℝ | ∃ xPa p alpha, IsFeasibleAllocation P xPa p ∧ (∀ m, 0 < alpha m) ∧
        r = f1Objective P xPa p alpha} =
      sSup {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateSic P xPa p} := by
  obtain ⟨⟨x0, p0⟩, h0⟩ := nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg
  exact sSup_eq_sSup_sumRateSic_of hP ⟨f1Objective P x0 p0 (fun _ ↦ 1), x0, p0, fun _ ↦ 1, h0,
      fun _ ↦ zero_lt_one, rfl⟩
    (fun _ ⟨xPa, p, alpha, hfeas, halpha, hr⟩ ↦ ⟨xPa, p, hfeas, hr ▸ f1Objective_le_sumRateSic
      hP.hsigma (power_nonneg_of_feasible hfeas) (fun m ↦ by linarith [halpha m])⟩)
    (fun xMax pMax hMaxFeas hMaxOpt ↦ ⟨xMax, pMax, optimalAlpha P xMax pMax, hMaxFeas,
      isMaxOn_sumRateSic_sicSinr_pos hP hMaxFeas hMaxOpt,
      (f1Objective_optimalAlpha hP.hsigma (power_nonneg_of_feasible hMaxFeas)).symm⟩)

/-- Equivalence between $\mathcal{P}_{\mathrm{sic}}$ and $\mathcal{P}_1$ over $\alpha_m \ge 0$. -/
theorem lemma1_problem_equivalence (hsigma : 0 < P.sigma) (xPaStar : Fin N → ℝ)
    (pStar : Fin M → ℝ) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p, IsFeasibleAllocation P xPa p → sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ), IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) →
        f1Objective P xPa p alpha ≤
          f1Objective P xPaStar pStar (optimalAlpha P xPaStar pStar)) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p hfeas ↦ ?_⟩⟩
  · rw [f1Objective_optimalAlpha hsigma (power_nonneg_of_feasible hfeasStar)]
    exact (f1Objective_le_sumRateSic hsigma (power_nonneg_of_feasible hfeas)
      (fun m ↦ by linarith [halpha m])).trans (hopt xPa p hfeas)
  · have hle := hopt xPa p (optimalAlpha P xPa p) hfeas
      (fun m ↦ optimalAlpha_nonneg hsigma (power_nonneg_of_feasible hfeas) m)
    rwa [f1Objective_optimalAlpha hsigma (power_nonneg_of_feasible hfeas),
      f1Objective_optimalAlpha hsigma (power_nonneg_of_feasible hfeasStar)] at hle

end Lemma1

/-! ### Section 3: Section III-A Lemma 2 (`\label{Lemma2}`, Eqs. 8–9) — Quadratic Transform -/

section Lemma2

variable {P : UplinkPass N M} {xPa : Fin N → ℝ} {p alpha : Fin M → ℝ}

/-- Per-user quadratic transform term in $\mathcal{F}_2$. -/
noncomputable def f2QuadTerm (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℝ :=
  2 * Real.sqrt (1 + alpha m) *
      ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
    (star (beta m) ⬝ᵥ (sicTotalMatrix P xPa p m) *ᵥ (beta m)).re
/-- Definitional unfolding of `f2QuadTerm`. -/
theorem f2QuadTerm_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTerm P xPa p alpha beta m = 2 * Real.sqrt (1 + alpha m) *
        ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
      (star (beta m) ⬝ᵥ (sicTotalMatrix P xPa p m) *ᵥ (beta m)).re := by rfl

/-- Transformed objective $\mathcal{F}_2(\bm{\alpha}, \bm{\beta}, \mathbf{P}, \bm{\Psi}^p)$. -/
noncomputable def f2Objective (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) : ℝ :=
  (∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
    ∑ m : Fin M, f2QuadTerm P xPa p alpha beta m
/-- Definitional unfolding of `f2Objective`. -/
theorem f2Objective_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) : f2Objective P xPa p alpha beta = (∑ m : Fin M,
      Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
      ∑ m : Fin M, f2QuadTerm P xPa p alpha beta m := by rfl

/-- Closed-form optimal auxiliary receive combiner vector $\bm{\beta}_m^\dagger$. -/
noncomputable def optimalBeta (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) (m : Fin M) : Fin N → ℂ :=
  ((Real.sqrt (1 + alpha m) * Real.sqrt (p m) : ℝ) : ℂ) •
    ((sicTotalMatrix P xPa p m)⁻¹ *ᵥ effectiveChannel P xPa m)
/-- Definitional unfolding of `optimalBeta`. -/
theorem optimalBeta_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (m : Fin M) : optimalBeta P xPa p alpha m = ((Real.sqrt (1 + alpha m) *
      Real.sqrt (p m) : ℝ) : ℂ) • ((sicTotalMatrix P xPa p m)⁻¹ *ᵥ effectiveChannel P xPa m) := by
  rfl

/-- Completion of the square for the $m$-th quadratic transform term `f2QuadTerm`. -/
theorem f2QuadTerm_eq_sub_quadForm (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTerm P xPa p alpha beta m = (1 + alpha m) * sicMseTerm P xPa p m -
        (star (beta m - optimalBeta P xPa p alpha m) ⬝ᵥ
          (sicTotalMatrix P xPa p m) *ᵥ (beta m - optimalBeta P xPa p alpha m)).re := by
  have hre : 2 * Real.sqrt (1 + alpha m) *
      ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re =
      2 * (Real.sqrt (1 + alpha m) * Real.sqrt (p m)) *
        (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  have hsq : (Real.sqrt (1 + alpha m) * Real.sqrt (p m)) ^ 2 *
      quadInvTerm (sicTotalMatrix P xPa p m) (effectiveChannel P xPa m) =
      (1 + alpha m) * sicMseTerm P xPa p m := by
    rw [mul_pow, Real.sq_sqrt (by linarith [halpha m]), Real.sq_sqrt (hp m), sicMseTerm_def,
      mul_assoc]
  rw [f2QuadTerm_def, hre, hermitian_completion_of_square (sicTotalMatrix_posDef P xPa p m hsigma
    hp) (Real.sqrt (1 + alpha m) * Real.sqrt (p m)) (effectiveChannel P xPa m) (beta m), hsq,
    optimalBeta_def]

/-- Evaluating `f2QuadTerm` at `optimalBeta` recovers $(1 + \alpha_m)\mathcal{A}_m$. -/
theorem f2QuadTerm_optimalBeta (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (m : Fin M) :
    f2QuadTerm P xPa p alpha (optimalBeta P xPa p alpha) m =
      (1 + alpha m) * sicMseTerm P xPa p m := by
  rw [f2QuadTerm_eq_sub_quadForm hsigma hp halpha (optimalBeta P xPa p alpha) m]; simp

/-- Pointwise upper bound on `f2QuadTerm`. -/
theorem f2QuadTerm_le (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTerm P xPa p alpha beta m ≤ (1 + alpha m) * sicMseTerm P xPa p m := by
  rw [f2QuadTerm_eq_sub_quadForm hsigma hp halpha beta m]
  linarith [quadForm_re_nonneg (sicTotalMatrix_posDef P xPa p m hsigma hp).posSemidef
    (beta m - optimalBeta P xPa p alpha m)]

/-- Pointwise equality characterization for `f2QuadTerm`. -/
theorem f2QuadTerm_eq_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTerm P xPa p alpha beta m = (1 + alpha m) * sicMseTerm P xPa p m ↔
      beta m = optimalBeta P xPa p alpha m := by
  rw [f2QuadTerm_eq_sub_quadForm hsigma hp halpha beta m, sub_eq_self,
    posDef_quadForm_eq_zero_iff (sicTotalMatrix_posDef P xPa p m hsigma hp), sub_eq_zero]

/-- Substituting $\bm{\beta}^\dagger$ into $\mathcal{F}_2$ recovers $\mathcal{F}_1$. -/
theorem f2Objective_optimalBeta (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) :
    f2Objective P xPa p alpha (optimalBeta P xPa p alpha) = f1Objective P xPa p alpha := by
  rw [f2Objective_def, f1Objective_def]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ f2QuadTerm_optimalBeta hsigma hp halpha m

/-- For any $\bm{\beta}$ and $\alpha_m \ge -1$, $\mathcal{F}_2 \le \mathcal{F}_1$. -/
theorem f2Objective_le_f1Objective (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) :
    f2Objective P xPa p alpha beta ≤ f1Objective P xPa p alpha := by
  rw [f2Objective_def, f1Objective_def]; gcongr with m _
  exact f2QuadTerm_le hsigma hp halpha beta m

/-- Equivalence $\mathcal{F}_2 = \mathcal{F}_1 \iff \bm{\beta} = \bm{\beta}^\dagger$. -/
theorem f2Objective_eq_f1Objective_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) :
    f2Objective P xPa p alpha beta = f1Objective P xPa p alpha ↔
      beta = optimalBeta P xPa p alpha := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact f2Objective_optimalBeta hsigma hp halpha⟩
  rw [f2Objective_def, f1Objective_def, add_right_inj] at heq
  have ht := (Finset.sum_eq_sum_iff_of_le fun m _ ↦ f2QuadTerm_le hsigma hp halpha beta m).mp heq
  ext m n; exact congrFun ((f2QuadTerm_eq_iff hsigma hp halpha beta m).mp
    (ht m (Finset.mem_univ m))) n

/-- $\mathcal{F}_2$ at $(\bm{\alpha}^\dagger, \bm{\beta}^\dagger)$ equals
$\mathcal{R}_{\mathrm{sic}}$. -/
theorem f2Objective_optimalAlpha_optimalBeta (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    f2Objective P xPa p (optimalAlpha P xPa p)
      (optimalBeta P xPa p (optimalAlpha P xPa p)) = sumRateSic P xPa p := by
  rw [f2Objective_optimalBeta hsigma hp
      (fun m ↦ by linarith [optimalAlpha_nonneg (xPa := xPa) hsigma hp m]),
    f1Objective_optimalAlpha hsigma hp]

/-- For any $\alpha_m > -1$ and $\bm{\beta}$, $\mathcal{F}_2 \le \mathcal{R}_{\mathrm{sic}}$. -/
theorem f2Objective_le_sumRateSic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) (beta : Fin M → Fin N → ℂ) :
    f2Objective P xPa p alpha beta ≤ sumRateSic P xPa p :=
  (f2Objective_le_f1Objective hsigma hp (fun m ↦ (halpha m).le) beta).trans
    (f1Objective_le_sumRateSic hsigma hp halpha)

/-- Joint equality characterization for $\mathcal{F}_2$ and $\mathcal{R}_{\mathrm{sic}}$. -/
theorem f2Objective_eq_sumRateSic_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) (beta : Fin M → Fin N → ℂ) :
    f2Objective P xPa p alpha beta = sumRateSic P xPa p ↔
      alpha = optimalAlpha P xPa p ∧ beta = optimalBeta P xPa p (optimalAlpha P xPa p) := by
  have hle1 := f2Objective_le_f1Objective (xPa := xPa) hsigma hp (fun m ↦ (halpha m).le) beta
  have hle2 := f1Objective_le_sumRateSic (xPa := xPa) hsigma hp halpha
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [h1, h2]; exact f2Objective_optimalAlpha_optimalBeta hsigma hp⟩
  have hα := (f1Objective_eq_sumRateSic_iff (xPa := xPa) hsigma hp halpha).mp (by linarith)
  exact ⟨hα, hα ▸ (f2Objective_eq_f1Objective_iff (xPa := xPa) hsigma hp
    (fun m ↦ (halpha m).le) beta).mp (by linarith)⟩

/-- Converse from $\mathcal{P}_2$ ($\alpha_m > 0$) to $\mathcal{P}_1$ optimality. -/
theorem lemma2_p2_pos_maximizer_to_p1_pos (hsigma : 0 < P.sigma)
    {xPaStar : Fin N → ℝ} {pStar alphaStar : Fin M → ℝ} {betaStar : Fin M → Fin N → ℂ}
    (hfeasStar : IsFeasibleAllocation P xPaStar pStar) (halphaStar : ∀ m, 0 < alphaStar m)
    (hopt : ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
      IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
        f2Objective P xPa p alpha beta ≤ f2Objective P xPaStar pStar alphaStar betaStar) :
    (∀ xPa p (alpha : Fin M → ℝ), IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
        f1Objective P xPa p alpha ≤ f1Objective P xPaStar pStar alphaStar) ∧
      betaStar = optimalBeta P xPaStar pStar alphaStar ∧
      f2Objective P xPaStar pStar alphaStar betaStar = f1Objective P xPaStar pStar alphaStar := by
  have hα_le : ∀ m, -1 ≤ alphaStar m := fun m ↦ by linarith [halphaStar m]
  have hle_star := f2Objective_le_f1Objective (xPa := xPaStar) (p := pStar)
    hsigma (power_nonneg_of_feasible hfeasStar) hα_le betaStar
  have hle_opt : f1Objective P xPaStar pStar alphaStar ≤
      f2Objective P xPaStar pStar alphaStar betaStar :=
    (f2Objective_optimalBeta hsigma (power_nonneg_of_feasible hfeasStar) hα_le).symm.trans_le
      (hopt xPaStar pStar alphaStar _ hfeasStar halphaStar)
  have heq := le_antisymm hle_star hle_opt
  refine ⟨fun xPa p alpha hfeas halpha ↦ (f2Objective_optimalBeta hsigma
      (power_nonneg_of_feasible hfeas) (fun m ↦ by linarith [halpha m])).symm.trans_le
    ((hopt xPa p alpha (optimalBeta P xPa p alpha) hfeas halpha).trans_eq heq),
    (f2Objective_eq_f1Objective_iff hsigma (power_nonneg_of_feasible hfeasStar) hα_le
      betaStar).mp heq, heq⟩

/-- Literal equivalence between $\mathcal{P}_1$ and $\mathcal{P}_2$ under $\alpha_m > 0$. -/
theorem lemma2_problem_equivalence_pos (hsigma : 0 < P.sigma)
    (xPaStar : Fin N → ℝ) (pStar alphaStar : Fin M → ℝ) (halphaStar : ∀ m, 0 < alphaStar m) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ), IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
        f1Objective P xPa p alpha ≤ f1Objective P xPaStar pStar alphaStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
        IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
          f2Objective P xPa p alpha beta ≤
            f2Objective P xPaStar pStar alphaStar (optimalBeta P xPaStar pStar alphaStar)) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha beta hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦
      ⟨hfeasStar, (lemma2_p2_pos_maximizer_to_p1_pos hsigma hfeasStar halphaStar hopt).1⟩⟩
  rw [f2Objective_optimalBeta hsigma (power_nonneg_of_feasible hfeasStar)
    (fun m ↦ by linarith [halphaStar m])]
  exact (f2Objective_le_f1Objective hsigma (power_nonneg_of_feasible hfeas)
    (fun m ↦ by linarith [halpha m]) beta).trans (hopt xPa p alpha hfeas halpha)

/-- Converse from $\mathcal{P}_2$ ($\alpha_m > 0$) to $\mathcal{P}_{\mathrm{sic}}$ optimality. -/
theorem psic_p2_pos_maximizer (hP : AdmissiblePass P)
    {xPaStar : Fin N → ℝ} {pStar alphaStar : Fin M → ℝ} {betaStar : Fin M → Fin N → ℂ}
    (hfeasStar : IsFeasibleAllocation P xPaStar pStar) (halphaStar : ∀ m, 0 < alphaStar m)
    (hopt : ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
      IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
        f2Objective P xPa p alpha beta ≤ f2Objective P xPaStar pStar alphaStar betaStar) :
    (∀ xPa p, IsFeasibleAllocation P xPa p → sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) ∧
      alphaStar = optimalAlpha P xPaStar pStar ∧
      betaStar = optimalBeta P xPaStar pStar (optimalAlpha P xPaStar pStar) ∧
      f2Objective P xPaStar pStar alphaStar betaStar = sumRateSic P xPaStar pStar := by
  obtain ⟨hp1, hβ, heq21⟩ := lemma2_p2_pos_maximizer_to_p1_pos hP.hsigma hfeasStar halphaStar hopt
  obtain ⟨hsic, hα, heq10⟩ := lemma1_p1_pos_maximizer_to_psic hP hfeasStar halphaStar hp1
  exact ⟨hsic, hα, hα ▸ hβ, heq21.trans heq10⟩

/-- Equivalence between $\mathcal{P}_{\mathrm{sic}}$ and $\mathcal{P}_2$ for $\alpha_m > 0$. -/
theorem psic_p2_problem_equivalence_pos (hP : AdmissiblePass P)
    (xPaStar : Fin N → ℝ) (pStar : Fin M → ℝ) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p, IsFeasibleAllocation P xPa p → sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∃ (alphaStar : Fin M → ℝ) (betaStar : Fin M → Fin N → ℂ),
        (∀ m, 0 < alphaStar m) ∧ alphaStar = optimalAlpha P xPaStar pStar ∧
        betaStar = optimalBeta P xPaStar pStar alphaStar ∧
        (∀ xPa p alpha beta, IsFeasibleAllocation P xPa p → (∀ m, 0 < alpha m) →
          f2Objective P xPa p alpha beta ≤ f2Objective P xPaStar pStar alphaStar betaStar) ∧
        f2Objective P xPaStar pStar alphaStar betaStar = sumRateSic P xPaStar pStar) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, optimalAlpha P xPaStar pStar,
      optimalBeta P xPaStar pStar (optimalAlpha P xPaStar pStar),
      isMaxOn_sumRateSic_sicSinr_pos hP hfeasStar hopt, rfl, rfl,
      fun xPa p alpha beta hfeas halpha ↦ ?_,
      f2Objective_optimalAlpha_optimalBeta hP.hsigma (power_nonneg_of_feasible hfeasStar)⟩,
    fun ⟨hfeasStar, _, _, halphaStar, _, _, hopt, _⟩ ↦
      ⟨hfeasStar, (psic_p2_pos_maximizer hP hfeasStar halphaStar hopt).1⟩⟩
  rw [f2Objective_optimalAlpha_optimalBeta hP.hsigma (power_nonneg_of_feasible hfeasStar)]
  exact (f2Objective_le_sumRateSic hP.hsigma (power_nonneg_of_feasible hfeas)
    (fun m ↦ by linarith [halpha m]) beta).trans (hopt xPa p hfeas)

/-- Value equality between $\mathcal{P}_2$ ($\alpha_m > 0$) and $\mathcal{P}_{\mathrm{sic}}$. -/
theorem sSup_f2Objective_pos_eq_sSup_sumRateSic (hP : AdmissiblePass P) :
    sSup {r : ℝ | ∃ xPa p alpha beta, IsFeasibleAllocation P xPa p ∧ (∀ m, 0 < alpha m) ∧
        r = f2Objective P xPa p alpha beta} =
      sSup {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateSic P xPa p} := by
  obtain ⟨⟨x0, p0⟩, h0⟩ := nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg
  exact sSup_eq_sSup_sumRateSic_of hP ⟨f2Objective P x0 p0 (fun _ ↦ 1) (fun _ _ ↦ 0), x0, p0,
      fun _ ↦ 1, fun _ _ ↦ 0, h0, fun _ ↦ zero_lt_one, rfl⟩
    (fun _ ⟨xPa, p, alpha, beta, hfeas, halpha, hr⟩ ↦ ⟨xPa, p, hfeas, hr ▸
      f2Objective_le_sumRateSic hP.hsigma (power_nonneg_of_feasible hfeas)
        (fun m ↦ by linarith [halpha m]) beta⟩)
    (fun xMax pMax hMaxFeas hMaxOpt ↦ ⟨xMax, pMax, optimalAlpha P xMax pMax,
      optimalBeta P xMax pMax (optimalAlpha P xMax pMax), hMaxFeas,
      isMaxOn_sumRateSic_sicSinr_pos hP hMaxFeas hMaxOpt,
      (f2Objective_optimalAlpha_optimalBeta hP.hsigma (power_nonneg_of_feasible hMaxFeas)).symm⟩)

/-- Equivalence between $\mathcal{P}_1$ and $\mathcal{P}_2$ over $\alpha_m \ge 0$. -/
theorem lemma2_problem_equivalence (hsigma : 0 < P.sigma) (xPaStar : Fin N → ℝ)
    (pStar alphaStar : Fin M → ℝ) (halphaStar : ∀ m, 0 ≤ alphaStar m) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ), IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) →
        f1Objective P xPa p alpha ≤ f1Objective P xPaStar pStar alphaStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
        IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) → f2Objective P xPa p alpha beta ≤
          f2Objective P xPaStar pStar alphaStar (optimalBeta P xPaStar pStar alphaStar)) := by
  have hα_le : ∀ m, -1 ≤ alphaStar m := fun m ↦ by linarith [halphaStar m]
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha beta hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha hfeas halpha ↦ ?_⟩⟩
  · rw [f2Objective_optimalBeta hsigma (power_nonneg_of_feasible hfeasStar) hα_le]
    exact (f2Objective_le_f1Objective hsigma (power_nonneg_of_feasible hfeas)
      (fun m ↦ by linarith [halpha m]) beta).trans (hopt xPa p alpha hfeas halpha)
  · have hle := hopt xPa p alpha (optimalBeta P xPa p alpha) hfeas halpha
    rwa [f2Objective_optimalBeta hsigma (power_nonneg_of_feasible hfeas)
        (fun m ↦ by linarith [halpha m]),
      f2Objective_optimalBeta hsigma (power_nonneg_of_feasible hfeasStar) hα_le] at hle

/-- Equivalence between $\mathcal{P}_{\mathrm{sic}}$ and $\mathcal{P}_2$ ($\alpha_m \ge 0$). -/
theorem psic_p2_problem_equivalence (hsigma : 0 < P.sigma) (xPaStar : Fin N → ℝ)
    (pStar : Fin M → ℝ) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p, IsFeasibleAllocation P xPa p → sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
        IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) → f2Objective P xPa p alpha beta ≤
          f2Objective P xPaStar pStar (optimalAlpha P xPaStar pStar)
            (optimalBeta P xPaStar pStar (optimalAlpha P xPaStar pStar))) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha beta hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p hfeas ↦ ?_⟩⟩
  · rw [f2Objective_optimalAlpha_optimalBeta hsigma (power_nonneg_of_feasible hfeasStar)]
    exact (f2Objective_le_sumRateSic hsigma (power_nonneg_of_feasible hfeas)
      (fun m ↦ by linarith [halpha m]) beta).trans (hopt xPa p hfeas)
  · have hle := hopt xPa p (optimalAlpha P xPa p) (optimalBeta P xPa p (optimalAlpha P xPa p))
      hfeas (fun m ↦ optimalAlpha_nonneg hsigma (power_nonneg_of_feasible hfeas) m)
    rwa [f2Objective_optimalAlpha_optimalBeta hsigma (power_nonneg_of_feasible hfeas),
      f2Objective_optimalAlpha_optimalBeta hsigma (power_nonneg_of_feasible hfeasStar)] at hle

end Lemma2

end Papers.arxiv_2504_16577
