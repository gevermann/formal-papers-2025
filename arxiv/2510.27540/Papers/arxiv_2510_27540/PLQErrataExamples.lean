module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Papers.arxiv_2510_27540.PLQOptimization

/-!
# Proximal Splitting, ADMM, and PLQ Convergence Errata Counterexamples

Self-contained compiling counterexamples on `Euc 1` documenting proximal-splitting, ADMM,
proximal-gradient, and Proposition 5 statement discrepancies in
`LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), verified under
standard Lean axioms:

1. **ADMM fixed-point primal projection scaling (`\label{lem:fix.p.opt.con}`, item (3))**:
   For $f(x) = x_0^2$, $g(y) = -2 y_0$, $A = -1$, $B = 1$, $c = 0$, and $\gamma = 2$, the fixed
   point $w = 4 \in \mathcal{F}_{F_{ADMM}}$ satisfies
   $\mathrm{prox}_{\gamma \tilde{f}}(w) = 4 / 5$ (non-optimal) whereas the true scaled formula
   $\mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w) = 1$ yields the unique constrained
   minimizer $(1, 1)$.
2. **ADMM dual update and dual DR equivalence**:
   For $f(x) = \frac{1}{2} x_0^2$, $g(y) = \frac{1}{2} y_0^2$, $A = B = c = 1$, $\rho = 3$, and
   $y_0 = w_0 = 0$, the verbatim dual update $w_1^{\mathrm{bad}} = w_0 + A x_1 + B y_1 - c = -1/16$
   violates $-B^\top w_1^{\mathrm{bad}} \in \partial g(y_1)$ and disagrees with dual DR, whereas the
   unscaled dual update $w_1 = w_0 + \rho(A x_1 + B y_1 - c) = -3/16$ preserves optimality and
   maps $w - \rho B y$ under $F_{DR}^{\hat{g}, \hat{f}, \rho, 1/2}$ (parameter $\rho$ and order
   $(\hat{g}, \hat{f})$, differing from $\gamma = 1/\rho$ and $(\hat{f}, \hat{g})$).
3. **Proximal-gradient $\lambda \ne \gamma$ mismatch (`\label{lem:fix.p.opt.con}`, item (5),
   `\label{prop:linconv}`(ii))**: For $f(x) = \frac{1}{2} x_0^2$ ($1$-smooth), $g(x) = -x_0$
   (linear PLQ), $\lambda = 1 \in (0, 2/1)$, and $\gamma = 2$, `pgOp f g 1 2` fixes $x = (2)$ even
   though $0 \notin \nabla f(2) + \partial g(2)$ and the unique minimizer of $f + g$ is $x = (1)$.
4. **Omitted existence and ADMM dual-finiteness hypotheses in Proposition 5**: For $f(x) = x_0$
($\Gamma_0$, PLQ, $1$-smooth) with
   $\lambda = \gamma = 1$, $\mathcal{F}_{F_{prox}} = \mathcal{F}_{F_{GD}} = \emptyset$ and
   iterates diverge; the empty polyhedron $\emptyset \subset \mathbb{R}^1$ violates
   $S \ne \emptyset$ for $F_{GP}$; and ADMM with $f(x) = -x_0$, $A = 0$, $c = 0$ has
   $\hat{f}(y) = \top$ everywhere and $\tilde{f}(0) = \bot \notin \Gamma_0$.

## Main declarations

- `errataAdmmF`, `errataAdmmG`, `not_isMinOn_proxOp_admmPrimalTildeF_unscaled`.
- `errata6Quad`, `errata6_algoADMM_dualStep_mismatch`.
- `errataPgF`, `errataPgG`, `errata7_pgOp_fixSet_ne_isMinOn`.
- `errataLinearObj`, `errataLinearObjE`, `errata8_prop5_empty_fixSet_and_divergent`,
  `errata8_empty_convex_polyhedron`, `errata8_admm_dual_top_and_primal_bot`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`):
  - Section 4.1 (`\label{algo.ADMM}`, `\label{lem:fix.p.opt.con}` (3), (5)):
    `not_isMinOn_proxOp_admmPrimalTildeF_unscaled`, `errata6_algoADMM_dualStep_mismatch`,
    `errata7_pgOp_fixSet_ne_isMinOn`.
  - Section 4.2 (`\label{prop:linconv}` (i), (ii)): `errata7_pgOp_fixSet_ne_isMinOn`,
    `errata8_prop5_empty_fixSet_and_divergent`, `errata8_empty_convex_polyhedron`,
    `errata8_admm_dual_top_and_primal_bot`.
-/

public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### 1. ADMM Fixed-Point Primal Projection Scaling (`\label{lem:fix.p.opt.con}`, item 3) -/

/-- Strictly convex 1D quadratic objective $f(x) = x_0^2$. -/
@[expose] def errataAdmmF (x : Euc 1) : EReal := (((x 0) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding for `errataAdmmF`. -/
theorem errataAdmmF_def : errataAdmmF = fun x : Euc 1 ↦ (((x 0) ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation lemma for `errataAdmmF`. -/
@[simp]
theorem errataAdmmF_apply (x : Euc 1) : errataAdmmF x = (((x 0) ^ 2 : ℝ) : EReal) := rfl

/-- Linear 1D objective $g(y) = -2 y_0$. -/
@[expose] def errataAdmmG (y : Euc 1) : EReal := (((-2 * y 0 : ℝ)) : EReal)

/-- Definitional unfolding for `errataAdmmG`. -/
theorem errataAdmmG_def : errataAdmmG = fun y : Euc 1 ↦ (((-2 * y 0 : ℝ)) : EReal) := rfl

/-- Evaluation lemma for `errataAdmmG`. -/
@[simp]
theorem errataAdmmG_apply (y : Euc 1) : errataAdmmG y = (((-2 * y 0 : ℝ)) : EReal) := rfl

private theorem inGamma0_errataAdmmF : VariationalAnalysis.InGamma0 errataAdmmF := by
  have hc : Continuous (fun x : Euc 1 ↦ (x 0) ^ 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.pow 2
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, by
    rw [show errataAdmmF = _ from funext errataAdmmF_apply]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous, fun p hp q hq a b ha hb
      hab ↦ ?_⟩
  simp only [mem_ofPred_eq, errataAdmmF_apply, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  rw [show (a * p.1 0 + b * q.1 0) ^ 2 = (a + b) * (a * (p.1 0) ^ 2 + b * (q.1 0) ^ 2) -
    a * b * (p.1 0 - q.1 0) ^ 2 by ring, hab, one_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (p.1 0 - q.1 0)]

private theorem inGamma0_errataAdmmG : VariationalAnalysis.InGamma0 errataAdmmG := by
  have hc : Continuous (fun y : Euc 1 ↦ -2 * y 0) :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, by
    rw [show errataAdmmG = _ from funext errataAdmmG_apply]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous, fun p hp q hq a b ha hb
      hab ↦ ?_⟩
  simp only [mem_ofPred_eq, errataAdmmG_apply, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

private theorem proxOp_errataAdmmF {γ : ℝ} (hγ : 0 < γ) (u : Euc 1) :
    proxOp errataAdmmF γ u = WithLp.toLp 2 ![u 0 / (1 + 2 * γ)] := by
  symm
  rw [proxOp_eq_iff_mem_subdifferential inGamma0_errataAdmmF hγ, TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [innerₗ_apply_apply, errataAdmmF_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero]
  have hp : γ⁻¹ * (u 0 - u 0 / (1 + 2 * γ)) = 2 * (u 0 / (1 + 2 * γ)) := by
    have hden : 1 + 2 * γ ≠ 0 := by linarith
    field_simp [hγ.ne', hden]
    ring
  rw [hp]
  nlinarith [sq_nonneg (z 0 - u 0 / (1 + 2 * γ))]

private theorem proxOp_errataAdmmG {γ : ℝ} (hγ : 0 < γ) (u : Euc 1) :
    proxOp errataAdmmG γ u = WithLp.toLp 2 ![u 0 + 2 * γ] := by
  symm
  rw [proxOp_eq_iff_mem_subdifferential inGamma0_errataAdmmG hγ, TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [innerₗ_apply_apply, errataAdmmG_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero]
  have hp : γ⁻¹ * (u 0 - (u 0 + 2 * γ)) = -2 := by field_simp [hγ.ne']; ring
  rw [hp]
  linarith

/-- Refutation of the unscaled primal projection $\mathrm{prox}_{\gamma \tilde{f}}(w)$ in
`\label{lem:fix.p.opt.con}`(3): for $f(x) = x_0^2$, $g(y) = -2 y_0$, $A = -1$, $B = 1$,
$c = 0$, and $\gamma = 2$, $w = 4 \in \mathcal{F}_{F_{ADMM}}$, yet
$\mathrm{prox}_{\gamma \tilde{f}}(w) = 4/5$ is not optimal whereas
$\mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w) = 1$ yields the unique constrained
minimizer $(1, 1)$. -/
theorem not_isMinOn_proxOp_admmPrimalTildeF_unscaled :
    let w : Euc 1 := WithLp.toLp 2 ![4]
    let zBad := proxOp (admmPrimalTildeF errataAdmmF (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 2 w
    let zGood := proxOp (admmPrimalTildeF errataAdmmF (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
      (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • w)
    w ∈ fixSet (admmOp errataAdmmF errataAdmmG
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 2) ∧
      zBad = WithLp.toLp 2 ![4 / 5] ∧
      zGood = WithLp.toLp 2 ![1] ∧
      ¬ IsMinOn (fun q : Euc 1 × Euc 1 ↦ errataAdmmF q.1 + errataAdmmG q.2)
        {q : Euc 1 × Euc 1 | (-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin q.1 +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin q.2 = 0} (zBad, zBad) ∧
      IsMinOn (fun q : Euc 1 × Euc 1 ↦ errataAdmmF q.1 + errataAdmmG q.2)
        {q : Euc 1 × Euc 1 | (-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin q.1 +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin q.2 = 0} (zGood, zGood) := by
  dsimp only
  let w : Euc 1 := WithLp.toLp 2 ![4]
  let wHalf : Euc 1 := WithLp.toLp 2 ![2]
  have hw_eq : (2 : ℝ) • wHalf = w := by
    ext i; fin_cases i; simp [wHalf, w]; norm_num
  have hhalf_eq : (2 : ℝ)⁻¹ • w = wHalf := by
    ext i; fin_cases i; simp [wHalf, w]; norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hdr : drOp errataAdmmF errataAdmmG (2 : ℝ)⁻¹ (1 / 2) wHalf = wHalf := by
    rw [drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply,
      proxOp_errataAdmmF (inv_pos.mpr h2) wHalf]
    have hp1 : WithLp.toLp 2 ![wHalf 0 / (1 + 2 * (2 : ℝ)⁻¹)] = WithLp.toLp 2 ![1] := by
      ext i; fin_cases i; simp [wHalf]; norm_num
    rw [hp1]
    have href1 : (2 : ℝ) • WithLp.toLp 2 ![1] - wHalf = (0 : Euc 1) := by
      ext i; fin_cases i; simp [wHalf]
    rw [href1, proxOp_errataAdmmG (inv_pos.mpr h2) 0]
    ext i; fin_cases i; simp [wHalf]; norm_num
  have hadmm : admmOp errataAdmmF errataAdmmG
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 2 w = w := by
    have h := admmOp_simple_eq_smul_drOp inGamma0_errataAdmmF inGamma0_errataAdmmG h2 wHalf
    rw [hw_eq, hdr] at h
    have h' := congrArg ((2 : ℝ) • ·) h
    rw [smul_inv_smul₀ h2.ne', hw_eq] at h'
    exact h'
  have hzBad :
      proxOp (admmPrimalTildeF errataAdmmF (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 2 w =
        WithLp.toLp 2 ![4 / 5] := by
    rw [admmPrimalTildeF_neg_one_zero, proxOp_errataAdmmF h2 w]
    ext i; fin_cases i; simp [w]; norm_num
  have hzGood :
      proxOp (admmPrimalTildeF errataAdmmF (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • w) =
        WithLp.toLp 2 ![1] := by
    rw [admmPrimalTildeF_neg_one_zero, hhalf_eq, proxOp_errataAdmmF (inv_pos.mpr h2) wHalf]
    ext i; fin_cases i; simp [wHalf]; norm_num
  refine ⟨mem_fixSet_iff.mpr hadmm, hzBad, hzGood, ?_, ?_⟩
  · intro hmin
    have hmem : (WithLp.toLp 2 ![1], WithLp.toLp 2 ![1]) ∈
        {q : Euc 1 × Euc 1 | (-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin q.1 +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin q.2 = 0} := by
      simp [Matrix.toEuclideanLin]
    have hle := hmin hmem
    rw [hzBad] at hle
    simp only [errataAdmmF_apply, errataAdmmG_apply, Matrix.cons_val_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    norm_num at hle
  · rw [hzGood, isMinOn_iff]
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) hxy
    simp [Matrix.toEuclideanLin] at h0
    have hx0 : y 0 = x 0 := by linarith
    simp only [errataAdmmF_apply, errataAdmmG_apply, Matrix.cons_val_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hx0]
    nlinarith [sq_nonneg (x 0 - 1)]

/-! ### 2. ADMM Dual Update and Dual DR Equivalence -/

/-- Strongly convex 1D quadratic objective $q(x) = \frac{1}{2} x_0^2$. -/
@[expose] noncomputable def errata6Quad (x : Euc 1) : EReal :=
  (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding for `errata6Quad`. -/
theorem errata6Quad_def :
    errata6Quad = fun x : Euc 1 ↦ (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : EReal) :=
  rfl

/-- Evaluation lemma for `errata6Quad`. -/
@[simp]
theorem errata6Quad_apply (x : Euc 1) :
    errata6Quad x = (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : EReal) :=
  rfl

private theorem inGamma0_errata6Quad : VariationalAnalysis.InGamma0 errata6Quad := by
  have hc : Continuous (fun x : Euc 1 ↦ (1 / 2 : ℝ) * (x 0) ^ 2) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.pow 2)
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, by
    rw [show errata6Quad = _ from funext errata6Quad_apply]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous, fun p hp q hq a b ha hb
      hab ↦ ?_⟩
  simp only [mem_ofPred_eq, errata6Quad_apply, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  rw [show (1 / 2 : ℝ) * (a * p.1 0 + b * q.1 0) ^ 2 = (a + b) * (a * ((1 / 2 : ℝ) *
      (p.1 0) ^ 2) + b * ((1 / 2 : ℝ) * (q.1 0) ^ 2)) -
      (1 / 2 : ℝ) * a * b * (p.1 0 - q.1 0) ^ 2 by ring, hab, one_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (p.1 0 - q.1 0)]

private theorem mem_subdifferential_errata6Quad_iff (x v : Euc 1) :
    v ∈ TauCeti.subdifferential (innerₗ (Euc 1)) errata6Quad x ↔ v = x := by
  rw [errata6Quad_def, TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun h ↦ ?_, fun hv z ↦ ?_⟩
  · have hv0 := h v
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hv0
    ext i; fin_cases i; change v 0 = x 0; nlinarith [sq_nonneg (v 0 - x 0)]
  · subst hv
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    nlinarith [sq_nonneg (z 0 - v 0)]

private theorem admmDualG_errata6 (u : Euc 1) :
    admmDualG errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ) u = errata6Quad u := by
  have hT : -((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin u) = -u := by
    ext i; fin_cases i; simp [Matrix.toEuclideanLin]
  rw [admmDualG_apply, hT,
    TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (Euc 1))
      ((mem_subdifferential_errata6Quad_iff (-u) (-u)).mpr rfl)]
  simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.neg_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    errata6Quad_apply, ← EReal.coe_sub]
  congr 1; ring

private theorem admmDualF_errata6 (u : Euc 1) :
    admmDualF errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) u =
      (((1 / 2 : ℝ) * (u 0) ^ 2 + u 0 : ℝ) : EReal) := by
  have hG : TauCeti.fenchelConjugate (innerₗ (Euc 1)) errata6Quad
      (-((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin u)) = errata6Quad u := by
    simpa [admmDualG_apply] using admmDualG_errata6 u
  rw [admmDualF_apply, hG, errata6Quad_apply, ← EReal.coe_add]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, mul_one]

private theorem inGamma0_admmDualF_errata6 : VariationalAnalysis.InGamma0
    (admmDualF errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1])) := by
  have hfn : admmDualF errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) =
      fun u : Euc 1 ↦ (((1 / 2 : ℝ) * (u 0) ^ 2 + u 0 : ℝ) : EReal) := funext admmDualF_errata6
  have hc : Continuous (fun u : Euc 1 ↦ (1 / 2 : ℝ) * (u 0) ^ 2 + u 0) :=
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.pow 2)).add
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  refine ⟨⟨fun _ ↦ by rw [hfn]; exact EReal.coe_ne_bot _, 0, by
      rw [hfn]; exact EReal.coe_ne_top _⟩,
    by rw [hfn]; exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous,
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, hfn, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  rw [show (1 / 2 : ℝ) * (a * p.1 0 + b * q.1 0) ^ 2 + (a * p.1 0 + b * q.1 0) =
      (a + b) * (a * ((1 / 2 : ℝ) * (p.1 0) ^ 2) + b * ((1 / 2 : ℝ) * (q.1 0) ^ 2)) -
      (1 / 2 : ℝ) * a * b * (p.1 0 - q.1 0) ^ 2 + (a * p.1 0 + b * q.1 0) by ring, hab, one_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (p.1 0 - q.1 0)]

private theorem proxOp_admmDualG_errata6 {γ : ℝ} (hγ : 0 < γ) (u : Euc 1) :
    proxOp (admmDualG errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ)) γ u =
      WithLp.toLp 2 ![u 0 / (1 + γ)] := by
  have hg : VariationalAnalysis.InGamma0 (admmDualG errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    by rw [show admmDualG errata6Quad _ = errata6Quad from funext admmDualG_errata6]
       exact inGamma0_errata6Quad
  symm; rw [proxOp_eq_iff_mem_subdifferential hg hγ,
    show admmDualG errata6Quad _ = errata6Quad from funext admmDualG_errata6,
    mem_subdifferential_errata6Quad_iff]
  ext i; fin_cases i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; dsimp
  field_simp [hγ.ne', show 1 + γ ≠ 0 by linarith]; ring

private theorem proxOp_admmDualF_errata6 {γ : ℝ} (hγ : 0 < γ) (u : Euc 1) :
    proxOp (admmDualF errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1])) γ u =
      WithLp.toLp 2 ![(u 0 - γ) / (1 + γ)] := by
  symm; rw [proxOp_eq_iff_mem_subdifferential inGamma0_admmDualF_errata6 hγ,
    show admmDualF errata6Quad _ _ = fun z : Euc 1 ↦
      (((1 / 2 : ℝ) * (z 0) ^ 2 + z 0 : ℝ) : EReal) from funext admmDualF_errata6,
    TauCeti.mem_subdifferential_coe_iff]
  intro z
  simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.cons_val_zero]
  have hden : 1 + γ ≠ 0 := by linarith
  have hgrad : γ⁻¹ * (u 0 - (u 0 - γ) / (1 + γ)) = (u 0 - γ) / (1 + γ) + 1 := by
    field_simp [hγ.ne', hden]; ring
  rw [hgrad]; nlinarith [sq_nonneg (z 0 - (u 0 - γ) / (1 + γ))]

/-- Refutation of the verbatim dual update and dual DR parameter/ordering claim in
`\label{algo.ADMM}`: for $f(x) = \frac{1}{2} x_0^2$, $g(y) = \frac{1}{2} y_0^2$,
$A = B = c = 1$, $\rho = 3$, and $y_0 = w_0 = 0$, the verbatim update
$w_1^{\mathrm{bad}} = w_0 + A x_1 + B y_1 - c = -1/16$ violates $-B^\top w_1^{\mathrm{bad}} \in
\partial g(y_1)$ and disagrees with dual DR under $(\hat{f}, \hat{g}, 1/\rho)$ as well as
$(\hat{g}, \hat{f}, \rho)$, whereas the unscaled dual update
$w_1 = w_0 + \rho(A x_1 + B y_1 - c) = -3/16$ preserves $-B^\top w_1 \in \partial g(y_1)$ and
evolves $v = w - \rho B y$ via `drOp (admmDualG g B) (admmDualF f A c) ρ (1 / 2)` (parameter
$\rho$ and order $(\hat{g}, \hat{f})$, differing from `drOp (admmDualF) (admmDualG) ρ⁻¹ (1 / 2)`
and from the scaled update $u_1 - B y_1$). -/
theorem errata6_algoADMM_dualStep_mismatch :
    let f := errata6Quad; let g := errata6Quad
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Euc 1 := WithLp.toLp 2 ![1]; let ρ : ℝ := 3; let y₀ : Euc 1 := 0; let w₀ : Euc 1 := 0
    let x₁ : Euc 1 := WithLp.toLp 2 ![3 / 4]; let y₁ : Euc 1 := WithLp.toLp 2 ![3 / 16]
    let w₁Bad : Euc 1 := w₀ + (A.toEuclideanLin x₁ + B.toEuclideanLin y₁ - c)
    let w₁Good : Euc 1 := w₀ + ρ • (A.toEuclideanLin x₁ + B.toEuclideanLin y₁ - c)
    VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      -(Bᵀ.toEuclideanLin w₀) ∈ TauCeti.subdifferential (innerₗ (Euc 1)) g y₀ ∧
      IsMinOn (fun x : Euc 1 ↦ f x + ((⟪w₀, A.toEuclideanLin x + B.toEuclideanLin y₀ - c⟫_ℝ +
        (ρ / 2) * ‖A.toEuclideanLin x + B.toEuclideanLin y₀ - c‖ ^ 2 : ℝ) : EReal))
        Set.univ x₁ ∧
      IsMinOn (fun y : Euc 1 ↦ g y + ((⟪w₀, A.toEuclideanLin x₁ + B.toEuclideanLin y - c⟫_ℝ +
        (ρ / 2) * ‖A.toEuclideanLin x₁ + B.toEuclideanLin y - c‖ ^ 2 : ℝ) : EReal))
        Set.univ y₁ ∧
      -(Bᵀ.toEuclideanLin w₁Bad) ∉ TauCeti.subdifferential (innerₗ (Euc 1)) g y₁ ∧
      w₁Bad ≠ drOp (admmDualF f A c) (admmDualG g B) ρ⁻¹ (1 / 2) w₀ ∧
      w₁Bad - B.toEuclideanLin y₁ ≠
        drOp (admmDualF f A c) (admmDualG g B) ρ⁻¹ (1 / 2) (w₀ - B.toEuclideanLin y₀) ∧
      w₁Bad - ρ • B.toEuclideanLin y₁ ≠
        drOp (admmDualG g B) (admmDualF f A c) ρ (1 / 2) (w₀ - ρ • B.toEuclideanLin y₀) ∧
      -(Bᵀ.toEuclideanLin w₁Good) ∈ TauCeti.subdifferential (innerₗ (Euc 1)) g y₁ ∧
      w₁Good - ρ • B.toEuclideanLin y₁ =
        drOp (admmDualG g B) (admmDualF f A c) ρ (1 / 2) (w₀ - ρ • B.toEuclideanLin y₀) ∧
      w₁Good ≠ drOp (admmDualF f A c) (admmDualG g B) ρ⁻¹ (1 / 2) w₀ ∧
      w₁Good - ρ • B.toEuclideanLin y₁ ≠
        drOp (admmDualF f A c) (admmDualG g B) ρ⁻¹ (1 / 2) (w₀ - ρ • B.toEuclideanLin y₀) := by
  dsimp only
  have h1 : ∀ u : Euc 1, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u = u := fun u ↦ by
    ext i; fin_cases i; simp [Matrix.toEuclideanLin]
  have h1T : ∀ u : Euc 1, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin u = u := fun u ↦ by
    ext i; fin_cases i; simp [Matrix.toEuclideanLin]
  have hhatG : VariationalAnalysis.InGamma0
      (admmDualG errata6Quad (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [show admmDualG errata6Quad _ = errata6Quad from funext admmDualG_errata6]
    exact inGamma0_errata6Quad
  have hy₀_sub : -((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin 0) ∈
      TauCeti.subdifferential (innerₗ (Euc 1)) errata6Quad 0 := by
    rw [h1T, neg_zero, mem_subdifferential_errata6Quad_iff]
  have hx_min : IsMinOn (fun x : Euc 1 ↦ errata6Quad x +
      ((⟪(0 : Euc 1), (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin 0 - WithLp.toLp 2 ![1]⟫_ℝ +
        ((3 : ℝ) / 2) * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin 0 - WithLp.toLp 2 ![1]‖ ^ 2 : ℝ) :
        EReal)) Set.univ (WithLp.toLp 2 ![3 / 4]) := by
    rw [isMinOn_univ_iff]; intro x
    simp only [h1, add_zero, inner_zero_left, zero_add, errata6Quad_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (x 0 - 3 / 4)]
  have hy_min : IsMinOn (fun y : Euc 1 ↦ errata6Quad y +
      ((⟪(0 : Euc 1), (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![3 / 4]) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y - WithLp.toLp 2 ![1]⟫_ℝ +
        ((3 : ℝ) / 2) * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![3 / 4]) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y - WithLp.toLp 2 ![1]‖ ^ 2 : ℝ) :
        EReal)) Set.univ (WithLp.toLp 2 ![3 / 16]) := by
    rw [isMinOn_univ_iff]; intro y
    simp only [h1, inner_zero_left, zero_add, errata6Quad_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero]
    nlinarith [sq_nonneg (y 0 - 3 / 16)]
  obtain ⟨hgood_sub, hgood_dr⟩ := unscaledAdmmStep_eq_drOp_dual inGamma0_errata6Quad
    inGamma0_errata6Quad inGamma0_admmDualF_errata6 hhatG (by norm_num : (0 : ℝ) < 3)
    hy₀_sub hx_min hy_min rfl
  have hdr_fg : drOp (admmDualF errata6Quad 1 (WithLp.toLp 2 ![1]))
      (admmDualG errata6Quad 1) (3 : ℝ)⁻¹ (1 / 2) 0 = WithLp.toLp 2 ![-1 / 8] := by
    rw [drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply,
      proxOp_admmDualF_errata6 (by norm_num)]
    have hp1 : WithLp.toLp 2 ![((0 : Euc 1) 0 - (3 : ℝ)⁻¹) / (1 + (3 : ℝ)⁻¹)] =
        WithLp.toLp 2 ![-1 / 4] := by ext i; fin_cases i; simp; norm_num
    rw [hp1, show (2 : ℝ) • WithLp.toLp 2 ![-1 / 4] - (0 : Euc 1) = WithLp.toLp 2 ![-1 / 2] by
        ext i; fin_cases i; simp; norm_num, proxOp_admmDualG_errata6 (by norm_num)]
    ext i; fin_cases i; simp; norm_num
  have hdr_gf : drOp (admmDualG errata6Quad 1)
      (admmDualF errata6Quad 1 (WithLp.toLp 2 ![1])) 3 (1 / 2) 0 = WithLp.toLp 2 ![-3 / 4] := by
    rw [drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply,
      proxOp_admmDualG_errata6 (by norm_num),
      show WithLp.toLp 2 ![(0 : Euc 1) 0 / (1 + (3 : ℝ))] = 0 by ext i; fin_cases i; simp,
      show (2 : ℝ) • (0 : Euc 1) - 0 = 0 by module, proxOp_admmDualF_errata6 (by norm_num)]
    ext i; fin_cases i; simp; norm_num
  refine ⟨inGamma0_errata6Quad, inGamma0_errata6Quad, hy₀_sub, hx_min, hy_min, ?_, ?_, ?_, ?_,
    hgood_sub, hgood_dr, ?_, ?_⟩
  · rw [h1T, mem_subdifferential_errata6Quad_iff]
    refine ne_of_apply_ne (fun v : Euc 1 ↦ v 0) ?_; simp; norm_num
  · rw [hdr_fg]; refine ne_of_apply_ne (fun v : Euc 1 ↦ v 0) ?_; simp; norm_num
  · simp only [h1, sub_zero]; rw [hdr_fg]
    refine ne_of_apply_ne (fun v : Euc 1 ↦ v 0) ?_; simp; norm_num
  · simp only [h1, smul_zero, sub_zero]; rw [hdr_gf]
    refine ne_of_apply_ne (fun v : Euc 1 ↦ v 0) ?_; simp; norm_num
  · rw [hdr_fg]; refine ne_of_apply_ne (fun v : Euc 1 ↦ v 0) ?_; simp; norm_num
  · simp only [h1, smul_zero, sub_zero]; rw [hdr_fg]
    refine ne_of_apply_ne (fun v : Euc 1 ↦ v 0) ?_; simp; norm_num

/-! ### 3. Proximal-Gradient Fixed Points for $\lambda \ne \gamma$ -/

/-- Quadratic 1D smooth objective $f(x) = \frac{1}{2} x_0^2$. -/
@[expose] noncomputable def errataPgF (x : Euc 1) : ℝ := (1 / 2 : ℝ) * (x 0) ^ 2

/-- Definitional unfolding for `errataPgF`. -/
theorem errataPgF_def : errataPgF = fun x : Euc 1 ↦ (1 / 2 : ℝ) * (x 0) ^ 2 := rfl

/-- Evaluation lemma for `errataPgF`. -/
@[simp]
theorem errataPgF_apply (x : Euc 1) : errataPgF x = (1 / 2 : ℝ) * (x 0) ^ 2 := rfl

/-- Linear 1D objective $g(x) = -x_0$. -/
@[expose] def errataPgG (x : Euc 1) : EReal := ((-(x 0) : ℝ) : EReal)

/-- Definitional unfolding for `errataPgG`. -/
theorem errataPgG_def : errataPgG = fun x : Euc 1 ↦ ((-(x 0) : ℝ) : EReal) := rfl

/-- Evaluation lemma for `errataPgG`. -/
@[simp]
theorem errataPgG_apply (x : Euc 1) : errataPgG x = ((-(x 0) : ℝ) : EReal) := rfl

private theorem hasGradientAt_errataPgF (x : Euc 1) :
    HasGradientAt errataPgF x x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, errataPgF_def]
  have h0 : HasFDerivAt (fun z : Euc 1 ↦ z 0) (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  have hsq : HasFDerivAt (fun z : Euc 1 ↦ (1 / 2 : ℝ) * (z 0) ^ 2)
      ((x 0) • (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ)) x := by
    convert (h0.pow 2).const_mul (1 / 2 : ℝ) using 1
    ext v
    simp [EuclideanSpace.proj]
    ring
  have hderiv : innerSL ℝ x = (x 0) • (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) := by
    ext v
    simp [innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.proj]; ring
  rwa [hderiv]

/-- `errataPgF` is everywhere differentiable on $\mathbb{R}^1$. -/
theorem differentiable_errataPgF : Differentiable ℝ errataPgF :=
  fun x ↦ (hasGradientAt_errataPgF x).differentiableAt

/-- Closed-form gradient $\nabla f(x) = x$. -/
@[simp]
theorem gradient_errataPgF (x : Euc 1) : gradient errataPgF x = x :=
  (hasGradientAt_errataPgF x).gradient

/-- `errataPgF` is globally convex on $\mathbb{R}^1$. -/
theorem convexOn_errataPgF : ConvexOn ℝ Set.univ errataPgF := by
  refine (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_errataPgF x)).mpr ?_
  intro x _ y _
  simp only [errataPgF_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  nlinarith [sq_nonneg (y 0 - x 0)]

/-- $\nabla f = \mathrm{id}$ is $1$-Lipschitz. -/
theorem lipschitzWith_gradient_errataPgF :
    LipschitzWith (1 : ℝ≥0) (gradient errataPgF) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  simp

/-- `errataPgF` is PLQ on $\mathbb{R}^1$. -/
theorem isPLQFunction_errataPgF :
    IsPLQFunction (fun x : Euc 1 ↦ (errataPgF x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, 1, ![Set.univ], ![1], ![0], ![0], fun i ↦ ?_, ?_,
    fun i x _ ↦ ?_⟩
  · fin_cases i
    exact ⟨⟨0, Set.mem_univ _⟩, TauCeti.isConvexPolyhedron_univ, Matrix.isSymm_one⟩
  · ext x
    simp only [mem_ofPred_eq, ne_eq, EReal.coe_ne_top, not_false_eq_true, mem_iUnion, true_iff]
    exact ⟨0, Set.mem_univ _⟩
  · fin_cases i
    simp [errataPgF_apply, Matrix.toEuclideanLin, EuclideanSpace.norm_sq_eq]

/-- `errataPgG` belongs to $\Gamma_0(\mathbb{R}^1)$. -/
theorem inGamma0_errataPgG : VariationalAnalysis.InGamma0 errataPgG := by
  have hc : Continuous (fun x : Euc 1 ↦ -x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.neg
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, by
    rw [show errataPgG = _ from funext errataPgG_apply]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous, fun p hp q hq a b ha hb
      hab ↦ ?_⟩
  simp only [mem_ofPred_eq, errataPgG_apply, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- `errataPgG` is PLQ on $\mathbb{R}^1$. -/
theorem isPLQFunction_errataPgG : IsPLQFunction errataPgG := by
  refine IsPLFunction.isPLQFunction ⟨fun _ ↦ EReal.coe_ne_bot _, 1, ![Set.univ],
    ![WithLp.toLp 2 ![-1]], ![0], fun i ↦ ?_, ?_, fun i x _ ↦ ?_⟩
  · fin_cases i
    exact ⟨⟨0, Set.mem_univ _⟩, TauCeti.isConvexPolyhedron_univ⟩
  · ext x
    simp only [mem_ofPred_eq, errataPgG_apply, ne_eq, EReal.coe_ne_top, not_false_eq_true,
      mem_iUnion, true_iff]
    exact ⟨0, Set.mem_univ _⟩
  · fin_cases i
    simp [errataPgG_apply, PiLp.inner_apply]

private theorem proxOp_errataPgG {γ : ℝ} (hγ : 0 < γ) (u : Euc 1) :
    proxOp errataPgG γ u = WithLp.toLp 2 ![u 0 + γ] := by
  symm
  rw [proxOp_eq_iff_mem_subdifferential inGamma0_errataPgG hγ, TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [innerₗ_apply_apply, errataPgG_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero]
  have hp : γ⁻¹ * (u 0 - (u 0 + γ)) = -1 := by field_simp [hγ.ne']; ring
  rw [hp]
  linarith

/-- Closed form `pgOp errataPgF errataPgG 1 2 x = (2)` for every $x \in \mathbb{R}^1$. -/
theorem pgOp_errataPgF_errataPgG (x : Euc 1) :
    pgOp errataPgF errataPgG 1 2 x = WithLp.toLp 2 ![2] := by
  rw [pgOp_apply, gradient_errataPgF, one_smul, sub_self,
    proxOp_errataPgG (by norm_num : (0 : ℝ) < 2)]
  ext i; fin_cases i; simp

/-- Refutation of fixed-point optimality for `pgOp` when $\lambda \ne \gamma$
(`\label{lem:fix.p.opt.con}`, item (5), and `\label{prop:linconv}`, item (ii)): with
$f(x) = \frac{1}{2} x_0^2$ ($1$-smooth), $g(x) = -x_0$ (PLQ in $\Gamma_0$), $\lambda = 1$,
and $\gamma = 2$, $x_{\mathrm{fix}} = (2) \in \mathcal{F}_{F_{PG}}$ fails both
$0 \in \nabla f(x) + \partial g(x)$ and global optimality of $f + g$, whereas the unique
minimizer $x_{\mathrm{opt}} = (1)$ is not fixed by $F_{PG}$. -/
theorem errata7_pgOp_fixSet_ne_isMinOn :
    let xFix : Euc 1 := WithLp.toLp 2 ![2]
    let xOpt : Euc 1 := WithLp.toLp 2 ![1]
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 / (1 : ℝ) ∧ (0 : ℝ) < 2 ∧
      LipschitzWith (1 : ℝ≥0) (gradient errataPgF) ∧
      IsPLQFunction (fun x : Euc 1 ↦ (errataPgF x : EReal)) ∧
      VariationalAnalysis.InGamma0 errataPgG ∧
      IsPLQFunction errataPgG ∧
      xFix ∈ fixSet (pgOp errataPgF errataPgG 1 2) ∧
      (¬ ∃ v ∈ TauCeti.subdifferential (innerₗ (Euc 1)) errataPgG xFix,
        gradient errataPgF xFix + v = 0) ∧
      ¬ IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ xFix ∧
      IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ xOpt ∧
      xOpt ∉ fixSet (pgOp errataPgF errataPgG 1 2) ∧
      fixSet (pgOp errataPgF errataPgG 1 2) ≠
        {x : Euc 1 | IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ x} := by
  dsimp only
  let xFix : Euc 1 := WithLp.toLp 2 ![2]
  let xOpt : Euc 1 := WithLp.toLp 2 ![1]
  have hxFix : xFix ∈ fixSet (pgOp errataPgF errataPgG 1 2) :=
    mem_fixSet_iff.mpr (pgOp_errataPgF_errataPgG xFix)
  have hnotSub : ¬ ∃ v ∈ TauCeti.subdifferential (innerₗ (Euc 1)) errataPgG xFix,
      gradient errataPgF xFix + v = 0 := by
    rintro ⟨v, hv, hv0⟩
    rw [TauCeti.mem_subdifferential_iff] at hv
    have hz := hv.2.2 (WithLp.toLp 2 ![1])
    have hv_zero : v 0 = -2 := by
      have h0 := congrArg (fun u : Euc 1 ↦ u 0) hv0
      simp only [gradient_errataPgF, PiLp.add_apply, PiLp.zero_apply, xFix,
        Matrix.cons_val_zero] at h0
      linarith
    simp only [innerₗ_apply_apply, errataPgG_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, xFix, Matrix.cons_val_zero, hv_zero] at hz
    norm_num at hz
  have hxOpt_min : IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ xOpt := by
    rw [isMinOn_univ_iff]
    intro z
    simp only [errataPgF_apply, errataPgG_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      xOpt, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (z 0 - 1)]
  have hxFix_notMin :
      ¬ IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ xFix := by
    intro hmin
    have hle := hmin (Set.mem_univ xOpt)
    simp only [errataPgF_apply, errataPgG_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      xFix, xOpt, Matrix.cons_val_zero] at hle
    norm_num at hle
  have hxOpt_notFix : xOpt ∉ fixSet (pgOp errataPgF errataPgG 1 2) := by
    rw [mem_fixSet_iff, pgOp_errataPgF_errataPgG]
    intro h
    have h0 := congrArg (fun u : Euc 1 ↦ u 0) h
    simp [xOpt] at h0
  have hne : fixSet (pgOp errataPgF errataPgG 1 2) ≠
      {x : Euc 1 | IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ x} := by
    intro heq
    have hmem : xFix ∈ {x : Euc 1 |
        IsMinOn (fun z : Euc 1 ↦ (errataPgF z : EReal) + errataPgG z) Set.univ x} :=
      heq ▸ hxFix
    exact hxFix_notMin hmem
  exact ⟨by norm_num, by norm_num, by norm_num, lipschitzWith_gradient_errataPgF,
    isPLQFunction_errataPgF, inGamma0_errataPgG, isPLQFunction_errataPgG, hxFix, hnotSub,
    hxFix_notMin, hxOpt_min, hxOpt_notFix, hne⟩

/-! ### 4. Omitted Existence and ADMM Dual-Finiteness in Proposition 5 -/

/-- Linear 1D objective $f(x) = x_0$. -/
@[expose] def errataLinearObj (x : Euc 1) : ℝ := x 0

/-- Definitional unfolding for `errataLinearObj`. -/
theorem errataLinearObj_def : errataLinearObj = fun x : Euc 1 ↦ x 0 := rfl

/-- Evaluation lemma for `errataLinearObj`. -/
@[simp]
theorem errataLinearObj_apply (x : Euc 1) : errataLinearObj x = x 0 := rfl

/-- Extended-real linear 1D objective $f(x) = x_0$. -/
@[expose] def errataLinearObjE (x : Euc 1) : EReal := ((x 0 : ℝ) : EReal)

/-- Definitional unfolding for `errataLinearObjE`. -/
theorem errataLinearObjE_def : errataLinearObjE = fun x : Euc 1 ↦ ((x 0 : ℝ) : EReal) := rfl

/-- Evaluation lemma for `errataLinearObjE`. -/
@[simp]
theorem errataLinearObjE_apply (x : Euc 1) : errataLinearObjE x = ((x 0 : ℝ) : EReal) := rfl

private theorem hasGradientAt_errataLinearObj (x : Euc 1) :
    HasGradientAt errataLinearObj (WithLp.toLp 2 ![1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, errataLinearObj_def]
  have hderiv : innerSL ℝ (WithLp.toLp 2 ![1]) =
      (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) := by
    ext v
    simp [innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.proj]
  rw [hderiv]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt

/-- `errataLinearObj` is differentiable with constant gradient $(1)$. -/
theorem differentiable_errataLinearObj : Differentiable ℝ errataLinearObj :=
  fun x ↦ (hasGradientAt_errataLinearObj x).differentiableAt

/-- Constant gradient $\nabla f(x) = (1)$. -/
@[simp]
theorem gradient_errataLinearObj (x : Euc 1) :
    gradient errataLinearObj x = WithLp.toLp 2 ![1] :=
  (hasGradientAt_errataLinearObj x).gradient

/-- `errataLinearObj` is globally convex on $\mathbb{R}^1$. -/
theorem convexOn_errataLinearObj : ConvexOn ℝ Set.univ errataLinearObj := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [errataLinearObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rfl

/-- $\nabla f$ is $1$-Lipschitz. -/
theorem lipschitzWith_gradient_errataLinearObj :
    LipschitzWith (1 : ℝ≥0) (gradient errataLinearObj) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  simp [norm_nonneg]

/-- `errataLinearObjE` belongs to $\Gamma_0(\mathbb{R}^1)$. -/
theorem inGamma0_errataLinearObjE : VariationalAnalysis.InGamma0 errataLinearObjE := by
  have hc : Continuous (fun x : Euc 1 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, by
    rw [show errataLinearObjE = _ from funext errataLinearObjE_apply]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous, fun p hp q hq a b ha hb
      hab ↦ ?_⟩
  simp only [mem_ofPred_eq, errataLinearObjE_apply, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- `errataLinearObjE` is PLQ on $\mathbb{R}^1$. -/
theorem isPLQFunction_errataLinearObjE : IsPLQFunction errataLinearObjE := by
  refine IsPLFunction.isPLQFunction ⟨fun _ ↦ EReal.coe_ne_bot _, 1, ![Set.univ],
    ![WithLp.toLp 2 ![1]], ![0], fun i ↦ ?_, ?_, fun i x _ ↦ ?_⟩
  · fin_cases i
    exact ⟨⟨0, Set.mem_univ _⟩, TauCeti.isConvexPolyhedron_univ⟩
  · ext x; simp [errataLinearObjE_apply, EReal.coe_ne_top]
  · fin_cases i
    simp [errataLinearObjE_apply, PiLp.inner_apply]

private theorem proxOp_errataLinearObjE {γ : ℝ} (hγ : 0 < γ) (u : Euc 1) :
    proxOp errataLinearObjE γ u = WithLp.toLp 2 ![u 0 - γ] := by
  symm
  rw [proxOp_eq_iff_mem_subdifferential inGamma0_errataLinearObjE hγ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [innerₗ_apply_apply, errataLinearObjE_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero]
  have hp : γ⁻¹ * (u 0 - (u 0 - γ)) = 1 := by field_simp [hγ.ne']; ring
  rw [hp]
  linarith

private theorem iterate_shift_neg_one {T : Euc 1 → Euc 1}
    (hstep : ∀ u : Euc 1, T u = WithLp.toLp 2 ![u 0 - 1]) (k : ℕ) :
    (T^[k] 0) 0 = -(k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hstep]
    simp [ih]
    ring

private theorem not_tendsto_iterate_shift {T : Euc 1 → Euc 1}
    (hstep : ∀ u : Euc 1, T u = WithLp.toLp 2 ![u 0 - 1]) :
    ¬ ∃ xStar : Euc 1, Tendsto (fun k : ℕ ↦ T^[k] 0) atTop (𝓝 xStar) := by
  rintro ⟨xStar, hlim⟩
  have h0 : Tendsto (fun k : ℕ ↦ (T^[k] 0) 0) atTop (𝓝 (xStar 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.tendsto xStar).comp hlim
  have h0' : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop (𝓝 (xStar 0)) := by
    simpa [iterate_shift_neg_one hstep] using h0
  obtain ⟨N, hN⟩ := exists_nat_gt (-xStar 0 + 1)
  have hev := (tendsto_order.1 h0').1 (xStar 0 - 1) (by linarith)
  obtain ⟨k, hkl, hkN⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
  linarith

/-- Refutation of local linear convergence without assuming
$\mathcal{F}_F \ne \emptyset$: $f(x) = x_0$ is in $\Gamma_0$, PLQ, differentiable, convex, and
$1$-smooth (with $\lambda = 1 \in (0, 2/1)$ and $\gamma = 1 > 0$), yet
$\mathcal{F}_{F_{prox}} = \mathcal{F}_{F_{GD}} = \emptyset$ and both proximal-point and
gradient-descent iterations diverge from $0$. -/
theorem errata8_prop5_empty_fixSet_and_divergent :
    VariationalAnalysis.InGamma0 errataLinearObjE ∧
      IsPLQFunction errataLinearObjE ∧
      ConvexOn ℝ Set.univ errataLinearObj ∧
      Differentiable ℝ errataLinearObj ∧
      LipschitzWith (1 : ℝ≥0) (gradient errataLinearObj) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 / (1 : ℝ) ∧
      fixSet (proxOp errataLinearObjE 1) = ∅ ∧
      fixSet (gdOp errataLinearObj 1) = ∅ ∧
      (¬ ∃ xStar : Euc 1, Tendsto (fun k : ℕ ↦ (proxOp errataLinearObjE 1)^[k] 0)
        atTop (𝓝 xStar)) ∧
      (¬ ∃ xStar : Euc 1, Tendsto (fun k : ℕ ↦ (gdOp errataLinearObj 1)^[k] 0)
        atTop (𝓝 xStar)) := by
  have hprox_step : ∀ u : Euc 1, proxOp errataLinearObjE 1 u = WithLp.toLp 2 ![u 0 - 1] :=
    proxOp_errataLinearObjE one_pos
  have hgd_step : ∀ u : Euc 1, gdOp errataLinearObj 1 u = WithLp.toLp 2 ![u 0 - 1] := fun u ↦ by
    ext i; fin_cases i; simp [gdOp_apply]
  have hprox_empty : fixSet (proxOp errataLinearObjE 1) = ∅ := by
    ext x
    simp only [mem_fixSet_iff, mem_empty_iff_false, iff_false]
    intro hx
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) hx
    rw [hprox_step] at h0
    simp at h0
  have hgd_empty : fixSet (gdOp errataLinearObj 1) = ∅ := by
    ext x
    simp only [mem_fixSet_iff, mem_empty_iff_false, iff_false]
    intro hx
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) hx
    rw [hgd_step] at h0
    simp at h0
  exact ⟨inGamma0_errataLinearObjE, isPLQFunction_errataLinearObjE, convexOn_errataLinearObj,
    differentiable_errataLinearObj, lipschitzWith_gradient_errataLinearObj, by norm_num,
    by norm_num, hprox_empty, hgd_empty, not_tendsto_iterate_shift hprox_step,
    not_tendsto_iterate_shift hgd_step⟩

/-- Witness that the empty set $S = \emptyset \subset \mathbb{R}^1$ is a convex polyhedron,
showing why PLQ gradient-projection convergence requires `S.Nonempty`
for $F_{GP}$. -/
theorem errata8_empty_convex_polyhedron :
    TauCeti.IsConvexPolyhedron (∅ : Set (Euc 1)) :=
  TauCeti.isConvexPolyhedron_empty

/-- Refutation of PLQ ADMM linear convergence without dual finiteness:
for $f(x) = -x_0$ ($\Gamma_0$ and PLQ), $A = 0$, and $c = 0$, the dual function satisfies
$\hat{f}(y) = \top$ everywhere and the primal infimal projection has
$\tilde{f}(0) = \bot$, violating $\tilde{f} \in \Gamma_0$ and `IsPLQFunction` (hence requiring
$\exists y, \hat{f}(y) < \infty$ in Rockafellar--Wets Prop. 11.32(b)). -/
theorem errata8_admm_dual_top_and_primal_bot :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let c : Euc 1 := 0
    VariationalAnalysis.InGamma0 errataPgG ∧
      IsPLQFunction errataPgG ∧
      (∀ y : Euc 1, admmDualF errataPgG A c y = ⊤) ∧
      admmPrimalTildeF errataPgG A c 0 = ⊥ ∧
      ¬ VariationalAnalysis.InGamma0 (admmPrimalTildeF errataPgG A c) ∧
      ¬ IsPLQFunction (admmPrimalTildeF errataPgG A c) := by
  dsimp only
  have hdual : ∀ y : Euc 1, admmDualF errataPgG (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 y = ⊤ := by
    intro y
    rw [admmDualF_apply]
    have h0T : -((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin y) = 0 := by
      ext i; fin_cases i; simp [Matrix.toEuclideanLin]
    have hcy : ((⟪(0 : Euc 1), y⟫_ℝ : ℝ) : EReal) = 0 := by simp
    rw [h0T, hcy, add_zero]
    set s := TauCeti.fenchelConjugate (innerₗ (Euc 1)) errataPgG 0
    have hbound : ∀ r : ℝ, (r : EReal) ≤ s := fun r ↦ by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc 1)) errataPgG
        (WithLp.toLp 2 ![r]) 0
      simpa [innerₗ_apply_apply, errataPgG_apply] using h
    have hne_bot : s ≠ ⊥ := fun h ↦ absurd (hbound 0) (by rw [h]; simp)
    by_contra hne_top
    have hs_coe : (s.toReal : EReal) = s := EReal.coe_toReal hne_top hne_bot
    have hlt : ((s.toReal + 1 : ℝ) : EReal) ≤ (s.toReal : EReal) :=
      hs_coe.symm ▸ hbound (s.toReal + 1)
    rw [EReal.coe_le_coe_iff] at hlt
    linarith
  have hprimal : admmPrimalTildeF errataPgG (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = ⊥ := by
    rw [admmPrimalTildeF_def]
    set t := ⨅ (x : Euc 1) (_ : 0 - (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = 0),
      errataPgG x
    have hbound : ∀ r : ℝ, t ≤ (r : EReal) := fun r ↦ by
      have h0 : 0 - (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![-r]) = 0 := by
        ext i; fin_cases i; simp [Matrix.toEuclideanLin]
      refine (iInf₂_le (WithLp.toLp 2 ![-r]) h0).trans_eq ?_
      simp [errataPgG_apply]
    have hne_top : t ≠ ⊤ := fun h ↦ absurd (hbound 0) (by rw [h]; simp)
    by_contra hne_bot
    have ht_coe : (t.toReal : EReal) = t := EReal.coe_toReal hne_top hne_bot
    have hlt : (t.toReal : EReal) ≤ ((t.toReal - 1 : ℝ) : EReal) :=
      ht_coe.symm ▸ hbound (t.toReal - 1)
    rw [EReal.coe_le_coe_iff] at hlt
    linarith
  refine ⟨inGamma0_errataPgG, isPLQFunction_errataPgG, hdual, hprimal, ?_, ?_⟩
  · intro hg0
    exact hg0.ne_bot 0 hprimal
  · intro hplq
    exact hplq.1 0 hprimal

end Papers.arxiv_2510_27540
