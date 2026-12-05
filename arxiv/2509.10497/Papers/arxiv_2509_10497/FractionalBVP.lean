module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Hasanuzzaman, Abhishikta Das, Sumit Som,
   "Relation-Theoretic Banach Contraction Principle in Topological Spaces with an Application",
   arXiv:2509.10497 (v1), https://arxiv.org/abs/2509.10497, DOI:
   https://doi.org/10.1007/s40995-026-02013-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10497.FixedPoint
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Application to Caputo Fractional Boundary Value Problems

Formalizes Section 4 of `Manuscript_RTTBCP.tex`
(`arXiv:2509.10497v1`): existence, uniqueness, and integral-equation equivalence for solutions to
the nonlinear Caputo fractional differential equation
$$D^\zeta f(t) = h(t, f(t)), \qquad t \in [0, 1], \quad 1 < \zeta \le 2,$$
subject to the integral boundary conditions
$$f(0) = 0, \qquad I^1 f(1) = f'(0),$$
in the Banach space $\Omega = C([0, 1], \mathbb{R})$ equipped with the supremum metric $d_\infty$,
the pointwise partial order $(u, v) \in \mathcal{R} \iff \forall t \in [0, 1], u(t) \le v(t)$, and
$g(u, v) = d_\infty(u, v)$ (using the supremum metric rather than the unsigned supremum of line
489; see `Papers/arxiv_2509_10497/README.md`).
Subsection 4.1 (`ex41H`) is formalized in `Papers/arxiv_2509_10497/FractionalBVPExample.lean`.

## Main declarations

- `Papers.arxiv_2509_10497.clamp01`, `Papers.arxiv_2509_10497.liftFun`,
  `Papers.arxiv_2509_10497.fvpBdryConst`, `Papers.arxiv_2509_10497.fvpOp`: integral operator
  $T : C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$ of Equation (4.4).
- `Papers.arxiv_2509_10497.gamma_add_one_le_one`,
  `Papers.arxiv_2509_10497.one_le_gamma_add_one`: convexity bounds $\Gamma(\alpha + 1) \le 1 \le
  \Gamma(\zeta + 1)$ for $\alpha \in [0, 1]$ and $\zeta \ge 1$.
- `Papers.arxiv_2509_10497.caputo_bvp_unique_fixedPoint`,
  `Papers.arxiv_2509_10497.caputo_bvp_solution`: existence and uniqueness of the fixed point
  $u^* \in C([0, 1], \mathbb{R})$, Picard convergence from $\Omega(T; \le)$, and verification
  of the $C^1$ regularity, boundary conditions $v(0) = 0$, $\int_0^1 v(s)\, \mathrm{d}s = v'(0)$,
  and Caputo fractional differential equation.
- `Papers.arxiv_2509_10497.fvpOp_fixedPoint_of_caputo_bvp_solution`,
  `Papers.arxiv_2509_10497.caputo_bvp_solution_contDiff2_of_c1`: converse fixed-point
  equivalence for $C^2$ solutions and unconditional $C^1([0, 1])$ derivative regularity when
  $h \in C^1$ and $h(0, 0) = 0$.

## Source correspondence

- `Manuscript_RTTBCP.tex` (`arXiv:2509.10497v1`):
  - Section 4, Equations (4.1)–(4.4): `fvpOp`, `fvpOp_apply`, `fvpOp_eq_intervalIntegral`.
  - Section 4, Theorem 4.1: `fvpOp_isMapClosed`, `dist_fvpOp_le`,
    `fvpOp_relSelfSet_nonempty`, `caputo_bvp_unique_fixedPoint`, `caputo_bvp_solution`,
    `fvpOp_fixedPoint_of_caputo_bvp_solution`, `caputo_bvp_solution_contDiff2_of_c1`.
-/

@[expose] public section

namespace Papers.arxiv_2509_10497

open Filter MeasureTheory Set Topology

section GammaBounds

/-- By convexity of $\Gamma$ on $(0, \infty)$ and $\Gamma(1) = \Gamma(2) = 1$,
$\Gamma(\alpha + 1) \le 1$ for every $\alpha \in [0, 1]$. -/
theorem gamma_add_one_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.Gamma (α + 1) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Ioi 0) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
  simp only [smul_eq_mul] at hconv
  rw [show (1 - α) * (1 : ℝ) + α * (2 : ℝ) = α + 1 by ring, Real.Gamma_one,
    Real.Gamma_two] at hconv
  linarith

/-- By convexity of $\Gamma$ on $(0, \infty)$ and $\Gamma(1) = \Gamma(2) = 1$,
$1 \le \Gamma(\zeta + 1)$ for every $\zeta \ge 1$. -/
theorem one_le_gamma_add_one {ζ : ℝ} (hζ : 1 ≤ ζ) :
    1 ≤ Real.Gamma (ζ + 1) := by
  have hζ0 : 0 < ζ := by linarith
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    (mem_Ioi.mpr (by linarith : 0 < ζ + 1)) (div_nonneg (sub_nonneg.mpr hζ) hζ0.le)
    (div_nonneg zero_le_one hζ0.le) (by field_simp [hζ0.ne']; ring)
  simp only [smul_eq_mul] at hconv
  rw [show ((ζ - 1) / ζ) * (1 : ℝ) + (1 / ζ) * (ζ + 1) = 2 by field_simp [hζ0.ne']; ring,
    Real.Gamma_one, Real.Gamma_two] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hζ0.le
  rw [mul_one, show ζ * ((ζ - 1) / ζ * 1 + 1 / ζ * Real.Gamma (ζ + 1)) =
    (ζ - 1) + Real.Gamma (ζ + 1) by field_simp [hζ0.ne']] at hmul
  linarith

end GammaBounds

section OperatorDefs

/-- Continuous retraction of $\mathbb{R}$ onto $[0, 1]$. -/
def clamp01 (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `clamp01` is continuous on $\mathbb{R}$. -/
theorem continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- On $[0, 1]$, `clamp01` acts as the identity. -/
@[simp, grind =]
theorem clamp01_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clamp01 t : ℝ) = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private lemma clamp01_eq_mk {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = ⟨t, ht⟩ :=
  Subtype.ext (clamp01_of_mem_Icc ht)

/-- Extension of $s \mapsto h(s, u(s))$ from $[0, 1]$ to $\mathbb{R}$ via `clamp01`. -/
def liftFun (h : ℝ → ℝ → ℝ) (u : C(Icc (0 : ℝ) 1, ℝ)) (s : ℝ) : ℝ :=
  h (clamp01 s) (u (clamp01 s))

/-- Definitional unfolding of `liftFun`. -/
lemma liftFun_def (h : ℝ → ℝ → ℝ) (u : C(Icc (0 : ℝ) 1, ℝ)) (s : ℝ) :
    liftFun h u s = h (clamp01 s) (u (clamp01 s)) := rfl

/-- When $h : [0, 1] \times \mathbb{R} \to \mathbb{R}$ is continuous on $[0, 1] \times \mathbb{R}$,
`liftFun h u` is continuous on $\mathbb{R}$. -/
theorem continuous_liftFun {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) :
    Continuous (liftFun h u) :=
  hh.comp_continuous
    ((continuous_subtype_val.comp continuous_clamp01).prodMk
      (u.continuous.comp continuous_clamp01))
    (fun s ↦ ⟨(clamp01 s).2, Set.mem_univ _⟩)

/-- Boundary coefficient $2 \int_0^1 (I_{0^+}^\zeta h(\cdot, u(\cdot)))(s)\, \mathrm{d}s$
multiplying $r$ in the integral operator of Equation (4.4). -/
noncomputable def fvpBdryConst (ζ : ℝ) (h : ℝ → ℝ → ℝ) (u : C(Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  2 * ∫ s in (0 : ℝ)..1, riemannLiouvilleIntegral ζ 0 (liftFun h u) s

/-- Definitional unfolding of `fvpBdryConst`. -/
lemma fvpBdryConst_def (ζ : ℝ) (h : ℝ → ℝ → ℝ) (u : C(Icc (0 : ℝ) 1, ℝ)) :
    fvpBdryConst ζ h u =
      2 * ∫ s in (0 : ℝ)..1, riemannLiouvilleIntegral ζ 0 (liftFun h u) s := rfl

/-- The nonlinear fractional integral operator $T : C([0, 1], \mathbb{R}) \to
C([0, 1], \mathbb{R})$ defined by Equation (4.4):
$$(T u)(r) = (I_{0^+}^\zeta h(\cdot, u(\cdot)))(r) +
2 r \int_0^1 (I_{0^+}^\zeta h(\cdot, u(\cdot)))(s)\, \mathrm{d}s.$$ -/
noncomputable def fvpOp (ζ : ℝ) (h : ℝ → ℝ → ℝ) (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun r := riemannLiouvilleIntegral ζ 0 (liftFun h u) r.1 + r.1 * fvpBdryConst ζ h u
  continuous_toFun :=
    ((continuousOn_riemannLiouvilleIntegral hζ zero_le_one
      (continuous_liftFun hh u).continuousOn).comp_continuous
        continuous_subtype_val (fun r ↦ r.2)).add
      (continuous_subtype_val.mul continuous_const)

/-- Pointwise evaluation formula for `fvpOp`. -/
@[simp, grind =]
theorem fvpOp_apply (ζ : ℝ) (h : ℝ → ℝ → ℝ) (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) (r : Icc (0 : ℝ) 1) :
    fvpOp ζ h hζ hh u r =
      riemannLiouvilleIntegral ζ 0 (liftFun h u) r.1 + r.1 * fvpBdryConst ζ h u :=
  rfl

/-- Explicit interval-integral representation matching Equation (4.4) of the paper. -/
theorem fvpOp_eq_intervalIntegral (ζ : ℝ) (h : ℝ → ℝ → ℝ) (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) (r : Icc (0 : ℝ) 1) :
    fvpOp ζ h hζ hh u r =
      (1 / Real.Gamma ζ) *
        (∫ s in (0 : ℝ)..r.1, (r.1 - s) ^ (ζ - 1) * h s (u (clamp01 s))) +
      (2 * r.1 / Real.Gamma ζ) *
        (∫ s in (0 : ℝ)..1, ∫ m in (0 : ℝ)..s,
          (s - m) ^ (ζ - 1) * h m (u (clamp01 m))) := by
  have hrl : ∀ x ∈ Icc (0 : ℝ) 1, riemannLiouvilleIntegral ζ 0 (liftFun h u) x =
      (1 / Real.Gamma ζ) * ∫ s in (0 : ℝ)..x, (x - s) ^ (ζ - 1) * h s (u (clamp01 s)) :=
    fun x hx ↦ by
      rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [smul_eq_mul, liftFun_def, clamp01_of_mem_Icc ⟨hs.1.le, hs.2.le.trans hx.2⟩]
      ring
  rw [fvpOp_apply, hrl r.1 r.2, fvpBdryConst_def,
    show (∫ s in (0 : ℝ)..1, riemannLiouvilleIntegral ζ 0 (liftFun h u) s) =
      (1 / Real.Gamma ζ) * ∫ s in (0 : ℝ)..1, ∫ m in (0 : ℝ)..s,
        (s - m) ^ (ζ - 1) * h m (u (clamp01 m)) from by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs ↦
        hrl s (by rwa [uIcc_of_le zero_le_one] at hs)]
  ring

end OperatorDefs

section OperatorProperties

private lemma riemannLiouvilleIntegrable_liftFun {ζ : ℝ} {h : ℝ → ℝ → ℝ} (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ≤ 1) :
    RiemannLiouvilleIntegrable ζ 0 (liftFun h u) s :=
  ContinuousOn.riemannLiouvilleIntegrable hζ
    ((continuous_liftFun hh u).continuousOn.mono (Icc_subset_Icc_right hs))

private lemma intervalIntegrable_riemannLiouvilleIntegral_liftFun {ζ : ℝ} {h : ℝ → ℝ → ℝ}
    (hζ : 0 < ζ) (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable (riemannLiouvilleIntegral ζ 0 (liftFun h u)) volume 0 1 :=
  ((continuousOn_riemannLiouvilleIntegral hζ zero_le_one
    (continuous_liftFun hh u).continuousOn).mono
      (uIcc_of_le zero_le_one).subset).intervalIntegrable

/-- Under monotonicity of $h$ in its second argument, the pointwise order $(\cdot \le \cdot)$
on $C([0, 1], \mathbb{R})$ is `fvpOp`-closed. -/
theorem fvpOp_isMapClosed {ζ : ℝ} {h : ℝ → ℝ → ℝ} (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → h t x ≤ h t y) :
    IsMapClosed (fvpOp ζ h hζ hh) (· ≤ ·) := by
  intro u v huv r
  have hrl : ∀ s ∈ Icc (0 : ℝ) 1,
      riemannLiouvilleIntegral ζ 0 (liftFun h u) s ≤
        riemannLiouvilleIntegral ζ 0 (liftFun h v) s := fun s hs ↦
    riemannLiouvilleIntegral_mono_on hζ (riemannLiouvilleIntegrable_liftFun hζ hh u hs.2)
      (riemannLiouvilleIntegrable_liftFun hζ hh v hs.2)
      (fun t _ ↦ hmono (clamp01 t) (clamp01 t).2 (u (clamp01 t)) (v (clamp01 t))
        (huv (clamp01 t)))
  have hbdry : fvpBdryConst ζ h u ≤ fvpBdryConst ζ h v :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_riemannLiouvilleIntegral_liftFun hζ hh u)
      (intervalIntegrable_riemannLiouvilleIntegral_liftFun hζ hh v) hrl) (by norm_num)
  change fvpOp ζ h hζ hh u r ≤ fvpOp ζ h hζ hh v r
  rw [fvpOp_apply, fvpOp_apply]
  exact add_le_add (hrl r.1 r.2) (mul_le_mul_of_nonneg_left hbdry r.2.1)

/-- Quantitative Lipschitz estimate for `fvpOp` on $C([0, 1], \mathbb{R})$:
$$d_\infty(T u, T v) \le \frac{3 L}{\Gamma(\zeta + 1)} d_\infty(u, v).$$ -/
theorem dist_fvpOp_le {ζ L : ℝ} {h : ℝ → ℝ → ℝ} (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ)) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → |h t x - h t y| ≤ L * |x - y|)
    (u v : C(Icc (0 : ℝ) 1, ℝ)) :
    dist (fvpOp ζ h hζ hh u) (fvpOp ζ h hζ hh v) ≤
      (3 * L / Real.Gamma (ζ + 1)) * dist u v := by
  have hG : 0 < Real.Gamma (ζ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hlip_all : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, |h t x - h t y| ≤ L * |x - y| :=
    fun t ht x y ↦ (le_total x y).elim (hlip t ht x y) fun hyx ↦ by
      rw [abs_sub_comm x y, abs_sub_comm (h t x) (h t y)]
      exact hlip t ht y x hyx
  have hrl_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      |riemannLiouvilleIntegral ζ 0 (liftFun h u) s -
        riemannLiouvilleIntegral ζ 0 (liftFun h v) s| ≤
        (L / Real.Gamma (ζ + 1)) * dist u v := fun s hs ↦ by
    rw [← riemannLiouvilleIntegral_sub (riemannLiouvilleIntegrable_liftFun hζ hh u hs.2)
      (riemannLiouvilleIntegrable_liftFun hζ hh v hs.2), ← Real.norm_eq_abs]
    have hnorm := norm_riemannLiouvilleIntegral_le hζ hs.1
      (M := L * dist u v) (f := liftFun h u - liftFun h v) fun t _ ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, liftFun_def, liftFun_def]
        refine (hlip_all (clamp01 t) (clamp01 t).2 _ _).trans ?_
        gcongr
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := u) (g := v) (clamp01 t)
    rw [sub_zero] at hnorm
    exact (hnorm.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_one hs.1 hs.2 hζ.le) (mul_nonneg hL dist_nonneg))
      hG.le)).trans_eq (by ring)
  have hbdry_bound : |fvpBdryConst ζ h u - fvpBdryConst ζ h v| ≤
      (2 * L / Real.Gamma (ζ + 1)) * dist u v := by
    rw [fvpBdryConst_def, fvpBdryConst_def, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← intervalIntegral.integral_sub
        (intervalIntegrable_riemannLiouvilleIntegral_liftFun hζ hh u)
        (intervalIntegrable_riemannLiouvilleIntegral_liftFun hζ hh v)]
    have hconst_int := intervalIntegral.integral_mono_on zero_le_one
      ((((continuousOn_riemannLiouvilleIntegral hζ zero_le_one
        (continuous_liftFun hh u).continuousOn).sub
        (continuousOn_riemannLiouvilleIntegral hζ zero_le_one
          (continuous_liftFun hh v).continuousOn)).abs).mono
        (uIcc_of_le zero_le_one).subset).intervalIntegrable
      (intervalIntegrable_const (μ := volume)) hrl_bound
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hconst_int
    exact (mul_le_mul_of_nonneg_left
      ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hconst_int)
      (by norm_num)).trans_eq (by ring)
  rw [ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]
  intro r
  rw [Real.dist_eq, fvpOp_apply, fvpOp_apply]
  have h2 : |r.1 * fvpBdryConst ζ h u - r.1 * fvpBdryConst ζ h v| ≤
      (2 * L / Real.Gamma (ζ + 1)) * dist u v := by
    rw [← mul_sub, abs_mul, abs_of_nonneg r.2.1]
    exact (mul_le_mul r.2.2 hbdry_bound (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc |(riemannLiouvilleIntegral ζ 0 (liftFun h u) r.1 + r.1 * fvpBdryConst ζ h u) -
          (riemannLiouvilleIntegral ζ 0 (liftFun h v) r.1 + r.1 * fvpBdryConst ζ h v)|
      = |(riemannLiouvilleIntegral ζ 0 (liftFun h u) r.1 -
            riemannLiouvilleIntegral ζ 0 (liftFun h v) r.1) +
          (r.1 * fvpBdryConst ζ h u - r.1 * fvpBdryConst ζ h v)| := by ring_nf
    _ ≤ (L / Real.Gamma (ζ + 1)) * dist u v + (2 * L / Real.Gamma (ζ + 1)) * dist u v :=
        (abs_add_le _ _).trans (add_le_add (hrl_bound r.1 r.2) h2)
    _ = (3 * L / Real.Gamma (ζ + 1)) * dist u v := by ring

/-- When $h(t, 0) \ge 0$ for all $t \in [0, 1]$, the zero function belongs to
$\Omega(T; \le)$. -/
theorem zero_mem_fvpOp_relSelfSet {ζ : ℝ} {h : ℝ → ℝ → ℝ} (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t 0) :
    (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ relSelfSet (fvpOp ζ h hζ hh) (· ≤ ·) := by
  rw [mem_relSelfSet]
  intro r
  have hrl : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ riemannLiouvilleIntegral ζ 0 (liftFun h 0) s := fun s _ ↦
    riemannLiouvilleIntegral_nonneg hζ fun t _ ↦ hnonneg (clamp01 t) (clamp01 t).2
  have hbdry : 0 ≤ fvpBdryConst ζ h 0 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one hrl)
  change (0 : C(Icc (0 : ℝ) 1, ℝ)) r ≤ fvpOp ζ h hζ hh 0 r
  rw [ContinuousMap.zero_apply, fvpOp_apply]
  exact add_nonneg (hrl r.1 r.2) (mul_nonneg r.2.1 hbdry)

/-- Constructive lower-barrier witness showing $\Omega(T; \le) \neq \emptyset$ without
requiring $h \ge 0$, whenever $3 L / \Gamma(\zeta + 1) \le 3 / 4$. -/
theorem fvpOp_relSelfSet_nonempty {ζ L : ℝ} {h : ℝ → ℝ → ℝ} (hζ : 0 < ζ)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ)) (hL : 0 ≤ L)
    (hL_bound : 3 * L / Real.Gamma (ζ + 1) ≤ 3 / 4)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → |h t x - h t y| ≤ L * |x - y|) :
    (relSelfSet (fvpOp ζ h hζ hh) (· ≤ ·)).Nonempty := by
  have hG : 0 < Real.Gamma (ζ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h0_cont : ContinuousOn (fun s : ℝ ↦ h s 0) (Icc (0 : ℝ) 1) :=
    hh.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs ↦ ⟨hs, Set.mem_univ _⟩)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h0_cont
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (h 0 0)).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  let C : ℝ := 12 * M₀ / Real.Gamma (ζ + 1)
  have hC_nn : 0 ≤ C := by positivity
  let u₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (-C)
  let B : ℝ := M₀ + L * C
  have hB_nn : 0 ≤ B := add_nonneg hM₀_nn (mul_nonneg hL hC_nn)
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, -B ≤ liftFun h u₀ s := fun s hs ↦ by
    have h1 := hlip s hs (-C) 0 (by linarith)
    rw [sub_zero, abs_neg, abs_of_nonneg hC_nn] at h1
    have h2 : |h s 0| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ s hs
    have h3 := (le_abs_self (h s 0 - h s (-C))).trans (by simpa [abs_sub_comm] using h1)
    have h4 := neg_le_of_abs_le h2
    dsimp [B, liftFun, u₀]; rw [clamp01_of_mem_Icc hs]; linarith
  have hrl_low : ∀ s ∈ Icc (0 : ℝ) 1,
      -(B / Real.Gamma (ζ + 1)) ≤ riemannLiouvilleIntegral ζ 0 (liftFun h u₀) s := fun s hs ↦ by
    have hmono_int := riemannLiouvilleIntegral_mono_on hζ
      (ContinuousOn.riemannLiouvilleIntegrable hζ continuousOn_const)
      (riemannLiouvilleIntegrable_liftFun hζ hh u₀ hs.2)
      (fun t ht ↦ hlow t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
    rw [riemannLiouvilleIntegral_const hζ hs.1 (-B), smul_eq_mul, sub_zero] at hmono_int
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.rpow_le_one hs.1 hs.2 hζ.le) hG.le) hB_nn
    linarith [show s ^ ζ / Real.Gamma (ζ + 1) * -B = -(s ^ ζ / Real.Gamma (ζ + 1) * B) by ring,
      show 1 / Real.Gamma (ζ + 1) * B = B / Real.Gamma (ζ + 1) by ring]
  have hbdry_low : -(2 * B / Real.Gamma (ζ + 1)) ≤ fvpBdryConst ζ h u₀ := by
    have hint := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume))
      (intervalIntegrable_riemannLiouvilleIntegral_liftFun hζ hh u₀) hrl_low
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
    rw [fvpBdryConst_def]
    linarith [show 2 * (B / Real.Gamma (ζ + 1)) = 2 * B / Real.Gamma (ζ + 1) by ring]
  refine ⟨u₀, fun r ↦ ?_⟩
  change u₀ r ≤ fvpOp ζ h hζ hh u₀ r
  rw [fvpOp_apply, show u₀ r = -C from rfl]
  have h1 := hrl_low r.1 r.2
  have h2 : -(2 * B / Real.Gamma (ζ + 1)) ≤ r.1 * fvpBdryConst ζ h u₀ := by
    nlinarith [mul_le_mul_of_nonneg_left hbdry_low r.2.1, r.2.1, r.2.2,
      show (0 : ℝ) ≤ 2 * B / Real.Gamma (ζ + 1) by positivity]
  have h3 : 3 * B / Real.Gamma (ζ + 1) ≤ C := by
    have hLC := mul_le_mul_of_nonneg_right hL_bound hC_nn
    rw [show 3 * B / Real.Gamma (ζ + 1) = 3 * M₀ / Real.Gamma (ζ + 1) +
        (3 * L / Real.Gamma (ζ + 1)) * C by dsimp [B]; ring,
      show 3 * M₀ / Real.Gamma (ζ + 1) = (1 / 4) * C by dsimp [C]; ring]
    linarith
  linarith [show B / Real.Gamma (ζ + 1) + 2 * B / Real.Gamma (ζ + 1) =
    3 * B / Real.Gamma (ζ + 1) by ring]

end OperatorProperties

section MainApplication

private lemma intervalIntegral_clamp01_eq {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ m in (0 : ℝ)..s, f (clamp01 m)) = ∫ m in (0 : ℝ)..s, f m := by
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun m hm ↦
    congrArg f (clamp01_of_mem_Icc ⟨hm.1.le, hm.2.le.trans hs.2⟩)

private lemma riemannLiouvilleIntegral_one_eq_intervalIntegral {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    riemannLiouvilleIntegral 1 0 f s = ∫ m in (0 : ℝ)..s, f m := by
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs]

/-- **Theorem 4.1 (Operator fixed-point existence, uniqueness, and Picard convergence)**: for
$1 < \zeta$ and continuous $h : [0, 1] \times \mathbb{R} \to \mathbb{R}$ that is non-decreasing
in its second variable and satisfies
$$|h(\mu, x) - h(\mu, y)| \le \frac{\alpha \Gamma(\alpha + 1)}{4} |x - y|$$
for $\mu \in [0, 1]$, $x \le y$, and $\alpha \in (0, 1)$, the fractional integral operator
`fvpOp ζ h hζ hh` admits a unique fixed point $u^* \in C([0, 1], \mathbb{R})$, and every
Picard sequence from $u_0 \in \Omega(T; \le)$ converges uniformly to $u^*$. -/
theorem caputo_bvp_unique_fixedPoint {ζ α : ℝ} {h : ℝ → ℝ → ℝ}
    (hζ1 : 1 < ζ) (hα0 : 0 < α) (hα1 : α < 1)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → h t x ≤ h t y)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
      |h t x - h t y| ≤ (α * Real.Gamma (α + 1) / 4) * |x - y|) :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp ζ h (by linarith) hh uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ), fvpOp ζ h (by linarith) hh u = u → u = uStar) ∧
      ∀ u₀ ∈ relSelfSet (fvpOp ζ h (by linarith) hh) (· ≤ ·),
        Tendsto (fun n : ℕ ↦ (fvpOp ζ h (by linarith) hh)^[n] u₀) atTop (nhds uStar) := by
  let L : ℝ := α * Real.Gamma (α + 1) / 4
  have hL_nn : 0 ≤ L := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)
    dsimp [L]; positivity
  have hL_bound : 3 * L / Real.Gamma (ζ + 1) ≤ 3 / 4 := by
    have hL_le : L ≤ 1 / 4 := by dsimp [L]; nlinarith [gamma_add_one_le_one hα0.le hα1.le]
    exact (div_le_div_of_nonneg_left (by linarith) zero_lt_one
      (one_le_gamma_add_one hζ1.le)).trans (by linarith)
  have hcontr : IsTopRelContraction (· ≤ ·)
      (fun p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) ↦ dist p.1 p.2)
      (fvpOp ζ h (by linarith) hh) := by
    refine ⟨3 / 4, by norm_num, by norm_num, fun u v _ ↦ ?_⟩
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    exact (dist_fvpOp_le (by linarith) hh hL_nn hlip u v).trans
      (mul_le_mul_of_nonneg_right hL_bound dist_nonneg)
  have hconn : IsRelConnected (relSymmClosure (· ≤ ·))
      (Set.range (fvpOp ζ h (by linarith) hh)) := by
    rw [isRelConnected_iff_transGen]
    exact fun u v _ _ ↦ Relation.TransGen.tail
      (Relation.TransGen.single (Or.inr (inf_le_left (a := u) (b := v))))
      (Or.inl (inf_le_right (a := u) (b := v)))
  have hlip_cont : Continuous (fvpOp ζ h (by linarith) hh) :=
    LipschitzWith.continuous (K := ⟨3 * L / Real.Gamma (ζ + 1), by positivity⟩)
      (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦
        dist_fvpOp_le (by linarith) hh hL_nn hlip u v)
  obtain ⟨⟨uStar, hfix, huniq⟩, hpicard⟩ := ran_reurings_order_rel_fixedPoint_unique
    (Ω := C(Icc (0 : ℝ) 1, ℝ)) (S := fvpOp ζ h (by linarith) hh)
    ((isGComplete_dist_iff.mpr inferInstance).isGRelComplete _)
    (fvpOp_isMapClosed (by linarith) hh hmono)
    (fvpOp_relSelfSet_nonempty (by linarith) hh hL_nn hL_bound hlip)
    (Or.inl (isGRelContinuous_dist_of_continuous hlip_cont))
    hcontr hconn
  refine ⟨uStar, hfix, fun y hy ↦ huniq y hy, fun u₀ hu₀ ↦ ?_⟩
  rcases hpicard u₀ hu₀ with ⟨w, hw_fix, hw_conv⟩
  rwa [huniq w hw_fix] at hw_conv

private lemma caputo_bvp_solution_aux {ζ α : ℝ} {h : ℝ → ℝ → ℝ}
    (hζ1 : 1 < ζ) (hζ2 : ζ ≤ 2) (hα0 : 0 < α) (hα1 : α < 1)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → h t x ≤ h t y)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
      |h t x - h t y| ≤ (α * Real.Gamma (α + 1) / 4) * |x - y|) :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp ζ h (by linarith) hh uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ), fvpOp ζ h (by linarith) hh u = u → u = uStar) ∧
      ∃ v : ℝ → ℝ,
        ContDiff ℝ 1 v ∧
        (∀ t : Icc (0 : ℝ) 1, v t.1 = uStar t) ∧
        v 0 = 0 ∧
        (∫ s in (0 : ℝ)..1, v s) = deriv v 0 ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          deriv v s - deriv v 0 = riemannLiouvilleIntegral (ζ - 1) 0 (liftFun h uStar) s) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          (ζ < 2 ∧
            riemannLiouvilleDeriv (ζ - 1) 0 (fun s ↦ deriv v s - deriv v 0) t = h t (v t) ∧
            (ContDiffOn ℝ 1 (deriv v) (Icc 0 1) →
              caputoDerivOrder 2 ζ 0 v t = h t (v t))) ∨
          (ζ = 2 ∧ deriv (deriv v) t = h t (v t))) := by
  obtain ⟨uStar, hfix, huniq, _⟩ := caputo_bvp_unique_fixedPoint hζ1 hα0 hα1 hh hmono hlip
  let F : ℝ → ℝ := liftFun h uStar
  have hF_cont : Continuous F := continuous_liftFun hh uStar
  let G : ℝ → ℝ := riemannLiouvilleIntegral (ζ - 1) 0 F
  have hG_contOn : ContinuousOn G (Icc 0 1) :=
    continuousOn_riemannLiouvilleIntegral (by linarith) zero_le_one hF_cont.continuousOn
  let Gext : ℝ → ℝ := fun s ↦ G (clamp01 s)
  have hGext_cont : Continuous Gext :=
    hG_contOn.comp_continuous (continuous_subtype_val.comp continuous_clamp01)
      (fun s ↦ (clamp01 s).2)
  let c : ℝ := fvpBdryConst ζ h uStar
  let v : ℝ → ℝ := fun x ↦ (∫ s in (0 : ℝ)..x, Gext s) + c * x
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (Gext x + c) x := fun x ↦ by
    have hd12 := (intervalIntegral.integral_hasDerivAt_right (hGext_cont.intervalIntegrable 0 x)
      hGext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hGext_cont.continuousAt).add ((hasDerivAt_id' x).const_mul c)
    rw [mul_one] at hd12
    exact hd12
  have hv_deriv_eq : deriv v = fun x ↦ Gext x + c := funext fun x ↦ (hv_deriv x).deriv
  have hv_c1 : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hv_deriv x).differentiableAt,
      hv_deriv_eq ▸ hGext_cont.add continuous_const⟩
  have hG0 : G 0 = 0 := riemannLiouvilleIntegral_same (ζ - 1) 0 F
  have hdv0 : deriv v 0 = c := by
    rw [hv_deriv_eq]; dsimp [Gext]
    rw [clamp01_of_mem_Icc ⟨le_rfl, zero_le_one⟩, hG0, zero_add]
  have hv_eq_uStar : ∀ t : Icc (0 : ℝ) 1, v t.1 = uStar t := fun t ↦ by
    have hfix_t := DFunLike.congr_fun hfix t
    rw [fvpOp_apply] at hfix_t
    have hint_eq : (∫ s in (0 : ℝ)..t.1, Gext s) = riemannLiouvilleIntegral ζ 0 F t.1 := by
      rw [intervalIntegral_clamp01_eq t.2, ← riemannLiouvilleIntegral_one_eq_intervalIntegral t.2.1,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith)
          hF_cont.continuousOn t.2, show 1 + (ζ - 1) = ζ by ring]
    rw [show v t.1 = (∫ s in (0 : ℝ)..t.1, Gext s) + c * t.1 from rfl, hint_eq, mul_comm c t.1]
    exact hfix_t
  have hv0 : v 0 = 0 := by dsimp [v]; simp
  have hv_int : (∫ s in (0 : ℝ)..1, v s) = deriv v 0 := by
    have hv_congr : (∫ s in (0 : ℝ)..1, v s) =
        ∫ s in (0 : ℝ)..1, (riemannLiouvilleIntegral ζ 0 F s + s * c) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have hfix_s := DFunLike.congr_fun hfix ⟨s, hs⟩
        rw [fvpOp_apply] at hfix_s
        linarith [hv_eq_uStar ⟨s, hs⟩]
    have hint1 : IntervalIntegrable (riemannLiouvilleIntegral ζ 0 F) volume 0 1 :=
      intervalIntegrable_riemannLiouvilleIntegral_liftFun (by linarith) hh uStar
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ s * c) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [hv_congr, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_mul_const, integral_id, hdv0]
    norm_num
    have hc_def : c = 2 * ∫ s in (0 : ℝ)..1, riemannLiouvilleIntegral ζ 0 F s := rfl
    linarith
  have hdv_sub_eq : ∀ s ∈ Icc (0 : ℝ) 1, deriv v s - deriv v 0 = G s := fun s hs ↦ by
    rw [hv_deriv_eq]; dsimp only [Gext]
    rw [clamp01_of_mem_Icc hs, clamp01_of_mem_Icc ⟨le_rfl, zero_le_one⟩, hG0,
      zero_add, add_sub_cancel_right]
  refine ⟨uStar, hfix, huniq, v, hv_c1, hv_eq_uStar, hv0, hv_int, hdv_sub_eq, fun t ht ↦ ?_⟩
  have hvt : h t (v t) = F t := by
    dsimp [F, liftFun]
    rw [clamp01_eq_mk (Ioo_subset_Icc_self ht), ← hv_eq_uStar ⟨t, Ioo_subset_Icc_self ht⟩]
  rcases lt_or_eq_of_le hζ2 with hlt2 | heq2
  · left
    have hrl_deriv_eq :
        riemannLiouvilleDeriv (ζ - 1) 0 (fun s ↦ deriv v s - deriv v 0) t =
          riemannLiouvilleDeriv (ζ - 1) 0 G t :=
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        exact riemannLiouvilleIntegral_congr fun s hs ↦
          hdv_sub_eq s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩)
    refine ⟨hlt2, ?_, fun hdv_c1 ↦ ?_⟩
    · rw [hrl_deriv_eq, hvt]
      exact riemannLiouvilleDeriv_riemannLiouvilleIntegral (by linarith) (by linarith)
        hF_cont.continuousOn ht
    · have hsub_c1 : ContDiffOn ℝ 1 (fun s ↦ deriv v s - deriv v 0) (Icc 0 1) :=
        hdv_c1.sub contDiffOn_const
      have hdefect := riemannLiouvilleDeriv_eq_caputoDeriv_add (by linarith : ζ - 1 < 1) hsub_c1 ht
      simp only [sub_self, smul_zero, add_zero] at hdefect
      have hcap_eq : caputoDeriv (ζ - 1) 0 (fun s ↦ deriv v s - deriv v 0) t =
          caputoDerivOrder 2 ζ 0 v t := by
        rw [caputoDeriv_def, caputoDerivOrder_def,
          show (1 : ℝ) - (ζ - 1) = (2 : ℕ) - ζ by norm_num; ring]
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact ((((hdv_c1 s ⟨hs.1.le, (hs.2.trans ht.2).le⟩).differentiableWithinAt
          one_ne_zero).differentiableAt
          (Icc_mem_nhds hs.1 (hs.2.trans ht.2))).hasDerivAt.sub_const (deriv v 0)).deriv
      rw [← hcap_eq, ← hdefect, hrl_deriv_eq, hvt]
      exact riemannLiouvilleDeriv_riemannLiouvilleIntegral (by linarith) (by linarith)
        hF_cont.continuousOn ht
  · right
    subst heq2
    have hdv_ev : deriv v =ᶠ[𝓝 t] fun y : ℝ ↦ (∫ m in (0 : ℝ)..y, F m) + c := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      rw [hv_deriv_eq]; dsimp [Gext, G]
      rw [clamp01_of_mem_Icc (Ioo_subset_Icc_self hy), show (2 : ℝ) - 1 = 1 by ring,
        riemannLiouvilleIntegral_one_eq_intervalIntegral hy.1.le]
    have hd_int : HasDerivAt (fun y : ℝ ↦ (∫ m in (0 : ℝ)..y, F m) + c) (F t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
        hF_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hF_cont.continuousAt).add_const c
    exact ⟨rfl, by rw [(hd_int.congr_of_eventuallyEq hdv_ev).deriv, hvt]⟩

/-- **Theorem 4.1 (Caputo fractional BVP solution)**: under the hypotheses of
`caputo_bvp_unique_fixedPoint` with $1 < \zeta \le 2$, there exists a $C^1$ function
$v : \mathbb{R} \to \mathbb{R}$ agreeing on $[0, 1]$ with the unique fixed point of `fvpOp ζ h`
such that:
1. $v(0) = 0$ and $\int_0^1 v(s)\, \mathrm{d}s = v'(0)$ (boundary conditions (4.2));
2. for every $t \in (0, 1)$, either $1 < \zeta < 2$ and
   $(D_{0^+}^{\zeta - 1}(v' - v'(0)))(t) = h(t, v(t))$ (with
   $({}^C D_{0^+}^{2, \zeta} v)(t) = h(t, v(t))$ whenever $v' \in C^1([0, 1])$), or $\zeta = 2$
   and $v''(t) = h(t, v(t))$. -/
theorem caputo_bvp_solution {ζ α : ℝ} {h : ℝ → ℝ → ℝ}
    (hζ1 : 1 < ζ) (hζ2 : ζ ≤ 2) (hα0 : 0 < α) (hα1 : α < 1)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → h t x ≤ h t y)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
      |h t x - h t y| ≤ (α * Real.Gamma (α + 1) / 4) * |x - y|) :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp ζ h (by linarith) hh uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ), fvpOp ζ h (by linarith) hh u = u → u = uStar) ∧
      ∃ v : ℝ → ℝ,
        ContDiff ℝ 1 v ∧
        (∀ t : Icc (0 : ℝ) 1, v t.1 = uStar t) ∧
        v 0 = 0 ∧
        (∫ s in (0 : ℝ)..1, v s) = deriv v 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          (ζ < 2 ∧
            riemannLiouvilleDeriv (ζ - 1) 0 (fun s ↦ deriv v s - deriv v 0) t = h t (v t) ∧
            (ContDiffOn ℝ 1 (deriv v) (Icc 0 1) →
              caputoDerivOrder 2 ζ 0 v t = h t (v t))) ∨
          (ζ = 2 ∧ deriv (deriv v) t = h t (v t))) := by
  obtain ⟨uStar, hfix, huniq, v, hv_c1, hv_eq, hv0, hv_int, -, hode⟩ :=
    caputo_bvp_solution_aux hζ1 hζ2 hα0 hα1 hh hmono hlip
  exact ⟨uStar, hfix, huniq, v, hv_c1, hv_eq, hv0, hv_int, hode⟩

/-- **Equation (4.4) converse (fixed-point characterization of $C^2$ solutions)**: if
$v \in C^2(\mathbb{R})$ satisfies the boundary conditions $v(0) = 0$ and
$\int_0^1 v(s)\, \mathrm{d}s = v'(0)$ together with the Caputo fractional differential equation
$({}^C D_{0^+}^{2, \zeta} v)(t) = h(t, v(t))$ on $(0, 1)$ (or $v''(t) = h(t, v(t))$ when
$\zeta = 2$), then the restriction of $v$ to $[0, 1]$ is a fixed point of `fvpOp ζ h`. -/
theorem fvpOp_fixedPoint_of_caputo_bvp_solution {ζ : ℝ} {h : ℝ → ℝ → ℝ}
    (hζ1 : 1 < ζ) (hζ2 : ζ ≤ 2)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hv0 : v 0 = 0)
    (hv_int : (∫ s in (0 : ℝ)..1, v s) = deriv v 0)
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1,
      (ζ < 2 ∧ caputoDerivOrder 2 ζ 0 v t = h t (v t)) ∨
      (ζ = 2 ∧ deriv (deriv v) t = h t (v t))) :
    fvpOp ζ h (by linarith) hh
      ⟨fun t ↦ v t.1, hv.continuous.comp continuous_subtype_val⟩ =
      ⟨fun t ↦ v t.1, hv.continuous.comp continuous_subtype_val⟩ := by
  obtain ⟨hv_diff, -, hdv_c1⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hv
  obtain ⟨hdv_diff, hdv2_cont⟩ := contDiff_one_iff_deriv.mp hdv_c1
  let u : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ v t.1, hv.continuous.comp continuous_subtype_val⟩
  let F : ℝ → ℝ := liftFun h u
  have hF_eq : ∀ t ∈ Ioo (0 : ℝ) 1, F t = h t (v t) := fun t ht ↦ by
    dsimp [F, liftFun, u]; rw [clamp01_eq_mk (Ioo_subset_Icc_self ht)]
  have hrl2 : ∀ r ∈ Icc (0 : ℝ) 1,
      riemannLiouvilleIntegral (1 + 1) 0 (deriv (deriv v)) r = v r - deriv v 0 * r := fun r hr ↦ by
    rw [← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos one_pos
      hdv2_cont.continuousOn hr, riemannLiouvilleIntegral_one]
    have hinner : ∀ y ∈ Ioo (0 : ℝ) r,
        riemannLiouvilleIntegral 1 0 (deriv (deriv v)) y = deriv v y - deriv v 0 := fun y hy ↦ by
      rw [riemannLiouvilleIntegral_one_eq_intervalIntegral hy.1.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hdv_diff.differentiableAt.hasDerivAt) (hdv2_cont.intervalIntegrable 0 y)]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_sub (hdv_c1.continuous.intervalIntegrable 0 r)
        (continuous_const.intervalIntegrable 0 r),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hv_diff.differentiableAt.hasDerivAt) (hdv_c1.continuous.intervalIntegrable 0 r),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hv0, sub_zero, mul_comm r]
  have hrl_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      riemannLiouvilleIntegral ζ 0 F r = v r - deriv v 0 * r := fun r hr ↦ by
    rcases lt_or_eq_of_le hζ2 with hlt2 | heq2
    · have hcongr : EqOn F (riemannLiouvilleIntegral (2 - ζ) 0 (deriv (deriv v))) (Ioo 0 r) :=
        fun t ht ↦ by
          have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hr.2⟩
          rw [hF_eq t ht01]
          rcases hode t ht01 with ⟨_, hcap⟩ | ⟨heq, _⟩
          · rw [← hcap, caputoDerivOrder_def,
              show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
            norm_num
          · exact False.elim (hlt2.ne heq)
      rw [riemannLiouvilleIntegral_congr hcongr,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) (by linarith)
          hdv2_cont.continuousOn hr,
        show ζ + (2 - ζ) = 1 + 1 by ring, hrl2 r hr]
    · subst heq2
      have hcongr : EqOn F (deriv (deriv v)) (Ioo 0 r) := fun t ht ↦ by
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hr.2⟩
        rw [hF_eq t ht01]
        rcases hode t ht01 with ⟨hlt, _⟩ | ⟨_, h2⟩
        · exact False.elim (lt_irrefl (2 : ℝ) hlt)
        · exact h2.symm
      rw [riemannLiouvilleIntegral_congr hcongr, show (2 : ℝ) = 1 + 1 by norm_num, hrl2 r hr]
  have hbdry : fvpBdryConst ζ h u = deriv v 0 := by
    have hint1 : IntervalIntegrable v volume 0 1 := hv.continuous.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ deriv v 0 * s) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [fvpBdryConst_def, intervalIntegral.integral_congr fun s hs ↦
        hrl_eq s (by rwa [uIcc_of_le zero_le_one] at hs),
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, integral_id, hv_int]
    norm_num; ring
  ext r; change fvpOp ζ h (by linarith) hh u r = u r
  rw [fvpOp_apply, hrl_eq r.1 r.2, hbdry]; dsimp [u]; ring

/-- **Theorem 4.1 (Unconditional classical Caputo solution for $C^1$ right-hand sides)**:
if in addition to the hypotheses of `caputo_bvp_solution` we have
$h \in C^1(\mathbb{R} \times \mathbb{R})$ and $h(0, 0) = 0$, then the solution $v$ satisfies
$v' \in C^1([0, 1])$ and solves the classical Caputo fractional differential equation
$({}^C D_{0^+}^{2, \zeta} v)(t) = h(t, v(t))$ on $(0, 1)$ unconditionally for $1 < \zeta < 2$
(and $v''(t) = h(t, v(t))$ for $\zeta = 2$). -/
theorem caputo_bvp_solution_contDiff2_of_c1 {ζ α : ℝ} {h : ℝ → ℝ → ℝ}
    (hζ1 : 1 < ζ) (hζ2 : ζ ≤ 2) (hα0 : 0 < α) (hα1 : α < 1)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hh_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h p.1 p.2)) (hh0 : h 0 0 = 0)
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → h t x ≤ h t y)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
      |h t x - h t y| ≤ (α * Real.Gamma (α + 1) / 4) * |x - y|) :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp ζ h (by linarith) hh uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ), fvpOp ζ h (by linarith) hh u = u → u = uStar) ∧
      ∃ v : ℝ → ℝ,
        ContDiff ℝ 1 v ∧
        ContDiffOn ℝ 1 (deriv v) (Icc 0 1) ∧
        (∀ t : Icc (0 : ℝ) 1, v t.1 = uStar t) ∧
        v 0 = 0 ∧
        (∫ s in (0 : ℝ)..1, v s) = deriv v 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          (ζ < 2 ∧ caputoDerivOrder 2 ζ 0 v t = h t (v t)) ∨
          (ζ = 2 ∧ deriv (deriv v) t = h t (v t))) := by
  obtain ⟨uStar, hfix, huniq, v, hv_c1, hv_eq, hv0, hv_int, hdv_sub_eq, hode⟩ :=
    caputo_bvp_solution_aux hζ1 hζ2 hα0 hα1 hh hmono hlip
  let F : ℝ → ℝ := fun t ↦ h t (v t)
  have hF_c1 : ContDiff ℝ 1 F := hh_c1.comp (contDiff_id.prodMk hv_c1)
  have hF0 : F 0 = 0 := by dsimp [F]; rw [hv0, hh0]
  obtain ⟨hF_diff, hderivF_cont⟩ := contDiff_one_iff_deriv.mp hF_c1
  have hrl1_F : ∀ t : ℝ, 0 ≤ t → riemannLiouvilleIntegral 1 0 (deriv F) t = F t := fun t ht ↦ by
    rw [riemannLiouvilleIntegral_one_eq_intervalIntegral ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hF_diff.differentiableAt.hasDerivAt) (hderivF_cont.intervalIntegrable 0 t),
      hF0, sub_zero]
  have hlift_eq_F : EqOn (liftFun h uStar) F (Icc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp [liftFun, F]; rw [clamp01_eq_mk ht, ← hv_eq ⟨t, ht⟩]
  let H : ℝ → ℝ := riemannLiouvilleIntegral (ζ - 1) 0 (deriv F)
  have hdv_eq_int : ∀ s ∈ Icc (0 : ℝ) 1, deriv v s - deriv v 0 = ∫ m in (0 : ℝ)..s, H m :=
    fun s hs ↦ by
      rw [hdv_sub_eq s hs,
        riemannLiouvilleIntegral_congr fun t ht ↦ hlift_eq_F ⟨ht.1.le, ht.2.le.trans hs.2⟩,
        riemannLiouvilleIntegral_congr fun t ht ↦ (hrl1_F t ht.1.le).symm,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos
          hderivF_cont.continuousOn hs,
        add_comm (ζ - 1) 1,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith)
          hderivF_cont.continuousOn hs,
        riemannLiouvilleIntegral_one_eq_intervalIntegral hs.1]
  let Hext : ℝ → ℝ := fun m ↦ H (clamp01 m)
  have hHext_cont : Continuous Hext :=
    (continuousOn_riemannLiouvilleIntegral (by linarith) zero_le_one
      hderivF_cont.continuousOn).comp_continuous (continuous_subtype_val.comp continuous_clamp01)
      (fun m ↦ (clamp01 m).2)
  have hInt_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ (∫ m in (0 : ℝ)..y, Hext m) + deriv v 0) (Hext x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hHext_cont.intervalIntegrable 0 x)
      hHext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hHext_cont.continuousAt).add_const (deriv v 0)
  have hdv_c1 : ContDiffOn ℝ 1 (deriv v) (Icc 0 1) :=
    (contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hInt_deriv x).differentiableAt,
      (show deriv (fun y : ℝ ↦ (∫ m in (0 : ℝ)..y, Hext m) + deriv v 0) = Hext from
        funext fun x ↦ (hInt_deriv x).deriv).symm ▸ hHext_cont⟩).contDiffOn.congr fun s hs ↦ by
      rw [intervalIntegral_clamp01_eq hs, ← hdv_eq_int s hs]; ring
  exact ⟨uStar, hfix, huniq, v, hv_c1, hdv_c1, hv_eq, hv0, hv_int, fun t ht ↦
    (hode t ht).elim (fun ⟨h1, _, h3⟩ ↦ Or.inl ⟨h1, h3 hdv_c1⟩) Or.inr⟩

end MainApplication

end Papers.arxiv_2509_10497
