module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.BalanceLaws
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Thin Regime ($\varepsilon \ll 1$) Chapman–Enskog Closure and Viscous PDE (`arXiv:2510.08134`)

Formalization of the first part of the Section 4.1 thin-regime consistency analysis
($\varepsilon \ll 1$, `\eqref{22}`, `\eqref{CENEl1}`, lines 717–748 of
`mainfile_rathanversion.tex`) from S. Sahu, E. Macca, and R. Samala, *Semi-Implicit Central scheme
for Hyperbolic Systems of Balance Laws with Relaxed Source Term* (`arXiv:2510.08134`), under
standard Lean axioms: uniform product-filter Taylor remainder helpers, the Chapman–Enskog expansion
and genuine-carrier refutation of the line 718 sign slip, the viscous advection–diffusion PDE
`IsJinXinThinSolution`, and the exact Cauchy–Kowalevski expansion `\eqref{CENEl1}`.

## Main declarations

- **Product-filter calculus & Taylor helpers**: `dirDeriv`, `contDiff_dirDeriv`,
  `contDiff_dirDeriv_iterate`, `iteratedDeriv_slice_snd`, `uniform_taylor_prod_bound`,
  `uniform_taylor_shift_prod`, `isBigO_prod_mul_dx`, `isBigO_prod_mul_eps`, `isBigO_prod_to_thin`.
- **Chapman–Enskog closure & `\eqref{22}` (lines 717–728)**: `chapmanEnskogV1`,
  `paperWrongChapmanEnskogV1`, `jinXinThinFlux`, `hasDerivAt_jinXinThinFlux`,
  `chapmanEnskog_expansion_of_jinXin`, `chapmanEnskog_paperWrong_ne`, `jinXinAffineShear`,
  `contDiff_jinXinAffineShear`, `isJinXinSolution_jinXinAffineShear`,
  `not_paperWrongChapmanEnskog_jinXinAffineShear`.
- **Thin viscous PDE & `\eqref{CENEl1}` Cauchy–Kowalevski expansion (lines 720–727, 739–748)**:
  `IsJinXinThinSolution`, `thinViscousWave`, `contDiff_thinViscousWave_joint`,
  `contDiff_thinViscousWave`, `isJinXinThinSolution_thinViscousWave`,
  `not_isJinXinThinSolution_fst`, `thinSolution_time_derivs`, `paperWrongThinTimeTerm_ne`,
  `thinExactCKExpr`, `thin_cauchyKowalevski_prod_isBigO`.

## Source correspondence

- `mainfile_rathanversion.tex`:
  - Section 4.1, lines 717–728 (`\eqref{22}`): `chapmanEnskogV1`, `jinXinThinFlux`,
    `hasDerivAt_jinXinThinFlux`, `chapmanEnskog_expansion_of_jinXin`,
    `not_paperWrongChapmanEnskog_jinXinAffineShear`.
  - Section 4.1, lines 720–727 and 739–748 (`\eqref{CENEl1}`): `IsJinXinThinSolution`,
    `thinViscousWave`, `isJinXinThinSolution_thinViscousWave`, `thinSolution_time_derivs`,
    `paperWrongThinTimeTerm_ne`, `thinExactCKExpr`, `thin_cauchyKowalevski_prod_isBigO`.

## Formalization notes

- **Line 718 (Chapman–Enskog $v^{(1)}$ sign)**: the prose states $v^{(1)} = (1 - a^2) u_x$ right
  before substituting $v = a u - \varepsilon (1 - a^2) u_x$; the true first-order correction is
  $-(1 - a^2) u_x$ (`chapmanEnskog_paperWrong_ne`, refuted on the exact global Jin–Xin solution
  `jinXinAffineShear` in `not_paperWrongChapmanEnskog_jinXinAffineShear`).
- **Line 743 (Thin Cauchy–Kowalevski intermediate step)**: replacing $u_{tt}$ with $+v_{xx}$
  omits $-v_{xt}$ and disagrees with the exact $u_{tt}$ expression (`paperWrongThinTimeTerm_ne`).
-/

public section

namespace Papers.arxiv_2510_08134
noncomputable section

open Filter Set Matrix
open scoped Asymptotics Topology

/-! ### 1. Uniform Product-Filter Calculus and Taylor Helpers -/

section SharedHelpers

private lemma hasDerivAt_slice_fst {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (s, y)) (fderiv ℝ u (τ, y) (1, 0)) τ :=
  ((hu.differentiable one_ne_zero) (τ, y)).hasFDerivAt.comp_hasDerivAt τ
    (HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ y))

private lemma hasDerivAt_slice_snd {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ u (τ, z)) (fderiv ℝ u (τ, y) (0, 1)) y :=
  ((hu.differentiable one_ne_zero) (τ, y)).hasFDerivAt.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_const y τ) (hasDerivAt_id y))

/-- Directional derivative of `g : ℝ × ℝ → ℝ` along `v : ℝ × ℝ`. -/
def dirDeriv (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p v

theorem dirDeriv_def (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDeriv v g p = fderiv ℝ g p v := by rfl

/-- Smoothness (`C^n`) of `dirDeriv v g` for `g` of class `C^{n+1}`. -/
theorem contDiff_dirDeriv {g : ℝ × ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ (n + 1) g)
    (v : ℝ × ℝ) : ContDiff ℝ n (dirDeriv v g) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg.fderiv_right (m := n) le_rfl)

/-- Iterated directional derivative smoothness for `g : ℝ × ℝ → ℝ`. -/
theorem contDiff_dirDeriv_iterate {g : ℝ × ℝ → ℝ} {n : ℕ} (v : ℝ × ℝ) :
    ∀ k : ℕ, ContDiff ℝ ((n + k : ℕ)) g → ContDiff ℝ n ((dirDeriv v)^[k] g)
  | 0, hg => hg
  | k + 1, hg => by
    rw [Function.iterate_succ_apply']
    exact contDiff_dirDeriv (contDiff_dirDeriv_iterate v k
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hg)) v

private lemma symm_dirDeriv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (v w p : ℝ × ℝ) :
    dirDeriv v (dirDeriv w g) p = dirDeriv w (dirDeriv v g) p := by
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p).hasFDerivAt
  have hv := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hd).fderiv
  have hw := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd).fderiv
  change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ g) p v =
    fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g) p w
  rw [hv, hw]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hg.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num) v w

/-- Identification of `iteratedDeriv k` in the second coordinate with `(dirDeriv (0, 1))^[k]`. -/
theorem iteratedDeriv_slice_snd {u : ℝ × ℝ → ℝ} :
    ∀ k : ℕ, ContDiff ℝ k u → ∀ t x : ℝ,
      iteratedDeriv k (fun y : ℝ ↦ u (t, y)) x = (dirDeriv (0, 1))^[k] u (t, x)
  | 0, _, _, _ => rfl
  | k + 1, hu, t, x => by
    have hk : (iteratedDeriv k fun y : ℝ ↦ u (t, y)) = fun y ↦ (dirDeriv (0, 1))^[k] u (t, y) :=
      funext fun y ↦ iteratedDeriv_slice_snd k (hu.of_le (by norm_cast; omega)) t y
    rw [iteratedDeriv_succ, hk, Function.iterate_succ_apply']
    exact (hasDerivAt_slice_snd (contDiff_dirDeriv_iterate (0, 1) k
      (by simpa [Nat.add_comm 1 k] using hu)) t x).deriv

private lemma iteratedDeriv_slice_fst {u : ℝ × ℝ → ℝ} :
    ∀ k : ℕ, ContDiff ℝ k u → ∀ t x : ℝ,
      iteratedDeriv k (fun s : ℝ ↦ u (s, x)) t = (dirDeriv (1, 0))^[k] u (t, x)
  | 0, _, _, _ => rfl
  | k + 1, hu, t, x => by
    have hk : (iteratedDeriv k fun s : ℝ ↦ u (s, x)) = fun s ↦ (dirDeriv (1, 0))^[k] u (s, x) :=
      funext fun s ↦ iteratedDeriv_slice_fst k (hu.of_le (by norm_cast; omega)) s x
    rw [iteratedDeriv_succ, hk, Function.iterate_succ_apply']
    exact (hasDerivAt_slice_fst (contDiff_dirDeriv_iterate (1, 0) k
      (by simpa [Nat.add_comm 1 k] using hu)) t x).deriv

/-- Uniform compact-neighborhood Lagrange Taylor remainder bound in `(ε, y, h)`. -/
theorem uniform_taylor_prod_bound {F : ℝ × ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) F) (z₀ : ℝ) :
    ∃ M ≥ 0, ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (z₀ - 1) (z₀ + 1), ∀ h ∈ Icc (-1 : ℝ) 1,
      |F (ε, y + h) - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * h ^ k) * iteratedDeriv k (fun s ↦ F (ε, s)) y| ≤
        M * |h| ^ (n + 1) := by
  have hcont : Continuous ((dirDeriv (0, 1))^[n + 1] F) :=
    (contDiff_dirDeriv_iterate (n := 0) (0, 1) (n + 1) (by simpa using hF)).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := z₀ - 2) (b := z₀ + 2)) |>.bddAbove_image
    (f := fun p ↦ ‖(dirDeriv (0, 1))^[n + 1] F p‖) hcont.norm.continuousOn
  refine ⟨max C 0 / ((n + 1).factorial : ℝ), by positivity, fun ε hε y hy h hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [Finset.sum_range_succ']
  · have hne : y ≠ y + h := fun heq ↦ hh0 (by linarith)
    have hFy : ContDiff ℝ (n + 1) (fun s : ℝ ↦ F (ε, s)) :=
      hF.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := fun s : ℝ ↦ F (ε, s)) (x := y + h) (x₀ := y) (n := n) hne hFy.contDiffOn
    have hx'mem : (ε, x') ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (z₀ - 2) (z₀ + 2) :=
      ⟨hε, by rcases Set.mem_uIcc.mp (Ioo_subset_Icc_self hx') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith only [hy.1, hh.1, h1], by linarith only [hy.2, hh.2, h2]⟩⟩
    have htay : taylorWithinEval (fun s : ℝ ↦ F (ε, s)) n (uIcc y (y + h)) y (y + h) =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * h ^ k) * iteratedDeriv k (fun s ↦ F (ε, s)) y := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [add_sub_cancel_left, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_uIcc hne)
        (hFy.of_le (by exact_mod_cast hkn.trans (Nat.le_succ n))).contDiffAt left_mem_uIcc]
    rw [htay, iteratedDeriv_slice_snd (n + 1) hF ε x', add_sub_cancel_left] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow,
      abs_of_pos (a := ((n + 1).factorial : ℝ)) (by positivity)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hC ⟨(ε, x'), hx'mem, rfl⟩).trans (le_max_left C 0)) (pow_nonneg (abs_nonneg h) (n + 1)))
      (Nat.cast_nonneg ((n + 1).factorial))).trans_eq (by ring)

/-- Uniform product-filter Taylor expansion along `z₀ + c * dx` as `(dx, ε) → 𝓝[>] 0 ×ˢ 𝓝 0`. -/
theorem uniform_taylor_shift_prod {F : ℝ × ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) F) (z₀ c : ℝ) :
    (fun p : ℝ × ℝ ↦ F (p.2, z₀ + c * p.1) -
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (c * p.1) ^ k) * iteratedDeriv k (fun s ↦ F (p.2, s)) z₀)
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ (n + 1)) := by
  obtain ⟨M, _, hM⟩ := uniform_taylor_prod_bound hF z₀
  refine Asymptotics.isBigO_iff.mpr ⟨M * |c| ^ (n + 1), ?_⟩
  filter_upwards [(tendsto_fst.eventually (Ioo_mem_nhdsGT
    (by positivity : (0 : ℝ) < 1 / (|c| + 1)))).and (tendsto_snd.eventually
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))] with p ⟨hp1, hp2⟩
  have hch : |c * p.1| ≤ 1 := by
    have hmul : (|c| + 1) * p.1 < 1 := (lt_div_iff₀' (by positivity)).mp hp1.2
    rw [abs_mul, abs_of_pos hp1.1]
    exact (mul_le_mul_of_nonneg_right (by linarith only) hp1.1.le).trans hmul.le
  have hb := hM p.2 hp2 z₀ ⟨by linarith, by linarith⟩ (c * p.1) (abs_le.mp hch)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp1.1.le _)]
  refine hb.trans_eq ?_; rw [abs_mul, mul_pow, abs_of_pos hp1.1]; ring

/-- Multiplying an `O(dx ^ k)` product-filter bound by `dx` yields `O(dx ^ (k + 1))`. -/
theorem isBigO_prod_mul_dx {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ k)) :
    (fun p : ℝ × ℝ ↦ f p * p.1) =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ (k + 1)) :=
  (hf.mul (Asymptotics.isBigO_refl (fun p : ℝ × ℝ ↦ p.1) _)).congr_right fun p ↦ pow_succ p.1 k

/-- Multiplying an `O(dx ^ k)` product-filter bound by `ε` yields `O(|ε| * dx ^ k)`. -/
theorem isBigO_prod_mul_eps {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ k)) :
    (fun p : ℝ × ℝ ↦ p.2 * f p) =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ |p.2| * p.1 ^ k) :=
  ((Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun p ↦ by
    simp [Real.norm_eq_abs]⟩).mul hf).congr_right fun _ ↦ rfl

/-- Embedding of pure `O(dx ^ 3)`, `O(ε ^ 2)`, or `O(|ε| * dx ^ 2)` bounds into the thin-regime
error scale `dx ^ 3 + ε ^ 2 + |ε| * dx ^ 2`. -/
theorem isBigO_prod_to_thin {f : ℝ × ℝ → ℝ}
    (h : f =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3) ∨
         f =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.2 ^ 2) ∨
         f =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ |p.2| * p.1 ^ 2)) :
    f =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) := by
  have hb : ∀ g : ℝ × ℝ → ℝ, (∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 0,
      ‖g p‖ ≤ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) →
      g =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) := fun g hg ↦
    Asymptotics.isBigO_iff.mpr ⟨1, by
      filter_upwards [hg, tendsto_fst.eventually self_mem_nhdsWithin] with p hgp (hp : 0 < p.1)
      rwa [one_mul, Real.norm_eq_abs (_ + _), abs_of_nonneg (by positivity)]⟩
  rcases h with h | h | h
  · exact h.trans (hb _ (by
      filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p (hp : 0 < p.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.le 3)]
      linarith [sq_nonneg p.2, mul_nonneg (abs_nonneg p.2) (sq_nonneg p.1)]))
  · exact h.trans (hb _ (by
      filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p (hp : 0 < p.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg p.2)]
      linarith [pow_nonneg hp.le 3, mul_nonneg (abs_nonneg p.2) (sq_nonneg p.1)]))
  · exact h.trans (hb _ (by
      filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p (hp : 0 < p.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [pow_nonneg hp.le 3, sq_nonneg p.2]))

end SharedHelpers

/-! ### 2. Chapman–Enskog Closure and Genuine-Carrier Counterexample (Lines 717–728) -/

section ChapmanEnskog

/-- First-order Chapman–Enskog correction $v^{(1)} = -(1 - a^2) u_x$ for the Jin–Xin system. -/
def chapmanEnskogV1 (a ux : ℝ) : ℝ := -(1 - a ^ 2) * ux
/-- Unrepaired positive-sign Chapman–Enskog correction $v^{(1)} = (1 - a^2) u_x$. -/
def paperWrongChapmanEnskogV1 (a ux : ℝ) : ℝ := (1 - a ^ 2) * ux
/-- Thin-regime Chapman–Enskog flux closure $v = a u - \varepsilon (1 - a^2) u_x$. -/
def jinXinThinFlux (a ε u ux : ℝ) : ℝ := a * u - ε * (1 - a ^ 2) * ux
/-- Exact global $C^\infty$ affine-shear Jin–Xin solution
$U(t, x) = [x - a t,\, a (x - a t) - \varepsilon (1 - a^2)]^T$. -/
def jinXinAffineShear (a ε : ℝ) (q : ℝ × ℝ) : Fin 2 → ℝ :=
  ![q.2 - a * q.1, a * (q.2 - a * q.1) - ε * (1 - a ^ 2)]

section
variable (a ε u ux : ℝ) (q : ℝ × ℝ)
theorem chapmanEnskogV1_def : chapmanEnskogV1 a ux = -(1 - a ^ 2) * ux := by rfl
@[simp, grind =] theorem chapmanEnskogV1_zero : chapmanEnskogV1 a 0 = 0 := by
  simp [chapmanEnskogV1_def]
theorem paperWrongChapmanEnskogV1_def :
    paperWrongChapmanEnskogV1 a ux = (1 - a ^ 2) * ux := by rfl
@[simp, grind =] theorem paperWrongChapmanEnskogV1_zero :
    paperWrongChapmanEnskogV1 a 0 = 0 := by simp [paperWrongChapmanEnskogV1_def]
theorem jinXinThinFlux_def : jinXinThinFlux a ε u ux = a * u - ε * (1 - a ^ 2) * ux := by rfl
@[simp, grind =] theorem jinXinThinFlux_zero_eps : jinXinThinFlux a 0 u ux = a * u := by
  simp [jinXinThinFlux_def]
/-- Relation `jinXinThinFlux a ε u ux = a * u + ε * chapmanEnskogV1 a ux`. -/
theorem jinXinThinFlux_eq_chapmanEnskog :
    jinXinThinFlux a ε u ux = a * u + ε * chapmanEnskogV1 a ux := by
  rw [jinXinThinFlux_def, chapmanEnskogV1_def]; ring
theorem jinXinAffineShear_def :
    jinXinAffineShear a ε q = ![q.2 - a * q.1, a * (q.2 - a * q.1) - ε * (1 - a ^ 2)] := by rfl
@[simp, grind =] theorem jinXinAffineShear_zero : jinXinAffineShear a ε q 0 = q.2 - a * q.1 := by
  rw [jinXinAffineShear_def]; rfl
@[simp, grind =] theorem jinXinAffineShear_one :
    jinXinAffineShear a ε q 1 = a * (q.2 - a * q.1) - ε * (1 - a ^ 2) := by
  rw [jinXinAffineShear_def]; rfl
end

/-- Spatial differentiation of the thin-regime closure flux $v = a u - \varepsilon (1 - a^2) u_x$
yields $v_x = a u_x - \varepsilon (1 - a^2) u_{xx}$. -/
theorem hasDerivAt_jinXinThinFlux (a ε : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hux : DifferentiableAt ℝ u x) (huxx : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (fun y ↦ jinXinThinFlux a ε (u y) (deriv u y))
      (a * deriv u x - ε * (1 - a ^ 2) * iteratedDeriv 2 u x) x := by
  simp_rw [jinXinThinFlux_def]; rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hux.hasDerivAt.const_mul a).sub (huxx.hasDerivAt.const_mul (ε * (1 - a ^ 2)))

/-- Algebraic Chapman–Enskog derivation: if `U = ![u, a * u + ε * v₁]` solves the Jin–Xin
system with `ε ≠ 0`, then `v₁ = -(1 - a^2) u_x + ε * (a * (v₁)_x - (v₁)_t)`. -/
theorem chapmanEnskog_expansion_of_jinXin {a ε : ℝ} (hε : ε ≠ 0) {I Ω : Set ℝ}
    {u v₁ : ℝ × ℝ → ℝ} (hsol : IsJinXinSolution a ε I Ω (fun q ↦ ![u q, a * u q + ε * v₁ q]))
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) (hut : DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hv1t : DifferentiableAt ℝ (fun τ ↦ v₁ (τ, x)) t)
    (hv1x : DifferentiableAt ℝ (fun y ↦ v₁ (t, y)) x) :
    v₁ (t, x) = chapmanEnskogV1 a (deriv (fun y ↦ u (t, y)) x) +
      ε * (a * deriv (fun y ↦ v₁ (t, y)) x - deriv (fun τ ↦ v₁ (τ, x)) t) := by
  obtain ⟨h0, h1⟩ := isJinXinSolution_iff_pde.mp hsol
  have heq0 := (h0 t ht x hx).2.2; have heq1 := (h1 t ht x hx).2.2
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq0 heq1
  rw [((hux.hasDerivAt.const_mul a).fun_add (hv1x.hasDerivAt.const_mul ε)).deriv] at heq0
  rw [((hut.hasDerivAt.const_mul a).fun_add (hv1t.hasDerivAt.const_mul ε)).deriv,
    show -(a * u (t, x) + ε * v₁ (t, x) - a * u (t, x)) / ε = -v₁ (t, x) by field_simp [hε]; ring,
    show deriv (fun τ ↦ u (τ, x)) t =
      -a * deriv (fun y ↦ u (t, y)) x - ε * deriv (fun y ↦ v₁ (t, y)) x by linarith] at heq1
  rw [chapmanEnskogV1_def]; linear_combination heq1

/-- Under `|a| < 1` and `ux ≠ 0`, `paperWrongChapmanEnskogV1 a ux` differs from
`chapmanEnskogV1 a ux`, and for `ε ≠ 0` substituting it gives the opposite first-order correction
to `jinXinThinFlux`. -/
theorem chapmanEnskog_paperWrong_ne {a ux : ℝ} (ha : |a| < 1) (hux : ux ≠ 0) :
    paperWrongChapmanEnskogV1 a ux ≠ chapmanEnskogV1 a ux ∧
      ∀ (u ε : ℝ), ε ≠ 0 →
        a * u + ε * paperWrongChapmanEnskogV1 a ux ≠ jinXinThinFlux a ε u ux := by
  have hdiff : 0 < 1 - a ^ 2 := (jinXin_diffusivity_pos_iff a).mpr
    ((jinXin_subcharacteristic_iff a).mpr ha)
  refine ⟨fun heq ↦ ?_, fun u ε hε heq ↦ ?_⟩
  · rw [paperWrongChapmanEnskogV1_def, chapmanEnskogV1_def] at heq
    exact (mul_ne_zero (mul_ne_zero two_ne_zero hdiff.ne') hux) (by linarith)
  · rw [paperWrongChapmanEnskogV1_def, jinXinThinFlux_def] at heq
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hε) hdiff.ne') hux) (by linarith)

/-- Global $C^\infty$ smoothness of `jinXinAffineShear a ε` on `ℝ × ℝ`. -/
theorem contDiff_jinXinAffineShear (a ε : ℝ) : ContDiff ℝ ⊤ (jinXinAffineShear a ε) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  · exact (contDiff_const.mul (contDiff_snd.sub (contDiff_const.mul contDiff_fst))).sub
      contDiff_const

/-- For every `a : ℝ` and `ε ≠ 0`, `jinXinAffineShear a ε` is an exact global classical solution of
`IsJinXinSolution a ε univ univ`. -/
theorem isJinXinSolution_jinXinAffineShear (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    IsJinXinSolution a ε univ univ (jinXinAffineShear a ε) := by
  rw [isJinXinSolution_iff_pde]; refine ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩
  · have ht : HasDerivAt (fun τ ↦ jinXinAffineShear a ε (τ, x) 0) (-a) t :=
      ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul a)).congr_deriv (by ring)
    have hx : HasDerivAt (fun y ↦ jinXinAffineShear a ε (t, y) 1) a x :=
      ((((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).const_mul a).fun_sub
        (hasDerivAt_const x (ε * (1 - a ^ 2)))).congr_deriv (by ring)
    exact ⟨ht.differentiableAt, hx.differentiableAt, by rw [ht.deriv, hx.deriv]; ring⟩
  · have ht : HasDerivAt (fun τ ↦ jinXinAffineShear a ε (τ, x) 1) (-a ^ 2) t :=
      ((((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul a)).const_mul a).fun_sub
        (hasDerivAt_const t (ε * (1 - a ^ 2)))).congr_deriv (by ring)
    have hx : HasDerivAt (fun y ↦ jinXinAffineShear a ε (t, y) 0) 1 x :=
      ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).congr_deriv (by ring)
    refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩
    rw [ht.deriv, hx.deriv, jinXinAffineShear_zero, jinXinAffineShear_one]; field_simp [hε]; ring

/-- Refutation of `paperWrongChapmanEnskogV1` on `jinXinAffineShear`: for `|a| < 1`, the exact
global Jin–Xin solution `U_ε = jinXinAffineShear a ε` (`ε > 0`) satisfies
`(v_ε - a u_ε) / ε = chapmanEnskogV1 a (u_ε)_x` identically with zero remainder, whereas
`(v_ε - a u_ε) / ε ≠ paperWrongChapmanEnskogV1 a (u_ε)_x` for all `ε > 0` and
`v_ε - (a u_ε + ε paperWrongChapmanEnskogV1 a (u_ε)_x)` fails to be `O(ε^2)` as `ε → 0⁺`. -/
theorem not_paperWrongChapmanEnskog_jinXinAffineShear {a : ℝ} (ha : |a| < 1) (t x : ℝ) :
    (∀ ε : ℝ, 0 < ε →
      IsJinXinSolution a ε univ univ (jinXinAffineShear a ε) ∧
      (jinXinAffineShear a ε (t, x) 1 - a * jinXinAffineShear a ε (t, x) 0) / ε =
        chapmanEnskogV1 a (deriv (fun y ↦ jinXinAffineShear a ε (t, y) 0) x) ∧
      (jinXinAffineShear a ε (t, x) 1 - a * jinXinAffineShear a ε (t, x) 0) / ε ≠
        paperWrongChapmanEnskogV1 a (deriv (fun y ↦ jinXinAffineShear a ε (t, y) 0) x)) ∧
    ¬ ((fun ε : ℝ ↦ jinXinAffineShear a ε (t, x) 1 -
          (a * jinXinAffineShear a ε (t, x) 0 +
            ε * paperWrongChapmanEnskogV1 a (deriv (fun y ↦ jinXinAffineShear a ε (t, y) 0) x)))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2)) := by
  have hdiff : 0 < 1 - a ^ 2 := (jinXin_diffusivity_pos_iff a).mpr
    ((jinXin_subcharacteristic_iff a).mpr ha)
  have hux : ∀ ε : ℝ, deriv (fun y ↦ jinXinAffineShear a ε (t, y) 0) x = 1 := fun ε ↦
    (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).congr_deriv (by ring)).deriv
  refine ⟨fun ε hε ↦ ⟨isJinXinSolution_jinXinAffineShear a hε.ne', ?_, ?_⟩, fun hO ↦ ?_⟩
  · rw [hux, jinXinAffineShear_zero, jinXinAffineShear_one, chapmanEnskogV1_def]
    field_simp [hε.ne']; ring
  · rw [hux, jinXinAffineShear_zero, jinXinAffineShear_one, paperWrongChapmanEnskogV1_def,
      show (a * (x - a * t) - ε * (1 - a ^ 2) - a * (x - a * t)) / ε = -(1 - a ^ 2) by
        field_simp [hε.ne']; ring, mul_one]; linarith
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp hC
    set ε₀ := min (δ / 2) ((1 - a ^ 2) / max C 1)
    have hε0 : 0 < ε₀ := lt_min (half_pos hδ) (div_pos hdiff (lt_max_of_lt_right one_pos))
    have hb : ‖jinXinAffineShear a ε₀ (t, x) 1 - (a * jinXinAffineShear a ε₀ (t, x) 0 +
        ε₀ * paperWrongChapmanEnskogV1 a (deriv (fun y ↦ jinXinAffineShear a ε₀ (t, y) 0) x))‖ ≤
        C * ‖ε₀ ^ 2‖ :=
      hmem ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
               exact (min_le_left _ _).trans_lt (half_lt_self hδ), hε0⟩
    rw [show jinXinAffineShear a ε₀ (t, x) 1 - (a * jinXinAffineShear a ε₀ (t, x) 0 +
        ε₀ * paperWrongChapmanEnskogV1 a (deriv (fun y ↦ jinXinAffineShear a ε₀ (t, y) 0) x)) =
        -(2 * (1 - a ^ 2) * ε₀) by
          rw [hux, jinXinAffineShear_zero, jinXinAffineShear_one, paperWrongChapmanEnskogV1_def]
          ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (sq_pos_of_pos hε0)] at hb
    have hCε : C * ε₀ ≤ 1 - a ^ 2 := (mul_le_mul_of_nonneg_right (le_max_left C 1) hε0.le).trans
      ((le_div_iff₀' (lt_max_of_lt_right one_pos)).mp (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right hCε hε0.le, mul_pos hdiff hε0]

end ChapmanEnskog

/-! ### 3. Thin-Regime Viscous PDE and Cauchy–Kowalevski Expansion (`\eqref{22}`, `\eqref{CENEl1}`)
-/

section ThinPDE

/-- Classical solution of $u_t + a u_x = \varepsilon (1 - a^2) u_{xx}$ on $I \times \Omega$. -/
def IsJinXinThinSolution (a ε : ℝ) (I Ω : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ u (t, y)) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ u (t, y))) x ∧
    deriv (fun τ ↦ u (τ, x)) t + a * deriv (fun y ↦ u (t, y)) x =
      ε * (1 - a ^ 2) * iteratedDeriv 2 (fun y ↦ u (t, y)) x

theorem isJinXinThinSolution_def (a ε : ℝ) (I Ω : Set ℝ) (u : ℝ × ℝ → ℝ) :
    IsJinXinThinSolution a ε I Ω u = ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ u (t, y)) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u (t, y))) x ∧
      deriv (fun τ ↦ u (τ, x)) t + a * deriv (fun y ↦ u (t, y)) x =
        ε * (1 - a ^ 2) * iteratedDeriv 2 (fun y ↦ u (t, y)) x := by rfl

@[simp, grind =]
theorem isJinXinThinSolution_iff {a ε : ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsJinXinThinSolution a ε I Ω u ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ u (t, y)) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u (t, y))) x ∧
      deriv (fun τ ↦ u (τ, x)) t + a * deriv (fun y ↦ u (t, y)) x =
        ε * (1 - a ^ 2) * iteratedDeriv 2 (fun y ↦ u (t, y)) x := Iff.rfl

/-- Domain monotonicity for `IsJinXinThinSolution`. -/
theorem IsJinXinThinSolution.mono {a ε : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsJinXinThinSolution a ε I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsJinXinThinSolution a ε I₁ Ω₁ u := fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Exact global $C^\infty$ viscous traveling-wave witness
$(t, x) \mapsto \exp(-\varepsilon (1 - a^2) t) \cos(x - a t)$. -/
def thinViscousWave (a ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-ε * (1 - a ^ 2) * q.1) * Real.cos (q.2 - a * q.1)
theorem thinViscousWave_def (a ε : ℝ) :
    thinViscousWave a ε = fun q : ℝ × ℝ ↦
      Real.exp (-ε * (1 - a ^ 2) * q.1) * Real.cos (q.2 - a * q.1) := by rfl
@[simp, grind =] theorem thinViscousWave_zero_zero (a ε : ℝ) :
    thinViscousWave a ε (0, 0) = 1 := by simp [thinViscousWave_def]

/-- Smoothness (`C^∞`) of `thinViscousWave` jointly in `(ε, (t, x))`. -/
theorem contDiff_thinViscousWave_joint (a : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦ thinViscousWave a p.1 p.2) := by
  simp_rw [thinViscousWave_def]
  exact (((contDiff_fst.neg.mul contDiff_const).mul (contDiff_fst.comp contDiff_snd)).exp).mul
    (Real.contDiff_cos.comp
      ((contDiff_snd.comp contDiff_snd).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))

/-- Smoothness (`C^∞`) of `thinViscousWave a ε` on `ℝ × ℝ`. -/
theorem contDiff_thinViscousWave (a ε : ℝ) : ContDiff ℝ ⊤ (thinViscousWave a ε) :=
  (contDiff_thinViscousWave_joint a).comp (contDiff_const.prodMk contDiff_id)

/-- For all `a, ε : ℝ`, `thinViscousWave a ε` solves `IsJinXinThinSolution` on `ℝ × ℝ`. -/
theorem isJinXinThinSolution_thinViscousWave (a ε : ℝ) :
    IsJinXinThinSolution a ε univ univ (thinViscousWave a ε) := by
  rw [isJinXinThinSolution_iff]; intro t _ x _; set c := ε * (1 - a ^ 2)
  have ht : HasDerivAt (fun τ ↦ thinViscousWave a ε (τ, x))
      (-c * Real.exp (-c * t) * Real.cos (x - a * t) +
        a * Real.exp (-c * t) * Real.sin (x - a * t)) t := by
    rw [show (fun τ ↦ thinViscousWave a ε (τ, x)) =
        fun τ ↦ Real.exp (-c * τ) * Real.cos (x - a * τ) from funext fun τ ↦ by
      simp [thinViscousWave_def, c, mul_assoc]]
    exact (((hasDerivAt_id' t).const_mul (-c)).exp.mul
      (((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul a)).cos)).congr_deriv (by ring)
  have hx_deriv : ∀ y, deriv (fun z ↦ thinViscousWave a ε (t, z)) y =
      -Real.exp (-c * t) * Real.sin (y - a * t) := fun y ↦ by
    rw [show (fun z ↦ thinViscousWave a ε (t, z)) =
        fun z ↦ Real.exp (-c * t) * Real.cos (z - a * t) from funext fun z ↦ by
      simp [thinViscousWave_def, c, mul_assoc]]
    exact (((((hasDerivAt_id' y).fun_sub (hasDerivAt_const y (a * t))).cos).const_mul
      (Real.exp (-c * t))).congr_deriv (by ring)).deriv
  have hx1 : DifferentiableAt ℝ (fun y ↦ thinViscousWave a ε (t, y)) x :=
    ((contDiff_thinViscousWave a ε).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) x
  have hx2 : HasDerivAt (deriv (fun y ↦ thinViscousWave a ε (t, y)))
      (-Real.exp (-c * t) * Real.cos (x - a * t)) x := by
    rw [show (deriv (fun y ↦ thinViscousWave a ε (t, y))) =
        fun y ↦ -Real.exp (-c * t) * Real.sin (y - a * t) from funext hx_deriv]
    exact ((((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).sin).const_mul
      (-Real.exp (-c * t))).congr_deriv (by ring)
  refine ⟨ht.differentiableAt, hx1, hx2.differentiableAt, ?_⟩
  rw [ht.deriv, hx_deriv x, iteratedDeriv_succ, iteratedDeriv_one, hx2.deriv]; dsimp [c]; ring

/-- Non-tautology check: `Prod.fst` fails `IsJinXinThinSolution` for any `a, ε`. -/
theorem not_isJinXinThinSolution_fst (a ε : ℝ) :
    ¬ IsJinXinThinSolution a ε univ univ Prod.fst := by
  intro h; obtain ⟨_, _, _, heq⟩ := (isJinXinThinSolution_iff.mp h) 0 (mem_univ 0) 0 (mem_univ 0)
  have h2 : iteratedDeriv 2 (fun y : ℝ ↦ ((0 : ℝ), y).1) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦
        (hasDerivAt_const _ (0 : ℝ)).deriv, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv]
  change deriv (fun τ : ℝ ↦ τ) 0 + a * deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 =
    ε * (1 - a ^ 2) * iteratedDeriv 2 (fun y : ℝ ↦ ((0 : ℝ), y).1) 0 at heq
  rw [(hasDerivAt_id' (0 : ℝ)).deriv, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv, h2] at heq
  norm_num at heq

/-- Exact first and second temporal derivatives for any `C^4` solution of `IsJinXinThinSolution`.
-/
theorem thinSolution_time_derivs {a ε : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hsol : IsJinXinThinSolution a ε univ univ u) (t x : ℝ) :
    deriv (fun s ↦ u (s, x)) t =
      -a * deriv (fun y ↦ u (t, y)) x +
        ε * (1 - a ^ 2) * iteratedDeriv 2 (fun y ↦ u (t, y)) x ∧
    iteratedDeriv 2 (fun s ↦ u (s, x)) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ u (t, y)) x -
        2 * ε * a * (1 - a ^ 2) * iteratedDeriv 3 (fun y ↦ u (t, y)) x +
        ε ^ 2 * (1 - a ^ 2) ^ 2 * iteratedDeriv 4 (fun y ↦ u (t, y)) x := by
  have hpde : ∀ p : ℝ × ℝ, dirDeriv (1, 0) u p =
      -a * dirDeriv (0, 1) u p + ε * (1 - a ^ 2) * (dirDeriv (0, 1))^[2] u p := fun p ↦ by
    obtain ⟨_, _, _, heq⟩ :=
      (isJinXinThinSolution_iff.mp hsol) p.1 (mem_univ p.1) p.2 (mem_univ p.2)
    have h1 := iteratedDeriv_slice_fst 1 (hu.of_le (by norm_num)) p.1 p.2
    have h2 := iteratedDeriv_slice_snd 1 (hu.of_le (by norm_num)) p.1 p.2
    have h3 := iteratedDeriv_slice_snd 2 (hu.of_le (by norm_num)) p.1 p.2
    rw [iteratedDeriv_one, Function.iterate_one] at h1 h2; rw [← h1, ← h2, ← h3]; linarith
  refine ⟨by
    have h1 := iteratedDeriv_slice_fst 1 (hu.of_le (by norm_num)) t x
    have h2 := iteratedDeriv_slice_snd 1 (hu.of_le (by norm_num)) t x
    have h3 := iteratedDeriv_slice_snd 2 (hu.of_le (by norm_num)) t x
    rw [iteratedDeriv_one, Function.iterate_one] at h1 h2; rw [h1, h2, h3]; exact hpde (t, x), ?_⟩
  have hut : ContDiff ℝ 3 (dirDeriv (1, 0) u) := contDiff_dirDeriv (hu.of_le (by norm_num)) (1, 0)
  have hux : ContDiff ℝ 3 (dirDeriv (0, 1) u) := contDiff_dirDeriv (hu.of_le (by norm_num)) (0, 1)
  have huxx : ContDiff ℝ 2 ((dirDeriv (0, 1))^[2] u) :=
    contDiff_dirDeriv_iterate (n := 2) (0, 1) 2 hu
  have hutx : ∀ p, dirDeriv (1, 0) (dirDeriv (0, 1) u) p =
      -a * (dirDeriv (0, 1))^[2] u p + ε * (1 - a ^ 2) * (dirDeriv (0, 1))^[3] u p := fun p ↦ by
    rw [symm_dirDeriv (hu.of_le (by norm_num)) (1, 0) (0, 1) p]
    have hd_l := hasDerivAt_slice_snd (hut.of_le (by norm_num)) p.1 p.2
    rw [show (fun z ↦ dirDeriv (1, 0) u (p.1, z)) = fun z ↦ -a * dirDeriv (0, 1) u (p.1, z) +
        ε * (1 - a ^ 2) * (dirDeriv (0, 1))^[2] u (p.1, z) from
      funext fun z ↦ hpde (p.1, z)] at hd_l
    exact hd_l.unique (((hasDerivAt_slice_snd (hux.of_le (by norm_num)) p.1 p.2).const_mul (-a)).add
      ((hasDerivAt_slice_snd (huxx.of_le (by norm_num)) p.1 p.2).const_mul (ε * (1 - a ^ 2))))
  have hutxx : ∀ p, dirDeriv (1, 0) ((dirDeriv (0, 1))^[2] u) p =
      -a * (dirDeriv (0, 1))^[3] u p + ε * (1 - a ^ 2) * (dirDeriv (0, 1))^[4] u p := fun p ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      symm_dirDeriv (hux.of_le (by norm_num)) (1, 0) (0, 1) p]
    have hd_l := hasDerivAt_slice_snd
      ((contDiff_dirDeriv (n := 2) (hux.of_le (by norm_num)) (1, 0)).of_le (by norm_num)) p.1 p.2
    rw [show (fun z ↦ dirDeriv (1, 0) (dirDeriv (0, 1) u) (p.1, z)) =
        fun z ↦ -a * (dirDeriv (0, 1))^[2] u (p.1, z) +
          ε * (1 - a ^ 2) * (dirDeriv (0, 1))^[3] u (p.1, z) from funext fun z ↦ hutx (p.1, z)]
      at hd_l
    exact hd_l.unique (((hasDerivAt_slice_snd (huxx.of_le (by norm_num)) p.1 p.2).const_mul
      (-a)).add ((hasDerivAt_slice_snd (contDiff_dirDeriv_iterate (n := 1) (0, 1) 3 hu)
        p.1 p.2).const_mul (ε * (1 - a ^ 2))))
  have hutt : (dirDeriv (1, 0))^[2] u (t, x) =
      -a * dirDeriv (1, 0) (dirDeriv (0, 1) u) (t, x) +
        ε * (1 - a ^ 2) * dirDeriv (1, 0) ((dirDeriv (0, 1))^[2] u) (t, x) := by
    have hd_l := hasDerivAt_slice_fst (hut.of_le (by norm_num)) t x
    rw [show (fun s ↦ dirDeriv (1, 0) u (s, x)) = fun s ↦ -a * dirDeriv (0, 1) u (s, x) +
        ε * (1 - a ^ 2) * (dirDeriv (0, 1))^[2] u (s, x) from funext fun s ↦ hpde (s, x)] at hd_l
    exact hd_l.unique (((hasDerivAt_slice_fst (hux.of_le (by norm_num)) t x).const_mul (-a)).add
      ((hasDerivAt_slice_fst (huxx.of_le (by norm_num)) t x).const_mul (ε * (1 - a ^ 2))))
  rw [iteratedDeriv_slice_fst 2 (hu.of_le (by norm_num)) t x,
    iteratedDeriv_slice_snd 2 (hu.of_le (by norm_num)) t x,
    iteratedDeriv_slice_snd 3 (hu.of_le (by norm_num)) t x,
    iteratedDeriv_slice_snd 4 hu t x, hutt, hutx (t, x), hutxx (t, x)]; ring

/-- Replacing $u_{tt}$ with $+v_{xx}$ disagrees with the true second time derivative $u_{tt}$ on
`thinViscousWave a ε` at `(0, 0)` for every `0 < a < 1` and `ε : ℝ`. -/
theorem paperWrongThinTimeTerm_ne {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let u := thinViscousWave a ε
    let v : ℝ × ℝ → ℝ := fun q ↦ jinXinThinFlux a ε (u q) (deriv (fun y ↦ u (q.1, y)) q.2)
    iteratedDeriv 2 (fun y ↦ v (0, y)) 0 ≠ iteratedDeriv 2 (fun τ ↦ u (τ, 0)) 0 := by
  intro u v
  have hux0 : (fun y : ℝ ↦ u (0, y)) = Real.cos := by ext y; simp [u, thinViscousWave_def]
  have hc1 : deriv Real.cos = fun y ↦ -Real.sin y := funext fun y ↦ (Real.hasDerivAt_cos y).deriv
  have hc2 : deriv (fun y ↦ -Real.sin y) = fun y ↦ -Real.cos y :=
    funext fun y ↦ (Real.hasDerivAt_sin y).fun_neg.deriv
  have hc3 : deriv (fun y ↦ -Real.cos y) = Real.sin := funext fun y ↦ by
    rw [(Real.hasDerivAt_cos y).fun_neg.deriv]; simp
  have hv0 : (fun y : ℝ ↦ v (0, y)) = fun y ↦ a * Real.cos y + ε * (1 - a ^ 2) * Real.sin y := by
    ext y; dsimp only [v]; rw [jinXinThinFlux_def, hux0, congr_fun hux0 y, hc1]; ring
  have hv_xx : iteratedDeriv 2 (fun y ↦ v (0, y)) 0 = -a := by
    rw [hv0, iteratedDeriv_succ, iteratedDeriv_one, show
        deriv (fun y ↦ a * Real.cos y + ε * (1 - a ^ 2) * Real.sin y) =
          fun y ↦ -a * Real.sin y + ε * (1 - a ^ 2) * Real.cos y from funext fun y ↦
        (((Real.hasDerivAt_cos y).const_mul a).fun_add
          ((Real.hasDerivAt_sin y).const_mul (ε * (1 - a ^ 2)))).congr_deriv (by ring) |>.deriv,
      (((Real.hasDerivAt_sin 0).const_mul (-a)).fun_add
        ((Real.hasDerivAt_cos 0).const_mul (ε * (1 - a ^ 2)))).deriv]; simp
  have htd := (thinSolution_time_derivs ((contDiff_thinViscousWave a ε).of_le le_top)
    (isJinXinThinSolution_thinViscousWave a ε) 0 0).2
  rw [hv_xx, htd, hux0, iteratedDeriv_succ, iteratedDeriv_one, hc1,
    (Real.hasDerivAt_sin 0).fun_neg.deriv,
    show iteratedDeriv 3 Real.cos 0 = 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hc1, hc2,
        (Real.hasDerivAt_cos 0).fun_neg.deriv]; simp,
    show iteratedDeriv 4 Real.cos 0 = 1 by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        hc1, hc2, hc3, (Real.hasDerivAt_sin 0).deriv]; simp]
  simp only [Real.cos_zero, mul_neg, mul_one, mul_zero, sub_zero]
  nlinarith [sq_nonneg (ε * (1 - a ^ 2))]

/-- Second-order Cauchy–Kowalevski polynomial expression for the thin-regime viscous PDE. -/
def thinExactCKExpr (a ε dt u ux uxx uxxx : ℝ) : ℝ :=
  u - dt * a * ux + (1 / 2) * dt ^ 2 * a ^ 2 * uxx +
    ε * dt * (1 - a ^ 2) * (uxx - a * dt * uxxx)
theorem thinExactCKExpr_def (a ε dt u ux uxx uxxx : ℝ) :
    thinExactCKExpr a ε dt u ux uxx uxxx =
      u - dt * a * ux + (1 / 2) * dt ^ 2 * a ^ 2 * uxx +
        ε * dt * (1 - a ^ 2) * (uxx - a * dt * uxxx) := by rfl
@[simp, grind =] theorem thinExactCKExpr_zero_dt (a ε u ux uxx uxxx : ℝ) :
    thinExactCKExpr a ε 0 u ux uxx uxxx = u := by simp [thinExactCKExpr_def]

/-- Uniform Cauchy–Kowalevski Taylor expansion for any jointly `C^4` family of thin-regime
solutions `U (ε, ·)` as `(dx, ε) → 𝓝[>] 0 ×ˢ 𝓝 0`. -/
theorem thin_cauchyKowalevski_prod_isBigO (a lam : ℝ) {U : ℝ × (ℝ × ℝ) → ℝ}
    (hU : ContDiff ℝ 4 U)
    (hsol : ∀ᶠ ε in 𝓝 0, IsJinXinThinSolution a ε univ univ (fun q ↦ U (ε, q)))
    (t x : ℝ) :
    (fun p : ℝ × ℝ ↦
      U (p.2, (t + lam * p.1, x)) -
        thinExactCKExpr a p.2 (lam * p.1) (U (p.2, (t, x)))
          (deriv (fun y ↦ U (p.2, (t, y))) x)
          (iteratedDeriv 2 (fun y ↦ U (p.2, (t, y))) x)
          (iteratedDeriv 3 (fun y ↦ U (p.2, (t, y))) x))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) := by
  let Ft : ℝ × ℝ → ℝ := fun q ↦ U (q.1, (q.2, x))
  have hFt : ContDiff ℝ 3 Ft :=
    (hU.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have htay : (fun p : ℝ × ℝ ↦ U (p.2, (t + lam * p.1, x)) -
      (U (p.2, (t, x)) + lam * p.1 * deriv (fun s ↦ U (p.2, (s, x))) t +
        (1 / 2) * (lam * p.1) ^ 2 * iteratedDeriv 2 (fun s ↦ U (p.2, (s, x))) t))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) :=
    isBigO_prod_to_thin (Or.inl <| (uniform_taylor_shift_prod hFt t lam).congr_left
      fun _ ↦ by simp [Ft, Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one])
  let Fx : ℝ × ℝ → ℝ := fun q ↦ U (q.1, (t, q.2))
  have hFx : ContDiff ℝ 4 Fx := hU.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hcont4 : Continuous (fun ε : ℝ ↦ (dirDeriv (0, 1))^[4] Fx (ε, x)) :=
    (contDiff_dirDeriv_iterate (n := 0) (0, 1) 4
      (by simpa using hFx)).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (f := fun ε : ℝ ↦ ‖(dirDeriv (0, 1))^[4] Fx (ε, x)‖) hcont4.norm.continuousOn
  have heps2 : (fun p : ℝ × ℝ ↦
      (U (p.2, (t, x)) + lam * p.1 * deriv (fun s ↦ U (p.2, (s, x))) t +
        (1 / 2) * (lam * p.1) ^ 2 * iteratedDeriv 2 (fun s ↦ U (p.2, (s, x))) t) -
      thinExactCKExpr a p.2 (lam * p.1) (U (p.2, (t, x)))
        (deriv (fun y ↦ U (p.2, (t, y))) x) (iteratedDeriv 2 (fun y ↦ U (p.2, (t, y))) x)
        (iteratedDeriv 3 (fun y ↦ U (p.2, (t, y))) x))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.2 ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(1 / 2 : ℝ) * (1 - a ^ 2) ^ 2 * lam ^ 2 * max B 0, ?_⟩
    filter_upwards [(tendsto_fst.eventually (Ioo_mem_nhdsGT one_pos)).and
      ((tendsto_snd.eventually
        (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))).and
        (tendsto_snd.eventually hsol))] with p ⟨hp1, hp2, hsp⟩
    obtain ⟨h1, h2⟩ := thinSolution_time_derivs (u := fun q ↦ U (p.2, q))
      (hU.comp (contDiff_const.prodMk contDiff_id)) hsp t x
    have h4 : |iteratedDeriv 4 (fun y ↦ U (p.2, (t, y))) x| ≤ max B 0 := by
      rw [show (fun y ↦ U (p.2, (t, y))) = fun y ↦ Fx (p.2, y) from rfl,
        iteratedDeriv_slice_snd 4 hFx p.2 x]
      exact (hB ⟨p.2, hp2, rfl⟩).trans (le_max_left B 0)
    have hp1sq : p.1 ^ 2 ≤ 1 := by nlinarith [hp1.1, hp1.2]
    rw [show (U (p.2, (t, x)) + lam * p.1 * deriv (fun s ↦ U (p.2, (s, x))) t +
          (1 / 2) * (lam * p.1) ^ 2 * iteratedDeriv 2 (fun s ↦ U (p.2, (s, x))) t) -
        thinExactCKExpr a p.2 (lam * p.1) (U (p.2, (t, x)))
          (deriv (fun y ↦ U (p.2, (t, y))) x) (iteratedDeriv 2 (fun y ↦ U (p.2, (t, y))) x)
          (iteratedDeriv 3 (fun y ↦ U (p.2, (t, y))) x) =
        (((1 / 2) * (1 - a ^ 2) ^ 2 * lam ^ 2) * p.1 ^ 2 *
          iteratedDeriv 4 (fun y ↦ U (p.2, (t, y))) x) * p.2 ^ 2 by
        rw [thinExactCKExpr_def, h1, h2]; ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.2),
      abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 - a ^ 2) ^ 2 * lam ^ 2),
      abs_of_nonneg (sq_nonneg p.1)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hp1sq (by positivity)) h4 (abs_nonneg _)
        (by positivity)) (sq_nonneg p.2)).trans_eq (by ring)
  exact (htay.add (isBigO_prod_to_thin (Or.inr (Or.inl heps2)))).congr_left fun _ ↦ by ring

end ThinPDE

end
end Papers.arxiv_2510_08134
