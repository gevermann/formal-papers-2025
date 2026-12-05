module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Maronikolakis, "Simultaneous
   Approximation by Finite Blaschke Products and Bounded Universal Functions", arXiv:2511.06543,
   https://arxiv.org/abs/2511.06543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06543.HerglotzBoundary
public import Papers.arxiv_2511_06543.RudinCarleson

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2511_06543.SingularInnerBase
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Disc-Algebra Approximation off Open Neighborhoods and Dilated Simultaneous Blaschke Approximation

This module constructs disc-algebra approximants in the closed unit ball of $A(\mathbb{D})$
(`Complex.DiskAlgebra`) matching a given boundary function $\varphi \in BC(K)$
(`unitBallContinuousOn K`) on $K$ while staying close to $1$ (or to a given
$f \in A(\mathbb{D})$ with $\|f\| \le 1$ and $|f| \equiv 1$ on $K$) outside an open neighborhood
$U \supseteq K$, and deduces simultaneous approximation by finite Blaschke products of
$\varphi \in BC(K)$ along radial dilates $r K$ and $f \in \mathcal{B}$ on compact subsets
$L \subseteq B(0, 1)$, formalizing Lemma 2.6, Proposition 2.7, and Theorem 2.2 of Konstantinos
Maronikolakis,
*Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*
(`Blaschke.tex`).

## Main declarations

- `Papers.arxiv_2511_06543.exists_diskAlgebra_approx_one_off_open`: approximation of
  $\varphi \in BC(K)$ on $K$ and of $1$ on $\overline{B(0, 1)} \setminus U$ by an element
  $g \in A(\mathbb{D})$ with $\|g\| \le 1$.
- `Papers.arxiv_2511_06543.exists_diskAlgebra_approx_of_norm_one_on`: approximation of
  $\varphi \in BC(K)$ on $K$ and of $f \in A(\mathbb{D})$ (with $\|f\| \le 1$ and $|f| \equiv 1$
  on $K$) on $\overline{B(0, 1)} \setminus U$ by an element $g \in A(\mathbb{D})$ with $\|g\| \le
  1$.
- `Papers.arxiv_2511_06543.exists_finiteBlaschke_simul_approx_disc`: simultaneous uniform
  approximation of $\varphi \in BC(K)$ along radial dilates $z \mapsto B(r z)$ for all
  $r \in (r_0, 1)$ and of $f \in \mathcal{B}$ on compact $L \subseteq B(0, 1)$ by finite Blaschke
  products $B$.

## Source correspondence

- `Blaschke.tex`:
  - `\label{approxRC1}` (`lines 276–326`): `exists_diskAlgebra_approx_one_off_open`.
  - `\label{approxRC}` (`lines 328–336`): `exists_diskAlgebra_approx_of_norm_one_on`.
  - `\label{sim_approx_disc}` (`lines 167–170`, `338–348`):
    `exists_finiteBlaschke_simul_approx_disc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Disc-algebra approximation on $K$ and off open neighborhoods -/

section DiskAlgebraApprox

private lemma nonempty_homeomorph_leftRect_closedBall {M : ℝ} (hM : 0 < M) :
    Nonempty (↥({w : ℂ | -M ≤ w.re ∧ w.re ≤ 0 ∧ |w.im| ≤ M}) ≃ₜ closedBall (0 : ℂ) 1) := by
  let R : Set ℂ := {w : ℂ | -M ≤ w.re ∧ w.re ≤ 0 ∧ |w.im| ≤ M}
  let B : Set (ℝ × ℝ) := Icc (-M) 0 ×ˢ Icc (-M) M
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hmem : ∀ w : ℂ, w ∈ R ↔ e w ∈ B := fun w ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, abs_le.mp h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, abs_le.mpr h3⟩⟩
  let he₁ : R ≃ₜ B :=
    { toFun := fun w ↦ ⟨e w.1, (hmem w.1).mp w.2⟩
      invFun := fun p ↦
        ⟨e.symm p.1, (hmem (e.symm p.1)).mpr (by rw [e.apply_symm_apply]; exact p.2)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun p ↦ Subtype.ext (e.apply_symm_apply p.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨he₂⟩ := TauCeti.nonempty_homeomorph_Icc_prod_closedBall (F := ℂ)
    (by linarith : -M < 0) (by linarith : -M < M) Complex.finrank_real_complex
  exact ⟨he₁.trans he₂⟩

/-- **Disc-algebra approximation of $\varphi \in BC(K)$ on $K$ and of $1$ off an open set**:
for every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$,
$\varphi \in BC(K)$ (`Complex.unitBallContinuousOn K`), open set $U \supseteq K$, and
$\varepsilon > 0$, there exists $g \in A(\mathbb{D})$ (`Complex.DiskAlgebra`) with $\|g\| \le 1$,
$\|g(z) - \varphi(z)\| < \varepsilon$ for all $z \in K$, and $\|g(z) - 1\| < \varepsilon$ for all
$z \in \overline{B(0, 1)} \setminus U$. -/
theorem exists_diskAlgebra_approx_one_off_open {K U : Set ℂ} {φ : C(K, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hφ : φ ∈ unitBallContinuousOn K) (hU_open : IsOpen U) (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ g : DiskAlgebra, ‖g‖ ≤ 1 ∧
      (∀ z : K, ‖g.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ - φ z‖ < ε) ∧
      ∀ z : closedBall (0 : ℂ) 1, z.1 ∉ U → ‖g.1 z - 1‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  rcases isEmpty_or_nonempty K with _ | _
  · exact ⟨1, norm_one_diskAlgebra.le, fun z ↦ isEmptyElim z,
      fun _ _ ↦ by simpa using hε⟩
  obtain ⟨φ', hφ'_ball, hφ'_ne, hφ'_approx⟩ :=
    exists_nonvanishing_approx_unitBallContinuousOn hK_sub hK_comp hK_null hφ (half_pos hε)
  obtain ⟨φ₀, hφ₀_exp, hφ₀_re, _⟩ :=
    exists_continuous_log_of_hausdorffMeasure_zero hK_sub hK_comp hK_null φ' hφ'_ne
  let M : ℝ := ‖φ₀‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg φ₀) zero_lt_one
  let R : Set ℂ := {w : ℂ | -M ≤ w.re ∧ w.re ≤ 0 ∧ |w.im| ≤ M}
  have hφ₀_R : ∀ z : K, φ₀ z ∈ R := fun z ↦ by
    have hle : ‖φ₀ z‖ ≤ M :=
      (ContinuousMap.norm_coe_le_norm φ₀ z).trans (by dsimp only [M]; linarith)
    refine ⟨?_, hφ₀_re z (hφ'_ball z), (Complex.abs_im_le_norm (φ₀ z)).trans hle⟩
    have hre_abs : |(φ₀ z).re| ≤ M := (Complex.abs_re_le_norm (φ₀ z)).trans hle
    linarith [neg_abs_le (φ₀ z).re]
  obtain ⟨Φ, hΦ_K, hΦ_R⟩ := exists_diskAlgebra_extension_of_homeomorph_closedBall hK_sub hK_comp
    hK_null φ₀ (nonempty_homeomorph_leftRect_closedBall hM_pos) hφ₀_R
  have hΦ_norm : ∀ z : closedBall (0 : ℂ) 1, ‖Φ.1 z‖ ≤ 2 * M := fun z ↦ by
    obtain ⟨hre_lo, hre_hi, him_le⟩ := hΦ_R z
    have hre_abs : |(Φ.1 z).re| ≤ M := abs_le.mpr ⟨hre_lo, hre_hi.trans hM_pos.le⟩
    calc ‖Φ.1 z‖
        = ‖((Φ.1 z).re : ℂ) + ((Φ.1 z).im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖((Φ.1 z).re : ℂ)‖ + ‖((Φ.1 z).im : ℂ) * I‖ := norm_add_le _ _
      _ = |(Φ.1 z).re| + |(Φ.1 z).im| := by
            rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * M := by linarith
  let δ : ℝ := min (1 / (2 * M)) (ε / (6 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδM_le_one : 2 * δ * M ≤ 1 := by
    have h1 : δ ≤ 1 / (2 * M) := min_le_left _ _
    have h2 : 2 * δ * M ≤ 2 * (1 / (2 * M)) * M := by nlinarith
    have h3 : 2 * (1 / (2 * M)) * M = 1 := by field_simp [hM_pos.ne']
    linarith
  have hδM_le_eps : δ * M ≤ ε / 6 := by
    have h1 : δ ≤ ε / (6 * M) := min_le_right _ _
    have h2 : δ * M ≤ (ε / (6 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
    have h3 : (ε / (6 * M)) * M = ε / 6 := by field_simp [hM_pos.ne']
    linarith
  obtain ⟨h, hh_off, hh_K, hh_re, hh_im⟩ :=
    exists_diskAlgebra_peak_of_hausdorffMeasure_zero hK_sub hK_comp hK_null hU_open hKU hδ_pos
  let g₀ : DiskAlgebra := h * Φ
  let g₁_map : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ exp (g₀.1 z), Complex.continuous_exp.comp g₀.1.continuous⟩
  have hg₁_mem : g₁_map ∈ DiskAlgebra := by
    rw [mem_diskAlgebra_iff]
    exact g₀.2.cexp.congr fun z hz ↦ by
      rw [diskZeroExtend_of_mem g₁_map (ball_subset_closedBall hz),
        diskZeroExtend_of_mem g₀.1 (ball_subset_closedBall hz)]
      rfl
  let g₁ : DiskAlgebra := ⟨g₁_map, hg₁_mem⟩
  let scale : ℝ := Real.exp (-(δ * M))
  have hscale_pos : 0 < scale := Real.exp_pos _
  have hscale_le1 : scale ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1_sub_scale : 1 - scale ≤ δ * M := by linarith [Real.add_one_le_exp (-(δ * M))]
  let g : DiskAlgebra := (scale : ℂ) • g₁
  refine ⟨g, ?_, fun z ↦ ?_, fun z hzU ↦ ?_⟩
  · refine (ContinuousMap.norm_le g.1 zero_le_one).mpr fun z ↦ ?_
    change ‖(scale : ℂ) * exp (h.1 z * Φ.1 z)‖ ≤ 1
    rw [norm_mul, Complex.norm_of_nonneg hscale_pos.le, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    rw [mul_re]
    obtain ⟨_, hre_hi, him_le⟩ := hΦ_R z
    have hprod_nonpos : (h.1 z).re * (Φ.1 z).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hh_re z) hre_hi
    have him_prod : -((h.1 z).im * (Φ.1 z).im) ≤ δ * M := by
      calc -((h.1 z).im * (Φ.1 z).im)
          ≤ |(h.1 z).im * (Φ.1 z).im| := neg_le_abs _
        _ = |(h.1 z).im| * |(Φ.1 z).im| := abs_mul _ _
        _ ≤ δ * M := mul_le_mul (hh_im z).le him_le (abs_nonneg _) hδ_pos.le
    linarith
  · let zb : closedBall (0 : ℂ) 1 := ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
    have hg₁_val : g₁.1 zb = φ' z := by
      change exp (h.1 zb * Φ.1 zb) = φ' z
      rw [hh_K zb z.2, one_mul, hΦ_K z, hφ₀_exp z]
    have hg_sub : ‖g.1 zb - φ' z‖ ≤ δ * M := by
      have heq : g.1 zb - φ' z = (((scale - 1 : ℝ) : ℂ)) * φ' z := by
        change (scale : ℂ) * g₁.1 zb - φ' z = _
        rw [hg₁_val]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have hle : (1 - scale) * ‖φ' z‖ ≤ 1 - scale := by
        simpa using mul_le_of_le_one_right (by linarith) (hφ'_ball z)
      linarith
    calc ‖g.1 zb - φ z‖
        ≤ ‖g.1 zb - φ' z‖ + ‖φ' z - φ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ * M + ε / 2 := add_lt_add_of_le_of_lt hg_sub (hφ'_approx z)
      _ < ε := by linarith
  · have hg₀_norm : ‖g₀.1 z‖ ≤ 2 * δ * M := by
      change ‖h.1 z * Φ.1 z‖ ≤ 2 * δ * M
      rw [norm_mul]
      calc ‖h.1 z‖ * ‖Φ.1 z‖
          ≤ δ * (2 * M) := mul_le_mul (hh_off z hzU).le (hΦ_norm z) (norm_nonneg _) hδ_pos.le
        _ = 2 * δ * M := by ring
    have hg₁_sub : ‖g₁.1 z - 1‖ ≤ 4 * δ * M := by
      change ‖exp (g₀.1 z) - 1‖ ≤ 4 * δ * M
      exact (Complex.norm_exp_sub_one_le (hg₀_norm.trans hδM_le_one)).trans (by linarith)
    have hsplit : g.1 z - 1 = (scale : ℂ) * (g₁.1 z - 1) + ((scale - 1 : ℝ) : ℂ) := by
      change (scale : ℂ) * g₁.1 z - 1 = _
      push_cast; ring
    rw [hsplit]
    calc ‖(scale : ℂ) * (g₁.1 z - 1) + ((scale - 1 : ℝ) : ℂ)‖
        ≤ ‖(scale : ℂ) * (g₁.1 z - 1)‖ + ‖((scale - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = scale * ‖g₁.1 z - 1‖ + (1 - scale) := by
            rw [norm_mul, Complex.norm_of_nonneg hscale_pos.le, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
      _ ≤ 1 * (4 * δ * M) + δ * M := by
            refine add_le_add ?_ h1_sub_scale
            exact mul_le_mul hscale_le1 hg₁_sub (norm_nonneg _) zero_le_one
      _ < ε := by linarith

/-- **Disc-algebra approximation matching $\varphi \in BC(K)$ on $K$ and a unimodular-on-$K$
function $f \in A(\mathbb{D})$ off an open neighborhood**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, $\varphi \in BC(K)$, open set
$U \supseteq K$, $f \in A(\mathbb{D})$ with $\|f\| \le 1$ and $\|f(z)\| = 1$ on $K$, and
$\varepsilon > 0$, there exists $g \in A(\mathbb{D})$ with $\|g\| \le 1$,
$\|g(z) - \varphi(z)\| < \varepsilon$ for all $z \in K$, and $\|g(z) - f(z)\| < \varepsilon$ for
all $z \in \overline{B(0, 1)} \setminus U$. -/
theorem exists_diskAlgebra_approx_of_norm_one_on {K U : Set ℂ} {φ : C(K, ℂ)} {f : DiskAlgebra}
    {ε : ℝ} (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hφ : φ ∈ unitBallContinuousOn K) (hU_open : IsOpen U) (hKU : K ⊆ U)
    (hf_norm : ‖f‖ ≤ 1)
    (hf_K : ∀ z : K, ‖f.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩‖ = 1)
    (hε : 0 < ε) :
    ∃ g : DiskAlgebra, ‖g‖ ≤ 1 ∧
      (∀ z : K, ‖g.1 ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩ - φ z‖ < ε) ∧
      ∀ z : closedBall (0 : ℂ) 1, z.1 ∉ U → ‖g.1 z - f.1 z‖ < ε := by
  let zb : K → closedBall (0 : ℂ) 1 := fun z ↦ ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
  have hf_ne : ∀ z : K, f.1 (zb z) ≠ 0 := fun z ↦
    norm_ne_zero_iff.mp ((hf_K z).symm ▸ one_ne_zero)
  let ψ : C(K, ℂ) :=
    ⟨fun z ↦ φ z / f.1 (zb z),
      φ.continuous.div (f.1.continuous.comp (continuous_subtype_val.subtype_mk _)) hf_ne⟩
  have hψ : ψ ∈ unitBallContinuousOn K := fun z ↦ by
    change ‖φ z / f.1 (zb z)‖ ≤ 1
    rw [norm_div, hf_K z, div_one]
    exact hφ z
  obtain ⟨g₀, hg₀_norm, hg₀_K, hg₀_off⟩ :=
    exists_diskAlgebra_approx_one_off_open hK_sub hK_comp hK_null hψ hU_open hKU hε
  refine ⟨f * g₀, ?_, fun z ↦ ?_, fun z hzU ↦ ?_⟩
  · refine (ContinuousMap.norm_le (f * g₀).1 zero_le_one).mpr fun z ↦ ?_
    change ‖f.1 z * g₀.1 z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_diskAlgebra_apply_le f z).trans hf_norm)).trans
      ((norm_diskAlgebra_apply_le g₀ z).trans hg₀_norm)
  · change ‖f.1 (zb z) * g₀.1 (zb z) - φ z‖ < ε
    have heq : f.1 (zb z) * g₀.1 (zb z) - φ z = f.1 (zb z) * (g₀.1 (zb z) - ψ z) := by
      change _ = f.1 (zb z) * (g₀.1 (zb z) - φ z / f.1 (zb z))
      rw [mul_sub, mul_div_cancel₀ _ (hf_ne z)]
    rw [heq, norm_mul, hf_K z, one_mul]
    exact hg₀_K z
  · change ‖f.1 z * g₀.1 z - f.1 z‖ < ε
    rw [show f.1 z * g₀.1 z - f.1 z = f.1 z * (g₀.1 z - 1) by ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_diskAlgebra_apply_le f z).trans hf_norm)).trans_lt (hg₀_off z hzU)

end DiskAlgebraApprox

/-! ### 2. Simultaneous radial-dilate and interior approximation by finite Blaschke products -/

section SimultaneousDiscApprox

/-- **Simultaneous approximation on radial dilates of $K$ and compact $L \subseteq B(0, 1)$ by
finite Blaschke products**: for every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff
measure $0$, compact subset $L \subseteq B(0, 1)$, $\varphi \in BC(K)$
(`Complex.unitBallContinuousOn K`), $f \in \mathcal{B}$ (`Complex.unitBallHInfty`), and
$\varepsilon > 0$, there exists $r_0 \in (0, 1)$ such that for every $r \in (r_0, 1)$ there is a
finite Blaschke product $B$ satisfying $\|B(r z) - \varphi(z)\| < \varepsilon$ for all $z \in K$
and $\|B(z) - f(z)\| < \varepsilon$ for all $z \in L$. -/
theorem exists_finiteBlaschke_simul_approx_disc {K L : Set ℂ} {φ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ : φ ∈ unitBallContinuousOn K) (hf : f ∈ unitBallHInfty) (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
      (∀ z : K, ‖B ((r : ℂ) * z.1) - φ z‖ < ε) ∧
      ∀ z : L, ‖B z.1 - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨B₀, hB₀, hB₀_L⟩ :=
    exists_finiteBlaschke_approx_on_compact_disc hL_sub hL_comp hf hε3
  have hKL : K ⊆ Lᶜ := fun z hzK hzL ↦
    (mem_ball_zero_iff.mp (hL_sub hzL)).ne (mem_sphere_zero_iff_norm.mp (hK_sub hzK))
  obtain ⟨g, hg_norm, hg_K, hg_off⟩ :=
    exists_diskAlgebra_approx_of_norm_one_on hK_sub hK_comp hK_null hφ
      hL_comp.isClosed.isOpen_compl hKL
      (norm_finiteBlaschkeToDiskAlgebra_eq_one B₀ hB₀).le
      (fun z ↦ hB₀.norm_eq_one_of_mem_sphere (hK_sub z.2)) hε3
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.1.continuous)
      (ε / 3) hε3
  let r₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨r₀, hr₀_mem, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀_mem.1.trans hr.1
  have hr_lt1 : r < 1 := hr.2
  have h1r_lt : 1 - r < δ := by
    have : 1 - δ / 2 < r := (le_max_right (1 / 2) (1 - δ / 2)).trans_lt hr.1
    linarith
  let rK : Set ℂ := (fun z : ℂ ↦ (r : ℂ) * z) '' K
  let E : Set ℂ := L ∪ rK
  have hrK_sub : rK ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le,
      mem_sphere_zero_iff_norm.mp (hK_sub hz), mul_one]
    exact hr_lt1
  have hE_sub : E ⊆ ball (0 : ℂ) 1 := union_subset hL_sub hrK_sub
  have hE_comp : IsCompact E := hL_comp.union (hK_comp.image (continuous_const.mul continuous_id))
  let g_ball : C(ball (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ g.1 ⟨z.1, ball_subset_closedBall z.2⟩,
      g.1.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hg_ball_mem : g_ball ∈ unitBallHInfty := by
    refine ⟨g.2.congr fun z hz ↦ ?_, fun z ↦ (norm_diskAlgebra_apply_le g _).trans hg_norm⟩
    rw [discExtendZero_of_mem g_ball hz, diskZeroExtend_of_mem g.1 (ball_subset_closedBall hz)]
    rfl
  obtain ⟨B, hB, hB_E⟩ :=
    exists_finiteBlaschke_approx_on_compact_disc hE_sub hE_comp hg_ball_mem hε3
  refine ⟨B, hB, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hrz_E : (r : ℂ) * z.1 ∈ E := Or.inr ⟨z.1, z.2, rfl⟩
    let rzb : closedBall (0 : ℂ) 1 := ⟨(r : ℂ) * z.1, ball_subset_closedBall (hE_sub hrz_E)⟩
    let zb : closedBall (0 : ℂ) 1 := ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
    have h1 : ‖B ((r : ℂ) * z.1) - g.1 rzb‖ < ε / 3 := hB_E ⟨(r : ℂ) * z.1, hrz_E⟩
    have hdist : dist rzb zb < δ := by
      change dist ((r : ℂ) * z.1) z.1 < δ
      rw [dist_eq_norm, show (r : ℂ) * z.1 - z.1 = (((r - 1 : ℝ) : ℂ)) * z.1 by push_cast; ring,
        norm_mul, mem_sphere_zero_iff_norm.mp (hK_sub z.2), mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt1)]
      linarith
    have h2 : ‖g.1 rzb - g.1 zb‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hδ hdist
    have h3 : ‖g.1 zb - φ z‖ < ε / 3 := hg_K z
    calc ‖B ((r : ℂ) * z.1) - φ z‖
        ≤ ‖B ((r : ℂ) * z.1) - g.1 rzb‖ + ‖g.1 rzb - φ z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖B ((r : ℂ) * z.1) - g.1 rzb‖ + (‖g.1 rzb - g.1 zb‖ + ‖g.1 zb - φ z‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring
  · have hz_E : z.1 ∈ E := Or.inl z.2
    let zb : closedBall (0 : ℂ) 1 := ⟨z.1, ball_subset_closedBall (hL_sub z.2)⟩
    have h1 : ‖B z.1 - g.1 zb‖ < ε / 3 := hB_E ⟨z.1, hz_E⟩
    have h2 : ‖g.1 zb - B₀ z.1‖ < ε / 3 := hg_off zb (not_not.mpr z.2)
    have h3 : ‖B₀ z.1 - f ⟨z.1, hL_sub z.2⟩‖ < ε / 3 := hB₀_L z
    calc ‖B z.1 - f ⟨z.1, hL_sub z.2⟩‖
        ≤ ‖B z.1 - g.1 zb‖ + ‖g.1 zb - f ⟨z.1, hL_sub z.2⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖B z.1 - g.1 zb‖ + (‖g.1 zb - B₀ z.1‖ + ‖B₀ z.1 - f ⟨z.1, hL_sub z.2⟩‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring

end SimultaneousDiscApprox

end Papers.arxiv_2511_06543
