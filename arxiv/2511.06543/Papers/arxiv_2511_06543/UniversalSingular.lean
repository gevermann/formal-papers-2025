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

public import Papers.arxiv_2511_06543.SingularInnerBase
public import Papers.arxiv_2511_06543.UniversalBlaschke

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.Lemmas

/-!
# Simultaneous Singular Inner Approximation and Universal Radial Singular Inner Functions

This module completes the simultaneous approximation theory for singular inner functions on
arclength-zero compact subsets $K \subseteq S^1$ and compact subsets $L \subseteq B(0, 1)$, and
establishes both the Baire-generic abundance of universal radial functions in the zero-free unit
ball $\mathcal{S}$ (`zeroFreeUnitBallHInfty`) and the constructive existence of singular inner
functions belonging to $\mathcal{U}_K(\rho)$ and $\mathcal{U}_K$ for Konstantinos Maronikolakis,
*Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*
(`Blaschke.tex`).

## Main declarations

- **Simultaneous radial and interior singular inner approximation**:
  - `Papers.arxiv_2511_06543.exists_singularInner_ext_simul_approx_disc`: strengthened radial
    simultaneous approximation by a singular inner function extending continuously and unimodularly
    to $K$.
  - `Papers.arxiv_2511_06543.exists_singularInner_simul_approx_disc`: radial simultaneous
    approximation on $r K$ and compact $L \subseteq B(0, 1)$ by singular inner functions.
  - `Papers.arxiv_2511_06543.exists_singularInner_simul_approx`: combined simultaneous
    approximation on $K$ (part (a)) and on radial dilates $r K$ (part (b)) together with compact
    $L \subseteq B(0, 1)$ by singular inner functions.
- **Genericity of universal radial functions in $\mathcal{S}$**:
  - `Papers.arxiv_2511_06543.isGDelta_dense_universalRadialSeqClass_zeroFree`:
    $\mathcal{U}_K(\rho) \cap \mathcal{S}$ is a dense $G_\delta$ subset of $\mathcal{S}$ for every
    radial sequence $\rho$ in $(0, 1)$ tending to $1$.
  - `Papers.arxiv_2511_06543.isGDelta_dense_universalRadialClass_zeroFree`:
    $\mathcal{U}_K \cap \mathcal{S}$ is a dense $G_\delta$ subset of $\mathcal{S}$.
- **Existence of universal radial singular inner functions and combined universal theorems**:
  - `Papers.arxiv_2511_06543.exists_singularInner_mem_universalRadialSeqClass`: existence of a
    singular inner function in $\mathcal{U}_K(\rho)$ for every radial sequence $\rho$ in $(0, 1)$
    tending to $1$.
  - `Papers.arxiv_2511_06543.exists_singularInner_mem_universalRadialClass`: existence of a
    singular inner function in $\mathcal{U}_K$.
  - `Papers.arxiv_2511_06543.universalRadialClass_main`: combined four-part universal radial
    approximation theorem for $\mathcal{U}_K$.
  - `Papers.arxiv_2511_06543.universalRadialSeqClass_main`: combined four-part
    prescribed-sequence universal radial approximation theorem for $\mathcal{U}_K(\rho)$.
  - `Papers.arxiv_2511_06543.intended_domain_joint_nonvacuity`: joint intended-domain
    non-vacuity witness on the infinite compact set
    $K = \{1\} \cup \{\exp(i / (n + 1)) : n \in \mathbb{N}\} \subseteq S^1$ ($\mu_H^1(K) = 0$)
    and $L = \overline{B(0, 1 / 2)} \subseteq B(0, 1)$ with non-constant boundary and interior
    functions.

## Source correspondence

- `Blaschke.tex`:
  - `\label{sim_approx_sing}` (`lines 353–370`):
    `exists_singularInner_ext_simul_approx_disc`,
    `exists_singularInner_simul_approx_disc`,
    `exists_singularInner_simul_approx`.
  - `\label{univ_main}` (`lines 397–464`, `468–474`):
    `isGDelta_dense_universalRadialSeqClass_zeroFree`,
    `isGDelta_dense_universalRadialClass_zeroFree`,
    `exists_singularInner_mem_universalRadialSeqClass`,
    `exists_singularInner_mem_universalRadialClass`,
    `universalRadialClass_main`,
    `universalRadialSeqClass_main`.

## Formalization Notes

- **Errata #2 (`\label{sim_approx_sing}`, `Blaschke.tex` lines 350–360)**: As documented in
  `Papers.arxiv_2511_06543.SingularInnerBase`, the paper omits the unimodular phase factor
  $u \in \mathbb{T}$ in its definition of singular inner functions on line 351; using the standard
  phased definition `IsSingularInnerOnDisc` restores both parts of the simultaneous approximation
  theorem and the universal singular inner constructions below.
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

/-! ### 1. Simultaneous radial and interior approximation by singular inner functions -/

section SingularInnerDiscApprox

private lemma re_cayley_eq_zero_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ((w + 1) / (w - 1)).re = 0 := by
  rw [Complex.div_re, ← add_div, div_eq_zero_iff]
  refine Or.inl ?_
  have hsq : w.re * w.re + w.im * w.im = 1 := by
    have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    simpa [Complex.normSq_apply] using h1
  simp only [add_re, one_re, sub_re, add_im, one_im, add_zero, sub_im, sub_zero]
  linarith

private lemma norm_exp_cayley_eq_one_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ‖exp ((w + 1) / (w - 1))‖ = 1 := by
  rw [Complex.norm_exp, re_cayley_eq_zero_of_norm_eq_one hw, Real.exp_zero]

/-- **Simultaneous radial and interior approximation by singular inner functions extending
continuously and unimodularly to $K$**: for every compact subset $K \subseteq S^1$ of
one-dimensional Hausdorff measure $0$, compact subset $L \subseteq B(0, 1)$,
$\varphi \in BC(K)$ (`Complex.unitBallContinuousOn K`), zero-free
$f \in \mathcal{S}$ (`Complex.zeroFreeUnitBallHInfty`), and $\varepsilon > 0$, there exists
$r_0 \in (0, 1)$ such that for every $r \in (r_0, 1)$ there is a singular inner function $S$ on
$B(0, 1)$ admitting a continuous extension $S_{\mathrm{ext}}$ to $B(0, 1) \cup K$ with
$\|S_{\mathrm{ext}}(z)\| = 1$ on $K$, $\|S(r z) - \varphi(z)\| < \varepsilon$ for all $z \in K$,
and $\|S(z) - f(z)\| < \varepsilon$ for all $z \in L$. -/
theorem exists_singularInner_ext_simul_approx_disc {K L : Set ℂ} {φ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ : φ ∈ unitBallContinuousOn K) (hf : f ∈ zeroFreeUnitBallHInfty) (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1,
      ∃ (S : C(ball (0 : ℂ) 1, ℂ)) (S_ext : ℂ → ℂ),
        IsSingularInnerOnDisc S ∧
        ContinuousOn S_ext (ball (0 : ℂ) 1 ∪ K) ∧
        (∀ z : ball (0 : ℂ) 1, S_ext z.1 = S z) ∧
        (∀ z : K, ‖S_ext z.1‖ = 1) ∧
        (∀ z : K, ‖discExtendZero S ((r : ℂ) * z.1) - φ z‖ < ε) ∧
        ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨φ', hφ'_mem, hφ'_ne, hφ'_approx⟩ :=
    exists_nonvanishing_approx_unitBallContinuousOn hK_sub hK_comp hK_null hφ hε2
  obtain ⟨φ₀, f₀, δ, hφ₀_mem, _, hf₀_mem, hδ_pos, hK_δ, hL_δ⟩ :=
    exists_cayley_approx_targets_of_zeroFree hK_sub hK_comp hK_null hL_sub hL_comp hφ'_mem hφ'_ne
      hf hε2
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨B₀, hB₀, hB₀_L⟩ :=
    exists_finiteBlaschke_approx_on_compact_disc hL_sub hL_comp hf₀_mem hδ3
  have hKL : K ⊆ Lᶜ := fun z hzK hzL ↦
    (mem_ball_zero_iff.mp (hL_sub hzL)).ne (mem_sphere_zero_iff_norm.mp (hK_sub hzK))
  obtain ⟨g, hg_norm, hg_K, hg_off⟩ :=
    exists_diskAlgebra_approx_of_norm_one_on hK_sub hK_comp hK_null hφ₀_mem
      hL_comp.isClosed.isOpen_compl hKL
      (norm_finiteBlaschkeToDiskAlgebra_eq_one B₀ hB₀).le
      (fun z ↦ hB₀.norm_eq_one_of_mem_sphere (hK_sub z.2)) hδ3
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.1.continuous)
      (δ / 3) hδ3
  let r₀ : ℝ := max (1 / 2) (1 - δ₁ / 2)
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨r₀, hr₀_mem, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀_mem.1.trans hr.1
  have hr_lt1 : r < 1 := hr.2
  have h1r_lt : 1 - r < δ₁ := by
    have : 1 - δ₁ / 2 < r := (le_max_right (1 / 2) (1 - δ₁ / 2)).trans_lt hr.1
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
  let η : ℝ := min (δ / 3) (1 / 2)
  have hη_pos : 0 < η := lt_min hδ3 (by norm_num)
  obtain ⟨B, hB, hB_K, hB_E⟩ :=
    exists_finiteBlaschke_simul_approx_circle hK_sub hK_comp hK_null hE_sub hE_comp
      (φ := ContinuousMap.const K (-1 : ℂ)) (fun _ ↦ by simp) hg_ball_mem hη_pos
  have hB_K_ne1 : ∀ z : K, B z.1 ≠ 1 := fun z h1 ↦ by
    have hlt : ‖B z.1 - (-1 : ℂ)‖ < 1 / 2 := (hB_K z).trans_le (min_le_right _ _)
    rw [h1, show (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) by ring] at hlt
    norm_num at hlt
  have hB_rK : ∀ z : K, ‖B ((r : ℂ) * z.1) - φ₀ z‖ < δ := fun z ↦ by
    have hrz_E : (r : ℂ) * z.1 ∈ E := Or.inr ⟨z.1, z.2, rfl⟩
    let rzb : closedBall (0 : ℂ) 1 := ⟨(r : ℂ) * z.1, ball_subset_closedBall (hE_sub hrz_E)⟩
    let zb : closedBall (0 : ℂ) 1 := ⟨z.1, sphere_subset_closedBall (hK_sub z.2)⟩
    have h1 : ‖B ((r : ℂ) * z.1) - g.1 rzb‖ < δ / 3 :=
      (hB_E ⟨(r : ℂ) * z.1, hrz_E⟩).trans_le (min_le_left _ _)
    have hdist : dist rzb zb < δ₁ := by
      change dist ((r : ℂ) * z.1) z.1 < δ₁
      rw [dist_eq_norm, show (r : ℂ) * z.1 - z.1 = (((r - 1 : ℝ) : ℂ)) * z.1 by push_cast; ring,
        norm_mul, mem_sphere_zero_iff_norm.mp (hK_sub z.2), mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt1)]
      linarith
    have h2 : ‖g.1 rzb - g.1 zb‖ < δ / 3 := by simpa only [dist_eq_norm] using hδ₁ hdist
    have h3 : ‖g.1 zb - φ₀ z‖ < δ / 3 := hg_K z
    calc ‖B ((r : ℂ) * z.1) - φ₀ z‖
        ≤ ‖B ((r : ℂ) * z.1) - g.1 rzb‖ + ‖g.1 rzb - φ₀ z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖B ((r : ℂ) * z.1) - g.1 rzb‖ + (‖g.1 rzb - g.1 zb‖ + ‖g.1 zb - φ₀ z‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ < δ / 3 + (δ / 3 + δ / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = δ := by ring
  have hB_L : ∀ z : L, ‖B z.1 - f₀ ⟨z.1, hL_sub z.2⟩‖ < δ := fun z ↦ by
    have hz_E : z.1 ∈ E := Or.inl z.2
    let zb : closedBall (0 : ℂ) 1 := ⟨z.1, ball_subset_closedBall (hL_sub z.2)⟩
    have h1 : ‖B z.1 - g.1 zb‖ < δ / 3 := (hB_E ⟨z.1, hz_E⟩).trans_le (min_le_left _ _)
    have h2 : ‖g.1 zb - B₀ z.1‖ < δ / 3 := hg_off zb (not_not.mpr z.2)
    have h3 : ‖B₀ z.1 - f₀ ⟨z.1, hL_sub z.2⟩‖ < δ / 3 := hB₀_L z
    calc ‖B z.1 - f₀ ⟨z.1, hL_sub z.2⟩‖
        ≤ ‖B z.1 - g.1 zb‖ + ‖g.1 zb - f₀ ⟨z.1, hL_sub z.2⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖B z.1 - g.1 zb‖ + (‖g.1 zb - B₀ z.1‖ + ‖B₀ z.1 - f₀ ⟨z.1, hL_sub z.2⟩‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ < δ / 3 + (δ / 3 + δ / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = δ := by ring
  let S : C(ball (0 : ℂ) 1, ℂ) := expCayleyFiniteBlaschke B hB
  let S_ext : ℂ → ℂ := fun z ↦ exp ((B z + 1) / (B z - 1))
  have hB_cont_union : ContinuousOn B (ball (0 : ℂ) 1 ∪ K) :=
    hB.continuousOn_closedBall.mono
      (union_subset ball_subset_closedBall (hK_sub.trans sphere_subset_closedBall))
  have hB_ne1_union : ∀ z ∈ ball (0 : ℂ) 1 ∪ K, B z - 1 ≠ 0 := by
    rintro z (hz_ball | hz_K)
    · intro h0
      have hlt := hB.norm_lt_one_of_mem_ball hz_ball
      rw [sub_eq_zero.mp h0, norm_one] at hlt
      exact lt_irrefl _ hlt
    · exact sub_ne_zero.mpr (hB_K_ne1 ⟨z, hz_K⟩)
  refine ⟨S, S_ext, isSingularInnerOnDisc_exp_cayley_finiteBlaschke hB,
    ((hB_cont_union.add continuousOn_const).div (hB_cont_union.sub continuousOn_const)
      hB_ne1_union).cexp,
    fun _ ↦ rfl,
    fun z ↦ norm_exp_cayley_eq_one_of_norm_eq_one (hB.norm_eq_one_of_mem_sphere (hK_sub z.2)),
    fun z ↦ ?_, fun z ↦ ?_⟩
  · have hrz_ball : (r : ℂ) * z.1 ∈ ball (0 : ℂ) 1 := hrK_sub ⟨z.1, z.2, rfl⟩
    rw [discExtendZero_of_mem S hrz_ball]
    have hB_cb : B ((r : ℂ) * z.1) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (hB.norm_lt_one_of_mem_ball hrz_ball).le
    have h1 : ‖S ⟨(r : ℂ) * z.1, hrz_ball⟩ - φ' z‖ < ε / 2 :=
      (hK_δ z (B ((r : ℂ) * z.1)) hB_cb (hB_rK z)).2
    calc ‖S ⟨(r : ℂ) * z.1, hrz_ball⟩ - φ z‖
        ≤ ‖S ⟨(r : ℂ) * z.1, hrz_ball⟩ - φ' z‖ + ‖φ' z - φ z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hφ'_approx z)
      _ = ε := add_halves ε
  · have hB_cb : B z.1 ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (hB.norm_lt_one_of_mem_ball (hL_sub z.2)).le
    exact ((hL_δ z (B z.1) hB_cb (hB_L z)).2).trans (half_lt_self hε)

/-- **Simultaneous radial and interior approximation by singular inner functions**: for every
compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, compact subset
$L \subseteq B(0, 1)$, $\varphi \in BC(K)$ (`Complex.unitBallContinuousOn K`), zero-free
$f \in \mathcal{S}$ (`Complex.zeroFreeUnitBallHInfty`), and $\varepsilon > 0$, there exists
$r_0 \in (0, 1)$ such that for every $r \in (r_0, 1)$ there is a singular inner function $S$ on
$B(0, 1)$ satisfying $\|S(r z) - \varphi(z)\| < \varepsilon$ for all $z \in K$ and
$\|S(z) - f(z)\| < \varepsilon$ for all $z \in L$. -/
theorem exists_singularInner_simul_approx_disc {K L : Set ℂ} {φ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ : φ ∈ unitBallContinuousOn K) (hf : f ∈ zeroFreeUnitBallHInfty) (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1,
      ∃ S : C(ball (0 : ℂ) 1, ℂ),
        IsSingularInnerOnDisc S ∧
        (∀ z : K, ‖discExtendZero S ((r : ℂ) * z.1) - φ z‖ < ε) ∧
        ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  obtain ⟨r₀, hr₀, hr⟩ := exists_singularInner_ext_simul_approx_disc hK_sub hK_comp hK_null
    hL_sub hL_comp hφ hf hε
  refine ⟨r₀, hr₀, fun r hrm ↦ ?_⟩
  obtain ⟨S, _, hS, _, _, _, hK_approx, hL_approx⟩ := hr r hrm
  exact ⟨S, hS, hK_approx, hL_approx⟩

/-- **Combined simultaneous approximation by singular inner functions**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, compact subset $L \subseteq B(0, 1)$,
unimodular $\varphi_1 \in C(K, \mathbb{C})$, $\varphi_2 \in BC(K)$, zero-free
$f \in \mathcal{S}$ (`Complex.zeroFreeUnitBallHInfty`), and $\varepsilon > 0$:
(a) there exists a singular inner function $S$ extending continuously to $B(0, 1) \cup K$ within
$\varepsilon$ of $\varphi_1$ on $K$ and of $f$ on $L$; and
(b) there exists $r_0 \in (0, 1)$ such that for every $r \in (r_0, 1)$ there is a singular inner
function $S$ within $\varepsilon$ of $\varphi_2$ along $r K$ and of $f$ on $L$. -/
theorem exists_singularInner_simul_approx {K L : Set ℂ} {φ₁ φ₂ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ₁ : ∀ z : K, ‖φ₁ z‖ = 1) (hφ₂ : φ₂ ∈ unitBallContinuousOn K)
    (hf : f ∈ zeroFreeUnitBallHInfty) (hε : 0 < ε) :
    (∃ (S : C(ball (0 : ℂ) 1, ℂ)) (S_ext : ℂ → ℂ),
      IsSingularInnerOnDisc S ∧
      ContinuousOn S_ext (ball (0 : ℂ) 1 ∪ K) ∧
      (∀ z : ball (0 : ℂ) 1, S_ext z.1 = S z) ∧
      (∀ z : K, ‖S_ext z.1 - φ₁ z‖ < ε) ∧
      ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε) ∧
    (∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1,
      ∃ S : C(ball (0 : ℂ) 1, ℂ),
        IsSingularInnerOnDisc S ∧
        (∀ z : K, ‖discExtendZero S ((r : ℂ) * z.1) - φ₂ z‖ < ε) ∧
        ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε) :=
  ⟨exists_singularInner_simul_approx_circle hK_sub hK_comp hK_null hL_sub hL_comp hφ₁ hf hε,
    exists_singularInner_simul_approx_disc hK_sub hK_comp hK_null hL_sub hL_comp hφ₂ hf hε⟩

end SingularInnerDiscApprox

/-! ### 2. Baire-generic universal radial approximation in $\mathcal{S}$ -/

section BaireZeroFreeUniversal

private lemma radius_seq_mem (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) :=
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_radius_seq : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma closedBall_radius_seq_subset_ball (n : ℕ) :
    closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff]
  exact hz.trans_lt (radius_seq_mem n).2

private lemma mul_mem_ball_of_mem_Ioo_sphere {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
    mem_sphere_zero_iff_norm.mp hz, mul_one]
  exact hr.2

private lemma isOpen_radialApproxSet_zeroFree {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (ψ : C(K, ℂ)) {r ε : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    IsOpen {f : ↥zeroFreeUnitBallHInfty |
      ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - ψ z‖ < ε} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let dil : C(K, ball (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨(r : ℂ) * z.1, mul_mem_ball_of_mem_Ioo_sphere hr (hK_sub z.2)⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let ev : ↥zeroFreeUnitBallHInfty → C(K, ℂ) := fun f ↦ f.1.comp dil
  have hev_cont : Continuous ev :=
    (ContinuousMap.continuous_precomp dil).comp continuous_subtype_val
  have heq : {f : ↥zeroFreeUnitBallHInfty |
      ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - ψ z‖ < ε} =
      ev ⁻¹' Metric.ball ψ ε := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_eq_norm,
      ContinuousMap.norm_lt_iff _ hε, ContinuousMap.coe_sub, Pi.sub_apply, ev,
      ContinuousMap.comp_apply]
    refine forall_congr' fun z ↦ ?_
    rw [discExtendZero_of_mem f.1 (mul_mem_ball_of_mem_Ioo_sphere hr (hK_sub z.2))]
    rfl
  exact heq ▸ isOpen_ball.preimage hev_cont

private lemma tendsto_zeroFree_of_closedBall_approx {F : ℕ → ↥zeroFreeUnitBallHInfty}
    {f : ↥zeroFreeUnitBallHInfty}
    (happrox : ∀ p : ℕ, ∀ z : closedBall (0 : ℂ) (1 - 1 / ((p : ℝ) + 2)),
      ‖(F p).1 ⟨z.1, closedBall_radius_seq_subset_ball p z.2⟩ -
        f.1 ⟨z.1, closedBall_radius_seq_subset_ball p z.2⟩‖ < 1 / ((p : ℝ) + 1)) :
    Tendsto F atTop (𝓝 f) := by
  rw [tendsto_subtype_rng, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro C hC_comp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR_lt1, hC_sub⟩ : ∃ R < (1 : ℝ), ∀ z ∈ C, ‖z.1‖ ≤ R := by
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · exact ⟨0, zero_lt_one, fun _ h ↦ False.elim h⟩
    · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
        hC_comp.exists_isMaxOn hC_ne (continuous_norm.comp continuous_subtype_val).continuousOn
      exact ⟨‖z₀.1‖, mem_ball_zero_iff.mp z₀.2, fun z hz ↦ hz₀_max hz⟩
  have h1 : ∀ᶠ p : ℕ in atTop, R < 1 - 1 / ((p : ℝ) + 2) :=
    tendsto_radius_seq.eventually (Ioi_mem_nhds hR_lt1)
  have h2 : ∀ᶠ p : ℕ in atTop, 1 / ((p : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)
  filter_upwards [h1, h2] with p hpR hpε z hzC
  have hz_cb : z.1 ∈ closedBall (0 : ℂ) (1 - 1 / ((p : ℝ) + 2)) :=
    mem_closedBall_zero_iff.mpr ((hC_sub z hzC).trans hpR.le)
  rw [dist_comm, dist_eq_norm]
  exact (happrox p ⟨z.1, hz_cb⟩).trans hpε

private lemma exists_dense_seq_unitBallContinuousOn {K : Set ℂ} (hK_comp : IsCompact K) :
    ∃ ψ : ℕ → ↥(unitBallContinuousOn K),
      ∀ φ ∈ unitBallContinuousOn K, ∀ {ε : ℝ}, 0 < ε →
        ∃ m : ℕ, ∀ z : K, ‖(ψ m).1 z - φ z‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : SeparableSpace ↥(unitBallContinuousOn K) := separableSpace_unitBallContinuousOn hK_comp
  have : Nonempty ↥(unitBallContinuousOn K) :=
    ⟨⟨ContinuousMap.const K (0 : ℂ), fun _ ↦ by simp⟩⟩
  obtain ⟨ψ, hψ_dense⟩ := TopologicalSpace.exists_dense_seq ↥(unitBallContinuousOn K)
  refine ⟨ψ, fun φ hφ {ε} hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hψ_dense ⟨φ, hφ⟩ ε hε
  have hlt : ‖(ψ m).1 - φ‖ < ε := by
    simpa only [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hm
  exact ⟨m, fun z ↦ (ContinuousMap.norm_coe_le_norm ((ψ m).1 - φ) z).trans_lt hlt⟩

/-- **Genericity of prescribed-sequence universal radial functions in $\mathcal{S}$**: for every
compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$ and every sequence
$\rho : \mathbb{N} \to (0, 1)$ converging to $1$, the set
$\mathcal{U}_K(\rho) \cap \mathcal{S}$ is a dense $G_\delta$ subset of $\mathcal{S}$
(`Complex.zeroFreeUnitBallHInfty`) under the topology of locally uniform convergence on
$B(0, 1)$. -/
theorem isGDelta_dense_universalRadialSeqClass_zeroFree {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1)) :
    IsGδ {f : ↥zeroFreeUnitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} ∧
      Dense {f : ↥zeroFreeUnitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} := by
  obtain ⟨ψ, hψ_approx⟩ := exists_dense_seq_unitBallContinuousOn hK_comp
  let W : ℕ × ℕ × ℕ → Set ↥zeroFreeUnitBallHInfty := fun idx ↦
    ⋃ (j : ℕ) (_ : idx.2.2 ≤ j),
      {f : ↥zeroFreeUnitBallHInfty |
        ∀ z : K, ‖discExtendZero f.1 ((ρ j : ℂ) * z.1) - (ψ idx.1).1 z‖ <
          1 / ((idx.2.1 : ℝ) + 1)}
  have hW_open : ∀ idx, IsOpen (W idx) := fun ⟨m, n, k⟩ ↦
    isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
      isOpen_radialApproxSet_zeroFree hK_sub hK_comp (ψ m).1 (hρ_mem j) (by positivity)
  have hW_dense : ∀ idx, Dense (W idx) := by
    rintro ⟨m, n, k⟩
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro f
    rw [mem_closure_iff_seq_limit]
    have hex : ∀ p : ℕ, ∃ g : ↥zeroFreeUnitBallHInfty, g ∈ W (m, n, k) ∧
        ∀ z : closedBall (0 : ℂ) (1 - 1 / ((p : ℝ) + 2)),
          ‖g.1 ⟨z.1, closedBall_radius_seq_subset_ball p z.2⟩ -
            f.1 ⟨z.1, closedBall_radius_seq_subset_ball p z.2⟩‖ < 1 / ((p : ℝ) + 1) := by
      intro p
      let εp : ℝ := min (1 / ((n : ℝ) + 1)) (1 / ((p : ℝ) + 1))
      have hεp : 0 < εp := lt_min (by positivity) (by positivity)
      obtain ⟨r₀, hr₀, hr_all⟩ := exists_singularInner_simul_approx_disc hK_sub hK_comp hK_null
        (closedBall_radius_seq_subset_ball p) (isCompact_closedBall _ _)
        (ψ m).2 f.2 hεp
      have hev : ∀ᶠ j : ℕ in atTop, r₀ < ρ j := hρ_lim.eventually (Ioi_mem_nhds hr₀.2)
      obtain ⟨j, hj_gt, hj_ge⟩ := (hev.and (eventually_ge_atTop k)).exists
      obtain ⟨S, hS, hS_K, hS_L⟩ := hr_all (ρ j) ⟨hj_gt, (hρ_mem j).2⟩
      let g : ↥zeroFreeUnitBallHInfty := ⟨S, hS.mem_zeroFreeUnitBallHInfty⟩
      refine ⟨g, ?_, fun z ↦ (hS_L z).trans_le (min_le_right _ _)⟩
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj_ge, fun z ↦
        (hS_K z).trans_le (min_le_left _ _)⟩⟩
    choose F hF_mem hF_approx using hex
    exact ⟨F, hF_mem, tendsto_zeroFree_of_closedBall_approx hF_approx⟩
  have heq : {f : ↥zeroFreeUnitBallHInfty |
      (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} = ⋂ idx, W idx := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_universalRadialSeqClass_iff_forall_eps, mem_iInter, W,
      mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, huniv⟩ ⟨m, n, k⟩
      obtain ⟨lam, hlam, hlim⟩ := huniv (ψ m).1 (ψ m).2
      obtain ⟨N, hN⟩ :=
        (hlim (1 / ((n : ℝ) + 1)) (by positivity)).exists_forall_of_atTop
      exact ⟨lam (max N k), (le_max_right N k).trans (hlam.id_le _), hN _ (le_max_left N k)⟩
    · intro hall
      refine ⟨f.2.1, fun φ hφ ↦ ?_⟩
      choose m hm using fun i : ℕ ↦
        hψ_approx φ hφ (ε := 1 / (2 * ((i : ℝ) + 1))) (by positivity)
      have hstep : ∀ (i k : ℕ), ∃ j ≥ k, ∀ z : K,
          ‖discExtendZero f.1 ((ρ j : ℂ) * z.1) - (ψ (m i)).1 z‖ <
            1 / (2 * ((i : ℝ) + 1)) := fun i k ↦ by
        obtain ⟨j, hj_ge, hj⟩ := hall (m i, 2 * i + 1, k)
        refine ⟨j, hj_ge, fun z ↦ (hj z).trans_eq ?_⟩
        push_cast; ring
      let lam : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun i prev ↦ (hstep (i + 1) (prev + 1)).choose
      have hlam_strict : StrictMono lam := strictMono_nat_of_lt_succ fun i ↦
        Nat.lt_of_succ_le (hstep (i + 1) (lam i + 1)).choose_spec.1
      have hlam_bound : ∀ i : ℕ, ∀ z : K,
          ‖discExtendZero f.1 ((ρ (lam i) : ℂ) * z.1) - (ψ (m i)).1 z‖ <
            1 / (2 * ((i : ℝ) + 1)) := fun i ↦ by
        cases i with
        | zero => exact (hstep 0 0).choose_spec.2
        | succ i => exact (hstep (i + 1) (lam i + 1)).choose_spec.2
      refine ⟨lam, hlam_strict, fun ε hε ↦ ?_⟩
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)]
        with i hi z
      calc ‖discExtendZero f.1 ((ρ (lam i) : ℂ) * z.1) - φ z‖
          ≤ ‖discExtendZero f.1 ((ρ (lam i) : ℂ) * z.1) - (ψ (m i)).1 z‖ +
              ‖(ψ (m i)).1 z - φ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / (2 * ((i : ℝ) + 1)) + 1 / (2 * ((i : ℝ) + 1)) :=
            add_lt_add (hlam_bound i z) (hm i z)
        _ = 1 / ((i : ℝ) + 1) := by field_simp; ring
        _ < ε := hi
  rw [heq]
  exact ⟨IsGδ.iInter_of_isOpen hW_open, dense_iInter_of_isOpen hW_open hW_dense⟩

/-- **Genericity of universal radial functions in $\mathcal{S}$**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, the set
$\mathcal{U}_K \cap \mathcal{S}$ is a dense $G_\delta$ subset of $\mathcal{S}$
(`Complex.zeroFreeUnitBallHInfty`) under the topology of locally uniform convergence on
$B(0, 1)$. -/
theorem isGDelta_dense_universalRadialClass_zeroFree {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) :
    IsGδ {f : ↥zeroFreeUnitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} ∧
      Dense {f : ↥zeroFreeUnitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} := by
  obtain ⟨ψ, hψ_approx⟩ := exists_dense_seq_unitBallContinuousOn hK_comp
  let W : ℕ × ℕ × ℕ → Set ↥zeroFreeUnitBallHInfty := fun idx ↦
    ⋃ (r : ℝ) (_ : r ∈ Ioo (1 - 1 / ((idx.2.2 : ℝ) + 2)) 1),
      {f : ↥zeroFreeUnitBallHInfty |
        ∀ z : K, ‖discExtendZero f.1 ((r : ℂ) * z.1) - (ψ idx.1).1 z‖ <
          1 / ((idx.2.1 : ℝ) + 1)}
  have hW_open : ∀ idx, IsOpen (W idx) := fun ⟨m, n, k⟩ ↦
    isOpen_iUnion fun r ↦ isOpen_iUnion fun hr ↦
      isOpen_radialApproxSet_zeroFree hK_sub hK_comp (ψ m).1
        ⟨(radius_seq_mem k).1.trans hr.1, hr.2⟩ (by positivity)
  have heq : {f : ↥zeroFreeUnitBallHInfty |
      (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} = ⋂ idx, W idx := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_universalRadialClass_iff_forall_eps, mem_iInter, W,
      mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, huniv⟩ ⟨m, n, k⟩
      obtain ⟨r, hr_mem, hr_lim, hlim⟩ := huniv (ψ m).1 (ψ m).2
      have hev1 : ∀ᶠ i : ℕ in atTop, 1 - 1 / ((k : ℝ) + 2) < r i :=
        hr_lim.eventually (Ioi_mem_nhds (radius_seq_mem k).2)
      have hev2 := hlim (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
      exact ⟨r i, ⟨hi1, (hr_mem i).2⟩, hi2⟩
    · intro hall
      refine ⟨f.2.1, fun φ hφ ↦ ?_⟩
      choose m hm using fun i : ℕ ↦
        hψ_approx φ hφ (ε := 1 / (2 * ((i : ℝ) + 1))) (by positivity)
      have hex_r : ∀ i : ℕ, ∃ r ∈ Ioo (1 - 1 / ((i : ℝ) + 2)) 1, ∀ z : K,
          ‖discExtendZero f.1 ((r : ℂ) * z.1) - (ψ (m i)).1 z‖ <
            1 / (2 * ((i : ℝ) + 1)) := fun i ↦ by
        obtain ⟨r, hr, hbd⟩ := hall (m i, 2 * i + 1, i)
        refine ⟨r, hr, fun z ↦ (hbd z).trans_eq ?_⟩
        push_cast; ring
      choose r hr_mem hr_bd using hex_r
      refine ⟨r, fun i ↦ ⟨(radius_seq_mem i).1.trans (hr_mem i).1, (hr_mem i).2⟩,
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_radius_seq tendsto_const_nhds
          (fun i ↦ (hr_mem i).1.le) (fun i ↦ (hr_mem i).2.le),
        fun ε hε ↦ ?_⟩
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)]
        with i hi z
      calc ‖discExtendZero f.1 ((r i : ℂ) * z.1) - φ z‖
          ≤ ‖discExtendZero f.1 ((r i : ℂ) * z.1) - (ψ (m i)).1 z‖ +
              ‖(ψ (m i)).1 z - φ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / (2 * ((i : ℝ) + 1)) + 1 / (2 * ((i : ℝ) + 1)) := add_lt_add (hr_bd i z) (hm i z)
        _ = 1 / ((i : ℝ) + 1) := by field_simp; ring
        _ < ε := hi
  refine ⟨heq ▸ IsGδ.iInter_of_isOpen hW_open, ?_⟩
  have hdense_seq := (isGDelta_dense_universalRadialSeqClass_zeroFree hK_sub hK_comp hK_null
    radius_seq_mem tendsto_radius_seq).2
  exact hdense_seq.mono fun f hf ↦
    universalRadialSeqClass_subset_universalRadialClass radius_seq_mem tendsto_radius_seq hf

end BaireZeroFreeUniversal

/-! ### 3. Constructive existence of universal radial singular inner functions -/

section UniversalSingularInner

private lemma const_one_isSingularInnerOnDisc :
    IsSingularInnerOnDisc (ContinuousMap.const (ball (0 : ℂ) 1) (1 : ℂ)) := by
  refine isSingularInnerOnDisc_iff.mpr
    ⟨1, 0, inferInstance, Measure.MutuallySingular.zero_left, fun z ↦ ?_⟩
  simp [singularInnerFunc_def, Measure.herglotzTransform_def]

private lemma norm_prod_le_one_of_le_one {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) : ‖∏ i ∈ s, a i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha x (Finset.mem_insert_self x s))).trans
      (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))

private lemma norm_prod_sub_one_le_sum_of_norm_le_one {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) : ‖(∏ i ∈ s, a i) - 1‖ ≤ ∑ i ∈ s, ‖a i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hprod_le : ‖∏ i ∈ s, a i‖ ≤ 1 :=
      norm_prod_le_one_of_le_one s a fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hid : a x * (∏ i ∈ s, a i) - 1 =
        (a x - 1) * (∏ i ∈ s, a i) + ((∏ i ∈ s, a i) - 1) := by ring
    calc ‖a x * (∏ i ∈ s, a i) - 1‖
        ≤ ‖(a x - 1) * (∏ i ∈ s, a i)‖ + ‖(∏ i ∈ s, a i) - 1‖ := hid ▸ norm_add_le _ _
      _ = ‖a x - 1‖ * ‖∏ i ∈ s, a i‖ + ‖(∏ i ∈ s, a i) - 1‖ := by rw [norm_mul]
      _ ≤ ‖a x - 1‖ * 1 + ∑ i ∈ s, ‖a i - 1‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
            (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      _ = ‖a x - 1‖ + ∑ i ∈ s, ‖a i - 1‖ := by rw [mul_one]

private lemma sum_Ico_half_pow_le (m N : ℕ) :
    ∑ k ∈ Finset.Ico (m + 1) N, (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m := by
  have haux : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1 + k) =
      (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show m + 1 + n = m + n + 1 by omega, pow_succ]
      ring
  rw [Finset.sum_Ico_eq_sum_range, haux]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + (N - (m + 1)))]

private structure SingularStepState (K : Set ℂ) where
  S : C(ball (0 : ℂ) 1, ℂ)
  S_ext : ℂ → ℂ
  P : ℂ → ℂ
  j : ℕ
  hS : IsSingularInnerOnDisc S
  hS_ext_cont : ContinuousOn S_ext (ball (0 : ℂ) 1 ∪ K)
  hS_ext_ball : ∀ z : ball (0 : ℂ) 1, S_ext z.1 = S z
  hS_ext_K : ∀ z : K, ‖S_ext z.1‖ = 1
  hP_cont : ContinuousOn P (ball (0 : ℂ) 1 ∪ K)
  hP_ball_ne : ∀ z : ball (0 : ℂ) 1, P z.1 ≠ 0
  hP_ball_le : ∀ z : ball (0 : ℂ) 1, ‖P z.1‖ ≤ 1
  hP_K : ∀ z : K, ‖P z.1‖ = 1

private lemma exists_next_singularStepState {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1))
    (k : ℕ) (φ : ↥(unitBallContinuousOn K)) (prev : SingularStepState K) :
    ∃ next : SingularStepState K,
      prev.j < next.j ∧
      ρ prev.j < ρ next.j ∧
      next.P = (fun w ↦ prev.P w * next.S_ext w) ∧
      (∀ z : K, ‖prev.P ((ρ next.j : ℂ) * z.1) *
          discExtendZero next.S ((ρ next.j : ℂ) * z.1) - φ.1 z‖ < 1 / ((k : ℝ) + 2)) ∧
      ∀ w : closedBall (0 : ℂ) (ρ prev.j),
        ‖next.S ⟨w.1, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt
          (hρ_mem prev.j).2)⟩ - 1‖ < (1 / 2 : ℝ) ^ (k + 1) := by
  let M_K : Set ℂ := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) '' (Icc (1 / 2 : ℝ) 1 ×ˢ K)
  have hM_comp : IsCompact M_K :=
    (isCompact_Icc.prod hK_comp).image
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hM_sub : M_K ⊆ ball (0 : ℂ) 1 ∪ K := by
    rintro _ ⟨⟨t, z⟩, ⟨⟨ht_lo, ht_hi⟩, hz⟩, rfl⟩
    rcases lt_or_eq_of_le ht_hi with hlt | rfl
    · exact Or.inl (mul_mem_ball_of_mem_Ioo_sphere ⟨by linarith, hlt⟩ (hK_sub hz))
    · exact Or.inr (by simpa using hz)
  have hP_ne_M : ∀ w ∈ M_K, prev.P w ≠ 0 := fun w hw ↦ by
    rcases hM_sub hw with hball | hK
    · exact prev.hP_ball_ne ⟨w, hball⟩
    · exact norm_ne_zero_iff.mp (by rw [prev.hP_K ⟨w, hK⟩]; exact one_ne_zero)
  have hPinv_unif : UniformContinuousOn (fun w ↦ (prev.P w)⁻¹) M_K :=
    hM_comp.uniformContinuousOn_of_continuous ((prev.hP_cont.mono hM_sub).inv₀ hP_ne_M)
  have htol : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 2)) := by positivity
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hPinv_unif _ htol
  let R₀ : ℝ := max (1 / 2) (1 - δ_u / 2)
  have hR₀_lt1 : R₀ < 1 := max_lt (by norm_num) (by linarith)
  have hP_K_ne : ∀ z : K, prev.P z.1 ≠ 0 := fun z ↦
    norm_ne_zero_iff.mp (by rw [prev.hP_K z]; exact one_ne_zero)
  let target : C(K, ℂ) :=
    ⟨fun z ↦ φ.1 z / prev.P z.1,
      φ.1.continuous.div
        ((prev.hP_cont.mono subset_union_right).comp_continuous continuous_subtype_val fun z ↦ z.2)
        hP_K_ne⟩
  have htarget_mem : target ∈ unitBallContinuousOn K := fun z ↦ by
    change ‖φ.1 z / prev.P z.1‖ ≤ 1
    rw [norm_div, prev.hP_K z, div_one]
    exact φ.2 z
  let L : Set ℂ := closedBall (0 : ℂ) (ρ prev.j)
  have hL_sub : L ⊆ ball (0 : ℂ) 1 := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (hρ_mem prev.j).2)
  let ε : ℝ := min (1 / (2 * ((k : ℝ) + 2))) ((1 / 2 : ℝ) ^ (k + 1))
  have hε_pos : 0 < ε := lt_min htol (by positivity)
  obtain ⟨r_th, hr_th, hr_all⟩ := exists_singularInner_ext_simul_approx_disc hK_sub hK_comp hK_null
    hL_sub (isCompact_closedBall _ _) htarget_mem
    const_one_isSingularInnerOnDisc.mem_zeroFreeUnitBallHInfty hε_pos
  let r_cut : ℝ := max (max R₀ r_th) (ρ prev.j)
  have hr_cut_lt1 : r_cut < 1 := max_lt (max_lt hR₀_lt1 hr_th.2) (hρ_mem prev.j).2
  obtain ⟨j_next, hj_gt, hρ_gt⟩ :=
    ((eventually_gt_atTop prev.j).and (hρ_lim.eventually (Ioi_mem_nhds hr_cut_lt1))).exists
  have hr_gt_th : r_th < ρ j_next :=
    ((le_max_right R₀ r_th).trans (le_max_left _ _)).trans_lt hρ_gt
  have hr_gt_R0 : R₀ < ρ j_next :=
    ((le_max_left R₀ r_th).trans (le_max_left _ _)).trans_lt hρ_gt
  have hr_gt_prev : ρ prev.j < ρ j_next := (le_max_right _ _).trans_lt hρ_gt
  obtain ⟨S_next, S_ext_next, hS_next, hS_ext_cont, hS_ext_ball, hS_ext_K, hK_approx, hL_approx⟩ :=
    hr_all (ρ j_next) ⟨hr_gt_th, (hρ_mem j_next).2⟩
  let next : SingularStepState K :=
    { S := S_next
      S_ext := S_ext_next
      P := fun w ↦ prev.P w * S_ext_next w
      j := j_next
      hS := hS_next
      hS_ext_cont := hS_ext_cont
      hS_ext_ball := hS_ext_ball
      hS_ext_K := hS_ext_K
      hP_cont := prev.hP_cont.mul hS_ext_cont
      hP_ball_ne := fun z ↦ mul_ne_zero (prev.hP_ball_ne z) <| by
        rw [hS_ext_ball z]; exact hS_next.mem_zeroFreeUnitBallHInfty.2 z
      hP_ball_le := fun z ↦ by
        rw [norm_mul, hS_ext_ball z]
        exact (mul_le_of_le_one_left (norm_nonneg _) (prev.hP_ball_le z)).trans
          (hS_next.mem_zeroFreeUnitBallHInfty.1.2 z)
      hP_K := fun z ↦ by rw [norm_mul, prev.hP_K z, hS_ext_K z, mul_one] }
  refine ⟨next, hj_gt, hr_gt_prev, rfl, fun z ↦ ?_,
    fun w ↦ (hL_approx w).trans_le (min_le_right _ _)⟩
  have hr_lo : (1 / 2 : ℝ) < ρ j_next := (le_max_left _ _).trans_lt hr_gt_R0
  have hr_hi : ρ j_next < 1 := (hρ_mem j_next).2
  have h1r_lt : 1 - ρ j_next < δ_u := by
    have : 1 - δ_u / 2 < ρ j_next := (le_max_right _ _).trans_lt hr_gt_R0
    linarith
  have hrz_M : (ρ j_next : ℂ) * z.1 ∈ M_K :=
    ⟨(ρ j_next, z.1), ⟨⟨hr_lo.le, hr_hi.le⟩, z.2⟩, rfl⟩
  have hz_M : z.1 ∈ M_K := ⟨(1, z.1), ⟨⟨by norm_num, le_rfl⟩, z.2⟩, by simp⟩
  have hdist : dist ((ρ j_next : ℂ) * z.1) z.1 < δ_u := by
    rw [dist_eq_norm,
      show (ρ j_next : ℂ) * z.1 - z.1 = (((ρ j_next - 1 : ℝ) : ℂ)) * z.1 by push_cast; ring,
      norm_mul, mem_sphere_zero_iff_norm.mp (hK_sub z.2), mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_hi)]
    linarith
  have hinv_close : ‖(prev.P ((ρ j_next : ℂ) * z.1))⁻¹ - (prev.P z.1)⁻¹‖ <
      1 / (2 * ((k : ℝ) + 2)) := by
    simpa only [dist_eq_norm] using hδ_u _ hrz_M _ hz_M hdist
  have hS_close : ‖discExtendZero S_next ((ρ j_next : ℂ) * z.1) - φ.1 z / prev.P z.1‖ <
      1 / (2 * ((k : ℝ) + 2)) := (hK_approx z).trans_le (min_le_left _ _)
  have hrz_ball : (ρ j_next : ℂ) * z.1 ∈ ball (0 : ℂ) 1 :=
    mul_mem_ball_of_mem_Ioo_sphere (hρ_mem j_next) (hK_sub z.2)
  set a : ℂ := prev.P ((ρ j_next : ℂ) * z.1)
  set b : ℂ := discExtendZero S_next ((ρ j_next : ℂ) * z.1)
  set c : ℂ := φ.1 z
  set d : ℂ := prev.P z.1
  have ha_ne : a ≠ 0 := prev.hP_ball_ne ⟨(ρ j_next : ℂ) * z.1, hrz_ball⟩
  have ha_le : ‖a‖ ≤ 1 := prev.hP_ball_le ⟨(ρ j_next : ℂ) * z.1, hrz_ball⟩
  have hc_le : ‖c‖ ≤ 1 := φ.2 z
  have hid : a * b - c = a * ((b - c / d) + c * (d⁻¹ - a⁻¹)) := by
    rw [div_eq_mul_inv]
    have hmul : a * (c * a⁻¹) = c := by rw [mul_left_comm, mul_inv_cancel₀ ha_ne, mul_one]
    linear_combination hmul
  calc ‖a * b - c‖
      = ‖a‖ * ‖(b - c / d) + c * (d⁻¹ - a⁻¹)‖ := by rw [hid, norm_mul]
    _ ≤ 1 * ‖(b - c / d) + c * (d⁻¹ - a⁻¹)‖ :=
        mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
    _ = ‖(b - c / d) + c * (d⁻¹ - a⁻¹)‖ := one_mul _
    _ ≤ ‖b - c / d‖ + ‖c * (d⁻¹ - a⁻¹)‖ := norm_add_le _ _
    _ = ‖b - c / d‖ + ‖c‖ * ‖a⁻¹ - d⁻¹‖ := by rw [norm_mul, norm_sub_rev d⁻¹ a⁻¹]
    _ ≤ ‖b - c / d‖ + 1 * ‖a⁻¹ - d⁻¹‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)) _
    _ = ‖b - c / d‖ + ‖a⁻¹ - d⁻¹‖ := by rw [one_mul]
    _ < 1 / (2 * ((k : ℝ) + 2)) + 1 / (2 * ((k : ℝ) + 2)) := add_lt_add hS_close hinv_close
    _ = 1 / ((k : ℝ) + 2) := by field_simp; ring

/-- **Existence of a singular inner function in $\mathcal{U}_K(\rho)$**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$ and every sequence
$\rho : \mathbb{N} \to (0, 1)$ converging to $1$, there exists a singular inner function $S$ on
$B(0, 1)$ (`Complex.IsSingularInnerOnDisc S`) belonging to $\mathcal{U}_K(\rho)$
(`Complex.universalRadialSeqClass K ρ`). -/
theorem exists_singularInner_mem_universalRadialSeqClass {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1)) :
    ∃ S : C(ball (0 : ℂ) 1, ℂ), IsSingularInnerOnDisc S ∧ S ∈ universalRadialSeqClass K ρ := by
  obtain ⟨ψ, hψ_approx⟩ := exists_dense_seq_unitBallContinuousOn hK_comp
  let φ_seq : ℕ → ↥(unitBallContinuousOn K) := fun m ↦ ψ (Nat.unpair m).1
  let base : SingularStepState K :=
    { S := ContinuousMap.const (ball (0 : ℂ) 1) (1 : ℂ)
      S_ext := fun _ ↦ 1
      P := fun _ ↦ 1
      j := 0
      hS := const_one_isSingularInnerOnDisc
      hS_ext_cont := continuousOn_const
      hS_ext_ball := fun _ ↦ rfl
      hS_ext_K := fun _ ↦ norm_one
      hP_cont := continuousOn_const
      hP_ball_ne := fun _ ↦ one_ne_zero
      hP_ball_le := fun _ ↦ by simp
      hP_K := fun _ ↦ norm_one }
  let step : ∀ (k : ℕ) (prev : SingularStepState K), SingularStepState K := fun k prev ↦
    (exists_next_singularStepState hK_sub hK_comp hK_null hρ_mem hρ_lim k (φ_seq (k + 1))
      prev).choose
  let st : ℕ → SingularStepState K := Nat.rec base step
  have hst_spec : ∀ k : ℕ,
      (st k).j < (st (k + 1)).j ∧
      ρ (st k).j < ρ (st (k + 1)).j ∧
      (st (k + 1)).P = (fun w ↦ (st k).P w * (st (k + 1)).S_ext w) ∧
      (∀ z : K, ‖(st k).P ((ρ (st (k + 1)).j : ℂ) * z.1) *
          discExtendZero (st (k + 1)).S ((ρ (st (k + 1)).j : ℂ) * z.1) -
            (φ_seq (k + 1)).1 z‖ < 1 / ((k : ℝ) + 2)) ∧
      ∀ w : closedBall (0 : ℂ) (ρ (st k).j),
        ‖(st (k + 1)).S ⟨w.1, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt
          (hρ_mem (st k).j).2)⟩ - 1‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦
    (exists_next_singularStepState hK_sub hK_comp hK_null hρ_mem hρ_lim k (φ_seq (k + 1))
      (st k)).choose_spec
  have hj_strict : StrictMono fun k ↦ (st k).j :=
    strictMono_nat_of_lt_succ fun k ↦ (hst_spec k).1
  have hρj_strict : StrictMono fun k ↦ ρ (st k).j :=
    strictMono_nat_of_lt_succ fun k ↦ (hst_spec k).2.1
  have hρj_lim : Tendsto (fun k ↦ ρ (st k).j) atTop (𝓝 1) :=
    hρ_lim.comp hj_strict.tendsto_atTop
  have hP_eq_prod : ∀ n : ℕ, ∀ z : ball (0 : ℂ) 1,
      (st n).P z.1 = ∏ i ∈ Finset.range (n + 1), (st i).S z := by
    intro n
    induction n with
    | zero => intro z; simp [st, base]
    | succ n ih =>
      intro z
      rw [(hst_spec n).2.2.1, Finset.prod_range_succ, ← ih z]
      exact congrArg ((st n).P z.1 * ·) ((st (n + 1)).hS_ext_ball z)
  have hS_norm_le : ∀ k : ℕ, ∀ z : ball (0 : ℂ) 1, ‖(st k).S z‖ ≤ 1 := fun k z ↦
    (st k).hS.mem_zeroFreeUnitBallHInfty.1.2 z
  have hS_close_one : ∀ {m k : ℕ}, m + 1 ≤ k → ∀ z : ball (0 : ℂ) 1, ‖z.1‖ ≤ ρ (st m).j →
      ‖(st k).S z - 1‖ < (1 / 2 : ℝ) ^ k := by
    intro m k hmk z hz
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hmk' : m ≤ k' := by omega
    have hz_cb : z.1 ∈ closedBall (0 : ℂ) (ρ (st k').j) :=
      mem_closedBall_zero_iff.mpr (hz.trans (hρj_strict.monotone hmk'))
    exact (hst_spec k').2.2.2.2 ⟨z.1, hz_cb⟩
  have hprod_diff : ∀ {m p q : ℕ}, m + 1 ≤ p → p ≤ q → ∀ z : ball (0 : ℂ) 1,
      ‖z.1‖ ≤ ρ (st m).j →
      ‖(∏ k ∈ Finset.range q, (st k).S z) - ∏ k ∈ Finset.range p, (st k).S z‖ ≤
        (1 / 2 : ℝ) ^ (p - 1) := by
    intro m p q hmp hpq z hz
    rw [← Finset.prod_range_mul_prod_Ico _ hpq,
      show (∏ k ∈ Finset.range p, (st k).S z) * (∏ k ∈ Finset.Ico p q, (st k).S z) -
          ∏ k ∈ Finset.range p, (st k).S z =
        (∏ k ∈ Finset.range p, (st k).S z) * ((∏ k ∈ Finset.Ico p q, (st k).S z) - 1) by ring,
      norm_mul]
    have hpre_le : ‖∏ k ∈ Finset.range p, (st k).S z‖ ≤ 1 :=
      norm_prod_le_one_of_le_one _ _ fun k _ ↦ hS_norm_le k z
    have htail_le : ‖(∏ k ∈ Finset.Ico p q, (st k).S z) - 1‖ ≤ (1 / 2 : ℝ) ^ (p - 1) := by
      calc ‖(∏ k ∈ Finset.Ico p q, (st k).S z) - 1‖
          ≤ ∑ k ∈ Finset.Ico p q, ‖(st k).S z - 1‖ :=
            norm_prod_sub_one_le_sum_of_norm_le_one _ _ fun k _ ↦ hS_norm_le k z
        _ ≤ ∑ k ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k hk ↦
              (hS_close_one (hmp.trans (Finset.mem_Ico.mp hk).1) z hz).le
        _ ≤ (1 / 2 : ℝ) ^ (p - 1) := by
            have hp_eq : p - 1 + 1 = p := by omega
            simpa only [hp_eq] using sum_Ico_half_pow_le (p - 1) q
    exact (mul_le_of_le_one_left (norm_nonneg _) hpre_le).trans htail_le
  have hex_lim : ∀ z : ball (0 : ℂ) 1, ∃ w : ℂ,
      Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (st k).S z) atTop (𝓝 w) := fun z ↦ by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := (hρj_lim.eventually (Ioi_mem_nhds (mem_ball_zero_iff.mp z.2))).exists
    have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (hgeom.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max (m + 1) (N + 1), fun p hp q hq ↦ ?_⟩
    have hp_m : m + 1 ≤ p := (le_max_left _ _).trans hp
    have hq_m : m + 1 ≤ q := (le_max_left _ _).trans hq
    have hp_N : N ≤ p - 1 := by omega
    have hq_N : N ≤ q - 1 := by omega
    rcases le_total p q with hpq | hqp
    · rw [dist_comm, dist_eq_norm]
      exact (hprod_diff hp_m hpq z hm.le).trans_lt (hN (p - 1) hp_N)
    · rw [dist_eq_norm]
      exact (hprod_diff hq_m hqp z hm.le).trans_lt (hN (q - 1) hq_N)
  choose S_fun hS_fun_lim using hex_lim
  have hS_fun_tail : ∀ {m p : ℕ}, m + 1 ≤ p → ∀ z : ball (0 : ℂ) 1, ‖z.1‖ ≤ ρ (st m).j →
      ‖S_fun z - ∏ k ∈ Finset.range p, (st k).S z‖ ≤ (1 / 2 : ℝ) ^ (p - 1) := by
    intro m p hmp z hz
    have hlim_norm : Tendsto (fun q ↦ ‖(∏ k ∈ Finset.range q, (st k).S z) -
        ∏ k ∈ Finset.range p, (st k).S z‖) atTop
        (𝓝 ‖S_fun z - ∏ k ∈ Finset.range p, (st k).S z‖) :=
      continuous_norm.continuousAt.tendsto.comp ((hS_fun_lim z).sub tendsto_const_nhds)
    exact le_of_tendsto hlim_norm <| Filter.eventually_atTop.mpr
      ⟨p, fun q hq ↦ hprod_diff hmp hq z hz⟩
  have hS_fun_cont : Continuous S_fun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨m, hm⟩ := (hρj_lim.eventually (Ioi_mem_nhds (mem_ball_zero_iff.mp z₀.2))).exists
    let U : Set (ball (0 : ℂ) 1) := {z | ‖z.1‖ < ρ (st m).j}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    have hunif : TendstoUniformlyOn (fun n (z : ball (0 : ℂ) 1) ↦ ∏ k ∈ Finset.range n, (st k).S z)
        S_fun atTop U := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (hgeom.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
      refine Filter.eventually_atTop.mpr ⟨max (m + 1) (N + 1), fun n hn z hzU ↦ ?_⟩
      rw [dist_eq_norm]
      have hn_m : m + 1 ≤ n := (le_max_left _ _).trans hn
      have hn_N : N ≤ n - 1 := by omega
      exact (hS_fun_tail hn_m z (le_of_lt hzU)).trans_lt (hN (n - 1) hn_N)
    have hcontOn : ContinuousOn S_fun U := hunif.continuousOn <|
      Frequently.of_forall fun n ↦
        (by fun_prop : Continuous fun z : ball (0 : ℂ) 1 ↦
          ∏ k ∈ Finset.range n, (st k).S z).continuousOn
    exact hcontOn.continuousAt (hU_open.mem_nhds hm)
  let S_lim : C(ball (0 : ℂ) 1, ℂ) := ⟨S_fun, hS_fun_cont⟩
  have hsum0 : Summable fun k ↦ ‖(st k).S ⟨0, mem_ball_self zero_lt_one⟩ - 1‖ := by
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h0_le : ‖(0 : ℂ)‖ ≤ ρ (st 0).j := by rw [norm_zero]; exact (hρ_mem (st 0).j).1.le
    exact (hS_close_one hk ⟨0, mem_ball_self zero_lt_one⟩ h0_le).le
  have hS_lim_sing : IsSingularInnerOnDisc S_lim :=
    isSingularInnerOnDisc_of_tendsto_prod (fun k ↦ (st k).hS) hsum0 hS_fun_lim
  refine ⟨S_lim, hS_lim_sing, ?_⟩
  rw [mem_universalRadialSeqClass_iff_forall_eps]
  refine ⟨hS_lim_sing.mem_zeroFreeUnitBallHInfty.1, fun φ hφ ↦ ?_⟩
  choose a ha using fun n : ℕ ↦ hψ_approx φ hφ (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let lam : ℕ → ℕ := Nat.rec (Nat.pair (a 0) 1) fun n prev ↦ Nat.pair (a (n + 1)) (prev + 1)
  have hlam_strict : StrictMono lam := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Nat.right_le_pair (a (n + 1)) (lam n + 1))
  have hlam_pos : ∀ n : ℕ, 1 ≤ lam n := fun n ↦
    (Nat.right_le_pair (a 0) 1).trans (hlam_strict.monotone (Nat.zero_le n))
  have hlam_unpair : ∀ n : ℕ, φ_seq (lam n) = ψ (a n) := fun n ↦ by
    cases n with
    | zero => simp [φ_seq, lam, Nat.unpair_pair]
    | succ n => simp [φ_seq, lam, Nat.unpair_pair]
  refine ⟨fun n ↦ (st (lam n)).j, hj_strict.comp hlam_strict, fun ε hε ↦ ?_⟩
  have hbd_tendsto : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1) + (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.add h2
  filter_upwards [hbd_tendsto.eventually (Iio_mem_nhds hε)] with n hn z
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hlam_pos n; omega : lam n ≠ 0)
  have hrz_ball : (ρ (st (lam n)).j : ℂ) * z.1 ∈ ball (0 : ℂ) 1 :=
    mul_mem_ball_of_mem_Ioo_sphere (hρ_mem (st (lam n)).j) (hK_sub z.2)
  have hrz_norm : ‖(ρ (st (lam n)).j : ℂ) * z.1‖ ≤ ρ (st (lam n)).j := by
    rw [norm_mul, Complex.norm_of_nonneg (hρ_mem (st (lam n)).j).1.le,
      mem_sphere_zero_iff_norm.mp (hK_sub z.2), mul_one]
  let w : ball (0 : ℂ) 1 := ⟨(ρ (st (lam n)).j : ℂ) * z.1, hrz_ball⟩
  have htail : ‖S_lim w - ∏ i ∈ Finset.range (lam n + 1), (st i).S w‖ ≤
      (1 / 2 : ℝ) ^ (lam n) := by
    change ‖S_fun w - ∏ i ∈ Finset.range (lam n + 1), (st i).S w‖ ≤ (1 / 2 : ℝ) ^ (lam n)
    simpa only [Nat.add_sub_cancel] using hS_fun_tail le_rfl w hrz_norm
  have hhead : ‖(∏ i ∈ Finset.range (lam n + 1), (st i).S w) - (φ_seq (lam n)).1 z‖ <
      1 / (Nat.cast (lam n) + 1) := by
    rw [← hP_eq_prod (lam n) w]
    have hrew : (st (lam n)).P w.1 =
        (st k).P ((ρ (st (k + 1)).j : ℂ) * z.1) *
          discExtendZero (st (k + 1)).S ((ρ (st (k + 1)).j : ℂ) * z.1) := by
      have hwk : w.1 = (ρ (st (k + 1)).j : ℂ) * z.1 := by simp [w, hk]
      have hwb : (ρ (st (k + 1)).j : ℂ) * z.1 ∈ ball (0 : ℂ) 1 := hwk ▸ hrz_ball
      rw [hk, (hst_spec k).2.2.1, hwk, discExtendZero_of_mem _ hwb]
      exact congrArg ((st k).P _ * ·) ((st (k + 1)).hS_ext_ball ⟨_, hwb⟩)
    rw [hrew, hk]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      (hst_spec k).2.2.2.1 z
  have hφ_close : ‖(φ_seq (lam n)).1 z - φ z‖ < 1 / ((n : ℝ) + 1) := by
    rw [hlam_unpair n]; exact ha n z
  have hn_le_lam : n ≤ lam n := hlam_strict.id_le n
  have hinv_le : 1 / (Nat.cast (lam n) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_le_lam 1)
  have hpow_le : (1 / 2 : ℝ) ^ (lam n) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le_lam
  rw [discExtendZero_of_mem S_lim hrz_ball]
  calc ‖S_lim w - φ z‖
      ≤ ‖S_lim w - ∏ i ∈ Finset.range (lam n + 1), (st i).S w‖ +
          ‖(∏ i ∈ Finset.range (lam n + 1), (st i).S w) - φ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S_lim w - ∏ i ∈ Finset.range (lam n + 1), (st i).S w‖ +
          (‖(∏ i ∈ Finset.range (lam n + 1), (st i).S w) - (φ_seq (lam n)).1 z‖ +
            ‖(φ_seq (lam n)).1 z - φ z‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < (1 / 2 : ℝ) ^ (lam n) + (1 / (Nat.cast (lam n) + 1) + 1 / ((n : ℝ) + 1)) :=
        add_lt_add_of_le_of_lt htail (add_lt_add hhead hφ_close)
    _ ≤ (1 / 2 : ℝ) ^ n + (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by linarith
    _ = 2 / ((n : ℝ) + 1) + (1 / 2 : ℝ) ^ n := by ring
    _ < ε := hn

/-- **Existence of a singular inner function in $\mathcal{U}_K$**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, there exists a singular inner function
$S$ on $B(0, 1)$ (`Complex.IsSingularInnerOnDisc S`) belonging to $\mathcal{U}_K$
(`Complex.universalRadialClass K`). -/
theorem exists_singularInner_mem_universalRadialClass {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) :
    ∃ S : C(ball (0 : ℂ) 1, ℂ), IsSingularInnerOnDisc S ∧ S ∈ universalRadialClass K := by
  obtain ⟨S, hS, hS_univ⟩ := exists_singularInner_mem_universalRadialSeqClass hK_sub hK_comp
    hK_null radius_seq_mem tendsto_radius_seq
  exact ⟨S, hS, universalRadialSeqClass_subset_universalRadialClass radius_seq_mem
    tendsto_radius_seq hS_univ⟩

end UniversalSingularInner

/-! ### 4. Combined universal radial theorems and intended-domain non-vacuity -/

section CombinedMainAndNonVacuity

/-- **Universal radial approximation on arclength-zero compact subsets of $S^1$**: for every
compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$:
1. $\mathcal{U}_K$ is a dense $G_\delta$ subset of $\mathcal{B}$ (`Complex.unitBallHInfty`);
2. there exists an infinite Blaschke product belonging to $\mathcal{U}_K$;
3. $\mathcal{U}_K \cap \mathcal{S}$ is a dense $G_\delta$ subset of $\mathcal{S}$
   (`Complex.zeroFreeUnitBallHInfty`);
4. there exists a singular inner function belonging to $\mathcal{U}_K$. -/
theorem universalRadialClass_main {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) :
    (IsGδ {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} ∧
      Dense {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K}) ∧
    (∃ B : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct B ∧ B ∈ universalRadialClass K) ∧
    (IsGδ {f : ↥zeroFreeUnitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K} ∧
      Dense {f : ↥zeroFreeUnitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialClass K}) ∧
    ∃ S : C(ball (0 : ℂ) 1, ℂ), IsSingularInnerOnDisc S ∧ S ∈ universalRadialClass K :=
  ⟨isGDelta_dense_universalRadialClass hK_sub hK_comp hK_null,
    exists_infiniteBlaschkeProduct_mem_universalRadialClass hK_sub hK_comp hK_null,
    isGDelta_dense_universalRadialClass_zeroFree hK_sub hK_comp hK_null,
    exists_singularInner_mem_universalRadialClass hK_sub hK_comp hK_null⟩

/-- **Prescribed-sequence universal radial approximation on arclength-zero compact subsets of
$S^1$**: for every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$ and
every radial sequence $\rho : \mathbb{N} \to \mathbb{R}$ with $\rho_n \in (0, 1)$ and
$\rho_n \to 1$:
1. $\mathcal{U}_K(\rho)$ is a dense $G_\delta$ subset of $\mathcal{B}$ (`Complex.unitBallHInfty`);
2. there exists an infinite Blaschke product belonging to $\mathcal{U}_K(\rho)$;
3. $\mathcal{U}_K(\rho) \cap \mathcal{S}$ is a dense $G_\delta$ subset of $\mathcal{S}$
   (`Complex.zeroFreeUnitBallHInfty`);
4. there exists a singular inner function belonging to $\mathcal{U}_K(\rho)$. -/
theorem universalRadialSeqClass_main {K : Set ℂ} {ρ : ℕ → ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1)) :
    (IsGδ {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} ∧
      Dense {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ}) ∧
    (∃ B : C(ball (0 : ℂ) 1, ℂ),
      IsInfiniteBlaschkeProduct B ∧ B ∈ universalRadialSeqClass K ρ) ∧
    (IsGδ {f : ↥zeroFreeUnitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ} ∧
      Dense {f : ↥zeroFreeUnitBallHInfty |
        (f : C(ball (0 : ℂ) 1, ℂ)) ∈ universalRadialSeqClass K ρ}) ∧
    ∃ S : C(ball (0 : ℂ) 1, ℂ), IsSingularInnerOnDisc S ∧ S ∈ universalRadialSeqClass K ρ :=
  ⟨isGDelta_dense_universalRadialSeqClass hK_sub hK_comp hK_null hρ_mem hρ_lim,
    exists_infiniteBlaschkeProduct_mem_universalRadialSeqClass hK_sub hK_comp hK_null hρ_mem hρ_lim,
    isGDelta_dense_universalRadialSeqClass_zeroFree hK_sub hK_comp hK_null hρ_mem hρ_lim,
    exists_singularInner_mem_universalRadialSeqClass hK_sub hK_comp hK_null hρ_mem hρ_lim⟩

/-- **Joint intended-domain non-vacuity witness**: the infinite compact unit-circle subset
$K = \{1\} \cup \{\exp(i\pi / (n + 1)) : n \in \mathbb{N}\} \subseteq S^1$ has one-dimensional
Hausdorff measure $0$, and together with the interior compact disc
$L = \overline{B(0, 1 / 2)} \subseteq B(0, 1)$, non-constant unimodular boundary target
$\varphi_1(z) = z^2$, non-constant vanishing boundary target $\varphi_2(z) = (z - 1) / 2 \in BC(K)$,
non-constant interior target $f_1(z) = z^2 \in \mathcal{B}$, and non-constant zero-free interior
target $f_2(z) = (z + 1) / 2 \in \mathcal{S}$, jointly instantiates all main simultaneous
approximation and universal radial theorems of the paper. -/
theorem intended_domain_joint_nonvacuity :
    ∃ (K L : Set ℂ) (hL_sub : L ⊆ ball (0 : ℂ) 1) (φ₁ φ₂ : C(K, ℂ))
      (f₁ f₂ : C(ball (0 : ℂ) 1, ℂ)),
      K.Infinite ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsCompact K ∧ μH[1] K = 0 ∧ IsCompact L ∧
      (∀ z : K, ‖φ₁ z‖ = 1) ∧ φ₂ ∈ unitBallContinuousOn K ∧ (∃ z : K, φ₂ z = 0) ∧
      f₁ ∈ unitBallHInfty ∧ f₂ ∈ zeroFreeUnitBallHInfty ∧
      (∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
        (∀ z : K, ‖B z.1 - φ₁ z‖ < 1 / 10) ∧
        ∀ z : L, ‖B z.1 - f₁ ⟨z.1, hL_sub z.2⟩‖ < 1 / 10) ∧
      (∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
        (∀ z : K, ‖B ((r : ℂ) * z.1) - φ₂ z‖ < 1 / 10) ∧
        ∀ z : L, ‖B z.1 - f₁ ⟨z.1, hL_sub z.2⟩‖ < 1 / 10) ∧
      ((∃ (S : C(ball (0 : ℂ) 1, ℂ)) (S_ext : ℂ → ℂ),
        IsSingularInnerOnDisc S ∧ ContinuousOn S_ext (ball (0 : ℂ) 1 ∪ K) ∧
        (∀ z : ball (0 : ℂ) 1, S_ext z.1 = S z) ∧
        (∀ z : K, ‖S_ext z.1 - φ₁ z‖ < 1 / 10) ∧
        ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f₂ ⟨z.1, hL_sub z.2⟩‖ < 1 / 10) ∧
        ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∃ S : C(ball (0 : ℂ) 1, ℂ),
          IsSingularInnerOnDisc S ∧
          (∀ z : K, ‖discExtendZero S ((r : ℂ) * z.1) - φ₂ z‖ < 1 / 10) ∧
          ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f₂ ⟨z.1, hL_sub z.2⟩‖ < 1 / 10) ∧
      (∃ B : C(ball (0 : ℂ) 1, ℂ), IsInfiniteBlaschkeProduct B ∧ B ∈ universalRadialClass K) ∧
      ∃ S : C(ball (0 : ℂ) 1, ℂ), IsSingularInnerOnDisc S ∧ S ∈ universalRadialClass K := by
  let seq : ℕ → ℂ := fun n ↦ (Circle.exp (Real.pi / ((n : ℝ) + 1)) : ℂ)
  let K : Set ℂ := insert (1 : ℂ) (Set.range seq)
  let L : Set ℂ := closedBall (0 : ℂ) (1 / 2)
  have hseq_lim : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (by simpa only [mul_zero] using h1.const_mul Real.pi :
        Tendsto (fun n : ℕ ↦ Real.pi * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)).congr
        fun n ↦ by ring
    have hc : Continuous (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) := by fun_prop
    have hcomp := (hc.tendsto 0).comp h0
    simpa only [Function.comp_def, Circle.exp_zero, Circle.coe_one, seq] using hcomp
  have hK_comp : IsCompact K := hseq_lim.isCompact_insert_range
  have hK_sub : K ⊆ sphere (0 : ℂ) 1 := by
    rintro z (rfl | ⟨n, rfl⟩)
    · simp
    · exact (Circle.exp _).2
  have hK_cnt : K.Countable := (Set.countable_range seq).insert (1 : ℂ)
  have hK_null : μH[1] K = 0 := by
    have : NullSingletonClass (μH[1] : Measure ℂ) :=
      Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    exact hK_cnt.measure_zero _
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    let θm : ℝ := Real.pi / ((m : ℝ) + 1)
    let θn : ℝ := Real.pi / ((n : ℝ) + 1)
    have hexp : circleMap 0 1 θm = circleMap 0 1 θn := by
      simpa [circleMap, seq, Circle.coe_exp, θm, θn] using hmn
    obtain ⟨k, hk⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).mp hexp
    have hk_im : θm = θn + k * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simpa [mul_comm _ (2 * Real.pi)] using him
    have hm_pos : 0 < θm := div_pos Real.pi_pos (by positivity)
    have hm_le : θm ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hn_pos : 0 < θn := div_pos Real.pi_pos (by positivity)
    have hn_le : θn ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      · rfl
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
        nlinarith [Real.pi_pos]
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hk_im
    have hmn_eq : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      dsimp only [θm, θn] at hk_im
      field_simp [hm1, hn1, hpi] at hk_im
      linarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  have hK_inf : K.Infinite :=
    (Set.infinite_range_of_injective hseq_inj).mono (Set.subset_insert _ _)
  have hL_sub : L ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num)
  have hL_comp : IsCompact L := isCompact_closedBall (0 : ℂ) (1 / 2)
  let φ₁ : C(K, ℂ) := ⟨fun z ↦ z.1 ^ 2, continuous_subtype_val.pow 2⟩
  have hφ₁ : ∀ z : K, ‖φ₁ z‖ = 1 := fun z ↦ by
    change ‖z.1 ^ 2‖ = 1
    rw [norm_pow, mem_sphere_zero_iff_norm.mp (hK_sub z.2), one_pow]
  let φ₂ : C(K, ℂ) :=
    ⟨fun z ↦ (z.1 - 1) / 2, (continuous_subtype_val.sub continuous_const).div_const 2⟩
  have hφ₂_mem : φ₂ ∈ unitBallContinuousOn K := fun z ↦ by
    change ‖(z.1 - 1) / 2‖ ≤ 1
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖z.1 - 1‖ ≤ ‖z.1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    rw [mem_sphere_zero_iff_norm.mp (hK_sub z.2), norm_one] at htri
    linarith
  have hφ₂_zero : ∃ z : K, φ₂ z = 0 :=
    ⟨⟨1, Set.mem_insert 1 _⟩, by change ((1 : ℂ) - 1) / 2 = 0; ring⟩
  let f₁ : C(ball (0 : ℂ) 1, ℂ) := ⟨fun z ↦ z.1 ^ 2, continuous_subtype_val.pow 2⟩
  have hf₁ : f₁ ∈ unitBallHInfty := by
    refine ⟨((differentiableOn_id (s := ball (0 : ℂ) 1)).pow 2).congr fun z hz ↦ ?_, fun z ↦ ?_⟩
    · simp [f₁, hz]
    · change ‖z.1 ^ 2‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp z.2).le
  let f₂ : C(ball (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ (z.1 + 1) / 2, (continuous_subtype_val.add continuous_const).div_const 2⟩
  have hf₂ : f₂ ∈ zeroFreeUnitBallHInfty := by
    refine ⟨⟨(((differentiableOn_id (s := ball (0 : ℂ) 1)).add
        (differentiableOn_const 1)).div_const 2).congr fun z hz ↦ ?_, fun z ↦ ?_⟩, fun z h0 ↦ ?_⟩
    · simp [f₂, hz]
    · change ‖(z.1 + 1) / 2‖ ≤ 1
      rw [norm_div, Complex.norm_ofNat]
      have htri : ‖z.1 + 1‖ ≤ ‖z.1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      rw [norm_one] at htri
      linarith [mem_ball_zero_iff.mp z.2]
    · change (z.1 + 1) / 2 = 0 at h0
      have hz_eq : z.1 = -1 := by linear_combination 2 * h0
      have hlt := mem_ball_zero_iff.mp z.2
      rw [hz_eq, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
  exact ⟨K, L, hL_sub, φ₁, φ₂, f₁, f₂, hK_inf, hK_sub, hK_comp, hK_null, hL_comp,
    hφ₁, hφ₂_mem, hφ₂_zero, hf₁, hf₂,
    exists_finiteBlaschke_simul_approx_circle hK_sub hK_comp hK_null hL_sub hL_comp hφ₁ hf₁
      (by norm_num),
    exists_finiteBlaschke_simul_approx_disc hK_sub hK_comp hK_null hL_sub hL_comp hφ₂_mem hf₁
      (by norm_num),
    exists_singularInner_simul_approx hK_sub hK_comp hK_null hL_sub hL_comp hφ₁ hφ₂_mem hf₂
      (by norm_num),
    exists_infiniteBlaschkeProduct_mem_universalRadialClass hK_sub hK_comp hK_null,
    exists_singularInner_mem_universalRadialClass hK_sub hK_comp hK_null⟩

end CombinedMainAndNonVacuity

end Papers.arxiv_2511_06543
