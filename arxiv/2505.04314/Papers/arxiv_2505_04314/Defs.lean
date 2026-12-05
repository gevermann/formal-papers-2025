module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiping Liu, Heng Zhang, "Monotonic
   normalized heat diffusion for distance-regular graphs with classical parameters of diameter
   $3$", arXiv:2505.04314, https://arxiv.org/abs/2505.04314, DOI:
   https://doi.org/10.1007/s00373-025-02969-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HeatKernel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Heat Kernel Ratio Derivatives, Spectral Wronskians, and Lagrange Projector Formulas

This module formalizes the foundational heat-diffusion definitions, spectral expansions, Lagrange
projector formulas on four-eigenvalue regular graphs, and regular-graph squared-Laplacian entries
from Sections 1, 2.1, 2.2, and 3 of Liu and Zhang (`arXiv:2505.04314`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_04314.heatRatioDerivNum`: the heat-ratio derivative numerator
  $h_{u,v}(t) = H_t'(u, v) H_t(u, u) - H_t(u, v) H_t'(u, u)$.
- `Papers.arxiv_2505_04314.monotoneOn_normalizedHeatKernel_iff_heatRatioDerivNum_nonneg`,
  `Papers.arxiv_2505_04314.hasMonotonicNormalizedHeatDiffusion_iff_heatRatioDerivNum_nonneg`:
  equivalence between monotonic normalized heat diffusion and $h_{u,v}(t) \ge 0$ for all $t \ge 0$.
- `Papers.arxiv_2505_04314.heatRatioDerivNum_zero_nonneg`: nonnegativity $h_{u,v}(0) \ge 0$ for
  distinct vertices $u \ne v$.
- `Papers.arxiv_2505_04314.spectralDelta`, `Papers.arxiv_2505_04314.spectralWronskian`,
  `Papers.arxiv_2505_04314.heatRatioDerivNum_eq_sum_fin`,
  `Papers.arxiv_2505_04314.heatRatioDerivNum_eq_four_eigenvalues`: spectral expansion of
  $h_{u,v}(t)$ in terms of $\Delta_i(u, v)$ and $\Delta_{ij}(u, v)$.
- `Papers.arxiv_2505_04314.lagrangeCoeff`,
  `Papers.arxiv_2505_04314.lapSpectralProj_eq_lagrange`,
  `Papers.arxiv_2505_04314.spectralDelta_eq_lagrange`,
  `Papers.arxiv_2505_04314.spectralDelta_one_eq`,
  `Papers.arxiv_2505_04314.spectralDelta_two_eq`,
  `Papers.arxiv_2505_04314.spectralDelta_three_eq`,
  `Papers.arxiv_2505_04314.spectralWronskian_eq_lagrange`: Lagrange interpolation formulas for
  $\Delta_1, \Delta_2, \Delta_3$ and $\Delta_{ij}$ on connected regular graphs with four distinct
  Laplacian eigenvalues.
- `Papers.arxiv_2505_04314.lapMatrix_diag_of_regular`,
  `Papers.arxiv_2505_04314.lapMatrix_of_adj`,
  `Papers.arxiv_2505_04314.lapMatrix_of_ne_of_not_adj`,
  `Papers.arxiv_2505_04314.lapMatrix_sq_diag_of_regular`,
  `Papers.arxiv_2505_04314.lapMatrix_sq_offDiag_of_regular`,
  `Papers.arxiv_2505_04314.lapMatrix_sq_sub_mul_nonneg_of_not_adj`: entries of $L$ and $L^2$ on
  regular graphs and nonnegativity of $L^2(u, v) - L(u, v) s$ for non-adjacent distinct vertices.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eq:two_ends}` (`main.tex:56-58`): `normalizedHeatKernel_zero_eq_zero`,
  `tendsto_normalizedHeatKernel_atTop_one`.
- `\label{eq:L_spectral}`, `\label{eq:huvt1}` (`main.tex:121-143`):
  `heatRatioDerivNum`, `hasDerivAt_normalizedHeatKernel`,
  `monotoneOn_normalizedHeatKernel_iff_heatRatioDerivNum_nonneg`,
  `hasMonotonicNormalizedHeatDiffusion_iff_heatRatioDerivNum_nonneg`.
- `\label{lemma:huv0}` (`main.tex:144-146`): `heatRatioDerivNum_zero_nonneg`.
- `\label{lemma:huvt}`, `\label{eq:huvt}` (`main.tex:164-177`): `spectralDelta`,
  `spectralWronskian`, `heatRatioDerivNum_eq_sum_fin`, `heatRatioDerivNum_eq_four_eigenvalues`.
- `\label{lemma:Deltaijs}`, `\label{Dij}`
  (`main.tex:184-230`): `lagrangeCoeff`, `lapSpectralProj_eq_lagrange`,
  `spectralDelta_eq_lagrange`, `spectralDelta_one_eq`, `spectralDelta_two_eq`,
  `spectralDelta_three_eq`, `spectralWronskian_eq_lagrange`.
- `\label{1}` (`main.tex:637-650`): `lapMatrix_sq_diag_of_regular`,
  `lapMatrix_sq_offDiag_of_regular`, `lapMatrix_sq_sub_mul_nonneg_of_not_adj`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix Topology

namespace Papers.arxiv_2505_04314

/-! ### 1. Calculus Monotonicity Helper and Heat Ratio Numerator $h_{u,v}(t)$ -/

/-- Any real function on $[0, \infty)$ whose derivative exists and is nonnegative at every
$x \ge 0$ is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hnonneg : ∀ x ≥ 0, 0 ≤ f' x) :
    MonotoneOn f (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := ha
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := fun x ↦ -f x) (f' := fun x ↦ -f' x) (a := a) (b := b)
    (B := fun _ ↦ -f a) (B' := fun _ ↦ 0)
    (fun x hx ↦ (hf x (ha0.trans hx.1)).neg.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (ha0.trans hx.1)).neg.hasDerivWithinAt)
    le_rfl
    continuousOn_const
    (fun x _ ↦ hasDerivWithinAt_const x (Set.Ici x) (-f a))
    (fun x hx ↦ neg_nonpos.mpr (hnonneg x (ha0.trans hx.1)))
    ⟨hab, le_rfl⟩
  linarith

section HeatRatioDeriv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At time $0$, the normalized heat diffusion ratio vanishes on distinct vertices:
$r_0(u, v) = 0$. -/
theorem normalizedHeatKernel_zero_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : u ≠ v) : G.normalizedHeatKernel 0 u v = 0 :=
  G.normalizedHeatKernel_zero_of_ne huv

/-- On a connected finite simple graph, the normalized heat diffusion ratio converges to $1$ as
$t \to \infty$. -/
theorem tendsto_normalizedHeatKernel_atTop_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (u v : V) :
    Filter.Tendsto (fun t : ℝ ↦ G.normalizedHeatKernel t u v) Filter.atTop (𝓝 1) :=
  hG.tendsto_normalizedHeatKernel_atTop u v

/-- The numerator $h_{u,v}(t) := H_t'(u, v) H_t(u, u) - H_t(u, v) H_t'(u, u)$ of the time
derivative of the normalized heat kernel $r_t(u, v) = H_t(u, v) / H_t(u, u)$. -/
noncomputable def heatRatioDerivNum (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (t : ℝ) : ℝ :=
  deriv (fun s ↦ G.heatKernel s u v) t * G.heatKernel t u u -
    G.heatKernel t u v * deriv (fun s ↦ G.heatKernel s u u) t

/-- Unapplied definitional expansion of `heatRatioDerivNum`. -/
theorem heatRatioDerivNum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    heatRatioDerivNum G = fun u v t ↦
      deriv (fun s ↦ G.heatKernel s u v) t * G.heatKernel t u u -
        G.heatKernel t u v * deriv (fun s ↦ G.heatKernel s u u) t := by rfl

/-- Pointwise evaluation of `heatRatioDerivNum`. -/
@[simp, grind =]
theorem heatRatioDerivNum_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (t : ℝ) :
    heatRatioDerivNum G u v t =
      deriv (fun s ↦ G.heatKernel s u v) t * G.heatKernel t u u -
        G.heatKernel t u v * deriv (fun s ↦ G.heatKernel s u u) t := by rfl

/-- Quotient derivative law for the normalized heat kernel:
$\frac{\mathrm{d}}{\mathrm{d}t} r_t(u, v) = \frac{h_{u,v}(t)}{H_t(u, u)^2}$. -/
theorem hasDerivAt_normalizedHeatKernel (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (t : ℝ) :
    HasDerivAt (fun s ↦ G.normalizedHeatKernel s u v)
      (heatRatioDerivNum G u v t / (G.heatKernel t u u) ^ 2) t := by
  have hv := G.hasDerivAt_heatKernel_apply_neg_lapMatrix_mul t u v
  have hu := G.hasDerivAt_heatKernel_apply_neg_lapMatrix_mul t u u
  have hne : G.heatKernel t u u ≠ 0 := ne_of_gt (G.heatKernel_diag_pos t u)
  have hfun : (fun s ↦ G.normalizedHeatKernel s u v) =
      fun s ↦ G.heatKernel s u v / G.heatKernel s u u :=
    funext fun s ↦ G.normalizedHeatKernel_apply s u v
  rw [hfun, heatRatioDerivNum_apply, hv.deriv, hu.deriv]
  exact hv.div hu hne

/-- Monotonicity of $t \mapsto r_t(u, v)$ on $[0, \infty)$ is equivalent to
$h_{u,v}(t) \ge 0$ for all $t \ge 0$. -/
theorem monotoneOn_normalizedHeatKernel_iff_heatRatioDerivNum_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) ↔
      ∀ t ≥ 0, 0 ≤ heatRatioDerivNum G u v t := by
  refine ⟨fun hmono t ht ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hder := hasDerivAt_normalizedHeatKernel G u v t
    have hslope : Filter.Tendsto
        (fun y : ℝ ↦ (G.normalizedHeatKernel y u v - G.normalizedHeatKernel t u v) / (y - t))
        (𝓝[>] t) (𝓝 (heatRatioDerivNum G u v t / (G.heatKernel t u u) ^ 2)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left (nhdsGT_le_nhdsNE t)
      rwa [slope_fun_def_field] at h1
    have hquot_nonneg : 0 ≤ heatRatioDerivNum G u v t / (G.heatKernel t u u) ^ 2 := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
      have hy0 : (0 : ℝ) ≤ y := ht.trans hy.le
      exact div_nonneg (sub_nonneg.mpr (hmono ht hy0 hy.le)) (sub_pos.mpr hy).le
    have hsq_pos : 0 < (G.heatKernel t u u) ^ 2 := sq_pos_of_pos (G.heatKernel_diag_pos t u)
    have hmul := mul_nonneg hquot_nonneg hsq_pos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hsq_pos)] at hmul
  · refine monotoneOn_Ici_of_hasDerivAt_nonneg
      (fun t _ ↦ hasDerivAt_normalizedHeatKernel G u v t) fun t ht ↦ ?_
    exact div_nonneg (hnonneg t ht) (sq_nonneg _)

/-- A finite simple graph `G` has monotonic normalized heat diffusion if and only if
$h_{u,v}(t) \ge 0$ for all distinct vertices $u \ne v$ and all $t \ge 0$. -/
theorem hasMonotonicNormalizedHeatDiffusion_iff_heatRatioDerivNum_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasMonotonicNormalizedHeatDiffusion ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∀ t ≥ 0, 0 ≤ heatRatioDerivNum G u v t := by
  rw [G.hasMonotonicNormalizedHeatDiffusion_iff]
  exact forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦
    monotoneOn_normalizedHeatKernel_iff_heatRatioDerivNum_nonneg G u v

/-- At $t = 0$, $h_{u,v}(0) = A(u, v)$ for any distinct vertices $u \ne v$. -/
theorem heatRatioDerivNum_zero_eq (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : u ≠ v) :
    heatRatioDerivNum G u v 0 = G.adjMatrix ℝ u v := by
  rw [heatRatioDerivNum_apply, G.deriv_heatKernel_apply 0 u v, G.deriv_heatKernel_apply 0 u u,
    G.heatKernel_zero, Matrix.mul_one, Matrix.one_apply_eq, Matrix.one_apply_ne huv, mul_one,
    zero_mul, sub_zero, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply_ne _ huv, zero_sub, neg_neg]

/-- For any two distinct vertices $u \ne v$, $h_{u,v}(0) \ge 0$. -/
theorem heatRatioDerivNum_zero_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : u ≠ v) :
    0 ≤ heatRatioDerivNum G u v 0 := by
  rw [heatRatioDerivNum_zero_eq G huv, SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

end HeatRatioDeriv

/-! ### 2. Spectral Quantities $\Delta_i(u,v)$, $\Delta_{ij}(u,v)$, and Expansion of $h_{u,v}(t)$ -/

section SpectralExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal-minus-off-diagonal spectral projection difference
$\Delta_\mu(u, v) := P_\mu(u, u) - P_\mu(u, v)$. -/
noncomputable def spectralDelta (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (u v : V) : ℝ :=
  G.lapSpectralProj μ u u - G.lapSpectralProj μ u v

/-- Unapplied definitional expansion of `spectralDelta`. -/
theorem spectralDelta_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralDelta G = fun μ u v ↦ G.lapSpectralProj μ u u - G.lapSpectralProj μ u v := by rfl

/-- Pointwise evaluation of `spectralDelta`. -/
@[simp, grind =]
theorem spectralDelta_apply (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (u v : V) :
    spectralDelta G μ u v = G.lapSpectralProj μ u u - G.lapSpectralProj μ u v := by rfl

/-- Pairwise spectral projection determinant
$\Delta_{\mu,\nu}(u, v) := P_\mu(u, v) P_\nu(u, u) - P_\nu(u, v) P_\mu(u, u)$. -/
noncomputable def spectralWronskian (G : SimpleGraph V) [DecidableRel G.Adj] (μ ν : ℝ)
    (u v : V) : ℝ :=
  G.lapSpectralProj μ u v * G.lapSpectralProj ν u u -
    G.lapSpectralProj ν u v * G.lapSpectralProj μ u u

/-- Unapplied definitional expansion of `spectralWronskian`. -/
theorem spectralWronskian_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralWronskian G = fun μ ν u v ↦
      G.lapSpectralProj μ u v * G.lapSpectralProj ν u u -
        G.lapSpectralProj ν u v * G.lapSpectralProj μ u u := by rfl

/-- Pointwise evaluation of `spectralWronskian`. -/
@[simp, grind =]
theorem spectralWronskian_apply (G : SimpleGraph V) [DecidableRel G.Adj] (μ ν : ℝ) (u v : V) :
    spectralWronskian G μ ν u v =
      G.lapSpectralProj μ u v * G.lapSpectralProj ν u u -
        G.lapSpectralProj ν u v * G.lapSpectralProj μ u u := by rfl

/-- Skew-symmetry $\Delta_{\nu,\mu}(u, v) = -\Delta_{\mu,\nu}(u, v)$ in the spectral indices. -/
theorem spectralWronskian_swap (G : SimpleGraph V) [DecidableRel G.Adj] (μ ν : ℝ) (u v : V) :
    spectralWronskian G ν μ u v = -spectralWronskian G μ ν u v := by
  simp only [spectralWronskian_apply]; ring

/-- Vanishing $\Delta_{\mu,\mu}(u, v) = 0$ at equal eigenvalues. -/
theorem spectralWronskian_self (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (u v : V) :
    spectralWronskian G μ μ u v = 0 := by
  simp [spectralWronskian_apply]

/-- Spectral expansion of $h_{u,v}(t)$ on a connected graph whose nonzero Laplacian eigenvalues
are enumerated in strictly increasing order $0 < \lambda_1 < \dots < \lambda_s$. -/
theorem heatRatioDerivNum_eq_sum_fin {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} {lam : Fin s → ℝ} (hmono : StrictMono lam)
    (hspec : G.lapSpectrumFinset.erase 0 = Finset.univ.image lam) (u v : V) (t : ℝ) :
    heatRatioDerivNum G u v t =
      (∑ i : Fin s, (lam i / (Fintype.card V : ℝ)) * Real.exp (-t * lam i) *
          spectralDelta G (lam i) u v) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s ↦ p.1 < p.2),
          (lam p.2 - lam p.1) * Real.exp (-t * (lam p.1 + lam p.2)) *
            spectralWronskian G (lam p.1) (lam p.2) u v := by
  have : Nonempty V := hG.nonempty
  have h0 : (0 : ℝ) ∈ G.lapSpectrumFinset := G.zero_mem_lapSpectrumFinset
  have hinj : Function.Injective lam := hmono.injective
  let ninv : ℝ := (Fintype.card V : ℝ)⁻¹
  let a : Fin s → ℝ := fun i ↦ Real.exp (-t * lam i) * G.lapSpectralProj (lam i) u v
  let b : Fin s → ℝ := fun i ↦ Real.exp (-t * lam i) * G.lapSpectralProj (lam i) u u
  have hHu : G.heatKernel t u u = ninv + ∑ i : Fin s, b i := by
    rw [G.heatKernel_apply_eq_sum_lapSpectralProj, ← Finset.add_sum_erase _ _ h0, mul_zero,
      Real.exp_zero, one_mul, hG.lapSpectralProj_zero_apply, hspec,
      Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
  have hHv : G.heatKernel t u v = ninv + ∑ i : Fin s, a i := by
    rw [G.heatKernel_apply_eq_sum_lapSpectralProj, ← Finset.add_sum_erase _ _ h0, mul_zero,
      Real.exp_zero, one_mul, hG.lapSpectralProj_zero_apply, hspec,
      Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
  have hH'u : deriv (fun r ↦ G.heatKernel r u u) t = ∑ i : Fin s, (-lam i) * b i := by
    rw [(G.hasDerivAt_heatKernel_apply t u u).deriv, ← Finset.add_sum_erase _ _ h0]
    simp only [neg_zero, zero_mul, zero_add]
    rw [hspec, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [b]; ring
  have hH'v : deriv (fun r ↦ G.heatKernel r u v) t = ∑ i : Fin s, (-lam i) * a i := by
    rw [(G.hasDerivAt_heatKernel_apply t u v).deriv, ← Finset.add_sum_erase _ _ h0]
    simp only [neg_zero, zero_mul, zero_add]
    rw [hspec, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; ring
  rw [heatRatioDerivNum_apply, hHu, hHv, hH'u, hH'v]
  have hsplit : (∑ i : Fin s, -lam i * a i) * (ninv + ∑ j : Fin s, b j) -
      (ninv + ∑ j : Fin s, a j) * (∑ i : Fin s, -lam i * b i) =
      (∑ i : Fin s, (lam i * ninv) * (b i - a i)) +
        ((∑ i : Fin s, ∑ j : Fin s, (-lam i) * a i * b j) -
          ∑ j : Fin s, ∑ i : Fin s, (-lam i) * a j * b i) := by
    have hL1 : (∑ i : Fin s, -lam i * a i) * ninv - ninv * (∑ i : Fin s, -lam i * b i) =
        ∑ i : Fin s, (lam i * ninv) * (b i - a i) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hQ1 : (∑ i : Fin s, -lam i * a i) * (∑ j : Fin s, b j) =
        ∑ i : Fin s, ∑ j : Fin s, (-lam i) * a i * b j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hQ2 : (∑ j : Fin s, a j) * (∑ i : Fin s, -lam i * b i) =
        ∑ j : Fin s, ∑ i : Fin s, (-lam i) * a j * b i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hL1, hQ1, hQ2]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a, b, ninv, spectralDelta_apply, div_eq_mul_inv]; ring
  · rw [← Finset.sum_sub_distrib]
    have hprod : (∑ x : Fin s,
          (∑ y : Fin s, (-lam x) * a x * b y - ∑ y : Fin s, (-lam y) * a x * b y)) =
        ∑ p : Fin s × Fin s, (lam p.2 - lam p.1) * a p.1 * b p.2 := by
      simp_rw [← Finset.sum_sub_distrib]
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hprod]
    let g : Fin s × Fin s → ℝ := fun p ↦ (lam p.2 - lam p.1) * a p.1 * b p.2
    let Ult := Finset.univ.filter (fun p : Fin s × Fin s ↦ p.1 < p.2)
    let Ueq := Finset.univ.filter (fun p : Fin s × Fin s ↦ p.1 = p.2)
    let Ugt := Finset.univ.filter (fun p : Fin s × Fin s ↦ p.2 < p.1)
    have hpart : (Finset.univ : Finset (Fin s × Fin s)) = Ult ∪ (Ueq ∪ Ugt) := by
      ext p; simp only [Ult, Ueq, Ugt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ⟨fun _ ↦ lt_trichotomy p.1 p.2, fun _ ↦ trivial⟩
    have hdisj1 : Disjoint Ult (Ueq ∪ Ugt) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Ult, Ueq, Ugt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp2 with h | h <;> omega
    have hdisj2 : Disjoint Ueq Ugt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Ueq, Ugt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    change ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)), g p = ∑ p ∈ Ult, _
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have heq_zero : ∑ p ∈ Ueq, g p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      have hp' : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      simp [g, hp']
    have hgt_swap : ∑ p ∈ Ugt, g p = ∑ p ∈ Ult, g p.swap := by
      refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Ugt, Ult, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Ugt, Ult, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap] at hp ⊢
        exact hp
      · intros; rfl
    rw [heq_zero, zero_add, hgt_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [g, a, b, Prod.fst_swap, Prod.snd_swap, spectralWronskian_apply]
    have hexp : Real.exp (-t * lam p.1) * Real.exp (-t * lam p.2) =
        Real.exp (-t * (lam p.1 + lam p.2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp' : Real.exp (-t * lam p.2) * Real.exp (-t * lam p.1) =
        Real.exp (-t * (lam p.1 + lam p.2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (lam p.2 - lam p.1) * (Real.exp (-t * lam p.1) * G.lapSpectralProj (lam p.1) u v) *
          (Real.exp (-t * lam p.2) * G.lapSpectralProj (lam p.2) u u) +
        (lam p.1 - lam p.2) * (Real.exp (-t * lam p.2) * G.lapSpectralProj (lam p.2) u v) *
          (Real.exp (-t * lam p.1) * G.lapSpectralProj (lam p.1) u u)
          = (lam p.2 - lam p.1) * (Real.exp (-t * lam p.1) * Real.exp (-t * lam p.2)) *
              (G.lapSpectralProj (lam p.1) u v * G.lapSpectralProj (lam p.2) u u) -
            (lam p.2 - lam p.1) * (Real.exp (-t * lam p.2) * Real.exp (-t * lam p.1)) *
              (G.lapSpectralProj (lam p.2) u v * G.lapSpectralProj (lam p.1) u u) := by ring
      _ = (lam p.2 - lam p.1) * Real.exp (-t * (lam p.1 + lam p.2)) *
            (G.lapSpectralProj (lam p.1) u v * G.lapSpectralProj (lam p.2) u u -
              G.lapSpectralProj (lam p.2) u v * G.lapSpectralProj (lam p.1) u u) := by
          rw [hexp, hexp']; ring

/-- Explicit six-term spectral expansion of $h_{u,v}(t)$ on a connected graph with four distinct
Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$. -/
theorem heatRatioDerivNum_eq_four_eigenvalues {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {μ₁ μ₂ μ₃ : ℝ} (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) (u v : V) (t : ℝ) :
    heatRatioDerivNum G u v t =
      (μ₁ / (Fintype.card V : ℝ)) * Real.exp (-t * μ₁) * spectralDelta G μ₁ u v +
      (μ₂ / (Fintype.card V : ℝ)) * Real.exp (-t * μ₂) * spectralDelta G μ₂ u v +
      (μ₃ / (Fintype.card V : ℝ)) * Real.exp (-t * μ₃) * spectralDelta G μ₃ u v +
      (μ₂ - μ₁) * Real.exp (-t * (μ₁ + μ₂)) * spectralWronskian G μ₁ μ₂ u v +
      (μ₃ - μ₁) * Real.exp (-t * (μ₁ + μ₃)) * spectralWronskian G μ₁ μ₃ u v +
      (μ₃ - μ₂) * Real.exp (-t * (μ₂ + μ₃)) * spectralWronskian G μ₂ μ₃ u v := by
  let lam : Fin 3 → ℝ := ![μ₁, μ₂, μ₃]
  have hlam0 : lam 0 = μ₁ := rfl
  have hlam1 : lam 1 = μ₂ := rfl
  have hlam2 : lam 2 = μ₃ := rfl
  have hmono : StrictMono lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> linarith
  have herase : G.lapSpectrumFinset.erase 0 = Finset.univ.image lam := by
    rw [hspec]
    ext x
    simp only [Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hx0
      · exact ⟨0, hlam0⟩
      · exact ⟨1, hlam1⟩
      · exact ⟨2, hlam2⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · dsimp [lam]; exact ⟨ne_of_gt h01, Or.inr (Or.inl rfl)⟩
      · dsimp [lam]; exact ⟨ne_of_gt (h01.trans h12), Or.inr (Or.inr (Or.inl rfl))⟩
      · dsimp [lam]; exact ⟨ne_of_gt ((h01.trans h12).trans h23), Or.inr (Or.inr (Or.inr rfl))⟩
  rw [heatRatioDerivNum_eq_sum_fin hG hmono herase u v t, Fin.sum_univ_three]
  have hfilt : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [hfilt]
  have hne01 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
    decide
  have hne02 : ((0 : Fin 3), (2 : Fin 3)) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  rw [Finset.sum_insert hne01, Finset.sum_insert hne02, Finset.sum_singleton]
  dsimp only
  rw [hlam0, hlam1, hlam2]
  ring

end SpectralExpansion

/-! ### 3. Lagrange Spectral Projectors and Four-Eigenvalue $\Delta_i$, $\Delta_{ij}$ Formulas -/

section FourEigenvalueProjectors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lagrange denominator reciprocal $C(x; y, z) := \frac{1}{(y - x)(z - x)}$. -/
noncomputable def lagrangeCoeff (x y z : ℝ) : ℝ :=
  1 / ((y - x) * (z - x))

/-- Unapplied definitional expansion of `lagrangeCoeff`. -/
theorem lagrangeCoeff_def : lagrangeCoeff = fun x y z ↦ 1 / ((y - x) * (z - x)) := by rfl

/-- Pointwise evaluation of `lagrangeCoeff`. -/
@[simp, grind =]
theorem lagrangeCoeff_apply (x y z : ℝ) : lagrangeCoeff x y z = 1 / ((y - x) * (z - x)) := by rfl

/-- Symmetry $C(x; y, z) = C(x; z, y)$ in the two auxiliary roots. -/
theorem lagrangeCoeff_comm (x y z : ℝ) : lagrangeCoeff x y z = lagrangeCoeff x z y := by
  simp only [lagrangeCoeff_apply]; ring

/-- For $x < y$ and $x < z$, $C(x; y, z) > 0$. -/
theorem lagrangeCoeff_pos_of_lt {x y z : ℝ} (hxy : x < y) (hxz : x < z) :
    0 < lagrangeCoeff x y z :=
  one_div_pos.mpr (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hxz))

/-- For $x < y < z$, $C(y; z, x) < 0$. -/
theorem lagrangeCoeff_neg_of_between {y z x : ℝ} (hxy : x < y) (hyz : y < z) :
    lagrangeCoeff y z x < 0 :=
  one_div_neg.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hyz) (sub_neg.mpr hxy))

/-- For $x < z$ and $y < z$, $C(z; x, y) > 0$. -/
theorem lagrangeCoeff_pos_of_gt {z x y : ℝ} (hxz : x < z) (hyz : y < z) :
    0 < lagrangeCoeff z x y :=
  one_div_pos.mpr (mul_pos_of_neg_of_neg (sub_neg.mpr hxz) (sub_neg.mpr hyz))

/-- Diagonal entry $L(x, x) = d$ on a $d$-regular finite simple graph. -/
theorem lapMatrix_diag_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x : V) :
    G.lapMatrix ℝ x x = (d : ℝ) := by
  simp [hreg.lapMatrix_eq]

/-- Off-diagonal entry $L(u, v) = -1$ for adjacent vertices on a $d$-regular graph. -/
theorem lapMatrix_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {u v : V} (hadj : G.Adj u v) :
    G.lapMatrix ℝ u v = -1 := by
  have huv : u ≠ v := G.ne_of_adj hadj
  simp [hreg.lapMatrix_eq, Matrix.one_apply_ne huv, hadj]

/-- Off-diagonal entry $L(u, v) = 0$ for distinct non-adjacent vertices on a $d$-regular graph. -/
theorem lapMatrix_of_ne_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.lapMatrix ℝ u v = 0 := by
  simp [hreg.lapMatrix_eq, Matrix.one_apply_ne huv, hnadj]

/-- **Lagrange projector formula**: if `G.lapSpectrumFinset = {0, μ, ν, ρ}` with `0, μ, ν, ρ`
pairwise distinct, then
$P_\mu = C(\mu; \nu, \rho)\bigl(L^2 - (\nu + \rho) L + \nu \rho (I - P_0)\bigr)$. -/
theorem lapSpectralProj_eq_lagrange {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ ν ρ : ℝ} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hρ0 : ρ ≠ 0)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ)
    (hspec : G.lapSpectrumFinset = {0, μ, ν, ρ}) :
    G.lapSpectralProj μ =
      lagrangeCoeff μ ν ρ •
        ((G.lapMatrix ℝ) ^ 2 - (ν + ρ) • G.lapMatrix ℝ + (ν * ρ) • (1 - G.lapSpectralProj 0)) := by
  have hn1 : (0 : ℝ) ∉ ({μ, ν, ρ} : Finset ℝ) := by simp [hμ0.symm, hν0.symm, hρ0.symm]
  have hn2 : μ ∉ ({ν, ρ} : Finset ℝ) := by simp [hμν, hμρ]
  have hn3 : ν ∉ ({ρ} : Finset ℝ) := by simp [hνρ]
  have hI : G.lapSpectralProj 0 + G.lapSpectralProj μ +
      G.lapSpectralProj ν + G.lapSpectralProj ρ = 1 := by
    have h := G.sum_lapSpectralProj_eq_one
    rw [hspec, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_singleton] at h
    simpa [add_assoc] using h
  have hL : μ • G.lapSpectralProj μ + ν • G.lapSpectralProj ν +
      ρ • G.lapSpectralProj ρ = G.lapMatrix ℝ := by
    have h := G.sum_smul_lapSpectralProj_eq_lapMatrix
    rw [hspec, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_singleton, zero_smul, zero_add] at h
    simpa [add_assoc] using h
  have hL2 : (μ ^ 2) • G.lapSpectralProj μ + (ν ^ 2) • G.lapSpectralProj ν +
      (ρ ^ 2) • G.lapSpectralProj ρ = (G.lapMatrix ℝ) ^ 2 := by
    have h := G.sum_pow_smul_lapSpectralProj_eq_lapMatrix_pow 2
    rw [hspec, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_singleton] at h
    simpa [zero_pow (by decide : 2 ≠ 0), add_assoc] using h
  have hden : (ν - μ) * (ρ - μ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hμν.symm) (sub_ne_zero.mpr hμρ.symm)
  ext u v
  have hI_uv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hI
  have hL_uv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hL
  have hL2_uv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hL2
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    lagrangeCoeff_apply] at hI_uv hL_uv hL2_uv ⊢
  rw [one_div_mul_eq_div, eq_div_iff hden]
  linear_combination (ν * ρ) * hI_uv - (ν + ρ) * hL_uv + hL2_uv

/-- Squared-Laplacian diagonal entry $L^2(x, x) = d^2 + d$ on a $d$-regular finite simple graph. -/
theorem lapMatrix_sq_diag_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (x : V) :
    ((G.lapMatrix ℝ) ^ 2) x x = (d : ℝ) ^ 2 + d := by
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    lapMatrix_diag_of_regular hreg x]
  have hoff : ∑ w ∈ Finset.univ.erase x, G.lapMatrix ℝ x w * G.lapMatrix ℝ w x = (d : ℝ) := by
    calc
      ∑ w ∈ Finset.univ.erase x, G.lapMatrix ℝ x w * G.lapMatrix ℝ w x
          = ∑ w ∈ Finset.univ.erase x, (G.adjMatrix ℝ x w) ^ 2 := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hwx : w ≠ x := Finset.ne_of_mem_erase hw
            have hxw : x ≠ w := hwx.symm
            have h1 : G.lapMatrix ℝ x w = -G.adjMatrix ℝ x w := by
              simp [hreg.lapMatrix_eq, Matrix.one_apply_ne hxw]
            have h2 : G.lapMatrix ℝ w x = -G.adjMatrix ℝ x w := by
              simp [hreg.lapMatrix_eq, Matrix.one_apply_ne hwx, G.adj_comm w x]
            rw [h1, h2]; ring
      _ = ∑ w ∈ G.neighborFinset x, (1 : ℝ) := by
            rw [← Finset.sum_subset (s₁ := G.neighborFinset x) (s₂ := Finset.univ.erase x)]
            · refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [mem_neighborFinset] at hw
              simp [hw]
            · intro w hw
              rw [mem_neighborFinset] at hw
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
            · intro w _ hnot
              rw [mem_neighborFinset] at hnot
              simp [hnot]
      _ = (d : ℝ) := by simp [hreg x]
  rw [hoff]; ring

/-- Off-diagonal squared-Laplacian entry
$L^2(x, y) = -2 d A(x, y) + \sum_{w \ne x, y} A(x, w) A(w, y)$ on a $d$-regular graph. -/
theorem lapMatrix_sq_offDiag_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {x y : V} (hxy : x ≠ y) :
    ((G.lapMatrix ℝ) ^ 2) x y =
      -2 * (d : ℝ) * G.adjMatrix ℝ x y +
        ∑ w ∈ (Finset.univ.erase x).erase y, G.adjMatrix ℝ x w * G.adjMatrix ℝ w y := by
  have h1 : (G.lapMatrix ℝ) ^ 2 =
      ((d : ℝ) ^ 2) • 1 - (2 * (d : ℝ)) • G.adjMatrix ℝ + (G.adjMatrix ℝ) ^ 2 := by
    rw [hreg.lapMatrix_eq]
    ext a b
    simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hentry := congrArg (fun M : Matrix V V ℝ ↦ M x y) h1
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
    smul_eq_mul, mul_zero, zero_sub] at hentry
  have hA2 : ((G.adjMatrix ℝ) ^ 2) x y =
      ∑ w ∈ (Finset.univ.erase x).erase y, G.adjMatrix ℝ x w * G.adjMatrix ℝ w y := by
    rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hx0 : G.adjMatrix ℝ x x * G.adjMatrix ℝ x y = 0 := by simp
    rw [hx0, zero_add]
    have hy_mem : y ∈ (Finset.univ : Finset V).erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [← Finset.add_sum_erase _ _ hy_mem]
    have hy0 : G.adjMatrix ℝ x y * G.adjMatrix ℝ y y = 0 := by simp
    rw [hy0, zero_add]
  rw [hentry, hA2]
  ring

/-- For non-adjacent distinct vertices $u \ne v$ in a $d$-regular graph, $L(u, v) = 0$ and
$L^2(u, v) - L(u, v) s = L^2(u, v) \ge 0$ for every real scalar $s$. -/
theorem lapMatrix_sq_sub_mul_nonneg_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (s : ℝ) :
    0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * s := by
  rw [lapMatrix_of_ne_of_not_adj hreg huv hnadj, zero_mul, sub_zero,
    lapMatrix_sq_offDiag_of_regular hreg huv]
  have hadj0 : G.adjMatrix ℝ u v = 0 := by simp [hnadj]
  rw [hadj0, mul_zero, zero_add]
  refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ?_ ?_ <;>
    { rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num }

/-- **Unified Lagrange formula for $\Delta_\mu(u, v)$**: on a connected $d$-regular graph with
`G.lapSpectrumFinset = {0, μ, ν, ρ}` and pairwise distinct eigenvalues, for any $u \ne v$,
$\Delta_\mu(u, v) = C(\mu; \nu, \rho)\bigl(d^2 + d - L^2(u, v) + (L(u, v) - d)(\nu + \rho) +
\nu \rho\bigr)$. -/
theorem spectralDelta_eq_lagrange {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree d) {μ ν ρ : ℝ}
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hρ0 : ρ ≠ 0)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ)
    (hspec : G.lapSpectrumFinset = {0, μ, ν, ρ}) {u v : V} (huv : u ≠ v) :
    spectralDelta G μ u v =
      lagrangeCoeff μ ν ρ *
        ((d : ℝ) ^ 2 + d - ((G.lapMatrix ℝ) ^ 2) u v +
          (G.lapMatrix ℝ u v - d) * (ν + ρ) + ν * ρ) := by
  have hproj := lapSpectralProj_eq_lagrange hμ0 hν0 hρ0 hμν hμρ hνρ hspec
  rw [spectralDelta_apply, hproj]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne huv, smul_eq_mul, hG.lapSpectralProj_zero_apply,
    lapMatrix_sq_diag_of_regular hreg u, lapMatrix_diag_of_regular hreg u]
  ring

/-- Explicit formula for $\Delta_1(u, v)$ on a connected $d$-regular graph with four distinct
Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$. -/
theorem spectralDelta_one_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ}
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    spectralDelta G μ₁ u v =
      lagrangeCoeff μ₁ μ₂ μ₃ *
        ((d : ℝ) ^ 2 + d - ((G.lapMatrix ℝ) ^ 2) u v +
          (G.lapMatrix ℝ u v - d) * (μ₂ + μ₃) + μ₂ * μ₃) :=
  spectralDelta_eq_lagrange hG hreg (ne_of_gt h01) (ne_of_gt (h01.trans h12))
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_lt h12) (ne_of_lt (h12.trans h23))
    (ne_of_lt h23) hspec huv

/-- Explicit formula for $\Delta_2(u, v)$ on a connected $d$-regular graph with four distinct
Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$. -/
theorem spectralDelta_two_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ}
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    spectralDelta G μ₂ u v =
      lagrangeCoeff μ₂ μ₃ μ₁ *
        ((d : ℝ) ^ 2 + d - ((G.lapMatrix ℝ) ^ 2) u v +
          (G.lapMatrix ℝ u v - d) * (μ₁ + μ₃) + μ₁ * μ₃) := by
  have hspec' : G.lapSpectrumFinset = {0, μ₂, μ₃, μ₁} := by
    rw [hspec]; ext x; simp; tauto
  rw [spectralDelta_eq_lagrange hG hreg (ne_of_gt (h01.trans h12))
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt h01) (ne_of_lt h23) (ne_of_gt h12)
    (ne_of_gt (h12.trans h23)) hspec' huv]
  ring

/-- Explicit formula for $\Delta_3(u, v)$ on a connected $d$-regular graph with four distinct
Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$. -/
theorem spectralDelta_three_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree d) {μ₁ μ₂ μ₃ : ℝ}
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    spectralDelta G μ₃ u v =
      lagrangeCoeff μ₃ μ₁ μ₂ *
        ((d : ℝ) ^ 2 + d - ((G.lapMatrix ℝ) ^ 2) u v +
          (G.lapMatrix ℝ u v - d) * (μ₁ + μ₂) + μ₁ * μ₂) := by
  have hspec' : G.lapSpectrumFinset = {0, μ₃, μ₁, μ₂} := by
    rw [hspec]; ext x; simp; tauto
  exact spectralDelta_eq_lagrange hG hreg (ne_of_gt ((h01.trans h12).trans h23))
    (ne_of_gt h01) (ne_of_gt (h01.trans h12)) (ne_of_gt (h12.trans h23)) (ne_of_gt h23)
    (ne_of_lt h12) hspec' huv

/-- **Lagrange formula for $\Delta_{ij}(u, v)$**: for any permutation $(\mu, \nu, \rho)$ of the
three nonzero Laplacian eigenvalues of a connected $d$-regular graph and any $u \ne v$,
$\Delta_{\mu,\nu}(u, v) = C(\mu; \nu, \rho) C(\nu; \mu, \rho) (\nu - \mu)\bigl((d +
\frac{1 - n}{n}\rho) L^2(u, v) - (d^2 + d + \frac{1 - n}{n}\rho^2) L(u, v) -
\frac{1}{n}((d^2 + d)\rho - d \rho^2)\bigr)$. -/
theorem spectralWronskian_eq_lagrange {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree d) {μ ν ρ : ℝ}
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hρ0 : ρ ≠ 0)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ)
    (hspec : G.lapSpectrumFinset = {0, μ, ν, ρ}) {u v : V} (huv : u ≠ v) :
    spectralWronskian G μ ν u v =
      lagrangeCoeff μ ν ρ * lagrangeCoeff ν μ ρ * (ν - μ) *
        (((d : ℝ) + (1 - (Fintype.card V : ℝ)) / (Fintype.card V : ℝ) * ρ) *
            ((G.lapMatrix ℝ) ^ 2) u v -
          ((d : ℝ) ^ 2 + d + (1 - (Fintype.card V : ℝ)) / (Fintype.card V : ℝ) * ρ ^ 2) *
            G.lapMatrix ℝ u v -
          1 / (Fintype.card V : ℝ) * (((d : ℝ) ^ 2 + d) * ρ - (d : ℝ) * ρ ^ 2)) := by
  have : Nonempty V := ⟨u⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hspec' : G.lapSpectrumFinset = {0, ν, μ, ρ} := by rw [hspec]; ext x; simp; tauto
  have hPμ := lapSpectralProj_eq_lagrange hμ0 hν0 hρ0 hμν hμρ hνρ hspec
  have hPν := lapSpectralProj_eq_lagrange hν0 hμ0 hρ0 hμν.symm hνρ hμρ hspec'
  rw [spectralWronskian_apply, hPμ, hPν]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne huv, smul_eq_mul, hG.lapSpectralProj_zero_apply,
    lapMatrix_sq_diag_of_regular hreg u, lapMatrix_diag_of_regular hreg u]
  field_simp [hn_ne]
  ring

end FourEigenvalueProjectors

end Papers.arxiv_2505_04314
