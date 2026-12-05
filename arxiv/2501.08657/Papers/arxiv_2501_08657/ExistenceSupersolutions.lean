module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.FractionalTorsion1D
public import Papers.arxiv_2501_08657.Preliminaries
public import Papers.arxiv_2501_08657.SymmetricQuadIntegrals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2501_08657.HalfSpacePowBarrier
import Papers.arxiv_2501_08657.OperatorCalculus
import Papers.arxiv_2501_08657.RadialOperators
import Papers.arxiv_2501_08657.RadialRepresentation

/-!
# Existence of Supersolutions for Fractional Truncated Laplacians

Formalizes the existence results and radial barrier estimates for the half-space fractional
truncated Laplacian equations in Galise–Ishii (`arXiv:2501.08657`):

* `combBump`, `th1`: periodic 1D-torsion comb supersolution for $\mathcal{I}^-_k u + u^p = 0$
  ($1 \le k < N$, $p > 0$) in $C^{0,s}(\mathbb{R}^N) \cap L^\infty(\mathbb{R}^N)$ with uniform
  $\limsup_{x_N \to +\infty} u(x', x_N) > 0$.
* `cNPlus`, `gammaPlus`, `lemma_T49_1`: the half-space radial characteristic function
  $c_N^+(\gamma)$ and its unique positive root $\gamma^+ \in (\tilde{\gamma}, \infty)$.
* `halfSpaceRadialBar`, `prop_T49_2`, `remark_T49_3`: the truncated radial barrier
  $u_\gamma(x) = \mathbf{1}_{\mathbb{R}^N_+}(x) v_\gamma(x)$ on
  $\mathbb{R}^N_+ \setminus B_R(0)$ ($R = \sqrt{N/(N-1)}$) and its discontinuous translated
  supersolutions for $p > 1 + 2s/\gamma^+$.
* `thIN`: continuous bounded positive supersolution decaying at infinity for
  $\mathcal{I}^-_N u + u^p = 0$ when $p > 1 + 2s / \gamma^+$.
* `th_singular`: global $C^{0, 2s/(1-p)}(\mathbb{R}^N) \cap C^\infty(\mathbb{R}^N_+)$ positive
  supersolutions $M (x_N)_+^{2s/(1-p)}$ for $p < -1$ and $\mathcal{I} \in \{\mathcal{I}^-_k,
  \mathcal{I}^+_N\}$.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`):
* Theorem `\ref{th1}` (`main.tex:168-177, 1307-1420`, `\eqref{eq4}`–`\eqref{eq9}`).
* Lemma `\ref{T49-1}` (`main.tex:1451-1489`, `\eqref{0701peq1}`–`\eqref{0701peq3}`).
* Proposition `\ref{T49-2}` (`main.tex:1505-1619`, `\eqref{49-1}`–`\eqref{49-6}`) and Remark
  `\ref{T49-3}` (`main.tex:1620-1645`).
* Theorem `\ref{thIN}` (`main.tex:208-217, 1647-1715`, `\eqref{030124eq1}`).
* Theorem `\ref{th-singular}` (`main.tex:243-249, 1724-1782`,
  `\eqref{1109peq1}`–`\eqref{129eq5}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Shared coordinate-frame, geometric, and Hölder/smoothness helpers -/

section SharedHelpers

private def upperCoordFrame {k N : ℕ} (hkN : k ≤ N) :
    TauCeti.finiteOrthonormalFrame ℝ k N :=
  let idx : Fin k → Fin N := fun i ↦ ⟨N - k + i.1, by omega⟩
  mkFrame (fun i ↦ EuclideanSpace.single (idx i) 1)
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).comp idx fun i j h ↦ by
      ext; have hv : N - k + i.1 = N - k + j.1 := congrArg Fin.val h; omega)

private lemma frameVec_upperCoordFrame_last {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) :
    frameVec (upperCoordFrame hkN) ⟨k - 1, Nat.sub_lt hk₀ zero_lt_one⟩ = eLast N := by
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans hk₀ hkN)
  rw [upperCoordFrame, frameVec_mkFrame, eLast_def]
  simp only [hN, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma lastCoord_upperCoordFrame_ne {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {i : Fin k} (hi : i ≠ ⟨k - 1, Nat.sub_lt hk₀ zero_lt_one⟩) :
    lastCoord (frameVec (upperCoordFrame hkN) i) = 0 := by
  have hiv : i.1 ≠ k - 1 := fun h ↦ hi (Fin.ext h)
  rw [upperCoordFrame, frameVec_mkFrame, lastCoord_apply (by omega : 0 < N)]
  dsimp only; rw [EuclideanSpace.single, PiLp.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by
    have hv : N - 1 = N - k + i.1 := congrArg Fin.val h; have := i.2; omega

private lemma frameSumOp_upperCoordFrame_eq_eLast {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    (s : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    frameSumOp s (upperCoordFrame hkN) (fun y ↦ φ (lastCoord y)) x =
      dirFracOp s (eLast N) (fun y ↦ φ (lastCoord y)) x := by
  rw [frameSumOp_def]
  let i₀ : Fin k := ⟨k - 1, Nat.sub_lt hk₀ zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    frameVec_upperCoordFrame_last hk₀ hkN,
    Finset.sum_congr rfl fun i hi ↦ dirFracOp_comp_lastCoord_eq_zero s
      (lastCoord_upperCoordFrame_ne hk₀ hkN (Finset.mem_erase.1 hi).1) φ x,
    Finset.sum_const_zero, add_zero]

private lemma lastCoord_standardFrame_eq_zero {k N : ℕ} (hkN : k < N) (i : Fin k) :
    lastCoord (frameVec (TauCeti.finiteOrthonormalFrame.standard ℝ hkN.le) i) = 0 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hkN
  rw [lastCoord_apply hN, frameVec_def]
  change (TauCeti.finiteOrthonormalFrame.standard ℝ hkN.le :
    Fin k → Fin N → ℝ) i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = 0
  rw [TauCeti.finiteOrthonormalFrame.coe_standard]
  exact Pi.single_eq_of_ne
    (fun h ↦ by have hv : N - 1 = i.1 := congrArg Fin.val h; have := i.2; omega) 1

private lemma exists_onb_of_frame {N : ℕ} (hN : 0 < N)
    (ξ : TauCeti.finiteOrthonormalFrame ℝ N N) :
    ∃ b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)), ⇑b = frameVec ξ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank (frameVec_orthonormal ξ).linearIndependent
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).toOrthonormalBasis
    (by simpa using frameVec_orthonormal ξ), ?_⟩
  ext i; simp

private lemma exists_frame_lastCoord_ge {N : ℕ} (hN : 0 < N) {x : EuclideanSpace ℝ (Fin N)}
    (hxn : 0 < ‖x‖) (ξ : TauCeti.finiteOrthonormalFrame ℝ N N)
    (hinner : ∀ i : Fin N, inner ℝ x (frameVec ξ i) = ‖x‖ / Real.sqrt N) :
    ∃ i₀ : Fin N, lastCoord x / (‖x‖ * Real.sqrt N) ≤ lastCoord (frameVec ξ i₀) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
  obtain ⟨b, hb_eq⟩ := exists_onb_of_frame hN ξ
  have hlast_sum :
      ∑ i : Fin N, lastCoord (frameVec ξ i) = Real.sqrt N * (lastCoord x / ‖x‖) := by
    have hlc : lastCoord x = ∑ i : Fin N, (‖x‖ / Real.sqrt N) * lastCoord (frameVec ξ i) := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [← lastCoordCLM_apply, map_sum, map_smul, smul_eq_mul, b.repr_apply_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hb_eq i, real_inner_comm, hinner i]
    rw [hlc, ← Finset.mul_sum]; field_simp [hxn.ne', hsqN.ne']
  by_contra hno; push Not at hno
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hno i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlast_sum] at hsum_lt
  have heq : (N : ℝ) * (lastCoord x / (‖x‖ * Real.sqrt N)) =
      Real.sqrt N * (lastCoord x / ‖x‖) := by
    field_simp [hxn.ne', hsqN.ne']; ring_nf; rw [Real.sq_sqrt hN_pos.le]; ring
  linarith

private lemma le_norm_add_smul_eLast {N : ℕ} (hN : 0 < N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) {R : ℝ} (hR : 0 ≤ R) : R ≤ ‖x + R • eLast N‖ := by
  have hx_lc : 0 < lastCoord x := mem_halfSpacePos_iff.1 hx
  have hsq : R ^ 2 ≤ ‖x + R • eLast N‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hR, norm_eLast hN, mul_one,
      real_inner_smul_right, inner_eLast hN]
    nlinarith [norm_nonneg x]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma setIntegral_Ioi_nonpos {f : ℝ → ℝ} (hf : ∀ τ ∈ Ioi (0 : ℝ), f τ ≤ 0) :
    ∫ τ in Ioi (0 : ℝ), f τ ≤ 0 := by
  rw [← neg_nonneg, ← integral_neg]
  exact setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ neg_nonneg.2 (hf τ hτ)

private lemma patchOnBall_hasQuadDiffAt {N : ℕ} {s : ℝ} {u φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpace s u) {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) (hφ0 : φ x₀ = u x₀)
    (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) :
    MemGrowthSpace s (patchOnBall u φ x₀ r) ∧
    (∃ r₀ M₀, HasQuadDiffAt (patchOnBall u φ x₀ r) x₀ r₀ M₀) ∧
    (∀ y, patchOnBall u φ x₀ r y ≤ u y) ∧ patchOnBall u φ x₀ r x₀ = u x₀ := by
  have hψ_at : ContDiffAt ℝ 2 (patchOnBall u φ x₀ r) x₀ :=
    ((hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
      (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr))
        fun _ hy ↦ patchOnBall_of_mem u φ hy)
  refine ⟨hu.patchOnBall hr hφ.continuousOn, hasQuadDiffAt_of_contDiffAt hψ_at, fun y ↦ ?_,
    by rw [patchOnBall_of_mem u φ (mem_ball_self hr), hφ0]⟩
  by_cases hy : y ∈ Metric.ball x₀ r
  · exact (patchOnBall_of_mem u φ hy).trans_le (hφle y hy)
  · exact (patchOnBall_of_notMem u φ hy).le

private lemma holderWith_of_rpow_le {N : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (h : ∀ x y, |u x - u y| ≤ C * ‖x - y‖ ^ μ) :
    HolderWith (Real.toNNReal C) (Real.toNNReal μ) u := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hμ,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hμ]
  change ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal C * ENNReal.ofReal (‖x - y‖ ^ μ)
  rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (h x y)

private lemma rpow_abs_diff_le_of_le_one {μ a b : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a ^ μ - b ^ μ| ≤ |a - b| ^ μ := by
  rcases eq_or_lt_of_le hμ₀ with rfl | hμ_pos
  · simp [Real.rpow_zero]
  wlog hab : b ≤ a generalizing a b with h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact h hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hμ_pos.le)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hμ_pos.le hμ₁
  rw [sub_add_cancel] at hadd; linarith

private lemma holderWith_halfSpacePow {N : ℕ} {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    HolderWith 1 (Real.toNNReal μ) (halfSpacePow (N := N) μ) := by
  simpa only [Real.toNNReal_one] using holderWith_of_rpow_le zero_le_one hμ₀
    (u := halfSpacePow (N := N) μ) fun x y ↦ by
    rw [one_mul, halfSpacePow_def, halfSpacePow_def]
    have h1 := rpow_abs_diff_le_of_le_one hμ₀ hμ₁
      (le_max_right (lastCoord x) 0) (le_max_right (lastCoord y) 0)
    have hmax : |max (lastCoord x) 0 - max (lastCoord y) 0| ≤ |lastCoord x - lastCoord y| :=
      abs_max_sub_max_le_abs (lastCoord x) (lastCoord y) (0 : ℝ)
    have hcoord : |lastCoord x - lastCoord y| ≤ ‖x - y‖ := by
      rw [← lastCoord_sub]; exact abs_lastCoord_le_norm (x - y)
    exact h1.trans (Real.rpow_le_rpow (abs_nonneg _) (hmax.trans hcoord) hμ₀)

private lemma contDiffOn_halfSpacePow {N : ℕ} (μ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (halfSpacePow (N := N) μ) (halfSpacePos N) := fun x hx ↦ by
  have hclm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord y) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord y) = lastCoordCLM N from
      funext fun y ↦ (lastCoordCLM_apply y).symm]
    exact (lastCoordCLM N).contDiff.contDiffAt
  exact ((hclm.rpow_const_of_ne (p := μ) (mem_halfSpacePos_iff.1 hx).ne').congr_of_eventuallyEq
    (Eventually.mono ((isOpen_halfSpacePos N).mem_nhds hx)
      fun _ hy ↦ halfSpacePow_of_mem μ hy)).contDiffWithinAt

end SharedHelpers

/-! ### Periodic 1D-torsion comb supersolution (`th1`) -/

section CombBumpAndTh1

private def combBump1D (s ε t : ℝ) : ℝ :=
  if 0 ≤ t then torsion1DBump s ε (Nat.floor t) t else 0

/-- Periodic 1D-torsion comb function
$u_\varepsilon(x) = \sum_{n=0}^\infty (\varepsilon^2 - (x_N - n - \varepsilon)^2)_+^s$. -/
@[expose] def combBump (s ε : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if 0 ≤ lastCoord x then torsion1DBump s ε (Nat.floor (lastCoord x)) (lastCoord x) else 0

theorem combBump_def (s ε : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    combBump s ε x =
      if 0 ≤ lastCoord x then torsion1DBump s ε (Nat.floor (lastCoord x)) (lastCoord x)
      else 0 := rfl

private lemma combBump_eq_comp_1D (s ε : ℝ) {N : ℕ} :
    combBump s ε (N := N) = fun x ↦ combBump1D s ε (lastCoord x) := rfl

theorem combBump_nonneg (s ε : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ combBump s ε x := by
  rw [combBump_def]; split_ifs; exacts [torsion1DBump_nonneg s ε _ _, le_rfl]

theorem combBump_le {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) : combBump s ε x ≤ ε ^ (2 * s) := by
  rw [combBump_def]; split_ifs; exacts [torsion1DBump_le hs hε, Real.rpow_nonneg hε _]

theorem combBump_eq_zero_of_notMem {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) {N : ℕ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ halfSpacePos N) : combBump s ε x = 0 := by
  have hx0 : lastCoord x ≤ 0 := not_lt.1 (mem_halfSpacePos_iff.not.1 hx)
  rw [combBump_def]; split_ifs with hnn
  · rw [le_antisymm hx0 hnn, Nat.floor_zero, Nat.cast_zero]
    exact torsion1DBump_eq_zero_of_notMem hs hε (fun h ↦ lt_irrefl 0 h.1)
  · rfl

theorem combBump_eq_tsum {s ε : ℝ} (hs : 0 < s) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) :
    combBump s ε x = ∑' n : ℕ, torsion1DBump s ε n (lastCoord x) := by
  rw [combBump_def]; split_ifs with hnn
  · set m : ℕ := Nat.floor (lastCoord x)
    have hm_le : (m : ℝ) ≤ lastCoord x := Nat.floor_le hnn
    have hm_lt : lastCoord x < (m : ℝ) + 1 := Nat.lt_floor_add_one (lastCoord x)
    refine (tsum_eq_single m fun n hn ↦ torsion1DBump_eq_zero_of_notMem hs hε₀ fun h ↦ ?_).symm
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · linarith [(by exact_mod_cast hlt : (n : ℝ) + 1 ≤ m), h.2]
    · linarith [(by exact_mod_cast hgt : (m : ℝ) + 1 ≤ n), h.1]
  · have hlt : lastCoord x < 0 := not_le.1 hnn
    simp only [fun n : ℕ ↦ torsion1DBump_eq_zero_of_notMem (s := s) (ε := ε) (n := n) hs hε₀
      (fun h ↦ by linarith [h.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]), tsum_zero]

private lemma combBump_eq_torsion1DBump_on_Ioo {s ε : ℝ} (hs : 0 < s) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) (m : ℕ) {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : lastCoord x ∈ Ioo ((m : ℝ) - 1 + 2 * ε) (m + 1)) :
    combBump s ε x = torsion1DBump s ε m (lastCoord x) := by
  rw [combBump_eq_tsum hs hε₀ hε₁]
  refine tsum_eq_single m fun n hn ↦ torsion1DBump_eq_zero_of_notMem hs hε₀ fun h ↦ ?_
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · linarith [(by exact_mod_cast hlt : (n : ℝ) + 1 ≤ m), h.2, hx.1]
  · linarith [(by exact_mod_cast hgt : (m : ℝ) + 1 ≤ n), h.1, hx.2]

private lemma torsion1DBump_le_holder_of_notMem {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (hε₀ : 0 ≤ ε) {t y : ℝ} (ht : 0 ≤ t)
    (hy : y ∉ Ioo ((Nat.floor t : ℝ)) (Nat.floor t + 2 * ε)) :
    torsion1DBump s ε (Nat.floor t) t ≤ (2 * ε) ^ s * |t - y| ^ s := by
  set n : ℕ := Nat.floor t; have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  by_cases htn : t < (n : ℝ) + 2 * ε
  · have hbd : ∀ z : ℝ, torsion1DBump s ε n z = 0 → |t - z| ≤ |t - y| →
        torsion1DBump s ε n t ≤ (2 * ε) ^ s * |t - y| ^ s := fun z hz hdist ↦ by
      rw [← abs_of_nonneg (torsion1DBump_nonneg s ε n t),
        ← sub_zero (torsion1DBump s ε n t), ← hz]
      exact (torsion1DBump_holder hs₀.le hs₁ hε₀ t z).trans (by gcongr)
    rcases not_and_or.1 hy with hyl | hyr
    · refine hbd n (torsion1DBump_eq_zero_of_notMem hs₀ hε₀ (fun h ↦ lt_irrefl _ h.1)) ?_
      rw [abs_of_nonneg (sub_nonneg.2 hn_le), abs_of_nonneg (by linarith [not_lt.1 hyl])]
      linarith [not_lt.1 hyl]
    · refine hbd (n + 2 * ε)
        (torsion1DBump_eq_zero_of_notMem hs₀ hε₀ (fun h ↦ lt_irrefl _ h.2)) ?_
      rw [abs_sub_comm t, abs_of_nonneg (by linarith), abs_sub_comm t,
        abs_of_nonneg (by linarith [not_lt.1 hyr])]; linarith [not_lt.1 hyr]
  · rw [torsion1DBump_eq_zero_of_notMem hs₀ hε₀ (fun h ↦ htn h.2)]; positivity

private lemma combBump_1D_holder {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) (t₁ t₂ : ℝ) :
    |combBump1D s ε t₁ - combBump1D s ε t₂| ≤ (2 * ε) ^ s * |t₁ - t₂| ^ s := by
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂ with h
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact h t₂ t₁ (le_of_not_ge h12)
  have hf_nn : ∀ t : ℝ, 0 ≤ combBump1D s ε t := fun t ↦ by
    dsimp only [combBump1D]; split_ifs; exacts [torsion1DBump_nonneg s ε _ _, le_rfl]
  by_cases hb0 : 0 ≤ t₂
  · by_cases ha0 : 0 ≤ t₁
    · by_cases hmn : Nat.floor t₁ = Nat.floor t₂
      · dsimp only [combBump1D]
        rw [ite_eq_left_iff.mpr (absurd ha0), ite_eq_left_iff.mpr (absurd hb0), hmn]
        exact torsion1DBump_holder hs₀.le hs₁ hε₀ t₁ t₂
      · have hm1_le : (Nat.floor t₁ : ℝ) + 1 ≤ Nat.floor t₂ := by
          exact_mod_cast lt_of_le_of_ne (Nat.floor_mono h12) hmn
        have ha_bd : combBump1D s ε t₁ ≤ (2 * ε) ^ s * |t₁ - t₂| ^ s := by
          dsimp only [combBump1D]; rw [ite_eq_left_iff.mpr (absurd ha0)]
          exact torsion1DBump_le_holder_of_notMem hs₀ hs₁ hε₀ ha0
            (fun h ↦ by linarith [h.2, Nat.floor_le hb0])
        have hb_bd : combBump1D s ε t₂ ≤ (2 * ε) ^ s * |t₁ - t₂| ^ s := by
          dsimp only [combBump1D]; rw [ite_eq_left_iff.mpr (absurd hb0), abs_sub_comm t₁ t₂]
          exact torsion1DBump_le_holder_of_notMem hs₀ hs₁ hε₀ hb0
            (fun h ↦ by linarith [h.1, Nat.lt_floor_add_one t₁])
        rw [abs_sub_le_iff]; constructor <;> linarith [hf_nn t₁, hf_nn t₂]
    · rw [show combBump1D s ε t₁ = 0 by
          dsimp only [combBump1D]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
        zero_sub, abs_neg, abs_of_nonneg (hf_nn t₂)]
      dsimp only [combBump1D]; rw [ite_eq_left_iff.mpr (absurd hb0), abs_sub_comm t₁ t₂]
      exact torsion1DBump_le_holder_of_notMem hs₀ hs₁ hε₀ hb0
        (fun h ↦ by linarith [h.1, (Nat.cast_nonneg (Nat.floor t₂) : (0 : ℝ) ≤ Nat.floor t₂)])
  · have ha0 : ¬ 0 ≤ t₁ := fun h ↦ hb0 (h.trans h12)
    dsimp only [combBump1D]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), sub_self, abs_zero]; positivity

theorem holderWith_combBump {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) {N : ℕ} :
    HolderWith (Real.toNNReal ((2 * ε) ^ s)) (Real.toNNReal s) (combBump s ε (N := N)) :=
  holderWith_of_rpow_le (by positivity) hs₀.le fun x y ↦
    (combBump_1D_holder hs₀ hs₁ hε₀ hε₁ (lastCoord x) (lastCoord y)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
        (by rw [← lastCoord_sub]; exact abs_lastCoord_le_norm (x - y)) hs₀.le) (by positivity))

theorem continuous_combBump {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) {N : ℕ} : Continuous (combBump s ε (N := N)) :=
  (holderWith_combBump hs₀ hs₁ hε₀ hε₁).continuous (Real.toNNReal_pos.2 hs₀)

theorem memGrowthSpace_combBump {N : ℕ} {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) : MemGrowthSpace s (combBump s ε (N := N)) :=
  MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N)
    (continuous_combBump hs₀ hs₁.le hε₀ hε₁).measurable
    (fun x ↦ by rw [abs_of_nonneg (combBump_nonneg s ε x)]; exact combBump_le hs₀.le hε₀ x)

private lemma dirFracOp_eLast_combBump_le {N : ℕ} (hN : 0 < N) {s ε : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (m : ℕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : lastCoord x ∈ Ioo (m : ℝ) (m + 2 * ε)) :
    dirFracOp s (eLast N) (combBump s ε) x ≤
      -(fracConst s * ProbabilityTheory.beta (1 - s) s) +
        fracConst s * ((1 - 2 * ε) ^ (-2 * s) / s) * ε ^ (2 * s) := by
  let vm : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ torsion1DBump s ε m (lastCoord y)
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ combBump s ε y - vm y
  have hvm_mem : MemGrowthSpace s vm :=
    (memGrowthSpace_torsion1DBump hs₀ hs₁ hε₀.le (m : ℝ)).mono (subset_univ _)
  have hw_mem : MemGrowthSpace s w := by
    rw [show w = combBump s ε (N := N) + (-vm) from funext fun y ↦ sub_eq_add_neg _ _]
    exact (memGrowthSpace_combBump hs₀ hs₁ hε₀.le hε₁).add hvm_mem.neg
  have hx_open : lastCoord x ∈ Ioo ((m : ℝ) - 1 + 2 * ε) (m + 1) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hvm_c2 : ContDiffAt ℝ 2 vm x := contDiffAt_torsion1DBump_coord s ε m hx
  have hu_c2 : ContDiffAt ℝ 2 (combBump s ε (N := N)) x := hvm_c2.congr_of_eventuallyEq
    (Eventually.mono ((isOpen_Ioo.preimage (continuous_lastCoord N)).mem_nhds hx_open)
      fun _ hy ↦ combBump_eq_torsion1DBump_on_Ioo hs₀ hε₀.le hε₁ m hy)
  obtain ⟨_, _, hqvm⟩ := hasQuadDiffAt_of_contDiffAt hvm_c2
  obtain ⟨_, _, hqw⟩ := hasQuadDiffAt_of_contDiffAt (hu_c2.sub hvm_c2)
  have hx_hp : x ∈ halfSpacePos N := by
    rw [mem_halfSpacePos_iff]; exact lt_of_le_of_lt (Nat.cast_nonneg m) hx.1
  have hadd : dirFracOp s (eLast N) (combBump s ε) x =
      dirFracOp s (eLast N) vm x + dirFracOp s (eLast N) w x := by
    rw [show combBump s ε (N := N) = vm + w from funext fun y ↦ (add_sub_cancel _ _).symm]
    exact dirFracOp_add hs₀ hs₁ hvm_mem hw_mem hx_hp hqvm hqw (norm_eLast hN)
  have hw_le : ∀ y, w y ≤ ε ^ (2 * s) := fun y ↦ by
    dsimp only [w]
    linarith [combBump_le hs₀.le hε₀.le y, torsion1DBump_nonneg s ε m (lastCoord y)]
  have hwx : w x = 0 := by
    dsimp only [w]; rw [combBump_eq_torsion1DBump_on_Ioo hs₀ hε₀.le hε₁ m hx_open, sub_self]
  have hw_int := integrableOn_secondDiffIntegrand hs₀ hs₁ hw_mem hx_hp hqw (norm_eLast hN)
  have h12e : 0 < 1 - 2 * ε := by linarith
  have hw_bound : dirFracOp s (eLast N) w x ≤
      fracConst s * ((1 - 2 * ε) ^ (-2 * s) / s) * ε ^ (2 * s) := by
    rw [dirFracOp_def, integral_Ioi_split h12e.le hw_int,
      setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioo (fun τ hτ ↦ by
        have hxp : lastCoord (x + τ • eLast N) ∈ Ioo ((m : ℝ) - 1 + 2 * ε) (m + 1) := by
          rw [lastCoord_add, lastCoord_smul, lastCoord_eLast hN, mul_one]
          exact ⟨by linarith [hx.1, hτ.1], by linarith [hx.2, hτ.2]⟩
        have hxm : lastCoord (x - τ • eLast N) ∈ Ioo ((m : ℝ) - 1 + 2 * ε) (m + 1) := by
          rw [lastCoord_sub, lastCoord_smul, lastCoord_eLast hN, mul_one]
          exact ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.1]⟩
        rw [secondDiffIntegrand_def]; dsimp only [w]
        rw [combBump_eq_torsion1DBump_on_Ioo hs₀ hε₀.le hε₁ m hxp, sub_self,
          combBump_eq_torsion1DBump_on_Ioo hs₀ hε₀.le hε₁ m hxm, sub_self,
          show combBump s ε x - vm x = 0 from hwx]; norm_num), integral_zero, zero_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((setIntegral_mono_on
      (g := fun τ : ℝ ↦ (2 * ε ^ (2 * s)) * τ ^ (-1 - 2 * s))
      (hw_int.mono_set (Ioi_subset_Ioi h12e.le))
      ((integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) h12e).const_mul _)
      measurableSet_Ioi fun τ (hτ : 1 - 2 * ε < τ) ↦ by
        have hτ0 : 0 < τ := h12e.trans hτ
        rw [secondDiffIntegrand_def, hwx, mul_zero, sub_zero, div_eq_mul_inv,
          ← Real.rpow_neg hτ0.le, show -(1 + 2 * s) = -1 - 2 * s by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith [hw_le (x + τ • eLast N), hw_le (x - τ • eLast N)])
          (Real.rpow_nonneg hτ0.le _)).trans_eq (by
      rw [integral_const_mul, integral_Ioi_rpow_neg_sub_one h12e (by linarith),
        show -(2 * s) = -2 * s by ring]; field_simp [hs₀.ne'])) (fracConst_pos hs₀ hs₁).le
  linarith [hadd, (dirFracOp_torsion1D_coord hN hs₀ hs₁ hε₀ (m : ℝ) hx).1, hw_bound]

private lemma th1_case1 {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k < N) {s p ε : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 0 < p) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hε_2s : ε ^ (2 * s) ≤ s * ProbabilityTheory.beta (1 - s) s / 8)
    (hε_2sp : ε ^ (2 * s * p) ≤ fracConst s * ProbabilityTheory.beta (1 - s) s / 2)
    (h12e : 1 / 2 ≤ 1 - 2 * ε) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ halfSpacePos N)
    {r : ℝ} (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) (hφ0 : φ x₀ = combBump s ε x₀)
    (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ combBump s ε x)
    (m : ℕ) (hx_in : lastCoord x₀ ∈ Ioo (m : ℝ) (m + 2 * ε)) :
    truncFracOp (.min k) s (patchOnBall (combBump s ε) φ x₀ r) x₀ +
      (combBump s ε x₀) ^ p ≤ 0 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hkN
  let u := combBump s ε (N := N)
  have hu_mem := memGrowthSpace_combBump (N := N) hs₀ hs₁ hε₀.le hε₁
  obtain ⟨hψ_mem, ⟨_, _, hqψ⟩, hψ_le, hψ0⟩ := patchOnBall_hasQuadDiffAt hu_mem hr hφ hφ0 hφle
  obtain ⟨_, _, hqu⟩ := hasQuadDiffAt_of_contDiffAt
    ((contDiffAt_torsion1DBump_coord s ε m hx_in).congr_of_eventuallyEq
      (Eventually.mono ((isOpen_Ioo.preimage (continuous_lastCoord N)).mem_nhds
        ⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩)
        fun _ hy ↦ combBump_eq_torsion1DBump_on_Ioo hs₀ hε₀.le hε₁ m hy))
  have hmono := truncFracOp_mono_at (.min k) hkN.le hs₀ hs₁ hψ_mem hu_mem hx₀ hqψ hqu hψ_le hψ0
  have hop_le : truncFracOp (.min k) s u x₀ ≤ dirFracOp s (eLast N) u x₀ := by
    rw [truncFracOp_min,
      show u = fun y ↦ combBump1D s ε (lastCoord y) from combBump_eq_comp_1D s ε,
      ← frameSumOp_upperCoordFrame_eq_eLast hk₀ hkN.le]
    exact truncFracOpMin_le_frameSumOp hs₀ hs₁ hu_mem hx₀ hqu (upperCoordFrame hkN.le)
  have h12e_pow : (1 - 2 * ε) ^ (-2 * s) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h12e (by linarith)).trans ?_
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-2 * s) = 2 * s by ring]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : 2 * s ≤ (2 : ℝ))).trans_eq (by norm_num)
  have hCs := (fracConst_pos hs₀ hs₁).le
  have htail_bd : fracConst s * ((1 - 2 * ε) ^ (-2 * s) / s) * ε ^ (2 * s) ≤
      fracConst s * ProbabilityTheory.beta (1 - s) s / 2 :=
    calc fracConst s * ((1 - 2 * ε) ^ (-2 * s) / s) * ε ^ (2 * s)
        ≤ fracConst s * (4 / s) * (s * ProbabilityTheory.beta (1 - s) s / 8) := by gcongr
      _ = fracConst s * ProbabilityTheory.beta (1 - s) s / 2 := by field_simp [hs₀.ne']; ring
  have hu_pow : (u x₀) ^ p ≤ fracConst s * ProbabilityTheory.beta (1 - s) s / 2 :=
    (Real.rpow_le_rpow (combBump_nonneg s ε x₀) (combBump_le hs₀.le hε₀.le x₀) hp.le).trans
      (by rw [← Real.rpow_mul hε₀.le]; exact hε_2sp)
  linarith [dirFracOp_eLast_combBump_le hN hs₀ hs₁ hε₀ hε₁ m hx_in]

private lemma th1_case_zero {k N : ℕ} (hkN : k < N) {s p ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 0 < p) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ halfSpacePos N) {r : ℝ} (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) (hφ0 : φ x₀ = combBump s ε x₀)
    (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ combBump s ε x) (hux0 : combBump s ε x₀ = 0) :
    truncFracOp (.min k) s (patchOnBall (combBump s ε) φ x₀ r) x₀ +
      (combBump s ε x₀) ^ p ≤ 0 := by
  let u := combBump s ε (N := N); let ψ := patchOnBall u φ x₀ r
  obtain ⟨hψ_mem, ⟨_, _, hqψ⟩, hψ_le, hψ0⟩ := patchOnBall_hasQuadDiffAt
    (memGrowthSpace_combBump (N := N) hs₀ hs₁ hε₀ hε₁) hr hφ hφ0 hφle
  let ξ₀ := TauCeti.finiteOrthonormalFrame.standard ℝ hkN.le
  rw [hux0, Real.zero_rpow hp.ne', add_zero]
  refine (by rw [truncFracOp_min]; exact truncFracOpMin_le_frameSumOp hs₀ hs₁ hψ_mem hx₀ hqψ ξ₀ :
    truncFracOp (.min k) s ψ x₀ ≤ frameSumOp s ξ₀ ψ x₀).trans ?_
  rw [frameSumOp_def]; refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [dirFracOp_def]
  refine mul_nonpos_of_nonneg_of_nonpos (fracConst_pos hs₀ hs₁).le
    (setIntegral_Ioi_nonpos fun τ (hτ : 0 < τ) ↦ ?_)
  have hupm : ∀ σ : ℝ, u (x₀ + σ • frameVec ξ₀ i) = 0 := fun σ ↦ by
    dsimp only [u] at hux0 ⊢
    rw [combBump_def, lastCoord_add, lastCoord_smul, lastCoord_standardFrame_eq_zero hkN i,
      mul_zero, add_zero]; rwa [combBump_def] at hux0
  rw [secondDiffIntegrand_def, show ψ x₀ = 0 from hψ0.trans hux0, mul_zero, sub_zero]
  have h1 : ψ (x₀ + τ • frameVec ξ₀ i) ≤ 0 := (hψ_le _).trans (hupm τ).le
  have h2 : ψ (x₀ - τ • frameVec ξ₀ i) ≤ 0 :=
    (hψ_le _).trans (by rw [sub_eq_add_neg, ← neg_smul]; exact (hupm (-τ)).le)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hτ.le _)

/-- For $1 \le k < N$, $s \in (0, 1)$, and $p > 0$, there exists a bounded nonnegative
$C^{0, s}(\mathbb{R}^N)$ viscosity supersolution $u$ of $\mathcal{I}^-_k u + u^p = 0$ in
$\mathbb{R}^N_+$ vanishing outside $\mathbb{R}^N_+$ with uniform
$\limsup_{x_N \to +\infty} u(x', x_N) = L > 0$. -/
theorem th1 {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k < N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 0 < p) :
    ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (C : ℝ≥0),
      HolderWith C (Real.toNNReal s) u ∧ (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 ≤ u x) ∧
      IsHalfSpacePowSupersol (.min k) s p u ∧ (∀ x ∉ halfSpacePos N, u x = 0) ∧
      ∃ L > 0, (∀ x, u x ≤ L) ∧ ∀ M : ℝ, ∃ t > M, ∀ x, lastCoord x = t → u x = L := by
  set B : ℝ := ProbabilityTheory.beta (1 - s) s
  have hB : 0 < B := ProbabilityTheory.beta_pos (sub_pos.2 hs₁) hs₀
  set Cs : ℝ := fracConst s; have hCs : 0 < Cs := fracConst_pos hs₀ hs₁
  let ε : ℝ := min (1 / 4)
    (min ((s * B / 8) ^ (1 / (2 * s))) ((Cs * B / 2) ^ (1 / (2 * s * p))))
  have hε_pos : 0 < ε := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_2s : ε ^ (2 * s) ≤ s * B / 8 := (Real.rpow_le_rpow hε_pos.le
    ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)).trans_eq (by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one])
  have hε_2sp : ε ^ (2 * s * p) ≤ Cs * B / 2 := (Real.rpow_le_rpow hε_pos.le
    ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans_eq (by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one])
  let u : EuclideanSpace ℝ (Fin N) → ℝ := combBump s ε
  refine ⟨u, Real.toNNReal ((2 * ε) ^ s), holderWith_combBump hs₀ hs₁.le hε_pos.le hε_half,
    ⟨ε ^ (2 * s), fun x ↦ by
      rw [abs_of_nonneg (combBump_nonneg s ε x)]; exact combBump_le hs₀.le hε_pos.le x⟩,
    fun x ↦ combBump_nonneg s ε x,
    ⟨⟨memGrowthSpace_combBump hs₀ hs₁ hε_pos.le hε_half,
      (continuous_combBump hs₀ hs₁.le hε_pos.le hε_half).lowerSemicontinuous.lowerSemicontinuousOn
        _, ?_⟩, fun x _ ↦ combBump_nonneg s ε x⟩,
    fun x hx ↦ combBump_eq_zero_of_notMem hs₀ hε_pos.le hx,
    ε ^ (2 * s), Real.rpow_pos_of_pos hε_pos _, fun x ↦ combBump_le hs₀.le hε_pos.le x,
    fun M ↦ ?_⟩
  · intro x₀ hx₀ r hr _ φ hφ hφ0 hφle
    have hx₀_pos : 0 < lastCoord x₀ := mem_halfSpacePos_iff.1 hx₀
    set m : ℕ := Nat.floor (lastCoord x₀)
    by_cases hin : lastCoord x₀ ∈ Ioo (m : ℝ) (m + 2 * ε)
    · exact th1_case1 hk₀ hkN hs₀ hs₁ hp hε_pos hε_half hε_2s hε_2sp
        (by linarith [show ε ≤ 1 / 4 from min_le_left _ _]) hx₀ hr hφ hφ0 hφle m hin
    · have hux0 : u x₀ = 0 := by
        dsimp only [u]; rw [combBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx₀_pos.le h)]
        exact torsion1DBump_eq_zero_of_notMem hs₀ hε_pos.le hin
      exact th1_case_zero hkN hs₀ hs₁ hp hε_pos.le hε_half hx₀ hr hφ hφ0 hφle hux0
  · obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
    refine ⟨(n : ℝ) + ε, lt_of_le_of_lt (le_max_left M 0) (by linarith), fun x hx ↦ ?_⟩
    have hnn : 0 ≤ lastCoord x := by linarith [le_max_right M 0]
    have hfl : Nat.floor (lastCoord x) = n := (Nat.floor_eq_iff hnn).mpr ⟨by linarith, by linarith⟩
    dsimp only [u]
    rw [combBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd hnn h), hfl, hx, torsion1DBump_def,
      show ε ^ 2 - ((n : ℝ) + ε - n - ε) ^ 2 = ε ^ 2 by ring, max_eq_left (sq_nonneg ε),
      ← Real.rpow_two ε, ← Real.rpow_mul hε_pos.le, mul_comm]

end CombBumpAndTh1

/-! ### The half-space radial exponent `cNPlus` and `gammaPlus` -/

section HalfSpaceExponent

private abbrev cNPlusQuad (N : ℕ) (τ : ℝ) : ℝ := 1 + τ ^ 2 - (2 / Real.sqrt N) * τ

/-- The half-space radial characteristic function $c_N^+(\gamma)$ for $\gamma > 0$. -/
@[expose] def cNPlus (N : ℕ) (s γ : ℝ) : ℝ :=
  (N : ℝ) * cRadial N s γ -
    ∫ τ in Ioi (Real.sqrt N),
      (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) / τ ^ (1 + 2 * s)

theorem cNPlus_def (N : ℕ) (s γ : ℝ) :
    cNPlus N s γ = (N : ℝ) * cRadial N s γ -
      ∫ τ in Ioi (Real.sqrt N),
        (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) / τ ^ (1 + 2 * s) := rfl

/-- The unique positive root $\gamma^+(N, s)$ of $c_N^+(\gamma) = 0$. -/
@[expose] def gammaPlus (N : ℕ) (s : ℝ) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ 0 ≤ cNPlus N s γ}

theorem gammaPlus_def (N : ℕ) (s : ℝ) :
    gammaPlus N s = sInf {γ : ℝ | 0 < γ ∧ 0 ≤ cNPlus N s γ} := rfl

private def cNPlusTail (N : ℕ) (s γ : ℝ) : ℝ :=
  ∫ τ in Ioi (Real.sqrt N), cNPlusQuad N τ ^ (-γ / 2) / τ ^ (1 + 2 * s)

private def cNPlusTailDeriv (N : ℕ) (s γ : ℝ) : ℝ :=
  (-1 / 2) * ∫ τ in Ioi (Real.sqrt N),
    cNPlusQuad N τ ^ (-γ / 2) * Real.log (cNPlusQuad N τ) / τ ^ (1 + 2 * s)

private def cNPlusTailDeriv2 (N : ℕ) (s γ : ℝ) : ℝ :=
  (1 / 4) * ∫ τ in Ioi (Real.sqrt N),
    cNPlusQuad N τ ^ (-γ / 2) * (Real.log (cNPlusQuad N τ)) ^ 2 / τ ^ (1 + 2 * s)

private lemma one_lt_cNPlus_quad {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : Real.sqrt N < τ) :
    1 < cNPlusQuad N τ ∧ cNPlusQuad N τ ≤ 2 * τ ^ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hτ1 : 1 < τ := (Real.lt_sqrt_of_sq_lt (by norm_num; linarith)).trans hτ
  have hmul : 2 < τ * Real.sqrt N := by
    nlinarith [mul_lt_mul_of_pos_right hτ (Real.sqrt_pos.2 hNpos), Real.mul_self_sqrt hNpos.le]
  have hpos : 0 < τ * (τ * Real.sqrt N - 2) / Real.sqrt N := by positivity
  have hsub : 0 < τ ^ 2 - (2 / Real.sqrt N) * τ := by
    rwa [show τ ^ 2 - (2 / Real.sqrt N) * τ = τ * (τ * Real.sqrt N - 2) / Real.sqrt N by
      field_simp [(Real.sqrt_pos.2 hNpos).ne']]
  have hle : 0 ≤ (2 / Real.sqrt N) * τ := by positivity
  exact ⟨by dsimp [cNPlusQuad]; linarith, by dsimp [cNPlusQuad]; nlinarith [sq_nonneg τ, hτ1]⟩

private lemma cNPlusTail_kernel_bounds {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (a₀ b₀ : ℝ) (ha₀ : -s < a₀) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi (Real.sqrt N)) ∧
      ∀ γ ∈ Icc a₀ b₀, ∀ τ ∈ Ioi (Real.sqrt N),
        |cNPlusQuad N τ ^ (-γ / 2) / τ ^ (1 + 2 * s)| ≤ bound τ ∧
        |(-1 / 2) * (cNPlusQuad N τ ^ (-γ / 2) *
          Real.log (cNPlusQuad N τ)) / τ ^ (1 + 2 * s)| ≤ bound τ ∧
        |(-1 / 2) * (cNPlusQuad N τ ^ (-γ / 2) *
          (Real.log (cNPlusQuad N τ)) ^ 2) / τ ^ (1 + 2 * s)| ≤ bound τ := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  let r : ℝ := max (-a₀ / 2) 0
  have h2rs : 2 * r < s := by
    dsimp [r]; linarith [max_lt (by linarith : -a₀ / 2 < s / 2) (half_pos hs₀)]
  let δ : ℝ := s / 4
  let K : ℝ := (1 + δ⁻¹ + δ⁻¹ ^ 2) * (2 : ℝ) ^ (r + 2 * δ)
  refine ⟨fun τ : ℝ ↦ K * τ ^ (2 * r - s - 1),
    (integrableOn_Ioi_rpow_of_lt (a := 2 * r - s - 1) (by linarith) hsqN).const_mul K,
    fun γ hγ τ (hτ : Real.sqrt N < τ) ↦ ?_⟩
  have hτ0 : 0 < τ := hsqN.trans hτ
  obtain ⟨hq1, hq2⟩ := one_lt_cNPlus_quad hN hτ
  obtain ⟨h0, h1, h2⟩ := tail_rpow_log_triplet_le (u := cNPlusQuad N τ) (B := 2 * τ ^ 2)
    hq1.le hq2 ((show -γ / 2 ≤ -a₀ / 2 by linarith [hγ.1]).trans (le_max_left _ _))
    (le_max_right _ _) (by positivity : 0 < δ)
  have hK_eq : (1 + δ⁻¹ + δ⁻¹ ^ 2) * (2 * τ ^ 2) ^ (r + 2 * δ) = K * τ ^ (2 * r + s) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg τ), ← Real.rpow_natCast τ 2,
      ← Real.rpow_mul hτ0.le]; push_cast; dsimp [K, δ]; ring_nf
  have hpow : 0 < τ ^ (1 + 2 * s) := Real.rpow_pos_of_pos hτ0 _
  have hnn : 0 ≤ cNPlusQuad N τ ^ (-γ / 2) := Real.rpow_nonneg (zero_le_one.trans hq1.le) _
  have hl_nn : 0 ≤ Real.log (cNPlusQuad N τ) := Real.log_nonneg hq1.le
  rw [hK_eq] at h0 h1 h2
  have hdiv : ∀ {A : ℝ}, 0 ≤ A → A ≤ K * τ ^ (2 * r + s) →
      |A / τ ^ (1 + 2 * s)| ≤ K * τ ^ (2 * r - s - 1) := fun hAnn hA ↦ by
    rw [abs_div, abs_of_nonneg hAnn, abs_of_pos hpow]
    exact (div_le_div_of_nonneg_right hA hpow.le).trans_eq
      (by rw [mul_div_assoc, ← Real.rpow_sub hτ0]; ring_nf)
  have hdiv2 : ∀ {A : ℝ}, 0 ≤ A → A ≤ K * τ ^ (2 * r + s) →
      |(-1 / 2) * A / τ ^ (1 + 2 * s)| ≤ K * τ ^ (2 * r - s - 1) := fun {A} hAnn hA ↦ by
    rw [mul_div_assoc, abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith [hdiv hAnn hA, abs_nonneg (A / τ ^ (1 + 2 * s))]
  exact ⟨hdiv hnn h0,
    hdiv2 (mul_nonneg hnn hl_nn) (by simpa only [abs_of_nonneg hl_nn] using h1),
    hdiv2 (mul_nonneg hnn (sq_nonneg _)) (by simpa only [sq_abs] using h2)⟩

private lemma integrableOn_cNPlusTail_all {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    {γ : ℝ} (hγ : -s < γ) :
    IntegrableOn (fun τ : ℝ ↦ cNPlusQuad N τ ^ (-γ / 2) / τ ^ (1 + 2 * s)) (Ioi (Real.sqrt N)) ∧
    IntegrableOn (fun τ : ℝ ↦
      cNPlusQuad N τ ^ (-γ / 2) * Real.log (cNPlusQuad N τ) / τ ^ (1 + 2 * s))
      (Ioi (Real.sqrt N)) ∧
    IntegrableOn (fun τ : ℝ ↦
      cNPlusQuad N τ ^ (-γ / 2) * (Real.log (cNPlusQuad N τ)) ^ 2 / τ ^ (1 + 2 * s))
      (Ioi (Real.sqrt N)) := by
  obtain ⟨bound, hbd_int, hbd⟩ := cNPlusTail_kernel_bounds hN hs₀ γ γ hγ
  have hhalf : ∀ X B : ℝ, |(-1 / 2 : ℝ) * X| ≤ B → ‖X‖ ≤ 2 * B := fun X B h ↦ by
    rw [abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at h; rw [Real.norm_eq_abs]; linarith
  refine ⟨hbd_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
        (Real.norm_eq_abs _).trans_le (hbd γ ⟨le_rfl, le_rfl⟩ τ hτ).1),
    (hbd_int.const_mul 2).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
        hhalf _ _ (by simpa [mul_div_assoc] using (hbd γ ⟨le_rfl, le_rfl⟩ τ hτ).2.1)),
    (hbd_int.const_mul 2).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
        hhalf _ _ (by simpa [mul_div_assoc] using (hbd γ ⟨le_rfl, le_rfl⟩ τ hτ).2.2))⟩

private lemma hasDerivAt_cNPlusTail_pair {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    {γ₀ : ℝ} (hγ₀ : -s < γ₀) :
    HasDerivAt (cNPlusTail N s) (cNPlusTailDeriv N s γ₀) γ₀ ∧
    HasDerivAt (cNPlusTailDeriv N s) (cNPlusTailDeriv2 N s γ₀) γ₀ := by
  let a₀ : ℝ := (γ₀ + (-s)) / 2
  have hU : Ioo a₀ (γ₀ + 1) ∈ 𝓝 γ₀ :=
    isOpen_Ioo.mem_nhds ⟨by dsimp [a₀]; linarith, by linarith⟩
  obtain ⟨bound, hbd_int, hbd⟩ :=
    cNPlusTail_kernel_bounds hN hs₀ a₀ (γ₀ + 1) (by dsimp [a₀]; linarith)
  have hall := integrableOn_cNPlusTail_all hN hs₀ hγ₀
  let q := cNPlusQuad N
  have hq_pos : ∀ᵐ τ ∂volume.restrict (Ioi (Real.sqrt N)), 0 < q τ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
      zero_lt_one.trans (one_lt_cNPlus_quad hN hτ).1
  have hid : ∀ γ : ℝ, HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) γ := fun γ ↦ by
    simpa using (hasDerivAt_id' γ).neg.div_const 2
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun γ τ ↦ q τ ^ (-γ / 2) / τ ^ (1 + 2 * s))
    (F' := fun γ τ ↦ (-1 / 2) * (q τ ^ (-γ / 2) * Real.log (q τ)) / τ ^ (1 + 2 * s)) hU
    (Filter.eventually_of_mem hU fun _ _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    hall.1 (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ γ hγ ↦
      (Real.norm_eq_abs _).trans_le (hbd γ ⟨hγ.1.le, hγ.2.le⟩ τ hτ).2.1) hbd_int
    (hq_pos.mono fun τ hq γ _ ↦ (((hid γ).const_rpow hq).div_const _).congr_deriv (by ring))).2
  have h2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun γ τ ↦ q τ ^ (-γ / 2) * Real.log (q τ) / τ ^ (1 + 2 * s))
    (F' := fun γ τ ↦ (-1 / 2) * (q τ ^ (-γ / 2) * (Real.log (q τ)) ^ 2) / τ ^ (1 + 2 * s)) hU
    (Filter.eventually_of_mem hU fun _ _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    hall.2.1 (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ γ hγ ↦
      (Real.norm_eq_abs _).trans_le (hbd γ ⟨hγ.1.le, hγ.2.le⟩ τ hτ).2.2) hbd_int
    (hq_pos.mono fun τ hq γ _ ↦
      ((((hid γ).const_rpow hq).mul_const (Real.log (q τ))).div_const _).congr_deriv (by ring))).2
  refine ⟨h1.congr_deriv ?_, (h2.const_mul (-1 / 2)).congr_deriv ?_⟩
  · rw [cNPlusTailDeriv, ← integral_const_mul]; congr 1; ext τ; ring
  · rw [cNPlusTailDeriv2, ← integral_const_mul, ← integral_const_mul]; congr 1; ext τ; ring

private lemma cNPlusTailDeriv2_le_cRadialDeriv2 {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {γ : ℝ} (hγ : -s < γ) : cNPlusTailDeriv2 N s γ ≤ cRadialDeriv2 N s γ := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have ha2 : (2 / Real.sqrt N) ^ 2 ≤ 2 := by
    rw [div_pow, Real.sq_sqrt hNpos.le, div_le_iff₀ hNpos]; linarith
  have hrad_int :=
    (symmQuad_integrableOn_all (a := 2 / Real.sqrt N) (by positivity) ha2 hs₀ hs₁ hγ).2.2
  rw [cNPlusTailDeriv2, cRadialDeriv2_def]
  refine mul_le_mul_of_nonneg_left ((setIntegral_mono_on
    (integrableOn_cNPlusTail_all hN hs₀ hγ).2.2
    (hrad_int.mono_set (Ioi_subset_Ioi (Real.sqrt_nonneg _))) measurableSet_Ioi
    fun τ (hτ : Real.sqrt N < τ) ↦ div_le_div_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (by linarith [quad_ge_half ha2 τ]) _) (sq_nonneg _)))
      (Real.rpow_nonneg ((Real.sqrt_pos.2 hNpos).trans hτ).le _)).trans
    (setIntegral_mono_set hrad_int (ae_restrict_of_forall_mem measurableSet_Ioi
      fun τ (hτ : 0 < τ) ↦ div_nonneg (add_nonneg
        (mul_nonneg (Real.rpow_nonneg (by linarith [quad_ge_half ha2 τ]) _) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (by linarith [quad_ge_half ha2 (-τ)]) _) (sq_nonneg _)))
        (Real.rpow_nonneg hτ.le _)) (Eventually.of_forall (Ioi_subset_Ioi (Real.sqrt_nonneg _)))))
    (by norm_num)

theorem strictConvexOn_cNPlus {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (cNPlus N s) := by
  rw [show cNPlus N s = fun γ ↦ (N : ℝ) * cRadial N s γ - cNPlusTail N s γ from
    funext (cNPlus_def N s)]
  refine strictConvexOn_of_hasDerivAt2_pos (U := Ioi (-s)) (convex_Ici 0)
    (fun _ (hγ : 0 ≤ _) ↦ mem_Ioi.2 (by linarith))
    (fun γ hγ ↦ ((hasDerivAt_cRadial hN hs₀ hs₁ (mem_Ioi.1 hγ)).const_mul (N : ℝ)).sub
      (hasDerivAt_cNPlusTail_pair hN hs₀ (mem_Ioi.1 hγ)).1)
    (fun γ hγ ↦ ((hasDerivAt_cRadialDeriv hN hs₀ hs₁ (mem_Ioi.1 hγ)).const_mul (N : ℝ)).sub
      (hasDerivAt_cNPlusTail_pair hN hs₀ (mem_Ioi.1 hγ)).2) fun γ hγ ↦ ?_
  have hγs : -s < γ := by rw [interior_Ici] at hγ; linarith [mem_Ioi.1 hγ]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [cRadialDeriv2_pos hN hs₀ hs₁ hγs, cNPlusTailDeriv2_le_cRadialDeriv2 hN hs₀ hs₁ hγs]

/-- For $N \ge 2$ and $s \in (0, 1)$, $\gamma^+(N, s) \in (\tilde{\gamma}(N, s), \infty)$ is the
unique positive root of $c_N^+(\gamma) = 0$, with $c_N^+ < 0$ on $(0, \gamma^+)$ and $c_N^+ > 0$
on $(\gamma^+, \infty)$. -/
theorem lemma_T49_1 {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    gammaTilde N s < gammaPlus N s ∧ cNPlus N s (gammaPlus N s) = 0 ∧
    (∀ γ ∈ Ioo 0 (gammaPlus N s), cNPlus N s γ < 0) ∧
    (∀ γ, gammaPlus N s < γ → 0 < cNPlus N s γ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hconv := strictConvexOn_cNPlus hN hs₀ hs₁
  have hcont : ContinuousOn (cNPlus N s) (Set.Ici 0) := fun γ hγ ↦ by
    rw [show cNPlus N s = (fun x ↦ (N : ℝ) * cRadial N s x) - cNPlusTail N s from
      funext (cNPlus_def N s)]
    have hγs : -s < γ := by linarith [mem_Ici.1 hγ]
    exact (((hasDerivAt_cRadial hN hs₀ hs₁ hγs).const_mul _).sub
      (hasDerivAt_cNPlusTail_pair hN hs₀ hγs).1).continuousAt.continuousWithinAt
  have htail_pos : ∀ γ : ℝ, -s < γ → 0 < cNPlusTail N s γ := fun γ hγ ↦ by
    have hpos : ∀ τ ∈ Ioi (Real.sqrt N),
        0 < cNPlusQuad N τ ^ (-γ / 2) / τ ^ (1 + 2 * s) := fun τ hτ ↦
      div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_cNPlus_quad hN hτ).1) _)
        (Real.rpow_pos_of_pos (hsqN.trans hτ) _)
    rw [cNPlusTail, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ (hpos τ hτ).le)
      (integrableOn_cNPlusTail_all hN hs₀ hγ).1,
      inter_eq_right.2 fun τ hτ ↦ (hpos τ hτ).ne']
    exact isOpen_Ioi.measure_pos volume nonempty_Ioi
  have hc0 : cNPlus N s 0 < 0 := by
    rw [cNPlus_def, cRadial_zero, mul_zero, zero_sub]
    exact neg_lt_zero.2 (htail_pos 0 (neg_lt_zero.2 hs₀))
  obtain ⟨hg_pos, hg_root, _, _⟩ := gammaTilde_spec hN hs₀ hs₁
  have hgtilde_neg : cNPlus N s (gammaTilde N s) < 0 := by
    rw [cNPlus_def, hg_root, mul_zero, zero_sub]
    exact neg_lt_zero.2 (htail_pos (gammaTilde N s) (by linarith))
  have htail_le : ∀ γ : ℝ, 0 ≤ γ → cNPlusTail N s γ ≤ (Real.sqrt N) ^ (-2 * s) / (2 * s) :=
    fun γ hγ ↦ by
      rw [cNPlusTail, show (Real.sqrt N) ^ (-2 * s) / (2 * s) =
          (Real.sqrt N) ^ (-(2 * s)) / (2 * s) by ring_nf,
        ← integral_Ioi_rpow_neg_sub_one hsqN (by linarith : 0 < 2 * s)]
      refine setIntegral_mono_on (integrableOn_cNPlusTail_all hN hs₀ (by linarith)).1
        (integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) hsqN) measurableSet_Ioi
        fun τ (hτ : Real.sqrt N < τ) ↦ ?_
      have hτ0 : 0 < τ := hsqN.trans hτ
      rw [div_eq_mul_inv, ← Real.rpow_neg hτ0.le, show -(1 + 2 * s) = -1 - 2 * s by ring]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hτ0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_lt_cNPlus_quad hN hτ).1.le (by linarith))
  have htend : Tendsto (cNPlus N s) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    let B : ℝ := (Real.sqrt N) ^ (-2 * s) / (2 * s)
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 (tendsto_cRadial_atTop hN hs₀ hs₁) ((M + B) / N)
    refine ⟨max R 0, fun γ hγ ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hR γ ((le_max_left R 0).trans hγ)) hNpos.le
    rw [mul_div_cancel₀ _ hNpos.ne'] at h1
    rw [cNPlus_def]; change M ≤ (N : ℝ) * cRadial N s γ - cNPlusTail N s γ
    linarith [htail_le γ ((le_max_right R 0).trans hγ)]
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 htend 1
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc
    (le_trans (by linarith) (le_max_right R (gammaTilde N s + 1)))
    (hcont.mono (fun _ h ↦ hg_pos.le.trans h.1))
    ⟨hgtilde_neg.le, (lt_of_lt_of_le zero_lt_one (hR _ (le_max_left _ _))).le⟩
  have hr_gt : gammaTilde N s < r :=
    lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_root; exact hgtilde_neg.ne hr_root
  have hr0 : 0 < r := hg_pos.trans hr_gt
  have hlt : ∀ γ ∈ Ioo 0 r, cNPlus N s γ < 0 := fun γ hγ ↦ by
    have hc := hconv.convexOn.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hr0.le)
      (sub_nonneg.2 ((div_lt_one hr0).2 hγ.2).le) (div_pos hγ.1 hr0).le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hr0.ne', hr_root,
      add_zero] at hc
    exact hc.trans_lt (mul_neg_of_pos_of_neg (sub_pos.2 ((div_lt_one hr0).2 hγ.2)) hc0)
  have hgt : ∀ γ, r < γ → 0 < cNPlus N s γ := fun γ hγ ↦ by
    have hγ0 := hr0.trans hγ
    have ht0 := div_pos hr0 hγ0; have ht1 := sub_pos.2 ((div_lt_one hγ0).2 hγ)
    have hc := hconv.convexOn.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hγ0.le) ht1.le ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hγ0.ne', hr_root] at hc
    exact pos_of_mul_pos_right (by nlinarith [mul_pos ht1 (neg_pos.2 hc0)]) ht0.le
  rw [show gammaPlus N s = r by
    rw [gammaPlus_def]
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr0, hr_root.ge⟩)
      (le_csInf ⟨r, hr0, hr_root.ge⟩ fun γ hγ ↦ by
        by_contra hlt_r; exact absurd (hlt γ ⟨hγ.1, lt_of_not_ge hlt_r⟩) (not_lt.2 hγ.2))]
  exact ⟨hr_gt, hr_root, hlt, hgt⟩

end HalfSpaceExponent

/-! ### Half-space truncated radial barrier and superlinear existence (`thIN`) -/

section HalfSpaceRadialBarrierAndThIN

/-- The truncated radial barrier $u_\gamma(x) = \mathbf{1}_{\mathbb{R}^N_+}(x) v_\gamma(x)$. -/
@[expose] def halfSpaceRadialBar (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  by classical exact if x ∈ halfSpacePos N then radialPosFun (N := N) 1 γ x else 0

theorem halfSpaceRadialBar_def (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    halfSpaceRadialBar N γ x =
      by classical exact if x ∈ halfSpacePos N then radialPosFun (N := N) 1 γ x else 0 := rfl

@[simp]
theorem halfSpaceRadialBar_of_mem {N : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) : halfSpaceRadialBar N γ x = radialPosFun (N := N) 1 γ x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem halfSpaceRadialBar_of_notMem {N : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ halfSpacePos N) : halfSpaceRadialBar N γ x = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

theorem halfSpaceRadialBar_nonneg {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ halfSpaceRadialBar N γ x := by
  by_cases hx : x ∈ halfSpacePos N
  · rw [halfSpaceRadialBar_of_mem γ hx]; exact (radialPosFun_pos one_pos hγ x).le
  · rw [halfSpaceRadialBar_of_notMem γ hx]

theorem halfSpaceRadialBar_pos_of_mem {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N) : 0 < halfSpaceRadialBar N γ x := by
  rw [halfSpaceRadialBar_of_mem γ hx]; exact radialPosFun_pos one_pos hγ x

theorem halfSpaceRadialBar_eq_norm_rpow {N : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) (hx1 : 1 ≤ ‖x‖ ^ 2) :
    halfSpaceRadialBar N γ x = ‖x‖ ^ (-γ) := by
  rw [halfSpaceRadialBar_of_mem γ hx, radialPosFun_eq_norm_rpow hx1]

theorem memGrowthSpace_halfSpaceRadialBar {N : ℕ} {s γ : ℝ} (hs₀ : 0 < s) (hγ : 0 < γ) :
    MemGrowthSpace s (halfSpaceRadialBar N γ) := by
  obtain ⟨M, hM⟩ := exists_bound_radialPosFun (N := N) one_pos hγ
  have hmeas : Measurable (halfSpaceRadialBar N γ) := by
    rw [show halfSpaceRadialBar N γ =
        Set.indicator (halfSpacePos N) (radialPosFun (N := N) 1 γ) by
      ext x; by_cases hx : x ∈ halfSpacePos N <;> simp [hx]]
    exact (contDiff_radialPosFun (N := N) one_pos (γ := γ)).continuous.measurable.indicator
      (isOpen_halfSpacePos N).measurableSet
  exact MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hmeas fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · rw [halfSpaceRadialBar_of_mem γ hx]; exact hM x
    · rw [halfSpaceRadialBar_of_notMem γ hx, abs_zero]; exact (abs_nonneg _).trans (hM x)

theorem contDiffAt_halfSpaceRadialBar {N : ℕ} {γ : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) : ContDiffAt ℝ 2 (halfSpaceRadialBar N γ) x :=
  ((contDiff_radialPosFun (γ := γ) one_pos).of_le
    (by norm_num)).contDiffAt.congr_of_eventuallyEq
    (Eventually.mono ((isOpen_halfSpacePos N).mem_nhds hx)
      fun _ hy ↦ halfSpaceRadialBar_of_mem γ hy)

private lemma prop_T49_2_tail_val {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (s : ℝ)
    {x ξ : EuclideanSpace ℝ (Fin N)} (hxn : 0 < ‖x‖) (hξ : ‖ξ‖ = 1)
    (hinner : inner ℝ x ξ = ‖x‖ / Real.sqrt N) :
    ∫ τ in Ioi (‖x‖ * Real.sqrt N), ‖x - τ • ξ‖ ^ (-γ) / τ ^ (1 + 2 * s) =
      ‖x‖ ^ (-γ - 2 * s) * ∫ t in Ioi (Real.sqrt N),
        (1 + t ^ 2 - (2 / Real.sqrt N) * t) ^ (-γ / 2) / t ^ (1 + 2 * s) := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  have himg : (fun t : ℝ ↦ ‖x‖ * t) '' Ioi (Real.sqrt N) = Ioi (‖x‖ * Real.sqrt N) := by
    ext τ; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, he⟩ ↦ he ▸ mul_lt_mul_of_pos_left ht hxn,
      fun hτ ↦ ⟨τ / ‖x‖, (lt_div_iff₀ hxn).2 (by linarith), mul_div_cancel₀ τ hxn.ne'⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_id' t).const_mul ‖x‖).hasDerivWithinAt)
    (fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hxn.ne' h), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : Real.sqrt N < t) ↦ ?_
  have ht0 : 0 < t := hsqN.trans ht
  have hnorm_sq : ‖x - (‖x‖ * t) • ξ‖ ^ 2 = ‖x‖ ^ 2 * (1 + t ^ 2 - (2 / Real.sqrt N) * t) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hxn.le ht0.le),
      hξ, mul_one, real_inner_smul_right, hinner]; field_simp [hsqN.ne']; ring
  have hrpow_norm : ‖x - (‖x‖ * t) • ξ‖ ^ (-γ) =
      ‖x‖ ^ (-γ) * (1 + t ^ 2 - (2 / Real.sqrt N) * t) ^ (-γ / 2) := by
    rw [show ‖x - (‖x‖ * t) • ξ‖ ^ (-γ) = (‖x - (‖x‖ * t) • ξ‖ ^ 2) ^ (-γ / 2) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; push_cast; ring_nf,
      hnorm_sq, Real.mul_rpow (sq_nonneg _) (by linarith [(one_lt_cNPlus_quad hN ht).1]),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxn.le]; push_cast; ring_nf
  rw [mul_one, smul_eq_mul, abs_of_pos hxn, hrpow_norm, Real.mul_rpow hxn.le ht0.le,
    show ‖x‖ ^ (1 + 2 * s) = ‖x‖ * ‖x‖ ^ (2 * s) by rw [Real.rpow_add hxn, Real.rpow_one],
    show ‖x‖ ^ (-γ - 2 * s) = ‖x‖ ^ (-γ) / ‖x‖ ^ (2 * s) by rw [Real.rpow_sub hxn]]
  field_simp [hxn.ne', (Real.rpow_pos_of_pos hxn (2 * s)).ne',
    (Real.rpow_pos_of_pos ht0 (1 + 2 * s)).ne']

/-- For $N \ge 2$, $s \in (0, 1)$, $\gamma > 0$, and $R = \sqrt{N/(N-1)}$, the truncated radial
barrier $u_\gamma = \mathbf{1}_{\mathbb{R}^N_+} v_\gamma$ satisfies
$\mathcal{I}^-_N u_\gamma(x) \le C_s c_N^+(\gamma) u_\gamma^{1 + 2s/\gamma}(x)$ for all
$x \in \mathbb{R}^N_+ \setminus B_R(0)$. -/
theorem prop_T49_2 {N : ℕ} (hN : 2 ≤ N) {s γ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N)
    (hxR : Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) ≤ ‖x‖) :
    truncFracOpMin N s (halfSpaceRadialBar N γ) x ≤
      fracConst s * cNPlus N s γ * (halfSpaceRadialBar N γ x) ^ (1 + 2 * s / γ) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
  have hx_sq_ge : (N : ℝ) / ((N : ℝ) - 1) ≤ ‖x‖ ^ 2 :=
    (Real.sq_sqrt (div_pos hN_pos hNm1_pos).le).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg ((N : ℝ) / ((N : ℝ) - 1))]) hxR)
  have hx1_sq : 1 ≤ ‖x‖ ^ 2 := le_trans ((one_lt_div hNm1_pos).2 (by linarith)).le hx_sq_ge
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx1_sq; norm_num at hx1_sq
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
  obtain ⟨ξ, hξ_in⟩ := exists_frame_inner_eq_inv_sqrt hN1
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne'] :
      ‖‖x‖⁻¹ • x‖ = 1)
  have hinner_x : ∀ i : Fin N, inner ℝ x (frameVec ξ i) = ‖x‖ / Real.sqrt N := fun i ↦ by
    have h1 := hξ_in i; rw [real_inner_smul_left] at h1
    rw [show inner ℝ x (frameVec ξ i) = ‖x‖ * (‖x‖⁻¹ * inner ℝ x (frameVec ξ i)) by
      field_simp [hxn.ne'], h1]; ring
  have hnorm_ge1 : ∀ i : Fin N, ∀ τ : ℝ, 1 ≤ ‖x + τ • frameVec ξ i‖ ^ 2 := fun i τ ↦ by
    rw [norm_add_sq_real, norm_smul, norm_frameVec ξ i, mul_one, real_inner_smul_right,
      hinner_x i, Real.norm_eq_abs, sq_abs]
    have hsq_eq : ‖x‖ ^ 2 + 2 * (τ * (‖x‖ / Real.sqrt N)) + τ ^ 2 =
        (τ + ‖x‖ / Real.sqrt N) ^ 2 + ‖x‖ ^ 2 * (((N : ℝ) - 1) / (N : ℝ)) := by
      rw [add_sq, div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']; ring
    have hprod := mul_le_mul_of_nonneg_right hx_sq_ge (div_nonneg hNm1_pos.le hN_pos.le)
    rw [div_mul_div_cancel₀ hNm1_pos.ne', div_self hN_pos.ne'] at hprod
    linarith [hsq_eq, sq_nonneg (τ + ‖x‖ / Real.sqrt N)]
  obtain ⟨i₀, hi₀⟩ := exists_frame_lastCoord_ge hN1 hxn ξ hinner_x
  have hi₀_pos : 0 < lastCoord (frameVec ξ i₀) :=
    lt_of_lt_of_le (div_pos (mem_halfSpacePos_iff.1 hx) (mul_pos hxn hsqN)) hi₀
  let u := halfSpaceRadialBar N γ
  let v : EuclideanSpace ℝ (Fin N) → ℝ := radialPosFun (N := N) 1 γ
  have hu_mem := memGrowthSpace_halfSpaceRadialBar (N := N) hs₀ hγ
  have hv_mem := memGrowthSpace_radialPosFun (N := N) hs₀ one_pos hγ
  obtain ⟨_, _, hqu⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpaceRadialBar (γ := γ) hx)
  obtain ⟨_, _, hqv⟩ := hasQuadDiffAt_of_contDiffAt
    (((contDiff_radialPosFun (γ := γ) one_pos).of_le (by norm_num)).contDiffAt (x := x))
  have huv_le : ∀ y, u y ≤ v y := fun y ↦ by
    dsimp only [u, v]; by_cases hy : y ∈ halfSpacePos N
    · rw [halfSpaceRadialBar_of_mem γ hy]
    · rw [halfSpaceRadialBar_of_notMem γ hy]; exact (radialPosFun_pos one_pos hγ y).le
  have huv_eq : u x = v x := halfSpaceRadialBar_of_mem γ hx
  have hv_dir : ∀ i : Fin N,
      dirFracOp s (frameVec ξ i) v x = fracConst s * cRadial N s γ * ‖x‖ ^ (-γ - 2 * s) :=
    fun i ↦ by
      rw [dirFracOp_def, setIntegral_congr_fun measurableSet_Ioi (g := secondDiffIntegrand s
          (frameVec ξ i) (fun y ↦ ‖y‖ ^ (-γ)) x) fun τ _ ↦ by
            have hm : 1 ≤ ‖x - τ • frameVec ξ i‖ ^ 2 := by
              rw [sub_eq_add_neg, ← neg_smul]; exact hnorm_ge1 i (-τ)
            rw [secondDiffIntegrand_def, secondDiffIntegrand_def]; dsimp only [v]
            rw [radialPosFun_eq_norm_rpow (hnorm_ge1 i τ), radialPosFun_eq_norm_rpow hm,
              radialPosFun_eq_norm_rpow hx1_sq], ← dirFracOp_def]
      exact dirFracOp_norm_rpow_eq_cRadial hN s γ hx_ne (norm_frameVec ξ i)
        (by rw [hinner_x i, abs_of_pos (div_pos hxn hsqN)])
  let T : ℝ := ‖x‖ * Real.sqrt N; have hT_pos : 0 < T := mul_pos hxn hsqN
  have htail_sub_int : IntegrableOn (fun τ : ℝ ↦ ‖x - τ • frameVec ξ i₀‖ ^ (-γ) / τ ^ (1 + 2 * s))
      (Ioi T) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) hT_pos).mono'
      (((continuous_const.sub (continuous_id.smul continuous_const)).norm.measurable.pow_const
        _).div (measurable_id.pow_const _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : T < τ) ↦ ?_)
    have hτ0 : 0 < τ := hT_pos.trans hτ
    have h1_le : 1 ≤ ‖x - τ • frameVec ξ i₀‖ ^ 2 := by
      rw [sub_eq_add_neg, ← neg_smul]; exact hnorm_ge1 i₀ (-τ)
    have h1_norm : 1 ≤ ‖x - τ • frameVec ξ i₀‖ := by
      nlinarith [norm_nonneg (x - τ • frameVec ξ i₀)]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_pos (Real.rpow_pos_of_pos hτ0 _), div_eq_mul_inv, ← Real.rpow_neg hτ0.le,
      show -(1 + 2 * s) = -1 - 2 * s by ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hτ0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos h1_norm (by linarith))
  have hi₀_le : dirFracOp s (frameVec ξ i₀) u x ≤
      fracConst s * cRadial N s γ * ‖x‖ ^ (-γ - 2 * s) - fracConst s * ‖x‖ ^ (-γ - 2 * s) *
        ∫ t in Ioi (Real.sqrt N), cNPlusQuad N t ^ (-γ / 2) / t ^ (1 + 2 * s) := by
    have hi₀_int_u := integrableOn_secondDiffIntegrand hs₀ hs₁ hu_mem hx hqu (norm_frameVec ξ i₀)
    have hi₀_int_v := integrableOn_secondDiffIntegrand hs₀ hs₁ hv_mem hx hqv (norm_frameVec ξ i₀)
    have hle_tail : ∫ τ in Ioi T, (secondDiffIntegrand s (frameVec ξ i₀) u x τ +
          ‖x - τ • frameVec ξ i₀‖ ^ (-γ) / τ ^ (1 + 2 * s)) ≤
        ∫ τ in Ioi T, secondDiffIntegrand s (frameVec ξ i₀) v x τ :=
      setIntegral_mono_on ((hi₀_int_u.mono_set (Ioi_subset_Ioi hT_pos.le)).add htail_sub_int)
        (hi₀_int_v.mono_set (Ioi_subset_Ioi hT_pos.le)) measurableSet_Ioi fun τ (hτ : T < τ) ↦ by
          have hm : 1 ≤ ‖x - τ • frameVec ξ i₀‖ ^ 2 := by
            rw [sub_eq_add_neg, ← neg_smul]; exact hnorm_ge1 i₀ (-τ)
          have hnot : x - τ • frameVec ξ i₀ ∉ halfSpacePos N := by
            rw [mem_halfSpacePos_iff, not_lt, lastCoord_sub, lastCoord_smul]
            have hmul := mul_le_mul_of_nonneg_right hi₀ hT_pos.le
            rw [show lastCoord x / (‖x‖ * Real.sqrt N) * T = lastCoord x by
              dsimp only [T]; field_simp [hxn.ne', hsqN.ne']] at hmul
            linarith [mul_le_mul_of_nonneg_left hτ.le hi₀_pos.le]
          rw [secondDiffIntegrand_def, secondDiffIntegrand_def,
            show u (x - τ • frameVec ξ i₀) = 0 from halfSpaceRadialBar_of_notMem γ hnot,
            huv_eq, ← add_div]
          exact div_le_div_of_nonneg_right
            (by linarith [huv_le (x + τ • frameVec ξ i₀), radialPosFun_eq_norm_rpow (γ := γ) hm])
            (Real.rpow_pos_of_pos (hT_pos.trans hτ) _).le
    rw [integral_add (hi₀_int_u.mono_set (Ioi_subset_Ioi hT_pos.le)) htail_sub_int,
      prop_T49_2_tail_val hN s hxn (norm_frameVec ξ i₀) (hinner_x i₀)] at hle_tail
    have hint_le : (∫ τ in Ioi (0 : ℝ), secondDiffIntegrand s (frameVec ξ i₀) u x τ) +
        ‖x‖ ^ (-γ - 2 * s) * ∫ t in Ioi (Real.sqrt N),
          cNPlusQuad N t ^ (-γ / 2) / t ^ (1 + 2 * s) ≤
        ∫ τ in Ioi (0 : ℝ), secondDiffIntegrand s (frameVec ξ i₀) v x τ := by
      have hioo : ∫ τ in Ioo 0 T, secondDiffIntegrand s (frameVec ξ i₀) u x τ ≤
          ∫ τ in Ioo 0 T, secondDiffIntegrand s (frameVec ξ i₀) v x τ :=
        setIntegral_mono_on (hi₀_int_u.mono_set Ioo_subset_Ioi_self)
          (hi₀_int_v.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun τ hτ ↦ by
            rw [secondDiffIntegrand_def, secondDiffIntegrand_def, huv_eq]
            exact div_le_div_of_nonneg_right
              (by linarith [huv_le (x + τ • frameVec ξ i₀), huv_le (x - τ • frameVec ξ i₀)])
              (Real.rpow_pos_of_pos hτ.1 _).le
      rw [integral_Ioi_split hT_pos.le hi₀_int_u, integral_Ioi_split hT_pos.le hi₀_int_v]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hint_le (fracConst_pos hs₀ hs₁).le
    rw [mul_add, ← dirFracOp_def, ← dirFracOp_def, hv_dir i₀] at hmul; linarith
  have hsum_le : frameSumOp s ξ u x ≤ fracConst s * cNPlus N s γ * ‖x‖ ^ (-γ - 2 * s) := by
    rw [frameSumOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ (Finset.univ : Finset (Fin N)).erase i₀, dirFracOp s (frameVec ξ i) u x ≤
        ((N : ℝ) - 1) * (fracConst s * cRadial N s γ * ‖x‖ ^ (-γ - 2 * s)) :=
      (Finset.sum_le_sum fun i _ ↦ (dirFracOp_mono_at hs₀ hs₁ hu_mem hv_mem hx hqu hqv huv_le
        huv_eq (norm_frameVec ξ i)).trans_eq (hv_dir i)).trans_eq (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN1, Nat.cast_one])
    rw [cNPlus_def]; linarith
  rw [← show ‖x‖ ^ (-γ - 2 * s) = (u x) ^ (1 + 2 * s / γ) by
    dsimp only [u]; rw [halfSpaceRadialBar_eq_norm_rpow γ hx hx1_sq, ← Real.rpow_mul hxn.le]
    congr 1; field_simp [hγ.ne']; ring]
  exact (truncFracOpMin_le_frameSumOp hs₀ hs₁ hu_mem hx hqu ξ).trans hsum_le

private lemma exists_gamma_lt_gammaPlus {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 1 + 2 * s / gammaPlus N s < p) :
    let γ := 2 * s / (p - 1)
    0 < γ ∧ γ < gammaPlus N s ∧ cNPlus N s γ < 0 ∧ 1 + 2 * s / γ = p ∧ 1 < p := by
  obtain ⟨hg_gt, _, hg_neg, _⟩ := lemma_T49_1 hN hs₀ hs₁
  have hgp_pos : 0 < gammaPlus N s := (gammaTilde_spec hN hs₀ hs₁).1.trans hg_gt
  have hp1 : 1 < p := lt_of_le_of_lt (by linarith [div_pos (by linarith : 0 < 2 * s) hgp_pos]) hp
  let γ : ℝ := 2 * s / (p - 1); have hγ_pos : 0 < γ := div_pos (by linarith) (sub_pos.2 hp1)
  refine ⟨hγ_pos, ?_, hg_neg γ ⟨hγ_pos, ?_⟩, by field_simp [hs₀.ne', (sub_pos.2 hp1).ne']; ring,
    hp1⟩ <;> · rw [div_lt_iff₀ (sub_pos.2 hp1), ← div_lt_iff₀' hgp_pos]; linarith

private lemma rpow_scale_mul {c p a : ℝ} (hc : 0 < c) (hp1 : 1 < p) (ha : 0 ≤ a) :
    let ε := c ^ (1 / (p - 1))
    0 < ε ∧ (ε * a) ^ p = ε * c * a ^ p := by
  intro ε; have hε0 : 0 < ε := Real.rpow_pos_of_pos hc _; refine ⟨hε0, ?_⟩
  rw [Real.mul_rpow hε0.le ha, show ε ^ p = ε * ε ^ (p - 1) by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hε0, Real.rpow_one],
    show ε ^ (p - 1) = c by dsimp only [ε]; rw [← Real.rpow_mul hc.le,
      one_div_mul_cancel (sub_pos.2 hp1).ne', Real.rpow_one]]

private lemma shifted_halfSpaceRadialBar_props {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 1 + 2 * s / gammaPlus N s < p) :
    let R : ℝ := Real.sqrt ((N : ℝ) / ((N : ℝ) - 1))
    let γ : ℝ := 2 * s / (p - 1)
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ halfSpaceRadialBar N γ (x + R • eLast N)
    let α : ℝ := -(fracConst s * cNPlus N s γ)
    0 < α ∧ MemGrowthSpace s φ ∧ (∀ x ∈ halfSpacePos N, ContDiffAt ℝ 2 φ x) ∧
    (∀ x ∈ halfSpacePos N, truncFracOp (.min N) s φ x + α * (φ x) ^ p ≤ 0) := by
  intro R γ φ α
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR_pos : 0 < R := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  obtain ⟨hγ_pos, _, hcN_neg, hp_eq, _⟩ := exists_gamma_lt_gammaPlus hN hs₀ hs₁ hp
  refine ⟨neg_pos.2 (mul_neg_of_pos_of_neg (fracConst_pos hs₀ hs₁) hcN_neg),
    (memGrowthSpace_halfSpaceRadialBar hs₀ hγ_pos).translate
      (fun x hx ↦ add_smul_eLast_mem_halfSpacePos hN1 hx hR_pos.le),
    fun x hx ↦ (contDiffAt_halfSpaceRadialBar (γ := γ)
      (add_smul_eLast_mem_halfSpacePos hN1 hx hR_pos.le)).comp x
      (contDiffAt_id.add contDiffAt_const), fun x hx ↦ ?_⟩
  have hprop := prop_T49_2 hN hs₀ hs₁ hγ_pos (add_smul_eLast_mem_halfSpacePos hN1 hx hR_pos.le)
    (le_norm_add_smul_eLast hN1 hx hR_pos.le)
  rw [hp_eq] at hprop
  have hop : truncFracOp (.min N) s φ x =
      truncFracOpMin N s (halfSpaceRadialBar N γ) (x + R • eLast N) := by
    simpa only [φ, truncFracOp_min] using
      truncFracOp_translate (.min N) s (halfSpaceRadialBar N γ) x (R • eLast N)
  rw [hop, show fracConst s * cNPlus N s γ = -α by dsimp only [α]; ring] at *; linarith [hprop]

/-- For $N \ge 2$, $s \in (0, 1)$, and $p > 1 + 2s/\gamma^+$, translating and rescaling the
truncated radial barrier yields a discontinuous nonnegative viscosity supersolution of
$\mathcal{I}^-_N \varphi + \varphi^p = 0$ in $\mathbb{R}^N_+$ that vanishes outside
$\mathbb{R}^N_+ - R e_N$. -/
theorem remark_T49_3 {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 1 + 2 * s / gammaPlus N s < p) :
    let R : ℝ := Real.sqrt ((N : ℝ) / ((N : ℝ) - 1))
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ x, 0 ≤ φ x) ∧ LowerSemicontinuous φ ∧ ¬ Continuous φ ∧
      (∀ x, x + R • eLast N ∉ halfSpacePos N → φ x = 0) ∧
      (∀ x, x + R • eLast N ∈ halfSpacePos N → 0 < φ x) ∧
      ContinuousOn φ {x | x + R • eLast N ∈ halfSpacePos N} ∧
      IsHalfSpacePowSupersol (.min N) s p φ := by
  intro R
  have hN0 : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR_pos : 0 < R := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  set γ : ℝ := 2 * s / (p - 1)
  obtain ⟨hγ_pos, _, _, _, hp1⟩ := exists_gamma_lt_gammaPlus hN hs₀ hs₁ hp
  let φ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ halfSpaceRadialBar N γ (x + R • eLast N)
  let α : ℝ := -(fracConst s * cNPlus N s γ)
  obtain ⟨hα_pos, hφ₀_mem, hφ₀_c2, hφ₀_ineq⟩ := shifted_halfSpaceRadialBar_props hN hs₀ hs₁ hp
  let ε : ℝ := α ^ (1 / (p - 1)); have hε_pos : 0 < ε := Real.rpow_pos_of_pos hα_pos _
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ε * φ₀ x
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg hε_pos.le (halfSpaceRadialBar_nonneg hγ_pos _)
  have hcont_on : ContinuousOn φ {x | x + R • eLast N ∈ halfSpacePos N} :=
    (continuous_const.mul ((contDiff_radialPosFun (γ := γ) one_pos).continuous.comp
      (continuous_id.add continuous_const))).continuousOn.congr fun x hx ↦ by
        dsimp only [φ, φ₀]; simp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq]
        rw [halfSpaceRadialBar_of_mem γ hx]
  have hLSC : LowerSemicontinuous φ := lowerSemicontinuous_iff_isOpen_preimage.2 fun a ↦ by
    by_cases ha : a < 0
    · rw [show φ ⁻¹' Ioi a = univ from eq_univ_of_forall fun x ↦ lt_of_lt_of_le ha (hφ_nn x)]
      exact isOpen_univ
    · rw [show φ ⁻¹' Ioi a = {x | x + R • eLast N ∈ halfSpacePos N} ∩
          {x | a < ε * radialPosFun (N := N) 1 γ (x + R • eLast N)} by
        ext x; simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun hx ↦ ?_, fun ⟨hm, hx⟩ ↦ by
          dsimp only [φ, φ₀]; rwa [halfSpaceRadialBar_of_mem γ hm]⟩
        by_cases hm : x + R • eLast N ∈ halfSpacePos N
        · exact ⟨hm, by dsimp only [φ, φ₀] at hx; rwa [halfSpaceRadialBar_of_mem γ hm] at hx⟩
        · exfalso; dsimp only [φ, φ₀] at hx
          rw [halfSpaceRadialBar_of_notMem γ hm, mul_zero] at hx; linarith]
      exact ((isOpen_halfSpacePos N).preimage (continuous_id.add continuous_const)).inter
        (isOpen_lt continuous_const (continuous_const.mul
          ((contDiff_radialPosFun (γ := γ) one_pos).continuous.comp
            (continuous_id.add continuous_const))))
  have hnotCont : ¬ Continuous φ := by
    intro hcont; let x₀ : EuclideanSpace ℝ (Fin N) := (-R) • eLast N
    have hx₀_out : x₀ + R • eLast N ∉ halfSpacePos N := by
      rw [mem_halfSpacePos_iff, lastCoord_add, lastCoord_smul, lastCoord_smul,
        lastCoord_eLast hN0]; simp only [mul_one]; linarith
    have hlim : Tendsto (fun t : ℝ ↦ φ ((t - R) • eLast N)) (𝓝[>] (0 : ℝ)) (𝓝 (φ x₀)) := by
      have h1 : Tendsto (fun t : ℝ ↦ t - R) (𝓝[>] (0 : ℝ)) (𝓝 (0 - R)) :=
        (continuousWithinAt_id.sub continuousWithinAt_const).tendsto
      rw [zero_sub] at h1; exact hcont.continuousAt.tendsto.comp (h1.smul tendsto_const_nhds)
    have hlim2 : Tendsto (fun t : ℝ ↦ φ ((t - R) • eLast N)) (𝓝[>] (0 : ℝ))
        (𝓝 (ε * radialPosFun (N := N) 1 γ 0)) := by
      have h0 : Tendsto (fun t : ℝ ↦ t • eLast N) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • eLast N)) :=
        (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto.smul
          tendsto_const_nhds
      rw [zero_smul] at h0
      refine (tendsto_const_nhds.mul
        ((contDiff_radialPosFun (γ := γ) one_pos).continuous.continuousAt.tendsto.comp h0)).congr'
        (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      have hmem : (t - R) • eLast N + R • eLast N ∈ halfSpacePos N := by
        rw [mem_halfSpacePos_iff, lastCoord_add, lastCoord_smul, lastCoord_smul,
          lastCoord_eLast hN0]; linarith
      dsimp only [φ, φ₀, Function.comp_apply]
      rw [halfSpaceRadialBar_of_mem γ hmem, show (t - R) • eLast N + R • eLast N = t • eLast N by
        rw [← add_smul, sub_add_cancel]]
    have heq := tendsto_nhds_unique hlim hlim2
    rw [show φ x₀ = 0 by
      dsimp only [φ, φ₀]; rw [halfSpaceRadialBar_of_notMem γ hx₀_out, mul_zero]] at heq
    exact (mul_pos hε_pos (radialPosFun_pos one_pos hγ_pos 0)).ne heq
  refine ⟨φ, hφ_nn, hLSC, hnotCont,
    fun x hx ↦ by dsimp only [φ, φ₀]; rw [halfSpaceRadialBar_of_notMem γ hx, mul_zero],
    fun x hx ↦ mul_pos hε_pos (halfSpaceRadialBar_pos_of_mem hγ_pos hx), hcont_on,
    ⟨isViscositySupersol_of_classical (N := N) (.min N) le_rfl hs₀ hs₁
      (by simpa only [φ, Pi.smul_def, smul_eq_mul] using hφ₀_mem.smul ε)
      (hLSC.lowerSemicontinuousOn _) (fun x hx ↦ (hφ₀_c2 x hx).const_smul ε) fun x hx ↦ ?_,
      fun x _ ↦ hφ_nn x⟩⟩
  rw [truncFracOp_smul_nonneg (N := N) (.min N) le_rfl hε_pos.le φ₀ x,
    (rpow_scale_mul hα_pos hp1 (halfSpaceRadialBar_nonneg hγ_pos _)).2]
  linarith [mul_le_mul_of_nonneg_left (hφ₀_ineq x hx) hε_pos.le]

/-- For $N \ge 2$, $s \in (0, 1)$, and $p > 1 + 2s/\gamma^+(N, s)$, the equation
$\mathcal{I}^-_N u + u^p = 0$ in $\mathbb{R}^N_+$ admits a continuous bounded viscosity
supersolution $u$ that is strictly positive in $\mathbb{R}^N_+$, vanishes outside
$\mathbb{R}^N_+$, and satisfies $\lim_{|x| \to \infty} u(x) = 0$. -/
theorem thIN {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 1 + 2 * s / gammaPlus N s < p) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous u ∧ (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ IsHalfSpacePowSupersol (.min N) s p u ∧
      (∀ x ∉ halfSpacePos N, u x = 0) ∧ (∀ x ∈ halfSpacePos N, 0 < u x) ∧
      Tendsto u (comap norm atTop) (𝓝 0) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set γ : ℝ := 2 * s / (p - 1)
  obtain ⟨hγ_pos, _, _, _, hp1⟩ := exists_gamma_lt_gammaPlus hN hs₀ hs₁ hp
  let R : ℝ := Real.sqrt ((N : ℝ) / ((N : ℝ) - 1))
  have hR_gt1 : 1 < R := Real.lt_sqrt_of_sq_lt
    (by rw [one_pow, one_lt_div (by linarith : (0 : ℝ) < N - 1)]; linarith)
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ halfSpaceRadialBar N γ (x + R • eLast N)
  let α : ℝ := -(fracConst s * cNPlus N s γ)
  obtain ⟨hα_pos, hφ_mem, hφ_c2, hφ_ineq⟩ := shifted_halfSpaceRadialBar_props hN hs₀ hs₁ hp
  let μ : ℝ := s / 2; have hμ₀ : 0 < μ := half_pos hs₀; have hμs : μ < s := half_lt_self hs₀
  let z : EuclideanSpace ℝ (Fin N) → ℝ := halfSpacePow μ
  let β : ℝ := -(fracConst s * halfSpacePowConst s μ)
  have hβ_pos : 0 < β :=
    neg_pos.2 (mul_neg_of_pos_of_neg (fracConst_pos hs₀ hs₁) (halfSpacePowConst_neg hμ₀ hμs hs₁))
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ min (φ x) (z x)
  have hz_mem : MemGrowthSpace s z := memGrowthSpace_halfSpacePow hs₀ hs₁ hμ₀ (by linarith)
  have hw_mem : MemGrowthSpace s w := hφ_mem.min hz_mem
  have hw_cont : Continuous w := continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact (((contDiff_radialPosFun (γ := γ) one_pos).continuous.comp
        (continuous_id.add continuous_const)).continuousAt.congr_of_eventuallyEq
        (Eventually.mono ((isOpen_halfSpacePos N).mem_nhds hx) fun y hy ↦
          halfSpaceRadialBar_of_mem γ
            (add_smul_eLast_mem_halfSpacePos hN1 hy hR_pos.le))).tendsto.min
        (continuous_halfSpacePow hμ₀).continuousAt.tendsto
    · have hzx0 : z x = 0 := halfSpacePow_of_notMem hμ₀ hx
      rw [ContinuousAt, show w x = 0 by
        dsimp only [w]; rw [hzx0, min_eq_right (halfSpaceRadialBar_nonneg hγ_pos _)]]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hzx0 ▸ (continuous_halfSpacePow hμ₀).continuousAt.tendsto)
        (fun y ↦ le_min (halfSpaceRadialBar_nonneg hγ_pos _) (halfSpacePow_nonneg μ y))
        (fun y ↦ min_le_right _ _)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    le_min (halfSpaceRadialBar_nonneg hγ_pos _) (halfSpacePow_nonneg μ x)
  have hw_le1 : ∀ x, w x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · refine (min_le_left _ _).trans ?_
      have h1 : 1 ≤ ‖x + R • eLast N‖ := hR_gt1.le.trans (le_norm_add_smul_eLast hN1 hx hR_pos.le)
      dsimp only [φ]; rw [halfSpaceRadialBar_eq_norm_rpow γ
        (add_smul_eLast_mem_halfSpacePos hN1 hx hR_pos.le) (by nlinarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    · dsimp only [w, z]; rw [halfSpacePow_of_notMem hμ₀ hx,
        min_eq_right (halfSpaceRadialBar_nonneg hγ_pos _)]; exact zero_le_one
  have hz_ineq : ∀ x ∈ halfSpacePos N,
      truncFracOp (.min N) s z x + β * (z x) ^ (1 - 2 * s / μ) ≤ 0 := fun x hx ↦ by
    obtain ⟨_, _, hqz⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpacePow (μ := μ) hx)
    have hsum : frameSumOp s (upperCoordFrame (k := N) (N := N) le_rfl) z x =
        -β * (z x) ^ (1 - 2 * s / μ) := by
      rw [show z = fun y ↦ (max (lastCoord y) 0) ^ μ from funext (halfSpacePow_def μ),
        frameSumOp_upperCoordFrame_eq_eLast hN1 le_rfl s (fun t : ℝ ↦ (max t 0) ^ μ) x,
        show (fun y ↦ (max (lastCoord y) 0) ^ μ) = halfSpacePow μ from rfl,
        dirFracOp_halfSpacePow_eq_eLast hN1 hs₀ hs₁ hμ₀ (by linarith) hx]
      dsimp only [β, z]; ring
    have hle := truncFracOpMin_le_frameSumOp hs₀ hs₁ hz_mem hx hqz (upperCoordFrame le_rfl)
    rw [← truncFracOp_min, hsum] at hle; linarith
  have hw_supersol : ∀ x₀ ∈ halfSpacePos N, ∀ r > 0, Metric.ball x₀ r ⊆ halfSpacePos N →
      ∀ ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 ψ₀ (Metric.closedBall x₀ r) →
      ψ₀ x₀ = w x₀ → (∀ x ∈ Metric.ball x₀ r, ψ₀ x ≤ w x) →
      truncFracOp (.min N) s (patchOnBall w ψ₀ x₀ r) x₀ + min α β * (w x₀) ^ p ≤ 0 := by
    intro x₀ hx₀ r hr _ ψ₀ hψ₀ hψ0_eq hψ0_le
    obtain ⟨hψ_mem, ⟨_, _, hqψ⟩, hψ_le_w, hψ_x0⟩ :=
      patchOnBall_hasQuadDiffAt hw_mem hr hψ₀ hψ0_eq hψ0_le
    rcases min_choice (φ x₀) (z x₀) with hwφ | hwz
    · obtain ⟨_, _, hqφ⟩ := hasQuadDiffAt_of_contDiffAt (hφ_c2 x₀ hx₀)
      have hmono := truncFracOp_mono_at (.min N) le_rfl hs₀ hs₁ hψ_mem hφ_mem hx₀ hqψ hqφ
        (fun y ↦ (hψ_le_w y).trans (min_le_left _ _)) (hψ_x0.trans hwφ)
      have h2 : min α β * (φ x₀) ^ p ≤ α * (φ x₀) ^ p := mul_le_mul_of_nonneg_right
        (min_le_left α β) (Real.rpow_nonneg (halfSpaceRadialBar_nonneg hγ_pos _) p)
      rw [show w x₀ = φ x₀ from hwφ]; exact (add_le_add hmono h2).trans (hφ_ineq x₀ hx₀)
    · obtain ⟨_, _, hqz⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpacePow (μ := μ) hx₀)
      have hmono := truncFracOp_mono_at (.min N) le_rfl hs₀ hs₁ hψ_mem hz_mem hx₀ hqψ hqz
        (fun y ↦ (hψ_le_w y).trans (min_le_right _ _)) (hψ_x0.trans hwz)
      have hzx_pos : 0 < z x₀ := halfSpacePow_pos_of_mem μ hx₀
      have hzx_le1 : z x₀ ≤ 1 := by
        change min (φ x₀) (z x₀) = z x₀ at hwz; linarith [hw_le1 x₀]
      have hzp_le : (z x₀) ^ p ≤ (z x₀) ^ (1 - 2 * s / μ) := by
        rw [show (z x₀) ^ p = (z x₀) ^ (1 - 2 * s / μ) * (z x₀) ^ (p - 1 + 2 * s / μ) by
          rw [← Real.rpow_add hzx_pos]; congr 1; ring]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hzx_pos.le _)
          (Real.rpow_le_one hzx_pos.le hzx_le1 (by positivity))
      have h2 : min α β * (z x₀) ^ p ≤ β * (z x₀) ^ p := mul_le_mul_of_nonneg_right
        (min_le_right α β) (Real.rpow_nonneg (halfSpacePow_nonneg μ x₀) p)
      rw [show w x₀ = z x₀ from hwz]
      exact (add_le_add hmono (h2.trans (mul_le_mul_of_nonneg_left hzp_le hβ_pos.le))).trans
        (hz_ineq x₀ hx₀)
  let c : ℝ := min α β; have hc_pos : 0 < c := lt_min hα_pos hβ_pos
  let ε : ℝ := c ^ (1 / (p - 1)); have hε_pos : 0 < ε := Real.rpow_pos_of_pos hc_pos _
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ε * w x
  refine ⟨u, continuous_const.mul hw_cont, ⟨ε, fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg hε_pos.le (hw_nn x))]
      exact mul_le_of_le_one_right hε_pos.le (hw_le1 x)⟩,
    ⟨⟨by simpa only [u, Pi.smul_def, smul_eq_mul] using hw_mem.smul ε,
      (continuous_const.mul hw_cont).lowerSemicontinuous.lowerSemicontinuousOn _, ?_⟩,
      fun x _ ↦ mul_nonneg hε_pos.le (hw_nn x)⟩,
    fun x hx ↦ by dsimp only [u, w, z]; rw [halfSpacePow_of_notMem hμ₀ hx,
      min_eq_right (halfSpaceRadialBar_nonneg hγ_pos _), mul_zero],
    fun x hx ↦ mul_pos hε_pos (lt_min (halfSpaceRadialBar_pos_of_mem hγ_pos
      (add_smul_eLast_mem_halfSpacePos hN1 hx hR_pos.le)) (halfSpacePow_pos_of_mem μ hx)), ?_⟩
  · intro x₀ hx₀ r hr hball φ₀ hφ₀ hφ0_eq hφ0_le
    let ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ε⁻¹ * φ₀ y
    have hpatch_eq : patchOnBall u φ₀ x₀ r = fun y ↦ ε * patchOnBall w ψ₀ x₀ r y := by
      ext y; by_cases hy : y ∈ Metric.ball x₀ r
      · rw [patchOnBall_of_mem u φ₀ hy, patchOnBall_of_mem w ψ₀ hy]
        dsimp only [ψ₀]; rw [mul_inv_cancel_left₀ hε_pos.ne']
      · rw [patchOnBall_of_notMem u φ₀ hy, patchOnBall_of_notMem w ψ₀ hy]
    change truncFracOp (.min N) s (patchOnBall u φ₀ x₀ r) x₀ + (u x₀) ^ p ≤ 0
    rw [hpatch_eq, truncFracOp_smul_nonneg (N := N) (.min N) le_rfl hε_pos.le
      (patchOnBall w ψ₀ x₀ r) x₀, (rpow_scale_mul hc_pos hp1 (hw_nn x₀)).2]
    linarith [mul_le_mul_of_nonneg_left (hw_supersol x₀ hx₀ r hr hball ψ₀ (hφ₀.const_smul ε⁻¹)
      (by dsimp only [ψ₀, u] at hφ0_eq ⊢; rw [hφ0_eq, inv_mul_cancel_left₀ hε_pos.ne'])
      fun x hx ↦ by dsimp only [ψ₀]; rw [inv_mul_le_iff₀ hε_pos]; exact hφ0_le x hx) hε_pos.le]
  · refine squeeze_zero' (Eventually.of_forall fun x ↦ mul_nonneg hε_pos.le (hw_nn x)) ?_
      ((by simpa only [Function.comp_def, id_eq, mul_zero] using
        ((_root_.tendsto_rpow_neg_atTop hγ_pos).comp
          (tendsto_id.atTop_div_const zero_lt_two)).const_mul ε :
        Tendsto (fun r : ℝ ↦ ε * (r / 2) ^ (-γ)) atTop (𝓝 0)).comp tendsto_comap)
    filter_upwards [tendsto_comap.eventually (Ici_mem_atTop (2 * R))] with x (hx : 2 * R ≤ ‖x‖)
    dsimp only [u, w]; refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ?_) hε_pos.le
    dsimp only [φ]
    by_cases hsh : x + R • eLast N ∈ halfSpacePos N
    · have hhalf : ‖x‖ / 2 ≤ ‖x + R • eLast N‖ := by
        have h := norm_sub_le (x + R • eLast N) (R • eLast N)
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR_pos.le, norm_eLast hN1,
          mul_one] at h; linarith
      have hr2_ge1 : 1 ≤ ‖x + R • eLast N‖ ^ 2 := by
        have : 1 ≤ ‖x + R • eLast N‖ := hR_gt1.le.trans (by linarith); nlinarith
      rw [halfSpaceRadialBar_eq_norm_rpow γ hsh hr2_ge1]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hhalf (by linarith)
    · rw [halfSpaceRadialBar_of_notMem γ hsh]; exact Real.rpow_nonneg (by positivity) _

end HalfSpaceRadialBarrierAndThIN

/-! ### Singular case $p < -1$ (`th_singular`) -/

section SingularExistence

/-- For $p < -1$, $s \in (0, 1)$, and $\mathcal{I} \in \{\mathcal{I}^-_k : 1 \le k \le N\} \cup
\{\mathcal{I}^+_N\}$, there exists a positive viscosity supersolution
$u \in C^{0, 2s/(1-p)}(\mathbb{R}^N) \cap C^\infty(\mathbb{R}^N_+)$ of
$\mathcal{I} u + u^p = 0$ in $\mathbb{R}^N_+$ vanishing on
$\mathbb{R}^N \setminus \mathbb{R}^N_+$. -/
theorem th_singular {N : ℕ} (hN : 1 ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : p < -1)
    (op : TruncLapKind) (hop : (∃ k, 1 ≤ k ∧ k ≤ N ∧ op = .min k) ∨ op = .max N) :
    ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (C : ℝ≥0),
      HolderWith C (Real.toNNReal (2 * s / (1 - p))) u ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u (halfSpacePos N) ∧ IsHalfSpacePowSupersol op s p u ∧
      (∀ x ∉ halfSpacePos N, u x = 0) ∧ (∀ x ∈ halfSpacePos N, 0 < u x) := by
  have h1mp_gt2 : (2 : ℝ) < 1 - p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  let μ : ℝ := 2 * s / (1 - p); have hμ₀ : 0 < μ := div_pos (by linarith) h1mp_pos
  have hμs : μ < s := by dsimp only [μ]; rw [div_lt_iff₀ h1mp_pos]; nlinarith [hs₀, h1mp_gt2]
  let K : ℝ := -(fracConst s * halfSpacePowConst s μ)
  have hK_pos : 0 < K :=
    neg_pos.2 (mul_neg_of_pos_of_neg (fracConst_pos hs₀ hs₁) (halfSpacePowConst_neg hμ₀ hμs hs₁))
  have hμ_exp : μ - 2 * s = μ * p := by dsimp only [μ]; field_simp [h1mp_pos.ne']; ring
  have hhkN : op.rank ≤ N := by
    rcases hop with ⟨k, _, hkN, rfl⟩ | rfl <;> [exact hkN; exact le_rfl]
  let M : ℝ := match op with
    | .min _ => (1 / K) ^ (1 / (1 - p)) | .max _ => ((N : ℝ) ^ s / K) ^ (1 / (1 - p))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_pos : 0 < M := by
    cases op <;> exact Real.rpow_pos_of_pos (div_pos (by positivity) hK_pos) _
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ M * halfSpacePow μ x
  have hu_holder : HolderWith (Real.toNNReal M) (Real.toNNReal μ) u :=
    holderWith_of_rpow_le hM_pos.le hμ₀.le fun x y ↦ by
      have h1 := holderWith_halfSpacePow (N := N) hμ₀.le (hμs.trans hs₁).le x y
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hμ₀.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hμ₀.le, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)] at h1
      dsimp only [u]; rw [← mul_sub, abs_mul, abs_of_pos hM_pos]
      exact mul_le_mul_of_nonneg_left h1 hM_pos.le
  have hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u (halfSpacePos N) :=
    (contDiffOn_halfSpacePow μ).const_smul M
  have hM_inv : ∀ {B : ℝ}, 0 < B → (B ^ (1 / (1 - p))) ^ (p - 1) = B⁻¹ := fun {B} hB ↦ by
    rw [← Real.rpow_mul hB.le, show 1 / (1 - p) * (p - 1) = -1 by field_simp [h1mp_pos.ne']; ring,
      Real.rpow_neg_one]
  have hu_ineq : ∀ x ∈ halfSpacePos N, truncFracOp op s u x + (u x) ^ p ≤ 0 := fun x hx ↦ by
    have hx_lc : 0 < lastCoord x := mem_halfSpacePos_iff.1 hx
    have hu_pow : (u x) ^ p = M * M ^ (p - 1) * (lastCoord x) ^ (μ * p) := by
      dsimp only [u]; rw [halfSpacePow_of_mem μ hx,
        Real.mul_rpow hM_pos.le (Real.rpow_nonneg hx_lc.le _), ← Real.rpow_mul hx_lc.le,
        show M ^ p = M * M ^ (p - 1) by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hM_pos, Real.rpow_one]]
    rcases hop with ⟨k, hk₀, hkN, rfl⟩ | rfl
    · obtain ⟨_, _, hq⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpacePow (μ := μ) hx)
      have hsum : frameSumOp s (upperCoordFrame hkN) (halfSpacePow μ) x =
          -K * (lastCoord x) ^ (μ - 2 * s) := by
        rw [show halfSpacePow (N := N) μ = fun y ↦ (max (lastCoord y) 0) ^ μ from
            funext (halfSpacePow_def μ),
          frameSumOp_upperCoordFrame_eq_eLast hk₀ hkN s (fun t : ℝ ↦ (max t 0) ^ μ) x,
          show (fun y ↦ (max (lastCoord y) 0) ^ μ) = halfSpacePow μ from rfl,
          dirFracOp_halfSpacePow_eLast hN hs₀ hs₁ hμ₀ (by linarith) hx]
        dsimp only [K]; ring
      have hle : truncFracOp (.min k) s u x ≤ M * (-K * (lastCoord x) ^ (μ - 2 * s)) := by
        dsimp only [u]
        rw [truncFracOp_smul_nonneg (.min k) hhkN hM_pos.le, truncFracOp_min, ← hsum]
        exact mul_le_mul_of_nonneg_left (truncFracOpMin_le_frameSumOp hs₀ hs₁
          (memGrowthSpace_halfSpacePow hs₀ hs₁ hμ₀ (by linarith)) hx hq
          (upperCoordFrame hkN)) hM_pos.le
      rw [hu_pow, show M ^ (p - 1) = K by simpa [M] using hM_inv (div_pos one_pos hK_pos),
        hμ_exp] at *; linarith
    · have hmax_le : truncFracOpMax N s (halfSpacePow μ) x ≤
          (-K / (N : ℝ) ^ s) * (lastCoord x) ^ (μ - 2 * s) := by
        refine truncFracOpMax_le le_rfl fun ξ ↦ ?_
        have hsum_sq : ∑ i : Fin N, (lastCoord (frameVec ξ i)) ^ 2 = 1 := by
          obtain ⟨b, hb_eq⟩ := exists_onb_of_frame hN ξ
          have hpars := b.sum_sq_inner_left (eLast N)
          rw [norm_eLast hN, one_pow] at hpars
          exact hpars ▸ Finset.sum_congr rfl fun i _ ↦ by
            rw [congrFun hb_eq i, inner_eLast_left hN]
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, 1 / (N : ℝ) ≤ (lastCoord (frameVec ξ i₀)) ^ 2 := by
          by_contra hno; push Not at hno; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
          have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hno i
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hN_pos.ne', hsum_sq] at hlt; exact lt_irrefl 1 hlt
        have hinv_le : ((N : ℝ) ^ s)⁻¹ ≤ |lastCoord (frameVec ξ i₀)| ^ (2 * s) := by
          rw [← show (Real.sqrt (1 / (N : ℝ))) ^ (2 * s) = ((N : ℝ) ^ s)⁻¹ by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
              show (1 / 2 : ℝ) * (2 * s) = s by ring, one_div, Real.inv_rpow hN_pos.le]]
          exact Real.rpow_le_rpow (by positivity)
            (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hi₀) (by positivity)
        rw [frameSumOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ (Finset.univ : Finset (Fin N)).erase i₀,
            dirFracOp s (frameVec ξ i) (halfSpacePow μ) x ≤ 0 := Finset.sum_nonpos fun i _ ↦
          dirFracOp_halfSpacePow_nonpos hN hs₀ hs₁ hμ₀ hμs.le (norm_frameVec ξ i) hx
        have hi₀_eq : dirFracOp s (frameVec ξ i₀) (halfSpacePow μ) x =
            (-K) * |lastCoord (frameVec ξ i₀)| ^ (2 * s) * (lastCoord x) ^ (μ - 2 * s) := by
          rw [dirFracOp_halfSpacePow_eq hN hs₀ hs₁ hμ₀ (by linarith) (norm_frameVec ξ i₀) hx]
          dsimp only [K]; ring
        have hcoeff : (-K) * |lastCoord (frameVec ξ i₀)| ^ (2 * s) ≤ -K / (N : ℝ) ^ s := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv_le (by linarith)
        linarith [hi₀_eq.symm ▸ mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hx_lc.le _)]
      have hle : truncFracOp (.max N) s u x ≤
          M * (-K / (N : ℝ) ^ s) * (lastCoord x) ^ (μ - 2 * s) := by
        dsimp only [u]; rw [truncFracOp_smul_nonneg (.max N) hhkN hM_pos.le, truncFracOp_max]
        exact (mul_le_mul_of_nonneg_left hmax_le hM_pos.le).trans_eq (by ring)
      rw [hμ_exp] at hle
      rw [hu_pow, show M ^ (p - 1) = K / (N : ℝ) ^ s by
        simpa [M] using hM_inv (div_pos (Real.rpow_pos_of_pos hN_pos s) hK_pos)]
      linarith [show M * (-K / (N : ℝ) ^ s) * (lastCoord x) ^ (μ * p) +
        M * (K / (N : ℝ) ^ s) * (lastCoord x) ^ (μ * p) = 0 by ring]
  refine ⟨u, Real.toNNReal M, hu_holder, hu_smooth,
    ⟨isViscositySupersol_of_classical op hhkN hs₀ hs₁
      (by simpa only [u, Pi.smul_def, smul_eq_mul] using
        (memGrowthSpace_halfSpacePow hs₀ hs₁ hμ₀ (by linarith)).smul M)
      ((hu_holder.continuous (Real.toNNReal_pos.2 hμ₀)).lowerSemicontinuous.lowerSemicontinuousOn
        _) (fun x hx ↦ (hu_smooth x hx).contDiffAt ((isOpen_halfSpacePos N).mem_nhds hx)
          |>.of_le (by simp)) hu_ineq,
      fun x _ ↦ mul_nonneg hM_pos.le (halfSpacePow_nonneg μ x)⟩,
    fun x hx ↦ by dsimp only [u]; rw [halfSpacePow_of_notMem hμ₀ hx, mul_zero],
    fun x hx ↦ mul_pos hM_pos (halfSpacePow_pos_of_mem μ hx)⟩

end SingularExistence

end Papers.arxiv_2501_08657

end
