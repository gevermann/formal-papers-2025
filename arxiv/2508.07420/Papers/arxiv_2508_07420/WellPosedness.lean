module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07420.FrozenAdvection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Time-Discrete and Linearized Well-Posedness (`arXiv:2508.07420`, §2.3 & Appendix A)

This module formalizes well-posedness and consistency of the double-splitting linearization
(Proposition 2.6), the Appendix A fixed-point contraction inequality and well-posedness/positivity
of the Euler-implicit step (Proposition 2.5 under linear coercivity of $B$), and a 1D
counterexample showing that without linear coercivity of $B$, Problem 1 can fail to admit a weak
solution in $\mathcal{Z}$ for distributional $f \in H^{-1}(\Omega)$ in Javed, Mitra, and Pop
(`arXiv:2508.07420v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.existsUnique_linearizedWeakSolution`,
  `isTimeDiscreteWeakSolution_of_cauchySeq_linearized`: well-posedness and Cauchy-limit
  consistency of Problem 2 (`prob:3`).
* `Papers.arxiv_2508_07420.existsUnique_timeDiscreteWeakSolution`,
  `ae_nonneg_of_isTimeDiscreteWeakSolution`: Appendix A Banach fixed-point existence, uniqueness,
  and almost-everywhere nonnegativity for Problem 1 (`prob:time-disc`), building on the frozen
  advection solver and contraction estimates in `FrozenAdvection.lean`.
* `Papers.arxiv_2508_07420.counterexampleB`, `isSplittingPair_counterexample`,
  `not_isLinearlyCoercive_counterexampleB`,
  `not_exists_isTimeDiscreteWeakSolution_counterexample`: genuine 1D counterexample on $(-1, 1)$
  when $B$ is bounded below and $f = -10\delta_0 \in H^{-1}(-1, 1)$.

## Source correspondence

* `main.tex:516-517, 571-576, 2339-2361` in `arXiv:2508.07420v1`.

## Formalization Notes

* For general $f \in H^{-1}(\Omega)$ in `arXiv:2508.07420v1`, existence of $(s_n, u_n, w_n) \in
  \mathcal{Z}$ in Proposition 2.5 requires linear coercivity of $B$ (`IsLinearlyCoercive B`, which
  holds automatically for the canonical `(2.5b)` splitting); when $B$ is bounded below
  (`counterexampleB`), `not_exists_isTimeDiscreteWeakSolution_counterexample` proves nonexistence
  in $\mathcal{Z}$ under all standing hypotheses.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Proposition 2.6: Well-Posedness and Consistency of the Linearized System -/

section LinearizedWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Well-posedness of the linearized system**: when $L_b$ and $L_B$ are uniformly bounded
above and below by positive constants and $\tau > 0$, the double-splitting linearized problem
admits a unique weak solution $z \in \mathcal{Z}$. -/
theorem existsUnique_linearizedWeakSolution
    (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω)
    (uPrev sPrev : L2Space Ω) {c_b M_b c_B M_B : ℝ} {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃! z : ZSpace Ω, IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z := by
  have hTauWt : IsPosBoundedWeight Ω (1 / τ) (1 / τ) (fun _ ↦ 1 / τ) :=
    isPosBoundedWeight_const (one_div_pos.mpr hτ)
  let hRatio := hLb.mul hLB.inv; let hEff := hTauWt.mul hRatio
  let bPrev := liftL2Scalar b sPrev; let BPrev := liftL2Scalar B sPrev
  let uRhs : L2Space Ω :=
    (1 / τ : ℝ) • (uPrev - bPrev + mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) BPrev)
  obtain ⟨w₀, hw₀, hw_uniq⟩ := existsUnique_h10_weighted_elliptic (mulWeightL2CLM hEff)
    hEff.c_pos (fun x ↦ by rw [mulWeightL2CLM_apply]; exact inner_mulWeightL2_self_ge hEff x) uRhs
    (liftL2Vec (fun r ↦ F (b r)) sPrev) f
  let s₀ : L2Space Ω := sPrev + mulWeightL2 (fun x ↦ (L_B x)⁻¹) (h10Value w₀ - BPrev)
  let u₀ : L2Space Ω := bPrev + mulWeightL2 L_b (s₀ - sPrev)
  have hsmul_wt (v : L2Space Ω) : (1 / τ : ℝ) • mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) v =
      mulWeightL2 (fun x ↦ (1 / τ) * (L_b x * (L_B x)⁻¹)) v := by
    ext1; filter_upwards [Lp.coeFn_smul (1 / τ : ℝ) (mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) v),
      coeFn_mulWeightL2 hRatio v, coeFn_mulWeightL2 hEff v] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
  have hz₀ : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ (mkZ s₀ u₀ w₀) := by
    rw [isLinearizedWeakSolution_iff]
    refine ⟨fun φ ↦ ?_, fun ϕ ↦ ?_, fun ψ ↦ ?_⟩
    · simp only [zU_mkZ, zW_mkZ]
      have hu_rel : (1 / τ : ℝ) • (u₀ - uPrev) = mulWeightL2CLM hEff (h10Value w₀) - uRhs := by
        rw [mulWeightL2CLM_apply]
        have hu_sub : u₀ - uPrev = mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) (h10Value w₀) -
            (uPrev - bPrev + mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) BPrev) := by
          dsimp [u₀]
          rw [add_sub_cancel_left sPrev, ← mulWeightL2_mul hLb hLB.inv, mulWeightL2_sub hRatio]
          abel
        rw [hu_sub, smul_sub, hsmul_wt]
      rw [hu_rel, inner_sub_left]; linarith [hw₀ φ]
    · simp only [zU_mkZ, zS_mkZ]
      rw [show u₀ - bPrev = mulWeightL2 L_b (s₀ - sPrev) from add_sub_cancel_left _ _]
    · simp only [zW_mkZ, zS_mkZ]
      rw [show s₀ - sPrev = mulWeightL2 (fun x ↦ (L_B x)⁻¹) (h10Value w₀ - BPrev) from
        add_sub_cancel_left _ _, mulWeightL2_cancel_inv hLB]
  refine ⟨mkZ s₀ u₀ w₀, hz₀, ?_⟩
  rintro z (hz : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z)
  obtain ⟨hz1, _, _⟩ := (isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp hz
  have hs_z : zS z - sPrev = mulWeightL2 (fun x ↦ (L_B x)⁻¹) (h10Value (zW z) - BPrev) := by
    simpa [mulWeightL2_inv_cancel hLB] using
      congrArg (mulWeightL2 (fun x ↦ (L_B x)⁻¹)) hz.zW_sub_eq.symm
  have hu_z : zU z = bPrev + mulWeightL2 L_b (zS z - sPrev) := sub_eq_iff_eq_add'.mp hz.zU_sub_eq
  have hw_eq : zW z = w₀ := hw_uniq (zW z) fun φ ↦ by
    have hu_rel : (1 / τ : ℝ) • (zU z - uPrev) = mulWeightL2CLM hEff (h10Value (zW z)) - uRhs := by
      rw [mulWeightL2CLM_apply]
      have hu_sub : zU z - uPrev = mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) (h10Value (zW z)) -
          (uPrev - bPrev + mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) BPrev) := by
        rw [hu_z, hs_z, ← mulWeightL2_mul hLb hLB.inv, mulWeightL2_sub hRatio]; abel
      rw [hu_sub, smul_sub, hsmul_wt]
    have hvar := hz1 φ; rw [hu_rel, inner_sub_left] at hvar; linarith
  have hs_eq : zS z = s₀ := by dsimp [s₀]; rw [← hw_eq, ← hs_z, add_sub_cancel]
  exact ext_zSpace hs_eq (by dsimp [u₀]; rw [← hs_eq, hu_z]) hw_eq

/-- **Consistency of the double-splitting linearization**: if the linearized iterates $z_i \in
\mathcal{Z}$ (with uniformly bounded positive weights $L_{b, i}, L_{B, i}$) form a Cauchy
sequence in $\mathcal{Z}$, then $z_i$ converges strongly in $\mathcal{Z}$ to a weak solution of
the time-discrete system. -/
theorem isTimeDiscreteWeakSolution_of_cauchySeq_linearized
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) {τ : ℝ}
    {c_b M_b c_B M_B : ℝ} {L_b L_B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : ∀ i, IsPosBoundedWeight Ω c_b M_b (L_b i))
    (hLB : ∀ i, IsPosBoundedWeight Ω c_B M_B (L_B i)) {z : ℕ → ZSpace Ω}
    (hz : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (z i)) (L_b i) (L_B i) τ (z (i + 1)))
    (hcauchy : CauchySeq z) :
    ∃ zLim : ZSpace Ω,
      Tendsto z atTop (𝓝 zLim) ∧ IsTimeDiscreteWeakSolution b B F f uPrev τ zLim := by
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨hS, hU, hW⟩ := tendsto_zSpace_iff.mp hzLim
  have hS1 := hS.comp (tendsto_add_atTop_nat 1)
  have hU1 := hU.comp (tendsto_add_atTop_nat 1)
  have hW1 := hW.comp (tendsto_add_atTop_nat 1)
  have hS_diff_norm : Tendsto (fun i ↦ ‖zS (z (i + 1)) - zS (z i)‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hS1.sub hS).norm
  have hwt_zero {c M : ℝ} {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
      (hL : ∀ i, IsPosBoundedWeight Ω c M (L i)) :
      Tendsto (fun i ↦ mulWeightL2 (L i) (zS (z (i + 1)) - zS (z i))) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun i ↦ M * ‖zS (z (i + 1)) - zS (z i)‖) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul hS_diff_norm
    rw [mul_zero] at hmaj
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_mulWeightL2_le (hL i) _) hmaj)
  have hb_conv :=
    ((continuous_liftL2Scalar hsplit.lipschitzWith_b hsplit.b_zero).tendsto (zS zLim)).comp hS
  have hB_conv :=
    ((continuous_liftL2Scalar hsplit.lipschitzWith_B hsplit.B_zero).tendsto (zS zLim)).comp hS
  have hF_conv :=
    ((continuous_liftL2Vec hΩ_bdd (hF.lipschitzWith_comp_b hsplit)).tendsto (zS zLim)).comp hS
  have hzU_eq : zU zLim = liftL2Scalar b (zS zLim) := sub_eq_zero.mp (tendsto_nhds_unique
    (hU1.sub hb_conv) ((hwt_zero hLb).congr fun i ↦ ((hz i).zU_sub_eq).symm))
  have hzW_eq : h10Value (zW zLim) = liftL2Scalar B (zS zLim) := sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_h10Value hW1).sub hB_conv) ((hwt_zero hLB).congr fun i ↦ ((hz i).zW_sub_eq).symm))
  refine ⟨zLim, hzLim, ?_⟩
  rw [isTimeDiscreteWeakSolution_iff]
  refine ⟨fun φ ↦ ?_, fun _ ↦ by rw [hzU_eq], fun _ ↦ by rw [hzW_eq]⟩
  have hlhs := (((tendsto_const_nhds (x := (1 / τ : ℝ))).smul
    (hU1.sub (tendsto_const_nhds (x := uPrev)))).inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := h10Value φ))).add
    ((tendsto_h10Grad hW1).inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Grad φ)))
  have hrhs := (hF_conv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Grad φ))).add
    (tendsto_const_nhds (x := f φ))
  exact tendsto_nhds_unique hlhs
    (hrhs.congr fun i ↦ (((isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp (hz i)).1 φ).symm)

end LinearizedWellPosedness

/-! ### Appendix A & Repaired Proposition 2.5: Contraction and Time-Discrete Well-Posedness -/

section ContractionAndWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Uniqueness for the time-discrete weak formulation whenever $\tau > 0$ and $\tau L_F < 2$. -/
theorem timeDiscreteWeakSolution_unique [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ * L_F < 2)
    {z₁ z₂ : ZSpace Ω}
    (hz₁ : IsTimeDiscreteWeakSolution b B F f uPrev τ z₁)
    (hz₂ : IsTimeDiscreteWeakSolution b B F f uPrev τ z₂) : z₁ = z₂ := by
  have hfa1 := (isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution b B F f uPrev τ z₁).mp hz₁
  have hfa2 := (isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution b B F f uPrev τ z₂).mp hz₂
  have hineq := frozenAdvection_contraction_ineq hΩ_bdd hsplit hF hτ hfa1 hfa2
  have hD_nonneg := inner_liftL2Scalar_sub_nonneg hsplit (zS z₁) (zS z₂)
  have hgrad_eq : h10Grad (zW z₁ - zW z₂) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  have hw_eq : zW z₁ = zW z₂ := sub_eq_zero.mp (eq_zero_of_h10Grad_eq_zero hΩ_bdd hgrad_eq)
  have hs_eq : zS z₁ = zS z₂ := eq_of_liftL2Scalar_B_eq hsplit (by
    rw [← hz₁.zW_value_eq, ← hz₂.zW_value_eq, hw_eq])
  exact ext_zSpace hs_eq (by rw [hz₁.zU_eq, hz₂.zU_eq, hs_eq]) hw_eq

/-- **Well-posedness of the time-discrete weak formulation**: on a bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), under `IsSplittingPair`, `IsLinearlyCoercive B`,
`IsAdvectionFlux`, and $\tau \in (0, L_F^{-1})$, the time-discrete system admits a unique weak
solution $z_n = (s_n, u_n, w_n) \in \mathcal{Z}$. -/
theorem existsUnique_timeDiscreteWeakSolution [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B) (hcoerc : IsLinearlyCoercive B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) {τ : ℝ} (hτ : τ ∈ Ioo 0 L_F⁻¹) :
    ∃! z : ZSpace Ω, IsTimeDiscreteWeakSolution b B F f uPrev τ z := by
  have hτ_pos : 0 < τ := hτ.1
  have hτLF_lt : τ * L_F < 1 :=
    (mul_lt_mul_of_pos_right hτ.2 hF.L_F_pos).trans_eq (inv_mul_cancel₀ hF.L_F_pos.ne')
  choose FStep hFStep using fun s ↦
    (existsUnique_frozenAdvectionSolution hΩ_bdd hsplit hcoerc F f uPrev hτ_pos s).exists
  let sIter : ℕ → L2Space Ω := fun k ↦ Nat.rec 0 (fun _ sk ↦ zS (FStep sk)) k
  let zIter : ℕ → ZSpace Ω := fun k ↦ FStep (sIter k)
  let wIter : ℕ → H10Space Ω := fun k ↦ zW (zIter k)
  let E : ℕ → ℝ := fun k ↦
    ⟪liftL2Scalar b (sIter (k + 1)) - liftL2Scalar b (sIter k),
      liftL2Scalar B (sIter (k + 1)) - liftL2Scalar B (sIter k)⟫_ℝ
  have hE_nonneg (k : ℕ) : 0 ≤ E k := inner_liftL2Scalar_sub_nonneg hsplit _ _
  have hstep (k : ℕ) :
      E (k + 1) + (τ / 2) * ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 ≤ (1 / 2) * E k :=
    frozenAdvection_contraction_half hΩ_bdd hsplit hF hτ_pos hτLF_lt.le
      (hFStep (sIter (k + 1))) (hFStep (sIter k))
  have hE_geom (k : ℕ) : E k ≤ (1 / 2 : ℝ) ^ k * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsk := hstep k
      have h1 : E (k + 1) ≤ (1 / 2) * E k :=
        by nlinarith [sq_nonneg ‖h10Grad (wIter (k + 1) - wIter k)‖]
      exact (h1.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq (by ring)
  let q : ℝ := 1 / Real.sqrt 2
  have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
  have hq_sq : q ^ 2 = 1 / 2 := by dsimp [q]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hq_lt_one : q < 1 := by nlinarith [hq_nonneg, show q ^ 2 < 1 ^ 2 by rw [hq_sq]; norm_num]
  let D_P : ℝ := domainDiam Ω ^ 2 + 1
  have hDP_nonneg : 0 ≤ D_P := add_nonneg (sq_nonneg (domainDiam Ω)) zero_le_one
  let C_0 : ℝ := Real.sqrt (D_P * (E 0 / τ))
  have hw_cauchy : CauchySeq wIter := by
    refine cauchySeq_of_le_geometric q C_0 hq_lt_one fun k ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have hg_sq : ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 ≤ (E 0 / τ) * (1 / 2 : ℝ) ^ k := by
      have hsk := hstep k; have hEk1 := hE_nonneg (k + 1)
      have h1 : (τ / 2) * ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 ≤
          (1 / 2) * ((1 / 2 : ℝ) ^ k * E 0) :=
        (by linarith : _ ≤ (1 / 2) * E k).trans
          (mul_le_mul_of_nonneg_left (hE_geom k) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / τ)
      have hl : (2 / τ) * ((τ / 2) * ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2) =
          ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 := by field_simp
      have hr : (2 / τ) * ((1 / 2) * ((1 / 2 : ℝ) ^ k * E 0)) = (E 0 / τ) * (1 / 2 : ℝ) ^ k := by
        field_simp
      linarith
    have hpoin_sq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd (wIter (k + 1) - wIter k)) 2
    have hqk_sq : (q ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, hq_sq]
    have hC0_sq : C_0 ^ 2 = D_P * (E 0 / τ) :=
      Real.sq_sqrt (mul_nonneg hDP_nonneg (div_nonneg (hE_nonneg 0) hτ_pos.le))
    have hrhs_sq : (C_0 * q ^ k) ^ 2 = (domainDiam Ω ^ 2 + 1) * (E 0 / τ) * (1 / 2 : ℝ) ^ k := by
      rw [mul_pow, hC0_sq, hqk_sq]
    have hnorm_sq : ‖wIter (k + 1) - wIter k‖ ^ 2 ≤ (C_0 * q ^ k) ^ 2 := by
      rw [norm_h10_sq_eq (wIter (k + 1) - wIter k), hrhs_sq]
      nlinarith [sq_nonneg (domainDiam Ω)]
    exact le_of_sq_le_sq hnorm_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq_nonneg k))
  obtain ⟨wLim, hwLim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hB_succ : Tendsto (fun k ↦ liftL2Scalar B (sIter (k + 1))) atTop (𝓝 (h10Value wLim)) :=
    (tendsto_h10Value hwLim).congr fun k ↦ (hFStep (sIter k)).zW_value_eq
  obtain ⟨sLim, hBsLim, hsSucc_conv⟩ :=
    tendsto_of_tendsto_liftL2Scalar_B hΩ_bdd hsplit hcoerc hB_succ
  have hs_conv : Tendsto sIter atTop (𝓝 sLim) := (tendsto_add_atTop_iff_nat 1).mp hsSucc_conv
  let uLim : L2Space Ω := liftL2Scalar b sLim
  have hu_conv : Tendsto (fun k ↦ zU (zIter k)) atTop (𝓝 uLim) :=
    (((continuous_liftL2Scalar hsplit.lipschitzWith_b hsplit.b_zero).tendsto sLim).comp
      hsSucc_conv).congr fun k ↦ ((hFStep (sIter k)).zU_eq).symm
  have hF_conv := ((continuous_liftL2Vec hΩ_bdd (hF.lipschitzWith_comp_b hsplit)).tendsto
    sLim).comp hs_conv
  let zLim : ZSpace Ω := mkZ sLim uLim wLim
  have hzLim : IsTimeDiscreteWeakSolution b B F f uPrev τ zLim := by
    rw [isTimeDiscreteWeakSolution_iff]
    refine ⟨fun φ ↦ ?_, fun _ ↦ rfl, fun _ ↦ by rw [zW_mkZ, zS_mkZ, hBsLim]⟩
    have hlhs := (((tendsto_const_nhds (x := (1 / τ : ℝ))).smul
      (hu_conv.sub (tendsto_const_nhds (x := uPrev)))).inner
      (𝕜 := ℝ) (tendsto_const_nhds (x := h10Value φ))).add
      ((tendsto_h10Grad hwLim).inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Grad φ)))
    have hrhs := (hF_conv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Grad φ))).add
      (tendsto_const_nhds (x := f φ))
    exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦
      (((isFrozenAdvectionSolution_iff _ _ _ _ _ _ _ _).mp (hFStep (sIter k))).1 φ).symm)
  exact ⟨zLim, hzLim, fun z hz ↦
    timeDiscreteWeakSolution_unique hΩ_bdd hsplit hF hτ_pos (by linarith) hz hzLim⟩

end ContractionAndWellPosedness

/-! ### Proposition 2.5 (Second Claim): Almost-Everywhere Nonnegativity -/

section Nonnegativity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem exists_negPart_h10
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : H10Space Ω) :
    have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
    ∃ (wNeg : H10Space Ω) (S : Set (EuclideanSpace ℝ (Fin d))),
      ((h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
        fun x ↦ max (-h10Value w x) 0) ∧
      ((h10Grad wNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[DomainMeasure Ω]
        S.indicator (-(h10Grad w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))) ∧
      (∀ᵐ x ∂DomainMeasure Ω, x ∈ S ↔ h10Value w x < 0) ∧
      (∀ v₀ : EuclideanSpace ℝ (Fin d),
        ⟪Lp.const 2 (DomainMeasure Ω) v₀, h10Grad (-wNeg)⟫_ℝ = 0) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  let wNeg : H10Space Ω :=
    ⟨W1p.posPart ENNReal.ofNat_ne_top (-(w : H1Space Ω)),
      W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top (Submodule.neg_mem _ w.property)⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < W1p.value (-(w : H1Space Ω)) x}
  refine ⟨wNeg, S, ?_, ?_, ?_, fun v₀ ↦ ?_⟩
  · rw [h10Value_def, show (wNeg : H1Space Ω) = W1p.posPart ENNReal.ofNat_ne_top
      (-(w : H1Space Ω)) from rfl, W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (-(w : H1Space Ω))),
      W1p.value_neg_ae (w : H1Space Ω)] with x h1 h2
    rw [h1, h2, Pi.neg_apply, ← h10Value_def]
  · rw [h10Grad_def, show (wNeg : H1Space Ω) = W1p.posPart ENNReal.ofNat_ne_top
      (-(w : H1Space Ω)) from rfl]
    filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (-(w : H1Space Ω)),
      Lp.coeFn_neg (h10Grad w)] with x h1 h2
    rw [h1, W1p.gradient_neg, ← h10Grad_def]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  · filter_upwards [W1p.value_neg_ae (w : H1Space Ω)] with x hvneg
    change 0 < W1p.value (-(w : H1Space Ω)) x ↔ h10Value w x < 0
    rw [hvneg, Pi.neg_apply, h10Value_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have h0 : ⟪Lp.const 2 (DomainMeasure Ω) v₀, h10Grad wNeg⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (W1p0.setIntegral_inner_gradient_eq_zero hΩ_bdd wNeg v₀)
      filter_upwards [Lp.coeFn_const 2 (DomainMeasure Ω) v₀] with x hx
      rw [hx, Function.const_apply, real_inner_comm, h10Grad_def wNeg]
    rw [h10Grad_neg, inner_neg_right, h0, neg_zero]

private theorem pointwise_nonneg_est
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτLF_lt : τ * L_F < 1)
    {uP s : ℝ} (huP : 0 ≤ uP) {g gn ΔF : EuclideanSpace ℝ (Fin d)} {vn : ℝ}
    (hcase : (B s < 0 ∧ vn = -B s ∧ gn = -g) ∨ (0 ≤ B s ∧ vn = 0 ∧ gn = 0))
    (hΔF : ΔF = F (b s) - F (b 0)) :
    (τ / 2) * ‖gn‖ ^ 2 ≤ -vn * (b s - uP) + τ * -⟪g, gn⟫_ℝ - τ * -⟪ΔF, gn⟫_ℝ := by
  rcases hcase with ⟨hBs, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · have hs_neg : s < 0 := by
      by_contra hge; linarith [hsplit.B_zero ▸ hsplit.monotone_B (not_lt.mp hge)]
    have hb_nonpos : b s ≤ 0 := hsplit.b_zero ▸ hsplit.monotone_b hs_neg.le
    have hprod : |b s - b 0| * |B s - B 0| ≤ -(-B s) * (b s - uP) := by
      rw [neg_neg, hsplit.b_zero, hsplit.B_zero, sub_zero, sub_zero, abs_of_nonpos hb_nonpos,
        abs_of_neg hBs]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos huP hBs.le]
    have hg_in : -⟪g, -g⟫_ℝ = ‖-g‖ ^ 2 := by
      rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_neg]
    have hF_y : -⟪ΔF, -g⟫_ℝ ≤ (L_F / 2) * (|b s - b 0| * |B s - B 0|) + (1 / 2) * ‖-g‖ ^ 2 := by
      have hFb := hF.norm_comp_b_sub_sq_le s 0
      rw [← hΔF, mul_assoc] at hFb
      have hcs : -⟪ΔF, -g⟫_ℝ ≤ ‖ΔF‖ * ‖-g‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-ΔF) (-g)
      linarith [hcs, sq_nonneg (‖ΔF‖ - ‖-g‖)]
    rw [hg_in]
    nlinarith [mul_nonneg (abs_nonneg (b s - b 0)) (abs_nonneg (B s - B 0))]
  · simp

private theorem ae_integrand_nonneg_est
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {uPrev : L2Space Ω} {τ : ℝ} (hτ_pos : 0 < τ) (hτLF_lt : τ * L_F < 1)
    (huPrev : 0 ≤ᵐ[DomainMeasure Ω] uPrev) {z : ZSpace Ω}
    {wNeg : H10Space Ω} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hwNeg_val : (h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ max (-h10Value (zW z) x) 0)
    (hwNeg_grad : (h10Grad wNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[DomainMeasure Ω]
      S.indicator (-(h10Grad (zW z) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))))
    (hS_iff : ∀ᵐ x ∂DomainMeasure Ω, x ∈ S ↔ h10Value (zW z) x < 0)
    (hW_eq_BS : (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ B (zS z x))
    (hU_eq_bS : (zU z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ b (zS z x))
    (ΔF₀ : L2VecSpace Ω)
    (hΔF : ∀ᵐ x ∂DomainMeasure Ω, ΔF₀ x = F (b (zS z x)) - F (b 0)) :
    (fun x ↦ (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ) ≤ᵐ[DomainMeasure Ω]
      fun x ↦ (⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
        τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) -
        τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ := by
  have hnV : (h10Value (-wNeg) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      -h10Value wNeg := by rw [h10Value_neg]; exact Lp.coeFn_neg _
  have hnG : (h10Grad (-wNeg) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[DomainMeasure Ω] -h10Grad wNeg := by rw [h10Grad_neg]; exact Lp.coeFn_neg _
  filter_upwards [huPrev, hwNeg_val, hwNeg_grad, hS_iff, hW_eq_BS, hU_eq_bS, hΔF,
    Lp.coeFn_sub (zU z) uPrev, hnV, hnG]
    with x huP hv hg hS hWB hUb hΔFx hsubU hnegV hnegG
  have ht1 : ⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ =
      -(h10Value wNeg x) * (b (zS z x) - uPrev x) := by
    rw [RCLike.inner_apply, conj_trivial, hsubU, Pi.sub_apply, hUb, hnegV, Pi.neg_apply]
  have ht2 : ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ = -⟪h10Grad (zW z) x, h10Grad wNeg x⟫_ℝ := by
    rw [hnegG, Pi.neg_apply, inner_neg_right]
  have ht3 : ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ = -⟪ΔF₀ x, h10Grad wNeg x⟫_ℝ := by
    rw [hnegG, Pi.neg_apply, inner_neg_right]
  change (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ ≤
    (⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
      τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) -
      τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ
  rw [real_inner_self_eq_norm_sq, ht1, ht2, ht3]
  refine pointwise_nonneg_est hsplit hF hτ_pos hτLF_lt huP ?_ hΔFx
  by_cases hcond : x ∈ S
  · have hBx : B (zS z x) < 0 := hWB ▸ hS.mp hcond
    exact Or.inl ⟨hBx, by rw [hv, hWB, max_eq_left (neg_nonneg.mpr hBx.le)],
      by rw [hg, Set.indicator_of_mem hcond, Pi.neg_apply]⟩
  · have hBx : 0 ≤ B (zS z x) := hWB ▸ not_lt.mp (mt hS.mpr hcond)
    exact Or.inr ⟨hBx, by rw [hv, hWB, max_eq_right (neg_nonpos.mpr hBx)],
      by rw [hg, Set.indicator_of_notMem hcond]⟩

private theorem grad_negPart_eq_zero_of_comb_le [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {uPrev : L2Space Ω} {τ : ℝ} (hτ_pos : 0 < τ) (hτLF_lt : τ * L_F < 1)
    (huPrev : 0 ≤ᵐ[DomainMeasure Ω] uPrev) {z : ZSpace Ω}
    {wNeg : H10Space Ω} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hwNeg_val : (h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ max (-h10Value (zW z) x) 0)
    (hwNeg_grad : (h10Grad wNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[DomainMeasure Ω]
      S.indicator (-(h10Grad (zW z) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))))
    (hS_iff : ∀ᵐ x ∂DomainMeasure Ω, x ∈ S ↔ h10Value (zW z) x < 0)
    (hW_eq_BS : (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ B (zS z x))
    (hU_eq_bS : (zU z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ b (zS z x))
    (ΔF₀ : L2VecSpace Ω)
    (hΔF_ae : ∀ᵐ x ∂DomainMeasure Ω, ΔF₀ x = F (b (zS z x)) - F (b 0))
    (hcomb_le : ⟪zU z - uPrev, h10Value (-wNeg)⟫_ℝ +
      τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ - τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ ≤ 0) :
    wNeg = 0 := by
  have hi0 := (L2.integrable_inner (𝕜 := ℝ) (h10Grad wNeg) (h10Grad wNeg)).const_mul (τ / 2)
  have hi1 := L2.integrable_inner (𝕜 := ℝ) (zU z - uPrev) (h10Value (-wNeg))
  have hi2 := (L2.integrable_inner (𝕜 := ℝ) (h10Grad (zW z)) (h10Grad (-wNeg))).const_mul τ
  have hi3 := (L2.integrable_inner (𝕜 := ℝ) ΔF₀ (h10Grad (-wNeg))).const_mul τ
  have hi12 : Integrable (fun x ↦ ⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
      τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) (DomainMeasure Ω) := hi1.add hi2
  have hi123 : Integrable (fun x ↦ (⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
      τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) -
      τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ) (DomainMeasure Ω) := hi12.sub hi3
  have hint_mono : (∫ x, (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ ∂DomainMeasure Ω) ≤
      ∫ x, (⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
        τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) -
        τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ ∂DomainMeasure Ω :=
    integral_mono_ae hi0 hi123
      (ae_integrand_nonneg_est hsplit hF hτ_pos hτLF_lt huPrev hwNeg_val hwNeg_grad hS_iff
        hW_eq_BS hU_eq_bS ΔF₀ hΔF_ae)
  have hd0 : (τ / 2) * ‖h10Grad wNeg‖ ^ 2 =
      ∫ x, (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ ∂DomainMeasure Ω := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  have hd1 := L2.inner_def (𝕜 := ℝ) (zU z - uPrev) (h10Value (-wNeg))
  have hd2 : τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ =
      ∫ x, τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ ∂DomainMeasure Ω := by
    rw [L2.inner_def, ← integral_const_mul]
  have hd3 : τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ =
      ∫ x, τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ ∂DomainMeasure Ω := by
    rw [L2.inner_def, ← integral_const_mul]
  have hadd_int := integral_add hi1 hi2
  have hsub_int := integral_sub hi12 hi3
  have hgrad_le : (τ / 2) * ‖h10Grad wNeg‖ ^ 2 ≤ 0 := by
    linarith [hint_mono, hd0, hd1, hd2, hd3, hadd_int, hsub_int, hcomb_le]
  exact eq_zero_of_h10Grad_eq_zero hΩ_bdd
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))))

/-- **Nonnegativity of time-discrete weak solutions**:
if $u_{n-1} \ge 0$ a.e. and $\langle f, \varphi \rangle \ge 0$ for every a.e. nonnegative
$\varphi \in H^1_0(\Omega)$, then any weak solution $z_n = (s_n, u_n, w_n) \in \mathcal{Z}$ of
the time-discrete system for $\tau \in (0, L_F^{-1})$ satisfies $s_n \ge 0$, $u_n \ge 0$, and
$w_n \ge 0$ a.e. in $\Omega$. -/
theorem ae_nonneg_of_isTimeDiscreteWeakSolution [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : τ ∈ Ioo 0 L_F⁻¹)
    (huPrev : 0 ≤ᵐ[DomainMeasure Ω] uPrev)
    (hf : ∀ φ : H10Space Ω, (∀ᵐ x ∂DomainMeasure Ω, 0 ≤ h10Value φ x) → 0 ≤ f φ)
    {z : ZSpace Ω} (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z) :
    (0 ≤ᵐ[DomainMeasure Ω] zS z) ∧ (0 ≤ᵐ[DomainMeasure Ω] zU z) ∧
      (0 ≤ᵐ[DomainMeasure Ω] h10Value (zW z)) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  have hτ_pos : 0 < τ := hτ.1
  have hτLF_lt : τ * L_F < 1 :=
    (mul_lt_mul_of_pos_right hτ.2 hF.L_F_pos).trans_eq (inv_mul_cancel₀ hF.L_F_pos.ne')
  obtain ⟨wNeg, S, hwNeg_val, hwNeg_grad, hS_iff, hconst_orth⟩ := exists_negPart_h10 hΩ_bdd (zW z)
  have hf_nonpos : f (-wNeg) ≤ 0 := by
    rw [map_neg, neg_nonpos]; exact hf wNeg (hwNeg_val.mono fun _ hx ↦ hx.symm ▸ le_max_right _ _)
  let F0Lp : L2VecSpace Ω := Lp.const 2 (DomainMeasure Ω) (F (b 0))
  have hF0_orth : ⟪F0Lp, h10Grad (-wNeg)⟫_ℝ = 0 := hconst_orth (F (b 0))
  let Fz : L2VecSpace Ω := liftL2Vec (fun r ↦ F (b r)) (zS z)
  let ΔF₀ : L2VecSpace Ω := Fz - F0Lp
  have hfa := (isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution b B F f uPrev τ z).mp hz
  have hvar : ⟪zU z - uPrev, h10Value (-wNeg)⟫_ℝ + τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ =
      τ * ⟪Fz, h10Grad (-wNeg)⟫_ℝ + τ * f (-wNeg) := hfa.first_eq_mul_tau hτ_pos.ne' (-wNeg)
  have hF_sub : ⟪Fz, h10Grad (-wNeg)⟫_ℝ - ⟪F0Lp, h10Grad (-wNeg)⟫_ℝ =
      ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ := (inner_sub_left _ _ _).symm
  have hτF : τ * ⟪Fz, h10Grad (-wNeg)⟫_ℝ = τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ :=
    congrArg (τ * ·) (by linarith [hF_sub, hF0_orth])
  have hcomb_le : ⟪zU z - uPrev, h10Value (-wNeg)⟫_ℝ +
      τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ - τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ ≤ 0 := by
    linarith [hvar, hτF, mul_nonpos_of_nonneg_of_nonpos hτ_pos.le hf_nonpos]
  have hW_eq_BS : (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ B (zS z x) := by
    rw [hz.zW_value_eq]
    exact coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z)
  have hU_eq_bS : (zU z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ b (zS z x) := by
    rw [hz.zU_eq]
    exact coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (zS z)
  have hΔF_ae : ∀ᵐ x ∂DomainMeasure Ω, ΔF₀ x = F (b (zS z x)) - F (b 0) := by
    filter_upwards [Lp.coeFn_sub Fz F0Lp,
      coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd (hF.lipschitzWith_comp_b hsplit) (zS z),
      Lp.coeFn_const 2 (DomainMeasure Ω) (F (b 0))] with x hsub hFx hF0
    rw [hsub, Pi.sub_apply, hFx, hF0, Function.const_apply]
  have hwNeg0 : wNeg = 0 := grad_negPart_eq_zero_of_comb_le hΩ_bdd hsplit hF hτ_pos hτLF_lt
    huPrev hwNeg_val hwNeg_grad hS_iff hW_eq_BS hU_eq_bS ΔF₀ hΔF_ae hcomb_le
  have hw_nonneg : 0 ≤ᵐ[DomainMeasure Ω] h10Value (zW z) := by
    have h0 : (h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] 0 := by
      rw [hwNeg0, h10Value_zero]; exact Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)
    filter_upwards [hwNeg_val, h0] with x hx1 hx0
    have hm : max (-h10Value (zW z) x) 0 ≤ 0 := by rw [← hx1, hx0]; rfl
    linarith [le_max_left (-h10Value (zW z) x) 0]
  have hs_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z := by
    filter_upwards [hw_nonneg, hW_eq_BS] with x hwx hBx
    change 0 ≤ h10Value (zW z) x at hwx
    change 0 ≤ zS z x
    by_contra hlt
    linarith [hwx, hBx, hsplit.B_zero ▸ hsplit.strictMono_B (not_le.mp hlt)]
  have hu_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zU z := by
    filter_upwards [hs_nonneg, hU_eq_bS] with x hsx hbx
    change 0 ≤ zU z x; rw [hbx]; exact hsplit.b_zero ▸ hsplit.monotone_b hsx
  exact ⟨hs_nonneg, hu_nonneg, hw_nonneg⟩

end Nonnegativity

/-! ### 1D Counterexample Without `IsLinearlyCoercive B` (`README.md#formalization-notes` Item 3) -/

section NonCoerciveCounterexample

/-- Bounded open interval $(-1, 1) \subseteq \mathbb{R}^1$ used for the non-coercive $B$
counterexample. -/
def counterexampleDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{ x | x 0 ∈ Ioo (-1 : ℝ) 1 }, isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩

theorem isBounded_counterexampleDomain :
    IsBounded (counterexampleDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  exact ⟨hx.1.le, hx.2.le⟩

theorem nonempty_counterexampleDomain :
    (counterexampleDomain : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  ⟨0, by simp [counterexampleDomain]⟩

/-- Splitting function $B(s) = s$ for $s \ge 0$ and $\frac{1}{2}(-1 + (1 - s)^{-2})$ for $s < 0$,
satisfying all hypotheses of `IsSplittingPair` with $\Phi = \mathrm{id}$ and $b = \mathrm{id}$ yet
bounded below by $-1/2$. -/
noncomputable def counterexampleB (s : ℝ) : ℝ :=
  if 0 ≤ s then s else (1 / 2 : ℝ) * (-1 + ((1 - s) ^ 2)⁻¹)

private noncomputable def counterexampleBDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 else ((1 - s) ^ 3)⁻¹

private theorem counterexampleB_of_nonneg {s : ℝ} (hs : 0 ≤ s) : counterexampleB s = s := by
  unfold counterexampleB; split_ifs; rfl

private theorem counterexampleB_of_neg {s : ℝ} (hs : s < 0) :
    counterexampleB s = (1 / 2 : ℝ) * (-1 + ((1 - s) ^ 2)⁻¹) := by
  unfold counterexampleB; split_ifs with h
  · linarith
  · rfl

private theorem counterexampleBDeriv_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    counterexampleBDeriv s = 1 := by
  unfold counterexampleBDeriv; split_ifs; rfl

private theorem counterexampleBDeriv_of_neg {s : ℝ} (hs : s < 0) :
    counterexampleBDeriv s = ((1 - s) ^ 3)⁻¹ := by
  unfold counterexampleBDeriv; split_ifs with h
  · linarith
  · rfl

theorem gt_neg_half_counterexampleB (s : ℝ) : -1 / 2 < counterexampleB s := by
  unfold counterexampleB; split_ifs with hs
  · linarith
  · linarith [inv_pos.mpr (sq_pos_of_pos (by linarith : 0 < 1 - s))]

theorem not_isLinearlyCoercive_counterexampleB : ¬ IsLinearlyCoercive counterexampleB := by
  rw [isLinearlyCoercive_iff]; rintro ⟨c_B, hc_B, C_B, hC_B, hlb⟩
  let s : ℝ := -((C_B + 1) / c_B)
  have hs_neg : s < 0 := neg_lt_zero.mpr (div_pos (by linarith) hc_B)
  have hBs_nonpos : counterexampleB s ≤ 0 := by
    rw [counterexampleB_of_neg hs_neg]
    linarith [inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ (1 - s) ^ 2)]
  have h1 := hlb s; rw [abs_of_neg hs_neg, abs_of_nonpos hBs_nonpos] at h1
  have hcs : c_B * -s - C_B = 1 := by dsimp [s]; field_simp; ring
  linarith [gt_neg_half_counterexampleB s]

private theorem hasDerivAt_negBranch {s : ℝ} (hs : s ≤ 0) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (-1 + ((1 - r) ^ 2)⁻¹)) (((1 - s) ^ 3)⁻¹) s := by
  have h1s_pos : 0 < 1 - s := by linarith
  have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
  have hd2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) ((2 : ℕ) * (1 - s) ^ (2 - 1) * (-1)) s :=
    hd1.pow 2
  refine (((hd2.inv (pow_ne_zero 2 h1s_pos.ne')).const_add (-1)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  have hne : 1 - s ≠ 0 := h1s_pos.ne'; field_simp; ring

private theorem hasDerivAt_counterexampleB (s : ℝ) :
    HasDerivAt counterexampleB (counterexampleBDeriv s) s := by
  have hright : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt counterexampleB (counterexampleBDeriv x)
      (Ici 0) x := fun x hx ↦ by
    rw [counterexampleBDeriv_of_nonneg hx]
    exact (hasDerivAt_id x).hasDerivWithinAt.congr
      (fun r hr ↦ counterexampleB_of_nonneg hr) (counterexampleB_of_nonneg hx)
  have hleft : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt counterexampleB (counterexampleBDeriv x)
      (Iic 0) x := fun x hx ↦ by
    have hd := (hasDerivAt_negBranch hx).hasDerivWithinAt (s := Iic 0)
    have hval : counterexampleBDeriv x = ((1 - x) ^ 3)⁻¹ := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · rw [counterexampleBDeriv_of_nonneg le_rfl]; norm_num
      · exact counterexampleBDeriv_of_neg hlt
    rw [hval]
    refine hd.congr (fun r hr ↦ ?_) ?_
    · rcases eq_or_lt_of_le (hr : r ≤ 0) with rfl | hlt
      · rw [counterexampleB_of_nonneg le_rfl]; norm_num
      · exact counterexampleB_of_neg hlt
    · rcases eq_or_lt_of_le hx with rfl | hlt
      · rw [counterexampleB_of_nonneg le_rfl]; norm_num
      · exact counterexampleB_of_neg hlt
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · exact (hright s hs.le).hasDerivAt (Ici_mem_nhds hs)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact (hleft 0 le_rfl).union (hright 0 le_rfl)
  · exact (hleft s hs.le).hasDerivAt (Iic_mem_nhds hs)

private theorem continuous_counterexampleBDeriv : Continuous counterexampleBDeriv := by
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), continuousOn_union_iff_of_isClosed
    isClosed_Iic isClosed_Ici]
  refine ⟨ContinuousOn.congr (f := fun r : ℝ ↦ ((1 - r) ^ 3)⁻¹) ?_ fun r hr ↦ ?_,
    (continuousOn_const (c := (1 : ℝ))).congr fun r hr ↦ counterexampleBDeriv_of_nonneg hr⟩
  · have hc : Continuous (fun r : ℝ ↦ (1 - r) ^ 3) := (continuous_const.sub continuous_id).pow 3
    exact hc.continuousOn.inv₀ fun r hr ↦ pow_ne_zero 3 (by linarith [mem_Iic.mp hr])
  · rcases eq_or_lt_of_le (mem_Iic.mp hr) with rfl | hlt
    · rw [counterexampleBDeriv_of_nonneg le_rfl]; norm_num
    · exact counterexampleBDeriv_of_neg hlt

/-- The identity nonlinearity satisfies `IsDiffusionPhi ⊤ id`. -/
theorem isDiffusionPhi_counterexample : IsDiffusionPhi ⊤ id where
  omega_cases := Or.inr rfl
  nonneg_on := fun _ hu ↦ (mem_admissibleHalfOpen_iff.mp hu).1
  locallyLipschitz_on := fun _ _ _ ↦ ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  ae_differentiable_on := Eventually.of_forall fun _ ↦ differentiableAt_id
  strictMonoOn := strictMono_id.strictMonoOn _
  map_zero := rfl
  zero_regularity := Or.inl ⟨1, one_pos, (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt⟩

/-- The splitting axioms `IsSplittingPair ⊤ id id counterexampleB` hold for
$(\omega, \Phi, b, B) = (\infty, \mathrm{id}, \mathrm{id}, \mathrm{counterexampleB})$. -/
theorem isSplittingPair_counterexample : IsSplittingPair ⊤ id id counterexampleB := by
  have hderiv_eq : deriv counterexampleB = counterexampleBDeriv :=
    funext fun s ↦ (hasDerivAt_counterexampleB s).deriv
  have hB_pos (s : ℝ) : 0 < deriv counterexampleB s := by
    rw [hderiv_eq]; unfold counterexampleBDeriv; split_ifs with hs
    · exact one_pos
    · exact inv_pos.mpr (pow_pos (by linarith) 3)
  have hB_le_one (s : ℝ) : deriv counterexampleB s ≤ 1 := by
    rw [hderiv_eq]; unfold counterexampleBDeriv; split_ifs with hs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  exact
    { contDiff_b := contDiff_id
      contDiff_B := contDiff_one_iff_deriv.mpr
        ⟨fun s ↦ (hasDerivAt_counterexampleB s).differentiableAt,
          hderiv_eq ▸ continuous_counterexampleBDeriv⟩
      b_zero := rfl
      B_zero := by rw [counterexampleB_of_nonneg le_rfl]
      deriv_b_nonneg := fun _ ↦ by simp
      deriv_b_le_one := fun _ ↦ by simp
      deriv_B_nonneg := fun s ↦ (hB_pos s).le
      deriv_B_le_one := hB_le_one
      deriv_sum_ge_one := fun s ↦ by rw [deriv_id]; linarith [hB_pos s]
      strictMono_B := strictMono_of_deriv_pos hB_pos
      b_le_omega := fun _ _ ↦ le_top
      comp_eq_of_lt := fun _ hs _ ↦ counterexampleB_of_nonneg hs
      ge_of_eq_omega := fun s _ htop ↦ absurd htop (EReal.coe_ne_top s) }

/-- The zero flux satisfies `IsAdvectionFlux` with $L_F = 1$. -/
theorem isAdvectionFlux_counterexample :
    IsAdvectionFlux (d := 1) ⊤ id id counterexampleB 0 1 where
  L_F_pos := one_pos
  norm_sub_sq_le_on := fun _ _ _ _ ↦ by
    simp only [Pi.zero_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_mul, id_eq]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  norm_comp_b_sub_sq_le := fun _ _ ↦ by
    simp only [Pi.zero_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_mul, id_eq]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Zero initial data $u_0 = 0$ satisfies `IsValidInitialData` on `counterexampleDomain`. -/
theorem isValidInitialData_counterexample :
    IsValidInitialData counterexampleDomain ⊤ id 0 where
  memLp_top := MemLp.zero
  ae_nonneg := Eventually.of_forall fun _ ↦ le_rfl
  ae_upper := Or.inr ⟨1, one_pos, Eventually.of_forall fun _ ↦ le_top⟩

private abbrev ioo1D : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private noncomputable def coordEquiv1D : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { toLinearEquiv :=
      { toFun := fun x ↦ x 0, invFun := fun t ↦ WithLp.toLp 2 fun _ ↦ t
        left_inv := fun x ↦ by ext i; rw [Fin.eq_zero i]
        right_inv := fun _ ↦ rfl
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    norm_map' := fun x ↦ by
      change ‖x 0‖ = ‖x‖
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] }

private noncomputable def toIntervalW1p :
    H1Space counterexampleDomain →L[ℝ] W1p volume ioo1D 2 :=
  W1p.compAffineIsometryEquivL coordEquiv1D.toAffineIsometryEquiv.symm rfl

/-- Point-evaluation functional $\delta_0 \in H^{-1}(-1, 1)$ taking $w \in H^1_0(-1, 1)$ to the
value of its continuous representative at $0$. -/
noncomputable def deltaZero1D : HMinusOneSpace counterexampleDomain :=
  ((ContinuousMap.evalCLM ℝ (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)).comp
    (W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1))).comp
    (toIntervalW1p.comp (w1p0Submodule volume counterexampleDomain 2).toSubmodule.subtypeL)

/-- Distributional source $f = -10\delta_0 \in H^{-1}(-1, 1)$ for the counterexample. -/
noncomputable def counterexampleSource : HMinusOneSpace counterexampleDomain :=
  (-10 : ℝ) • deltaZero1D

private theorem rep_ge_of_ae_ge {c : ℝ} {u : W1p volume ioo1D 2}
    (hu : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), c ≤ W1p.value u t)
    (x : Icc (-1 : ℝ) 1) :
    c ≤ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) u x := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  let rep := W1p.intervalRepresentativeL hab u
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), c ≤ rep (projIcc (-1) 1 hab.le t) := by
    filter_upwards [hu, W1p.value_ae_eq_intervalRepresentativeL hab u] with t h1 h2
    rwa [← h2]
  by_contra hlt; replace hlt : rep x < c := not_le.mp hlt
  have hopen : IsOpen {y : Icc (-1 : ℝ) 1 | rep y < c} := isOpen_lt rep.continuous continuous_const
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hlt
  have hx1 : -1 ≤ (x : ℝ) := x.2.1; have hx2 : (x : ℝ) ≤ 1 := x.2.2
  let a := max (-1 : ℝ) ((x : ℝ) - r / 2); let b := min (1 : ℝ) ((x : ℝ) + r / 2)
  have hab' : a < b := by
    dsimp [a, b]; rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_ioo : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hlt_on : ∀ t ∈ Ioo a b, rep (projIcc (-1) 1 hab.le t) < c := fun t ht ↦ by
    have ht_icc : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hsub_ioo ht)
    rw [projIcc_of_mem hab.le ht_icc]; apply hr_sub
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right (-1) ((x : ℝ) - r / 2)).trans_lt ht.1],
      by linarith [ht.2.trans_le (min_le_right 1 ((x : ℝ) + r / 2))]⟩
  have hnull : volume.restrict (Ioo (-1 : ℝ) 1) (Ioo a b) = 0 := by
    rw [ae_iff] at hae; exact measure_mono_null (fun t ht ↦ not_le.mpr (hlt_on t ht)) hae
  rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_self_of_subset_left hsub_ioo,
    Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')).ne' hnull

private theorem false_of_half_interval_ode {W σ : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 5 ≤ c₀) (hσ_int : IntegrableOn σ (Ioo 0 1))
    (hW_ge : ∀ t ∈ Icc (0 : ℝ) 1, -1 / 2 ≤ W t) (hW1 : W 1 = 0)
    (hW_ftc : ∀ t ∈ Icc (0 : ℝ) 1,
      W t - W 0 = ∫ r in (0 : ℝ)..t, (c₀ + ∫ u in (0 : ℝ)..r, 2 * σ u))
    (hWB : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), W t = counterexampleB (σ t)) : False := by
  have h2σ_int : IntegrableOn (fun u ↦ 2 * σ u) (Ioo 0 1) := hσ_int.const_mul 2
  let G : ℝ → ℝ := fun r ↦ c₀ + ∫ u in (0 : ℝ)..r, 2 * σ u
  have hG0 : G 0 = c₀ := by simp [G]
  have hG_cont : ContinuousOn G (Icc 0 1) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo h2σ_int
      (by norm_num))
  let K : Set ℝ := Icc 0 1 ∩ G ⁻¹' Iic 1
  have hK_closed : IsClosed K := hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hK_nonempty : K.Nonempty := by
    by_contra hne
    have hgt : ∀ r ∈ Icc (0 : ℝ) 1, 1 ≤ G r := fun r hr ↦
      le_of_lt (not_le.mp fun hle ↦ hne ⟨r, hr, hle⟩)
    have hint : (1 : ℝ) ≤ ∫ r in (0 : ℝ)..1, G r := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
        intervalIntegrable_const (hG_cont.intervalIntegrable_of_Icc (by norm_num)) hgt
      simpa [intervalIntegral.integral_const] using h
    linarith [hW_ftc 1 (by norm_num), hW1, hW_ge 0 (by norm_num)]
  let tStar : ℝ := sInf K
  have htStar_mem : tStar ∈ K :=
    (isCompact_Icc.of_isClosed_subset hK_closed inter_subset_left).sInf_mem hK_nonempty
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by
    have hle1 : G tStar ≤ 1 := htStar_mem.2; rw [← h0, hG0] at hle1; linarith
  have h2t_le : ∀ t ∈ Ioo 0 tStar, 2 * t ≤ 1 + 2 * W t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans htStar_mem.1.2⟩
    have hG_on : ∀ r ∈ Icc 0 t, 1 ≤ G r := fun r hr ↦ le_of_lt (not_le.mp fun hle ↦
      notMem_of_lt_csInf (hr.2.trans_lt ht.2) ⟨0, fun _ hx ↦ hx.1.1⟩
        ⟨⟨hr.1, hr.2.trans ht_icc.2⟩, hle⟩)
    have hint : t ≤ ∫ r in (0 : ℝ)..t, G r := by
      have h := intervalIntegral.integral_mono_on (μ := volume) ht.1.le intervalIntegrable_const
        ((hG_cont.mono (Icc_subset_Icc_right ht_icc.2)).intervalIntegrable_of_Icc ht.1.le) hG_on
      simpa [intervalIntegral.integral_const] using h
    linarith [hW_ftc t ht_icc, hW_ge 0 (by norm_num)]
  have hσ_lb : ∀ᵐ t ∂volume.restrict (Ioc 0 tStar),
      -Real.sqrt 2 * t ^ (-1 / 2 : ℝ) ≤ 2 * σ t := by
    have hWB_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htStar_mem.1.2) hWB
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hWB_sub, ae_restrict_mem measurableSet_Ioo] with t hBt ht
    have h2t := h2t_le t ht
    rcases le_or_gt 0 (σ t) with hσ | hσ
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg 2))
        (Real.rpow_nonneg ht.1.le _)).trans (by linarith)
    · rw [hBt, counterexampleB_of_neg hσ] at h2t
      have hinv : 2 * t ≤ ((1 - σ t) ^ 2)⁻¹ := by linarith
      have hsq_le : (1 - σ t) ^ 2 ≤ (2 * t)⁻¹ :=
        (le_inv_comm₀ (mul_pos zero_lt_two ht.1) (sq_pos_of_pos (by linarith))).mp hinv
      have hrpow_sq : (Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) ^ 2 = 2 * t⁻¹ := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul ht.1.le]; norm_num; exact Real.rpow_neg_one t
      have h4sq : (2 * (1 - σ t)) ^ 2 ≤ (Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [hrpow_sq]
        calc (2 * (1 - σ t)) ^ 2 = 4 * (1 - σ t) ^ 2 := by ring
          _ ≤ 4 * (2 * t)⁻¹ := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = 2 * t⁻¹ := by field_simp; ring
      have hle_lin := le_of_sq_le_sq h4sq (mul_nonneg (Real.sqrt_nonneg 2)
        (Real.rpow_nonneg ht.1.le _))
      linarith
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ -Real.sqrt 2 * t ^ (-1 / 2 : ℝ))
      volume 0 tStar :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (-Real.sqrt 2)
  have hint_2σ : IntervalIntegrable (fun u ↦ 2 * σ u) volume 0 tStar :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htStar_pos.le).mpr
      (h2σ_int.mono_set (Ioo_subset_Ioo_right htStar_mem.1.2))
  have hint_le : (∫ t in (0 : ℝ)..tStar, -Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) ≤
      ∫ u in (0 : ℝ)..tStar, 2 * σ u := by
    rw [intervalIntegral.integral_of_le htStar_pos.le,
      intervalIntegral.integral_of_le htStar_pos.le]
    exact integral_mono_ae hint_rpow.1 hint_2σ.1 hσ_lb
  have hrpow_val : (∫ t in (0 : ℝ)..tStar, -Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) =
      -2 * Real.sqrt 2 * tStar ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num; ring
  have htStar_rpow_le : tStar ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow htStar_pos.le htStar_mem.1.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hprod_le := mul_le_mul_of_nonneg_left htStar_rpow_le
    (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
  have hGtStar_le : G tStar ≤ 1 := htStar_mem.2
  have hGtStar_eq : (∫ u in (0 : ℝ)..tStar, 2 * σ u) = G tStar - c₀ := by simp [G]
  have h2_le_sqrt2 : (2 : ℝ) ≤ Real.sqrt 2 := by linarith
  have hsq_bad : (2 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h2_le_sqrt2 2
  rw [Real.sq_sqrt (by norm_num)] at hsq_bad; norm_num at hsq_bad

/-- **Counterexample without linear coercivity of $B$**: on $\Omega = (-1, 1)$ with
$(\omega, \Phi, b, B) = (\infty, \mathrm{id}, \mathrm{id}, \mathrm{counterexampleB})$, $\bm{F} = 0$,
$u_{n-1} = 0$, $\tau = 1/2 \in (0, L_F^{-1})$, and $f = -10\delta_0 \in H^{-1}(\Omega)$, the
time-discrete weak formulation admits **no** solution in $\mathcal{Z}$. -/
theorem not_exists_isTimeDiscreteWeakSolution_counterexample :
    ¬ ∃ z : ZSpace counterexampleDomain,
      IsTimeDiscreteWeakSolution id counterexampleB 0 counterexampleSource 0 (1 / 2) z := by
  rintro ⟨z, hz⟩
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hΩ_bdd := isBounded_counterexampleDomain
  have hsplit := isSplittingPair_counterexample
  have hmp : MeasurePreserving coordEquiv1D.symm (volume.restrict (Ioo (-1 : ℝ) 1))
      (DomainMeasure counterexampleDomain) :=
    coordEquiv1D.symm.measurePreserving.restrict_preimage counterexampleDomain.isOpen.measurableSet
  let w := zW z; let w₁ := toIntervalW1p (w : H1Space counterexampleDomain)
  let rep := W1p.intervalRepresentativeL hab w₁
  let W_fn : ℝ → ℝ := fun t ↦ rep (projIcc (-1) 1 hab.le t)
  let g : ℝ → ℝ := W1p.gradient w₁
  let s₁ : ℝ → ℝ := fun t ↦ zS z (coordEquiv1D.symm t)
  have hs₁_int : IntegrableOn s₁ (Ioo (-1 : ℝ) 1) := by
    have : IsFiniteMeasure (DomainMeasure counterexampleDomain) :=
      isFiniteMeasure_domainMeasure hΩ_bdd
    exact (hmp.integrable_comp_emb coordEquiv1D.symm.toHomeomorph.measurableEmbedding).mpr
      ((Lp.memLp (zS z)).integrable one_le_two)
  have htrace0 : W1p.intervalTraceL hab w₁ = 0 :=
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
      (W1p.compAffineIsometryEquivL_mem_w1p0Submodule _ rfl w.property)
  rw [W1p.intervalTraceL_apply] at htrace0
  have hW_neg1 : W_fn (-1) = 0 := by
    simpa [W_fn, projIcc_of_mem hab.le (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)] using
      congrArg Prod.fst htrace0
  have hW_pos1 : W_fn 1 = 0 := by
    simpa [W_fn, projIcc_of_mem hab.le (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)] using
      congrArg Prod.snd htrace0
  have hWB_1d : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), W_fn t = counterexampleB (s₁ t) := by
    have hW_B : (h10Value w : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[DomainMeasure counterexampleDomain]
        fun x ↦ counterexampleB (zS z x) := by
      rw [hz.zW_value_eq]
      exact coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z)
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab w₁,
      W1p.value_compAffineIsometryEquivL_ae (p := 2) coordEquiv1D.toAffineIsometryEquiv.symm
        (U := ioo1D) (V := counterexampleDomain) rfl (w : H1Space _),
      hmp.quasiMeasurePreserving.ae hW_B] with t hrep hcomp hB
    have hcomp' : W1p.value w₁ t = W1p.value (w : H1Space counterexampleDomain)
        (coordEquiv1D.symm t) := hcomp
    rw [show W_fn t = rep (projIcc (-1) 1 hab.le t) from rfl, ← hrep, hcomp', ← h10Value_def, hB]
  have hW_ge : ∀ t ∈ Icc (-1 : ℝ) 1, -1 / 2 ≤ W_fn t := fun t ht ↦ by
    have hae_ge : ∀ᵐ r ∂volume.restrict (Ioo (-1 : ℝ) 1), -1 / 2 ≤ W1p.value w₁ r := by
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab w₁, hWB_1d] with r h1 h2
      rw [h1, show rep (projIcc (-1) 1 hab.le r) = W_fn r from rfl, h2]
      exact (gt_neg_half_counterexampleB _).le
    simpa [W_fn, projIcc_of_mem hab.le ht] using rep_ge_of_ae_ge hae_ge ⟨t, ht⟩
  have hF0_zero : liftL2Vec (Ω := counterexampleDomain)
      (fun r : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 1)) (id r)) (zS z) = 0 := by
    change liftL2Vec (Ω := counterexampleDomain)
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (zS z) = 0
    ext1; filter_upwards [coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd (LipschitzWith.const 0) (zS z),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (DomainMeasure counterexampleDomain)]
      with x h1 h2
    rw [h1, h2, Pi.zero_apply]
  let P : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, 2 * s₁ u
  let J : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun _ ↦ (10 : ℝ)
  have h2s₁_int : IntegrableOn (fun t ↦ 2 * s₁ t) (Ioo (-1 : ℝ) 1) := hs₁_int.const_mul 2
  have hP_wd : HasWeakLineDerivOn volume ioo1D P (fun t ↦ 2 * s₁ t) 1 :=
    hasWeakLineDerivOn_intervalIntegral h2s₁_int.locallyIntegrableOn
      (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  have hg_loc : LocallyIntegrableOn g (Ioo (-1 : ℝ) 1) := W1p.locallyIntegrableOn_gradient w₁
  have hJ_loc : LocallyIntegrableOn J (Ioo (-1 : ℝ) 1) :=
    ((integrableOn_const (hs := by simp)).indicator measurableSet_Ioo).locallyIntegrableOn
  have hQ_wd : HasWeakLineDerivOn volume ioo1D (fun t ↦ g t - P t - J t) 0 1 := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, (hg_loc.sub hP_wd.locallyIntegrableOn).sub hJ_loc,
      locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    let φW1p : W1p volume ioo1D 2 := W1p.ofTestFunctionₗ volume ioo1D 2 φ
    let φH1 : H1Space counterexampleDomain :=
      W1p.compAffineIsometryEquivL coordEquiv1D.toAffineIsometryEquiv rfl φW1p
    let φH10 : H10Space counterexampleDomain :=
      ⟨φH1, W1p.compAffineIsometryEquivL_mem_w1p0Submodule coordEquiv1D.toAffineIsometryEquiv rfl
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
    have hφH10_coe : (φH10 : H1Space counterexampleDomain) = φH1 := rfl
    have hφ_cont : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hφ_rep : W1p.intervalRepresentativeL hab φW1p =
        ⟨fun t ↦ φ t.val, hφ_cont.continuous.comp continuous_subtype_val⟩ := by
      rw [W1p.intervalRepresentativeL_eq_iff]
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
        ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self hm)]; rfl
    have htoInt_φ : toIntervalW1p (φH10 : H1Space counterexampleDomain) = φW1p := by
      unfold toIntervalW1p
      exact W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        coordEquiv1D.toAffineIsometryEquiv (U := counterexampleDomain) (V := ioo1D) rfl rfl φW1p
    have hf_φ : counterexampleSource φH10 = -10 * φ 0 := by
      change -10 * W1p.intervalRepresentativeL hab
        (toIntervalW1p (φH10 : H1Space counterexampleDomain)) ⟨0, by norm_num⟩ = -10 * φ 0
      rw [htoInt_φ, hφ_rep]; rfl
    have hu_φ : ⟪(1 / (1 / 2 : ℝ) : ℝ) • zU z, h10Value φH10⟫_ℝ =
        ∫ t, (φ : ℝ → ℝ) t • (2 * s₁ t) := by
      rw [L2.inner_def, ← hmp.integral_comp coordEquiv1D.symm.toHomeomorph.measurableEmbedding,
        ← setIntegral_smul_eq_integral_smul (μ := volume) φ]
      refine integral_congr_ae ?_
      have hU_id : (zU z : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[DomainMeasure counterexampleDomain]
          zS z := by
        rw [hz.zU_eq]; exact coeFn_liftL2Scalar_of_lipschitz_zero LipschitzWith.id rfl (zS z)
      filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul (1 / (1 / 2 : ℝ) : ℝ) (zU z)),
        hmp.quasiMeasurePreserving.ae hU_id,
        hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae (p := 2)
          coordEquiv1D.toAffineIsometryEquiv (U := counterexampleDomain) (V := ioo1D) rfl φW1p),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with t hsm hUid hvcomp hvφ
      rw [h10Value_def, hφH10_coe, show φH1 = W1p.compAffineIsometryEquivL
        coordEquiv1D.toAffineIsometryEquiv rfl φW1p from rfl, hvcomp,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, coordEquiv1D.apply_symm_apply,
        hvφ, hsm, Pi.smul_apply, hUid]
      change φ t * ((1 / (1 / 2 : ℝ)) * s₁ t) = φ t * (2 * s₁ t); ring
    have hg_φ : ⟪h10Grad (zW z), h10Grad φH10⟫_ℝ = ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t := by
      rw [L2.inner_def, ← hmp.integral_comp coordEquiv1D.symm.toHomeomorph.measurableEmbedding,
        ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ 1]
      refine integral_congr_ae ?_
      have hgφ_ae : (W1p.gradient φW1p : ℝ → ℝ) =ᵐ[volume.restrict ioo1D]
          gradient (φ : ℝ → ℝ) := by
        rw [show φW1p = W1p.ofTestFunctionₗ volume ioo1D 2 φ from rfl, W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 φ
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae (p := 2)
          coordEquiv1D.toAffineIsometryEquiv.symm (U := ioo1D) (V := counterexampleDomain) rfl
          (w : H1Space counterexampleDomain),
        hmp.quasiMeasurePreserving.ae (W1p.gradient_compAffineIsometryEquivL_ae (p := 2)
          coordEquiv1D.toAffineIsometryEquiv (U := counterexampleDomain) (V := ioo1D) rfl φW1p),
        hgφ_ae] with t hgw hgφcomp hgφ
      rw [h10Grad_def, h10Grad_def, hφH10_coe, show φH1 = W1p.compAffineIsometryEquivL
        coordEquiv1D.toAffineIsometryEquiv rfl φW1p from rfl, hgφcomp]
      change ⟪W1p.gradient (w : H1Space counterexampleDomain) (coordEquiv1D.symm t),
        coordEquiv1D.symm (W1p.gradient φW1p (coordEquiv1D.toAffineIsometryEquiv
          (coordEquiv1D.symm t)))⟫_ℝ = _
      rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv, coordEquiv1D.apply_symm_apply, hgφ,
        gradient_eq_deriv', ← coordEquiv1D.inner_map_map, coordEquiv1D.apply_symm_apply,
        show coordEquiv1D (W1p.gradient (w : H1Space counterexampleDomain)
          (coordEquiv1D.symm t)) = g t from hgw.symm]
      have hld : lineDeriv ℝ (φ : ℝ → ℝ) t 1 = deriv (φ : ℝ → ℝ) t := by simp
      rw [hld]; simp
    have hJ_φ : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t = -10 * φ 0 := by
      have h1_zero : (φ : ℝ → ℝ) 1 = 0 := image_eq_zero_of_notMem_tsupport
        fun h1 ↦ (lt_irrefl (1 : ℝ)) (φ.tsupport_subset h1).2
      have hcongr : (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t) =
          (Ioo (0 : ℝ) 1).indicator (fun t ↦ 10 * deriv (φ : ℝ → ℝ) t) := by
        ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [J, ht, mul_comm]
      rw [hcongr, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hφ_cont.differentiable one_ne_zero) x)
          ((hφ_cont.continuous_deriv le_rfl).intervalIntegrable 0 1), h1_zero]
      ring
    obtain ⟨hz1, _, _⟩ := (isTimeDiscreteWeakSolution_iff _ _ _ _ _ _ _).mp hz
    have hvar := hz1 φH10
    rw [sub_zero, hF0_zero, inner_zero_left, zero_add] at hvar
    have hP_ibp := hP_wd.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hint_g : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hg_loc φ 1
    have hint_P : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hP_wd.locallyIntegrableOn φ 1
    have hint_J : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hJ_loc φ 1
    have hint_split : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (g t - P t - J t) =
        ((∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t) - ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) -
          ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t := by
      have h12 := integral_sub hint_g hint_P
      have h123 := integral_sub (show Integrable (fun t ↦
        lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t - lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) volume from
        hint_g.sub hint_P) hint_J
      calc ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (g t - P t - J t)
          = ∫ t, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t - lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) -
              lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t := by
            congr 1; ext t; simp [smul_eq_mul]; ring
        _ = _ := by rw [h123, h12]
    rw [hint_split, hP_ibp, hJ_φ]
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    linarith [hvar, hu_φ, hg_φ, hf_φ]
  obtain ⟨c, hc⟩ := hQ_wd.exists_ae_eq_const
  have hg_ae : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), g t = c + P t + J t := by
    filter_upwards [hc] with t ht; linarith
  have hW_ftc_all : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1,
      W_fn b - W_fn a = ∫ r in a..b, g r := fun a ha b hb ↦ by
    simpa [W_fn, projIcc_of_mem hab.le ha, projIcc_of_mem hab.le hb] using
      (W1p.integral_gradient_eq_intervalRepresentativeL_sub hab w₁ ⟨a, ha⟩ ⟨b, hb⟩).symm
  rcases le_or_gt (-5 : ℝ) c with hc_ge | hc_lt
  · refine false_of_half_interval_ode (c₀ := c + 10) (by linarith)
      (hs₁_int.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)))
      (fun t ht ↦ hW_ge t ⟨by linarith [ht.1], ht.2⟩) hW_pos1 (fun t ht ↦ ?_)
      (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hWB_1d)
    rw [hW_ftc_all 0 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) t ⟨by linarith [ht.1], ht.2⟩]
    refine intervalIntegral.integral_congr_ae ?_
    have hg_pos := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hg_ae
    rw [ae_restrict_iff' measurableSet_Ioo] at hg_pos
    have hne_ae : ∀ᵐ r : ℝ ∂volume, r ≠ t := ae_iff.mpr (by simp)
    filter_upwards [hg_pos, hne_ae] with r hr hne ht_mem
    rw [uIoc_of_le ht.1] at ht_mem
    have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨ht_mem.1, (lt_of_le_of_ne ht_mem.2 hne).trans_le ht.2⟩
    rw [hr hr_ioo]; simp [P, J, Set.indicator_of_mem hr_ioo]; ring
  · have hpre : Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hmp_neg : MeasurePreserving Neg.neg (volume.restrict (Ioo (0 : ℝ) 1))
        (volume.restrict (Ioo (-1 : ℝ) 0)) :=
      hpre ▸ (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioo
    refine false_of_half_interval_ode (W := fun t ↦ W_fn (-t)) (σ := fun t ↦ s₁ (-t))
      (c₀ := -c) (by linarith) ?_
      (fun t ht ↦ hW_ge (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using hW_neg1)
      (fun t ht ↦ ?_)
      (hmp_neg.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)) hWB_1d))
    · exact (hmp_neg.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).mpr
        (hs₁_int.mono_set (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)))
    · have h1 := hW_ftc_all (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ 0
        (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
      have h2 : W_fn (-t) - W_fn 0 = -(∫ r in (-t)..0, g r) := by linarith
      have hcomp_g : (∫ r in (0 : ℝ)..t, g (-r)) = ∫ r in (-t)..0, g r := by simp
      rw [neg_zero, h2, ← hcomp_g, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have hg_neg := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)) hg_ae
      have hneg_ae := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioo).mp hg_neg)
      have hne_ae : ∀ᵐ r : ℝ ∂volume, r ≠ t := ae_iff.mpr (by simp)
      filter_upwards [hneg_ae, hne_ae] with r hr hne ht_mem
      rw [uIoc_of_le ht.1] at ht_mem
      have hr_neg : -r ∈ Ioo (-1 : ℝ) 0 :=
        ⟨by linarith [(lt_of_le_of_ne ht_mem.2 hne).trans_le ht.2], neg_lt_zero.mpr ht_mem.1⟩
      have hP_neg : P (-r) = -∫ u in (0 : ℝ)..r, 2 * s₁ (-u) := by
        dsimp [P]
        have hcomp_s : (∫ u in (0 : ℝ)..r, 2 * s₁ (-u)) = ∫ u in (-r)..0, 2 * s₁ u := by simp
        rw [hcomp_s, intervalIntegral.integral_symm]
      rw [hr hr_neg, hP_neg]
      have hnot : -r ∉ Ioo (0 : ℝ) 1 := fun hm ↦ (lt_irrefl (0 : ℝ)) (hm.1.trans hr_neg.2)
      simp [J, Set.indicator_of_notMem hnot]; ring

end NonCoerciveCounterexample

end Papers.arxiv_2508_07420
