module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2503_18656.BarronApprox
public import Papers.arxiv_2503_18656.PolicyIteration

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Main Convergence, HJB Verification, and Neural Network Approximation Theorems

This module formalizes Proposition 3.10 (`prop:uni_conv_opt`), Theorem 1 (`thm:main_uni_conv`),
and Theorem 2 (`thm:main_nn_appx`), together with a non-trivial Gaussian spectral Barron
non-vacuity witness, from Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_18656.TendstoC1Loc` and `Papers.arxiv_2503_18656.TendstoC2Loc`:
  locally uniform `C¹_loc(ℝᵈ)` and `C²_loc(ℝᵈ)` convergence predicates.
* `Papers.arxiv_2503_18656.policyIter_converges_of_bdd` and
  `Papers.arxiv_2503_18656.prop_uni_conv_opt`: Proposition 3.10 (`prop:uni_conv_opt`) with
  full-sequence `C²_loc` / `C¹_loc` convergence and Feynman–Kac verification optimality.
* `Papers.arxiv_2503_18656.thm_main_uni_conv`: Theorem 1 (`thm:main_uni_conv`).
* `Papers.arxiv_2503_18656.thm_main_nn_appx_of_tendsto` and
  `Papers.arxiv_2503_18656.thm_main_nn_appx`: Theorem 2 (`thm:main_nn_appx`).
* `Papers.arxiv_2503_18656.thm_main_nonvacuous`: non-vacuity witness on `ℝ²` (`d = m = s = 2`)
  using `gaussianBarron 2 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Matrix

/-! ### Locally Uniform `C¹_loc` and `C²_loc` Convergence -/

/-- Locally uniform `C¹_loc(ℝᵈ)` convergence of vector-valued functions `u_i : ℝᵈ → ℝᵐ` to `ū`. -/
def TendstoC1Loc {d m : ℕ} (u : ℕ → Euc d → Fin m → ℝ) (ū : Euc d → Fin m → ℝ) : Prop :=
  (∀ q : Fin m, TendstoLocallyUniformly (fun i x ↦ u i x q) (fun x ↦ ū x q) Filter.atTop) ∧
  (∀ q : Fin m, TendstoLocallyUniformly (fun i x ↦ fderiv ℝ (fun y ↦ u i y q) x)
    (fun x ↦ fderiv ℝ (fun y ↦ ū y q) x) Filter.atTop)

/-- Characterization of `TendstoC1Loc`. -/
@[simp]
theorem tendstoC1Loc_iff {d m : ℕ} (u : ℕ → Euc d → Fin m → ℝ) (ū : Euc d → Fin m → ℝ) :
    TendstoC1Loc u ū ↔
      (∀ q : Fin m, TendstoLocallyUniformly (fun i x ↦ u i x q) (fun x ↦ ū x q) Filter.atTop) ∧
      (∀ q : Fin m, TendstoLocallyUniformly (fun i x ↦ fderiv ℝ (fun y ↦ u i y q) x)
        (fun x ↦ fderiv ℝ (fun y ↦ ū y q) x) Filter.atTop) := by
  rfl

/-- Locally uniform `C²_loc(ℝᵈ)` convergence of scalar functions `V_i : ℝᵈ → ℝ` to `Vbar`. -/
def TendstoC2Loc {d : ℕ} (V : ℕ → Euc d → ℝ) (Vbar : Euc d → ℝ) : Prop :=
  TendstoLocallyUniformly V Vbar Filter.atTop ∧
  TendstoLocallyUniformly (fun i ↦ fderiv ℝ (V i)) (fderiv ℝ Vbar) Filter.atTop ∧
  TendstoLocallyUniformly (fun i ↦ fderiv ℝ (fderiv ℝ (V i))) (fderiv ℝ (fderiv ℝ Vbar))
    Filter.atTop

/-- Characterization of `TendstoC2Loc`. -/
@[simp]
theorem tendstoC2Loc_iff {d : ℕ} (V : ℕ → Euc d → ℝ) (Vbar : Euc d → ℝ) :
    TendstoC2Loc V Vbar ↔
      TendstoLocallyUniformly V Vbar Filter.atTop ∧
      TendstoLocallyUniformly (fun i ↦ fderiv ℝ (V i)) (fderiv ℝ Vbar) Filter.atTop ∧
      TendstoLocallyUniformly (fun i ↦ fderiv ℝ (fderiv ℝ (V i))) (fderiv ℝ (fderiv ℝ Vbar))
        Filter.atTop := by
  rfl

/-! ### Arzelà–Ascoli Compactness, Urysohn Principle, and Derivative Convergence -/

private lemma tendsto_at_of_loc {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Euc d → E} {G : Euc d → E}
    (h : TendstoLocallyUniformly F G atTop) (x : Euc d) :
    Tendsto (fun i ↦ F i x) atTop (𝓝 (G x)) :=
  (h.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ x)

private lemma tendsto_sum_finset {ι : Type*} (S : Finset ι) {F : ι → ℕ → ℝ} {L : ι → ℝ}
    (h : ∀ j ∈ S, Tendsto (F j) atTop (𝓝 (L j))) :
    Tendsto (fun i ↦ ∑ j ∈ S, F j i) atTop (𝓝 (∑ j ∈ S, L j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (S : Finset ι)
    {F : ι → α → ℝ} (h : ∀ j ∈ S, Continuous (F j)) :
    Continuous (fun x ↦ ∑ j ∈ S, F j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have h1 : Continuous (fun x ↦ F a x + ∑ j ∈ s, F j x) :=
        (h a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert ha] using h1

private lemma exists_subseq_tendstoUniformlyOn_of_lipschitz
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : ℕ → Euc d → E} {M : ℝ} {L : ℝ≥0}
    (hM : ∀ i x, ‖F i x‖ ≤ M) (hL : ∀ i, LipschitzWith L (F i))
    {K : Set (Euc d)} (hK : IsCompact K) :
    ∃ (ψ : ℕ → ℕ) (g : Euc d → E), StrictMono ψ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun k ↦ F (ψ k)) g atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : ℕ → C(K, E) := fun i ↦
    ⟨fun x : K ↦ F i x.1, (hL i).continuous.comp continuous_subtype_val⟩
  have hequi : Equicontinuous (fun i ↦ ⇑(f i)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity), fun y hy i ↦ ?_⟩
    have hy' : dist x.1 y.1 < ε / ((L : ℝ) + 1) := by simpa [Subtype.dist_eq, dist_comm] using hy
    calc dist (f i x) (f i y)
        ≤ (L : ℝ) * dist x.1 y.1 := (hL i).dist_le_mul x.1 y.1
      _ ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) := by gcongr
      _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hpt : ∀ x : K, ∃ Q : Set E, IsCompact Q ∧ ∀ i, f i x ∈ Q := fun x ↦
    ⟨Metric.closedBall 0 (max M 0), isCompact_closedBall 0 (max M 0), fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM i x.1).trans (le_max_left M 0)⟩
  have hcomp : IsCompact (closure (Set.range f)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt
  obtain ⟨g₀, _, ψ, hψ, hconv⟩ := hcomp.isSeqCompact (fun i ↦ subset_closure ⟨i, rfl⟩)
  let g : Euc d → E := fun x ↦ if hx : x ∈ K then g₀ ⟨x, hx⟩ else 0
  have htu_sub : TendstoUniformly (fun k (x : K) ↦ F (ψ k) x.1) g₀ atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hconv
  have htu : TendstoUniformlyOn (fun k ↦ F (ψ k)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp htu_sub ε hε] with k hk x hx
    simpa [g, hx] using hk ⟨x, hx⟩
  exact ⟨ψ, g, hψ, htu.continuousOn
    (Eventually.of_forall fun k ↦ (hL (ψ k)).continuous.continuousOn).frequently, htu⟩

private lemma tendstoUniformlyOn_of_subseq_limit
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : ℕ → Euc d → E} {G : Euc d → E} {M : ℝ} {L : ℝ≥0}
    (hM : ∀ i x, ‖F i x‖ ≤ M) (hL : ∀ i, LipschitzWith L (F i))
    {K : Set (Euc d)} (hK : IsCompact K)
    (huniq : ∀ (φ : ℕ → ℕ) (g : Euc d → E), StrictMono φ →
      TendstoUniformlyOn (fun k ↦ F (φ k)) g atTop K → ∀ x ∈ K, g x = G x) :
    TendstoUniformlyOn F G atTop K := by
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  simp only [Filter.eventually_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose idx hidx_ge hidx_ex using hfreq
  let φ : ℕ → ℕ := Nat.rec (idx 0) (fun _ prev ↦ idx (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hidx_ge (φ k + 1))
  have hφ_bad : ∀ k : ℕ, ∃ x ∈ K, ε ≤ dist (G x) (F (φ k) x) := fun k ↦ by
    cases k with
    | zero => exact hidx_ex 0
    | succ k => exact hidx_ex (φ k + 1)
  obtain ⟨ψ, g, hψ, _, htu⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitz
    (F := fun k ↦ F (φ k)) (fun k x ↦ hM (φ k) x) (fun k ↦ hL (φ k)) hK
  have htuG : TendstoUniformlyOn (fun k ↦ F (φ (ψ k))) G atTop K :=
    htu.congr_right fun x hx ↦ huniq (φ ∘ ψ) g (hφ_strict.comp hψ) htu x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp htuG ε hε)
  obtain ⟨x, hx, hle⟩ := hφ_bad (ψ N)
  exact not_lt_of_ge hle (hN N le_rfl x hx)

private lemma tendstoLocallyUniformly_of_closedBall
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Euc d → E} {G : Euc d → E}
    (hball : ∀ R : ℝ, TendstoUniformlyOn F G atTop (Metric.closedBall 0 R)) :
    TendstoLocallyUniformly F G atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Euc d)
  exact (hball R).mono hR

private lemma tendstoLocallyUniformly_fderiv_of_lipschitz
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : ℕ → Euc d → E} {g : Euc d → E} {M : ℝ} {L : ℝ≥0}
    (hf_lim : ∀ x : Euc d, Tendsto (fun i ↦ f i x) atTop (𝓝 (g x)))
    (hf_diff : ∀ i x, DifferentiableAt ℝ (f i) x)
    (hM : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ M)
    (hL : ∀ i, LipschitzWith L (fderiv ℝ (f i))) :
    (∀ x : Euc d, DifferentiableAt ℝ g x) ∧
    Continuous (fderiv ℝ g) ∧
    (∀ x : Euc d, ‖fderiv ℝ g x‖ ≤ M) ∧
    LipschitzWith L (fderiv ℝ g) ∧
    TendstoLocallyUniformly (fun i ↦ fderiv ℝ (f i)) (fderiv ℝ g) atTop := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  have hsub_deriv : ∀ (R : ℝ) (φ : ℕ → ℕ) (G : Euc d → Euc d →L[ℝ] E), StrictMono φ →
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (f (φ k))) G atTop (Metric.closedBall 0 (R + 1)) →
      ∀ x ∈ Metric.ball (0 : Euc d) (R + 1), HasFDerivAt g (G x) x := fun R φ G hφ htu x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball (htu.mono Metric.ball_subset_closedBall)
      (fun k y _ ↦ (hf_diff (φ k) y).hasFDerivAt) (fun y _ ↦ (hf_lim y).comp hφ.tendsto_atTop) hx
  have hg_diff : ∀ x : Euc d, DifferentiableAt ℝ g x := fun x ↦ by
    obtain ⟨ψ, G, hψ, _, htu⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitz
      (F := fun i ↦ fderiv ℝ (f i)) hM hL (isCompact_closedBall 0 (‖x‖ + 1 + 1))
    have hx : x ∈ Metric.ball (0 : Euc d) (‖x‖ + 1 + 1) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (hsub_deriv (‖x‖ + 1) ψ G hψ htu x hx).differentiableAt
  have hloc : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (f i)) (fderiv ℝ g) atTop := by
    refine tendstoLocallyUniformly_of_closedBall fun R ↦
      tendstoUniformlyOn_of_subseq_limit hM hL (isCompact_closedBall 0 R)
        fun φ G hφ htu x hx ↦ ?_
    obtain ⟨ψ, H, hψ, _, htuH⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitz
      (F := fun k ↦ fderiv ℝ (f (φ k))) (fun k y ↦ hM (φ k) y) (fun k ↦ hL (φ k))
      (isCompact_closedBall 0 (R + 1))
    have hx_ball : x ∈ Metric.ball (0 : Euc d) (R + 1) :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    have hH_eq : H x = fderiv ℝ g x :=
      (hsub_deriv R (φ ∘ ψ) H (hφ.comp hψ) htuH x hx_ball).fderiv.symm
    rw [tendsto_nhds_unique ((htu.tendsto_at hx).comp hψ.tendsto_atTop)
      (htuH.tendsto_at (Metric.ball_subset_closedBall hx_ball)), hH_eq]
  refine ⟨hg_diff, hloc.continuous (Eventually.of_forall fun i ↦ (hL i).continuous).frequently,
    fun x ↦ le_of_tendsto (tendsto_at_of_loc hloc x).norm (Eventually.of_forall fun i ↦ hM i x),
    LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto
      ((tendsto_at_of_loc hloc x).dist (tendsto_at_of_loc hloc y))
      (Eventually.of_forall fun i ↦ (hL i).dist_le_mul x y), hloc⟩

/-! ### Higher-Order Spectral Barron Lipschitz and `C¹`/`C²` Limit Lemmas -/

private lemma lipschitzWith_fderiv_fderiv_eval_of_three_le {d : ℕ} {s : ℝ} (hs : 3 ≤ s)
    (u : BarronSpace d s) :
    LipschitzWith ⟨(d : ℝ) ^ 2 * ‖u‖, by positivity⟩ (fderiv ℝ (fderiv ℝ u.eval)) := by
  let u' : BarronSpace d ((s - 2) + 2) := BarronSpace.embedCLM (by linarith) u
  have heq : u.eval = u'.eval :=
    funext fun y ↦ (BarronSpace.eval_embedCLM (by linarith : 0 ≤ s) _ u y).symm
  let p : Fin d → Fin d → BarronSpace d (s - 2) := fun i j ↦
    BarronSpace.partialDerivCLM (s := s - 2) i
      (BarronSpace.partialDerivCLM (s := (s - 2) + 1) j (BarronSpace.embedCLM (by linarith) u'))
  have hp_norm : ∀ i j : Fin d, ‖p i j‖ ≤ ‖u‖ := fun i j ↦
    ((BarronSpace.norm_partialDerivCLM_le i _).trans
      (BarronSpace.norm_partialDerivCLM_le j _)).trans
      ((BarronSpace.norm_embedCLM_le _ u').trans (BarronSpace.norm_embedCLM_le _ u))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm]
  change ‖fderiv ℝ (fderiv ℝ u.eval) x - fderiv ℝ (fderiv ℝ u.eval) y‖ ≤
    (d : ℝ) ^ 2 * ‖u‖ * dist x y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [sub_apply, sub_apply, heq,
    BarronSpace.fderiv_fderiv_eval_apply (by linarith : 0 ≤ s - 2) u' x v w,
    BarronSpace.fderiv_fderiv_eval_apply (by linarith : 0 ≤ s - 2) u' y v w]
  have hsub :
      (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j * (p i j).eval x) -
        (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j * (p i j).eval y) =
      ∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j * ((p i j).eval x - (p i j).eval y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j * (p i j).eval x) -
      (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j * (p i j).eval y)‖ ≤ _
  rw [hsub, Real.norm_eq_abs]
  calc |∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j * ((p i j).eval x - (p i j).eval y)|
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          |v.ofLp i * w.ofLp j * ((p i j).eval x - (p i j).eval y)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (‖v‖ * ‖w‖ * (‖u‖ * dist x y)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hp : |(p i j).eval x - (p i j).eval y| ≤ ‖u‖ * dist x y := by
          have hlip := (BarronSpace.lipschitzWith_eval_of_one_le (by linarith : 1 ≤ s - 2)
            (p i j)).dist_le_mul x y
          rw [Real.dist_eq] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_right (hp_norm i j) dist_nonneg)
        have hvw : |v.ofLp i| * |w.ofLp j| ≤ ‖v‖ * ‖w‖ :=
          mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le w j)
            (abs_nonneg _) (norm_nonneg v)
        exact mul_le_mul hvw hp (abs_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg w))
    _ = (d : ℝ) ^ 2 * ‖u‖ * dist x y * ‖v‖ * ‖w‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma contDiff_one_of_differentiable_continuous_fderiv {d : ℕ} {f : Euc d → ℝ}
    (hf : Differentiable ℝ f) (hcont : Continuous (fderiv ℝ f)) : ContDiff ℝ 1 f := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiff_succ_iff_fderiv]
  exact ⟨hf, by simp, contDiff_zero.mpr hcont⟩

private lemma contDiff_two_of_differentiable_fderiv {d : ℕ} {f : Euc d → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hcont2 : Continuous (fderiv ℝ (fderiv ℝ f))) : ContDiff ℝ 2 f := by
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_fderiv]
  refine ⟨hf, by simp, ?_⟩
  rw [h1, contDiff_succ_iff_fderiv]
  exact ⟨hf', by simp, contDiff_zero.mpr hcont2⟩

/-! ### Locally Uniform Operations for Feedback Control Convergence -/

private lemma tendstoLocallyUniformly_add {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F₁ F₂ : ℕ → Euc d → E} {G₁ G₂ : Euc d → E}
    (h₁ : TendstoLocallyUniformly F₁ G₁ atTop) (h₂ : TendstoLocallyUniformly F₂ G₂ atTop) :
    TendstoLocallyUniformly (fun i x ↦ F₁ i x + F₂ i x) (fun x ↦ G₁ x + G₂ x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h₁ h₂ ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h₁ K hK) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (h₂ K hK) (ε / 2) (half_pos hε)] with i hi1 hi2 x hx
  calc dist (G₁ x + G₂ x) (F₁ i x + F₂ i x)
      ≤ dist (G₁ x) (F₁ i x) + dist (G₂ x) (F₂ i x) := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hi1 x hx) (hi2 x hx)
    _ = ε := add_halves ε

private lemma tendstoLocallyUniformly_const_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {F : ℕ → Euc d → E} {G : Euc d → E}
    (h : TendstoLocallyUniformly F G atTop) :
    TendstoLocallyUniformly (fun i x ↦ c • F i x) (fun x ↦ c • G x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK) (ε / (|c| + 1))
    (div_pos hε (by positivity))] with i hi x hx
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖G x - F i x‖
      ≤ |c| * (ε / (|c| + 1)) := by
        rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hi x hx).le (abs_nonneg c)
    _ < (|c| + 1) * (ε / (|c| + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tendstoLocallyUniformly_finset_sum {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (S : Finset ι) {F : ι → ℕ → Euc d → E} {G : ι → Euc d → E}
    (h : ∀ j ∈ S, TendstoLocallyUniformly (F j) (G j) atTop) :
    TendstoLocallyUniformly (fun i x ↦ ∑ j ∈ S, F j i x) (fun x ↦ ∑ j ∈ S, G j x) atTop := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendstoLocallyUniformly_iff_forall_isCompact.mpr fun _ _ ↦
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
          Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  | insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using tendstoLocallyUniformly_add
        (h a (Finset.mem_insert_self a s)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendstoLocallyUniformly_smul_left_continuous {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Euc d → ℝ} (hφ : Continuous φ)
    {F : ℕ → Euc d → E} {G : Euc d → E} (h : TendstoLocallyUniformly F G atTop) :
    TendstoLocallyUniformly (fun i x ↦ φ x • F i x) (fun x ↦ φ x • G x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK) (ε / (max C 0 + 1))
    (div_pos hε (by positivity))] with i hi x hx
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |φ x| * ‖G x - F i x‖
      ≤ max C 0 * (ε / (max C 0 + 1)) := by
        rw [← dist_eq_norm]
        exact mul_le_mul ((hC x hx).trans (le_max_left C 0)) (hi x hx).le dist_nonneg
          (le_max_right C 0)
    _ < (max C 0 + 1) * (ε / (max C 0 + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tendstoLocallyUniformly_smul_right_continuous {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Euc d → E} (hΨ : Continuous Ψ)
    {f : ℕ → Euc d → ℝ} {g : Euc d → ℝ} (h : TendstoLocallyUniformly f g atTop) :
    TendstoLocallyUniformly (fun i x ↦ f i x • Ψ x) (fun x ↦ g x • Ψ x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΨ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK) (ε / (max C 0 + 1))
    (div_pos hε (by positivity))] with i hi x hx
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  calc |g x - f i x| * ‖Ψ x‖
      ≤ (ε / (max C 0 + 1)) * max C 0 := by
        rw [← Real.dist_eq]
        exact mul_le_mul (hi x hx).le ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)
          (by positivity)
    _ < (ε / (max C 0 + 1)) * (max C 0 + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma tendstoLocallyUniformly_comp_clm {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {A : ℕ → Euc d → E} {B : Euc d → E}
    (h : TendstoLocallyUniformly A B atTop) :
    TendstoLocallyUniformly (fun i x ↦ L (A i x)) (fun x ↦ L (B x)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK) (ε / (‖L‖ + 1))
    (div_pos hε (by positivity))] with i hi x hx
  rw [dist_eq_norm, ← map_sub]
  calc ‖L (B x - A i x)‖
      ≤ ‖L‖ * ‖B x - A i x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (ε / (‖L‖ + 1)) := by
        rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hi x hx).le (norm_nonneg L)
    _ < (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tendstoLocallyUniformly_shift_nat {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Euc d → E} {G : Euc d → E}
    (h : TendstoLocallyUniformly (fun i ↦ F (i + 1)) G atTop) :
    TendstoLocallyUniformly F G atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (h K hK) ε hε)
  refine eventually_atTop.mpr ⟨N + 1, fun i hi x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact hN k (by omega) x hx

private lemma optimalFeedbackControl_coord_eq {d m : ℕ} {s : ℝ}
    (g : Fin d → Fin m → BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    (V : Euc d → ℝ) (x : Euc d) (q : Fin m) :
    optimalFeedbackControl (matEval g) R V x q =
      -(1 / 2 : ℝ) * ∑ j : Fin m, R⁻¹ q j *
        ∑ k : Fin d, (g k j).eval x * fderiv ℝ V x (EuclideanSpace.single k 1) := by
  rw [optimalFeedbackControl_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hvec : (WithLp.toLp 2 fun k : Fin d ↦ matEval g x k j) =
      ∑ k : Fin d, (g k j).eval x • EuclideanSpace.single k (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matEval_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk; simp [hrk.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hvec, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

private lemma fderiv_optimalFeedbackControl_coord {d m : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (g : Fin d → Fin m → BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V) (q : Fin m) (x : Euc d) :
    HasFDerivAt (fun y ↦ optimalFeedbackControl (matEval g) R V y q)
      (-(1 / 2 : ℝ) • ∑ j : Fin m, R⁻¹ q j • ∑ k : Fin d,
        ((g k j).eval x •
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
              (fderiv ℝ (fderiv ℝ V) x)) +
          fderiv ℝ V x (EuclideanSpace.single k 1) • fderiv ℝ (g k j).eval x)) x := by
  have heq : (fun y ↦ optimalFeedbackControl (matEval g) R V y q) =
      fun y ↦ -(1 / 2 : ℝ) * ∑ j : Fin m, R⁻¹ q j *
        ∑ k : Fin d, (g k j).eval y * fderiv ℝ V y (EuclideanSpace.single k 1) :=
    funext fun y ↦ optimalFeedbackControl_coord_eq g R V y q
  rw [heq]
  have hV1 : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine (HasFDerivAt.fun_sum fun j _ ↦
    (HasFDerivAt.fun_sum fun k _ ↦ ?_).const_mul (R⁻¹ q j)).const_mul (-(1 / 2 : ℝ))
  have hg_diff : HasFDerivAt (g k j).eval (fderiv ℝ (g k j).eval x) x :=
    ((BarronSpace.contDiff_eval_nat 1 (by simpa using hs) (g k j)).differentiable
      (by norm_num) x).hasFDerivAt
  have hψ_diff : HasFDerivAt (fun y ↦ fderiv ℝ V y (EuclideanSpace.single k 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
        (fderiv ℝ (fderiv ℝ V) x)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp x
        (hV1 x).hasFDerivAt
  exact hg_diff.mul hψ_diff

private lemma tendstoC1Loc_optimalFeedbackControl {d m : ℕ} {s : ℝ} (hs : 2 ≤ s)
    (g : Fin d → Fin m → BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    {V : ℕ → Euc d → ℝ} {Vbar : Euc d → ℝ}
    (hV_cd : ∀ i, ContDiff ℝ 2 (V i)) (hVbar_cd : ContDiff ℝ 2 Vbar)
    (hV_conv : TendstoC2Loc V Vbar) :
    TendstoC1Loc (fun i ↦ optimalFeedbackControl (matEval g) R (V i))
      (optimalFeedbackControl (matEval g) R Vbar) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hψ_conv : ∀ k : Fin d,
      TendstoLocallyUniformly (fun i x ↦ fderiv ℝ (V i) x (EuclideanSpace.single k 1))
        (fun x ↦ fderiv ℝ Vbar x (EuclideanSpace.single k 1)) atTop := fun k ↦
    tendstoLocallyUniformly_comp_clm
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) hV_conv.2.1
  have hdψ_conv : ∀ k : Fin d,
      TendstoLocallyUniformly
        (fun i x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
          (fderiv ℝ (fderiv ℝ (V i)) x))
        (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
          (fderiv ℝ (fderiv ℝ Vbar) x)) atTop := fun k ↦
    tendstoLocallyUniformly_comp_clm
      (ContinuousLinearMap.compL ℝ (Euc d) (Euc d →L[ℝ] ℝ) ℝ
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1))) hV_conv.2.2
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · have hrew : (fun i x ↦ optimalFeedbackControl (matEval g) R (V i) x q) =
        fun i x ↦ (-(1 / 2 : ℝ)) • ∑ j : Fin m, (R⁻¹ q j) •
          ∑ k : Fin d, (g k j).eval x • fderiv ℝ (V i) x (EuclideanSpace.single k 1) := by
      ext i x; simpa [smul_eq_mul] using optimalFeedbackControl_coord_eq g R (V i) x q
    have hrew' : (fun x ↦ optimalFeedbackControl (matEval g) R Vbar x q) =
        fun x ↦ (-(1 / 2 : ℝ)) • ∑ j : Fin m, (R⁻¹ q j) •
          ∑ k : Fin d, (g k j).eval x • fderiv ℝ Vbar x (EuclideanSpace.single k 1) := by
      ext x; simpa [smul_eq_mul] using optimalFeedbackControl_coord_eq g R Vbar x q
    rw [hrew, hrew']
    exact tendstoLocallyUniformly_const_smul (-(1 / 2 : ℝ))
      (tendstoLocallyUniformly_finset_sum Finset.univ fun j _ ↦
        tendstoLocallyUniformly_const_smul (R⁻¹ q j)
          (tendstoLocallyUniformly_finset_sum Finset.univ fun k _ ↦
            tendstoLocallyUniformly_smul_left_continuous
              (BarronSpace.continuous_eval hs0 (g k j)) (hψ_conv k)))
  · have hrew : (fun i x ↦ fderiv ℝ (fun y ↦ optimalFeedbackControl (matEval g) R (V i) y q) x) =
        fun i x ↦ (-(1 / 2 : ℝ)) • ∑ j : Fin m, R⁻¹ q j • ∑ k : Fin d,
          ((g k j).eval x •
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
                (fderiv ℝ (fderiv ℝ (V i)) x)) +
            fderiv ℝ (V i) x (EuclideanSpace.single k 1) • fderiv ℝ (g k j).eval x) := by
      ext i x v; rw [(fderiv_optimalFeedbackControl_coord hs1 g R (hV_cd i) q x).fderiv]
    have hrew' : (fun x ↦ fderiv ℝ (fun y ↦ optimalFeedbackControl (matEval g) R Vbar y q) x) =
        fun x ↦ (-(1 / 2 : ℝ)) • ∑ j : Fin m, R⁻¹ q j • ∑ k : Fin d,
          ((g k j).eval x •
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
                (fderiv ℝ (fderiv ℝ Vbar) x)) +
            fderiv ℝ Vbar x (EuclideanSpace.single k 1) • fderiv ℝ (g k j).eval x) := by
      ext x v; rw [(fderiv_optimalFeedbackControl_coord hs1 g R hVbar_cd q x).fderiv]
    rw [hrew, hrew']
    exact tendstoLocallyUniformly_const_smul (-(1 / 2 : ℝ))
      (tendstoLocallyUniformly_finset_sum Finset.univ fun j _ ↦
        tendstoLocallyUniformly_const_smul (R⁻¹ q j)
          (tendstoLocallyUniformly_finset_sum Finset.univ fun k _ ↦
            tendstoLocallyUniformly_add
              (tendstoLocallyUniformly_smul_left_continuous
                (BarronSpace.continuous_eval hs0 (g k j)) (hdψ_conv k))
              (tendstoLocallyUniformly_smul_right_continuous
                ((BarronSpace.contDiff_eval_nat 1 (by simpa using hs1) (g k j)).fderiv_right
                  (m := 0) le_rfl).continuous
                (hψ_conv k))))

private lemma optimalFeedbackControl_bounded_lipschitz {d m : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (g : Fin d → Fin m → BarronSpace d s) (R : Matrix (Fin m) (Fin m) ℝ)
    {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V) {M : ℝ} (hM0 : 0 ≤ M)
    (hV₁ : ∀ x, ‖fderiv ℝ V x‖ ≤ M) (hV₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ M) :
    (∃ M_u : ℝ, ∀ q x, |optimalFeedbackControl (matEval g) R V x q| ≤ M_u) ∧
    (∃ L_u : ℝ≥0, ∀ q, LipschitzWith L_u (fun x ↦ optimalFeedbackControl (matEval g) R V x q)) := by
  have hs0 : 0 ≤ s := by linarith
  have he_norm : ∀ k : Fin d, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
    rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  let Rsum : ℝ := ∑ q : Fin m, ∑ j : Fin m, |R⁻¹ q j|
  have hRsum : ∀ q : Fin m, ∑ j : Fin m, |R⁻¹ q j| ≤ Rsum := fun q ↦
    Finset.single_le_sum (f := fun r ↦ ∑ j : Fin m, |R⁻¹ r j|)
      (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ q)
  have hgn : ∀ k j, ‖g k j‖ ≤ matNorm g := fun k j ↦ by
    rw [matNorm_def]
    exact (Finset.single_le_sum (fun r _ ↦ norm_nonneg (g k r)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun p _ ↦ norm_nonneg (g r p))
        (Finset.mem_univ k))
  have hv1_le : ∀ k x, |fderiv ℝ V x (EuclideanSpace.single k 1)| ≤ M := fun k x ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ V x (EuclideanSpace.single k 1)‖
        ≤ ‖fderiv ℝ V x‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V x‖ := by rw [he_norm k, mul_one]
      _ ≤ M := hV₁ x
  refine ⟨⟨(1 / 2 : ℝ) * Rsum * ((d : ℝ) * matNorm g * M), fun q x ↦ ?_⟩, ?_⟩
  · rw [optimalFeedbackControl_coord_eq, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ j : Fin m, R⁻¹ q j *
            ∑ k : Fin d, (g k j).eval x * fderiv ℝ V x (EuclideanSpace.single k 1)|
        ≤ (1 / 2 : ℝ) * ∑ j : Fin m, |R⁻¹ q j| * ((d : ℝ) * matNorm g * M) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
          refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ matNorm g * M) fun k _ ↦ ?_).trans
            (by simp [mul_assoc])
          rw [abs_mul]
          exact mul_le_mul ((BarronSpace.prop_barron_embed_linfty hs0 (g k j) x).trans (hgn k j))
            (hv1_le k x) (abs_nonneg _) (matNorm_nonneg g)
      _ = (1 / 2 : ℝ) * (∑ j : Fin m, |R⁻¹ q j|) * ((d : ℝ) * matNorm g * M) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 2 : ℝ) * Rsum * ((d : ℝ) * matNorm g * M) := by
          have : 0 ≤ matNorm g := matNorm_nonneg g
          gcongr; exact hRsum q
  · let Lval : ℝ := (1 / 2 : ℝ) * Rsum * ((d : ℝ) * (2 * matNorm g * M))
    have hLval : 0 ≤ Lval := by
      have : 0 ≤ Rsum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : 0 ≤ matNorm g := matNorm_nonneg g
      positivity
    refine ⟨⟨Lval, hLval⟩, fun q ↦ lipschitzWith_of_nnNorm_fderiv_le
      (fun x ↦ (fderiv_optimalFeedbackControl_coord hs g R hV q x).differentiableAt) fun x ↦ ?_⟩
    change ‖fderiv ℝ (fun y ↦ optimalFeedbackControl (matEval g) R V y q) x‖ ≤ Lval
    rw [(fderiv_optimalFeedbackControl_coord hs g R hV q x).fderiv, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * ‖∑ j : Fin m, R⁻¹ q j • ∑ k : Fin d,
            ((g k j).eval x •
                ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
                  (fderiv ℝ (fderiv ℝ V) x)) +
              fderiv ℝ V x (EuclideanSpace.single k 1) • fderiv ℝ (g k j).eval x)‖
        ≤ (1 / 2 : ℝ) * ∑ j : Fin m, |R⁻¹ q j| * ((d : ℝ) * (2 * matNorm g * M)) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
          refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ 2 * matNorm g * M) fun k _ ↦ ?_).trans
            (by simp [mul_assoc])
          refine (norm_add_le _ _).trans ?_
          have h1 : ‖(g k j).eval x •
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
                (fderiv ℝ (fderiv ℝ V) x))‖ ≤ matNorm g * M := by
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul ((BarronSpace.prop_barron_embed_linfty hs0 (g k j) x).trans (hgn k j))
              (ContinuousLinearMap.opNorm_le_bound _ hM0 fun v ↦ ?_) (norm_nonneg _)
              (matNorm_nonneg g)
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
            calc ‖fderiv ℝ (fderiv ℝ V) x v (EuclideanSpace.single k 1)‖
                ≤ ‖fderiv ℝ (fderiv ℝ V) x v‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ V) x‖ * ‖v‖) * 1 := by
                  rw [he_norm k]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * ‖v‖ := by rw [mul_one]; gcongr; exact hV₂ x
          have h2 : ‖fderiv ℝ V x (EuclideanSpace.single k 1) • fderiv ℝ (g k j).eval x‖ ≤
              matNorm g * M := by
            rw [norm_smul, Real.norm_eq_abs, mul_comm (matNorm g) M]
            exact mul_le_mul (hv1_le k x)
              ((BarronSpace.norm_fderiv_eval_le_of_one_le hs (g k j) x).trans (hgn k j))
              (norm_nonneg _) hM0
          linarith
      _ = (1 / 2 : ℝ) * (∑ j : Fin m, |R⁻¹ q j|) * ((d : ℝ) * (2 * matNorm g * M)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ Lval := by
          dsimp only [Lval]; have : 0 ≤ matNorm g := matNorm_nonneg g; gcongr; exact hRsum q

/-! ### Proposition 3.10 (`prop:uni_conv_opt`) and Verification Optimality -/

/-- Core convergence and verification theorem for uniformly bounded policy iteration iterates:
when `s ≥ 2`, `γ > 0`, `R.PosDef`, and the spectral Barron norms `‖V^{(i)}‖_{𝓑^{s+1}}` are
uniformly bounded, the full sequences `{V^{(i)}}` and `{u^{(i)}}` converge in `C²_loc` and
`C¹_loc` to a classical HJB solution `(ū, Vbar)` which is admissible and globally optimal among all
bounded Lipschitz feedback controls. -/
theorem policyIter_converges_of_bdd {d m : ℕ} {s : ℝ} (hs : 2 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (u₀ : Fin m → BarronSpace d s)
    (hV_bdd : ∃ M : ℝ, ∀ i : ℕ, ‖policyIterV (by linarith) hγ f g ℓ R u₀ i‖ ≤ M) :
    ∃ Vbar : Euc d → ℝ,
      ContDiff ℝ 2 Vbar ∧
      TendstoC2Loc (fun i ↦ (policyIterV (by linarith) hγ f g ℓ R u₀ i).eval) Vbar ∧
      TendstoC1Loc (fun i ↦ vecEvalPi (policyIterU (by linarith) hγ f g ℓ R u₀ i))
        (optimalFeedbackControl (matEval g) R Vbar) ∧
      IsHJBSol γ (vecEval f) (matEval g) ℓ.eval R Vbar ∧
      IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R
        (optimalFeedbackControl (matEval g) R Vbar) ∧
      (∀ x : Euc d, Vbar x = costFunctional γ ℓ.eval R
        (optimalFeedbackControl (matEval g) R Vbar)
        (sdeSol d (controlledDrift (vecEval f) (matEval g)
          (optimalFeedbackControl (matEval g) R Vbar)) x)) ∧
      (∀ (u' : Euc d → Fin m → ℝ) (L_u : NNReal) (M_u' : ℝ),
        LipschitzWith L_u u' → (∀ x, ‖u' x‖ ≤ M_u') →
        ∀ x : Euc d, Vbar x ≤ costFunctional γ ℓ.eval R u'
          (sdeSol d (controlledDrift (vecEval f) (matEval g) u') x)) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨M₀, hM₀⟩ := hV_bdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  let u := policyIterU hs1 hγ f g ℓ R u₀
  let V := policyIterV hs1 hγ f g ℓ R u₀
  have hV_norm : ∀ i : ℕ, ‖V i‖ ≤ M := fun i ↦ (hM₀ i).trans (le_max_left M₀ 0)
  have hV_abs : ∀ i x, |(V i).eval x| ≤ M := fun i x ↦
    (BarronSpace.prop_barron_embed_linfty (by linarith) (V i) x).trans (hV_norm i)
  have hV_lip : ∀ i, LipschitzWith ⟨M, hM_nonneg⟩ (V i).eval := fun i ↦
    (BarronSpace.lipschitzWith_eval_of_one_le (by linarith) (V i)).weaken (hV_norm i)
  let Vbar : Euc d → ℝ := fun x ↦ ⨅ i : ℕ, (V i).eval x
  have hV_pt : ∀ x : Euc d, Tendsto (fun i ↦ (V i).eval x) atTop (𝓝 (Vbar x)) := fun x ↦
    tendsto_atTop_ciInf (antitone_policyIterV_eval hs1 hγ f g ℓ hR u₀ x)
      ⟨-M, by rintro _ ⟨i, rfl⟩; exact neg_le_of_abs_le (hV_abs i x)⟩
  have hV_loc : TendstoLocallyUniformly (fun i ↦ (V i).eval) Vbar atTop :=
    tendstoLocallyUniformly_of_closedBall fun R_b ↦
      tendstoUniformlyOn_of_subseq_limit hV_abs hV_lip (isCompact_closedBall 0 R_b)
        fun φ g hφ htu x hx ↦
          tendsto_nhds_unique (htu.tendsto_at hx) ((hV_pt x).comp hφ.tendsto_atTop)
  have hVbar_abs : ∀ x : Euc d, |Vbar x| ≤ M := fun x ↦
    le_of_tendsto (hV_pt x).abs (Eventually.of_forall fun i ↦ hV_abs i x)
  have hV_cd : ∀ i : ℕ, ContDiff ℝ 2 (V i).eval := fun i ↦
    BarronSpace.contDiff_eval_nat 2 (by norm_num; linarith) (V i)
  have hV_diff : ∀ i x, DifferentiableAt ℝ (V i).eval x := fun i x ↦
    ((hV_cd i).differentiable (by norm_num)) x
  have hV1_norm : ∀ i x, ‖fderiv ℝ (V i).eval x‖ ≤ M := fun i x ↦
    (BarronSpace.norm_fderiv_eval_le_of_one_le (by linarith) (V i) x).trans (hV_norm i)
  have hV2_norm : ∀ i x, ‖fderiv ℝ (fderiv ℝ (V i).eval) x‖ ≤ M := fun i x ↦
    (BarronSpace.norm_fderiv_fderiv_eval_le_of_two_le (by linarith) (V i) x).trans (hV_norm i)
  have hV1_diff : ∀ i x, DifferentiableAt ℝ (fderiv ℝ (V i).eval) x := fun i x ↦
    (((hV_cd i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hV1_lip : ∀ i, LipschitzWith ⟨M, hM_nonneg⟩ (fderiv ℝ (V i).eval) := fun i ↦
    lipschitzWith_of_nnNorm_fderiv_le (hV1_diff i) fun x ↦ NNReal.coe_le_coe.mp (hV2_norm i x)
  obtain ⟨hVbar_diff, _, hVbar1_norm, _, hV1_loc⟩ :=
    tendstoLocallyUniformly_fderiv_of_lipschitz hV_pt hV_diff hV1_norm hV1_lip
  have hV2_lip : ∀ i, LipschitzWith ⟨(d : ℝ) ^ 2 * M, by positivity⟩
      (fderiv ℝ (fderiv ℝ (V i).eval)) := fun i ↦
    (lipschitzWith_fderiv_fderiv_eval_of_three_le (by linarith) (V i)).weaken (by
      change (d : ℝ) ^ 2 * ‖V i‖ ≤ (d : ℝ) ^ 2 * M; gcongr; exact hV_norm i)
  obtain ⟨hVbar1_diff, hVbar2_cont, hVbar2_norm, _, hV2_loc⟩ :=
    tendstoLocallyUniformly_fderiv_of_lipschitz (fun x ↦ tendsto_at_of_loc hV1_loc x) hV1_diff
      hV2_norm hV2_lip
  have hVbar_cd : ContDiff ℝ 2 Vbar :=
    contDiff_two_of_differentiable_fderiv hVbar_diff hVbar1_diff hVbar2_cont
  have hC2 : TendstoC2Loc (fun i ↦ (V i).eval) Vbar := ⟨hV_loc, hV1_loc, hV2_loc⟩
  let ū : Euc d → Fin m → ℝ := optimalFeedbackControl (matEval g) R Vbar
  have hu_succ_eq : ∀ i : ℕ, vecEvalPi (u (i + 1)) =
      optimalFeedbackControl (matEval g) R (V i).eval := fun i ↦ by
    ext x q
    dsimp only [u, V]
    rw [policyIterU_succ, ← policyIterV_apply, vecEvalPi_policyUpdateBarron hs0 R g _ x,
      optimalFeedbackControl_apply]
    simp only [matEval_apply]
  have hC1_opt := tendstoC1Loc_optimalFeedbackControl hs g R hV_cd hVbar_cd hC2
  have hC1 : TendstoC1Loc (fun i ↦ vecEvalPi (u i)) ū :=
    ⟨fun q ↦ tendstoLocallyUniformly_shift_nat (by simpa only [hu_succ_eq] using hC1_opt.1 q),
     fun q ↦ tendstoLocallyUniformly_shift_nat (by simpa only [hu_succ_eq] using hC1_opt.2 q)⟩
  have hlin_sol : IsLinearizedHJBSol γ (vecEval f) (matEval g) ℓ.eval R ū Vbar := by
    rw [isLinearizedHJBSol_iff]
    refine ⟨hVbar_cd, fun x ↦ ?_⟩
    have hdrift_pt : Tendsto
        (fun i ↦ controlledDrift (vecEval f) (matEval g) (vecEvalPi (u i)) x)
        atTop (𝓝 (controlledDrift (vecEval f) (matEval g) ū x)) := by
      simp_rw [controlledDrift_apply]
      have hmul : Tendsto (fun i ↦ (matEval g x).mulVec (vecEvalPi (u i) x)) atTop
          (𝓝 ((matEval g x).mulVec (ū x))) :=
        tendsto_pi_nhds.mpr fun k ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact tendsto_sum_finset Finset.univ fun j _ ↦
            tendsto_const_nhds.mul (tendsto_at_of_loc (hC1.1 j) x)
      exact tendsto_const_nhds.add
        ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp hmul)
    have hfd_pt : Tendsto
        (fun i ↦ fderiv ℝ (V i).eval x
          (controlledDrift (vecEval f) (matEval g) (vecEvalPi (u i)) x))
        atTop (𝓝 (fderiv ℝ Vbar x (controlledDrift (vecEval f) (matEval g) ū x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((tendsto_at_of_loc hV1_loc x).prodMk_nhds hdrift_pt)
    have hlap_pt : Tendsto (fun i ↦ laplacian (V i).eval x) atTop (𝓝 (laplacian Vbar x)) := by
      simp_rw [laplacian_def]
      exact tendsto_sum_finset Finset.univ fun k _ ↦
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
          (ContinuousLinearMap.apply ℝ (Euc d →L[ℝ] ℝ)
            (EuclideanSpace.single k 1)).continuous).continuousAt.tendsto.comp
          (tendsto_at_of_loc hV2_loc x)
    have hquad_pt : Tendsto
        (fun i ↦ dotProduct (vecEvalPi (u i) x) (R.mulVec (vecEvalPi (u i) x)))
        atTop (𝓝 (dotProduct (ū x) (R.mulVec (ū x)))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_sum_finset Finset.univ fun j _ ↦
        (tendsto_at_of_loc (hC1.1 j) x).mul (tendsto_sum_finset Finset.univ fun k _ ↦
          tendsto_const_nhds.mul (tendsto_at_of_loc (hC1.1 k) x))
    have htot := ((((tendsto_const_nhds (x := -γ).mul (hV_pt x)).add hfd_pt).add hlap_pt).add
      (tendsto_const_nhds (x := ℓ.eval x))).add hquad_pt
    have hzero : (fun i ↦ -γ * (V i).eval x +
        fderiv ℝ (V i).eval x
          (controlledDrift (vecEval f) (matEval g) (vecEvalPi (u i)) x) +
        laplacian (V i).eval x + ℓ.eval x +
        dotProduct (vecEvalPi (u i) x) (R.mulVec (vecEvalPi (u i) x))) = fun _ ↦ 0 :=
      funext fun i ↦ by
        dsimp only [V]
        rw [policyIterV_apply]
        exact ((isLinearizedHJBSol_iff _ _ _ _ _ _ _).mp
          (solveLinearizedHJB_isLinearizedHJBSol hs1 hγ f g ℓ R (u i))).2 x
    rw [hzero] at htot
    exact tendsto_nhds_unique htot tendsto_const_nhds
  have hhjb : IsHJBSol γ (vecEval f) (matEval g) ℓ.eval R Vbar :=
    (isHJBSol_iff_optimalControl γ (vecEval f) (matEval g) ℓ.eval hR Vbar).mpr hlin_sol
  have hgn : ∀ k j, ‖g k j‖ ≤ matNorm g := fun k j ↦ by
    rw [matNorm_def]
    exact (Finset.single_le_sum (fun r _ ↦ norm_nonneg (g k r)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun p _ ↦ norm_nonneg (g r p))
        (Finset.mem_univ k))
  have hg_lip : ∀ k j, LipschitzWith ⟨matNorm g, matNorm_nonneg g⟩ (fun z ↦ matEval g z k j) :=
    fun k j ↦ by
      have heq : (fun z ↦ matEval g z k j) = (g k j).eval := funext fun z ↦ matEval_apply g z k j
      rw [heq]; exact (BarronSpace.lipschitzWith_eval_of_one_le hs1 (g k j)).weaken (hgn k j)
  have hg_bdd : ∀ k j z, |matEval g z k j| ≤ matNorm g := fun k j z ↦ by
    rw [matEval_apply]; exact (BarronSpace.prop_barron_embed_linfty hs0 (g k j) z).trans (hgn k j)
  obtain ⟨⟨M_ū, hū_bdd⟩, ⟨L_ū, hū_lip⟩⟩ :=
    optimalFeedbackControl_bounded_lipschitz hs1 g R hVbar_cd hM_nonneg hVbar1_norm hVbar2_norm
  have hū_adm : IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R ū :=
    isAdmissibleFeedbackControl_of_bounded_lipschitz hγ
      (BarronSpace.lipschitzWith_vecEval hs1 f) hg_lip hg_bdd hū_lip hū_bdd
      (BarronSpace.continuous_eval hs0 ℓ) (BarronSpace.prop_barron_embed_linfty hs0 ℓ)
  have hVbar_cost : ∀ x : Euc d, Vbar x = costFunctional γ ℓ.eval R ū
      (sdeSol d (controlledDrift (vecEval f) (matEval g) ū) x) := fun x ↦ by
    obtain ⟨L_b, hb_lip⟩ := exists_lipschitzWith_controlledDrift
      (BarronSpace.lipschitzWith_vecEval hs1 f) hg_lip hg_bdd hū_lip hū_bdd
    obtain ⟨M_b, hb_bdd⟩ := exists_norm_le_controlledDrift
      (norm_vecEval_le_vecNorm hs0 f) hg_bdd hū_bdd
    rw [costFunctional_apply]
    refine feynmanKac_eq_of_pde_eq hb_lip hb_bdd hγ hVbar_cd hVbar_abs hVbar1_norm hVbar2_norm
      (r := fun z ↦ ℓ.eval z + dotProduct (ū z) (R.mulVec (ū z))) (fun z ↦ ?_) x
    have hz := ((isLinearizedHJBSol_iff _ _ _ _ _ _ _).mp hlin_sol).2 z
    rw [laplacian_def] at hz; linarith
  have hVbar_opt : ∀ (u' : Euc d → Fin m → ℝ) (L_u : NNReal) (M_u' : ℝ),
      LipschitzWith L_u u' → (∀ x, ‖u' x‖ ≤ M_u') →
      ∀ x : Euc d, Vbar x ≤ costFunctional γ ℓ.eval R u'
        (sdeSol d (controlledDrift (vecEval f) (matEval g) u') x) := by
    intro u' L_u M_u' hu'_lip hu'_bdd x
    have hu'_coord_lip : ∀ q : Fin m, LipschitzWith L_u (fun z ↦ u' z q) := fun q ↦
      LipschitzWith.of_dist_le_mul fun z z' ↦
        (dist_le_pi_dist (u' z) (u' z') q).trans (hu'_lip.dist_le_mul z z')
    have hu'_coord_bdd : ∀ q z, |u' z q| ≤ M_u' := fun q z ↦ by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (u' z) q).trans (hu'_bdd z)
    obtain ⟨L_b, hb_lip⟩ := exists_lipschitzWith_controlledDrift
      (BarronSpace.lipschitzWith_vecEval hs1 f) hg_lip hg_bdd hu'_coord_lip hu'_coord_bdd
    obtain ⟨M_b, hb_bdd⟩ := exists_norm_le_controlledDrift
      (norm_vecEval_le_vecNorm hs0 f) hg_bdd hu'_coord_bdd
    let r : Euc d → ℝ := fun z ↦ ℓ.eval z + dotProduct (u' z) (R.mulVec (u' z))
    have hr_cont : Continuous r := by
      dsimp only [r, dotProduct, Matrix.mulVec]
      exact (BarronSpace.continuous_eval hs0 ℓ).add (continuous_sum_finset Finset.univ fun j _ ↦
        (hu'_coord_lip j).continuous.mul (continuous_sum_finset Finset.univ fun k _ ↦
          continuous_const.mul (hu'_coord_lip k).continuous))
    have hr_bdd : ∀ z, |r z| ≤ ‖ℓ‖ + ∑ j : Fin m, ∑ k : Fin m, |R j k| * (max M_u' 0) ^ 2 :=
      fun z ↦ by
        refine (abs_add_le _ _).trans
          (add_le_add (BarronSpace.prop_barron_embed_linfty hs0 ℓ z) ?_)
        simp only [dotProduct, Matrix.mulVec]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        have hinner : |∑ k : Fin m, R j k * u' z k| ≤ ∑ k : Fin m, |R j k| * max M_u' 0 :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; gcongr; exact (hu'_coord_bdd k z).trans (le_max_left _ _))
        calc |u' z j| * |∑ k : Fin m, R j k * u' z k|
            ≤ max M_u' 0 * ∑ k : Fin m, |R j k| * max M_u' 0 :=
              mul_le_mul ((hu'_coord_bdd j z).trans (le_max_left _ _)) hinner
                (abs_nonneg _) (le_max_right _ _)
          _ = ∑ k : Fin m, |R j k| * (max M_u' 0) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [costFunctional_apply]
    refine feynmanKac_le_of_pde_le hb_lip hb_bdd hγ hVbar_cd hVbar_abs hVbar1_norm hVbar2_norm
      hr_cont hr_bdd (fun z ↦ ?_) x
    have hmin := optimalFeedbackControl_le (vecEval f) (matEval g) ℓ.eval hR Vbar z (u' z)
    have hdrift_eq : controlledDrift (vecEval f) (matEval g) (fun _ ↦ u' z) z =
        controlledDrift (vecEval f) (matEval g) u' z := by simp [controlledDrift_apply]
    rw [hdrift_eq] at hmin
    have hz := ((isLinearizedHJBSol_iff _ _ _ _ _ _ _).mp hlin_sol).2 z
    rw [laplacian_def] at hz; dsimp only [r, ū] at hmin hz ⊢; linarith
  exact ⟨Vbar, hVbar_cd, hC2, hC1, hhjb, hū_adm, hVbar_cost, hVbar_opt⟩

/-- **Proposition 3.10** (`prop:uni_conv_opt`): under `s ≥ 2`, `γ > 0`, `R.PosDef`, Assumption A,
and the sharp hypotheses of Proposition 3.9, there exists a fixed point `x₀ ∈ (0, c / d)` such
that for every initial control `u₀ ∈ 𝓑ˢ(ℝᵈ)` with `‖u₀‖_{𝓑ˢ} < x₀`, Algorithm 1 generates
`{u^{(i)}}` and `{V^{(i)}}` converging in `C¹_loc(ℝᵈ)` and `C²_loc(ℝᵈ)` to an optimal classical
solution `(ū, Vbar)` of the HJB equation (`eq:HJB_qd`). -/
theorem prop_uni_conv_opt {d m : ℕ} {s : ℝ} (hs : 2 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (hA : AssumptionA f g ℓ)
    {C_R1 C_R2 : ℝ} (hC1 : 0 < C_R1) (hC2 : 0 < C_R2)
    (hquad : ∀ u : Fin m → BarronSpace d s,
      ‖quadFormBarron (by linarith) R u‖ ≤ C_R1 * (vecNorm u) ^ 2)
    (hupd : ∀ V : BarronSpace d (s + 1),
      vecNorm (policyUpdateBarron (by linarith) R g V) ≤ C_R2 * matNorm g * ‖V‖)
    (hlarge : vecNorm f + 2 * matNorm g * Real.sqrt ‖ℓ‖ *
      Real.sqrt (C_R1 * C_R2 ^ 2 + C_R2) ≤ 2 * (Real.sqrt (1 + γ) - 1))
    (hc_pos : 0 < 2 * (Real.sqrt (1 + γ) - 1) - vecNorm f) :
    let a : ℝ := C_R2 * matNorm g * ‖ℓ‖
    let b : ℝ := C_R1 * C_R2 * matNorm g
    let c : ℝ := 2 * (Real.sqrt (1 + γ) - 1) - vecNorm f
    let d_coef : ℝ := matNorm g
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < c / d_coef ∧ propBddIteratesH a b c d_coef x₀ = x₀ ∧
      ∀ u₀ : Fin m → BarronSpace d s, vecNorm u₀ < x₀ →
        ∃ Vbar : Euc d → ℝ,
          ContDiff ℝ 2 Vbar ∧
          TendstoC2Loc (fun i ↦ (policyIterV (by linarith) hγ f g ℓ R u₀ i).eval) Vbar ∧
          TendstoC1Loc (fun i ↦ vecEvalPi (policyIterU (by linarith) hγ f g ℓ R u₀ i))
            (optimalFeedbackControl (matEval g) R Vbar) ∧
          IsHJBSol γ (vecEval f) (matEval g) ℓ.eval R Vbar ∧
          IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R
            (optimalFeedbackControl (matEval g) R Vbar) ∧
          (∀ x : Euc d, Vbar x = costFunctional γ ℓ.eval R
            (optimalFeedbackControl (matEval g) R Vbar)
            (sdeSol d (controlledDrift (vecEval f) (matEval g)
              (optimalFeedbackControl (matEval g) R Vbar)) x)) ∧
          (∀ (u' : Euc d → Fin m → ℝ) (L_u : NNReal) (M_u' : ℝ),
            LipschitzWith L_u u' → (∀ x, ‖u' x‖ ≤ M_u') →
            ∀ x : Euc d, Vbar x ≤ costFunctional γ ℓ.eval R u'
              (sdeSol d (controlledDrift (vecEval f) (matEval g) u') x)) := by
  obtain ⟨x₀, hx₀_pos, hx₀_lt, hfix, hiter⟩ :=
    prop_bdd_iterates (by linarith : 1 ≤ s) hγ f g ℓ R ((assumptionA_iff f g ℓ).mp hA)
      hC1 hC2 hquad hupd hlarge hc_pos
  exact ⟨x₀, hx₀_pos, hx₀_lt, hfix, fun u₀ hu₀ ↦
    policyIter_converges_of_bdd hs hγ f g ℓ hR u₀ ⟨_, (hiter u₀ hu₀).2.1⟩⟩

/-! ### Theorem 1 (`thm:main_uni_conv`) -/

/-- **Theorem 1** (`thm:main_uni_conv`): suppose Assumption A holds for `s ≥ 2` and `R.PosDef`.
Then there exists `C > 0` (namely `gammaThreshold f g ℓ R`) such that for every discount factor
`γ ≥ C`, there exist uniformly bounded spectral Barron sequences `{u^{(i)}} ⊂ 𝓑ˢ(ℝᵈ)` and
`{V^{(i)}} ⊂ 𝓑^{s+1}(ℝᵈ)` converging in `C¹_loc(ℝᵈ)` and `C²_loc(ℝᵈ)` respectively to an optimal
classical HJB solution `(ū, Vbar)` with `ū = -(1/2) R⁻¹ gᵀ ∇Vbar`. -/
theorem thm_main_uni_conv {d m : ℕ} {s : ℝ} (hs : 2 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (hA : AssumptionA f g ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, C ≤ γ →
      ∃ (u : ℕ → Fin m → BarronSpace d s) (V : ℕ → BarronSpace d (s + 1))
        (ū : Euc d → Fin m → ℝ) (Vbar : Euc d → ℝ),
        (∃ M_u M_V : ℝ, (∀ i, vecNorm (u i) ≤ M_u) ∧ (∀ i, ‖V i‖ ≤ M_V)) ∧
        ContDiff ℝ 2 Vbar ∧
        TendstoC1Loc (fun i ↦ vecEvalPi (u i)) ū ∧
        TendstoC2Loc (fun i ↦ (V i).eval) Vbar ∧
        ū = optimalFeedbackControl (matEval g) R Vbar ∧
        IsHJBSol γ (vecEval f) (matEval g) ℓ.eval R Vbar ∧
        IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R ū ∧
        (∀ x : Euc d, Vbar x = costFunctional γ ℓ.eval R ū
          (sdeSol d (controlledDrift (vecEval f) (matEval g) ū) x)) ∧
        (∀ (u' : Euc d → Fin m → ℝ) (L_u : NNReal) (M_u' : ℝ),
          LipschitzWith L_u u' → (∀ x, ‖u' x‖ ≤ M_u') →
          ∀ x : Euc d, Vbar x ≤ costFunctional γ ℓ.eval R u'
            (sdeSol d (controlledDrift (vecEval f) (matEval g) u') x)) := by
  refine ⟨gammaThreshold f g ℓ R, gammaThreshold_pos f g ℓ R, fun γ hγ_ge ↦ ?_⟩
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨hγ, x₀, hx₀_pos, _, hiter⟩ := exists_large_gamma_bdd_iterates hs1 f g ℓ hR hA hγ_ge
  let u₀ : Fin m → BarronSpace d s := fun _ ↦ 0
  obtain ⟨hu_bdd, hV_bdd⟩ := hiter u₀ (by simpa [u₀] using hx₀_pos)
  obtain ⟨Vbar, hVbar_cd, hC2, hC1, hhjb, hadm, hcost, hopt⟩ :=
    policyIter_converges_of_bdd hs hγ f g ℓ hR u₀ ⟨_, hV_bdd⟩
  exact ⟨policyIterU hs1 hγ f g ℓ R u₀, policyIterV hs1 hγ f g ℓ R u₀,
    optimalFeedbackControl (matEval g) R Vbar, Vbar,
    ⟨x₀, _, fun i ↦ (hu_bdd i).le, hV_bdd⟩,
    hVbar_cd, hC1, hC2, rfl, hhjb, hadm, hcost, hopt⟩

/-! ### Theorem 2 (`thm:main_nn_appx`): Dimension-Free Two-Layer Neural Network Approximation -/

private lemma abs_iteratedFDeriv_le_of_le_one {d : ℕ} {h : Euc d → ℝ}
    {r : ℕ} (hr : r ≤ 1) (α : Fin r → Fin d) (x : Euc d) {ε : ℝ}
    (h0 : |h x| ≤ ε) (h1 : ‖fderiv ℝ h x‖ ≤ ε) :
    |iteratedFDeriv ℝ r h x (fun j ↦ EuclideanSpace.single (α j) 1)| ≤ ε := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · simpa [iteratedFDeriv_zero_apply] using h0
  · rw [iteratedFDeriv_one_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ h x (EuclideanSpace.single (α 0) 1)‖
        ≤ ‖fderiv ℝ h x‖ * ‖EuclideanSpace.single (α 0) (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ h x‖ := by rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one]
      _ ≤ ε := h1

private lemma abs_iteratedFDeriv_le_of_le_two {d : ℕ} {h : Euc d → ℝ}
    {r : ℕ} (hr : r ≤ 2) (α : Fin r → Fin d) (x : Euc d) {ε : ℝ}
    (h0 : |h x| ≤ ε) (h1 : ‖fderiv ℝ h x‖ ≤ ε) (h2 : ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ ε) :
    |iteratedFDeriv ℝ r h x (fun j ↦ EuclideanSpace.single (α j) 1)| ≤ ε := by
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hrc with rfl | rfl | rfl
  · simpa [iteratedFDeriv_zero_apply] using h0
  · exact abs_iteratedFDeriv_le_of_le_one le_rfl α x h0 h1
  · rw [iteratedFDeriv_two_apply, ← Real.norm_eq_abs]
    have he0 : ‖EuclideanSpace.single (α 0) (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have he1 : ‖EuclideanSpace.single (α 1) (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    calc ‖fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single (α 0) 1) (EuclideanSpace.single (α 1) 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single (α 0) 1)‖ *
            ‖EuclideanSpace.single (α 1) (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ h) x‖ * ‖EuclideanSpace.single (α 0) (1 : ℝ)‖) * 1 := by
          rw [he1]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ h) x‖ := by rw [he0, mul_one, mul_one]
      _ ≤ ε := h2

private lemma contDiff_one_of_tendstoC1Loc {d m : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {u : ℕ → Fin m → BarronSpace d s} {ū : Euc d → Fin m → ℝ}
    (hu : TendstoC1Loc (fun i ↦ vecEvalPi (u i)) ū) (q : Fin m) :
    ContDiff ℝ 1 (fun x ↦ ū x q) := by
  have hs1' : ((1 : ℕ) : ℝ) ≤ s := by simpa using hs
  have heval : ∀ i, (fun y ↦ vecEvalPi (u i) y q) = (u i q).eval :=
    fun i ↦ funext fun y ↦ vecEvalPi_apply (u i) y q
  have hdiff : Differentiable ℝ (fun x ↦ ū x q) := fun x ↦
    (hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      (hu.2 q).tendstoLocallyUniformlyOn
      (fun i y _ ↦ by
        rw [heval i]
        exact ((BarronSpace.contDiff_eval_nat 1 hs1' (u i q)).differentiable
          (by norm_num) y).hasFDerivAt)
      (fun y _ ↦ tendsto_at_of_loc (hu.1 q) y) (Set.mem_univ x)).differentiableAt
  have hcont : Continuous (fderiv ℝ (fun x ↦ ū x q)) :=
    (hu.2 q).continuous (Eventually.of_forall fun i ↦ by
      rw [heval i]
      exact ((BarronSpace.contDiff_eval_nat 1 hs1' (u i q)).fderiv_right
        (m := 0) le_rfl).continuous).frequently
  exact contDiff_one_of_differentiable_continuous_fderiv hdiff hcont

/-- General form of **Theorem 2** (`thm:main_nn_appx`): applies directly to any uniformly bounded
spectral Barron sequences `{u^{(i)}} ⊂ 𝓑ˢ(ℝᵈ)` and `{V^{(i)}} ⊂ 𝓑^{s+1}(ℝᵈ)` (`s ≥ 2`) converging
in `C¹_loc` / `C²_loc` to `(ū, Vbar)` (in particular, to the outputs of `thm_main_uni_conv`). -/
theorem thm_main_nn_appx_of_tendsto {d m : ℕ} {s : ℝ} (hs : 2 ≤ s)
    {u : ℕ → Fin m → BarronSpace d s} {V : ℕ → BarronSpace d (s + 1)}
    {ū : Euc d → Fin m → ℝ} {Vbar : Euc d → ℝ}
    (hu_bdd : ∃ M_u : ℝ, ∀ i, vecNorm (u i) ≤ M_u)
    (hV_bdd : ∃ M_V : ℝ, ∀ i, ‖V i‖ ≤ M_V)
    (hu_conv : TendstoC1Loc (fun i ↦ vecEvalPi (u i)) ū)
    (hV_conv : TendstoC2Loc (fun i ↦ (V i).eval) Vbar)
    (hVbar_cd : ContDiff ℝ 2 Vbar)
    {K : Set (Euc d)} (hK : IsCompact K) {n : ℕ} (hn : 0 < n) :
    (∃ (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ),
      sobolevVecNorm 1 K (fun x q ↦ cosineNetVec n a w b x q - ū x q) ≤
        Real.sqrt (volume.real K) *
          (1 + ⨆ i : ℕ, vecNorm (vecEmbed (by linarith : (1 : ℝ) ≤ s) (u i))) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ (c : Fin n → ℝ) (v : Fin n → Euc d) (d_b : Fin n → ℝ),
      sobolevNorm 2 K (fun x ↦ cosineNet n c v d_b x - Vbar x) ≤
        Real.sqrt (volume.real K) *
          (1 + ⨆ i : ℕ, ‖BarronSpace.embedCLM (by linarith : (2 : ℝ) ≤ s + 1) (V i)‖) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs1' : ((1 : ℕ) : ℝ) ≤ s := by simpa using hs1
  have hs2 : (2 : ℝ) ≤ s + 1 := by linarith
  have hs2' : ((2 : ℕ) : ℝ) ≤ s + 1 := by norm_num; linarith
  have hpow_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hK_nonneg : 0 ≤ volume.real K := ENNReal.toReal_nonneg
  constructor
  · obtain ⟨M_u, hM_u⟩ := hu_bdd
    have hū_cd : ∀ q : Fin m, ContDiff ℝ 1 (fun x ↦ ū x q) :=
      contDiff_one_of_tendstoC1Loc hs1 hu_conv
    let C₁ : ℝ := Real.sqrt ((m : ℝ) * ∑ r ∈ Finset.range 2, (d : ℝ) ^ r)
    let ε₁ : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) / (C₁ + 1)
    have hC₁_pos : 0 < C₁ + 1 := by positivity
    have hε₁_pos : 0 < ε₁ := div_pos hpow_pos hC₁_pos
    have hev_all : ∀ᶠ i in atTop, ∀ q : Fin m,
        (∀ x ∈ K, dist (ū x q) ((u i q).eval x) < ε₁) ∧
        (∀ x ∈ K, dist (fderiv ℝ (fun y ↦ ū y q) x) (fderiv ℝ (u i q).eval x) < ε₁) := by
      rw [eventually_all]
      intro q
      have h0 := Metric.tendstoUniformlyOn_iff.mp
        (tendstoLocallyUniformly_iff_forall_isCompact.mp (hu_conv.1 q) K hK) ε₁ hε₁_pos
      have h1 := Metric.tendstoUniformlyOn_iff.mp
        (tendstoLocallyUniformly_iff_forall_isCompact.mp (hu_conv.2 q) K hK) ε₁ hε₁_pos
      filter_upwards [h0, h1] with i hi0 hi1
      exact ⟨fun x hx ↦ by simpa [vecEvalPi_apply] using hi0 x hx, fun x hx ↦ by
        have heq : (fun y ↦ vecEvalPi (u i) y q) = (u i q).eval :=
          funext fun y ↦ vecEvalPi_apply (u i) y q
        simpa [heq] using hi1 x hx⟩
    obtain ⟨N, hN⟩ := hev_all.exists
    have htail : sobolevVecNorm 1 K (fun x q ↦ (u N q).eval x - ū x q) ≤
        Real.sqrt (volume.real K) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hb := sobolevVecNorm_le_of_bound (k := 1) hK
        (fun q ↦ (BarronSpace.contDiff_eval_nat 1 hs1' (u N q)).sub (hū_cd q)) hε₁_pos.le
        fun q r hr α x hx ↦ by
          have h0 : |(u N q).eval x - ū x q| ≤ ε₁ := by
            rw [← Real.dist_eq, dist_comm]; exact ((hN q).1 x hx).le
          have h1 : ‖fderiv ℝ (fun y ↦ (u N q).eval y - ū y q) x‖ ≤ ε₁ := by
            have hfd_sub : fderiv ℝ (fun y ↦ (u N q).eval y - ū y q) x =
                fderiv ℝ (u N q).eval x - fderiv ℝ (fun y ↦ ū y q) x :=
              (((BarronSpace.contDiff_eval_nat 1 hs1' (u N q)).differentiable
                (by norm_num) x).hasFDerivAt.fun_sub
                ((hū_cd q).differentiable (by norm_num) x).hasFDerivAt).fderiv
            rw [hfd_sub, ← dist_eq_norm, dist_comm]; exact ((hN q).2 x hx).le
          exact abs_iteratedFDeriv_le_of_le_one hr α x h0 h1
      have hsplit : Real.sqrt ((m : ℝ) * volume.real K * ∑ r ∈ Finset.range 2, (d : ℝ) ^ r) =
          Real.sqrt (volume.real K) * C₁ := by
        have hrew : (m : ℝ) * volume.real K * ∑ r ∈ Finset.range 2, (d : ℝ) ^ r =
            volume.real K * ((m : ℝ) * ∑ r ∈ Finset.range 2, (d : ℝ) ^ r) := by ring
        rw [hrew, Real.sqrt_mul hK_nonneg]
      rw [hsplit, mul_assoc] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      calc C₁ * ε₁ ≤ (C₁ + 1) * ε₁ := by gcongr; linarith
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_div_cancel₀ _ hC₁_pos.ne'
    let uN1 : Fin m → BarronSpace d ((1 : ℕ) : ℝ) := vecEmbed hs1' (u N)
    obtain ⟨_, a, w, b, happ⟩ := prop_nn_apprx_spec_barron_vec 1 uN1 hK hn
    have happ' : sobolevVecNorm 1 K (fun x q ↦ cosineNetVec n a w b x q - (u N q).eval x) ≤
        Real.sqrt (volume.real K) * vecNorm (vecEmbed hs1 (u N)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have heval : (fun x q ↦ cosineNetVec n a w b x q - (uN1 q).eval x) =
          fun x q ↦ cosineNetVec n a w b x q - (u N q).eval x := by
        ext x q; simp [uN1, BarronSpace.eval_embedCLM (by linarith : 0 ≤ s)]
      have hnorm : vecNorm uN1 = vecNorm (vecEmbed hs1 (u N)) := by
        simp only [uN1, vecNorm_def, vecEmbed_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [BarronSpace.norm_eq_integral, BarronSpace.norm_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [BarronSpace.hat_embedCLM_ae hs1' (u N q),
          BarronSpace.hat_embedCLM_ae hs1 (u N q)] with ξ h1 h2
        rw [h1, h2, Nat.cast_one]
      rw [heval, hnorm] at happ; exact happ
    have hle_sup : vecNorm (vecEmbed hs1 (u N)) ≤ ⨆ i : ℕ, vecNorm (vecEmbed hs1 (u i)) :=
      le_ciSup ⟨M_u, by rintro _ ⟨i, rfl⟩; exact (vecNorm_vecEmbed_le hs1 (u i)).trans (hM_u i)⟩ N
    refine ⟨a, w, b, ?_⟩
    have hdecomp : (fun x q ↦ cosineNetVec n a w b x q - ū x q) =
        fun x q ↦ (cosineNetVec n a w b x q - (u N q).eval x) + ((u N q).eval x - ū x q) := by
      ext x q; ring
    rw [hdecomp]
    calc sobolevVecNorm 1 K _
        ≤ sobolevVecNorm 1 K (fun x q ↦ cosineNetVec n a w b x q - (u N q).eval x) +
            sobolevVecNorm 1 K (fun x q ↦ (u N q).eval x - ū x q) :=
          sobolevVecNorm_add_le (k := 1) hK
            (fun q ↦ ((contDiff_cosineNetVec n a w b q).of_le le_top).sub
              (BarronSpace.contDiff_eval_nat 1 hs1' (u N q)))
            (fun q ↦ (BarronSpace.contDiff_eval_nat 1 hs1' (u N q)).sub (hū_cd q))
      _ ≤ Real.sqrt (volume.real K) * vecNorm (vecEmbed hs1 (u N)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            Real.sqrt (volume.real K) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := add_le_add happ' htail
      _ ≤ Real.sqrt (volume.real K) * (⨆ i : ℕ, vecNorm (vecEmbed hs1 (u i))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) + Real.sqrt (volume.real K) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = Real.sqrt (volume.real K) * (1 + ⨆ i : ℕ, vecNorm (vecEmbed hs1 (u i))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  · obtain ⟨M_V, hM_V⟩ := hV_bdd
    let C₂ : ℝ := Real.sqrt (∑ r ∈ Finset.range 3, (d : ℝ) ^ r)
    let ε₂ : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) / (C₂ + 1)
    have hC₂_pos : 0 < C₂ + 1 := by positivity
    have hε₂_pos : 0 < ε₂ := div_pos hpow_pos hC₂_pos
    have h0 := Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hV_conv.1 K hK) ε₂ hε₂_pos
    have h1 := Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hV_conv.2.1 K hK) ε₂ hε₂_pos
    have h2 := Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hV_conv.2.2 K hK) ε₂ hε₂_pos
    obtain ⟨N, hN0, hN1, hN2⟩ := (h0.and (h1.and h2)).exists
    have hVN_cd : ContDiff ℝ 2 (V N).eval := BarronSpace.contDiff_eval_nat 2 hs2' (V N)
    have htail : sobolevNorm 2 K (fun x ↦ (V N).eval x - Vbar x) ≤
        Real.sqrt (volume.real K) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hb := sobolevNorm_le_of_bound (k := 2) hK (hVN_cd.sub hVbar_cd) hε₂_pos.le
        fun r hr α x hx ↦ by
          have hb0 : |(V N).eval x - Vbar x| ≤ ε₂ := by
            rw [← Real.dist_eq, dist_comm]; exact (hN0 x hx).le
          have hfd1_eq : fderiv ℝ (fun y ↦ (V N).eval y - Vbar y) =
              fun y ↦ fderiv ℝ (V N).eval y - fderiv ℝ Vbar y := by
            ext y v
            rw [((hVN_cd.differentiable (by norm_num) y).hasFDerivAt.fun_sub
              (hVbar_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv]
          have hb1 : ‖fderiv ℝ (fun y ↦ (V N).eval y - Vbar y) x‖ ≤ ε₂ := by
            rw [hfd1_eq, ← dist_eq_norm, dist_comm]; exact (hN1 x hx).le
          have hb2 : ‖fderiv ℝ (fderiv ℝ (fun y ↦ (V N).eval y - Vbar y)) x‖ ≤ ε₂ := by
            rw [hfd1_eq]
            have hfd2_eq : fderiv ℝ (fun y ↦ fderiv ℝ (V N).eval y - fderiv ℝ Vbar y) x =
                fderiv ℝ (fderiv ℝ (V N).eval) x - fderiv ℝ (fderiv ℝ Vbar) x :=
              ((((hVN_cd.fderiv_right (m := 1) (by norm_num)).differentiable
                (by norm_num) x).hasFDerivAt).fun_sub
                (((hVbar_cd.fderiv_right (m := 1) (by norm_num)).differentiable
                  (by norm_num) x).hasFDerivAt)).fderiv
            rw [hfd2_eq, ← dist_eq_norm, dist_comm]; exact (hN2 x hx).le
          exact abs_iteratedFDeriv_le_of_le_two hr α x hb0 hb1 hb2
      rw [Real.sqrt_mul hK_nonneg, mul_assoc] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      calc C₂ * ε₂ ≤ (C₂ + 1) * ε₂ := by gcongr; linarith
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_div_cancel₀ _ hC₂_pos.ne'
    let VN2 : BarronSpace d ((2 : ℕ) : ℝ) := BarronSpace.embedCLM hs2' (V N)
    obtain ⟨_, c, v, d_b, happ⟩ := prop_nn_apprx_spec_barron 2 VN2 hK hn
    have happ' : sobolevNorm 2 K (fun x ↦ cosineNet n c v d_b x - (V N).eval x) ≤
        Real.sqrt (volume.real K) * ‖BarronSpace.embedCLM hs2 (V N)‖ *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have heval : (fun x ↦ cosineNet n c v d_b x - VN2.eval x) =
          fun x ↦ cosineNet n c v d_b x - (V N).eval x := by
        ext x; simp [VN2, BarronSpace.eval_embedCLM (by linarith : 0 ≤ s + 1)]
      have hnorm : ‖VN2‖ = ‖BarronSpace.embedCLM hs2 (V N)‖ := rfl
      rw [heval, hnorm] at happ; exact happ
    have hle_sup : ‖BarronSpace.embedCLM hs2 (V N)‖ ≤
        ⨆ i : ℕ, ‖BarronSpace.embedCLM hs2 (V i)‖ :=
      le_ciSup ⟨M_V, by
        rintro _ ⟨i, rfl⟩
        exact (BarronSpace.norm_embedCLM_le hs2 (V i)).trans (hM_V i)⟩ N
    refine ⟨c, v, d_b, ?_⟩
    have hdecomp : (fun x ↦ cosineNet n c v d_b x - Vbar x) =
        fun x ↦ (cosineNet n c v d_b x - (V N).eval x) + ((V N).eval x - Vbar x) := by
      ext x; ring
    rw [hdecomp]
    calc sobolevNorm 2 K _
        ≤ sobolevNorm 2 K (fun x ↦ cosineNet n c v d_b x - (V N).eval x) +
            sobolevNorm 2 K (fun x ↦ (V N).eval x - Vbar x) :=
          sobolevNorm_add_le (k := 2) hK (((contDiff_cosineNet n c v d_b).of_le le_top).sub hVN_cd)
            (hVN_cd.sub hVbar_cd)
      _ ≤ Real.sqrt (volume.real K) * ‖BarronSpace.embedCLM hs2 (V N)‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            Real.sqrt (volume.real K) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := add_le_add happ' htail
      _ ≤ Real.sqrt (volume.real K) * (⨆ i : ℕ, ‖BarronSpace.embedCLM hs2 (V i)‖) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) + Real.sqrt (volume.real K) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = Real.sqrt (volume.real K) * (1 + ⨆ i : ℕ, ‖BarronSpace.embedCLM hs2 (V i)‖) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Theorem 2** (`thm:main_nn_appx`): under the assumptions of Theorem 1 (`s ≥ 2`, `R.PosDef`,
Assumption A), for any discount factor `γ ≥ gammaThreshold f g ℓ R`, the spectral Barron policy
iteration sequences `{u^{(i)}}` and `{V^{(i)}}` and optimal HJB solution `(ū, Vbar)` satisfy, for
every compact `K ⊂ ℝᵈ` and every `n > 0`, dimension-free `O(n^{-1/2})` approximation bounds in
`H¹(K)` and `H²(K)` by cosine-activated two-layer neural networks with `n` hidden neurons. -/
theorem thm_main_nn_appx {d m : ℕ} {s : ℝ} (hs : 2 ≤ s)
    (f : Fin d → BarronSpace d s) (g : Fin d → Fin m → BarronSpace d s)
    (ℓ : BarronSpace d s) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (hA : AssumptionA f g ℓ) {γ : ℝ} (hγ_ge : gammaThreshold f g ℓ R ≤ γ) :
    ∃ (u : ℕ → Fin m → BarronSpace d s) (V : ℕ → BarronSpace d (s + 1))
      (ū : Euc d → Fin m → ℝ) (Vbar : Euc d → ℝ),
      ContDiff ℝ 2 Vbar ∧
      TendstoC1Loc (fun i ↦ vecEvalPi (u i)) ū ∧
      TendstoC2Loc (fun i ↦ (V i).eval) Vbar ∧
      ū = optimalFeedbackControl (matEval g) R Vbar ∧
      IsHJBSol γ (vecEval f) (matEval g) ℓ.eval R Vbar ∧
      ∀ (K : Set (Euc d)), IsCompact K → ∀ (n : ℕ), 0 < n →
        (∃ (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ),
          sobolevVecNorm 1 K (fun x q ↦ cosineNetVec n a w b x q - ū x q) ≤
            Real.sqrt (volume.real K) *
              (1 + ⨆ i : ℕ, vecNorm (vecEmbed (by linarith : (1 : ℝ) ≤ s) (u i))) *
              (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        (∃ (c : Fin n → ℝ) (v : Fin n → Euc d) (d_b : Fin n → ℝ),
          sobolevNorm 2 K (fun x ↦ cosineNet n c v d_b x - Vbar x) ≤
            Real.sqrt (volume.real K) *
              (1 + ⨆ i : ℕ, ‖BarronSpace.embedCLM (by linarith : (2 : ℝ) ≤ s + 1) (V i)‖) *
              (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨hγ, x₀, hx₀_pos, _, hiter⟩ :=
    exists_large_gamma_bdd_iterates (by linarith : 1 ≤ s) f g ℓ hR hA hγ_ge
  let u₀ : Fin m → BarronSpace d s := fun _ ↦ 0
  obtain ⟨hu_bdd, hV_bdd⟩ := hiter u₀ (by simpa [u₀] using hx₀_pos)
  obtain ⟨Vbar, hVbar_cd, hC2, hC1, hhjb, _, _, _⟩ :=
    policyIter_converges_of_bdd.{0} hs hγ f g ℓ hR u₀ ⟨_, hV_bdd⟩
  exact ⟨policyIterU (by linarith) hγ f g ℓ R u₀, policyIterV (by linarith) hγ f g ℓ R u₀,
    optimalFeedbackControl (matEval g) R Vbar, Vbar, hVbar_cd, hC1, hC2, rfl, hhjb,
    fun K hK n hn ↦ thm_main_nn_appx_of_tendsto hs ⟨x₀, fun i ↦ (hu_bdd i).le⟩ ⟨_, hV_bdd⟩
      hC1 hC2 hVbar_cd hK hn⟩

/-! ### Non-Vacuity Witness (`d = 2, m = 2, s = 2`) -/

/-- Non-vacuity witness for Theorems 1 and 2: on `ℝ²` (`d = 2, m = 2, s = 2`), the nonzero
Gaussian spectral Barron system built from `gaussianBarron 2 2` with `R = I₂` jointly satisfies
all hypotheses of `thm_main_uni_conv` and `thm_main_nn_appx`, yielding a concrete discount
`γ ≥ C > 0`, a classical optimal HJB solution `(ū, Vbar)`, and `n = 10` cosine neural network
approximants on the closed unit ball `Metric.closedBall (0 : Euc 2) 1`. -/
theorem thm_main_nonvacuous :
    ∃ (f : Fin 2 → BarronSpace 2 2) (g : Fin 2 → Fin 2 → BarronSpace 2 2)
      (ℓ : BarronSpace 2 2) (R : Matrix (Fin 2) (Fin 2) ℝ) (C γ : ℝ)
      (u : ℕ → Fin 2 → BarronSpace 2 2) (V : ℕ → BarronSpace 2 (2 + 1))
      (ū : Euc 2 → Fin 2 → ℝ) (Vbar : Euc 2 → ℝ),
      f ≠ 0 ∧ g ≠ 0 ∧ ℓ ≠ 0 ∧ R.PosDef ∧ AssumptionA f g ℓ ∧
      0 < C ∧ C ≤ γ ∧
      ContDiff ℝ 2 Vbar ∧
      TendstoC1Loc (fun i ↦ vecEvalPi (u i)) ū ∧
      TendstoC2Loc (fun i ↦ (V i).eval) Vbar ∧
      IsHJBSol γ (vecEval f) (matEval g) ℓ.eval R Vbar ∧
      IsAdmissibleFeedbackControl γ (vecEval f) (matEval g) ℓ.eval R ū ∧
      (∃ (a : Fin 10 → Fin 2 → ℝ) (w : Fin 10 → Euc 2) (b : Fin 10 → ℝ),
        sobolevVecNorm 1 (Metric.closedBall (0 : Euc 2) 1)
          (fun x q ↦ cosineNetVec 10 a w b x q - ū x q) ≤
          Real.sqrt (volume.real (Metric.closedBall (0 : Euc 2) 1)) *
            (1 + ⨆ i : ℕ, vecNorm (vecEmbed (by norm_num : (1 : ℝ) ≤ 2) (u i))) *
            (10 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∃ (c : Fin 10 → ℝ) (v : Fin 10 → Euc 2) (d_b : Fin 10 → ℝ),
        sobolevNorm 2 (Metric.closedBall (0 : Euc 2) 1)
          (fun x ↦ cosineNet 10 c v d_b x - Vbar x) ≤
          Real.sqrt (volume.real (Metric.closedBall (0 : Euc 2) 1)) *
            (1 + ⨆ i : ℕ, ‖BarronSpace.embedCLM (by norm_num : (2 : ℝ) ≤ 2 + 1) (V i)‖) *
            (10 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let g₀ : BarronSpace 2 2 := gaussianBarron 2 2
  have hg₀_pos : 0 < ‖g₀‖ := norm_gaussianBarron_pos 2 2
  have hg₀_ne : g₀ ≠ 0 := norm_pos_iff.mp hg₀_pos
  let f : Fin 2 → BarronSpace 2 2 := fun _ ↦ g₀
  let g : Fin 2 → Fin 2 → BarronSpace 2 2 := fun _ _ ↦ g₀
  let ℓ : BarronSpace 2 2 := g₀
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : AssumptionA f g ℓ := by
    rw [assumptionA_iff, matNorm_def]; simp only [g, Fin.sum_univ_two]; linarith
  obtain ⟨C, hC_pos, hthm1⟩ :=
    thm_main_uni_conv (by norm_num : (2 : ℝ) ≤ 2) f g ℓ Matrix.PosDef.one hA
  obtain ⟨u, V, ū, Vbar, ⟨M_u, M_V, hu_bdd, hV_bdd⟩, hVbar_cd, hC1, hC2, _, hhjb, hadm, _, _⟩ :=
    hthm1 C le_rfl
  obtain ⟨hnn_u, hnn_V⟩ := thm_main_nn_appx_of_tendsto (by norm_num : (2 : ℝ) ≤ 2)
    ⟨M_u, hu_bdd⟩ ⟨M_V, hV_bdd⟩ hC1 hC2 hVbar_cd
    (isCompact_closedBall (0 : Euc 2) 1) (by norm_num : 0 < 10)
  exact ⟨f, g, ℓ, R, C, C, u, V, ū, Vbar, fun h ↦ hg₀_ne (congrFun h 0),
    fun h ↦ hg₀_ne (congrFun (congrFun h 0) 0), hg₀_ne, Matrix.PosDef.one, hA,
    hC_pos, le_rfl, hVbar_cd, hC1, hC2, hhjb, hadm, hnn_u, hnn_V⟩

end Papers.arxiv_2503_18656

end
end
