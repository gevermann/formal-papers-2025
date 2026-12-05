module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.KernelPDE
public import PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Neural Operator Approximation of Backstepping Gain Kernels

Formalizes Theorem 1 (`\label{TheoDeepONet0}`, DeepONet universal approximation theorem recalled
from `PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation`), the backstepping kernel
operator `\mathcal{K} : C([0, 1]) \to C(\mathcal{T}, \mathbb{R}^2)` (`\eqref{eq:operatorK}`),
and Theorem 2 (`\label{th:NO}`, DeepONet uniform approximation of `\mathcal{K}` on any compact
family `\mathcal{U} \subseteq C([0, 1])`, together with its Arzelà–Ascoli bounded-Lipschitz
compactness corollary) for `arXiv:2505.07353v1` (`IFAC_TrafficFlow.tex`, Section 3).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set Topology Metric

/-! ## Theorem 1: Universal Approximation Theorem of DeepONet -/

/-- **Theorem 1** (`IFAC_TrafficFlow.tex`, lines 195–205):
Universal approximation theorem of DeepONet (Chen–Chen 1995; Deng et al. 2022).
Recalled directly from `DeepOperator.exists_deepONet_approx_compact`. -/
theorem theorem_1_deeponet_universal_approx
    {d_x d_y d_u d_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    (G : C(U, C(Y, EuclideanSpace ℝ (Fin d_v))))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
        (D : DeepOperator.DeepONet (m * d_u) d_y d_v p),
        (∀ j, sensors j ∈ X) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        ∀ (u : U) (y : Y),
          ‖G u y - D.eval σ
            (DeepOperator.sensorEncode sensors
              (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
                (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0))) y.1‖ < ε :=
  DeepOperator.exists_deepONet_approx_compact hX hX_ne hY hU G hσ hnotpoly hε

/-! ## Kernel Operator `\mathcal{K}` (`\eqref{eq:operatorK}`) and Theorem 2 -/

/-- Compact unit interval embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalEuc : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1}

theorem unitIntervalEuc_def :
    unitIntervalEuc = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by rfl

theorem isCompact_unitIntervalEuc : IsCompact unitIntervalEuc := by
  have heq : unitIntervalEuc =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
        ((fun t : ℝ ↦ fun _ : Fin 1 ↦ t) '' Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitIntervalEuc, mem_ofPred_eq, mem_image]
    constructor
    · intro hx
      refine ⟨fun _ ↦ x 0, ⟨x 0, hx, rfl⟩, ?_⟩
      ext i; fin_cases i; rfl
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ht
  rw [heq]
  exact ((isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)).image
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous)

theorem nonempty_unitIntervalEuc : unitIntervalEuc.Nonempty :=
  ⟨0, by simp [unitIntervalEuc]⟩

/-- Compact triangular domain `𝒯` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
def kernelTriangleEuc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0, p 1) ∈ kernelTriangle}

theorem kernelTriangleEuc_def :
    kernelTriangleEuc = {p : EuclideanSpace ℝ (Fin 2) | (p 0, p 1) ∈ kernelTriangle} := by rfl

theorem isCompact_kernelTriangleEuc : IsCompact kernelTriangleEuc := by
  let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
  have he_cont : Continuous e :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have heq : kernelTriangleEuc = e '' kernelTriangle := by
    ext q
    simp only [kernelTriangleEuc, mem_ofPred_eq, mem_image, e]
    constructor
    · intro hq
      refine ⟨(q 0, q 1), hq, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
  rw [heq]
  exact BacksteppingKernel.isCompact_backsteppingTriangle.image he_cont

/-- Scalar evaluation of a 1D Euclidean-valued function on `[0, 1]`. -/
def eucToScalarUnit (u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) (x : ℝ) : ℝ :=
  u ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ clampUnit x), by
    simpa [unitIntervalEuc] using clampUnit_mem x⟩ 0

theorem eucToScalarUnit_def (u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) (x : ℝ) :
    eucToScalarUnit u x =
      u ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ clampUnit x), by
        simpa [unitIntervalEuc] using clampUnit_mem x⟩ 0 := by rfl

theorem continuous_eucToScalarUnit (u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) :
    Continuous (eucToScalarUnit u) := by
  have hmap : Continuous (fun x : ℝ ↦
      (⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ clampUnit x), by
        simpa [unitIntervalEuc] using clampUnit_mem x⟩ : unitIntervalEuc)) := by
    refine Continuous.subtype_mk ?_ _
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_clampUnit)
  exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (u.continuous.comp hmap))

/-- Pair-valued backstepping kernel map `p ↦ (K^u(c)(p), K^v(c)(p))` as an element of
`C(kernelTriangleEuc, EuclideanSpace ℝ (Fin 2))` (`\eqref{eq:operatorK}`). -/
def kernelPairMap {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    (u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) :
    C(kernelTriangleEuc, EuclideanSpace ℝ (Fin 2)) where
  toFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![kernelKu lam mu r (eucToScalarUnit u) (p.1 0, p.1 1),
      kernelKv lam mu r (eucToScalarUnit u) (p.1 0, p.1 1)]
  continuous_toFun := by
    have hc : ContinuousOn (eucToScalarUnit u) (Icc (0 : ℝ) 1) :=
      (continuous_eucToScalarUnit u).continuousOn
    have hp_cont : Continuous (fun p : kernelTriangleEuc ↦ (p.1 0, p.1 1)) :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).prodMk
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
    have hKu : Continuous (fun p : kernelTriangleEuc ↦
        kernelKu lam mu r (eucToScalarUnit u) (p.1 0, p.1 1)) :=
      (continuousOn_kernelKu hlam hmu r hc).comp_continuous hp_cont (fun p ↦ p.2)
    have hKv : Continuous (fun p : kernelTriangleEuc ↦
        kernelKv lam mu r (eucToScalarUnit u) (p.1 0, p.1 1)) :=
      (continuousOn_kernelKv hlam hmu r hc).comp_continuous hp_cont (fun p ↦ p.2)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact hKu; exact hKv])

theorem kernelPairMap_apply {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    (u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) (p : kernelTriangleEuc) :
    kernelPairMap hlam hmu r u p = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![kernelKu lam mu r (eucToScalarUnit u) (p.1 0, p.1 1),
        kernelKv lam mu r (eucToScalarUnit u) (p.1 0, p.1 1)] := by rfl

/-- The kernel operator `\mathcal{K} : C([0, 1], \mathbb{R}) \to C(\mathcal{T}, \mathbb{R}^2)`
is continuous with respect to the compact-open (uniform) topology (`IFAC_TrafficFlow.tex`,
eq. (28) and proof of Theorem 2). -/
theorem continuous_kernelPairMap {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ) :
    Continuous (kernelPairMap hlam hmu r) := by
  have : CompactSpace unitIntervalEuc := isCompact_iff_compactSpace.mp isCompact_unitIntervalEuc
  have : CompactSpace kernelTriangleEuc :=
    isCompact_iff_compactSpace.mp isCompact_kernelTriangleEuc
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.exists_bound_of_continuousOn
    (continuous_eucToScalarUnit u₀).continuousOn)
  let cBar : ℝ := max B₀ 0 + 1
  let L : ℝ := kernelLipConst lam mu r cBar
  have hL : 0 < L := kernelLipConst_pos hlam hmu r cBar
  let δ : ℝ := min 1 (ε / (2 * (2 * L + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hdist : ∀ x : unitIntervalEuc, ‖u x - u₀ x‖ < δ := fun x ↦ by
    have hle := ContinuousMap.dist_apply_le_dist x (f := u) (g := u₀)
    rw [dist_eq_norm] at hle
    exact hle.trans_lt hu
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1, |eucToScalarUnit u x - eucToScalarUnit u₀ x| ≤ δ := by
    intro x _
    let ex : unitIntervalEuc :=
      ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ clampUnit x), by
        simpa [unitIntervalEuc] using clampUnit_mem x⟩
    have h1 : |eucToScalarUnit u x - eucToScalarUnit u₀ x| = ‖(u ex - u₀ ex) 0‖ := by
      simp [eucToScalarUnit, ex, Real.norm_eq_abs]
    rw [h1]
    exact ((PiLp.norm_apply_le (u ex - u₀ ex) 0).trans_lt (hdist ex)).le
  have hbd₀ : ∀ x ∈ Icc (0 : ℝ) 1, |eucToScalarUnit u₀ x| ≤ cBar := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hB₀ x hx).trans (by dsimp [cBar]; linarith [le_max_left B₀ 0])
  have hbd : ∀ x ∈ Icc (0 : ℝ) 1, |eucToScalarUnit u x| ≤ cBar := fun x hx ↦ by
    have h1 := hdiff x hx
    have h2 : δ ≤ 1 := min_le_left _ _
    have h3 : |eucToScalarUnit u₀ x| ≤ max B₀ 0 :=
      (Real.norm_eq_abs _ ▸ hB₀ x hx).trans (le_max_left B₀ 0)
    have h4 := abs_sub_abs_le_abs_sub (eucToScalarUnit u x) (eucToScalarUnit u₀ x)
    dsimp [cBar]; linarith
  have hpt : ∀ p : kernelTriangleEuc,
      dist (kernelPairMap hlam hmu r u p) (kernelPairMap hlam hmu r u₀ p) ≤ 2 * L * δ := by
    intro p
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hku := kernelKu_sub_le (r := r) hlam hmu (continuous_eucToScalarUnit u).continuousOn
      (continuous_eucToScalarUnit u₀).continuousOn hbd hbd₀ hdiff p.2
    have hkv := kernelKv_sub_le (r := r) hlam hmu (continuous_eucToScalarUnit u).continuousOn
      (continuous_eucToScalarUnit u₀).continuousOn hbd hbd₀ hdiff p.2
    have hsum :
        ∑ i : Fin 2, ‖(kernelPairMap hlam hmu r u p - kernelPairMap hlam hmu r u₀ p) i‖ ^ 2 ≤
        (2 * L * δ) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [PiLp.sub_apply, kernelPairMap_apply, Real.norm_eq_abs]
      change |kernelKu lam mu r (eucToScalarUnit u) (p.1 0, p.1 1) -
          kernelKu lam mu r (eucToScalarUnit u₀) (p.1 0, p.1 1)| ^ 2 +
        |kernelKv lam mu r (eucToScalarUnit u) (p.1 0, p.1 1) -
          kernelKv lam mu r (eucToScalarUnit u₀) (p.1 0, p.1 1)| ^ 2 ≤ (2 * L * δ) ^ 2
      have h1 : |kernelKu lam mu r (eucToScalarUnit u) (p.1 0, p.1 1) -
          kernelKu lam mu r (eucToScalarUnit u₀) (p.1 0, p.1 1)| ^ 2 ≤ (L * δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hku 2
      have h2 : |kernelKv lam mu r (eucToScalarUnit u) (p.1 0, p.1 1) -
          kernelKv lam mu r (eucToScalarUnit u₀) (p.1 0, p.1 1)| ^ 2 ≤ (L * δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hkv 2
      nlinarith [sq_nonneg (L * δ)]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hdist_le : dist (kernelPairMap hlam hmu r u) (kernelPairMap hlam hmu r u₀) ≤ 2 * L * δ := by
    rw [ContinuousMap.dist_le (by positivity)]
    exact hpt
  have hlt : 2 * L * δ < ε := by
    have hδ_le : δ ≤ ε / (2 * (2 * L + 1)) := min_le_right _ _
    have hpos : 0 < 2 * L + 1 := by positivity
    calc 2 * L * δ ≤ 2 * L * (ε / (2 * (2 * L + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ ≤ (2 * L + 1) * (ε / (2 * (2 * L + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := half_lt_self hε
  exact hdist_le.trans_lt hlt

/-- Continuous backstepping kernel operator
`\mathcal{K} : \mathcal{U} \to C(\mathcal{T}, \mathbb{R}^2)` restricted to a subset `\mathcal{U}`
(`IFAC_TrafficFlow.tex`, eq. (28)). -/
def kernelOperator {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    (U : Set C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) :
    C(U, C(kernelTriangleEuc, EuclideanSpace ℝ (Fin 2))) :=
  ⟨fun u ↦ kernelPairMap hlam hmu r u.1,
    (continuous_kernelPairMap hlam hmu r).comp continuous_subtype_val⟩

theorem kernelOperator_apply {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    (U : Set C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))) (u : U) :
    kernelOperator hlam hmu r U u = kernelPairMap hlam hmu r u.1 := by rfl

/-- **Theorem 2** (`IFAC_TrafficFlow.tex`, lines 211–218):
For any `λ, μ > 0`, `r ∈ ℝ`, compact family `\mathcal{U} \subseteq C([0, 1], \mathbb{R})`,
continuous non-polynomial activation `σ`, and accuracy `ε > 0`, there exists a DeepONet
uniformly approximating the backstepping kernel operator `\mathcal{K}` within `ε` on
`\mathcal{U} \times \mathcal{T}` (in both Euclidean pair norm and componentwise `K^u, K^v`). -/
theorem theorem_2_kernel_deeponet_approx
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {U : Set C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1))} (hU : IsCompact U)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m p : ℕ) (sensors : Fin m → EuclideanSpace ℝ (Fin 1))
      (D : DeepOperator.DeepONet (m * 1) 2 2 p),
      (∀ j, sensors j ∈ unitIntervalEuc) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ (u : U) (q : kernelTriangleEuc),
        let enc := DeepOperator.sensorEncode sensors
          (fun x ↦ @dite _ (x ∈ unitIntervalEuc) (Classical.propDecidable _)
            (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0))
        ‖kernelPairMap hlam hmu r u.1 q - D.eval σ enc q.1‖ < ε ∧
        |kernelKu lam mu r (eucToScalarUnit u.1) (q.1 0, q.1 1) - D.eval σ enc q.1 0| < ε ∧
        |kernelKv lam mu r (eucToScalarUnit u.1) (q.1 0, q.1 1) - D.eval σ enc q.1 1| < ε := by
  obtain ⟨mStar, pStar, happrox⟩ :=
    theorem_1_deeponet_universal_approx isCompact_unitIntervalEuc nonempty_unitIntervalEuc
      isCompact_kernelTriangleEuc hU (kernelOperator hlam hmu r U) hσ hnotpoly hε
  obtain ⟨sensors, D, hsens, hb, ht, hbound⟩ := happrox mStar pStar le_rfl le_rfl
  refine ⟨mStar, pStar, sensors, D, hsens, hb, ht, fun u q ↦ ?_⟩
  have hnorm := hbound u q
  rw [kernelOperator_apply] at hnorm
  refine ⟨hnorm, ?_, ?_⟩
  · have h0 :=
      (PiLp.norm_apply_le (kernelPairMap hlam hmu r u.1 q - D.eval σ _ q.1) 0).trans_lt hnorm
    simpa [kernelPairMap_apply, Real.norm_eq_abs] using h0
  · have h1 :=
      (PiLp.norm_apply_le (kernelPairMap hlam hmu r u.1 q - D.eval σ _ q.1) 1).trans_lt hnorm
    simpa [kernelPairMap_apply, Real.norm_eq_abs] using h1

/-- Arzelà–Ascoli compactness of the bounded Lipschitz parameter ball
`{u ∈ C([0, 1], ℝ) | ‖u‖_∞ ≤ c̄ ∧ LipschitzWith L u}` (`IFAC_TrafficFlow.tex`, line 234). -/
theorem isCompact_bounded_lipschitz_unitInterval (cBar : ℝ) (L : NNReal) :
    IsCompact {u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1)) |
      (∀ x, ‖u x‖ ≤ cBar) ∧ LipschitzWith L u} := by
  have : CompactSpace unitIntervalEuc := isCompact_iff_compactSpace.mp isCompact_unitIntervalEuc
  let S : Set (BoundedContinuousFunction unitIntervalEuc (EuclideanSpace ℝ (Fin 1))) :=
    {f | (∀ x, ‖f x‖ ≤ cBar) ∧ LipschitzWith L f}
  have heval_cont : ∀ x : unitIntervalEuc,
      Continuous (fun f : BoundedContinuousFunction unitIntervalEuc
        (EuclideanSpace ℝ (Fin 1)) ↦ f x) := fun x ↦
    Metric.continuous_iff.mpr fun f ε hε ↦
      ⟨ε, hε, fun g hg ↦ (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hg⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {f : BoundedContinuousFunction unitIntervalEuc
        (EuclideanSpace ℝ (Fin 1)) | ∀ x, ‖f x‖ ≤ cBar} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_le (heval_cont x).norm continuous_const
    have h2 : IsClosed {f : BoundedContinuousFunction unitIntervalEuc
        (EuclideanSpace ℝ (Fin 1)) | LipschitzWith L f} := by
      simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((heval_cont x).dist (heval_cont y)) continuous_const
    exact h1.inter h2
  have hS_ueq : UniformEquicontinuous (fun (f : S) (x : unitIntervalEuc) ↦ f.1 x) :=
    Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦
      ⟨ε / ((L : ℝ) + 1), by positivity, fun x y hxy f ↦ by
        have hlip := (lipschitzWith_iff_dist_le_mul.mp f.2.2) x y
        calc dist (f.1 x) (f.1 y) ≤ (L : ℝ) * dist x y := hlip
          _ ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left hxy.le L.coe_nonneg
          _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := by gcongr; linarith
          _ = ε := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]⟩
  have hS_comp : IsCompact S :=
    BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) cBar)
      (isCompact_closedBall _ _) S hS_closed
      (fun f x hf ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hf.1 x)
      hS_ueq.equicontinuous
  let toCM : BoundedContinuousFunction unitIntervalEuc (EuclideanSpace ℝ (Fin 1)) →
      C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1)) := fun f ↦ f.toContinuousMap
  have htoCM_cont : Continuous toCM :=
    Metric.continuous_iff.mpr fun f ε hε ↦
      ⟨ε, hε, fun g hg ↦
        ((ContinuousMap.dist_le dist_nonneg).mpr fun x ↦
          BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hg⟩
  have himg : {u : C(unitIntervalEuc, EuclideanSpace ℝ (Fin 1)) |
      (∀ x, ‖u x‖ ≤ cBar) ∧ LipschitzWith L u} = toCM '' S := by
    ext u
    simp only [mem_ofPred_eq, mem_image, S, toCM]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨BoundedContinuousFunction.mkOfCompact u, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
  rw [himg]
  exact hS_comp.image htoCM_cont

end

end

end Papers.arxiv_2505_07353
