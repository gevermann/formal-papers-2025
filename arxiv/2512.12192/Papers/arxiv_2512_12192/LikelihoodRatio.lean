module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12192.FiltrationDisintegration
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Exact Likelihood Ratio, Radon–Nikodym Derivative, and Localizing Rate Matrix

Formalizes the exact $T$-step Radon–Nikodym derivative and localizing likelihood-ratio quantities
of van den Akker, Werker, and Zhou (`arXiv:2512.12192`, Section 3.1):

* `pathLikelihoodRatio`, `banditPathMeasure_eq_withDensity`, `rnDeriv_banditPathMeasure_ae`:
  exact Radon–Nikodym derivative (Section 3.1 display, lines 445–457)
  $\mathrm{d}\mathrm{P}^{(T)}_\vartheta / \mathrm{d}\mathrm{P}^{(T)}_\theta = \prod_{t}
  f_{A_t}(Y_t \mid \vartheta) / f_{A_t}(Y_t \mid \theta)$ under Assumption 2(a).
* `rateScale`, `armRate`, `coordRate`, `rateMatrix`, `invRateVec`, `armLogLikRatio`,
  `armCentralSeq`, `armQuadVar`, `log_rnDeriv_banditPathMeasure_eq_sum_armLogLikRatio`:
  the localizing diagonal rate matrix $\mathbf{R}_T$ (Eq. (1), line 431), arm log-likelihood
  ratios $\Lambda^{(T)}_{\theta, k}(u)$ (lines 460–470), central sequences
  $\boldsymbol{\Delta}_{k,T}$, and predictable quadratic variations
  $\boldsymbol{\mathcal{Q}}_{k,T}$.

## Main declarations

* `Papers.«arxiv-2512.12192».pathLikelihoodRatio`,
  `Papers.«arxiv-2512.12192».banditPathMeasure_eq_withDensity`,
  `Papers.«arxiv-2512.12192».banditPathMeasure_absolutelyContinuous`,
  `Papers.«arxiv-2512.12192».rnDeriv_banditPathMeasure_ae`
* `Papers.«arxiv-2512.12192».rateScale`, `Papers.«arxiv-2512.12192».armRate`,
  `Papers.«arxiv-2512.12192».coordRate`, `Papers.«arxiv-2512.12192».rateMatrix`,
  `Papers.«arxiv-2512.12192».invRateVec`, `Papers.«arxiv-2512.12192».armLogLikRatio`,
  `Papers.«arxiv-2512.12192».armCentralSeq`, `Papers.«arxiv-2512.12192».armQuadVar`,
  `Papers.«arxiv-2512.12192».log_rnDeriv_banditPathMeasure_eq_sum_armLogLikRatio`

## Source correspondence

Corresponds to `banditlimit_LAN.tex` (Section 3.1, lines 413–487):
* Equation (1) (line 431): `coordRate`, `rateMatrix`, `invRateVec`.
* Log-likelihood ratio product display (lines 445–457): `pathLikelihoodRatio`,
  `banditPathMeasure_eq_withDensity`, `rnDeriv_banditPathMeasure_ae`.
* Arm log-likelihood decomposition displays (lines 460–470): `armRate`, `armLogLikRatio`,
  `log_rnDeriv_banditPathMeasure_eq_sum_armLogLikRatio`.
* Proposition 1 definitions (lines 484–485): `armCentralSeq`, `armQuadVar`.
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Exact Likelihood Ratio and Radon–Nikodym Derivative (Display (2)) -/

section LikelihoodRatioProduct

/-- The $T$-step likelihood ratio product (Display (2)):
$$\prod_{t : \mathrm{Fin}\,T} \frac{f_{A_t}(Y_t \mid \vartheta)}{f_{A_t}(Y_t \mid \theta)}.$$ -/
@[expose] noncomputable def pathLikelihoodRatio {K p : ℕ} (M : ArmParamModel K p)
    (θ ϑ : EuclideanSpace ℝ (Fin p)) (T : ℕ) (ω : Fin T → Fin K × ℝ) : ℝ :=
  ∏ t : Fin T, M.f (pathArm t ω) ϑ (pathReward t ω) / M.f (pathArm t ω) θ (pathReward t ω)

private lemma measurable_armDensityPair {K p : ℕ} (M : ArmParamModel K p)
    {φ : EuclideanSpace ℝ (Fin p)} (hφ : φ ∈ M.Θ) :
    Measurable (fun z : Fin K × ℝ ↦ M.f z.1 φ z.2) := by
  have hsum : (fun z : Fin K × ℝ ↦ M.f z.1 φ z.2) =
      fun z ↦ ∑ k : Fin K, if z.1 = k then M.f k φ z.2 else 0 := by
    ext z; simp
  rw [hsum]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact Measurable.ite
    ((MeasurableSet.singleton k).preimage measurable_fst)
    ((M.measurable_f k φ hφ).comp measurable_snd) measurable_const

theorem measurable_pathLikelihoodRatio {K p : ℕ} (M : ArmParamModel K p)
    {θ ϑ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    Measurable (pathLikelihoodRatio M θ ϑ T) := by
  refine Finset.measurable_prod _ fun t _ ↦ ?_
  exact ((measurable_armDensityPair M hϑ).comp (measurable_pi_apply t)).div
    ((measurable_armDensityPair M hθ).comp (measurable_pi_apply t))

theorem pos_pathLikelihoodRatio {K p : ℕ} (M : ArmParamModel K p)
    {θ ϑ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hϑ : ϑ ∈ M.Θ) (T : ℕ)
    (ω : Fin T → Fin K × ℝ) :
    0 < pathLikelihoodRatio M θ ϑ T ω :=
  Finset.prod_pos fun t _ ↦
    div_pos (M.pos_f (pathArm t ω) ϑ hϑ _) (M.pos_f (pathArm t ω) θ hθ _)

private noncomputable def policyActionKernel {K : ℕ} (π : BanditPolicy K) :
    (T : ℕ) → Kernel (Fin T → Fin K × ℝ) (Fin K)
  | 0 => Kernel.const _ π.initDist
  | m + 1 => (π.stepKernel m).comap
      (fun x : Fin (m + 1) → Fin K × ℝ ↦
        fun i : Finset.Iic m ↦ x ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private instance isMarkovKernel_policyActionKernel {K : ℕ} (π : BanditPolicy K) (T : ℕ) :
    IsMarkovKernel (policyActionKernel π T) := by
  cases T with
  | zero => dsimp [policyActionKernel]; infer_instance
  | succ m => dsimp [policyActionKernel]; infer_instance

private lemma map_prefix_action_banditInfiniteMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    (banditInfiniteMeasure M π hϑ).map
        (fun ω : ℕ → Fin K × ℝ ↦ (fun t : Fin T ↦ ω t.1, (ω T).1)) =
      (banditPathMeasure M π hϑ T) ⊗ₘ (policyActionKernel π T) := by
  have : IsProbabilityMeasure (banditInitMeasure M π ϑ) :=
    isProbabilityMeasure_banditInitMeasure M π hϑ
  have : ∀ n, IsMarkovKernel (banditStepKernel M π ϑ n) :=
    fun n ↦ isMarkovKernel_banditStepKernel M π hϑ n
  have : IsProbabilityMeasure (banditPathMeasure M π hϑ T) :=
    isProbabilityMeasure_banditPathMeasure M π hϑ T
  have : IsMarkovKernel (policyActionKernel π T) :=
    isMarkovKernel_policyActionKernel π T
  cases T with
  | zero =>
    have : IsProbabilityMeasure (banditPathMeasure M π hϑ 0) :=
      isProbabilityMeasure_banditPathMeasure M π hϑ 0
    ext S hS
    rw [Measure.map_apply (by fun_prop) hS, Measure.compProd_apply hS]
    have hmap0 : (banditInfiniteMeasure M π hϑ).map (fun ω : ℕ → Fin K × ℝ ↦ (ω 0).1) =
        π.initDist := by
      have hcomp : (fun ω : ℕ → Fin K × ℝ ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
        map_zero_banditInfiniteMeasure, banditInitMeasure_def]
      rw [Measure.map_bind (armStepKernel M ϑ).measurable.aemeasurable
        measurable_fst.aemeasurable]
      simp_rw [armStepKernel_def]
      have hdet : (fun k : Fin K ↦
          ((armMeasure M k ϑ).map fun y ↦ (k, y)).map Prod.fst) = Measure.dirac := by
        ext k s _
        rw [Measure.map_map measurable_fst measurable_prodMk_left]
        have : IsProbabilityMeasure (armMeasure M k ϑ) := isProbabilityMeasure_armMeasure M k hϑ
        change (Measure.map (fun _ : ℝ ↦ k) (armMeasure M k ϑ)) s = Measure.dirac k s
        rw [Measure.map_const, measure_univ, one_smul]
      rw [hdet]
      exact Measure.bind_dirac
    let x₀ : Fin 0 → Fin K × ℝ := fun i ↦ Fin.elim0 i
    have huniq : ∀ x : Fin 0 → Fin K × ℝ, x = x₀ := fun x ↦ Subsingleton.elim x x₀
    have hpre : (fun ω : ℕ → Fin K × ℝ ↦ (fun t : Fin 0 ↦ ω t.1, (ω 0).1)) ⁻¹' S =
        (fun ω : ℕ → Fin K × ℝ ↦ (ω 0).1) ⁻¹' (Prod.mk x₀ ⁻¹' S) := by
      ext ω; simp [huniq (fun t : Fin 0 ↦ ω t.1)]
    have hmeas0 : Measurable (fun ω : ℕ → Fin K × ℝ ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply (0 : ℕ))
    rw [hpre, ← Measure.map_apply hmeas0 (hS.preimage measurable_prodMk_left), hmap0]
    have hconst_int : ∫⁻ x : Fin 0 → Fin K × ℝ,
        policyActionKernel π 0 x (Prod.mk x ⁻¹' S) ∂(banditPathMeasure M π hϑ 0) =
        policyActionKernel π 0 x₀ (Prod.mk x₀ ⁻¹' S) := by
      have hpt : (fun x : Fin 0 → Fin K × ℝ ↦
          policyActionKernel π 0 x (Prod.mk x ⁻¹' S)) =
          fun _ ↦ policyActionKernel π 0 x₀ (Prod.mk x₀ ⁻¹' S) := by
        ext x; rw [huniq x]
      rw [hpt, lintegral_const, measure_univ, mul_one]
    rw [hconst_int]
    rfl
  | succ m =>
    let lift : (Π _ : Finset.Iic m, Fin K × ℝ) × (Fin K × ℝ) →
        (Fin (m + 1) → Fin K × ℝ) × Fin K :=
      fun q ↦ (fun i : Fin (m + 1) ↦ q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩,
        q.2.1)
    have hlift : Measurable lift :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)
    have hcomp : (fun ω : ℕ → Fin K × ℝ ↦ (fun t : Fin (m + 1) ↦ ω t.1, (ω (m + 1)).1)) =
        lift ∘ fun ω ↦ (frestrictLe m ω, ω (m + 1)) := rfl
    rw [hcomp, ← Measure.map_map hlift ((measurable_frestrictLe m).prodMk
        (measurable_pi_apply (m + 1))), banditInfiniteMeasure_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    ext S hS
    rw [Measure.map_apply hlift hS, Measure.compProd_apply hS,
      Measure.compProd_apply (hlift hS)]
    let restr : (Fin (m + 1) → Fin K × ℝ) → (Π _ : Finset.Iic m, Fin K × ℝ) :=
      fun x i ↦ x ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
    have hrestr : Measurable restr := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hmap_restr : (banditPathMeasure M π hϑ (m + 1)).map restr =
        (Kernel.trajMeasure (X := fun _ : ℕ ↦ Fin K × ℝ)
          (banditInitMeasure M π ϑ) (banditStepKernel M π ϑ)).map (frestrictLe m) := by
      rw [banditPathMeasure_def, banditInfiniteMeasure_def,
        Measure.map_map hrestr (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)]
      rfl
    rw [← hmap_restr,
      MeasureTheory.lintegral_map
        (Kernel.measurable_kernel_prodMk_left (κ := banditStepKernel M π ϑ m) (hlift hS))
        hrestr]
    refine lintegral_congr fun x ↦ ?_
    rw [banditStepKernel_def]
    dsimp only [policyActionKernel, Kernel.comap_apply, restr, Kernel.comp_apply, Kernel.coe_mk]
    rw [Measure.bind_apply (hlift hS |>.preimage measurable_prodMk_left)
      (armStepKernel M ϑ).measurable.aemeasurable,
      ← lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
    refine lintegral_congr fun k ↦ ?_
    rw [armStepKernel_def]
    classical
    have : IsProbabilityMeasure (armMeasure M k ϑ) := isProbabilityMeasure_armMeasure M k hϑ
    rw [Measure.map_apply measurable_prodMk_left (hlift hS |>.preimage measurable_prodMk_left)]
    have hpre_univ : (fun y ↦ (k, y)) ⁻¹' (Prod.mk (fun i : Finset.Iic m ↦
        x ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩) ⁻¹' (lift ⁻¹' S)) =
        if (x, k) ∈ S then Set.univ else ∅ := by
      ext y; by_cases hk : (x, k) ∈ S <;> simp [lift, hk]
    rw [hpre_univ]
    by_cases hk : (x, k) ∈ S <;> simp [hk]

private lemma banditPathMeasure_succ_map_split {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    (banditPathMeasure M π hϑ (T + 1)).map
        (fun ω : Fin (T + 1) → Fin K × ℝ ↦ (Fin.init ω, ω (Fin.last T))) =
      (banditInfiniteMeasure M π hϑ).map
        (fun ω : ℕ → Fin K × ℝ ↦ (fun t : Fin T ↦ ω t.1, ω T)) := by
  have hproj1 : Measurable (fun (ω : ℕ → Fin K × ℝ) (t : Fin (T + 1)) ↦ ω t.1) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  have hsplit : Measurable (fun ω : Fin (T + 1) → Fin K × ℝ ↦
      (Fin.init ω, ω (Fin.last T))) :=
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.castSucc).prodMk
      (measurable_pi_apply (Fin.last T))
  rw [banditPathMeasure_def, Measure.map_map hsplit hproj1]
  rfl

/-- **Exact density identity (Display (2))**: under Assumption 2(a) (the policy $\pi$ does not
depend on the parameter), for any $\theta, \vartheta \in M.\Theta$ and $T \in \mathbb{N}$,
$$\mathrm{P}^{(T)}_\vartheta = \mathrm{P}^{(T)}_\theta \cdot
\prod_{t : \mathrm{Fin}\,T} \frac{f_{A_t}(Y_t \mid \vartheta)}{f_{A_t}(Y_t \mid \theta)}.$$ -/
theorem banditPathMeasure_eq_withDensity {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    {θ ϑ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    banditPathMeasure M π hϑ T =
      (banditPathMeasure M π hθ T).withDensity
        (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T ω)) := by
  induction T with
  | zero =>
    have : IsProbabilityMeasure (banditPathMeasure M π hϑ 0) :=
      isProbabilityMeasure_banditPathMeasure M π hϑ 0
    have : IsProbabilityMeasure (banditPathMeasure M π hθ 0) :=
      isProbabilityMeasure_banditPathMeasure M π hθ 0
    ext s hs
    have hdens : (fun ω : Fin 0 → Fin K × ℝ ↦
        ENNReal.ofReal (pathLikelihoodRatio M θ ϑ 0 ω)) = fun _ ↦ 1 := by
      ext ω; simp [pathLikelihoodRatio]
    rw [hdens, withDensity_apply _ hs, setLIntegral_one]
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨ω₀, hω₀⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun ω ↦ Subsingleton.elim ω ω₀ ▸ hω₀
      simp [huniv]
  | succ T ih =>
    have : IsProbabilityMeasure (banditPathMeasure M π hϑ T) :=
      isProbabilityMeasure_banditPathMeasure M π hϑ T
    have : IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
      isProbabilityMeasure_banditPathMeasure M π hθ T
    let split : (Fin (T + 1) → Fin K × ℝ) → (Fin T → Fin K × ℝ) × (Fin K × ℝ) :=
      fun ω ↦ (Fin.init ω, ω (Fin.last T))
    let snoc : (Fin T → Fin K × ℝ) × (Fin K × ℝ) → (Fin (T + 1) → Fin K × ℝ) :=
      fun q ↦ Fin.snoc q.1 q.2
    have hsplit : Measurable split :=
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.castSucc).prodMk
        (measurable_pi_apply (Fin.last T))
    have hsnoc : Measurable snoc := by
      rw [measurable_pi_iff]
      intro i
      by_cases hi : i = Fin.last T
      · subst hi
        simp only [snoc, Fin.snoc_last]
        exact measurable_snd
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        simp only [snoc, Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_fst
    have hsnoc_split : snoc ∘ split = id := by
      funext ω; exact Fin.snoc_init_self ω
    suffices hmap : (banditPathMeasure M π hϑ (T + 1)).map split =
        ((banditPathMeasure M π hθ (T + 1)).withDensity
          (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ (T + 1) ω))).map split by
      calc banditPathMeasure M π hϑ (T + 1)
          = (banditPathMeasure M π hϑ (T + 1)).map (snoc ∘ split) := by
            rw [hsnoc_split, Measure.map_id]
        _ = ((banditPathMeasure M π hϑ (T + 1)).map split).map snoc :=
            (Measure.map_map hsnoc hsplit).symm
        _ = (((banditPathMeasure M π hθ (T + 1)).withDensity
              (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ (T + 1) ω))).map split).map
              snoc := by
            rw [hmap]
        _ = ((banditPathMeasure M π hθ (T + 1)).withDensity
              (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ (T + 1) ω))).map (snoc ∘ split) :=
            Measure.map_map hsnoc hsplit
        _ = (banditPathMeasure M π hθ (T + 1)).withDensity
              (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ (T + 1) ω)) := by
            rw [hsnoc_split, Measure.map_id]
    ext S hS
    rw [Measure.map_apply hsplit hS, Measure.map_apply hsplit hS,
      withDensity_apply _ (hsplit hS)]
    let ind : (Fin T → Fin K × ℝ) × (Fin K × ℝ) → ℝ≥0∞ := S.indicator 1
    have hind : Measurable ind := (measurable_indicator_const_iff 1).mpr hS
    rw [← lintegral_indicator (hsplit hS), ← lintegral_indicator_one (hsplit hS)]
    have hlhs_eq : ∫⁻ ω, (split ⁻¹' S).indicator 1 ω ∂(banditPathMeasure M π hϑ (T + 1)) =
        ∫⁻ q, ind q ∂((banditPathMeasure M π hϑ (T + 1)).map split) :=
      (MeasureTheory.lintegral_map hind hsplit).symm
    have hm_rhs : Measurable (fun q : (Fin T → Fin K × ℝ) × (Fin K × ℝ) ↦
        ind q * ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T q.1 *
          (M.f q.2.1 ϑ q.2.2 / M.f q.2.1 θ q.2.2))) :=
      hind.mul (((measurable_pathLikelihoodRatio M hθ hϑ T).comp measurable_fst).mul
        (((measurable_armDensityPair M hϑ).div (measurable_armDensityPair M hθ)).comp
          measurable_snd)).ennreal_ofReal
    have hrhs_eq : ∫⁻ ω, (split ⁻¹' S).indicator
        (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ (T + 1) ω)) ω
        ∂(banditPathMeasure M π hθ (T + 1)) =
        ∫⁻ q, ind q *
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T q.1 *
            (M.f q.2.1 ϑ q.2.2 / M.f q.2.1 θ q.2.2))
          ∂((banditPathMeasure M π hθ (T + 1)).map split) := by
      rw [MeasureTheory.lintegral_map hm_rhs hsplit]
      congr 1; ext ω
      by_cases hω : split ω ∈ S
      · rw [Set.indicator_of_mem (show ω ∈ split ⁻¹' S from hω)]
        simp only [ind, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
        congr 1
        exact Fin.prod_univ_castSucc
          (fun t : Fin (T + 1) ↦ M.f (ω t).1 ϑ (ω t).2 / M.f (ω t).1 θ (ω t).2)
      · rw [Set.indicator_of_notMem (show ω ∉ split ⁻¹' S from hω)]
        simp [ind, hω]
    rw [hlhs_eq, hrhs_eq,
      banditPathMeasure_succ_map_split M π hϑ T,
      banditPathMeasure_succ_map_split M π hθ T]
    have hproj_inf : Measurable (fun ω : ℕ → Fin K × ℝ ↦ (fun t : Fin T ↦ ω t.1, ω T)) :=
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1).prodMk (measurable_pi_apply T)
    rw [MeasureTheory.lintegral_map hind hproj_inf,
      MeasureTheory.lintegral_map hm_rhs hproj_inf]
    let hL : ((Fin T → Fin K × ℝ) × Fin K) × ℝ → ℝ≥0∞ :=
      fun r ↦ ind (r.1.1, (r.1.2, r.2))
    let hR : ((Fin T → Fin K × ℝ) × Fin K) × ℝ → ℝ≥0∞ :=
      fun r ↦ ind (r.1.1, (r.1.2, r.2)) *
        ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T r.1.1 *
          (M.f r.1.2 ϑ r.2 / M.f r.1.2 θ r.2))
    have hhL : Measurable hL :=
      hind.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hhR : Measurable hR :=
      hm_rhs.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    rw [show (fun ω : ℕ → Fin K × ℝ ↦ ind (fun t : Fin T ↦ ω t.1, ω T)) =
          fun ω ↦ hL ((fun i : Fin T ↦ ω i.1, (ω T).1), (ω T).2) from rfl,
      show (fun ω : ℕ → Fin K × ℝ ↦ ind (fun t : Fin T ↦ ω t.1, ω T) *
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T (fun t : Fin T ↦ ω t.1) *
            (M.f (ω T).1 ϑ (ω T).2 / M.f (ω T).1 θ (ω T).2))) =
          fun ω ↦ hR ((fun i : Fin T ↦ ω i.1, (ω T).1), (ω T).2) from rfl,
      lintegral_banditInfiniteMeasure_preObs M π hϑ T hhL,
      lintegral_banditInfiniteMeasure_preObs M π hθ T hhR]
    have hinner_eq (ω : ℕ → Fin K × ℝ) :
        ∫⁻ y, hR ((fun i : Fin T ↦ ω i.1, (ω T).1), y) ∂(armMeasure M (ω T).1 θ) =
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T (fun i : Fin T ↦ ω i.1)) *
            ∫⁻ y, hL ((fun i : Fin T ↦ ω i.1, (ω T).1), y) ∂(armMeasure M (ω T).1 ϑ) := by
      dsimp only [hR, hL]
      have hlr_nn : 0 ≤ pathLikelihoodRatio M θ ϑ T (fun i : Fin T ↦ ω i.1) :=
        (pos_pathLikelihoodRatio M hθ hϑ T _).le
      have hpt (y : ℝ) :
          ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
            ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T (fun i : Fin T ↦ ω i.1) *
              (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)) =
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T (fun i : Fin T ↦ ω i.1)) *
            (ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
              ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)) := by
        rw [ENNReal.ofReal_mul hlr_nn]
        ring
      simp_rw [hpt]
      have hm_y : Measurable (fun y : ℝ ↦
          ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
            ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)) :=
        (hind.comp (measurable_const.prodMk measurable_prodMk_left)).mul
          ((M.measurable_f _ ϑ hϑ).div (M.measurable_f _ θ hθ)).ennreal_ofReal
      rw [lintegral_const_mul _ hm_y]
      congr 1
      let f₀ : ℝ → ℝ≥0 := fun y ↦ ⟨M.f (ω T).1 ϑ y, (M.pos_f _ ϑ hϑ y).le⟩
      let g₀ : ℝ → ℝ≥0 := fun y ↦ ⟨M.f (ω T).1 θ y, (M.pos_f _ θ hθ y).le⟩
      have hf₀ : Measurable f₀ := (M.measurable_f _ ϑ hϑ).subtype_mk
      have hg₀ : Measurable g₀ := (M.measurable_f _ θ hθ).subtype_mk
      have hdens_ϑ : (fun y ↦ ENNReal.ofReal (M.f (ω T).1 ϑ y)) = fun y ↦ (f₀ y : ℝ≥0∞) := by
        ext y; exact ENNReal.ofReal_eq_coe_nnreal (M.pos_f _ ϑ hϑ y).le
      have hdens_θ : (fun y ↦ ENNReal.ofReal (M.f (ω T).1 θ y)) = fun y ↦ (g₀ y : ℝ≥0∞) := by
        ext y; exact ENNReal.ofReal_eq_coe_nnreal (M.pos_f _ θ hθ y).le
      have hpos_θ (y : ℝ) : 0 < M.f (ω T).1 θ y := M.pos_f _ θ hθ y
      have hprod_eq (y : ℝ) :
          (g₀ y : ℝ≥0∞) * (ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
            ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)) =
          (f₀ y : ℝ≥0∞) * ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) := by
        have h1 : (g₀ y : ℝ≥0∞) * ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y) =
            (f₀ y : ℝ≥0∞) := by
          rw [← congrFun hdens_θ y, ← congrFun hdens_ϑ y,
            ← ENNReal.ofReal_mul (hpos_θ y).le, mul_div_cancel₀ _ (hpos_θ y).ne']
        calc (g₀ y : ℝ≥0∞) * (ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
                ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y))
            = ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
                ((g₀ y : ℝ≥0∞) * ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)) := by ring
          _ = ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) * (f₀ y : ℝ≥0∞) := by rw [h1]
          _ = (f₀ y : ℝ≥0∞) * ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) := mul_comm _ _
      calc ∫⁻ y, ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
              ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y) ∂(armMeasure M (ω T).1 θ)
          = ∫⁻ y, ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
              ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)
              ∂(M.ν.withDensity (fun y ↦ (g₀ y : ℝ≥0∞))) := by
            rw [armMeasure_def, hdens_θ]
        _ = ∫⁻ y, (g₀ y : ℝ≥0∞) * (ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) *
              ENNReal.ofReal (M.f (ω T).1 ϑ y / M.f (ω T).1 θ y)) ∂M.ν :=
            lintegral_withDensity_eq_lintegral_mul _ (measurable_coe_nnreal_ennreal.comp hg₀) hm_y
        _ = ∫⁻ y, (f₀ y : ℝ≥0∞) * ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) ∂M.ν :=
            lintegral_congr hprod_eq
        _ = ∫⁻ y, ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y))
              ∂(M.ν.withDensity (fun y ↦ (f₀ y : ℝ≥0∞))) :=
            (lintegral_withDensity_eq_lintegral_mul _ (measurable_coe_nnreal_ennreal.comp hf₀)
              (hind.comp (measurable_const.prodMk measurable_prodMk_left))).symm
        _ = ∫⁻ y, ind (fun i : Fin T ↦ ω i.1, ((ω T).1, y)) ∂(armMeasure M (ω T).1 ϑ) := by
            rw [armMeasure_def, hdens_ϑ]
    simp_rw [hinner_eq]
    let κArm : Kernel ((Fin T → Fin K × ℝ) × Fin K) ℝ :=
      ⟨fun p ↦ armMeasure M p.2 ϑ,
        (Measurable.of_discrete (f := fun k : Fin K ↦ armMeasure M k ϑ)).comp measurable_snd⟩
    have : IsMarkovKernel κArm := ⟨fun p ↦ isProbabilityMeasure_armMeasure M p.2 hϑ⟩
    let ψ₂ : (Fin T → Fin K × ℝ) × Fin K → ℝ≥0∞ := fun p ↦
      ∫⁻ y, ind (p.1, (p.2, y)) ∂(κArm p)
    have hψ₂ : Measurable ψ₂ :=
      Measurable.lintegral_kernel_prod_right
        (f := fun (p : (Fin T → Fin K × ℝ) × Fin K) (y : ℝ) ↦ ind (p.1, (p.2, y)))
        (hind.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    have hproj_T : Measurable (fun (ω : ℕ → Fin K × ℝ) (t : Fin T) ↦ ω t.1) :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
    have hproj_Tk : Measurable (fun ω : ℕ → Fin K × ℝ ↦ (fun t : Fin T ↦ ω t.1, (ω T).1)) :=
      hproj_T.prodMk (measurable_fst.comp (measurable_pi_apply T))
    have h2_lhs : (fun ω : ℕ → Fin K × ℝ ↦
        ∫⁻ y, hL ((fun i : Fin T ↦ ω i.1, (ω T).1), y) ∂(armMeasure M (ω T).1 ϑ)) =
        ψ₂ ∘ fun ω ↦ (fun t : Fin T ↦ ω t.1, (ω T).1) := rfl
    have h2_rhs : (fun ω : ℕ → Fin K × ℝ ↦
        ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T (fun i : Fin T ↦ ω i.1)) *
          ∫⁻ y, hL ((fun i : Fin T ↦ ω i.1, (ω T).1), y) ∂(armMeasure M (ω T).1 ϑ)) =
        (fun p : (Fin T → Fin K × ℝ) × Fin K ↦
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T p.1) * ψ₂ p) ∘
          fun ω ↦ (fun t : Fin T ↦ ω t.1, (ω T).1) := rfl
    rw [h2_lhs, h2_rhs]
    dsimp only [Function.comp_def]
    rw [← MeasureTheory.lintegral_map hψ₂ hproj_Tk,
      ← MeasureTheory.lintegral_map
        (f := fun p : (Fin T → Fin K × ℝ) × Fin K ↦
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T p.1) * ψ₂ p)
        (((measurable_pathLikelihoodRatio M hθ hϑ T).comp measurable_fst).ennreal_ofReal.mul hψ₂)
        hproj_Tk,
      map_prefix_action_banditInfiniteMeasure M π hϑ T,
      map_prefix_action_banditInfiniteMeasure M π hθ T,
      Measure.lintegral_compProd hψ₂,
      Measure.lintegral_compProd
        (f := fun p : (Fin T → Fin K × ℝ) × Fin K ↦
          ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T p.1) * ψ₂ p)
        (((measurable_pathLikelihoodRatio M hθ hϑ T).comp measurable_fst).ennreal_ofReal.mul hψ₂)]
    have hinner_pull (x : Fin T → Fin K × ℝ) :
        ∫⁻ k, ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T x) * ψ₂ (x, k)
          ∂(policyActionKernel π T x) =
        ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T x) *
          ∫⁻ k, ψ₂ (x, k) ∂(policyActionKernel π T x) :=
      lintegral_const_mul _ (hψ₂.comp measurable_prodMk_left)
    simp_rw [hinner_pull]
    have houter_meas : Measurable (fun x : Fin T → Fin K × ℝ ↦
        ∫⁻ k, ψ₂ (x, k) ∂(policyActionKernel π T x)) :=
      Measurable.lintegral_kernel_prod_right
        (f := fun (x : Fin T → Fin K × ℝ) (k : Fin K) ↦ ψ₂ (x, k)) hψ₂
    rw [ih, lintegral_withDensity_eq_lintegral_mul _
      (measurable_pathLikelihoodRatio M hθ hϑ T).ennreal_ofReal houter_meas]
    rfl

/-- Mutual absolute continuity $\mathrm{P}^{(T)}_\vartheta \ll \mathrm{P}^{(T)}_\theta$ for
$\theta, \vartheta \in M.\Theta$. -/
theorem banditPathMeasure_absolutelyContinuous {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ ϑ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hϑ : ϑ ∈ M.Θ)
    (T : ℕ) :
    banditPathMeasure M π hϑ T ≪ banditPathMeasure M π hθ T := by
  rw [banditPathMeasure_eq_withDensity M π hθ hϑ T]
  exact withDensity_absolutelyContinuous _ _

/-- **Radon–Nikodym derivative (Display (2))**:
$(\mathrm{d}\mathrm{P}^{(T)}_\vartheta / \mathrm{d}\mathrm{P}^{(T)}_\theta)(\omega) =
\prod_{t : \mathrm{Fin}\,T} f_{A_t}(Y_t \mid \vartheta) / f_{A_t}(Y_t \mid \theta)$
$\mathrm{P}^{(T)}_\theta$-almost everywhere. -/
theorem rnDeriv_banditPathMeasure_ae {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    {θ ϑ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    (banditPathMeasure M π hϑ T).rnDeriv (banditPathMeasure M π hθ T)
      =ᵐ[banditPathMeasure M π hθ T]
      fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T ω) := by
  have : IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
    isProbabilityMeasure_banditPathMeasure M π hθ T
  have heq := banditPathMeasure_eq_withDensity M π hθ hϑ T
  have h1 : (banditPathMeasure M π hϑ T).rnDeriv (banditPathMeasure M π hθ T)
      =ᵐ[banditPathMeasure M π hθ T]
      ((banditPathMeasure M π hθ T).withDensity
        (fun ω ↦ ENNReal.ofReal (pathLikelihoodRatio M θ ϑ T ω))).rnDeriv
        (banditPathMeasure M π hθ T) := by
    rw [heq]
  exact h1.trans (Measure.rnDeriv_withDensity _
    (measurable_pathLikelihoodRatio M hθ hϑ T).ennreal_ofReal)

end LikelihoodRatioProduct

/-! ### 2. Localizing Rate Matrix $\mathbf{R}_T$ and Arm Log-Likelihood Ratios (Eqs. (1)–(3)) -/

section LocalizingRates

/-- Suboptimal pull-count growth scale $s_T$: $\log T$ under Assumption 2(b) and $T$ under
Assumption 2($b^*$). -/
@[expose] noncomputable def rateScale (regime : SamplingRegime) (T : ℕ) : ℝ :=
  match regime with
  | .logarithmic => Real.log (T : ℝ)
  | .linear => (T : ℝ)

/-- Definitional unfolding of `rateScale`. -/
theorem rateScale_def (regime : SamplingRegime) (T : ℕ) :
    rateScale regime T = match regime with
      | .logarithmic => Real.log (T : ℝ)
      | .linear => (T : ℝ) := rfl

theorem rateScale_pos (regime : SamplingRegime) {T : ℕ} (hT : 3 ≤ T) :
    0 < rateScale regime T := by
  cases regime with
  | logarithmic =>
    dsimp [rateScale]
    have : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
    exact Real.log_pos this
  | linear =>
    dsimp [rateScale]
    positivity

/-- Arm-level normalization rate $a_{k,T}$: $\sqrt{T}$ for $k = k^*$ and $\sqrt{s_T}$ for
$k \neq k^*$. -/
@[expose] noncomputable def armRate {K : ℕ} (kStar : Fin K) (regime : SamplingRegime) (k : Fin K)
    (T : ℕ) : ℝ :=
  if k = kStar then Real.sqrt (T : ℝ) else Real.sqrt (rateScale regime T)

/-- Definitional unfolding of `armRate`. -/
theorem armRate_def {K : ℕ} (kStar : Fin K) (regime : SamplingRegime) (k : Fin K) (T : ℕ) :
    armRate kStar regime k T =
      if k = kStar then Real.sqrt (T : ℝ) else Real.sqrt (rateScale regime T) := rfl

theorem armRate_pos {K : ℕ} (kStar : Fin K) (regime : SamplingRegime) (k : Fin K)
    {T : ℕ} (hT : 3 ≤ T) :
    0 < armRate kStar regime k T := by
  dsimp [armRate]
  split_ifs
  · exact Real.sqrt_pos.mpr (by positivity)
  · exact Real.sqrt_pos.mpr (rateScale_pos regime hT)

/-- **Coordinate localizing rate $r_{j,T}(\theta)$ (Equation (1))**:
$r_{j,T}(\theta) = \sqrt{T}$ if $\boldsymbol{J}_{\theta, k^*}[j, j] > 0$, and $\sqrt{s_T}$
otherwise. -/
@[expose] noncomputable def coordRate {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (j : Fin p) (T : ℕ) : ℝ :=
  if 0 < fisherInfoMatrix M θ score kStar j j then Real.sqrt (T : ℝ)
  else Real.sqrt (rateScale regime T)

/-- Definitional unfolding of `coordRate`. -/
theorem coordRate_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (j : Fin p) (T : ℕ) :
    coordRate M θ score kStar regime j T =
      if 0 < fisherInfoMatrix M θ score kStar j j then Real.sqrt (T : ℝ)
      else Real.sqrt (rateScale regime T) := rfl

theorem coordRate_pos {K p : ℕ} (M : ArmParamModel K p) (θ : EuclideanSpace ℝ (Fin p))
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K) (regime : SamplingRegime)
    (j : Fin p) {T : ℕ} (hT : 3 ≤ T) :
    0 < coordRate M θ score kStar regime j T := by
  simp only [coordRate, fisherInfoMatrix_apply]
  by_cases h : 0 < ∫ z, score kStar z j * score kStar z j ∂armMeasure M kStar θ
  · simp [h, Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < T)]
  · simp [h, Real.sqrt_pos.mpr (rateScale_pos regime hT)]

/-- **Diagonal localizing rate matrix $\mathbf{R}_T$ (Equation (1))**:
$\mathbf{R}_T = \mathrm{diag}(r_{1,T}(\theta), \dots, r_{p,T}(\theta))$. -/
@[expose] noncomputable def rateMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun j ↦ coordRate M θ score kStar regime j T)

/-- Localized direction $\mathbf{R}_T^{-1} h \in \mathbb{R}^p$ so that
$\theta_T = \theta + \mathbf{R}_T^{-1} h$. -/
@[expose] noncomputable def invRateVec {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (h : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j ↦ (coordRate M θ score kStar regime j T)⁻¹ * h j)

/-- Definitional unfolding of `invRateVec`. -/
theorem invRateVec_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (h : EuclideanSpace ℝ (Fin p)) :
    invRateVec M θ score kStar regime T h =
      WithLp.toLp 2 (fun j ↦ (coordRate M θ score kStar regime j T)⁻¹ * h j) := rfl

/-- **Arm-$k$ localized log-likelihood ratio $\Lambda^{(T)}_{\theta, k}(u)$
(`banditlimit_LAN.tex:460–464`)**:
$$\Lambda^{(T)}_{\theta, k}(u) = \sum_{t : \mathrm{Fin}\,T} \mathbf{1}_{\{A_t = k\}}
\log \frac{f_k(Y_t \mid \theta + a_{k,T}^{-1} u)}{f_k(Y_t \mid \theta)}.$$ -/
@[expose] noncomputable def armLogLikRatio {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (k : Fin K) (u : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Fin K × ℝ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = k),
    Real.log (M.f k (θ + (armRate kStar regime k T)⁻¹ • u) (pathReward t ω) /
      M.f k θ (pathReward t ω))

/-- Definitional unfolding of `armLogLikRatio`. -/
theorem armLogLikRatio_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (k : Fin K) (u : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Fin K × ℝ) :
    armLogLikRatio M θ kStar regime T k u ω =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = k),
        Real.log (M.f k (θ + (armRate kStar regime k T)⁻¹ • u) (pathReward t ω) /
          M.f k θ (pathReward t ω)) := rfl

/-- **Arm-$k$ central sequence $\boldsymbol{\Delta}_{k,T}$ (Proposition 1)**:
$$\boldsymbol{\Delta}_{k,T} = \frac{1}{a_{k,T}} \sum_{t : \mathrm{Fin}\,T} \mathbf{1}_{\{A_t = k\}}
\dot{\ell}_{\theta, k}(Y_t).$$ -/
@[expose] noncomputable def armCentralSeq {K p : ℕ} (_M : ArmParamModel K p)
    (_θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) (k : Fin K)
    (ω : Fin T → Fin K × ℝ) : EuclideanSpace ℝ (Fin p) :=
  (armRate kStar regime k T)⁻¹ •
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = k), score k (pathReward t ω)

/-- Definitional unfolding of `armCentralSeq`. -/
theorem armCentralSeq_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) (k : Fin K)
    (ω : Fin T → Fin K × ℝ) :
    armCentralSeq M θ score kStar regime T k ω =
      (armRate kStar regime k T)⁻¹ •
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = k),
          score k (pathReward t ω) := rfl

/-- **Arm-$k$ empirical Fisher information / predictable quadratic variation
$\boldsymbol{\mathcal{Q}}_{k,T}$ (Proposition 1)**:
$$\boldsymbol{\mathcal{Q}}_{k,T} = \frac{D_{k,T}}{a_{k,T}^2} \boldsymbol{J}_{\theta, k}.$$ -/
@[expose] noncomputable def armQuadVar {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) (k : Fin K)
    (ω : Fin T → Fin K × ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) • fisherInfoMatrix M θ score k

/-- Definitional unfolding of `armQuadVar`. -/
theorem armQuadVar_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) (k : Fin K)
    (ω : Fin T → Fin K × ℝ) :
    armQuadVar M θ score kStar regime T k ω =
      ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) •
        fisherInfoMatrix M θ score k := rfl

/-- Pointwise decomposition of $\log \prod_{t} f_{A_t}(Y_t \mid \theta + \mathbf{R}_T^{-1} h) /
f_{A_t}(Y_t \mid \theta)$ into $\sum_{k} \Lambda^{(T)}_{\theta, k}(a_{k,T}\mathbf{R}_T^{-1} h)$
(`banditlimit_LAN.tex:466–470`). -/
theorem log_pathLikelihoodRatio_invRateVec_eq_sum {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K) (regime : SamplingRegime)
    {T : ℕ} (hT : 3 ≤ T) (h : EuclideanSpace ℝ (Fin p))
    (hθh : θ + invRateVec M θ score kStar regime T h ∈ M.Θ)
    (ω : Fin T → Fin K × ℝ) :
    Real.log (pathLikelihoodRatio M θ (θ + invRateVec M θ score kStar regime T h) T ω) =
      ∑ k : Fin K, armLogLikRatio M θ kStar regime T k
        (armRate kStar regime k T • invRateVec M θ score kStar regime T h) ω := by
  let ϑ := θ + invRateVec M θ score kStar regime T h
  have hpos_term (t : Fin T) :
      0 < M.f (pathArm t ω) ϑ (pathReward t ω) / M.f (pathArm t ω) θ (pathReward t ω) :=
    div_pos (M.pos_f _ ϑ hθh _) (M.pos_f _ θ hθ _)
  rw [pathLikelihoodRatio, Real.log_prod fun t _ ↦ (hpos_term t).ne',
    ← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin T ↦ pathArm t ω)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [armLogLikRatio]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hk : pathArm t ω = k := (Finset.mem_filter.mp ht).2
  have ha_ne : armRate kStar regime k T ≠ 0 := (armRate_pos kStar regime k hT).ne'
  rw [hk, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]

/-- **Exact log-likelihood ratio decomposition (Display (2) & display after Eq. (3))**:
$\mathrm{P}^{(T)}_{\theta, 0}$-almost everywhere for $T \ge 3$ and $\theta + \mathbf{R}_T^{-1} h \in
M.\Theta$,
$$\log\left(\left(\frac{\mathrm{d}\mathrm{P}^{(T)}_{\theta, h}}{\mathrm{d}\mathrm{P}^{(T)}_{\theta,
0}}\right)(\omega).\mathrm{toReal}\right)
= \sum_{k : \mathrm{Fin}\,K} \Lambda^{(T)}_{\theta, k}(a_{k,T} \mathbf{R}_T^{-1} h)(\omega).$$ -/
theorem log_rnDeriv_banditPathMeasure_eq_sum_armLogLikRatio {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K) (regime : SamplingRegime)
    {T : ℕ} (hT : 3 ≤ T) (h : EuclideanSpace ℝ (Fin p))
    (hθh : θ + invRateVec M θ score kStar regime T h ∈ M.Θ) :
    (fun ω ↦ Real.log (((banditPathMeasure M π hθh T).rnDeriv
        (banditPathMeasure M π hθ T) ω).toReal))
      =ᵐ[banditPathMeasure M π hθ T]
      fun ω ↦ ∑ k : Fin K, armLogLikRatio M θ kStar regime T k
        (armRate kStar regime k T • invRateVec M θ score kStar regime T h) ω := by
  filter_upwards [rnDeriv_banditPathMeasure_ae M π hθ hθh T] with ω hω
  rw [hω, ENNReal.toReal_ofReal (pos_pathLikelihoodRatio M hθ hθh T ω).le,
    log_pathLikelihoodRatio_invRateVec_eq_sum M hθ score kStar regime hT h hθh ω]

end LocalizingRates

end Papers.arxiv_2512_12192
