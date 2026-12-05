module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.SingleProjection
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Projection Pair Operators, Kernel Pairs, and Curve Independence (`arxiv-2510.07480`)

Bundled linear and continuous $L^2(R_1) \times L^2(R_2)$ projection pair operators (`evalLinearMap`
and `toLp2`), projection kernel pair API (`IsProjKernelPair`), component swapping (`swap`,
`swapLp2`), quadruple ray-pair domains (`quadRayPairDomain`), range condition necessity, and curve
independence (`IsCurveIndependent`) for `ProjPairOperator`, formalized under standard Lean axioms
inside `namespace Papers.arxiv_2510_07480`.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal InnerProductSpace

namespace ProjPairOperator
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω)

/-- Bundled $\mathbb{R}$-linear projection pair map $\mathcal{D}(\Omega, \mathbb{R}) \to
(\mathbb{R} \to \mathbb{R}) \times (\mathbb{R} \to \mathbb{R})$. -/
noncomputable def evalLinearMap : 𝓓(Ω, ℝ) →ₗ[ℝ] (ℝ → ℝ) × (ℝ → ℝ) :=
  P.first.evalLinearMap.prod P.second.evalLinearMap
lemma evalLinearMap_def :
    P.evalLinearMap = P.first.evalLinearMap.prod P.second.evalLinearMap := by
  unfold evalLinearMap; rfl
@[simp, grind =] theorem evalLinearMap_apply (f : 𝓓(Ω, ℝ)) :
    P.evalLinearMap f = P.eval f := by
  rw [evalLinearMap_def, eval_apply]; simp

/-- Bundled continuous $\mathbb{R}$-linear projection pair operator into the product Hilbert space
$L^2(R_1) \times L^2(R_2)$ (`ProjPairLp2 P`). -/
noncomputable def toLp2 : 𝓓(Ω, ℝ) →L[ℝ] ProjPairLp2 P :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 (volume.restrict P.first.rayDomain))
    (Lp ℝ 2 (volume.restrict P.second.rayDomain))).symm.toContinuousLinearMap.comp
    (P.first.toLp2.prod P.second.toLp2)
lemma toLp2_def (f : 𝓓(Ω, ℝ)) :
    P.toLp2 f = WithLp.toLp 2 (P.first.toLp2 f, P.second.toLp2 f) := by
  unfold toLp2; rfl
@[simp, grind =] theorem toLp2_apply (f : 𝓓(Ω, ℝ)) :
    P.toLp2 f = WithLp.toLp 2 (P.first.toLp2 f, P.second.toLp2 f) := by
  rw [toLp2_def]

/-- Squared product $L^2$ norm formula $\|g\|_{L^2(R_1) \times L^2(R_2)}^2 =
\|g_1\|_{L^2(R_1)}^2 + \|g_2\|_{L^2(R_2)}^2$. -/
theorem norm_projPairLp2_sq (g : ProjPairLp2 P) :
    ‖g‖ ^ 2 = ‖(WithLp.ofLp g).1‖ ^ 2 + ‖(WithLp.ofLp g).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 g
/-- Squared product $L^2$ norm formula $\|\mathcal{P} f\|_{L^2(R_1) \times L^2(R_2)}^2 =
\|\mathcal{P}_1 f\|_{L^2(R_1)}^2 + \|\mathcal{P}_2 f\|_{L^2(R_2)}^2$. -/
theorem norm_toLp2_sq (f : 𝓓(Ω, ℝ)) :
    ‖P.toLp2 f‖ ^ 2 = ‖P.first.toLp2 f‖ ^ 2 + ‖P.second.toLp2 f‖ ^ 2 := by
  rw [P.norm_projPairLp2_sq, P.toLp2_apply]

/-- $L^2$ continuity bound $\|\mathcal{P} f\|_{L^2(R_1) \times L^2(R_2)} \le c\,\|f\|_{L^2(\Omega)}$
for the projection pair operator. -/
theorem exists_norm_toLp2_le :
    ∃ c > 0, ∀ f : 𝓓(Ω, ℝ),
      ‖P.toLp2 f‖ ≤
        c * ‖TestFunction.ambientToLp 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) f‖ := by
  obtain ⟨c₁, hc₁, hb₁⟩ := P.first.exists_norm_toLp2_le
  obtain ⟨c₂, hc₂, hb₂⟩ := P.second.exists_norm_toLp2_le
  let c := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  refine ⟨c, hc, fun f ↦ ?_⟩
  let nf := ‖TestFunction.ambientToLp 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) f‖
  have hsq : ‖P.toLp2 f‖ ^ 2 ≤ (c * nf) ^ 2 := by
    rw [P.norm_toLp2_sq, mul_pow, Real.sq_sqrt (by positivity), add_mul]
    exact add_le_add
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb₁ f) 2)
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb₂ f) 2)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp hsq

/-- Inner product of `P.toLp2 f` with $W = (W_1, W_2) \in L^2(R_1) \times L^2(R_2)$ expressed as the
sum of the ray-domain integrals. -/
theorem inner_toLp2_eq (f : 𝓓(Ω, ℝ)) (W : ProjPairLp2 P) :
    ⟪P.toLp2 f, W⟫_ℝ =
      (∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * (WithLp.ofLp W).1 r₁) +
        (∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * (WithLp.ofLp W).2 r₂) := by
  rw [WithLp.prod_inner_apply]; congr 1
  · change ⟪P.first.toLp2 f, (WithLp.ofLp W).1⟫_ℝ = _
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [P.first.coeFn_toLp2 f] with r₁ hr₁
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; rw [hr₁, mul_comm]
  · change ⟪P.second.toLp2 f, (WithLp.ofLp W).2⟫_ℝ = _
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [P.second.coeFn_toLp2 f] with r₂ hr₂
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; rw [hr₂, mul_comm]

/-- Under the zero-order consistency integral identity, requiring neither $V_1$ nor $V_2$ to be a.e.
zero is equivalent to requiring that $(V_1, V_2)$ are not simultaneously a.e. zero: if either
vanishes a.e., single-projection annihilator vanishing forces the other to vanish a.e. as well. -/
theorem isProjKernelPair_iff_not_both_ae_zero (V₁ V₂ : ℝ → ℝ) :
    P.IsProjKernelPair V₁ V₂ ↔
      LocallyIntegrableOn V₁ P.first.rayDomain volume ∧
        LocallyIntegrableOn V₂ P.second.rayDomain volume ∧
        ¬(V₁ =ᵐ[volume.restrict P.first.rayDomain] 0 ∧
          V₂ =ᵐ[volume.restrict P.second.rayDomain] 0) ∧
        ∀ f : 𝓓(Ω, ℝ),
          ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ =
            ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂ := by
  rw [P.isProjKernelPair_def]
  refine ⟨fun ⟨h1, h2, hn1, _, heq⟩ ↦ ⟨h1, h2, fun ⟨z1, _⟩ ↦ hn1 z1, heq⟩,
    fun ⟨h1, h2, hnb, heq⟩ ↦ ⟨h1, h2, fun hz1 ↦ hnb ⟨hz1, ?_⟩, fun hz2 ↦ hnb ⟨?_, hz2⟩, heq⟩⟩
  · refine P.second.ae_eq_zero_of_forall_integral_eval_mul_eq_zero h2 fun f ↦ ?_
    rw [← heq f]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hz1] with r₁ hr₁ using by simp [hr₁]
  · refine P.first.ae_eq_zero_of_forall_integral_eval_mul_eq_zero h1 fun f ↦ ?_
    rw [heq f]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hz2] with r₂ hr₂ using by simp [hr₂]

/-- `P.rayPairMap` is $\mathcal{C}^1$ on $\Omega$. -/
theorem contDiffOn_rayPairMap :
    ContDiffOn ℝ 1 P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [rayPairMap_def]; exact P.first.contDiffOn_rayInv.prodMk P.second.contDiffOn_rayInv
/-- `P.rayPairMap` is differentiable at every $x \in \Omega$. -/
theorem differentiableAt_rayPairMap {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : DifferentiableAt ℝ P.rayPairMap x := by
  rw [rayPairMap_def]; exact (P.first.differentiableAt_rayInv hx).prodMk
    (P.second.differentiableAt_rayInv hx)
/-- Inclusion $\Upsilon \subseteq R_1 \times R_2$. -/
theorem rayPairDomain_subset_prod :
    P.rayPairDomain ⊆ P.first.rayDomain ×ˢ P.second.rayDomain := by
  rw [rayPairDomain_def]
  rintro _ ⟨x, hx, rfl⟩
  rw [rayPairMap_apply]
  exact ⟨P.first.rayInv_mem_rayDomain hx, P.second.rayInv_mem_rayDomain hx⟩
/-- First coordinate projection of $\Upsilon$ equals $R_1$. -/
theorem fst_image_rayPairDomain : Prod.fst '' P.rayPairDomain = P.first.rayDomain := by
  rw [rayPairDomain_def, ← image_comp,
    show Prod.fst ∘ P.rayPairMap = P.first.rayInv from funext fun x ↦ by simp [rayPairMap_apply]]
  exact P.first.image_rayInv_eq_rayDomain
/-- Second coordinate projection of $\Upsilon$ equals $R_2$. -/
theorem snd_image_rayPairDomain : Prod.snd '' P.rayPairDomain = P.second.rayDomain := by
  rw [rayPairDomain_def, ← image_comp,
    show Prod.snd ∘ P.rayPairMap = P.second.rayInv from funext fun x ↦ by simp [rayPairMap_apply]]
  exact P.second.image_rayInv_eq_rayDomain
/-- The joint ray-pair domain $\Upsilon$ is bounded in $\mathbb{R} \times \mathbb{R}$. -/
theorem isBounded_rayPairDomain : Bornology.IsBounded P.rayPairDomain :=
  (P.first.isBounded_rayDomain.prod P.second.isBounded_rayDomain).subset P.rayPairDomain_subset_prod
/-- The joint ray-pair domain $\Upsilon$ is connected in $\mathbb{R} \times \mathbb{R}$. -/
theorem isConnected_rayPairDomain : IsConnected P.rayPairDomain := by
  rw [rayPairDomain_def]
  exact P.first.domain_isConnected.image P.rayPairMap P.contDiffOn_rayPairMap.continuousOn
/-- The joint ray-pair domain $\Upsilon$ is nonempty. -/
theorem nonempty_rayPairDomain : P.rayPairDomain.Nonempty := P.isConnected_rayPairDomain.1

/-- The ray-pair domain of `P.swap` equals `Prod.swap ⁻¹' P.rayPairDomain`. -/
theorem swap_rayPairDomain : P.swap.rayPairDomain = Prod.swap ⁻¹' P.rayPairDomain := by
  ext ⟨r₂, r₁⟩
  simp only [mem_rayPairDomain_iff, mem_preimage, Prod.swap_prod_mk, rayPairMap_apply,
    swap_first, swap_second, Prod.mk.injEq, and_comm]
@[simp, grind =] theorem isProjKernelPair_swap_iff (V₂ V₁ : ℝ → ℝ) :
    P.swap.IsProjKernelPair V₂ V₁ ↔ P.IsProjKernelPair V₁ V₂ := by
  rw [P.swap.isProjKernelPair_def, P.isProjKernelPair_def, swap_first, swap_second]
  exact ⟨fun ⟨h2, h1, hn2, hn1, heq⟩ ↦ ⟨h1, h2, hn1, hn2, fun f ↦ (heq f).symm⟩,
    fun ⟨h1, h2, hn1, hn2, heq⟩ ↦ ⟨h2, h1, hn2, hn1, fun f ↦ (heq f).symm⟩⟩
/-- Existence of projection kernels is invariant under swapping the two projections. -/
theorem exists_projKernelPair_swap_iff :
    (∃ V₂ V₁, P.swap.IsProjKernelPair V₂ V₁) ↔ ∃ V₁ V₂, P.IsProjKernelPair V₁ V₂ :=
  ⟨fun ⟨V₂, V₁, h⟩ ↦ ⟨V₁, V₂, (P.isProjKernelPair_swap_iff V₂ V₁).mp h⟩,
    fun ⟨V₁, V₂, h⟩ ↦ ⟨V₂, V₁, (P.isProjKernelPair_swap_iff V₂ V₁).mpr h⟩⟩

private noncomputable def swapLp2Aux {R₁ R₂ R₁' R₂' : Set ℝ} (h₁ : R₁' = R₂) (h₂ : R₂' = R₁) :
    WithLp 2 (Lp ℝ 2 (volume.restrict R₁) × Lp ℝ 2 (volume.restrict R₂)) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict R₁') × Lp ℝ 2 (volume.restrict R₂')) := by
  subst h₁; subst h₂
  exact
    { toFun g := WithLp.toLp 2 ((WithLp.ofLp g).2, (WithLp.ofLp g).1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun g := WithLp.toLp 2 ((WithLp.ofLp g).2, (WithLp.ofLp g).1)
      left_inv _ := rfl
      right_inv _ := rfl
      norm_map' g := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; exact add_comm _ _ }

private lemma swapLp2Aux_apply {R₁ R₂ R₁' R₂' : Set ℝ} (h₁ : R₁' = R₂) (h₂ : R₂' = R₁)
    (g : WithLp 2 (Lp ℝ 2 (volume.restrict R₁) × Lp ℝ 2 (volume.restrict R₂))) :
    swapLp2Aux h₁ h₂ g = WithLp.toLp 2 (h₁ ▸ (WithLp.ofLp g).2, h₂ ▸ (WithLp.ofLp g).1) := by
  subst h₁; subst h₂; rfl

private lemma swapLp2Aux_symm_apply {R₁ R₂ R₁' R₂' : Set ℝ} (h₁ : R₁' = R₂) (h₂ : R₂' = R₁)
    (g : WithLp 2 (Lp ℝ 2 (volume.restrict R₁') × Lp ℝ 2 (volume.restrict R₂'))) :
    (swapLp2Aux h₁ h₂).symm g =
      WithLp.toLp 2 (h₂.symm ▸ (WithLp.ofLp g).2, h₁.symm ▸ (WithLp.ofLp g).1) := by
  subst h₁; subst h₂; rfl

/-- Isometric swap $L^2(R_1) \times L^2(R_2) \simeq_{\ell i} L^2(R_2) \times L^2(R_1)$. -/
noncomputable def swapLp2 : ProjPairLp2 P ≃ₗᵢ[ℝ] ProjPairLp2 P.swap :=
  swapLp2Aux (congrArg SingleProjectionOperator.rayDomain P.swap_first)
    (congrArg SingleProjectionOperator.rayDomain P.swap_second)

lemma swapLp2_def (g : ProjPairLp2 P) :
    P.swapLp2 g = WithLp.toLp 2
      ((congrArg SingleProjectionOperator.rayDomain P.swap_first) ▸ (WithLp.ofLp g).2,
       (congrArg SingleProjectionOperator.rayDomain P.swap_second) ▸ (WithLp.ofLp g).1) :=
  swapLp2Aux_apply _ _ g
@[simp, grind =] theorem swapLp2_apply (g : ProjPairLp2 P) :
    P.swapLp2 g = WithLp.toLp 2
      ((congrArg SingleProjectionOperator.rayDomain P.swap_first) ▸ (WithLp.ofLp g).2,
       (congrArg SingleProjectionOperator.rayDomain P.swap_second) ▸ (WithLp.ofLp g).1) :=
  swapLp2_def P g
@[simp, grind =] theorem swapLp2_symm_apply (g : ProjPairLp2 P.swap) :
    P.swapLp2.symm g = WithLp.toLp 2
      ((congrArg SingleProjectionOperator.rayDomain P.swap_second).symm ▸ (WithLp.ofLp g).2,
       (congrArg SingleProjectionOperator.rayDomain P.swap_first).symm ▸ (WithLp.ofLp g).1) :=
  swapLp2Aux_symm_apply _ _ g

/-- `P.swapLp2` intertwines `P.toLp2` with `P.swap.toLp2`. -/
@[grind =] theorem swapLp2_toLp2 (f : 𝓓(Ω, ℝ)) :
    P.swapLp2 (P.toLp2 f) = P.swap.toLp2 f := by
  rw [swapLp2_apply, toLp2_apply, toLp2_apply]
  congr 1; ext1
  · dsimp only [WithLp.ofLp_toLp]
    generalize congrArg SingleProjectionOperator.rayDomain P.swap_first = h₁
    revert h₁; rw [P.swap_first]; intro h₁; rfl
  · dsimp only [WithLp.ofLp_toLp]
    generalize congrArg SingleProjectionOperator.rayDomain P.swap_second = h₂
    revert h₂; rw [P.swap_second]; intro h₂; rfl

/-- The quadruple ray-pair domain $\widehat{\Upsilon}$ is nonempty. -/
theorem nonempty_quadRayPairDomain : P.quadRayPairDomain.Nonempty := by
  obtain ⟨q, hq⟩ := P.nonempty_rayPairDomain
  exact ⟨((q.1, q.1), (q.2, q.2)), P.mem_quadRayPairDomain_iff.mpr ⟨hq, hq, hq, hq⟩⟩

section KernelAPI
variable {P}
/-- The first component $V_1$ of a projection kernel pair is locally integrable on $R_1$. -/
theorem IsProjKernelPair.locallyIntegrableOn_first {V₁ V₂ : ℝ → ℝ}
    (h : P.IsProjKernelPair V₁ V₂) : LocallyIntegrableOn V₁ P.first.rayDomain volume :=
  ((P.isProjKernelPair_def V₁ V₂).mp h).1
/-- The second component $V_2$ of a projection kernel pair is locally integrable on $R_2$. -/
theorem IsProjKernelPair.locallyIntegrableOn_second {V₁ V₂ : ℝ → ℝ}
    (h : P.IsProjKernelPair V₁ V₂) : LocallyIntegrableOn V₂ P.second.rayDomain volume :=
  ((P.isProjKernelPair_def V₁ V₂).mp h).2.1
/-- The first component $V_1$ of a projection kernel pair does not vanish a.e. on $R_1$. -/
theorem IsProjKernelPair.not_ae_eq_zero_first {V₁ V₂ : ℝ → ℝ}
    (h : P.IsProjKernelPair V₁ V₂) : ¬(V₁ =ᵐ[volume.restrict P.first.rayDomain] 0) :=
  ((P.isProjKernelPair_def V₁ V₂).mp h).2.2.1
/-- The second component $V_2$ of a projection kernel pair does not vanish a.e. on $R_2$. -/
theorem IsProjKernelPair.not_ae_eq_zero_second {V₁ V₂ : ℝ → ℝ}
    (h : P.IsProjKernelPair V₁ V₂) : ¬(V₂ =ᵐ[volume.restrict P.second.rayDomain] 0) :=
  ((P.isProjKernelPair_def V₁ V₂).mp h).2.2.2.1
/-- Zero-order consistency integral identity $\int_{R_1} [\mathcal{P}_1 f](r_1)\,V_1(r_1)\,dr_1 =
\int_{R_2} [\mathcal{P}_2 f](r_2)\,V_2(r_2)\,dr_2$ for a projection kernel pair $(V_1, V_2)$. -/
theorem IsProjKernelPair.integral_eval_eq {V₁ V₂ : ℝ → ℝ}
    (h : P.IsProjKernelPair V₁ V₂) (f : 𝓓(Ω, ℝ)) :
    ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ =
      ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂ :=
  ((P.isProjKernelPair_def V₁ V₂).mp h).2.2.2.2 f
/-- Scaling a projection kernel pair $(V_1, V_2)$ by a nonzero real constant $c \ne 0$ yields a
projection kernel pair $(c V_1, c V_2)$. -/
theorem IsProjKernelPair.const_smul {V₁ V₂ : ℝ → ℝ} (h : P.IsProjKernelPair V₁ V₂)
    {c : ℝ} (hc : c ≠ 0) : P.IsProjKernelPair (fun r ↦ c * V₁ r) (fun r ↦ c * V₂ r) := by
  rw [P.isProjKernelPair_def]
  refine ⟨h.locallyIntegrableOn_first.smul c, h.locallyIntegrableOn_second.smul c, ?_, ?_,
    fun f ↦ ?_⟩
  · intro hz; apply h.not_ae_eq_zero_first
    filter_upwards [hz] with r hr using (mul_eq_zero.mp hr).resolve_left hc
  · intro hz; apply h.not_ae_eq_zero_second
    filter_upwards [hz] with r hr using (mul_eq_zero.mp hr).resolve_left hc
  · have hmul (a b : ℝ) : a * (c * b) = c * (a * b) := by ring
    simp_rw [hmul, integral_const_mul]; rw [h.integral_eval_eq f]
/-- Almost-everywhere congruence invariance of `IsProjKernelPair`. -/
theorem IsProjKernelPair.congr_ae {V₁ V₂ V₁' V₂' : ℝ → ℝ} (h : P.IsProjKernelPair V₁ V₂)
    (h₁ : V₁ =ᵐ[volume.restrict P.first.rayDomain] V₁')
    (h₂ : V₂ =ᵐ[volume.restrict P.second.rayDomain] V₂') :
    P.IsProjKernelPair V₁' V₂' := by
  rw [P.isProjKernelPair_def]
  refine ⟨h.locallyIntegrableOn_first.congr h₁, h.locallyIntegrableOn_second.congr h₂,
    fun hz ↦ h.not_ae_eq_zero_first (h₁.trans hz),
    fun hz ↦ h.not_ae_eq_zero_second (h₂.trans hz), fun f ↦ ?_⟩
  have hi₁ : ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁' r₁ =
      ∫ r₁ in P.first.rayDomain, P.first.eval f r₁ * V₁ r₁ := by
    refine integral_congr_ae ?_; filter_upwards [h₁] with r₁ hr₁ using by rw [hr₁]
  have hi₂ : ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂' r₂ =
      ∫ r₂ in P.second.rayDomain, P.second.eval f r₂ * V₂ r₂ := by
    refine integral_congr_ae ?_; filter_upwards [h₂] with r₂ hr₂ using by rw [hr₂]
  rw [hi₁, hi₂, h.integral_eval_eq f]
end KernelAPI

/-- Any nonzero vector $W = (W_1, W_2) \in L^2(R_1) \times L^2(R_2)$ orthogonal to
`Set.range P.toLp2` induces a projection kernel pair $(W_1, -W_2)$. -/
theorem isProjKernelPair_of_ortho_toLp2 {W : ProjPairLp2 P} (hW : W ≠ 0)
    (hortho : ∀ f : 𝓓(Ω, ℝ), ⟪P.toLp2 f, W⟫_ℝ = 0) :
    P.IsProjKernelPair (WithLp.ofLp W).1 (fun r₂ ↦ -(WithLp.ofLp W).2 r₂) := by
  rw [P.isProjKernelPair_iff_not_both_ae_zero]
  have hint₁ : IntegrableOn (WithLp.ofLp W).1 P.first.rayDomain volume :=
    (Lp.memLp (WithLp.ofLp W).1).integrable one_le_two
  have hint₂ : IntegrableOn (fun r₂ ↦ -(WithLp.ofLp W).2 r₂) P.second.rayDomain volume :=
    ((Lp.memLp (WithLp.ofLp W).2).integrable one_le_two).neg
  refine ⟨hint₁.locallyIntegrableOn, hint₂.locallyIntegrableOn, ?_, fun f ↦ ?_⟩
  · rintro ⟨hz₁, hz₂⟩; apply hW
    have h1 : (WithLp.ofLp W).1 = 0 := Lp.ext (hz₁.trans (Lp.coeFn_zero ℝ 2 _).symm)
    have h2 : (WithLp.ofLp W).2 = 0 := Lp.ext (by
      filter_upwards [hz₂, Lp.coeFn_zero ℝ 2 (volume.restrict P.second.rayDomain)] with r hr hz0
      have hr' : -(WithLp.ofLp W).2 r = 0 := hr
      have hz0' : (0 : Lp ℝ 2 (volume.restrict P.second.rayDomain)) r = 0 := hz0
      linarith)
    exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)
  · have h := hortho f
    rw [P.inner_toLp2_eq] at h
    simp_rw [mul_neg, integral_neg]; linarith

/-- Every forward projection `P.eval f` satisfies the range condition induced by any projection
kernel pair $(V_1, V_2)$ for `P`. -/
theorem satisfiesRangeCondition_eval {V₁ V₂ : ℝ → ℝ} (hV : P.IsProjKernelPair V₁ V₂)
    (f : 𝓓(Ω, ℝ)) : P.satisfiesRangeCondition V₁ V₂ (P.eval f) :=
  (P.satisfiesRangeCondition_iff V₁ V₂ (P.eval f)).mpr
    (by rw [P.eval_apply]; exact hV.integral_eval_eq f)
/-- Necessity of the projection pair range condition on `Set.range P.eval`. -/
theorem satisfiesRangeCondition_of_mem_range_eval {V₁ V₂ : ℝ → ℝ}
    (hV : P.IsProjKernelPair V₁ V₂) {g : (ℝ → ℝ) × (ℝ → ℝ)} (hg : g ∈ Set.range P.eval) :
    P.satisfiesRangeCondition V₁ V₂ g := by
  obtain ⟨f, rfl⟩ := hg; exact P.satisfiesRangeCondition_eval hV f
/-- Falsification of range membership when a projection pair range condition is violated. -/
theorem notMem_range_eval_of_not_satisfiesRangeCondition {V₁ V₂ : ℝ → ℝ}
    (hV : P.IsProjKernelPair V₁ V₂) {g : (ℝ → ℝ) × (ℝ → ℝ)}
    (hnot : ¬P.satisfiesRangeCondition V₁ V₂ g) : g ∉ Set.range P.eval :=
  fun hg ↦ hnot (P.satisfiesRangeCondition_of_mem_range_eval hV hg)

end ProjPairOperator

/-- Equivalence of `IsCurveIndependent P` with injectivity of `P.rayPairMap` on $\Omega$ and
pointwise nonvanishing of `planarInvJacDet P.rayPairMap` on $\Omega$. -/
theorem isCurveIndependent_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (P : ProjPairOperator Ω) :
    IsCurveIndependent P ↔
      Set.InjOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), planarInvJacDet P.rayPairMap x ≠ 0 := by
  refine ⟨fun ⟨hinj, hbij⟩ ↦ ⟨hinj, fun x hx ↦
      (bijective_fderiv_iff_planarInvJacDet_ne_zero P.rayPairMap x).mp (hbij x hx)⟩,
    fun ⟨hinj, hdet⟩ ↦ ⟨hinj, fun x hx ↦
      (bijective_fderiv_iff_planarInvJacDet_ne_zero P.rayPairMap x).mpr (hdet x hx)⟩⟩
/-- Construct `IsCurveIndependent P` from injectivity of `P.rayPairMap` and nonvanishing of
`planarInvJacDet P.rayPairMap` on $\Omega$. -/
theorem IsCurveIndependent.of_planarInvJacDet_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P : ProjPairOperator Ω}
    (hinj : Set.InjOn P.rayPairMap (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), planarInvJacDet P.rayPairMap x ≠ 0) :
    IsCurveIndependent P :=
  (isCurveIndependent_iff P).mpr ⟨hinj, hdet⟩
/-- Under `IsCurveIndependent P`, the Jacobian determinant `planarInvJacDet P.rayPairMap x` is
nonzero at every $x \in \Omega$. -/
theorem IsCurveIndependent.planarInvJacDet_rayPairMap_ne_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : ProjPairOperator Ω) [IsCurveIndependent P]
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    planarInvJacDet P.rayPairMap x ≠ 0 :=
  ((isCurveIndependent_iff P).mp inferInstance).2 x hx

end Papers.arxiv_2510_07480
