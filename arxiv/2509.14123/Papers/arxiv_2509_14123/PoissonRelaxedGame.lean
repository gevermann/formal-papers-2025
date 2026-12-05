module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani, Enrique Zuazua, "HYCO:
   Hybrid-Cooperative Learning for Data-Driven PDE Modeling", arXiv:2509.14123,
   https://arxiv.org/abs/2509.14123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14123.MeasureRelaxedNetwork
public import Papers.arxiv_2509_14123.PoissonDirichlet
public import Papers.arxiv_2509_14123.PotentialGame

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Coupled Poisson–Measure Relaxed HYCO Game and Pure Nash Equilibrium Existence

This module assembles the homogeneous-Dirichlet Poisson solution operators, the Radon
signed-measure relaxation of shallow ReLU networks, and the convex potential-game framework to
formalize the coupled relaxed Hybrid-Cooperative Learning (HYCO) optimization game and its pure
Nash equilibrium existence theorem in Liverani and Zuazua, *HYCO: Hybrid-Cooperative Learning for
Data-Driven PDE Modeling* (`arXiv:2509.14123`). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14123.relaxedInteractionLoss`: squared $L^2(\Omega)$ consistency coupling
  $\mathcal{L}_{\mathrm{int}}(f, \mu) = \|(-\Delta)^{-1} f - \tilde{u}_\mu\|_{L^2(\Omega)}^2$ on a
  bounded $C^{1,1}$ domain $\Omega \subset \mathbb{R}^d$ and compact neuron parameter domain
  $K \subset \mathbb{R}^{d+1}$, together with its Lebesgue integral representation
  `relaxedInteractionLoss_eq_integral` ($1 \le d \le 3$), separate and joint convexity
  (`convexOn_relaxedInteractionLoss_left`, `convexOn_relaxedInteractionLoss_right`,
  `convexOn_relaxedInteractionLoss_uncurry`), and joint weak $\times$ weak-$*$ continuity
  `continuousOn_relaxedInteractionLoss_weak_prod` on $\mathcal{B}_C \times \mathcal{A}_R$.
* `Papers.arxiv_2509_14123.relaxedHYCOPlayer1Loss`,
  `Papers.arxiv_2509_14123.relaxedHYCOPlayer2Loss`, and
  `Papers.arxiv_2509_14123.relaxedHYCOJointLoss`: coupled physical, synthetic, and joint
  objectives for the Poisson–measure HYCO game, bridges to `hycoPlayer1Loss`, `hycoPlayer2Loss`,
  `poissonPhysicalLoss`, and `relaxedSyntheticLoss`, unilateral deviation identities, partial
  Fréchet derivative equalities, exact potentiality `isExactPotentialOn_neg_relaxedHYCOJointLoss`,
  and atomic finite-neuron relaxation comparisons (`shallowHYCOPlayer2Loss`,
  `relaxedHYCOPlayer2Loss_atomicNeuronMeasure_le`,
  `relaxedHYCOPlayer2Loss_atomicNeuronMeasure_eq_of_injective`).
* `Papers.arxiv_2509_14123.exists_relaxedHYCO_isMinNashEquilibriumOn`,
  `Papers.arxiv_2509_14123.exists_relaxedHYCO_isHYCONashEquilibriumOn`,
  `Papers.arxiv_2509_14123.exists_relaxedHYCO_scaledSynthetic_isHYCONashEquilibriumOn`, and
  `Papers.arxiv_2509_14123.exists_isMinOn_relaxedHYCOJointLoss`: pure Nash equilibrium and global
  joint-minimizer existence for the relaxed HYCO game on $\mathcal{B}_C \times \mathcal{A}_R$ in
  physical dimensions $1 \le d \le 3$.
* `Papers.arxiv_2509_14123.isC11Domain_unitBall`,
  `Papers.arxiv_2509_14123.relaxedHYCOPlayer1Loss_unitBall_const_two_mul_dim_eq_integral`, and
  `Papers.arxiv_2509_14123.exists_unitBall_relaxedHYCO_nonzero_nashEquilibrium`: intended-domain
  instantiation on the open unit ball $B_1(0) \subset \mathbb{R}^d$ ($1 \le d \le 3$) and closed
  unit parameter ball $\overline{B_1(0)} \subset \mathbb{R}^{d+1}$ proving the existence of an
  active nonzero pure Nash equilibrium $(f^\star, \mu^\star) \neq (0, 0)$.

## Source correspondence

Anchored to Section 8 of `HYCO_NEW.tex` (`arXiv:2509.14123`):

* Relaxed $L^2(\Omega)$ interaction coupling: `relaxedInteractionLoss`,
  `relaxedInteractionLoss_eq_integral`, `convexOn_relaxedInteractionLoss_left`,
  `convexOn_relaxedInteractionLoss_right`, `continuousOn_relaxedInteractionLoss_weak_prod`.
* Coupled relaxed HYCO player and joint objectives, potential-game structure, and finite-neuron
  Dirac comparison (Definition 8.1, Eqs. (8.2)–(8.3)): `relaxedHYCOPlayer1Loss`,
  `relaxedHYCOPlayer2Loss`, `relaxedHYCOJointLoss`,
  `relaxedHYCOPlayer1Loss_eq_hycoPlayer1Loss`, `relaxedHYCOPlayer2Loss_one_eq_hycoPlayer2Loss`,
  `relaxedHYCOPlayer2Loss_eq_hycoPlayer2Loss_of_ne_zero`,
  `hycoPlayer2Loss_relaxedSyntheticLoss_eq`, `isExactPotentialOn_neg_relaxedHYCOJointLoss`,
  `isHYCONashEquilibriumOn_of_isMinOn_relaxedHYCOJointLoss`, `shallowHYCOPlayer2Loss`,
  `relaxedHYCOPlayer2Loss_atomicNeuronMeasure_le`,
  `relaxedHYCOPlayer2Loss_atomicNeuronMeasure_eq_of_injective`.
* Pure Nash equilibrium existence for the relaxed HYCO game (Theorem 8.3):
  `exists_relaxedHYCO_isMinNashEquilibriumOn`,
  `exists_relaxedHYCO_isHYCONashEquilibriumOn`,
  `exists_relaxedHYCO_scaledSynthetic_isHYCONashEquilibriumOn`,
  `exists_isMinOn_relaxedHYCOJointLoss`, and
  `exists_unitBall_relaxedHYCO_nonzero_nashEquilibrium`.
-/

public section

namespace Papers.arxiv_2509_14123

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Relaxed $L^2(\Omega)$ Interaction Loss -/

section RelaxedInteractionLoss

private lemma convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun u : E ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq₁ : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb_eq : b = 1 - a := by linarith
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 = a * b * (‖u‖ - ‖v‖) ^ 2 := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  dsimp only [smul_eq_mul]; linarith

private lemma continuous_sum_finset_apply {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j t hjt ih =>
      simp_rw [Finset.sum_insert hjt]
      exact (hf j (Finset.mem_insert_self j t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Relaxed $L^2(\Omega)$ interaction loss
$\mathcal{L}_{\mathrm{int}}(f, \mu) := \|(-\Delta)^{-1} f - \tilde{u}_\mu\|_{L^2(\Omega)}^2$
measuring the squared $L^2(\Omega)$ discrepancy between the homogeneous-Dirichlet Poisson state
associated with source $f \in L^2(\Omega)$ and the Radon-measure-relaxed shallow ReLU predictor
associated with $\mu \in \mathcal{M}(K)$. -/
def relaxedInteractionLoss {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) : ℝ :=
  ‖poissonDirichletL2Op hΩ f - relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ‖ ^ 2

theorem relaxedInteractionLoss_def {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) :
    relaxedInteractionLoss hΩ hK = fun f μ ↦
      ‖poissonDirichletL2Op hΩ f - relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ‖ ^ 2 := by rfl

@[simp, grind =]
theorem relaxedInteractionLoss_apply {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedInteractionLoss hΩ hK f μ =
      ‖poissonDirichletL2Op hΩ f - relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ‖ ^ 2 := by rfl

/-- The relaxed $L^2(\Omega)$ interaction loss is nonnegative for all $(f, \mu)$. -/
theorem relaxedInteractionLoss_nonneg {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) : 0 ≤ relaxedInteractionLoss hΩ hK f μ :=
  sq_nonneg _

/-- At zero source and zero measure, `relaxedInteractionLoss` vanishes. -/
@[grind =]
theorem relaxedInteractionLoss_zero_zero {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) :
    relaxedInteractionLoss hΩ hK 0 0 = 0 := by simp [relaxedInteractionLoss_apply]

/-- With zero physical source $f = 0$, `relaxedInteractionLoss` equals the squared $L^2(\Omega)$
norm of $\tilde{u}_\mu$. -/
theorem relaxedInteractionLoss_zero_left {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedInteractionLoss hΩ hK 0 μ = ‖relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ‖ ^ 2 := by
  simp [relaxedInteractionLoss_apply]

/-- With zero measure $\mu = 0$, `relaxedInteractionLoss` equals the squared $L^2(\Omega)$ norm of
$(-\Delta)^{-1} f$. -/
theorem relaxedInteractionLoss_zero_right {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    relaxedInteractionLoss hΩ hK f 0 = ‖poissonDirichletL2Op hΩ f‖ ^ 2 := by
  simp [relaxedInteractionLoss_apply]

/-- `relaxedInteractionLoss hΩ hK f μ` vanishes if and only if $(-\Delta)^{-1} f = \tilde{u}_\mu$
in $L^2(\Omega)$. -/
theorem relaxedInteractionLoss_eq_zero_iff {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedInteractionLoss hΩ hK f μ = 0 ↔
      poissonDirichletL2Op hΩ f = relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ := by
  rw [relaxedInteractionLoss_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Lebesgue integral representation of `relaxedInteractionLoss` over $\Omega$ in any dimension
$d \ge 1$ using the $L^2(\Omega)$ Poisson representative and continuous relaxed predictor. -/
theorem relaxedInteractionLoss_eq_integral_l2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedInteractionLoss hΩ hK f μ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖poissonDirichletL2Op hΩ f x - relaxedReLUPredictor K μ x‖ ^ 2 := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let g := poissonDirichletL2Op hΩ f - relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ
  rw [relaxedInteractionLoss_apply]
  change ‖g‖ ^ 2 = ∫ x, ‖poissonDirichletL2Op hΩ f x - relaxedReLUPredictor K μ x‖ ^ 2 ∂ν
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (poissonDirichletL2Op hΩ f)
    (relaxedReLUPredictorL2 Ω hΩ.isBounded K hK μ),
    relaxedReLUPredictorL2_ae_eq Ω hΩ.isBounded K hK μ] with x hx1 hx2
  rw [real_inner_self_eq_norm_sq, hx1, Pi.sub_apply, hx2]

/-- Explicit Lebesgue integral representation of `relaxedInteractionLoss` over $\Omega$ in
dimensions $1 \le d \le 3$ in terms of `poissonDirichletContOp` and `relaxedReLUPredictor`. -/
theorem relaxedInteractionLoss_eq_integral {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedInteractionLoss hΩ hK f μ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖Function.extend Subtype.val (poissonDirichletContOp hd hd3 hΩ f) 0 x -
          relaxedReLUPredictor K μ x‖ ^ 2 := by
  rw [relaxedInteractionLoss_eq_integral_l2Op hΩ hK f μ]
  refine integral_congr_ae ?_
  filter_upwards [poissonDirichletL2Op_ae_eq_contOp hd hd3 hΩ f] with x hx
  rw [hx]

/-- Joint convexity of `(f, μ) ↦ relaxedInteractionLoss hΩ hK f μ` on
$L^2(\Omega) \times \mathcal{M}(K)$. -/
theorem convexOn_relaxedInteractionLoss_uncurry {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) :
    ConvexOn ℝ Set.univ (Function.uncurry (relaxedInteractionLoss hΩ hK)) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let diffLM : Lp ℝ 2 ν × MeasureTheory.RadonSignedMeasure K →ₗ[ℝ] Lp ℝ 2 ν :=
    (poissonDirichletL2Op hΩ).toLinearMap.comp (LinearMap.fst ℝ _ _) -
      (relaxedReLUPredictorL2 Ω hΩ.isBounded K hK).toLinearMap.comp (LinearMap.snd ℝ _ _)
  exact (convexOn_norm_sq (E := Lp ℝ 2 ν)).comp_linearMap diffLM

/-- Convexity of `f ↦ relaxedInteractionLoss hΩ hK f μ` on $L^2(\Omega)$ for fixed $\mu$. -/
theorem convexOn_relaxedInteractionLoss_left {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    ConvexOn ℝ Set.univ (fun f ↦ relaxedInteractionLoss hΩ hK f μ) := by
  refine ⟨convex_univ, fun f₁ _ f₂ _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_relaxedInteractionLoss_uncurry hΩ hK).2
    (mem_univ (f₁, μ)) (mem_univ (f₂, μ)) ha hb hab
  have hsmul : a • (f₁, μ) + b • (f₂, μ) = (a • f₁ + b • f₂, μ) := by ext <;> simp [← add_smul, hab]
  rwa [hsmul] at h

/-- Convexity of `μ ↦ relaxedInteractionLoss hΩ hK f μ` on $\mathcal{M}(K)$ for fixed $f$. -/
theorem convexOn_relaxedInteractionLoss_right {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ConvexOn ℝ Set.univ (fun μ ↦ relaxedInteractionLoss hΩ hK f μ) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_relaxedInteractionLoss_uncurry hΩ hK).2
    (mem_univ (f, μ₁)) (mem_univ (f, μ₂)) ha hb hab
  have hsmul : a • (f, μ₁) + b • (f, μ₂) = (f, a • μ₁ + b • μ₂) := by ext <;> simp [← add_smul, hab]
  rwa [hsmul] at h

/-- Joint weak $\times$ weak-$*$ continuity of `relaxedInteractionLoss` on
`weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R` along `(toWeakSpace ℝ _).symm` and
`weakStarToRadon K`. -/
theorem continuousOn_relaxedInteractionLoss_weak_prod {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (hK : IsCompact K) (C R : ℝ) :
    ContinuousOn
      (fun p : WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ×
          WeakDual ℝ C(K, ℝ) ↦
        relaxedInteractionLoss hΩ hK
          ((toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm p.1)
          (weakStarToRadon K p.2))
      (weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R) := by
  have hphys := (continuousOn_poissonDirichletL2Op_weak hΩ C).comp
    (continuous_fst.continuousOn (s := weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R))
    fun _ hp ↦ hp.1
  have hsyn := (continuousOn_relaxedReLUPredictorL2_weakStar Ω hΩ.isBounded K R).comp
    (continuous_snd.continuousOn (s := weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R))
    fun _ hp ↦ hp.2
  exact ((hphys.sub hsyn).norm).pow 2

end RelaxedInteractionLoss

/-! ### 2. Coupled Relaxed HYCO Payoffs, Exact Potential Game Structure, and Atomic Comparison -/

section CoupledRelaxedHYCOGame

/-- Coupled physical player objective in the relaxed HYCO Poisson–measure game:
$\mathcal{L}_1(f, \mu) := \frac{\beta}{M} \sum_{i=1}^M \|((-\Delta)^{-1} f)(x_i) - u^\star_i\|^2 +
\|(-\Delta)^{-1} f - \tilde{u}_\mu\|_{L^2(\Omega)}^2$. -/
def relaxedHYCOPlayer1Loss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (β : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) : ℝ :=
  (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
    relaxedInteractionLoss hΩ hK f μ

theorem relaxedHYCOPlayer1Loss_def {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (β : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar = fun f μ ↦
      (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
        relaxedInteractionLoss hΩ hK f μ := by rfl

@[simp, grind =]
theorem relaxedHYCOPlayer1Loss_apply {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (β : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ =
      (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
        relaxedInteractionLoss hΩ hK f μ := by rfl

/-- Coupled synthetic player objective in the relaxed HYCO Poisson–measure game:
$\mathcal{L}_2(f, \mu) := \lambda \|\mu\|_{TV} + \frac{\alpha}{M} \sum_{i=1}^M
\|\tilde{u}_\mu(x_i) - u^\star_i\|^2 + \|(-\Delta)^{-1} f - \tilde{u}_\mu\|_{L^2(\Omega)}^2$. -/
def relaxedHYCOPlayer2Loss {d M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) : ℝ :=
  lam * ‖μ‖ + (α / (M : ℝ)) *
      ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
    relaxedInteractionLoss hΩ hK f μ

theorem relaxedHYCOPlayer2Loss_def {d M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar = fun f μ ↦
      lam * ‖μ‖ + (α / (M : ℝ)) *
        ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
        relaxedInteractionLoss hΩ hK f μ := by rfl

@[simp, grind =]
theorem relaxedHYCOPlayer2Loss_apply {d M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ =
      lam * ‖μ‖ + (α / (M : ℝ)) *
        ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
        relaxedInteractionLoss hΩ hK f μ := by rfl

/-- Joint potential functional for the relaxed HYCO Poisson–measure game:
$\mathcal{L}(f, \mu) := \lambda \|\mu\|_{TV} + \frac{\alpha}{M} \sum_{i=1}^M
\|\tilde{u}_\mu(x_i) - u^\star_i\|^2 + \frac{\beta}{M} \sum_{i=1}^M
\|((-\Delta)^{-1} f)(x_i) - u^\star_i\|^2 +
\|(-\Delta)^{-1} f - \tilde{u}_\mu\|_{L^2(\Omega)}^2$. -/
def relaxedHYCOJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) : ℝ :=
  lam * ‖μ‖ + (α / (M : ℝ)) *
      ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
    (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
    relaxedInteractionLoss hΩ hK f μ

theorem relaxedHYCOJointLoss_def {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar = fun f μ ↦
      lam * ‖μ‖ + (α / (M : ℝ)) *
          ∑ i : Fin M,
            ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
        (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
        relaxedInteractionLoss hΩ hK f μ := by rfl

@[simp, grind =]
theorem relaxedHYCOJointLoss_apply {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ =
      lam * ‖μ‖ + (α / (M : ℝ)) *
          ∑ i : Fin M,
            ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
        (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
        relaxedInteractionLoss hΩ hK f μ := by rfl

/-- For $\beta \ge 0$, `relaxedHYCOPlayer1Loss` is nonnegative everywhere. -/
theorem relaxedHYCOPlayer1Loss_nonneg {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) {β : ℝ} (hβ : 0 ≤ β)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    0 ≤ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ :=
  add_nonneg
    (mul_nonneg (div_nonneg hβ (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (relaxedInteractionLoss_nonneg hΩ hK f μ)

/-- For $\alpha \ge 0$ and $\lambda \ge 0$, `relaxedHYCOPlayer2Loss` is nonnegative everywhere. -/
theorem relaxedHYCOPlayer2Loss_nonneg {d M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    0 ≤ relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ :=
  add_nonneg
    (add_nonneg (mul_nonneg hlam (norm_nonneg μ))
      (mul_nonneg (div_nonneg hα (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (relaxedInteractionLoss_nonneg hΩ hK f μ)

/-- For $\alpha, \beta, \lambda \ge 0$, `relaxedHYCOJointLoss` is nonnegative everywhere. -/
theorem relaxedHYCOJointLoss_nonneg {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    0 ≤ relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ :=
  add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg hlam (norm_nonneg μ))
        (mul_nonneg (div_nonneg hα (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (mul_nonneg (div_nonneg hβ (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (relaxedInteractionLoss_nonneg hΩ hK f μ)

/-- Unconditional bridge from `relaxedHYCOPlayer1Loss` to `hycoPlayer1Loss` instantiated with
`poissonPhysicalLoss` and `relaxedInteractionLoss`. -/
theorem relaxedHYCOPlayer1Loss_eq_hycoPlayer1Loss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (β : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ =
      hycoPlayer1Loss β (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f := by
  simp only [relaxedHYCOPlayer1Loss_apply, hycoPlayer1Loss_apply, poissonPhysicalLoss_apply,
    div_eq_mul_inv, mul_assoc]

/-- At unit synthetic data weight $\alpha = 1$, `relaxedHYCOPlayer2Loss` coincides identically with
`hycoPlayer2Loss 1` instantiated with `relaxedSyntheticLoss` and `relaxedInteractionLoss`. -/
theorem relaxedHYCOPlayer2Loss_one_eq_hycoPlayer2Loss {d M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer2Loss hΩ hK 1 lam xObs uStar f μ =
      hycoPlayer2Loss 1
        (relaxedSyntheticLoss K lam (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f := by
  simp only [relaxedHYCOPlayer2Loss_apply, hycoPlayer2Loss_apply, relaxedSyntheticLoss_apply,
    one_div, one_mul]

/-- For $\alpha \neq 0$, `relaxedHYCOPlayer2Loss` equals `hycoPlayer2Loss α` with rescaled
regularization parameter $\lambda / \alpha$ in `relaxedSyntheticLoss`. -/
theorem relaxedHYCOPlayer2Loss_eq_hycoPlayer2Loss_of_ne_zero {d M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) {α : ℝ} (hα : α ≠ 0) (lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ =
      hycoPlayer2Loss α
        (relaxedSyntheticLoss K (lam / α) (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f := by
  rw [relaxedHYCOPlayer2Loss_apply, hycoPlayer2Loss_apply, relaxedSyntheticLoss_apply, mul_add,
    ← mul_assoc, mul_div_cancel₀ lam hα, ← mul_assoc, ← div_eq_mul_inv]

/-- Converse scaling identity: `hycoPlayer2Loss α (relaxedSyntheticLoss K lam ...)` coincides
unconditionally with `relaxedHYCOPlayer2Loss` at regularization weight $\alpha \lambda$. -/
theorem hycoPlayer2Loss_relaxedSyntheticLoss_eq {d M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    hycoPlayer2Loss α
        (relaxedSyntheticLoss K lam (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f =
      relaxedHYCOPlayer2Loss hΩ hK α (α * lam) xObs uStar f μ := by
  simp only [hycoPlayer2Loss_apply, relaxedSyntheticLoss_apply, relaxedHYCOPlayer2Loss_apply,
    mul_add, ← mul_assoc, div_eq_mul_inv]

/-- Unconditional bridge from `relaxedHYCOJointLoss` to `hycoJointLoss`. -/
theorem relaxedHYCOJointLoss_eq_hycoJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ =
      hycoJointLoss 1 β
        (fun ν ↦ lam * ‖ν‖ + (α / (M : ℝ)) *
          ∑ i : Fin M,
            ‖relaxedReLUPredictor K ν (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2)
        (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f := by
  simp only [relaxedHYCOJointLoss_apply, hycoJointLoss_apply, poissonPhysicalLoss_apply, one_mul,
    div_eq_mul_inv, mul_assoc]

/-- Additive decomposition of `relaxedHYCOJointLoss` into $f$-independent terms and
`relaxedHYCOPlayer1Loss`. -/
theorem relaxedHYCOJointLoss_eq_add_player1Loss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ =
      (lam * ‖μ‖ + (α / (M : ℝ)) *
        ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2) +
        relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ := by
  simp only [relaxedHYCOJointLoss_apply, relaxedHYCOPlayer1Loss_apply]; ring

/-- Additive decomposition of `relaxedHYCOJointLoss` into $\mu$-independent terms and
`relaxedHYCOPlayer2Loss`. -/
theorem relaxedHYCOJointLoss_eq_add_player2Loss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ =
      (β / (M : ℝ)) * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 +
        relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ := by
  simp only [relaxedHYCOJointLoss_apply, relaxedHYCOPlayer2Loss_apply]; ring

/-- Unilateral physical deviation identity: varying $f \to f'$ at fixed $\mu$ changes
`relaxedHYCOPlayer1Loss` and `relaxedHYCOJointLoss` identically for all $\alpha, \beta, \lambda$. -/
theorem relaxedHYCOPlayer1Loss_sub_eq_jointLoss_sub {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f f' : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f' μ -
        relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ =
      relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f' μ -
        relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ := by
  simp only [relaxedHYCOPlayer1Loss_apply, relaxedHYCOJointLoss_apply]; ring

/-- Unilateral synthetic deviation identity: varying $\mu \to \mu'$ at fixed $f$ changes
`relaxedHYCOPlayer2Loss` and `relaxedHYCOJointLoss` identically for all $\alpha, \beta, \lambda$. -/
theorem relaxedHYCOPlayer2Loss_sub_eq_jointLoss_sub {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ μ' : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ' -
        relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ =
      relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ' -
        relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ := by
  simp only [relaxedHYCOPlayer2Loss_apply, relaxedHYCOJointLoss_apply]; ring

/-- Partial Fréchet derivative equality $\partial_f \mathcal{L}(f, \mu) =
\partial_f \mathcal{L}_1(f, \mu)$ on $L^2(\Omega)$. -/
theorem fderiv_relaxedHYCOJointLoss_left_eq {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    fderiv ℝ (fun f' ↦ relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f' μ) f =
      fderiv ℝ (fun f' ↦ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f' μ) f := by
  have hfun := funext fun f' ↦
    relaxedHYCOJointLoss_eq_add_player1Loss hd hd3 hΩ hK α β lam xObs uStar f' μ
  rw [hfun, fderiv_const_add]

/-- Partial Fréchet derivative equality $\partial_\mu \mathcal{L}(f, \mu) =
\partial_\mu \mathcal{L}_2(f, \mu)$ on $\mathcal{M}(K)$. -/
theorem fderiv_relaxedHYCOJointLoss_right_eq {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    fderiv ℝ (fun μ' ↦ relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ') μ =
      fderiv ℝ (fun μ' ↦ relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ') μ := by
  have hfun := funext fun μ' ↦
    relaxedHYCOJointLoss_eq_add_player2Loss hd hd3 hΩ hK α β lam xObs uStar f μ'
  rw [hfun, fderiv_const_add]

/-- Unconstrained Monderer–Shapley exact potentiality of the negated relaxed HYCO joint loss for
all $\alpha, \beta, \lambda \in \mathbb{R}$. -/
theorem isExactPotential_neg_relaxedHYCOJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    GameTheory.IsExactPotential
      (twoPlayerNegCostProfile
        (relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar)
        (relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar))
      (fun x ↦ -relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar (x 0) (x 1)) := by
  let Lsyn : MeasureTheory.RadonSignedMeasure K → ℝ := fun ν ↦ lam * ‖ν‖ + (α / (M : ℝ)) *
    ∑ i : Fin M, ‖relaxedReLUPredictor K ν (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2
  have hp1 : relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar =
      fun f μ ↦ hycoPlayer1Loss β (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f :=
    funext fun f ↦ funext fun μ ↦
      relaxedHYCOPlayer1Loss_eq_hycoPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ
  have hp2 : relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar =
      fun f μ ↦ hycoPlayer2Loss 1 Lsyn (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) μ f :=
    funext fun _ ↦ funext fun _ ↦ by
      simp [relaxedHYCOPlayer2Loss_apply, hycoPlayer2Loss_apply, Lsyn]
  have hpJ : (fun x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type)
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (fun _ ↦ MeasureTheory.RadonSignedMeasure K) i ↦
        -relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar (x 0) (x 1)) =
      fun x ↦ -hycoJointLoss 1 β Lsyn (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) (x 1) (x 0) :=
    funext fun x ↦ congrArg Neg.neg
      (relaxedHYCOJointLoss_eq_hycoJointLoss hd hd3 hΩ hK α β lam xObs uStar (x 0) (x 1))
  rw [hp1, hp2, hpJ]
  exact isExactPotential_neg_hycoJointLoss 1 β Lsyn (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
    (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν)

/-- Constrained Monderer–Shapley exact potentiality of the negated relaxed HYCO joint loss on
$\mathcal{B}_C \times \mathcal{A}_R$ for all $\alpha, \beta, \lambda, C, R \in \mathbb{R}$. -/
theorem isExactPotentialOn_neg_relaxedHYCOJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α β lam C R : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    GameTheory.IsExactPotentialOn
      (twoPlayerStrategySets (poissonSourceBall Ω C) (radonTVBall K R))
      (twoPlayerNegCostProfile
        (relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar)
        (relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar))
      (fun x ↦ -relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar (x 0) (x 1)) := by
  rw [GameTheory.isExactPotentialOn_iff]; intro x _ i y _
  exact GameTheory.isExactPotential_iff.mp
    (isExactPotential_neg_relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar) x i y

/-- Every global minimizer $(f^\star, \mu^\star) \in \mathcal{B}_C \times \mathcal{A}_R$ of
`relaxedHYCOJointLoss` is a constrained pure Nash equilibrium in `(f, μ)` minimization order. -/
theorem isMinNashEquilibriumOn_of_isMinOn_relaxedHYCOJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) {α β lam C R : ℝ}
    {xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))} {uStar : Fin M → ℝ}
    {fStar : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {μStar : MeasureTheory.RadonSignedMeasure K}
    (hmem : (fStar, μStar) ∈ poissonSourceBall Ω C ×ˢ radonTVBall K R)
    (hmin : IsMinOn (Function.uncurry (relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar))
      (poissonSourceBall Ω C ×ˢ radonTVBall K R) (fStar, μStar)) :
    IsMinNashEquilibriumOn (poissonSourceBall Ω C) (radonTVBall K R)
      (relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar)
      (relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar) fStar μStar := by
  rw [isMinNashEquilibriumOn_iff]
  refine ⟨hmem.1, hmem.2, fun f hf ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hle := isMinOn_iff.mp hmin (f, μStar) ⟨hf, hmem.2⟩
    dsimp only [Function.uncurry] at hle
    linarith [relaxedHYCOPlayer1Loss_sub_eq_jointLoss_sub hd hd3 hΩ hK α β lam xObs uStar
      fStar f μStar]
  · have hle := isMinOn_iff.mp hmin (fStar, μ) ⟨hmem.1, hμ⟩
    dsimp only [Function.uncurry] at hle
    linarith [relaxedHYCOPlayer2Loss_sub_eq_jointLoss_sub hd hd3 hΩ hK α β lam xObs uStar
      fStar μStar μ]

/-- Every global minimizer $(\mu^\star, f^\star) \in \mathcal{A}_R \times \mathcal{B}_C$ of
`relaxedHYCOJointLoss` is a constrained HYCO pure Nash equilibrium (`IsHYCONashEquilibriumOn`). -/
theorem isHYCONashEquilibriumOn_of_isMinOn_relaxedHYCOJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) {α β lam C R : ℝ}
    {xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))} {uStar : Fin M → ℝ}
    {μStar : MeasureTheory.RadonSignedMeasure K}
    {fStar : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hmem : (μStar, fStar) ∈ radonTVBall K R ×ˢ poissonSourceBall Ω C)
    (hmin : IsMinOn
      (Function.uncurry fun μ f ↦ relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar f μ)
      (radonTVBall K R ×ˢ poissonSourceBall Ω C) (μStar, fStar)) :
    IsHYCONashEquilibriumOn (radonTVBall K R) (poissonSourceBall Ω C)
      (fun μ f ↦ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ)
      (fun μ f ↦ relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ) μStar fStar := by
  rw [isHYCONashEquilibriumOn_iff_isMinNashEquilibriumOn_swap]
  exact isMinNashEquilibriumOn_of_isMinOn_relaxedHYCOJointLoss hd hd3 hΩ hK
    ⟨hmem.2, hmem.1⟩ (isMinOn_iff.mpr fun p hp ↦ isMinOn_iff.mp hmin (p.2, p.1) ⟨hp.2, hp.1⟩)

/-- Finite-neuron synthetic player objective in the coupled Poisson–ReLU HYCO setting:
$\lambda \sum_{j=1}^P |w_j| + \frac{\alpha}{M} \sum_{i=1}^M \|u_{\mathrm{syn}}(x_i) - u^\star_i\|^2
+ \int_\Omega \|((-\Delta)^{-1} f)(x) - u_{\mathrm{syn}}(x)\|^2\,dx$. -/
def shallowHYCOPlayer2Loss {d P M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) : ℝ :=
  lam * (∑ j : Fin P, |w j|) + (α / (M : ℝ)) *
      ∑ i : Fin M, ‖shallowReLUNetwork w a b (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖poissonDirichletL2Op hΩ f x - shallowReLUNetwork w a b x‖ ^ 2

theorem shallowHYCOPlayer2Loss_def {d P M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    shallowHYCOPlayer2Loss hΩ α lam xObs uStar f w a b =
      lam * (∑ j : Fin P, |w j|) + (α / (M : ℝ)) *
          ∑ i : Fin M,
            ‖shallowReLUNetwork w a b (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖poissonDirichletL2Op hΩ f x - shallowReLUNetwork w a b x‖ ^ 2 := by rfl

@[simp, grind =]
theorem shallowHYCOPlayer2Loss_apply {d P M : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    shallowHYCOPlayer2Loss hΩ α lam xObs uStar f w a b =
      lam * (∑ j : Fin P, |w j|) + (α / (M : ℝ)) *
          ∑ i : Fin M,
            ‖shallowReLUNetwork w a b (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2 +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖poissonDirichletL2Op hΩ f x - shallowReLUNetwork w a b x‖ ^ 2 := by rfl

/-- Safeguard against integral totalization: for every source $f \in L^2(\Omega)$ and finite-neuron
shallow ReLU network $(w, a, b)$ on a bounded $C^{1,1}$ domain $\Omega$, the squared interaction
integrand $x \mapsto \|((-\Delta)^{-1} f)(x) - u_{\mathrm{syn}}(x)\|^2$ is Bochner integrable on
$\Omega$. -/
theorem integrableOn_sq_poissonDirichletL2Op_sub_shallowReLUNetwork {d P : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ) :
    IntegrableOn (fun x ↦ ‖poissonDirichletL2Op hΩ f x - shallowReLUNetwork w a b x‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  let K₀ : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    Set.range fun j : Fin P ↦ packNeuronParam (a j) (b j)
  have hK₀ : IsCompact K₀ := (Set.finite_range _).isCompact
  have hmem₀ : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K₀ := fun j ↦ ⟨j, rfl⟩
  let μ₀ := atomicNeuronMeasure K₀ w a b hmem₀
  let g := poissonDirichletL2Op hΩ f - relaxedReLUPredictorL2 Ω hΩ.isBounded K₀ hK₀ μ₀
  have hint_g : Integrable (fun x ↦ ‖g x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (L2.integrable_inner (𝕜 := ℝ) g g).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  refine hint_g.congr ?_
  filter_upwards [Lp.coeFn_sub (poissonDirichletL2Op hΩ f)
    (relaxedReLUPredictorL2 Ω hΩ.isBounded K₀ hK₀ μ₀),
    relaxedReLUPredictorL2_ae_eq Ω hΩ.isBounded K₀ hK₀ μ₀] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2, relaxedReLUPredictor_atomicNeuronMeasure]

/-- On `atomicNeuronMeasure K w a b hmem`, `relaxedInteractionLoss` equals the spatial
$L^2(\Omega)$ integral against `shallowReLUNetwork w a b`. -/
theorem relaxedInteractionLoss_atomicNeuronMeasure_eq {d P : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    relaxedInteractionLoss hΩ hK f (atomicNeuronMeasure K w a b hmem) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖poissonDirichletL2Op hΩ f x - shallowReLUNetwork w a b x‖ ^ 2 := by
  rw [relaxedInteractionLoss_eq_integral_l2Op hΩ hK f (atomicNeuronMeasure K w a b hmem)]
  simp_rw [relaxedReLUPredictor_atomicNeuronMeasure]

/-- Atomic finite-neuron relaxation inequality: for $\lambda \ge 0$ and all $\alpha \in \mathbb{R}$,
evaluating `relaxedHYCOPlayer2Loss` at `atomicNeuronMeasure K w a b hmem` never exceeds
`shallowHYCOPlayer2Loss`. -/
theorem relaxedHYCOPlayer2Loss_atomicNeuronMeasure_le {d P M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f (atomicNeuronMeasure K w a b hmem) ≤
      shallowHYCOPlayer2Loss hΩ α lam xObs uStar f w a b := by
  rw [relaxedHYCOPlayer2Loss_apply, shallowHYCOPlayer2Loss_apply,
    relaxedInteractionLoss_atomicNeuronMeasure_eq hΩ hK f w a b hmem]
  simp only [relaxedReLUPredictor_atomicNeuronMeasure]
  linarith [mul_le_mul_of_nonneg_left (norm_atomicNeuronMeasure_le K w a b hmem) hlam]

/-- Scaled-synthetic atomic finite-neuron relaxation inequality: for $\alpha \ge 0$ and
$\lambda \ge 0$, `hycoPlayer2Loss α (relaxedSyntheticLoss K lam ...)` on `atomicNeuronMeasure` is at
most $\alpha$ times `shallowSparsityRegLoss` plus the $L^2(\Omega)$ interaction integral. -/
theorem hycoPlayer2Loss_relaxedSyntheticLoss_atomicNeuronMeasure_le {d P M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K) :
    hycoPlayer2Loss α
        (relaxedSyntheticLoss K lam (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar)
        (fun ν g ↦ relaxedInteractionLoss hΩ hK g ν) (atomicNeuronMeasure K w a b hmem) f ≤
      α * shallowSparsityRegLoss lam (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar w a b +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖poissonDirichletL2Op hΩ f x - shallowReLUNetwork w a b x‖ ^ 2 := by
  rw [hycoPlayer2Loss_apply, relaxedInteractionLoss_atomicNeuronMeasure_eq hΩ hK f w a b hmem]
  linarith [mul_le_mul_of_nonneg_left (relaxedSyntheticLoss_atomicNeuronMeasure_le K hlam
    (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar w a b hmem) hα]

/-- Atomic finite-neuron exactness: when $j \mapsto (a_j, b_j)$ is injective,
`relaxedHYCOPlayer2Loss` on `atomicNeuronMeasure K w a b hmem` equals `shallowHYCOPlayer2Loss`. -/
theorem relaxedHYCOPlayer2Loss_atomicNeuronMeasure_eq_of_injective {d P M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (α lam : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : Fin P → ℝ) (a : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (hmem : ∀ j : Fin P, packNeuronParam (a j) (b j) ∈ K)
    (hinj : Function.Injective (fun j : Fin P ↦ packNeuronParam (a j) (b j))) :
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f (atomicNeuronMeasure K w a b hmem) =
      shallowHYCOPlayer2Loss hΩ α lam xObs uStar f w a b := by
  rw [relaxedHYCOPlayer2Loss_apply, shallowHYCOPlayer2Loss_apply,
    relaxedInteractionLoss_atomicNeuronMeasure_eq hΩ hK f w a b hmem,
    norm_atomicNeuronMeasure_eq_of_injective K w a b hmem hinj]
  simp only [relaxedReLUPredictor_atomicNeuronMeasure]

end CoupledRelaxedHYCOGame

/-! ### 3. Convexity, Weak / Weak-$*$ Semicontinuity, and Pure Nash Equilibrium Existence -/

section RelaxedHYCONashExistence

/-- For $\beta \ge 0$, `f ↦ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ` is convex on
$L^2(\Omega)$ for every fixed $\mu \in \mathcal{M}(K)$. -/
theorem convexOn_relaxedHYCOPlayer1Loss_left {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) {β : ℝ} (hβ : 0 ≤ β)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (μ : MeasureTheory.RadonSignedMeasure K) :
    ConvexOn ℝ Set.univ (fun f ↦ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ) := by
  refine (((convexOn_poissonPhysicalLoss hd hd3 hΩ xObs uStar).smul hβ).add
    (convexOn_relaxedInteractionLoss_left hΩ hK μ)).congr fun f _ ↦ ?_
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [relaxedHYCOPlayer1Loss_eq_hycoPlayer1Loss, hycoPlayer1Loss_apply]

/-- For $\alpha, \lambda \ge 0$, `μ ↦ relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ` is convex
on $\mathcal{M}(K)$ for every fixed $f \in L^2(\Omega)$. -/
theorem convexOn_relaxedHYCOPlayer2Loss_right {d M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ConvexOn ℝ Set.univ (fun μ ↦ relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ) := by
  let xObsE : Fin M → EuclideanSpace ℝ (Fin d) := fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))
  have hnorm_conv : ConvexOn ℝ Set.univ (fun μ : MeasureTheory.RadonSignedMeasure K ↦ lam * ‖μ‖) :=
    by simpa only [Pi.smul_def, smul_eq_mul] using
      (convexOn_univ_norm (E := MeasureTheory.RadonSignedMeasure K)).smul hlam
  have hdata_conv : ConvexOn ℝ Set.univ
      (fun μ : MeasureTheory.RadonSignedMeasure K ↦
        (α / (M : ℝ)) * ∑ i : Fin M, ‖relaxedReLUPredictor K μ (xObsE i) - uStar i‖ ^ 2) :=
    ((convexOn_relaxedSyntheticLoss hK le_rfl xObsE uStar).smul hα).congr fun μ _ ↦ by
      simp [relaxedSyntheticLoss_apply, div_eq_mul_inv, mul_assoc]
  exact (hnorm_conv.add hdata_conv).add (convexOn_relaxedInteractionLoss_right hΩ hK f)

/-- Joint weak $\times$ weak-$*$ continuity of `relaxedHYCOPlayer1Loss` on
`weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R` in dimensions $1 \le d \le 3$. -/
theorem continuousOn_relaxedHYCOPlayer1Loss_weak_prod {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (hK : IsCompact K) (β : ℝ)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) (C R : ℝ) :
    ContinuousOn
      (fun p : WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ×
          WeakDual ℝ C(K, ℝ) ↦
        relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar
          ((toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm p.1)
          (weakStarToRadon K p.2))
      (weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R) := by
  have hphy := (continuousOn_const (c := β)).mul
    ((continuousOn_poissonPhysicalLoss_weak hd hd3 hΩ xObs uStar C).comp
      (continuous_fst.continuousOn (s := weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R))
      fun _ hp ↦ hp.1)
  refine (hphy.add (continuousOn_relaxedInteractionLoss_weak_prod hΩ K hK C R)).congr fun p _ ↦ ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rw [relaxedHYCOPlayer1Loss_eq_hycoPlayer1Loss, hycoPlayer1Loss_apply]

/-- Joint sequential lower semicontinuity of `relaxedHYCOPlayer2Loss` on
`weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R` for $\lambda \ge 0$ and all
$\alpha \in \mathbb{R}$. -/
theorem seqLowerSemicontinuousOn_relaxedHYCOPlayer2Loss_weak_prod {d M : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) [CompactSpace K] (hK : IsCompact K)
    (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) (C R : ℝ) :
    SeqLowerSemicontinuousOn
      (fun p : WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ×
          WeakDual ℝ C(K, ℝ) ↦
        relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar
          ((toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm p.1)
          (weakStarToRadon K p.2))
      (weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R) := by
  let S := weakPoissonSourceBall Ω C ×ˢ weakStarDualBall K R
  have htv_lsc : SeqLowerSemicontinuousOn
      (fun p : WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ×
          WeakDual ℝ C(K, ℝ) ↦ lam * ‖weakStarToRadon K p.2‖) S :=
    (LowerSemicontinuousOn.seqLowerSemicontinuousOn
      (((lowerSemicontinuous_norm_weakStarToRadon K).comp continuous_snd).lowerSemicontinuousOn
        (s := S))).const_mul hlam
  have hemp_cont : Continuous
      (fun p : WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ×
          WeakDual ℝ C(K, ℝ) ↦
        (α / (M : ℝ)) * ∑ i : Fin M,
          ‖relaxedReLUPredictor K (weakStarToRadon K p.2)
            (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2) :=
    continuous_const.mul (continuous_sum_finset_apply _ fun i _ ↦
      ((((continuous_relaxedReLUPredictor_weakStar K
        (xObs i : EuclideanSpace ℝ (Fin d))).comp continuous_snd).sub
        continuous_const).norm).pow 2)
  exact (htv_lsc.add (ContinuousOn.seqLowerSemicontinuousOn hemp_cont.continuousOn)).add
    (ContinuousOn.seqLowerSemicontinuousOn
      (continuousOn_relaxedInteractionLoss_weak_prod hΩ K hK C R))

private lemma locallyConvexSpace_weakDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : LocallyConvexSpace ℝ (WeakDual ℝ E) := by
  let evalLM : WeakDual ℝ E →ₗ[ℝ] (E → ℝ) :=
    ⟨⟨fun φ x ↦ φ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact (⟨le_antisymm
    (continuous_id_iff_le.mp (continuous_induced_rng.mpr WeakDual.coeFn_continuous))
    (continuous_id_iff_le.mp (WeakDual.continuous_of_continuous_eval fun y ↦
      (continuous_apply y).comp (@continuous_induced_dom _ _ evalLM Pi.topologicalSpace)))⟩ :
    IsInducing evalLM).locallyConvexSpace

private lemma locallyConvexSpace_weakSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : LocallyConvexSpace ℝ (WeakSpace ℝ E) := by
  let evalLM : WeakSpace ℝ E →ₗ[ℝ] (StrongDual ℝ E → ℝ) :=
    ⟨⟨fun w ℓ ↦ (topDualPairing ℝ E).flip w ℓ, fun _ _ ↦ by ext ℓ; exact map_add ℓ _ _⟩,
      fun c w ↦ by ext ℓ; exact map_smul ℓ c _⟩
  exact (⟨le_antisymm
    (continuous_id_iff_le.mp (continuous_induced_rng.mpr
      (WeakBilin.coeFn_continuous (topDualPairing ℝ E).flip)))
    (continuous_id_iff_le.mp (WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ E).flip
      fun ℓ ↦ (continuous_apply ℓ).comp
        (@continuous_induced_dom _ _ evalLM Pi.topologicalSpace)))⟩ :
    IsInducing evalLM).locallyConvexSpace

/-- Pure Nash equilibrium existence for the relaxed HYCO Poisson–measure game on
$\mathcal{B}_C \times \mathcal{A}_R$ in standard minimization variable order $(f^\star, \mu^\star)$
for bounded $C^{1,1}$ domains $\Omega \subset \mathbb{R}^d$ ($1 \le d \le 3$) and compact neuron
parameter domains $K \subset \mathbb{R}^{d+1}$. -/
theorem exists_relaxedHYCO_isMinNashEquilibriumOn {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α β lam C R : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    ∃ fStar μStar,
      IsMinNashEquilibriumOn (poissonSourceBall Ω C) (radonTVBall K R)
        (relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar)
        (relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar) fStar μStar := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : LocallyConvexSpace ℝ (WeakSpace ℝ (Lp ℝ 2 ν)) := locallyConvexSpace_weakSpace
  have : LocallyConvexSpace ℝ (WeakDual ℝ C(K, ℝ)) := locallyConvexSpace_weakDual
  let S₁ : Set (WeakSpace ℝ (Lp ℝ 2 ν)) := weakPoissonSourceBall Ω C
  let S₂ : Set (WeakDual ℝ C(K, ℝ)) := weakStarDualBall K R
  let J₁ : WeakSpace ℝ (Lp ℝ 2 ν) → WeakDual ℝ C(K, ℝ) → ℝ := fun w φ ↦
    relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar
      ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm w) (weakStarToRadon K φ)
  let J₂ : WeakSpace ℝ (Lp ℝ 2 ν) → WeakDual ℝ C(K, ℝ) → ℝ := fun w φ ↦
    relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar
      ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm w) (weakStarToRadon K φ)
  have hJ₁_conv : ∀ φ ∈ S₂, ConvexOn ℝ S₁ (fun w ↦ J₁ w φ) := fun φ _ ↦
    ((convexOn_relaxedHYCOPlayer1Loss_left hd hd3 hΩ hK hβ xObs uStar
      (weakStarToRadon K φ)).comp_linearMap
      (toWeakSpace ℝ (Lp ℝ 2 ν)).symm.toLinearMap).subset
      (subset_univ S₁) (convex_weakPoissonSourceBall Ω C)
  have hJ₂_conv : ∀ w ∈ S₁, ConvexOn ℝ S₂ (fun φ ↦ J₂ w φ) := fun w _ ↦
    ((convexOn_relaxedHYCOPlayer2Loss_right hΩ hK hα hlam xObs uStar
      ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm w)).comp_linearMap (weakStarToRadon K)).subset
      (subset_univ S₂) (convex_weakStarDualBall K R)
  have hJ₁_cont_prod : ContinuousOn (Function.uncurry J₁) (S₁ ×ˢ S₂) :=
    continuousOn_relaxedHYCOPlayer1Loss_weak_prod hd hd3 hΩ K hK β xObs uStar C R
  have hJ₁_cont : ∀ w ∈ S₁, ContinuousOn (fun φ ↦ J₁ w φ) S₂ := fun w hw ↦
    (hJ₁_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hφ ↦ ⟨hw, hφ⟩).congr fun _ _ ↦ rfl
  have hJ₂_cont : ∀ φ ∈ S₂, ContinuousOn (fun w ↦ J₂ w φ) S₁ := fun φ hφ ↦ by
    let cφ : ℝ := lam * ‖weakStarToRadon K φ‖ + (α / (M : ℝ)) * ∑ i : Fin M,
      ‖relaxedReLUPredictor K (weakStarToRadon K φ)
        (xObs i : EuclideanSpace ℝ (Fin d)) - uStar i‖ ^ 2
    have hint := (continuousOn_relaxedInteractionLoss_weak_prod hΩ K hK C R).comp
      ((continuous_id (X := WeakSpace ℝ (Lp ℝ 2 ν))).prodMk continuous_const).continuousOn
      (s := S₁) fun _ hw ↦ ⟨hw, hφ⟩
    refine ((continuousOn_const (c := cφ)).add hint).congr fun w _ ↦ ?_
    dsimp only [J₂, cφ, Pi.add_apply, Function.comp_apply, id_eq]
    rw [relaxedHYCOPlayer2Loss_apply]
  obtain ⟨wStar, φStar, hwStar, hφStar, hmin₁, hmin₂⟩ :=
    exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn
      (nonempty_weakPoissonSourceBall Ω hC) (convex_weakPoissonSourceBall Ω C)
      (isCompact_weakPoissonSourceBall Ω C) (metrizableSpace_weakPoissonSourceBall Ω C)
      (nonempty_weakStarDualBall K hR) (convex_weakStarDualBall K R)
      (isCompact_weakStarDualBall K R) (metrizableSpace_weakStarDualBall K R)
      hJ₁_conv hJ₂_conv (ContinuousOn.seqLowerSemicontinuousOn hJ₁_cont_prod)
      (seqLowerSemicontinuousOn_relaxedHYCOPlayer2Loss_weak_prod hΩ K hK α hlam xObs uStar C R)
      hJ₁_cont hJ₂_cont
  refine ⟨(toWeakSpace ℝ (Lp ℝ 2 ν)).symm wStar, weakStarToRadon K φStar, ?_⟩
  rw [isMinNashEquilibriumOn_iff]
  refine ⟨mem_poissonSourceBall_iff.mpr (mem_weakPoissonSourceBall_iff.mp hwStar),
    (mem_weakStarDualBall_iff_weakStarToRadon K R φStar).mp hφStar, fun f hf ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hwf : toWeakSpace ℝ (Lp ℝ 2 ν) f ∈ S₁ := by
      rw [mem_weakPoissonSourceBall_iff, LinearEquiv.symm_apply_apply]
      exact mem_poissonSourceBall_iff.mp hf
    simpa only [J₁, LinearEquiv.symm_apply_apply] using hmin₁ (toWeakSpace ℝ (Lp ℝ 2 ν) f) hwf
  · simpa only [J₂, weakStarToRadon_radonToWeakStar] using
      hmin₂ (radonToWeakStar K μ) ((mem_radonTVBall_iff_radonToWeakStar K R μ).mp hμ)

/-- Pure Nash equilibrium existence for the relaxed HYCO Poisson–measure game in the HYCO
parameter ordering $(\mu^\star, f^\star) \in \mathcal{A}_R \times \mathcal{B}_C$
(`IsHYCONashEquilibriumOn`). -/
theorem exists_relaxedHYCO_isHYCONashEquilibriumOn {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α β lam C R : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    ∃ μStar fStar,
      IsHYCONashEquilibriumOn (radonTVBall K R) (poissonSourceBall Ω C)
        (fun μ f ↦ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ)
        (fun μ f ↦ relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar f μ) μStar fStar := by
  obtain ⟨fStar, μStar, hNash⟩ :=
    exists_relaxedHYCO_isMinNashEquilibriumOn hd hd3 hΩ hK hα hβ hlam hC hR xObs uStar
  exact ⟨μStar, fStar, isMinNashEquilibriumOn_iff_isHYCONashEquilibriumOn_swap.mp hNash⟩

/-- Pure Nash equilibrium existence when Player 2 minimizes the abstract coupled HYCO objective
`hycoPlayer2Loss α (relaxedSyntheticLoss K lam ...)` on $\mathcal{A}_R \times \mathcal{B}_C$. -/
theorem exists_relaxedHYCO_scaledSynthetic_isHYCONashEquilibriumOn {d M : ℕ}
    (hd : 0 < d) (hd3 : d ≤ 3) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {α β lam C R : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    ∃ μStar fStar,
      IsHYCONashEquilibriumOn (radonTVBall K R) (poissonSourceBall Ω C)
        (hycoPlayer1Loss β (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
          (fun μ f ↦ relaxedInteractionLoss hΩ hK f μ))
        (hycoPlayer2Loss α
          (relaxedSyntheticLoss K lam (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar)
          (fun μ f ↦ relaxedInteractionLoss hΩ hK f μ))
        μStar fStar := by
  obtain ⟨μStar, fStar, hNash⟩ :=
    exists_relaxedHYCO_isHYCONashEquilibriumOn hd hd3 hΩ hK hα hβ (mul_nonneg hα hlam) hC hR
      xObs uStar
  have hp1 : (fun μ f ↦ relaxedHYCOPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ) =
      hycoPlayer1Loss β (poissonPhysicalLoss hd hd3 hΩ xObs uStar)
        (fun μ f ↦ relaxedInteractionLoss hΩ hK f μ) :=
    funext fun μ ↦ funext fun f ↦
      relaxedHYCOPlayer1Loss_eq_hycoPlayer1Loss hd hd3 hΩ hK β xObs uStar f μ
  have hp2 : (fun μ f ↦ relaxedHYCOPlayer2Loss hΩ hK α (α * lam) xObs uStar f μ) =
      hycoPlayer2Loss α
        (relaxedSyntheticLoss K lam (fun i ↦ (xObs i : EuclideanSpace ℝ (Fin d))) uStar)
        (fun μ f ↦ relaxedInteractionLoss hΩ hK f μ) :=
    funext fun μ ↦ funext fun f ↦
      (hycoPlayer2Loss_relaxedSyntheticLoss_eq hΩ hK α lam xObs uStar f μ).symm
  exact ⟨μStar, fStar, hp1 ▸ hp2 ▸ hNash⟩

/-- Existence of a global joint minimizer of the potential `relaxedHYCOJointLoss` on
$\mathcal{B}_C \times \mathcal{A}_R$ in dimensions $1 \le d \le 3$ for $\lambda, C, R \ge 0$ and
all $\alpha, \beta \in \mathbb{R}$. -/
theorem exists_isMinOn_relaxedHYCOJointLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (α β : ℝ) {lam C R : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    ∃ fStar μStar,
      (fStar, μStar) ∈ poissonSourceBall Ω C ×ˢ radonTVBall K R ∧
        IsMinOn (Function.uncurry (relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar))
          (poissonSourceBall Ω C ×ˢ radonTVBall K R) (fStar, μStar) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let S₁ := weakPoissonSourceBall Ω C
  let S₂ := weakStarDualBall K R
  have _ : MetrizableSpace S₁ := metrizableSpace_weakPoissonSourceBall Ω C
  have _ : MetrizableSpace S₂ := metrizableSpace_weakStarDualBall K R
  have _ : FirstCountableTopology (S₁ ×ˢ S₂) :=
    (Homeomorph.Set.prod S₁ S₂).isInducing.firstCountableTopology
  let J : WeakSpace ℝ (Lp ℝ 2 ν) × WeakDual ℝ C(K, ℝ) → ℝ := fun p ↦
    relaxedHYCOJointLoss hd hd3 hΩ hK α β lam xObs uStar
      ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm p.1) (weakStarToRadon K p.2)
  have hphy_cont : ContinuousOn
      (fun p : WeakSpace ℝ (Lp ℝ 2 ν) × WeakDual ℝ C(K, ℝ) ↦
        (β / (M : ℝ)) * ∑ i : Fin M,
          ‖poissonDirichletContOp hd hd3 hΩ
            ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm p.1) (xObs i) - uStar i‖ ^ 2)
      (S₁ ×ˢ S₂) := by
    refine ((continuousOn_const (c := β)).mul
      ((continuousOn_poissonPhysicalLoss_weak hd hd3 hΩ xObs uStar C).comp
        continuous_fst.continuousOn (s := S₁ ×ˢ S₂) fun _ hp ↦ hp.1)).congr fun p _ ↦ ?_
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [poissonPhysicalLoss_apply, div_eq_mul_inv, mul_assoc]
  have hseq_lsc : SeqLowerSemicontinuousOn J (S₁ ×ˢ S₂) := by
    have hadd := (ContinuousOn.seqLowerSemicontinuousOn hphy_cont).add
      (seqLowerSemicontinuousOn_relaxedHYCOPlayer2Loss_weak_prod hΩ K hK α hlam xObs uStar C R)
    intro u p hu hp hut y hy
    have heq : ∀ q : WeakSpace ℝ (Lp ℝ 2 ν) × WeakDual ℝ C(K, ℝ), J q =
        (β / (M : ℝ)) * (∑ i : Fin M,
          ‖poissonDirichletContOp hd hd3 hΩ
            ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm q.1) (xObs i) - uStar i‖ ^ 2) +
        relaxedHYCOPlayer2Loss hΩ hK α lam xObs uStar
          ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm q.1) (weakStarToRadon K q.2) :=
      fun q ↦ relaxedHYCOJointLoss_eq_add_player2Loss hd hd3 hΩ hK α β lam xObs uStar _ _
    rw [heq p] at hy
    refine (hadd u p hu hp hut y hy).mono fun n hn ↦ ?_
    dsimp only at hn; rwa [← heq (u n)] at hn
  obtain ⟨⟨wStar, φStar⟩, ⟨hwStar, hφStar⟩, hmin⟩ :=
    ((lowerSemicontinuousOn_iff_seqLowerSemicontinuousOn (S := S₁ ×ˢ S₂)).mpr
      hseq_lsc).exists_isMinOn
      ((nonempty_weakPoissonSourceBall Ω hC).prod (nonempty_weakStarDualBall K hR))
      ((isCompact_weakPoissonSourceBall Ω C).prod (isCompact_weakStarDualBall K R))
  refine ⟨(toWeakSpace ℝ (Lp ℝ 2 ν)).symm wStar, weakStarToRadon K φStar,
    ⟨mem_poissonSourceBall_iff.mpr (mem_weakPoissonSourceBall_iff.mp hwStar),
      (mem_weakStarDualBall_iff_weakStarToRadon K R φStar).mp hφStar⟩,
    isMinOn_iff.mpr fun ⟨f, μ⟩ ⟨hf, hμ⟩ ↦ ?_⟩
  have hwf : toWeakSpace ℝ (Lp ℝ 2 ν) f ∈ S₁ := by
    rw [mem_weakPoissonSourceBall_iff, LinearEquiv.symm_apply_apply]
    exact mem_poissonSourceBall_iff.mp hf
  simpa only [J, Function.uncurry, LinearEquiv.symm_apply_apply, weakStarToRadon_radonToWeakStar]
    using isMinOn_iff.mp hmin (toWeakSpace ℝ (Lp ℝ 2 ν) f, radonToWeakStar K μ)
      ⟨hwf, (mem_radonTVBall_iff_radonToWeakStar K R μ).mp hμ⟩

end RelaxedHYCONashExistence

/-! ### 4. Unit-Ball Instantiation and Active Nonzero Nash Equilibrium ($1 \le d \le 3$) -/

section UnitBallNonzeroEquilibrium

/-- The open unit ball $B_1(0) \subset \mathbb{R}^d$ ($d \ge 1$) is a bounded $C^{1,1}$ domain. -/
theorem isC11Domain_unitBall {d : ℕ} (hd : 0 < d) :
    TauCeti.PDE.IsC11Domain hd
      ((⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) :=
  (TauCeti.PDE.calderonZygmund_ball_quadratic_strong_witness hd zero_lt_one (p := 2)
    (by norm_num)).1

/-- Exact quadratic Poisson-state evaluation inside `relaxedHYCOPlayer1Loss` on the unit ball
$B_1(0) \subset \mathbb{R}^d$ ($1 \le d \le 3$): for a source $f = 2 d$ almost everywhere and a
single sensor at the origin $x_0 = 0$ with target $u^\star_0 = 1$, the Poisson state equals
$1 - \|x\|^2$, interpolates the observation at the origin with zero physical data loss, and reduces
`relaxedHYCOPlayer1Loss` to $\int_{B_1(0)} \|(1 - \|x\|^2) - \tilde{u}_\mu(x)\|^2\,dx$. -/
theorem relaxedHYCOPlayer1Loss_unitBall_const_two_mul_dim_eq_integral {d : ℕ}
    (hd : 0 < d) (hd3 : d ≤ 3) {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (β : ℝ) {f : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))}
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] fun _ ↦ 2 * (d : ℝ))
    (μ : MeasureTheory.RadonSignedMeasure K) :
    relaxedHYCOPlayer1Loss hd hd3 (isC11Domain_unitBall hd) hK β
        (fun _ : Fin 1 ↦ ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩)
        (fun _ : Fin 1 ↦ 1) f μ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖(1 - ‖x‖ ^ 2) - relaxedReLUPredictor K μ x‖ ^ 2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let x₀ : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩
  have hpt0 : poissonDirichletContOp hd hd3 (isC11Domain_unitBall hd) f x₀ = 1 := by
    simpa [x₀] using
      poissonDirichletContOp_unitBall_const_two_mul_dim hd hd3 (isC11Domain_unitBall hd) hf x₀
  rw [relaxedHYCOPlayer1Loss_apply, Fintype.sum_unique]
  change (β / ((1 : ℕ) : ℝ)) * ‖poissonDirichletContOp hd hd3 (isC11Domain_unitBall hd) f x₀ -
      1‖ ^ 2 + relaxedInteractionLoss (isC11Domain_unitBall hd) hK f μ = _
  rw [hpt0, sub_self, norm_zero, sq, mul_zero, mul_zero, zero_add,
    relaxedInteractionLoss_eq_integral hd hd3 (isC11Domain_unitBall hd) hK f μ]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
  rw [Subtype.val_injective.extend_apply _ _ ⟨x, subset_closure hx⟩,
    poissonDirichletContOp_unitBall_const_two_mul_dim hd hd3 (isC11Domain_unitBall hd) hf
      ⟨x, subset_closure hx⟩]

/-- Joint intended-domain non-vacuity and active equilibrium theorem on the unit ball
$B_1(0) \subset \mathbb{R}^d$ ($1 \le d \le 3$) and closed unit neuron ball
$\overline{B_1(0)} \subset \mathbb{R}^{d+1}$: for $\alpha = 1$, $\beta = 1$, $\lambda = 1/4$,
$C = 1$, $R = 1$, and a single observation $u^\star(0) = 1$ at the origin, the relaxed HYCO
Poisson–measure game admits a pure Nash equilibrium $(f^\star, \mu^\star) \in \mathcal{B}_1 \times
\mathcal{A}_1$ that is strictly nontrivial, $(f^\star, \mu^\star) \neq (0, 0)$. -/
theorem exists_unitBall_relaxedHYCO_nonzero_nashEquilibrium {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3) :
    ∃ fStar μStar,
      IsMinNashEquilibriumOn
        (poissonSourceBall ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ 1)
        (radonTVBall (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) 1)
        (relaxedHYCOPlayer1Loss hd hd3 (isC11Domain_unitBall hd)
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) 1
          (fun _ : Fin 1 ↦ ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩)
          (fun _ : Fin 1 ↦ 1))
        (relaxedHYCOPlayer2Loss (isC11Domain_unitBall hd)
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) 1 (1 / 4)
          (fun _ : Fin 1 ↦ ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩)
          (fun _ : Fin 1 ↦ 1))
        fStar μStar ∧
      (fStar, μStar) ≠ (0, 0) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let hΩ := isC11Domain_unitBall hd
  let K : Set (EuclideanSpace ℝ (Fin (d + 1))) := Metric.closedBall 0 1
  let hK : IsCompact K := isCompact_closedBall 0 1
  let xObs : Fin 1 → closure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun _ ↦ ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩
  let uStar : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨fStar, μStar, hNash⟩ :=
    exists_relaxedHYCO_isMinNashEquilibriumOn hd hd3 hΩ hK
      zero_le_one zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) zero_le_one zero_le_one xObs uStar
  refine ⟨fStar, μStar, hNash, fun hzero ↦ ?_⟩
  have hf0 : fStar = 0 := congrArg Prod.fst hzero
  have hμ0 : μStar = 0 := congrArg Prod.snd hzero
  have hmin₂ := (isMinNashEquilibriumOn_iff.mp hNash).2.2.2
  rw [hf0, hμ0] at hmin₂
  have hL₂_zero : relaxedHYCOPlayer2Loss hΩ hK 1 (1 / 4) xObs uStar 0 0 = 1 := by
    rw [relaxedHYCOPlayer2Loss_apply, relaxedInteractionLoss_zero_zero, Fintype.sum_unique]
    simp [uStar]
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
  let V : ℝ := ν.real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  let ε : ℝ := min 1 (1 / (2 * (1 + V)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
  have hε_bound : (1 + V) * ε ≤ 1 / 2 := by
    have hpos : 0 < 2 * (1 + V) := by linarith
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (2 * (1 + V)))) hpos.le
    rw [mul_one_div_cancel hpos.ne'] at hmul
    linarith
  have hmem : ∀ _ : Fin 1, packNeuronParam (0 : EuclideanSpace ℝ (Fin d)) 1 ∈ K := fun _ ↦
    mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_packNeuronParam_sq]; norm_num))
  let μEps := atomicNeuronMeasure K (fun _ : Fin 1 ↦ ε) (fun _ ↦ 0) (fun _ ↦ 1) hmem
  have hμEps_norm : ‖μEps‖ ≤ ε := (norm_atomicNeuronMeasure_le K _ _ _ hmem).trans_eq
    (by rw [Fintype.sum_unique, abs_of_pos hε_pos])
  have hμEps_mem : μEps ∈ radonTVBall K 1 :=
    (mem_radonTVBall_iff K 1 μEps).mpr (hμEps_norm.trans (min_le_left _ _))
  have hpred : ∀ x : EuclideanSpace ℝ (Fin d), relaxedReLUPredictor K μEps x = ε := fun x ↦ by
    rw [relaxedReLUPredictor_atomicNeuronMeasure, shallowReLUNetwork_apply, Fintype.sum_unique,
      inner_zero_left, zero_add, reluActivation_apply]
    norm_num
  have hint_eps : relaxedInteractionLoss hΩ hK 0 μEps = V * ε ^ 2 := by
    rw [relaxedInteractionLoss_zero_left, norm_relaxedReLUPredictorL2_sq_eq_integral]
    simp_rw [hpred, Real.norm_of_nonneg hε_pos.le]
    change ∫ _x : EuclideanSpace ℝ (Fin d), ε ^ 2 ∂ν = V * ε ^ 2
    rw [integral_const, smul_eq_mul]
  have hL₂_eps_le :
      relaxedHYCOPlayer2Loss hΩ hK 1 (1 / 4) xObs uStar 0 μEps ≤
        (1 / 4) * ε + (ε - 1) ^ 2 + V * ε ^ 2 := by
    rw [relaxedHYCOPlayer2Loss_apply, Fintype.sum_unique, hpred, hint_eps]
    simp only [Nat.cast_one, div_one, one_mul, uStar, Real.norm_eq_abs, sq_abs]
    linarith
  have hstrict : (1 / 4) * ε + (ε - 1) ^ 2 + V * ε ^ 2 < 1 := by
    have hid : (1 / 4) * ε + (ε - 1) ^ 2 + V * ε ^ 2 = 1 + ε * ((1 + V) * ε - 7 / 4) := by ring
    linarith [mul_neg_of_pos_of_neg hε_pos (by linarith : (1 + V) * ε - 7 / 4 < 0)]
  have hopt := hmin₂ μEps hμEps_mem
  rw [hL₂_zero] at hopt
  linarith

end UnitBallNonzeroEquilibrium

end

end Papers.arxiv_2509_14123
