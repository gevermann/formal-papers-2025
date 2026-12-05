module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17102.LyapunovVerification
public import Papers.arxiv_2504_17102.NonsmoothContraction

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Formal Contraction Verification, Discrepancy Counterexamples, and Euclidean Bounds

Formalizes the global contraction verification certificate, parameter-separation and connectedness
counterexamples, and convex-domain Euclidean bi-Lipschitz distance and trajectory bounds from
Haoyu Li, Xiangru Zhong, Bin Hu, and Huan Zhang, *Neural Contraction Metrics with Formal Guarantees
for Discrete-Time Nonlinear Dynamical Systems* (`arXiv:2504.17102v1`,
`sections/method.tex`, lines 18–40 and 92–94):

1. **Global contraction verification certificate**: Combining the derivative-free box-and-ball
   verification disjunction `Papers.arxiv_2504_17102.contractionBoxCondition` with the non-smooth
   Riemannian contraction criterion yields global contraction on `certifiedSublevel V ρV ℬ` at the
   sharp rate `ρ ∈ (0, 1)` as well as at every strict rate `ρ' ∈ (ρ, 1)`, together with an
   end-to-end certificate for convex Lyapunov sublevels and ReLU neural Gram metrics
   `gramMetric μ (annMatrix Φ NeuralNetwork.relu hin hout)`.
2. **Sharpness and parameter-conflation counterexamples**: Explicit counterexamples on
   `EuclideanSpace ℝ (Fin 1)` witnessing the necessity of separating the Lyapunov sublevel
   threshold `ρV` from the contraction factor `ρ ∈ (0, 1)` and of requiring preconnectedness of the
   certified sublevel set `certifiedSublevel V ρV ℬ`.
3. **Euclidean bi-Lipschitz and trajectory bounds on convex domains**: Under uniform Loewner
   sandwich bounds `μ I ⪯ M(z) ⪯ η I` on an open convex set `𝒳`, the Riemannian distance is
   bi-Lipschitz equivalent to the Euclidean norm, yielding both one-step and multi-step Euclidean
   trajectory comparison bounds with condition-number prefactor `√(η / μ)`.

## Main declarations

- **Formal contraction certificates**:
  `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition_of_mem_Ioo`,
  `Papers.arxiv_2504_17102.isContractingOn_of_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.isContractionMetric_gramMetric_annMatrix_relu`.
- **Parameter-separation and connectedness counterexamples**:
  `Papers.arxiv_2504_17102.exists_conflated_rho_counterexample_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.exists_disconnected_sublevel_counterexample_contractionBoxCondition`.
- **Convex-domain bi-Lipschitz and Euclidean trajectory bounds**:
  `Papers.arxiv_2504_17102.riemannianDist_biLipschitz_of_convex`,
  `Papers.arxiv_2504_17102.norm_trajectory_sub_le_prev_of_convex`,
  `Papers.arxiv_2504_17102.norm_trajectory_sub_le_pow_of_convex`.

## Source correspondence

In `sections/method.tex` (`arXiv:2504.17102v1`):
- Section 4.2, Theorem 4 (lines 18–40):
  `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition_of_mem_Ioo`,
  `Papers.arxiv_2504_17102.isContractingOn_of_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.isContractionMetric_gramMetric_annMatrix_relu`,
  `Papers.arxiv_2504_17102.exists_conflated_rho_counterexample_contractionBoxCondition`,
  `Papers.arxiv_2504_17102.exists_disconnected_sublevel_counterexample_contractionBoxCondition`.
- Section 4.3 Remark on Loewner bounds, Euclidean distance comparison, and trajectory step bounds
  (lines 92–94): `Papers.arxiv_2504_17102.riemannianDist_biLipschitz_of_convex`,
  `Papers.arxiv_2504_17102.norm_trajectory_sub_le_prev_of_convex`,
  `Papers.arxiv_2504_17102.norm_trajectory_sub_le_pow_of_convex`.

## Formalization notes

In Section 4.2, Theorem 4 (`sections/method.tex`, lines 22–32, `arXiv:2504.17102v1`), the single
symbol `ρ` is overloaded for both the Lyapunov sublevel threshold in `{x : V(x) < ρ}` (which in
Section 5 Table 1 takes values such as `10.0` and `580` larger than `1`) and the contraction
factor in `G(x, δ)` and `ρ' ∈ (ρ, 1)`, while the topological and regularity hypotheses of Theorem 2
(`sections/main_theory.tex`, lines 4–9) invoked in the proof (`IsOpen 𝒳`, `IsPreconnected 𝒳`,
`ContinuousOn f 𝒳`, `UniformContinuousOn M 𝒳`, `0 < μ`, and `μ I ⪯ M(x)`) are left implicit:
- When a single parameter `ρ > 1` is used simultaneously as the sublevel threshold and the factor in
  `G(x, δ)`, the interval `(ρ, 1)` is empty and a continuous ReLU-network system with quadratic
  Lyapunov function `V(x) = ‖x‖²` and identity Gram metric `M(x) = I` can satisfy both Theorem 3's
  Lyapunov condition and Theorem 4's verification disjunction while expanding distances on the open
  convex sublevel set `{x : V(x) < ρ}`, as witnessed by
  `Papers.arxiv_2504_17102.exists_conflated_rho_counterexample_contractionBoxCondition`.
- Even with distinct `ρV > 0` and `ρ ∈ (0, 1)`, smooth `f` and `V ≥ 0`, open forward-invariant
  `certifiedSublevel V ρV ℬ`, and constant metric `M(x) = I`, omitting connectedness allows a
  disconnected multi-well sublevel set whose components are separated by more than `ε` to satisfy
  Theorem 4's verification disjunction while admitting multiple fixed points and hence failing
  contraction in every metric, as witnessed by
  `Papers.arxiv_2504_17102.exists_disconnected_sublevel_counterexample_contractionBoxCondition`.
Separating `ρV` from `ρ ∈ (0, 1)` and making the hypotheses of Theorem 2 explicit yields the sharp
certificate `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition` (and
rate-monotonicity corollary
`Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition_of_mem_Ioo`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17102

/-! ### Section 4.2 formal contraction certificates -/

section ContractionCertificate

/-- Under openness, preconnectedness, forward invariance, and continuity of `f` on
`certifiedSublevel V ρV ℬ`, together with uniform continuity and uniform positive definiteness
`μ I ⪯ M x` (`0 < μ`) of `M` on `certifiedSublevel V ρV ℬ`, `contractionBoxCondition f M V ρV ρ ε ℬ`
with `0 < ε` and `0 < ρ < 1` certifies that `riemannianDist (certifiedSublevel V ρV ℬ) M` is a
global contraction metric for `f` on `certifiedSublevel V ρV ℬ` with contraction rate `ρ`. -/
theorem isContractionMetric_of_contractionBoxCondition {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV μ ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen (certifiedSublevel V ρV ℬ))
    (hconn : IsPreconnected (certifiedSublevel V ρV ℬ))
    (hinv : Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ))
    (hf : ContinuousOn f (certifiedSublevel V ρV ℬ))
    (hε : 0 < ε)
    (hM : UniformContinuousOn M (certifiedSublevel V ρV ℬ))
    (hμ : 0 < μ)
    (hlb : ∀ x ∈ certifiedSublevel V ρV ℬ, (M x - μ • 1).PosSemidef)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hcond : contractionBoxCondition f M V ρV ρ ε ℬ) :
    IsContractionMetric f (certifiedSublevel V ρV ℬ)
      (riemannianDist (certifiedSublevel V ρV ℬ) M) ρ := by
  have hpsd : ∀ z ∈ certifiedSublevel V ρV ℬ, (M z).PosSemidef := fun z hz ↦
    (posDef_of_pos_of_posSemidef_sub hμ (hlb z hz)).posSemidef
  have hverif := localMetricContraction_of_contractionBoxCondition hpsd hinv hρ₀.le hcond
  exact isContractionMetric_riemannianDist hopen hconn hinv hf hε hM hμ hlb hρ₀ hρ₁ hverif

/-- Under the hypotheses of `Dynamics.isContractionMetric_of_contractionBoxCondition`, every strict
upper rate `ρ' ∈ Set.Ioo ρ 1` is also a valid contraction rate for `f` on
`certifiedSublevel V ρV ℬ` with respect to `riemannianDist (certifiedSublevel V ρV ℬ) M`. -/
theorem isContractionMetric_of_contractionBoxCondition_of_mem_Ioo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV μ ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen (certifiedSublevel V ρV ℬ))
    (hconn : IsPreconnected (certifiedSublevel V ρV ℬ))
    (hinv : Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ))
    (hf : ContinuousOn f (certifiedSublevel V ρV ℬ))
    (hε : 0 < ε)
    (hM : UniformContinuousOn M (certifiedSublevel V ρV ℬ))
    (hμ : 0 < μ)
    (hlb : ∀ x ∈ certifiedSublevel V ρV ℬ, (M x - μ • 1).PosSemidef)
    (hρ₀ : 0 < ρ)
    (hcond : contractionBoxCondition f M V ρV ρ ε ℬ)
    {ρ' : ℝ} (hρ' : ρ' ∈ Set.Ioo ρ 1) :
    IsContractionMetric f (certifiedSublevel V ρV ℬ)
      (riemannianDist (certifiedSublevel V ρV ℬ) M) ρ' :=
  (isContractionMetric_of_contractionBoxCondition hopen hconn hinv hf hε hM hμ hlb hρ₀
    (hρ'.1.trans hρ'.2) hcond).mono_rate hρ'.1.le hρ'.2

/-- Under the hypotheses of `Dynamics.isContractionMetric_of_contractionBoxCondition`, the system
`f` is contracting on `certifiedSublevel V ρV ℬ`. -/
theorem isContractingOn_of_contractionBoxCondition {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ρV μ ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen (certifiedSublevel V ρV ℬ))
    (hconn : IsPreconnected (certifiedSublevel V ρV ℬ))
    (hinv : Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ))
    (hf : ContinuousOn f (certifiedSublevel V ρV ℬ))
    (hε : 0 < ε)
    (hM : UniformContinuousOn M (certifiedSublevel V ρV ℬ))
    (hμ : 0 < μ)
    (hlb : ∀ x ∈ certifiedSublevel V ρV ℬ, (M x - μ • 1).PosSemidef)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hcond : contractionBoxCondition f M V ρV ρ ε ℬ) :
    IsContractingOn f (certifiedSublevel V ρV ℬ) :=
  (isContractionMetric_of_contractionBoxCondition hopen hconn hinv hf hε hM hμ hlb hρ₀ hρ₁
    hcond).isContractingOn

/-- Combined Lyapunov-and-contraction certificate for ReLU neural Gram metrics: when a continuous
nonnegative Lyapunov candidate `V` on a bounded box `ℬ` has a convex sublevel `{x | V x < ρV}`
contained in `interior ℬ` and satisfies `lyapunovBoxCondition V κ ρV f ℬ` (`0 < κ`, `0 < ρV`), and
a ReLU network `Φ : NeuralNetwork.ANN` (`Φ.inDim = n`, `Φ.outDim = m * n`) satisfies
`contractionBoxCondition f (gramMetric μ (annMatrix Φ NeuralNetwork.relu hin hout)) V ρV ρ ε ℬ`
(`0 < μ`, `0 < ε`, `0 < ρ < 1`) for continuous dynamics `f`, the induced Riemannian distance is a
global contraction metric for `f` on `certifiedSublevel V ρV ℬ` with rate `ρ`. -/
theorem isContractionMetric_gramMetric_annMatrix_relu {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {κ ρV μ ρ ε : ℝ}
    {ℬ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : NeuralNetwork.ANN} (hin : Φ.inDim = n) (hout : Φ.outDim = m * n)
    (hsub : {x | V x < ρV} ⊆ interior ℬ)
    (hV : Continuous V)
    (hconv : Convex ℝ {x | V x < ρV})
    (hℬ : Bornology.IsBounded ℬ)
    (hκ : 0 < κ) (hρV : 0 < ρV)
    (hV_nonneg : ∀ x ∈ ℬ, 0 ≤ V x)
    (hlyap : lyapunovBoxCondition V κ ρV f ℬ)
    (hf : Continuous f)
    (hμ : 0 < μ) (hε : 0 < ε) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hcond : contractionBoxCondition f
      (gramMetric μ (annMatrix Φ NeuralNetwork.relu hin hout)) V ρV ρ ε ℬ) :
    IsContractionMetric f (certifiedSublevel V ρV ℬ)
      (riemannianDist (certifiedSublevel V ρV ℬ)
        (gramMetric μ (annMatrix Φ NeuralNetwork.relu hin hout))) ρ := by
  have hcert_eq : certifiedSublevel V ρV ℬ = {x | V x < ρV} := by
    rw [certifiedSublevel_def]
    exact Set.inter_eq_left.mpr (hsub.trans interior_subset)
  have hopen : IsOpen (certifiedSublevel V ρV ℬ) := by
    rw [hcert_eq]
    exact isOpen_lt hV continuous_const
  have hconn : IsPreconnected (certifiedSublevel V ρV ℬ) := by
    rw [hcert_eq]
    exact hconv.isPreconnected
  have hinv := mapsTo_certifiedSublevel_of_lyapunovBoxCondition hκ hρV hV_nonneg hlyap
  have hM := uniformContinuousOn_gramMetric_annMatrix_relu μ Φ hin hout
    (isBounded_certifiedSublevel V ρV hℬ)
  exact isContractionMetric_of_contractionBoxCondition hopen hconn hinv hf.continuousOn hε hM hμ
    (fun x _ ↦ posSemidef_gramMetric_sub_smul μ (annMatrix Φ NeuralNetwork.relu hin hout) x)
    hρ₀ hρ₁ hcond

end ContractionCertificate

/-! ### Statement-discrepancy counterexamples -/

section Counterexamples

private lemma fin1_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  calc
    ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ = √((x 0) ^ 2) := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    _ = |x 0| := Real.sqrt_sq_eq_abs (x 0)

private lemma isBounded_Icc_box1 (R : ℝ) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-R) R} := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := R)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs]
  exact abs_le.mpr ⟨hx.1, hx.2⟩

private lemma subset_interior_Icc_box1 {s : Set (EuclideanSpace ℝ (Fin 1))} {r R : ℝ}
    (hrR : r < R) (hs : ∀ x ∈ s, |x 0| ≤ r) :
    s ⊆ interior {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-R) R} := by
  have hopen_Ioo : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-R) R} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hsub_Ioo : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-R) R} ⊆
      interior {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-R) R} :=
    interior_maximal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) hopen_Ioo
  intro x hx
  have habs := (hs x hx).trans_lt hrR
  exact hsub_Ioo (abs_lt.mp habs)

private noncomputable def conflatedReluScalar (s : ℝ) : ℝ :=
  (1 / 4) * s +
    (5 / 4) * (NeuralNetwork.relu (s - 1 / 2) - NeuralNetwork.relu (-s - 1 / 2)) -
    (3 / 2) * (NeuralNetwork.relu (s - 3 / 4) - NeuralNetwork.relu (-s - 3 / 4))

private lemma conflatedReluScalar_pieces (s : ℝ) :
    (s ≤ -3 / 4 → conflatedReluScalar s = -1 / 2) ∧
    (-3 / 4 ≤ s → s ≤ -1 / 2 → conflatedReluScalar s = (3 / 2) * s + 5 / 8) ∧
    (-1 / 2 ≤ s → s ≤ 1 / 2 → conflatedReluScalar s = s / 4) ∧
    (1 / 2 ≤ s → s ≤ 3 / 4 → conflatedReluScalar s = (3 / 2) * s - 5 / 8) ∧
    (3 / 4 ≤ s → conflatedReluScalar s = 1 / 2) := by
  refine ⟨fun hs ↦ ?_, fun hs1 hs2 ↦ ?_, fun hs1 hs2 ↦ ?_, fun hs1 hs2 ↦ ?_, fun hs ↦ ?_⟩
  · simp only [conflatedReluScalar,
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 1 / 2 ≤ 0),
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ -s - 1 / 2),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 3 / 4 ≤ 0),
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ -s - 3 / 4)]
    ring
  · simp only [conflatedReluScalar,
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 1 / 2 ≤ 0),
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ -s - 1 / 2),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 3 / 4 ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 3 / 4 ≤ 0)]
    ring
  · simp only [conflatedReluScalar,
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 1 / 2 ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 1 / 2 ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 3 / 4 ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 3 / 4 ≤ 0)]
    ring
  · simp only [conflatedReluScalar,
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ s - 1 / 2),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 1 / 2 ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : s - 3 / 4 ≤ 0),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 3 / 4 ≤ 0)]
    ring
  · simp only [conflatedReluScalar,
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ s - 1 / 2),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 1 / 2 ≤ 0),
      NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ s - 3 / 4),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : -s - 3 / 4 ≤ 0)]
    ring

private lemma conflatedReluScalar_eq_clamp (s : ℝ) :
    conflatedReluScalar s =
      max (-1 / 2) (min (1 / 2)
        (min ((3 / 2) * s + 5 / 8) (max ((3 / 2) * s - 5 / 8) (s / 4)))) := by
  have hp := conflatedReluScalar_pieces s
  rcases le_total s (-3 / 4) with hs1 | hs1
  · rw [hp.1 hs1]
    have hmin1 : min ((3 / 2) * s + 5 / 8) (max ((3 / 2) * s - 5 / 8) (s / 4)) ≤ -1 / 2 :=
      (min_le_left _ _).trans (by linarith)
    have hmin2 : min (1 / 2)
        (min ((3 / 2) * s + 5 / 8) (max ((3 / 2) * s - 5 / 8) (s / 4))) ≤ -1 / 2 :=
      (min_le_right _ _).trans hmin1
    exact (max_eq_left hmin2).symm
  · rcases le_total s (-1 / 2) with hs2 | hs2
    · rw [hp.2.1 hs1 hs2]
      have h1 : max ((3 / 2) * s - 5 / 8) (s / 4) = s / 4 := max_eq_right (by linarith)
      have h2 : min ((3 / 2) * s + 5 / 8) (s / 4) = (3 / 2) * s + 5 / 8 :=
        min_eq_left (by linarith)
      have h3 : min (1 / 2) ((3 / 2) * s + 5 / 8) = (3 / 2) * s + 5 / 8 :=
        min_eq_right (by linarith)
      have h4 : max (-1 / 2) ((3 / 2) * s + 5 / 8) = (3 / 2) * s + 5 / 8 :=
        max_eq_right (by linarith)
      rw [h1, h2, h3, h4]
    · rcases le_total s (1 / 2) with hs3 | hs3
      · rw [hp.2.2.1 hs2 hs3]
        have h1 : max ((3 / 2) * s - 5 / 8) (s / 4) = s / 4 := max_eq_right (by linarith)
        have h2 : min ((3 / 2) * s + 5 / 8) (s / 4) = s / 4 := min_eq_right (by linarith)
        have h3 : min (1 / 2) (s / 4) = s / 4 := min_eq_right (by linarith)
        have h4 : max (-1 / 2) (s / 4) = s / 4 := max_eq_right (by linarith)
        rw [h1, h2, h3, h4]
      · rcases le_total s (3 / 4) with hs4 | hs4
        · rw [hp.2.2.2.1 hs3 hs4]
          have h1 : max ((3 / 2) * s - 5 / 8) (s / 4) = (3 / 2) * s - 5 / 8 :=
            max_eq_left (by linarith)
          have h2 : min ((3 / 2) * s + 5 / 8) ((3 / 2) * s - 5 / 8) = (3 / 2) * s - 5 / 8 :=
            min_eq_right (by linarith)
          have h3 : min (1 / 2) ((3 / 2) * s - 5 / 8) = (3 / 2) * s - 5 / 8 :=
            min_eq_right (by linarith)
          have h4 : max (-1 / 2) ((3 / 2) * s - 5 / 8) = (3 / 2) * s - 5 / 8 :=
            max_eq_right (by linarith)
          rw [h1, h2, h3, h4]
        · rw [hp.2.2.2.2 hs4]
          have h1 : max ((3 / 2) * s - 5 / 8) (s / 4) = (3 / 2) * s - 5 / 8 :=
            max_eq_left (by linarith)
          have h2 : min ((3 / 2) * s + 5 / 8) ((3 / 2) * s - 5 / 8) = (3 / 2) * s - 5 / 8 :=
            min_eq_right (by linarith)
          have h3 : min (1 / 2) ((3 / 2) * s - 5 / 8) = 1 / 2 := min_eq_left (by linarith)
          have h4 : max (-1 / 2 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
          rw [h1, h2, h3, h4]

private lemma abs_conflatedReluScalar_bounds (s : ℝ) :
    |conflatedReluScalar s| ≤ (3 / 4) * |s| ∧ |conflatedReluScalar s| ≤ 1 / 2 := by
  have hp := conflatedReluScalar_pieces s
  rcases le_total s (-3 / 4) with hs1 | hs1
  · rw [hp.1 hs1, abs_of_neg (by linarith : s < 0)]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by norm_num, by norm_num⟩⟩
  · rcases le_total s (-1 / 2) with hs2 | hs2
    · rw [hp.2.1 hs1 hs2, abs_of_neg (by linarith : s < 0)]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_total s (1 / 2) with hs3 | hs3
      · rw [hp.2.2.1 hs2 hs3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact ⟨by linarith [abs_nonneg s],
          by linarith [abs_le.mpr ⟨show -(1 / 2 : ℝ) ≤ s by linarith, hs3⟩]⟩
      · rcases le_total s (3 / 4) with hs4 | hs4
        · rw [hp.2.2.2.1 hs3 hs4, abs_of_pos (by linarith : 0 < s)]
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · rw [hp.2.2.2.2 hs4, abs_of_pos (by linarith : 0 < s)]
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma conflatedReluScalar_lip_of_le {s t : ℝ} (hst : s ≤ t) :
    0 ≤ conflatedReluScalar t - conflatedReluScalar s ∧
      conflatedReluScalar t - conflatedReluScalar s ≤ (3 / 2) * (t - s) := by
  set d : ℝ := (3 / 2) * (t - s)
  have hd : 0 ≤ d := by positivity
  have hmono : conflatedReluScalar s ≤ conflatedReluScalar t := by
    rw [conflatedReluScalar_eq_clamp s, conflatedReluScalar_eq_clamp t]
    exact max_le_max le_rfl (min_le_min le_rfl (min_le_min (by linarith)
      (max_le_max (by linarith) (by linarith))))
  have hupper : conflatedReluScalar t ≤ conflatedReluScalar s + d := by
    rw [conflatedReluScalar_eq_clamp t, conflatedReluScalar_eq_clamp s]
    have h1 : max ((3 / 2) * t - 5 / 8) (t / 4) ≤
        max ((3 / 2) * s - 5 / 8) (s / 4) + d := by
      rw [← max_add_add_right]
      exact max_le_max (by dsimp [d]; linarith) (by dsimp [d]; linarith)
    have h2 : min ((3 / 2) * t + 5 / 8) (max ((3 / 2) * t - 5 / 8) (t / 4)) ≤
        min ((3 / 2) * s + 5 / 8) (max ((3 / 2) * s - 5 / 8) (s / 4)) + d := by
      rw [← min_add_add_right]
      exact min_le_min (by dsimp [d]; linarith) h1
    have h3 : min (1 / 2) (min ((3 / 2) * t + 5 / 8) (max ((3 / 2) * t - 5 / 8) (t / 4))) ≤
        min (1 / 2) (min ((3 / 2) * s + 5 / 8) (max ((3 / 2) * s - 5 / 8) (s / 4))) + d := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) h2
    rw [← max_add_add_right]
    exact max_le_max (by linarith) h3
  exact ⟨sub_nonneg.mpr hmono, sub_le_iff_le_add'.mpr hupper⟩

private lemma abs_conflatedReluScalar_sub_le (s t : ℝ) :
    |conflatedReluScalar s - conflatedReluScalar t| ≤ (3 / 2) * |s - t| := by
  rcases le_total s t with hst | hts
  · have h := conflatedReluScalar_lip_of_le hst
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h.2
  · have h := conflatedReluScalar_lip_of_le hts
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h.2

private noncomputable def conflatedReluLayer₁ : NeuralNetwork.AffineLayer 1 6 where
  weight := Matrix.of fun i _ ↦
    match i with
    | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1
  bias
    | 0 => 0 | 1 => 0 | 2 => -1 / 2 | 3 => -1 / 2 | 4 => -3 / 4 | 5 => -3 / 4

private noncomputable def conflatedReluLayer₂ : NeuralNetwork.AffineLayer 6 1 where
  weight := Matrix.of fun _ j ↦
    match j with
    | 0 => 1 / 4 | 1 => -1 / 4 | 2 => 5 / 4 | 3 => -5 / 4 | 4 => -3 / 2 | 5 => 3 / 2
  bias := 0

private noncomputable def conflatedReluANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 1 1
    (NeuralNetwork.ANNChain.cons conflatedReluLayer₁
      (NeuralNetwork.ANNChain.single conflatedReluLayer₂))

private lemma inDim_conflatedReluANN : conflatedReluANN.inDim = 1 := rfl
private lemma outDim_conflatedReluANN : conflatedReluANN.outDim = 1 := rfl

private lemma realizeEuclidVec_conflatedReluANN_apply (x : EuclideanSpace ℝ (Fin 1)) :
    conflatedReluANN.realizeEuclidVec NeuralNetwork.relu
      inDim_conflatedReluANN outDim_conflatedReluANN x 0 =
      conflatedReluScalar (x 0) := by
  change ((NeuralNetwork.ANNChain.cons conflatedReluLayer₁
    (NeuralNetwork.ANNChain.single conflatedReluLayer₂)).realize NeuralNetwork.relu x.ofLp) 0 =
    conflatedReluScalar (x 0)
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    conflatedReluLayer₁, conflatedReluLayer₂, NeuralNetwork.AffineLayer.eval_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_six, Matrix.of_apply,
    Pi.add_apply, Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply, Fin.isValue]
  have h1 : (1 : ℝ) * x.ofLp 0 = x 0 := one_mul (x 0)
  have h2 : (-1 : ℝ) * x.ofLp 0 = -(x 0) := by ring
  have h3 : x 0 + -1 / 2 = x 0 - 1 / 2 := by ring
  have h4 : -(x 0) + -1 / 2 = -(x 0) - 1 / 2 := by ring
  have h5 : x 0 + -3 / 4 = x 0 - 3 / 4 := by ring
  have h6 : -(x 0) + -3 / 4 = -(x 0) - 3 / 4 := by ring
  rw [h1, h2, h3, h4, h5, h6]
  have hid := NeuralNetwork.relu_sub_relu_neg (x 0)
  simp only [conflatedReluScalar]
  linarith

private lemma conflatedReluScalar_lyapunov_and_contractionBoxCondition
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (hf : ∀ x, f x 0 = conflatedReluScalar (x 0))
    (hM : ∀ x, M x = 1) :
    lyapunovBoxCondition (fun x ↦ (x 0) ^ 2) (7 / 16) 2 f
        {x | x 0 ∈ Set.Icc (-2 : ℝ) 2} ∧
      contractionBoxCondition f M (fun x ↦ (x 0) ^ 2) 2 2 (1 / 4)
        {x | x 0 ∈ Set.Icc (-2 : ℝ) 2} := by
  refine ⟨?_, ?_⟩
  · rw [lyapunovBoxCondition_iff]
    intro x _
    left
    have hb := abs_conflatedReluScalar_bounds (x 0)
    refine ⟨?_, ?_⟩
    · rw [lyapunovDiff_apply]
      have hsq : (f x 0) ^ 2 ≤ (9 / 16) * (x 0) ^ 2 := by
        have h1 : |f x 0| ≤ (3 / 4) * |x 0| := by rw [hf]; exact hb.1
        have h2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))).mpr h1
        rwa [sq_abs, mul_pow, sq_abs, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num] at h2
      linarith
    · have habs : |f x 0| ≤ 2 := by rw [hf]; linarith [hb.2]
      exact abs_le.mp habs
  · rw [contractionBoxCondition_iff]
    intro x _ δ _
    left
    rw [contractionMargin_apply, hM, hM, quadForm_one, quadForm_one]
    have hlip := abs_conflatedReluScalar_sub_le (x 0) ((x + δ) 0)
    have hfn : ‖f x - f (x + δ)‖ =
        |conflatedReluScalar (x 0) - conflatedReluScalar ((x + δ) 0)| := by
      rw [fin1_norm_eq_abs, PiLp.sub_apply, hf, hf]
    have hdn : |x 0 - (x + δ) 0| = ‖δ‖ := by
      rw [fin1_norm_eq_abs, PiLp.add_apply, show x 0 - (x 0 + δ 0) = -δ 0 by ring, abs_neg]
    rw [← hfn, hdn] at hlip
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr hlip
    rw [mul_pow] at hsq
    linarith [sq_nonneg ‖δ‖]

private lemma not_isContractionMetric_of_conflatedReluScalar
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin 1))}
    (h𝒳 : 𝒳 = {x | (x 0) ^ 2 < 2})
    (hopen : IsOpen 𝒳) (hconv : Convex ℝ 𝒳)
    (hf : ∀ x, f x 0 = conflatedReluScalar (x 0))
    (hM : ∀ x, M x = 1)
    {ρ' : ℝ} (hρ' : ρ' ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsContractionMetric f 𝒳 (riemannianDist 𝒳 M) ρ' := by
  intro hcm
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4)
  have hx₁0 : x₁ 0 = 1 / 2 := by simp [x₁]
  have hx₂0 : x₂ 0 = 3 / 4 := by simp [x₂]
  have hx₁ : x₁ ∈ 𝒳 := by rw [h𝒳, Set.mem_ofPred, hx₁0]; norm_num
  have hx₂ : x₂ ∈ 𝒳 := by rw [h𝒳, Set.mem_ofPred, hx₂0]; norm_num
  have hM_cont : ContinuousOn M 𝒳 := by
    rw [show M = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) from funext hM]
    exact continuousOn_const
  have hdist_eq : ∀ u v : 𝒳,
      riemannianDist 𝒳 M u v = ‖(u : EuclideanSpace ℝ (Fin 1)) - v‖ := fun u v ↦ by
    have hlb : ∀ z ∈ 𝒳, (M z - (1 : ℝ) • 1).PosSemidef := fun z _ ↦ by
      rw [hM, one_smul, sub_self]; exact Matrix.PosSemidef.zero
    have hub : ∀ z ∈ 𝒳, ((1 : ℝ) • 1 - M z).PosSemidef := fun z _ ↦ by
      rw [hM, one_smul, sub_self]; exact Matrix.PosSemidef.zero
    have hlo := sqrt_mul_norm_le_riemannianDist hopen hconv.isPreconnected hM_cont zero_le_one
      hlb u v
    have hhi := riemannianDist_le_sqrt_mul_norm_of_convex hconv hM_cont hub u v
    rw [Real.sqrt_one, one_mul] at hlo hhi
    exact le_antisymm hhi hlo
  have hstep := hcm.dist_map_le ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  rw [hdist_eq, hdist_eq, fin1_norm_eq_abs, fin1_norm_eq_abs] at hstep
  change |f x₁ 0 - f x₂ 0| ≤ ρ' * |x₁ 0 - x₂ 0| at hstep
  have hfx₁ : f x₁ 0 = 1 / 8 := by
    rw [hf, hx₁0, (conflatedReluScalar_pieces (1 / 2)).2.2.1 (by norm_num) le_rfl]
    norm_num
  have hfx₂ : f x₂ 0 = 1 / 2 := by
    rw [hf, hx₂0, (conflatedReluScalar_pieces (3 / 4)).2.2.2.2 le_rfl]
  rw [hfx₁, hfx₂, hx₁0, hx₂0] at hstep
  norm_num at hstep
  linarith [hρ'.2]

/-- Counterexample witnessing that when a single parameter `ρ > 1` is shared between the Lyapunov
sublevel region `{x | V x < ρ} ∩ ℬ` and the quadratic contraction margin `G(x, δ)` in
`contractionBoxCondition f M V ρ ρ ε ℬ`, there exist positive-dimension ReLU networks `Φf` and
`ΦM` realizing a continuous dynamics map `f` and positive-definite Gram metric `M` on
`EuclideanSpace ℝ (Fin 1)`, together with a smooth quadratic Lyapunov function `V(x) = ‖x‖²` and
compact box `ℬ` containing `{x | V x < ρ}` in its interior, such that both
`lyapunovBoxCondition V κ ρ f ℬ` and `contractionBoxCondition f M V ρ ρ ε ℬ` hold on the open,
convex, forward-invariant region `certifiedSublevel V ρ ℬ`, yet `Set.Ioo ρ 1 = ∅` and `f` fails
`IsContractionMetric` in `riemannianDist (certifiedSublevel V ρ ℬ) M` for every rate
`ρ' ∈ Set.Ioo 0 1`. -/
theorem exists_conflated_rho_counterexample_contractionBoxCondition :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (V : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℬ : Set (EuclideanSpace ℝ (Fin 1)))
      (Φf ΦM : NeuralNetwork.ANN)
      (hin_f : Φf.inDim = 1) (hout_f : Φf.outDim = 1)
      (hin_M : ΦM.inDim = 1) (hout_M : ΦM.outDim = 1 * 1)
      (κ ρ μ ε : ℝ),
      Φf.HasPosDims ∧ ΦM.HasPosDims ∧
      f = Φf.realizeEuclidVec NeuralNetwork.relu hin_f hout_f ∧
      M = gramMetric μ (annMatrix ΦM NeuralNetwork.relu hin_M hout_M) ∧
      0 < κ ∧ κ < 1 ∧ 0 < ρ ∧ 0 < μ ∧ 0 < ε ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior ℬ ∧
      {x | V x < ρ} ⊆ interior ℬ ∧
      Bornology.IsBounded ℬ ∧
      ContDiff ℝ (⊤ : ℕ∞) V ∧
      Convex ℝ {x | V x < ρ} ∧
      (∀ x ∈ ℬ, ‖x‖ ^ 2 ≤ V x ∧ V x ≤ ‖x‖ ^ 2) ∧
      f 0 = 0 ∧ Continuous f ∧
      lyapunovBoxCondition V κ ρ f ℬ ∧
      (certifiedSublevel V ρ ℬ).Nonempty ∧
      IsOpen (certifiedSublevel V ρ ℬ) ∧
      IsPreconnected (certifiedSublevel V ρ ℬ) ∧
      Set.MapsTo f (certifiedSublevel V ρ ℬ) (certifiedSublevel V ρ ℬ) ∧
      UniformContinuousOn M (certifiedSublevel V ρ ℬ) ∧
      (∀ x ∈ certifiedSublevel V ρ ℬ, (M x - μ • 1).PosSemidef) ∧
      contractionBoxCondition f M V ρ ρ ε ℬ ∧
      Set.Ioo ρ 1 = ∅ ∧
      (∀ ρ' ∈ Set.Ioo (0 : ℝ) 1,
        ¬ IsContractionMetric f (certifiedSublevel V ρ ℬ)
          (riemannianDist (certifiedSublevel V ρ ℬ) M) ρ') := by
  let Φf : NeuralNetwork.ANN := conflatedReluANN
  let ΦM : NeuralNetwork.ANN := NeuralNetwork.ANN.matrixANN (0 : Matrix (Fin 1) (Fin 1) ℝ)
  have hin_M : ΦM.inDim = 1 := NeuralNetwork.ANN.inDim_matrixANN _
  have hout_M : ΦM.outDim = 1 * 1 := NeuralNetwork.ANN.outDim_matrixANN _
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    Φf.realizeEuclidVec NeuralNetwork.relu inDim_conflatedReluANN outDim_conflatedReluANN
  let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    gramMetric 1 (annMatrix ΦM NeuralNetwork.relu hin_M hout_M)
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
  let ℬ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2}
  have hf_coord : ∀ x : EuclideanSpace ℝ (Fin 1), f x 0 = conflatedReluScalar (x 0) :=
    realizeEuclidVec_conflatedReluANN_apply
  have hM_eq_one : ∀ x : EuclideanSpace ℝ (Fin 1), M x = 1 := fun x ↦ by
    have hR0 : annMatrix ΦM NeuralNetwork.relu hin_M hout_M x = 0 := by
      ext i j; fin_cases i; fin_cases j
      dsimp only
      rw [annMatrix_apply, NeuralNetwork.ANN.realizeAt_apply]
      simp [ΦM]
    dsimp only [M]
    rw [gramMetric_apply, hR0, Matrix.transpose_zero, zero_mul, one_smul, add_zero]
  have hV_eq_norm : ∀ x : EuclideanSpace ℝ (Fin 1), V x = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hsub_int : {x : EuclideanSpace ℝ (Fin 1) | V x < 2} ⊆ interior ℬ := by
    refine subset_interior_Icc_box1 (r := 3 / 2) (by norm_num) fun x hx ↦ ?_
    have hsq : |x 0| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [sq_abs]; linarith [show V x < 2 from hx]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp hsq
  have hcert_eq : certifiedSublevel V 2 ℬ = {x | V x < 2} := by
    rw [certifiedSublevel_def]
    exact Set.inter_eq_left.mpr (hsub_int.trans interior_subset)
  have hV_cd : ContDiff ℝ (⊤ : ℕ∞) V :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff).pow 2
  have hsub_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | V x < 2} := by
    have heq : {x : EuclideanSpace ℝ (Fin 1) | V x < 2} = Metric.ball 0 √2 := by
      ext x
      rw [Set.mem_ofPred, hV_eq_norm, Metric.mem_ball, dist_zero_right]
      exact ⟨fun h ↦ (sq_lt_sq₀ (norm_nonneg x) (Real.sqrt_nonneg 2)).mp
          (by rwa [Real.sq_sqrt (by norm_num)]),
        fun h ↦ by
          have hlt := (sq_lt_sq₀ (norm_nonneg x) (Real.sqrt_nonneg 2)).mpr h
          rwa [Real.sq_sqrt (by norm_num)] at hlt⟩
    exact heq ▸ convex_ball 0 √2
  have hopen_X : IsOpen (certifiedSublevel V 2 ℬ) :=
    hcert_eq ▸ isOpen_lt hV_cd.continuous continuous_const
  have hconv_X : Convex ℝ (certifiedSublevel V 2 ℬ) := hcert_eq ▸ hsub_conv
  have hf_cont : Continuous f :=
    Φf.continuous_realizeEuclidVec NeuralNetwork.continuous_relu
      inDim_conflatedReluANN outDim_conflatedReluANN
  have hconds : lyapunovBoxCondition V (7 / 16) 2 f ℬ ∧
      contractionBoxCondition f M V 2 2 (1 / 4) ℬ :=
    conflatedReluScalar_lyapunov_and_contractionBoxCondition hf_coord hM_eq_one
  have hinv_X : Set.MapsTo f (certifiedSublevel V 2 ℬ) (certifiedSublevel V 2 ℬ) :=
    mapsTo_certifiedSublevel_of_lyapunovBoxCondition (by norm_num) (by norm_num)
      (fun x _ ↦ sq_nonneg (x 0)) hconds.1
  have hM_uc : UniformContinuousOn M (certifiedSublevel V 2 ℬ) :=
    uniformContinuousOn_gramMetric_annMatrix_relu 1 ΦM hin_M hout_M
      (isBounded_certifiedSublevel V 2 (isBounded_Icc_box1 2))
  have hM_lb : ∀ x ∈ certifiedSublevel V 2 ℬ, (M x - (1 : ℝ) • 1).PosSemidef := fun x _ ↦
    posSemidef_gramMetric_sub_smul 1 (annMatrix ΦM NeuralNetwork.relu hin_M hout_M) x
  have hpos_f : Φf.HasPosDims := by
    have hd : Φf.dims = [1, 6, 1] := rfl
    rw [NeuralNetwork.ANN.hasPosDims_def, hd]
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> omega
  have hpos_M : ΦM.HasPosDims :=
    (NeuralNetwork.ANN.hasPosDims_matrixANN (0 : Matrix (Fin 1) (Fin 1) ℝ)).mpr ⟨by omega, by omega⟩
  refine ⟨f, M, V, ℬ, Φf, ΦM, inDim_conflatedReluANN, outDim_conflatedReluANN,
    hin_M, hout_M, 7 / 16, 2, 1, 1 / 4, hpos_f, hpos_M,
    rfl, rfl, by norm_num, by norm_num, by norm_num, zero_lt_one, by norm_num,
    hsub_int (by simp [V]), hsub_int, isBounded_Icc_box1 2, hV_cd, hsub_conv, ?_, ?_, hf_cont,
    hconds.1, ⟨0, by rw [hcert_eq]; simp [V]⟩, hopen_X, hconv_X.isPreconnected, hinv_X, hM_uc,
    hM_lb, hconds.2, ?_, fun ρ' hρ' ↦
      not_isContractionMetric_of_conflatedReluScalar hcert_eq hopen_X hconv_X hf_coord hM_eq_one
        hρ'⟩
  · intro x _
    rw [hV_eq_norm]
    exact ⟨le_rfl, le_rfl⟩
  · ext i
    rw [Subsingleton.elim i 0, hf_coord, WithLp.ofLp_zero, Pi.zero_apply,
      (conflatedReluScalar_pieces 0).2.2.1 (by norm_num) (by norm_num)]
    norm_num
  · ext r
    simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro h2 h1
    linarith

private lemma doubleWell_lyapunov_and_contractionBoxCondition
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {xm xp : EuclideanSpace ℝ (Fin 1)}
    (hxm0 : xm 0 = -2) (hxp0 : xp 0 = 2)
    (hf_neg : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 ≤ -1 → f y = xm)
    (hf_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 1 ≤ y 0 → f y = xp)
    (hwell : ∀ x : EuclideanSpace ℝ (Fin 1), ((x 0) ^ 2 - 4) ^ 2 < 1 / 4 → 1 < |x 0|) :
    lyapunovBoxCondition (fun x ↦ ((x 0) ^ 2 - 4) ^ 2) (1 / 2) (1 / 4) f
        {x | x 0 ∈ Set.Icc (-3 : ℝ) 3} ∧
      contractionBoxCondition f (fun _ ↦ 1) (fun x ↦ ((x 0) ^ 2 - 4) ^ 2) (1 / 4) (1 / 2) (1 / 2)
        {x | x 0 ∈ Set.Icc (-3 : ℝ) 3} := by
  refine ⟨?_, ?_⟩
  · rw [lyapunovBoxCondition_iff]
    intro x _
    rcases le_or_gt (1 / 4 : ℝ) (((x 0) ^ 2 - 4) ^ 2) with hge | hlt
    · exact Or.inr hge
    · left
      rcases lt_abs.mp (hwell x hlt) with hpos | hneg
      · rw [lyapunovDiff_apply, hf_pos x hpos.le]
        refine ⟨by rw [hxp0]; linarith [sq_nonneg ((x 0) ^ 2 - 4)], ?_⟩
        rw [Set.mem_ofPred, hxp0]
        exact ⟨by norm_num, by norm_num⟩
      · rw [lyapunovDiff_apply, hf_neg x (by linarith)]
        refine ⟨by rw [hxm0]; linarith [sq_nonneg ((x 0) ^ 2 - 4)], ?_⟩
        rw [Set.mem_ofPred, hxm0]
        exact ⟨by norm_num, by norm_num⟩
  · rw [contractionBoxCondition_iff]
    intro x _ δ hδ
    rcases le_or_gt (1 / 4 : ℝ) (((x 0) ^ 2 - 4) ^ 2) with hxV | hxV
    · exact Or.inr (Or.inr (Or.inl hxV))
    · rcases le_or_gt (1 / 4 : ℝ) ((((x + δ) 0) ^ 2 - 4) ^ 2) with hxdV | hxdV
      · exact Or.inr (Or.inr (Or.inr hxdV))
      · left
        have hδ0 : |δ 0| ≤ 1 / 2 := by
          simpa using (mem_infBall_iff_forall_abs_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hδ 0
        have hδ_bd := abs_le.mp hδ0
        have hx_well := lt_abs.mp (hwell x hxV)
        have hxd_well := lt_abs.mp (hwell (x + δ) hxdV)
        have heq_f : f x = f (x + δ) := by
          rcases hx_well with hx_pos | hx_neg <;> rcases hxd_well with hxd_pos | hxd_neg
          · rw [hf_pos x hx_pos.le, hf_pos (x + δ) hxd_pos.le]
          · exfalso; rw [PiLp.add_apply] at hxd_neg; linarith
          · exfalso; rw [PiLp.add_apply] at hxd_pos; linarith
          · rw [hf_neg x (by linarith), hf_neg (x + δ) (by linarith)]
        rw [contractionMargin_apply, heq_f, sub_self, quadForm_zero, quadForm_one]
        nlinarith [sq_nonneg ‖δ‖]

/-- Counterexample witnessing that even when `0 < ρV` and `ρ ∈ Set.Ioo 0 1` are separated and `f`
and `V ≥ 0` are infinitely smooth on `EuclideanSpace ℝ (Fin 1)`, omitting preconnectedness of
`certifiedSublevel V ρV ℬ` allows `lyapunovBoxCondition V κ ρV f ℬ` and
`contractionBoxCondition f M V ρV ρ ε ℬ` to hold on a nonempty open forward-invariant disconnected
sublevel set while `f` admits distinct fixed points and is therefore not contracting in any metric
on `certifiedSublevel V ρV ℬ`. -/
theorem exists_disconnected_sublevel_counterexample_contractionBoxCondition :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (V : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℬ : Set (EuclideanSpace ℝ (Fin 1)))
      (κ ρV ρ μ ε : ℝ),
      0 < κ ∧ κ < 1 ∧ 0 < ρV ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < μ ∧ 0 < ε ∧
      {x | V x < ρV} ⊆ interior ℬ ∧
      Bornology.IsBounded ℬ ∧
      ContDiff ℝ (⊤ : ℕ∞) V ∧ (∀ x, 0 ≤ V x) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      lyapunovBoxCondition V κ ρV f ℬ ∧
      (certifiedSublevel V ρV ℬ).Nonempty ∧
      IsOpen (certifiedSublevel V ρV ℬ) ∧
      Set.MapsTo f (certifiedSublevel V ρV ℬ) (certifiedSublevel V ρV ℬ) ∧
      UniformContinuousOn M (certifiedSublevel V ρV ℬ) ∧
      (∀ x ∈ certifiedSublevel V ρV ℬ, (M x - μ • 1).PosSemidef) ∧
      contractionBoxCondition f M V ρV ρ ε ℬ ∧
      ¬ IsContractingOn f (certifiedSublevel V ρV ℬ) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let xm : EuclideanSpace ℝ (Fin 1) := (-2 : ℝ) • e₀
  let xp : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (-2 + 4 * Real.smoothTransition ((EuclideanSpace.proj 0 x + 1) / 2)) • e₀
  let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ((x 0) ^ 2 - 4) ^ 2
  let ℬ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-3 : ℝ) 3}
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hxm0 : xm 0 = -2 := by simp [xm, he₀]
  have hxp0 : xp 0 = 2 := by simp [xp, he₀]
  have hf_neg : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 ≤ -1 → f y = xm := fun y hy ↦ by
    have h0 : Real.smoothTransition ((EuclideanSpace.proj 0 y + 1) / 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by change (y 0 + 1) / 2 ≤ 0; linarith)
    simp only [f, xm, h0]
    norm_num
  have hf_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 1 ≤ y 0 → f y = xp := fun y hy ↦ by
    have h1 : Real.smoothTransition ((EuclideanSpace.proj 0 y + 1) / 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by change 1 ≤ (y 0 + 1) / 2; linarith)
    simp only [f, xp, h1]
    norm_num
  have hwell_bounds : ∀ x : EuclideanSpace ℝ (Fin 1), V x < 1 / 4 →
      1 < |x 0| ∧ |x 0| ≤ 5 / 2 := fun x hx ↦ by
    have hlt_abs : |(x 0) ^ 2 - 4| < 1 / 2 := by
      have hsq : |(x 0) ^ 2 - 4| ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [sq_abs]; linarith [show V x < 1 / 4 from hx]
      exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp hsq
    have hband := abs_lt.mp hlt_abs
    have hlo : (1 : ℝ) ^ 2 < |x 0| ^ 2 := by rw [sq_abs]; linarith [hband.1]
    have hhi : |x 0| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith [hband.2]
    exact ⟨(sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp hlo,
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp hhi⟩
  have hsub_int : {x : EuclideanSpace ℝ (Fin 1) | V x < 1 / 4} ⊆ interior ℬ :=
    subset_interior_Icc_box1 (r := 5 / 2) (by norm_num) fun x hx ↦ (hwell_bounds x hx).2
  have hcert_eq : certifiedSublevel V (1 / 4) ℬ = {x | V x < 1 / 4} := by
    rw [certifiedSublevel_def]
    exact Set.inter_eq_left.mpr (hsub_int.trans interior_subset)
  have hxm_mem : xm ∈ certifiedSublevel V (1 / 4) ℬ := by
    rw [hcert_eq, Set.mem_ofPred]; simp [V, hxm0]; norm_num
  have hxp_mem : xp ∈ certifiedSublevel V (1 / 4) ℬ := by
    rw [hcert_eq, Set.mem_ofPred]; simp [V, hxp0]; norm_num
  have hV_cd : ContDiff ℝ (⊤ : ℕ∞) V :=
    ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff).pow 2).sub contDiff_const).pow 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanSpace.proj 0 x + 1) / 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.add contDiff_const).div_const 2
    exact (contDiff_const.add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp hlin))).smul contDiff_const
  have hconds : lyapunovBoxCondition V (1 / 2) (1 / 4) f ℬ ∧
      contractionBoxCondition f M V (1 / 4) (1 / 2) (1 / 2) ℬ :=
    doubleWell_lyapunov_and_contractionBoxCondition hxm0 hxp0 hf_neg hf_pos
      fun x hx ↦ (hwell_bounds x hx).1
  have hinv : Set.MapsTo f (certifiedSublevel V (1 / 4) ℬ) (certifiedSublevel V (1 / 4) ℬ) :=
    mapsTo_certifiedSublevel_of_lyapunovBoxCondition (by norm_num) (by norm_num)
      (fun x _ ↦ sq_nonneg _) hconds.1
  refine ⟨f, M, V, ℬ, 1 / 2, 1 / 4, 1 / 2, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, zero_lt_one, by norm_num,
    hsub_int, isBounded_Icc_box1 3, hV_cd, fun x ↦ sq_nonneg _, hf_cd, hconds.1,
    ⟨xm, hxm_mem⟩, hcert_eq ▸ isOpen_lt hV_cd.continuous continuous_const, hinv,
    uniformContinuous_const.uniformContinuousOn,
    fun _ _ ↦ by dsimp [M]; rw [one_smul, sub_self]; exact .zero,
    hconds.2, fun hcontr ↦ ?_⟩
  have hfix_m : f xm = xm := hf_neg xm (by linarith)
  have hfix_p : f xp = xp := hf_pos xp (by linarith)
  have heq : xm = xp := hcontr.eq_of_isFixedPt hxm_mem hxp_mem hfix_m hfix_p
  have hcoord : xm 0 = xp 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
  linarith

end Counterexamples

/-! ### Section 4.3 Remark: Euclidean bi-Lipschitz distance and trajectory bounds -/

section EuclideanBounds

/-- On an open convex subset `𝒳` of `EuclideanSpace ℝ (Fin n)` where `M` is continuous and obeys
uniform Loewner bounds `μ I ⪯ M z ⪯ η I` (`0 ≤ μ`), `riemannianDist 𝒳 M` satisfies the Euclidean
bi-Lipschitz comparison `√μ * ‖x - y‖ ≤ riemannianDist 𝒳 M x y ≤ √η * ‖x - y‖` for all
`x, y : 𝒳`. -/
theorem riemannianDist_biLipschitz_of_convex {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconv : Convex ℝ 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳)
    {μ η : ℝ} (hμ : 0 ≤ μ)
    (hlb : ∀ z ∈ 𝒳, (M z - μ • 1).PosSemidef)
    (hub : ∀ z ∈ 𝒳, (η • 1 - M z).PosSemidef)
    (x y : 𝒳) :
    √μ * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ riemannianDist 𝒳 M x y ∧
      riemannianDist 𝒳 M x y ≤ √η * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ :=
  ⟨sqrt_mul_norm_le_riemannianDist hopen hconv.isPreconnected hM hμ hlb x y,
    riemannianDist_le_sqrt_mul_norm_of_convex hconv hM hub x y⟩

/-- Under `IsContractionMetric f 𝒳 (riemannianDist 𝒳 M) ρ` on an open convex set `𝒳` with
continuous `M` satisfying `μ I ⪯ M z ⪯ η I` (`0 < μ`, `0 ≤ η`), one-step trajectory differences
`Δₖ = trajectory f k x₀ - trajectory f k y₀` in the Euclidean norm obey
`‖Δₖ‖ ≤ ρ * √(η / μ) * ‖Δₖ₋₁‖` for all `x₀, y₀ ∈ 𝒳` and `1 ≤ k`. -/
theorem norm_trajectory_sub_le_prev_of_convex {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconv : Convex ℝ 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hlb : ∀ z ∈ 𝒳, (M z - μ • 1).PosSemidef)
    (hub : ∀ z ∈ 𝒳, (η • 1 - M z).PosSemidef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hcontr : IsContractionMetric f 𝒳 (riemannianDist 𝒳 M) ρ)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒳) (hy₀ : y₀ ∈ 𝒳)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖trajectory f k x₀ - trajectory f k y₀‖ ≤
      ρ * √(η / μ) * ‖trajectory f (k - 1) x₀ - trajectory f (k - 1) y₀‖ := by
  let xprev : 𝒳 := ⟨trajectory f (k - 1) x₀, trajectory_mem hcontr.mapsTo hx₀ (k - 1)⟩
  let yprev : 𝒳 := ⟨trajectory f (k - 1) y₀, trajectory_mem hcontr.mapsTo hy₀ (k - 1)⟩
  let xcur : 𝒳 := ⟨f xprev, hcontr.mapsTo xprev.2⟩
  let ycur : 𝒳 := ⟨f yprev, hcontr.mapsTo yprev.2⟩
  have hlo := (riemannianDist_biLipschitz_of_convex hopen hconv hM hμ.le hlb hub xcur ycur).1
  have hhi := (riemannianDist_biLipschitz_of_convex hopen hconv hM hμ.le hlb hub xprev yprev).2
  have hstep := hcontr.dist_map_le xprev yprev
  have hchain : √μ * ‖(xcur : EuclideanSpace ℝ (Fin n)) - ycur‖ ≤
      ρ * (√η * ‖(xprev : EuclideanSpace ℝ (Fin n)) - yprev‖) :=
    hlo.trans (hstep.trans (mul_le_mul_of_nonneg_left hhi hcontr.rate_pos.le))
  have hsqrtμ : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hdiv : ‖(xcur : EuclideanSpace ℝ (Fin n)) - ycur‖ ≤
      (ρ * √η * ‖(xprev : EuclideanSpace ℝ (Fin n)) - yprev‖) / √μ :=
    (le_div_iff₀' hsqrtμ).mpr (by linarith)
  have hrhs : (ρ * √η * ‖(xprev : EuclideanSpace ℝ (Fin n)) - yprev‖) / √μ =
      ρ * √(η / μ) * ‖trajectory f (k - 1) x₀ - trajectory f (k - 1) y₀‖ := by
    rw [Real.sqrt_div hη μ]
    ring
  have hkx : trajectory f k x₀ = xcur := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, trajectory_succ]
  have hky : trajectory f k y₀ = ycur := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, trajectory_succ]
  rw [hkx, hky, ← hrhs]
  exact hdiv

/-- Multi-step Euclidean exponential convergence bound on an open convex set `𝒳`: under
`IsContractionMetric f 𝒳 (riemannianDist 𝒳 M) ρ` with continuous `M` satisfying
`μ I ⪯ M z ⪯ η I` (`0 < μ`, `0 ≤ η`), trajectories starting at `x₀, y₀ ∈ 𝒳` satisfy
`‖trajectory f k x₀ - trajectory f k y₀‖ ≤ ρ ^ k * √(η / μ) * ‖x₀ - y₀‖` for every `k : ℕ`. -/
theorem norm_trajectory_sub_le_pow_of_convex {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconv : Convex ℝ 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hlb : ∀ z ∈ 𝒳, (M z - μ • 1).PosSemidef)
    (hub : ∀ z ∈ 𝒳, (η • 1 - M z).PosSemidef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hcontr : IsContractionMetric f 𝒳 (riemannianDist 𝒳 M) ρ)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒳) (hy₀ : y₀ ∈ 𝒳)
    (k : ℕ) :
    ‖trajectory f k x₀ - trajectory f k y₀‖ ≤ ρ ^ k * √(η / μ) * ‖x₀ - y₀‖ := by
  let xk : 𝒳 := ⟨trajectory f k x₀, trajectory_mem hcontr.mapsTo hx₀ k⟩
  let yk : 𝒳 := ⟨trajectory f k y₀, trajectory_mem hcontr.mapsTo hy₀ k⟩
  let xinit : 𝒳 := ⟨x₀, hx₀⟩
  let yinit : 𝒳 := ⟨y₀, hy₀⟩
  have hlo := (riemannianDist_biLipschitz_of_convex hopen hconv hM hμ.le hlb hub xk yk).1
  have hhi := (riemannianDist_biLipschitz_of_convex hopen hconv hM hμ.le hlb hub xinit yinit).2
  have hstep := hcontr.dist_trajectory_le k xinit yinit
  have hchain : √μ * ‖(xk : EuclideanSpace ℝ (Fin n)) - yk‖ ≤
      ρ ^ k * (√η * ‖(xinit : EuclideanSpace ℝ (Fin n)) - yinit‖) :=
    hlo.trans (hstep.trans (mul_le_mul_of_nonneg_left hhi (pow_nonneg hcontr.rate_pos.le k)))
  have hsqrtμ : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hdiv : ‖(xk : EuclideanSpace ℝ (Fin n)) - yk‖ ≤
      (ρ ^ k * √η * ‖(xinit : EuclideanSpace ℝ (Fin n)) - yinit‖) / √μ :=
    (le_div_iff₀' hsqrtμ).mpr (by linarith)
  have hrhs : (ρ ^ k * √η * ‖(xinit : EuclideanSpace ℝ (Fin n)) - yinit‖) / √μ =
      ρ ^ k * √(η / μ) * ‖x₀ - y₀‖ := by
    rw [Real.sqrt_div hη μ]
    ring
  simpa only [xk, yk, hrhs] using hdiv

end EuclideanBounds

end Papers.arxiv_2504_17102
