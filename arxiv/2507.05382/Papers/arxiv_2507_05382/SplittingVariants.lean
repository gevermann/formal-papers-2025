module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Marques Alves, J. E. Navarro Caballero, R. T. Marcavillaca, "An inexact inertial projective
splitting algorithm with strong convergence", arXiv:2507.05382 (v1),
https://arxiv.org/abs/2507.05382. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2507_05382/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2507_05382.Convergence
public import Papers.arxiv_2507_05382.StructuredSteps

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Strong Convergence and Complexity of Forward-Backward and Tseng Projective Splitting

Strong convergence and nonasymptotic iteration-complexity theorems for the Forward-Backward and
Tseng Forward-Backward-Forward double-inertial projective splitting variants from M. Marques Alves,
J. E. Navarro Caballero, and R. T. Marcavillaca, *"An inexact inertial projective splitting
algorithm with strong convergence"* (`arXiv:2507.05382v1`, Section 4), together with a concrete
infinite-dimensional joint realization on $\ell^2(\mathbb{N})$:
- **Forward-Backward inertial projective splitting**: unconditional strong convergence of `fbPSSeq`
  and its primal-dual subproblem sequences to $P_{\mathcal{S}_e}(p^0)$
  (`fbPSSeq_strong_convergence`), $\mathcal{O}(1/\sqrt{k+1})$ residual and $\mathcal{O}(1/(k+1))$
  enlargement-sum complexity with refined Minkowski-sum inclusions
  $y_i^\ell \in (F_i|_{D_i}^{[\varepsilon_i^\ell]} + B_i)(x_i^\ell)$
  (`fbPSSeq_iteration_complexity`), and the combined theorem (`fbPSSeq_convergence_and_complexity`).
- **Tseng Forward-Backward-Forward inertial projective splitting**: unconditional strong convergence
  of `tsengPSSeq` and its primal-dual subproblem sequences to $P_{\mathcal{S}_e}(p^0)$
  (`tsengPSSeq_strong_convergence`), $\mathcal{O}(1/\sqrt{k+1})$ residual complexity with exact
  operator-sum inclusions $y_i^\ell \in (F_i|_{D_i} + B_i)(x_i^\ell)$
  (`tsengPSSeq_iteration_complexity`), and the combined theorem
  (`tsengPSSeq_convergence_and_complexity`).
- **Infinite-dimensional $\ell^2(\mathbb{N})$ joint witness**: concrete $n = 3$ multi-operator
  instance on $\ell^2(\mathbb{N})$ simultaneously satisfying all hypotheses of the general inexact,
  Forward-Backward, and Tseng projective splitting theorems with $d_\gamma(p^0, \mathcal{S}_e) > 0$
  and $P_{\mathcal{S}_e}(p^0) \neq p^0$ (`exists_infiniteDim_l2_joint_witness`).

## Main declarations

`fbPSSeq_strong_convergence`, `fbPSSeq_iteration_complexity`, `fbPSSeq_convergence_and_complexity`,
`tsengPSSeq_strong_convergence`, `tsengPSSeq_iteration_complexity`,
`tsengPSSeq_convergence_and_complexity`, `exists_infiniteDim_l2_joint_witness`.

## Source correspondence

Anchored to `ACM25_PS.tex` (`arXiv:2507.05382v1`):
- `\label{theo:FBComplexity}`: `fbPSSeq_strong_convergence`, `fbPSSeq_iteration_complexity`,
  `fbPSSeq_convergence_and_complexity`.
- `\label{theo:TFBComplexity}`: `tsengPSSeq_strong_convergence`, `tsengPSSeq_iteration_complexity`,
  `tsengPSSeq_convergence_and_complexity`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2507_05382

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

private lemma complexity_const_rearrange (a m M d s b denom : ℝ) (hm : m⁻¹ = M) :
    (a * d / s) * (b / (denom * m)) = (a * M * d / s) * (b / denom) := by
  rw [div_eq_mul_inv b, mul_inv, hm]; ring

/-! ### 1. Strong Convergence and Iteration-Complexity of Forward-Backward Projective Splitting -/

section ForwardBackwardComplexity
variable {γ : ℝ} [Fact (0 < γ)] {n : ℕ}
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

/-- **Strong convergence of Forward-Backward inertial projective splitting**: under cocoercive
single-valued perturbations $F_i$ on $D_i$ ($L_i > 0$), maximally monotone operators $B_i$ with
$\mathrm{dom}(B_i) \subseteq C_i \subseteq D_i$ for nonempty closed convex $C_i$, nonempty composite
solution set, bounded $(\alpha_k)$, and $\ell^2$-summable $(\beta_k)$, `fbPSSeq` converges strongly
to $p^* = P_{\mathcal{S}_e}(p^0) \in \mathcal{S}_e$, `primal pStar` solves the structured composite
inclusion, and all primal-dual subproblem sequences converge strongly to their corresponding limit
coordinates. -/
theorem fbPSSeq_strong_convergence {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαBdd : BddAbove (Set.range α)) (hβSum : Summable (fun k ↦ (β k) ^ 2))
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hCNe : ∀ i, (C i).Nonempty) (hCClosed : ∀ i, IsClosed (C i))
    (hCConv : ∀ i, Convex ℝ (C i)) (hCₙNe : Cₙ.Nonempty) (hCₙClosed : IsClosed Cₙ)
    (hCₙConv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF : ∀ i, IsCocoerciveOn (D i) (L i)⁻¹ (F i)) (hFₙ : IsCocoerciveOn Dₙ Lₙ⁻¹ Fₙ)
    (hsol : (compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)).Nonempty)
    (p₀ : EnlargedSpace γ H₀ H) :
    let S_e := extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
    let pStar := Metric.nearestPointProj S_e p₀
    pStar ∈ S_e ∧
      primal pStar ∈ compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) ∧
      Tendsto (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 pStar) ∧
      Tendsto (fun k ↦ primal (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) atTop
        (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ dual (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (fun k ↦ dualLast G (dual (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k))) atTop
        (𝓝 (dualLast G (dual pStar))) ∧
      (∀ i, Tendsto (fun k ↦ fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (G i (primal pStar)))) ∧
      Tendsto (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 (dualLast G (dual pStar))) := by
  obtain ⟨hlamLow, hlamLH, hlam_i, hlam_n⟩ := fbStepSize_mem_Icc hσ₀ hL hLₙ
  have hrun := (fbPSSeq_isInertialPSRun hσ₀ hσ₁ G hα hβ hB hBₙ hCNe hCClosed hCConv
    hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hF hFₙ p₀).1
  exact inertialPSRun_strong_convergence
    (fun i ↦ isMaximalMonotone_splitOp_of_isCocoerciveOn (hL i) (hB i) (hCClosed i) (hdom i)
      (hCD i) (hF i))
    (isMaximalMonotone_splitOp_of_isCocoerciveOn hLₙ hBₙ hCₙClosed hdomₙ hCDₙ hFₙ)
    hsol hlamLow hlamLH (fun _ i ↦ hlam_i i) (fun _ ↦ hlam_n) hαBdd hβSum hrun

/-- **Pointwise iteration-complexity of Forward-Backward inertial projective splitting**: for
$n \ge 2$ and nontrivial `H₀`, at every horizon $k \ge 0$ there exists an iterate
$\ell \in \{0, \dots, k\}$ satisfying
$y_i^\ell \in (F_i|_{D_i}^{[\varepsilon_i^\ell]} + B_i)(x_i^\ell)$,
$\mathcal{O}(1/\sqrt{k+1})$ primal-dual consensus and optimality residuals, and
$\mathcal{O}(1/(k+1))$ total subproblem enlargement sum with stepsize factor
$\max\{\overline{L}/(2\sigma^2),\, 2\sigma^2/\underline{L}\}$. -/
theorem fbPSSeq_iteration_complexity (hn : 2 ≤ n) [Nontrivial H₀]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαBdd : BddAbove (Set.range α)) (hβSum : Summable (fun k ↦ (β k) ^ 2))
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hCNe : ∀ i, (C i).Nonempty) (hCClosed : ∀ i, IsClosed (C i))
    (hCConv : ∀ i, Convex ℝ (C i)) (hCₙNe : Cₙ.Nonempty) (hCₙClosed : IsClosed Cₙ)
    (hCₙConv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF : ∀ i, IsCocoerciveOn (D i) (L i)⁻¹ (F i)) (hFₙ : IsCocoerciveOn Dₙ Lₙ⁻¹ Fₙ)
    (hsol : (compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)).Nonempty)
    (p₀ : EnlargedSpace γ H₀ H) (k : ℕ) :
    let S_e := extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
    ∃ ℓ ≤ k,
      ((∀ i, fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i ∈
          opAdd (enlargement (fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)
            (ofFunOn (D i) (F i))) (B i) (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) ∧
        fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ ∈
          opAdd (enlargement (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)
            (ofFunOn Dₙ Fₙ)) Bₙ (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)) ∧
      ‖(∑ i, (G i).adjoint (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) +
          fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ‖ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) *
            Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
          ((4 * Real.sqrt γ * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2)) ∧
      (∀ i, ‖fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i -
            G i (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)‖ ≤
          ((n : ℝ) * maxOpNormSq G *
              max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) *
              Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
            ((4 * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2))) ∧
      (∑ i, fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i) +
          fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) *
            Metric.infDist p₀ S_e ^ 2 / ((k : ℝ) + 1)) *
          ((4 * σ ^ 2 * max 1 (1 / γ) * inertialOmega α β) / (1 - σ ^ 2) ^ 2) := by
  obtain ⟨hlamLow, hlamLH, hlam_i, hlam_n⟩ := fbStepSize_mem_Icc hσ₀ hL hLₙ
  obtain ⟨hrun, hmem_add⟩ := fbPSSeq_isInertialPSRun hσ₀ hσ₁ G hα hβ hB hBₙ hCNe hCClosed
    hCConv hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hF hFₙ p₀
  obtain ⟨ℓ, hℓ_le, -, -, hdual, hprim, heps⟩ := inertialPSRun_iteration_complexity hn hsol
    hlamLow hlamLH (fun _ i ↦ hlam_i i) (fun _ ↦ hlam_n) hαBdd hβSum hrun k
  rw [fbPSSeq_zero] at hdual hprim heps
  have hinv := inv_min_fbStepSize_eq hσ₀ hL hLₙ
  refine ⟨ℓ, hℓ_le, hmem_add ℓ,
    hdual.trans_eq (complexity_const_rearrange _ _ _ _ _ _ _ hinv),
    fun i ↦ (hprim i).trans_eq (complexity_const_rearrange _ _ _ _ _ _ _ hinv),
    heps.trans_eq (complexity_const_rearrange _ _ _ _ _ _ _ hinv)⟩

/-- **Strong convergence and iteration-complexity of Forward-Backward inertial projective
splitting**: combined statement pairing strong convergence to $P_{\mathcal{S}_e}(p^0)$ with
pointwise $\mathcal{O}(1/\sqrt{k+1})$ residual and $\mathcal{O}(1/(k+1))$ enlargement-sum
iteration-complexity. -/
theorem fbPSSeq_convergence_and_complexity (hn : 2 ≤ n) [Nontrivial H₀]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαBdd : BddAbove (Set.range α)) (hβSum : Summable (fun k ↦ (β k) ^ 2))
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hCNe : ∀ i, (C i).Nonempty) (hCClosed : ∀ i, IsClosed (C i))
    (hCConv : ∀ i, Convex ℝ (C i)) (hCₙNe : Cₙ.Nonempty) (hCₙClosed : IsClosed Cₙ)
    (hCₙConv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF : ∀ i, IsCocoerciveOn (D i) (L i)⁻¹ (F i)) (hFₙ : IsCocoerciveOn Dₙ Lₙ⁻¹ Fₙ)
    (hsol : (compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)).Nonempty)
    (p₀ : EnlargedSpace γ H₀ H) :
    let S_e := extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
    let pStar := Metric.nearestPointProj S_e p₀
    (pStar ∈ S_e ∧
      primal pStar ∈ compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) ∧
      Tendsto (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 pStar) ∧
      Tendsto (fun k ↦ primal (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) atTop
        (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ dual (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (fun k ↦ dualLast G (dual (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k))) atTop
        (𝓝 (dualLast G (dual pStar))) ∧
      (∀ i, Tendsto (fun k ↦ fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (G i (primal pStar)))) ∧
      Tendsto (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 (dualLast G (dual pStar)))) ∧
    (∀ k : ℕ, ∃ ℓ ≤ k,
      ((∀ i, fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i ∈
          opAdd (enlargement (fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)
            (ofFunOn (D i) (F i))) (B i) (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) ∧
        fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ ∈
          opAdd (enlargement (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)
            (ofFunOn Dₙ Fₙ)) Bₙ (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)) ∧
      ‖(∑ i, (G i).adjoint (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) +
          fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ‖ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) *
            Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
          ((4 * Real.sqrt γ * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2)) ∧
      (∀ i, ‖fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i -
            G i (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)‖ ≤
          ((n : ℝ) * maxOpNormSq G *
              max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) *
              Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
            ((4 * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2))) ∧
      (∑ i, fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i) +
          fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) *
            Metric.infDist p₀ S_e ^ 2 / ((k : ℝ) + 1)) *
          ((4 * σ ^ 2 * max 1 (1 / γ) * inertialOmega α β) / (1 - σ ^ 2) ^ 2)) :=
  ⟨fbPSSeq_strong_convergence hσ₀ hσ₁ hα hβ hαBdd hβSum hB hBₙ hCNe hCClosed hCConv
      hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hF hFₙ hsol p₀,
    fbPSSeq_iteration_complexity hn hσ₀ hσ₁ hα hβ hαBdd hβSum hB hBₙ hCNe hCClosed hCConv
      hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hF hFₙ hsol p₀⟩

end ForwardBackwardComplexity

/-! ### 2. Strong Convergence and Iteration-Complexity of Tseng Projective Splitting -/

section TsengComplexity
variable {γ : ℝ} [Fact (0 < γ)] {n : ℕ}
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

/-- **Strong convergence of Tseng Forward-Backward-Forward inertial projective splitting**: under
monotone $L_i$-Lipschitz perturbations $F_i$ on $D_i$ ($L_i > 0$), maximally monotone operators
$B_i$ with $\mathrm{dom}(B_i) \subseteq C_i \subseteq D_i$ for nonempty closed convex $C_i$,
nonempty composite solution set, bounded $(\alpha_k)$, and $\ell^2$-summable $(\beta_k)$,
`tsengPSSeq` converges strongly to $p^* = P_{\mathcal{S}_e}(p^0) \in \mathcal{S}_e$,
`primal pStar` solves the structured composite inclusion, and all primal-dual subproblem sequences
converge strongly to their corresponding limit coordinates. -/
theorem tsengPSSeq_strong_convergence {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαBdd : BddAbove (Set.range α)) (hβSum : Summable (fun k ↦ (β k) ^ 2))
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hCNe : ∀ i, (C i).Nonempty) (hCClosed : ∀ i, IsClosed (C i))
    (hCConv : ∀ i, Convex ℝ (C i)) (hCₙNe : Cₙ.Nonempty) (hCₙClosed : IsClosed Cₙ)
    (hCₙConv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hFMono : ∀ i, GameTheory.IsMonotoneOperatorOn (D i) (F i))
    (hFₙMono : GameTheory.IsMonotoneOperatorOn Dₙ Fₙ)
    (hFLip : ∀ i, IsLipschitzOnWithConst (D i) (L i) (F i))
    (hFₙLip : IsLipschitzOnWithConst Dₙ Lₙ Fₙ)
    (hsol : (compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)).Nonempty)
    (p₀ : EnlargedSpace γ H₀ H) :
    let S_e := extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
    let pStar := Metric.nearestPointProj S_e p₀
    pStar ∈ S_e ∧
      primal pStar ∈ compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) ∧
      Tendsto (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 pStar) ∧
      Tendsto (fun k ↦ primal (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) atTop
        (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ dual (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (fun k ↦ dualLast G (dual (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k))) atTop
        (𝓝 (dualLast G (dual pStar))) ∧
      (∀ i, Tendsto (fun k ↦ tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (G i (primal pStar)))) ∧
      Tendsto (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop
        (𝓝 (dualLast G (dual pStar))) := by
  obtain ⟨hlamLow, hlamLH, hlam_i, hlam_n⟩ := tsengStepSize_mem_Icc hσ₀ hL hLₙ
  have hrun := (tsengPSSeq_isInertialPSRun hσ₀ hσ₁ G hα hβ hB hBₙ hCNe hCClosed hCConv
    hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hFMono hFₙMono hFLip hFₙLip p₀).1
  exact inertialPSRun_strong_convergence
    (fun i ↦ isMaximalMonotone_splitOp_of_isLipschitzOnWithConst (hL i).le (hB i) (hCClosed i)
      (hdom i) (hCD i) (hFMono i) (hFLip i))
    (isMaximalMonotone_splitOp_of_isLipschitzOnWithConst hLₙ.le hBₙ hCₙClosed hdomₙ hCDₙ
      hFₙMono hFₙLip)
    hsol hlamLow hlamLH (fun _ i ↦ hlam_i i) (fun _ ↦ hlam_n) hαBdd hβSum hrun

/-- **Pointwise iteration-complexity of Tseng Forward-Backward-Forward inertial projective
splitting**: for $n \ge 2$ and nontrivial `H₀`, at every horizon $k \ge 0$ there exists an iterate
$\ell \in \{0, \dots, k\}$ satisfying exact graph inclusions
$y_i^\ell \in (F_i|_{D_i} + B_i)(x_i^\ell)$ and $\mathcal{O}(1/\sqrt{k+1})$ primal-dual consensus
and optimality residuals with stepsize factor $\max\{\overline{L}/\sigma,\, \sigma/\underline{L}\}$.
-/
theorem tsengPSSeq_iteration_complexity (hn : 2 ≤ n) [Nontrivial H₀]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαBdd : BddAbove (Set.range α)) (hβSum : Summable (fun k ↦ (β k) ^ 2))
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hCNe : ∀ i, (C i).Nonempty) (hCClosed : ∀ i, IsClosed (C i))
    (hCConv : ∀ i, Convex ℝ (C i)) (hCₙNe : Cₙ.Nonempty) (hCₙClosed : IsClosed Cₙ)
    (hCₙConv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hFMono : ∀ i, GameTheory.IsMonotoneOperatorOn (D i) (F i))
    (hFₙMono : GameTheory.IsMonotoneOperatorOn Dₙ Fₙ)
    (hFLip : ∀ i, IsLipschitzOnWithConst (D i) (L i) (F i))
    (hFₙLip : IsLipschitzOnWithConst Dₙ Lₙ Fₙ)
    (hsol : (compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)).Nonempty)
    (p₀ : EnlargedSpace γ H₀ H) (k : ℕ) :
    let S_e := extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
    ∃ ℓ ≤ k,
      ((∀ i, tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i ∈
          splitOp (D i) (F i) (B i) (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) ∧
        tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ ∈
          splitOp Dₙ Fₙ Bₙ (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)) ∧
      ‖(∑ i, (G i).adjoint (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) +
          tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ‖ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / σ) (σ / minParam L Lₙ) *
            Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
          ((4 * Real.sqrt γ * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2)) ∧
      ∀ i, ‖tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i -
          G i (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)‖ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / σ) (σ / minParam L Lₙ) *
            Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
          ((4 * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2)) := by
  obtain ⟨hlamLow, hlamLH, hlam_i, hlam_n⟩ := tsengStepSize_mem_Icc hσ₀ hL hLₙ
  obtain ⟨hrun, hmem_split⟩ := tsengPSSeq_isInertialPSRun hσ₀ hσ₁ G hα hβ hB hBₙ hCNe hCClosed
    hCConv hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hFMono hFₙMono
    hFLip hFₙLip p₀
  obtain ⟨ℓ, hℓ_le, -, -, hdual, hprim, -⟩ := inertialPSRun_iteration_complexity hn hsol
    hlamLow hlamLH (fun _ i ↦ hlam_i i) (fun _ ↦ hlam_n) hαBdd hβSum hrun k
  rw [tsengPSSeq_zero] at hdual hprim
  have hinv := inv_min_tsengStepSize_eq hσ₀ hL hLₙ
  exact ⟨ℓ, hℓ_le, hmem_split ℓ,
    hdual.trans_eq (complexity_const_rearrange _ _ _ _ _ _ _ hinv),
    fun i ↦ (hprim i).trans_eq (complexity_const_rearrange _ _ _ _ _ _ _ hinv)⟩

/-- **Strong convergence and iteration-complexity of Tseng Forward-Backward-Forward inertial
projective splitting**: combined statement pairing strong convergence to $P_{\mathcal{S}_e}(p^0)$
with exact operator-sum inclusions and pointwise $\mathcal{O}(1/\sqrt{k+1})$ residual
iteration-complexity. -/
theorem tsengPSSeq_convergence_and_complexity (hn : 2 ≤ n) [Nontrivial H₀]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαBdd : BddAbove (Set.range α)) (hβSum : Summable (fun k ↦ (β k) ^ 2))
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hCNe : ∀ i, (C i).Nonempty) (hCClosed : ∀ i, IsClosed (C i))
    (hCConv : ∀ i, Convex ℝ (C i)) (hCₙNe : Cₙ.Nonempty) (hCₙClosed : IsClosed Cₙ)
    (hCₙConv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hFMono : ∀ i, GameTheory.IsMonotoneOperatorOn (D i) (F i))
    (hFₙMono : GameTheory.IsMonotoneOperatorOn Dₙ Fₙ)
    (hFLip : ∀ i, IsLipschitzOnWithConst (D i) (L i) (F i))
    (hFₙLip : IsLipschitzOnWithConst Dₙ Lₙ Fₙ)
    (hsol : (compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)).Nonempty)
    (p₀ : EnlargedSpace γ H₀ H) :
    let S_e := extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
    let pStar := Metric.nearestPointProj S_e p₀
    (pStar ∈ S_e ∧
      primal pStar ∈ compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) ∧
      Tendsto (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 pStar) ∧
      Tendsto (fun k ↦ primal (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) atTop
        (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ dual (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (fun k ↦ dualLast G (dual (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k))) atTop
        (𝓝 (dualLast G (dual pStar))) ∧
      (∀ i, Tendsto (fun k ↦ tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (G i (primal pStar)))) ∧
      Tendsto (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) atTop
        (𝓝 (dual pStar i))) ∧
      Tendsto (tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop
        (𝓝 (dualLast G (dual pStar)))) ∧
    (∀ k : ℕ, ∃ ℓ ≤ k,
      ((∀ i, tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i ∈
          splitOp (D i) (F i) (B i) (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) ∧
        tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ ∈
          splitOp Dₙ Fₙ Bₙ (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)) ∧
      ‖(∑ i, (G i).adjoint (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i)) +
          tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ‖ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / σ) (σ / minParam L Lₙ) *
            Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
          ((4 * Real.sqrt γ * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2)) ∧
      ∀ i, ‖tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ i -
          G i (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ ℓ)‖ ≤
        ((n : ℝ) * maxOpNormSq G *
            max (maxParam L Lₙ / σ) (σ / minParam L Lₙ) *
            Metric.infDist p₀ S_e / Real.sqrt ((k : ℝ) + 1)) *
          ((4 * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) / (1 - σ ^ 2))) :=
  ⟨tsengPSSeq_strong_convergence hσ₀ hσ₁ hα hβ hαBdd hβSum hB hBₙ hCNe hCClosed hCConv
      hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hFMono hFₙMono hFLip hFₙLip hsol
      p₀,
    tsengPSSeq_iteration_complexity hn hσ₀ hσ₁ hα hβ hαBdd hβSum hB hBₙ hCNe hCClosed
      hCConv hCₙNe hCₙClosed hCₙConv hdom hdomₙ hCD hCDₙ hL hLₙ hFMono hFₙMono hFLip
      hFₙLip hsol p₀⟩

end TsengComplexity

/-! ### 3. Infinite-Dimensional $\ell^2(\mathbb{N})$ Joint Non-Vacuity Witness -/

section InfiniteDimWitness

/-- Local positivity witness `0 < (2 : ℝ)` for `EnlargedSpace 2` in the $\ell^2(\mathbb{N})$
realization. -/
local instance factTwoPos : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩

private lemma not_finiteDimensional_l2_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  exact not_finite_iff_infinite.mpr inferInstance
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

private lemma summable_inv_nat_add_two_sq :
    Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ 2) := by
  have hshift : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine hshift.congr fun k ↦ ?_
  push_cast; rw [one_div, inv_pow]

/-- **Infinite-dimensional intended-domain joint non-vacuity witness**: on the genuinely
infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}) = \mathrm{lp}(\mathbb{N}, 2)$
with $n = 3$ blocks, distinct non-identity bounded linear operators $G_1 = 2 I$ and
$G_2 = \frac{1}{2} I$, proper nonempty closed convex half-spaces
$C_i = \{x \in \ell^2(\mathbb{N}) \mid x_0 \ge 0\}$, maximally monotone normal cones
$B_i = N_{C_i}$, cocoercive and Lipschitz operators $F_i = I$, metric weight $\gamma = 2$,
error tolerance $\sigma = 1/2$, strictly positive double-inertial sequences
$\alpha_k = 1/3$ and $\beta_k = 1/(k + 2)$, and an infeasible initial point
$p^0 \notin \mathcal{S}_e$, all hypotheses of the general inexact, Forward-Backward, and
Tseng projective splitting theorems hold simultaneously, $d_\gamma(p^0, \mathcal{S}_e) > 0$,
and both `fbPSSeq` and `tsengPSSeq` converge strongly to $P_{\mathcal{S}_e}(p^0) \neq p^0$. -/
theorem exists_infiniteDim_l2_joint_witness :
    let ℓ2 : Type := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ ℓ2 ∧
      Nontrivial ℓ2 ∧
      ∃ (σ : ℝ) (G : Fin (3 - 1) → ℓ2 →L[ℝ] ℓ2)
        (C D : Fin (3 - 1) → Set ℓ2) (F : Fin (3 - 1) → ℓ2 → ℓ2)
        (B : Fin (3 - 1) → ℓ2 → Set ℓ2) (L : Fin (3 - 1) → ℝ)
        (Cₙ Dₙ : Set ℓ2) (Fₙ : ℓ2 → ℓ2) (Bₙ : ℓ2 → Set ℓ2) (Lₙ : ℝ)
        (α β : ℕ → ℝ) (p₀ : EnlargedSpace (2 : ℝ) ℓ2 (fun _ ↦ ℓ2)),
        let T := fun i ↦ splitOp (D i) (F i) (B i)
        let Tₙ := splitOp Dₙ Fₙ Bₙ
        let S_e := extendedSolSet (2 : ℝ) G T Tₙ
        let pStar := Metric.nearestPointProj S_e p₀
        σ = 1 / 2 ∧ 0 < σ ∧ σ < 1 ∧
        G 0 ≠ G 1 ∧ (∀ i, G i ≠ ContinuousLinearMap.id ℝ ℓ2) ∧ (∀ i, G i ≠ 0) ∧
        (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧
        BddAbove (Set.range α) ∧ Summable (fun k ↦ (β k) ^ 2) ∧
        (∀ i, IsMaximalMonotone (B i)) ∧ IsMaximalMonotone Bₙ ∧
        (∀ i, IsMaximalMonotone (T i)) ∧ IsMaximalMonotone Tₙ ∧
        (∀ i, (C i).Nonempty) ∧ (∀ i, IsClosed (C i)) ∧ (∀ i, Convex ℝ (C i)) ∧
        (∀ i, C i ≠ Set.univ) ∧
        Cₙ.Nonempty ∧ IsClosed Cₙ ∧ Convex ℝ Cₙ ∧ Cₙ ≠ Set.univ ∧
        (∀ i, effectiveDomain (B i) = C i) ∧ effectiveDomain Bₙ = Cₙ ∧
        (∀ i, C i ⊆ D i) ∧ Cₙ ⊆ Dₙ ∧
        (∀ i, 0 < L i) ∧ 0 < Lₙ ∧
        (∀ i, IsCocoerciveOn (D i) (L i)⁻¹ (F i)) ∧ IsCocoerciveOn Dₙ Lₙ⁻¹ Fₙ ∧
        (∀ i, GameTheory.IsMonotoneOperatorOn (D i) (F i)) ∧
        GameTheory.IsMonotoneOperatorOn Dₙ Fₙ ∧
        (∀ i, IsLipschitzOnWithConst (D i) (L i) (F i)) ∧
        IsLipschitzOnWithConst Dₙ Lₙ Fₙ ∧
        (compositeSolSet G T Tₙ).Nonempty ∧
        0 < 2 * σ ^ 2 / maxParam L Lₙ ∧
        2 * σ ^ 2 / maxParam L Lₙ ≤ 2 * σ ^ 2 / minParam L Lₙ ∧
        (∀ i, fbStepSize σ (L i) ∈
          Set.Icc (2 * σ ^ 2 / maxParam L Lₙ) (2 * σ ^ 2 / minParam L Lₙ)) ∧
        fbStepSize σ Lₙ ∈ Set.Icc (2 * σ ^ 2 / maxParam L Lₙ) (2 * σ ^ 2 / minParam L Lₙ) ∧
        0 < σ / maxParam L Lₙ ∧ σ / maxParam L Lₙ ≤ σ / minParam L Lₙ ∧
        (∀ i, tsengStepSize σ (L i) ∈ Set.Icc (σ / maxParam L Lₙ) (σ / minParam L Lₙ)) ∧
        tsengStepSize σ Lₙ ∈ Set.Icc (σ / maxParam L Lₙ) (σ / minParam L Lₙ) ∧
        IsInertialPSRun σ G T Tₙ (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) α β
          (fun _ i ↦ fbStepSize σ (L i)) (fun _ ↦ fbStepSize σ Lₙ)
          (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) ∧
        IsInertialPSRun σ G T Tₙ (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) α β
          (fun _ i ↦ tsengStepSize σ (L i)) (fun _ ↦ tsengStepSize σ Lₙ)
          (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
          (tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) 0 0 ∧
        p₀ ∉ S_e ∧ 0 < Metric.infDist p₀ S_e ∧ pStar ∈ S_e ∧ pStar ≠ p₀ ∧
        Tendsto (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 pStar) ∧
        Tendsto (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) atTop (𝓝 pStar) := by
  let ℓ2 : Type := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : ℓ2 := lp.single 2 0 (1 : ℝ)
  have he₀_apply : e₀ 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hzero_apply : (0 : ℓ2) 0 = 0 := by rw [lp.coeFn_zero]; rfl
  have hnt : Nontrivial ℓ2 := ⟨⟨0, e₀, fun h ↦ by
    have h0 := congrArg (fun x : ℓ2 ↦ x 0) h
    rw [hzero_apply, he₀_apply] at h0; exact zero_ne_one h0⟩⟩
  refine ⟨not_finiteDimensional_l2_nat, hnt, ?_⟩
  let σ : ℝ := 1 / 2
  have hσ₀ : 0 < σ := by norm_num [σ]
  have hσ₁ : σ < 1 := by norm_num [σ]
  let G : Fin (3 - 1) → ℓ2 →L[ℝ] ℓ2 := fun i ↦
    if i = 0 then (2 : ℝ) • ContinuousLinearMap.id ℝ ℓ2
    else (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℓ2
  let ev₀ : ℓ2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let C₀ : Set ℓ2 := {x : ℓ2 | 0 ≤ x 0}
  have hC₀_eq : C₀ = ev₀ ⁻¹' Set.Ici (0 : ℝ) := rfl
  have hzero_mem_C₀ : (0 : ℓ2) ∈ C₀ := by change 0 ≤ (0 : ℓ2) 0; rw [hzero_apply]
  have hC₀_ne : C₀.Nonempty := ⟨0, hzero_mem_C₀⟩
  have hC₀_closed : IsClosed C₀ := hC₀_eq ▸ isClosed_Ici.preimage ev₀.continuous
  have hC₀_conv : Convex ℝ C₀ := hC₀_eq ▸ (convex_Ici (0 : ℝ)).linear_preimage ev₀.toLinearMap
  have hneg_notMem : -e₀ ∉ C₀ := by
    change ¬ (0 ≤ (-e₀) 0); rw [lp.coeFn_neg, Pi.neg_apply, he₀_apply]; norm_num
  have hC₀_ne_univ : C₀ ≠ Set.univ := fun hu ↦ hneg_notMem (hu ▸ mem_univ (-e₀))
  let B₀ : ℓ2 → Set ℓ2 := VariationalAnalysis.convexNormalCone C₀
  have hB₀ : IsMaximalMonotone B₀ :=
    isMaximalMonotone_convexNormalCone hC₀_ne hC₀_closed hC₀_conv
  have hzero_mem_B₀ : ∀ {x : ℓ2}, x ∈ C₀ → (0 : ℓ2) ∈ B₀ x := fun hx ↦
    VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨hx, fun y _ ↦ by simp⟩
  have hdom_B₀ : effectiveDomain B₀ = C₀ := by
    ext x; rw [mem_effectiveDomain_iff]; exact
      ⟨fun ⟨v, hv⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1,
        fun hx ↦ ⟨0, hzero_mem_B₀ hx⟩⟩
  have hF₀_coco : IsCocoerciveOn C₀ (1 : ℝ)⁻¹ (id : ℓ2 → ℓ2) := fun x y _ _ ↦ by
    rw [id, id, inv_one, one_mul, real_inner_self_eq_norm_sq]
  have hF₀_mono : GameTheory.IsMonotoneOperatorOn C₀ (id : ℓ2 → ℓ2) :=
    hF₀_coco.isMonotoneOperatorOn (by positivity)
  have hF₀_lip : IsLipschitzOnWithConst C₀ 1 (id : ℓ2 → ℓ2) :=
    isLipschitzOnWithConst_of_isCocoerciveOn one_pos hF₀_coco
  let C : Fin (3 - 1) → Set ℓ2 := fun _ ↦ C₀
  let B : Fin (3 - 1) → ℓ2 → Set ℓ2 := fun _ ↦ B₀
  let F : Fin (3 - 1) → ℓ2 → ℓ2 := fun _ ↦ id
  let L : Fin (3 - 1) → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun _ ↦ 1 / 3
  let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let p₀ : EnlargedSpace (2 : ℝ) ℓ2 (fun _ : Fin (3 - 1) ↦ ℓ2) := mkEnlarged (-e₀) 0
  have hα_pos : ∀ k, 0 < α k := fun _ ↦ by norm_num [α]
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ one_div_pos.mpr (by positivity)
  have hα_bdd : BddAbove (Set.range α) := ⟨1 / 3, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hev_smul : ∀ c : ℝ, ev₀ ((c • ContinuousLinearMap.id ℝ ℓ2) e₀) = c := fun c ↦ by
    change ev₀ (c • e₀) = c
    rw [map_smul, lp.evalCLM_apply, he₀_apply, smul_eq_mul, mul_one]
  have hev_G0 : ev₀ (G 0 e₀) = 2 := hev_smul 2
  have hev_G1 : ev₀ (G 1 e₀) = 1 / 2 := hev_smul (1 / 2)
  have hG01 : G 0 ≠ G 1 := fun h ↦ by
    have hv := congrArg (fun T : ℓ2 →L[ℝ] ℓ2 ↦ ev₀ (T e₀)) h
    rw [hev_G0, hev_G1] at hv; norm_num at hv
  have hG_ne_id : ∀ i, G i ≠ ContinuousLinearMap.id ℝ ℓ2 := fun i h ↦ by
    have hv := congrArg (fun T : ℓ2 →L[ℝ] ℓ2 ↦ ev₀ (T e₀)) h
    have hid : ev₀ (ContinuousLinearMap.id ℝ ℓ2 e₀) = 1 := by
      rw [ContinuousLinearMap.id_apply, lp.evalCLM_apply, he₀_apply]
    fin_cases i
    · change ev₀ (G 0 e₀) = _ at hv; rw [hev_G0, hid] at hv; norm_num at hv
    · change ev₀ (G 1 e₀) = _ at hv; rw [hev_G1, hid] at hv; norm_num at hv
  have hG_ne_zero : ∀ i, G i ≠ 0 := fun i h ↦ by
    have hv := congrArg (fun T : ℓ2 →L[ℝ] ℓ2 ↦ ev₀ (T e₀)) h
    have hz : ev₀ ((0 : ℓ2 →L[ℝ] ℓ2) e₀) = 0 := by change ev₀ 0 = 0; exact map_zero ev₀
    fin_cases i
    · change ev₀ (G 0 e₀) = _ at hv; rw [hev_G0, hz] at hv; norm_num at hv
    · change ev₀ (G 1 e₀) = _ at hv; rw [hev_G1, hz] at hv; norm_num at hv
  have hT₀ : IsMaximalMonotone (splitOp C₀ (id : ℓ2 → ℓ2) B₀) :=
    isMaximalMonotone_splitOp_of_isCocoerciveOn one_pos hB₀ hC₀_closed hdom_B₀.le Subset.rfl
      hF₀_coco
  have hzero_split : (0 : ℓ2) ∈ splitOp C₀ (id : ℓ2 → ℓ2) B₀ 0 :=
    mem_splitOp_iff.mpr ⟨hzero_mem_C₀, 0, hzero_mem_B₀ hzero_mem_C₀, add_zero 0⟩
  have hsol : (compositeSolSet G (fun _ ↦ splitOp C₀ id B₀) (splitOp C₀ id B₀)).Nonempty :=
    ⟨0, mem_compositeSolSet_iff.mpr ⟨0, fun i ↦ by rw [map_zero]; exact hzero_split,
      by rw [dualLast_zero]; exact hzero_split⟩⟩
  have hp₀_notMem :
      p₀ ∉ extendedSolSet (2 : ℝ) G (fun _ ↦ splitOp C₀ id B₀) (splitOp C₀ id B₀) := fun hp ↦ by
    obtain ⟨hx_C, -⟩ := mem_splitOp_iff.mp (mem_extendedSolSet_iff.mp hp).2
    rw [primal_mkEnlarged] at hx_C; exact hneg_notMem hx_C
  have hS_ne :
      (extendedSolSet (2 : ℝ) G (fun _ ↦ splitOp C₀ id B₀) (splitOp C₀ id B₀)).Nonempty :=
    (extendedSolSet_nonempty_iff (2 : ℝ) G _ _).mpr hsol
  have hS_cl : IsClosed (extendedSolSet (2 : ℝ) G (fun _ ↦ splitOp C₀ id B₀) (splitOp C₀ id B₀)) :=
    isClosed_extendedSolSet G (fun _ ↦ hT₀) hT₀
  have hdist_pos : 0 < Metric.infDist p₀
      (extendedSolSet (2 : ℝ) G (fun _ ↦ splitOp C₀ id B₀) (splitOp C₀ id B₀)) :=
    (hS_cl.notMem_iff_infDist_pos hS_ne).mp hp₀_notMem
  obtain ⟨hfb_low, hfb_lh, hfb_i, hfb_n⟩ :=
    fbStepSize_mem_Icc hσ₀ (L := L) (Lₙ := 1) (fun _ ↦ one_pos) one_pos
  obtain ⟨hts_low, hts_lh, hts_i, hts_n⟩ :=
    tsengStepSize_mem_Icc hσ₀ (L := L) (Lₙ := 1) (fun _ ↦ one_pos) one_pos
  have hfb_run := (fbPSSeq_isInertialPSRun hσ₀ hσ₁ G (fun k ↦ (hα_pos k).le)
    (fun k ↦ (hβ_pos k).le) (fun _ ↦ hB₀) hB₀ (fun _ ↦ hC₀_ne) (fun _ ↦ hC₀_closed)
    (fun _ ↦ hC₀_conv) hC₀_ne hC₀_closed hC₀_conv (fun _ ↦ hdom_B₀.le) hdom_B₀.le
    (fun _ ↦ Subset.rfl) Subset.rfl (fun _ ↦ one_pos) one_pos (fun _ ↦ hF₀_coco) hF₀_coco p₀).1
  have htseng_run := (tsengPSSeq_isInertialPSRun hσ₀ hσ₁ G (fun k ↦ (hα_pos k).le)
    (fun k ↦ (hβ_pos k).le) (fun _ ↦ hB₀) hB₀ (fun _ ↦ hC₀_ne) (fun _ ↦ hC₀_closed)
    (fun _ ↦ hC₀_conv) hC₀_ne hC₀_closed hC₀_conv (fun _ ↦ hdom_B₀.le) hdom_B₀.le
    (fun _ ↦ Subset.rfl) Subset.rfl (fun _ ↦ one_pos) one_pos (fun _ ↦ hF₀_mono) hF₀_mono
    (fun _ ↦ hF₀_lip) hF₀_lip p₀).1
  have hfb_conv := fbPSSeq_strong_convergence hσ₀ hσ₁ (fun k ↦ (hα_pos k).le)
    (fun k ↦ (hβ_pos k).le) hα_bdd summable_inv_nat_add_two_sq (fun _ ↦ hB₀) hB₀
    (fun _ ↦ hC₀_ne) (fun _ ↦ hC₀_closed) (fun _ ↦ hC₀_conv) hC₀_ne hC₀_closed hC₀_conv
    (fun _ ↦ hdom_B₀.le) hdom_B₀.le (fun _ ↦ Subset.rfl) Subset.rfl (fun _ ↦ one_pos) one_pos
    (fun _ ↦ hF₀_coco) hF₀_coco hsol p₀
  have htseng_conv := tsengPSSeq_strong_convergence hσ₀ hσ₁ (fun k ↦ (hα_pos k).le)
    (fun k ↦ (hβ_pos k).le) hα_bdd summable_inv_nat_add_two_sq (fun _ ↦ hB₀) hB₀
    (fun _ ↦ hC₀_ne) (fun _ ↦ hC₀_closed) (fun _ ↦ hC₀_conv) hC₀_ne hC₀_closed hC₀_conv
    (fun _ ↦ hdom_B₀.le) hdom_B₀.le (fun _ ↦ Subset.rfl) Subset.rfl (fun _ ↦ one_pos) one_pos
    (fun _ ↦ hF₀_mono) hF₀_mono (fun _ ↦ hF₀_lip) hF₀_lip hsol p₀
  exact ⟨σ, G, C, C, F, B, L, C₀, C₀, id, B₀, 1, α, β, p₀, rfl, hσ₀, hσ₁,
    hG01, hG_ne_id, hG_ne_zero, hα_pos, hβ_pos, hα_bdd, summable_inv_nat_add_two_sq,
    fun _ ↦ hB₀, hB₀, fun _ ↦ hT₀, hT₀, fun _ ↦ hC₀_ne, fun _ ↦ hC₀_closed,
    fun _ ↦ hC₀_conv, fun _ ↦ hC₀_ne_univ, hC₀_ne, hC₀_closed, hC₀_conv, hC₀_ne_univ,
    fun _ ↦ hdom_B₀, hdom_B₀, fun _ ↦ Subset.rfl, Subset.rfl, fun _ ↦ one_pos, one_pos,
    fun _ ↦ hF₀_coco, hF₀_coco, fun _ ↦ hF₀_mono, hF₀_mono, fun _ ↦ hF₀_lip, hF₀_lip,
    hsol, hfb_low, hfb_lh, hfb_i, hfb_n, hts_low, hts_lh, hts_i, hts_n,
    hfb_run, htseng_run, hp₀_notMem, hdist_pos, hfb_conv.1,
    fun heq ↦ hp₀_notMem (heq ▸ hfb_conv.1), hfb_conv.2.2.1, htseng_conv.2.2.1⟩

end InfiniteDimWitness

end Papers.arxiv_2507_05382
