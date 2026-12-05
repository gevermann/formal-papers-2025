module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_16489.PolydiskEmbedding

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-!
# Polydisk Function Spaces and Poisson Integrals on $\mathbb{D}^n$

Shared definitions for the polydisk adaptation (Remark, lines 285--287) of Mario P. Maletzki,
*"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits"* (`arXiv:2511.16489v1`):

* `BoundedNHarmonicPolydisk n`: the complex Banach space $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ of
  bounded continuous complex-valued $n$-harmonic (separately harmonic in each complex coordinate)
  functions on the unit polydisk $\mathbb{D}^n = B(0, 1) \subseteq \mathbb{C}^n$.
* `hInftyPolydiskToBoundedNHarmonic n`: the canonical linear isometry
  $H^\infty(\mathbb{D}^n) \hookrightarrow h^\infty_{\mathbb{C}}(\mathbb{D}^n)$.
* `starBoundedNHarmonicPolydisk n`: pointwise complex conjugation on
  $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$.
* `polydiskPoissonIntegral n` and `polydiskPoissonIntegralReal n`: the polydisk Poisson integral
  of $f \in L^1(\mathbb{T}^n)$ against the product Poisson kernel $P_z(\zeta) = \prod_i
  P_{z_i}(\zeta_i)$.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

private lemma update_mem_polydisk {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    Function.update z.1 i w ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [Function.update_self] using mem_ball_zero_iff.mp hw
  · rw [Function.update_of_ne hj]
    exact (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp z.2) j

/-- The complex Banach subspace $h^\infty_{\mathbb{C}}(\mathbb{D}^n) \subseteq C_b(\mathbb{D}^n,
\mathbb{C})$ of bounded continuous complex-valued $n$-harmonic functions on the unit polydisk
$\mathbb{D}^n = B(0, 1) \subseteq \mathbb{C}^n$, i.e., functions whose zero-extension is harmonic
in each complex coordinate $w \in \mathbb{D}$ separately when the remaining coordinates are fixed.
-/
def BoundedNHarmonicPolydisk (n : ℕ) : Submodule ℂ (ball (0 : Fin n → ℂ) 1 →ᵇ ℂ) where
  carrier :=
    {u : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ |
      ∀ (i : Fin n) (z : ball (0 : Fin n → ℂ) 1),
        HarmonicOnNhd
          (fun w : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i w))
          (ball 0 1)}
  add_mem' {u v} hu hv i z w hw := by
    have heq :
        (fun t : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) (u + v) (Function.update z.1 i t)) =ᶠ[
          𝓝 w]
        fun t : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i t) +
            bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) v (Function.update z.1 i t) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      have hmem := update_mem_polydisk z i ht
      rw [bcfZeroExtendOn_of_mem _ _ hmem, bcfZeroExtendOn_of_mem _ _ hmem,
        bcfZeroExtendOn_of_mem _ _ hmem]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr ((hu i z w hw).add (hv i z w hw))
  zero_mem' i z w hw := by
    have heq :
        (fun t : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) (0 : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ)
            (Function.update z.1 i t)) =ᶠ[𝓝 w]
        fun _ : ℂ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      rw [bcfZeroExtendOn_of_mem _ _ (update_mem_polydisk z i ht)]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr (harmonicAt_const 0)
  smul_mem' c {u} hu i z w hw := by
    have heq :
        (fun t : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) (c • u) (Function.update z.1 i t)) =ᶠ[𝓝 w]
        fun t : ℂ ↦
          ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ)
            (bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i t)) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      have hmem := update_mem_polydisk z i ht
      rw [bcfZeroExtendOn_of_mem _ _ hmem, bcfZeroExtendOn_of_mem _ _ hmem]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr
      ((hu i z w hw).comp_CLM ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ))

/-- Membership characterization for `BoundedNHarmonicPolydisk`. -/
@[simp, grind =]
theorem mem_BoundedNHarmonicPolydisk_iff {n : ℕ} {u : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ} :
    u ∈ BoundedNHarmonicPolydisk n ↔
      ∀ (i : Fin n) (z : ball (0 : Fin n → ℂ) 1),
        HarmonicOnNhd
          (fun w : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i w))
          (ball 0 1) := by
  rw [BoundedNHarmonicPolydisk]
  rfl

/-- Explicit carrier formula for `BoundedNHarmonicPolydisk`. -/
theorem boundedNHarmonicPolydisk_def (n : ℕ) :
    (BoundedNHarmonicPolydisk n : Set (ball (0 : Fin n → ℂ) 1 →ᵇ ℂ)) =
      {u : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ |
        ∀ (i : Fin n) (z : ball (0 : Fin n → ℂ) 1),
          HarmonicOnNhd
            (fun w : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i w))
            (ball 0 1)} := by
  rw [BoundedNHarmonicPolydisk]
  rfl

/-- Norm-closedness of $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ inside
$C_b(\mathbb{D}^n, \mathbb{C})$. -/
theorem isClosed_BoundedNHarmonicPolydisk (n : ℕ) :
    IsClosed (BoundedNHarmonicPolydisk n : Set (ball (0 : Fin n → ℂ) 1 →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro U u hU hlim
  rw [SetLike.mem_coe, mem_BoundedNHarmonicPolydisk_iff]
  intro i z
  have hunif :
      TendstoUniformlyOn
        (fun k (w : ℂ) ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) (U k) (Function.update z.1 i w))
        (fun w : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i w))
        atTop (ball 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with k hk w hw
    have hmem := update_mem_polydisk z i hw
    rw [bcfZeroExtendOn_of_mem _ _ hmem, bcfZeroExtendOn_of_mem _ _ hmem, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨_, hmem⟩).trans_lt hk
  have hre : HarmonicOnNhd
      (Complex.reCLM ∘ fun w : ℂ ↦
        bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i w))
      (ball 0 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun k ↦
        ((mem_BoundedNHarmonicPolydisk_iff.mp (hU k) i z).comp_CLM Complex.reCLM))
      (Complex.reCLM.uniformContinuous.comp_tendstoUniformlyOn hunif).tendstoLocallyUniformlyOn
  have him : HarmonicOnNhd
      (Complex.imCLM ∘ fun w : ℂ ↦
        bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i w))
      (ball 0 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun k ↦
        ((mem_BoundedNHarmonicPolydisk_iff.mp (hU k) i z).comp_CLM Complex.imCLM))
      (Complex.imCLM.uniformContinuous.comp_tendstoUniformlyOn hunif).tendstoLocallyUniformlyOn
  intro w hw
  let mulICLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have heq :
      (fun t : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i t)) =
      fun t : ℂ ↦
        Complex.ofRealCLM ((Complex.reCLM ∘ fun s : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i s)) t) +
        mulICLM ((Complex.imCLM ∘ fun s : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u (Function.update z.1 i s)) t) := by
    ext t
    simp [mulICLM, Complex.re_add_im]
  rw [heq]
  exact ((hre w hw).comp_CLM Complex.ofRealCLM).add ((him w hw).comp_CLM mulICLM)

/-- Complete complex Banach-space instance on $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$. -/
instance instCompleteSpaceBoundedNHarmonicPolydisk (n : ℕ) :
    CompleteSpace (BoundedNHarmonicPolydisk n) :=
  (isClosed_BoundedNHarmonicPolydisk n).completeSpace_coe

/-- Canonical linear isometric embedding
$H^\infty(\mathbb{D}^n) \hookrightarrow h^\infty_{\mathbb{C}}(\mathbb{D}^n)$. -/
def hInftyPolydiskToBoundedNHarmonic (n : ℕ) :
    HInftyAlg (ball (0 : Fin n → ℂ) 1) →ₗᵢ[ℂ] BoundedNHarmonicPolydisk n where
  toFun f := ⟨f.1, mem_BoundedNHarmonicPolydisk_iff.mpr fun i z ↦ by
    have hupd : Differentiable ℂ (fun w : ℂ ↦ Function.update z.1 i w) := by
      rw [differentiable_pi]
      intro j
      by_cases hj : j = i
      · subst hj
        simp [Function.update_self]
      · simp_rw [Function.update_of_ne hj]
        exact differentiable_const (z.1 j)
    have hcomp : DifferentiableOn ℂ
        (fun w : ℂ ↦ bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) f.1 (Function.update z.1 i w))
        (ball 0 1) :=
      (mem_hInftyAlg_iff.mp f.2).comp hupd.differentiableOn fun w hw ↦ update_mem_polydisk z i hw
    exact fun w hw ↦ (hcomp.analyticOnNhd isOpen_ball w hw).harmonicAt⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem coe_hInftyPolydiskToBoundedNHarmonic (n : ℕ)
    (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) :
    (hInftyPolydiskToBoundedNHarmonic n f : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ) = f.1 := by
  rw [hInftyPolydiskToBoundedNHarmonic]
  rfl

/-- `BoundedNHarmonicPolydisk n` is nontrivial for every dimension `n : ℕ` (witnessed by `1`). -/
instance instNontrivialBoundedNHarmonicPolydisk (n : ℕ) :
    Nontrivial (BoundedNHarmonicPolydisk n) :=
  ⟨⟨hInftyPolydiskToBoundedNHarmonic n 1, 0, fun h ↦ by
    have h0 := congrArg
      (fun u : BoundedNHarmonicPolydisk n ↦ u.1 ⟨0, mem_ball_self zero_lt_one⟩) h
    exact one_ne_zero h0⟩⟩

/-- Pointwise complex conjugation on $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$. -/
def starBoundedNHarmonicPolydisk (n : ℕ) (u : BoundedNHarmonicPolydisk n) :
    BoundedNHarmonicPolydisk n :=
  let U : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ star (u.1 z)) (continuous_star.comp u.1.continuous)
      ‖u.1‖ fun z ↦ by simpa using u.1.norm_coe_le_norm z
  ⟨U, mem_BoundedNHarmonicPolydisk_iff.mpr fun i z w hw ↦ by
    have heq :
        (fun t : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) U (Function.update z.1 i t)) =ᶠ[𝓝 w]
        fun t : ℂ ↦
          Complex.conjCLE
            (bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) u.1 (Function.update z.1 i t)) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      have hmem := update_mem_polydisk z i ht
      rw [bcfZeroExtendOn_of_mem _ _ hmem, bcfZeroExtendOn_of_mem _ _ hmem]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr
      ((mem_BoundedNHarmonicPolydisk_iff.mp u.2 i z w hw).comp_CLM
        (Complex.conjCLE : ℂ →L[ℝ] ℂ))⟩

@[simp, grind =]
theorem coe_starBoundedNHarmonicPolydisk (n : ℕ) (u : BoundedNHarmonicPolydisk n)
    (z : ball (0 : Fin n → ℂ) 1) :
    (starBoundedNHarmonicPolydisk n u).1 z = star (u.1 z) := by
  rw [starBoundedNHarmonicPolydisk]
  rfl

/-- Polydisk Poisson integral of $f \in L^1(\mathbb{T}^n)$ with respect to `torusCircleMeasure n`.
-/
def polydiskPoissonIntegral (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n)) (z : Fin n → ℂ) : ℂ :=
  ∫ ζ : Fin n → Circle,
    (polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * f ζ
      ∂(torusCircleMeasure n)

/-- Explicit definition of `polydiskPoissonIntegral`. -/
theorem polydiskPoissonIntegral_def (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : Fin n → ℂ) :
    polydiskPoissonIntegral n f z =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * f ζ
          ∂(torusCircleMeasure n) := by
  rw [polydiskPoissonIntegral]

/-- Polydisk Poisson integral of a real-valued function $f \in L^1(\mathbb{T}^n, \mathbb{R})$. -/
def polydiskPoissonIntegralReal (n : ℕ) (f : Lp ℝ 1 (torusCircleMeasure n))
    (z : Fin n → ℂ) : ℝ :=
  ∫ ζ : Fin n → Circle,
    polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * f ζ
      ∂(torusCircleMeasure n)

/-- Explicit definition of `polydiskPoissonIntegralReal`. -/
theorem polydiskPoissonIntegralReal_def (n : ℕ) (f : Lp ℝ 1 (torusCircleMeasure n))
    (z : Fin n → ℂ) :
    polydiskPoissonIntegralReal n f z =
      ∫ ζ : Fin n → Circle,
        polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * f ζ
          ∂(torusCircleMeasure n) := by
  rw [polydiskPoissonIntegralReal]

end Papers.arxiv_2511_16489
