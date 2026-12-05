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

public import Papers.arxiv_2511_16489.HarmonicIsomorphism
public import Papers.arxiv_2511_16489.PolydiskDefs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Coordinate Disintegration and $n$-Harmonicity of Polydisk Poisson Integrals

Coordinate-disintegration and $n$-harmonicity results for the polydisk adaptation (Remark, lines
285--287) of Mario P. Maletzki, *"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$:
a proof without non-tangential limits"* (`arXiv:2511.16489v1`):

* `polydiskSliceMarginal`: for $f \in L^1(\mathbb{T}^n)$, a coordinate $i \in \mathrm{Fin}\, n$,
  and fixed coordinates $z \in \mathbb{D}^n$, the marginal function in $L^1(\mathbb{T})$ obtained by
  integrating $f(\zeta)$ against $\prod_{j \neq i} P_{z_j}(\zeta_j)$ over the remaining $n - 1$
  circle variables.
* `polydiskPoissonIntegral_update_eq_poissonIntegralCircle`: for $w \in \mathbb{D}$,
  $\mathrm{polydiskPoissonIntegral}\, n\, f\, (\mathrm{update}\, z\, i\, w) =
  \mathrm{poissonIntegralCircle}\, (\mathrm{polydiskSliceMarginal}\, n\, f\, z\, i)\, w$.
* `harmonicOnNhd_polydiskPoissonIntegral`: for every $f \in L^1(\mathbb{T}^n)$, its polydisk
  Poisson integral is $n$-harmonic on $\mathbb{D}^n$ (separately harmonic in each complex
  coordinate $w \in \mathbb{D}$).
* `continuousOn_polydiskPoissonIntegral`: joint continuity of
  `polydiskPoissonIntegral n f` on $\mathbb{D}^n$.
* `harmonicOnNhd_polydiskPoissonIntegralReal`: real-valued $n$-harmonicity of
  `polydiskPoissonIntegralReal n f` on $\mathbb{D}^n$.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTopPolydiskHarmonic : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

private def restTorusMeasure (n : ℕ) (i : Fin n) :
    Measure ({j : Fin n // j ≠ i} → Circle) :=
  Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ (uniformSphereMeasure ℂ : Measure Circle)

private instance instIsProbabilityMeasureRestTorusMeasure (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (restTorusMeasure n i) := by
  rw [restTorusMeasure]
  exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦
    (inferInstance : IsProbabilityMeasure (uniformSphereMeasure ℂ))

private def splitTorusMeasurableEquiv (n : ℕ) (i : Fin n) :
    (Fin n → Circle) ≃ᵐ Circle × ({j : Fin n // j ≠ i} → Circle) where
  toEquiv := Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)
  measurable_toFun :=
    (measurable_pi_apply i).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k = i
    · subst hk
      have hfun :
          (fun p : Circle × ({j : Fin n // j ≠ k} → Circle) ↦
            (Equiv.piSplitAt k (fun _ : Fin n ↦ Circle)).symm p k) =
          Prod.fst := by
        funext p
        simp [Equiv.piSplitAt_symm_apply]
      rw [hfun]
      exact measurable_fst
    · have hfun :
          (fun p : Circle × ({j : Fin n // j ≠ i} → Circle) ↦
            (Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p k) =
          fun p ↦ p.2 ⟨k, hk⟩ := by
        funext p
        simp [Equiv.piSplitAt_symm_apply, hk]
      rw [hfun]
      exact (measurable_pi_apply (⟨k, hk⟩ : {j : Fin n // j ≠ i})).comp measurable_snd

private lemma measurePreserving_splitTorusMeasurableEquiv (n : ℕ) (i : Fin n) :
    MeasurePreserving (splitTorusMeasurableEquiv n i)
      (torusCircleMeasure n)
      ((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i)) := by
  have h := TauCeti.measurePreserving_piSplitAt
    (μ := fun _ : Fin n ↦ (uniformSphereMeasure ℂ : Measure Circle)) i
  rw [torusCircleMeasure_def]
  exact ⟨(splitTorusMeasurableEquiv n i).measurable, h.map_eq⟩

private lemma measurePreserving_splitTorusMeasurableEquiv_symm (n : ℕ) (i : Fin n) :
    MeasurePreserving (splitTorusMeasurableEquiv n i).symm
      ((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i))
      (torusCircleMeasure n) :=
  (measurePreserving_splitTorusMeasurableEquiv n i).symm

private lemma mem_polydisk_coord {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) (j : Fin n) :
    z.1 j ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp z.2) j

private lemma polydiskPoissonKernelCircle_eq_prod_disk_harm {n : ℕ} (z : Fin n → ℂ)
    (ζ : Fin n → Circle) :
    polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) =
      ∏ i : Fin n, diskPoissonKernelCircle (z i) (ζ i) := by
  have hdef : polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) =
      ∏ i : Fin n, poissonKernel 0 (z i) ((ζ i : sphere (0 : ℂ) 1) : ℂ) :=
    polydiskPoissonKernelCircle_def n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
  rw [hdef]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (diskPoissonKernelCircle_eq_poissonKernel (z i) (ζ i)).symm

private def restPolydiskKernel {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) (i : Fin n)
    (η : {j : Fin n // j ≠ i} → Circle) : ℝ :=
  ∏ j : {j : Fin n // j ≠ i}, diskPoissonKernelCircle (z.1 j.1) (η j)

private lemma restPolydiskKernel_def {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    restPolydiskKernel z i =
      fun η ↦ ∏ j : {j : Fin n // j ≠ i}, diskPoissonKernelCircle (z.1 j.1) (η j) :=
  rfl

private lemma continuous_restPolydiskKernel {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    Continuous (restPolydiskKernel z i) := by
  rw [restPolydiskKernel_def]
  exact continuous_finsetProd Finset.univ fun j _ ↦
    (continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp (mem_polydisk_coord z j.1))).comp
      (continuous_apply j)

private lemma integrable_splitTorus_kernel_mul {n : ℕ} (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    Integrable
      (fun p : Circle × ({j : Fin n // j ≠ i} → Circle) ↦
        (restPolydiskKernel z i p.2 : ℂ) * f ((splitTorusMeasurableEquiv n i).symm p))
      ((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i)) := by
  have hf_comp : Integrable
      (fun p : Circle × ({j : Fin n // j ≠ i} → Circle) ↦
        f ((splitTorusMeasurableEquiv n i).symm p))
      ((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i)) :=
    (measurePreserving_splitTorusMeasurableEquiv_symm n i).integrable_comp_of_integrable
      ((Lp.memLp f).integrable le_rfl)
  have hcontK : Continuous
      fun p : Circle × ({j : Fin n // j ≠ i} → Circle) ↦
        (restPolydiskKernel z i p.2 : ℂ) :=
    continuous_ofReal.comp ((continuous_restPolydiskKernel z i).comp continuous_snd)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK.continuousOn
  exact hf_comp.bdd_mul hcontK.aestronglyMeasurable (Eventually.of_forall fun p ↦ hC p (mem_univ p))

/-- Unbundled marginal integrand for `polydiskSliceMarginal`: for $f \in L^1(\mathbb{T}^n)$,
$z \in \mathbb{D}^n$, and coordinate $i \in \mathrm{Fin}\, n$, sends $\zeta_0 \in \mathbb{T}$ to
$\int_{\mathbb{T}^{n-1}} \bigl(\prod_{j \neq i} P_{z_j}(\eta_j)\bigr) f(\dots, \zeta_0,
\dots)\,d\sigma^{\otimes (n-1)}(\eta)$. -/
def polydiskSliceMarginalFun (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) (ζ₀ : Circle) : ℂ :=
  ∫ η : {j : Fin n // j ≠ i} → Circle,
    (restPolydiskKernel z i η : ℂ) * f ((splitTorusMeasurableEquiv n i).symm (ζ₀, η))
      ∂(restTorusMeasure n i)

private lemma splitTorusMeasurableEquiv_symm_apply (n : ℕ) (i : Fin n)
    (p : Circle × ({j : Fin n // j ≠ i} → Circle)) :
    (splitTorusMeasurableEquiv n i).symm p =
      (Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p :=
  rfl

/-- Explicit integral formula for `polydiskSliceMarginalFun`. -/
theorem polydiskSliceMarginalFun_def (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) (ζ₀ : Circle) :
    polydiskSliceMarginalFun n f z i ζ₀ =
      ∫ η : {j : Fin n // j ≠ i} → Circle,
        ((∏ j : {j : Fin n // j ≠ i}, diskPoissonKernelCircle (z.1 j.1) (η j) : ℝ) : ℂ) *
          f ((Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm (ζ₀, η))
        ∂(Measure.pi fun _ : {j : Fin n // j ≠ i} ↦
          (uniformSphereMeasure ℂ : Measure Circle)) := by
  rw [polydiskSliceMarginalFun, restTorusMeasure]
  simp_rw [restPolydiskKernel_def, splitTorusMeasurableEquiv_symm_apply]
  rfl

private lemma polydiskSliceMarginalFun_eq_rest {n : ℕ} (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) (ζ₀ : Circle) :
    polydiskSliceMarginalFun n f z i ζ₀ =
      ∫ η : {j : Fin n // j ≠ i} → Circle,
        (restPolydiskKernel z i η : ℂ) * f ((splitTorusMeasurableEquiv n i).symm (ζ₀, η))
          ∂(restTorusMeasure n i) :=
  rfl

/-- $L^1(\mathbb{T})$-membership of `polydiskSliceMarginalFun n f z i`. -/
theorem memLp_polydiskSliceMarginalFun (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    MemLp (polydiskSliceMarginalFun n f z i) 1 (uniformSphereMeasure ℂ) :=
  memLp_one_iff_integrable.mpr (integrable_splitTorus_kernel_mul f z i).integral_prod_left

/-- For $f \in L^1(\mathbb{T}^n)$, coordinate $i \in \mathrm{Fin}\, n$, and fixed
$z \in \mathbb{D}^n$, the marginal function in $L^1(\mathbb{T})$ obtained by integrating
$f(\zeta)$ against $\prod_{j \neq i} P_{z_j}(\zeta_j)$ over the remaining $n - 1$ circle
coordinates. -/
def polydiskSliceMarginal (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    Lp ℂ 1 (uniformSphereMeasure ℂ) :=
  (memLp_polydiskSliceMarginalFun n f z i).toLp (polydiskSliceMarginalFun n f z i)

/-- Explicit definition of `polydiskSliceMarginal`. -/
theorem polydiskSliceMarginal_def (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    polydiskSliceMarginal n f z i =
      ((memLp_polydiskSliceMarginalFun n f z i).toLp
        (polydiskSliceMarginalFun n f z i) : Lp ℂ 1 (uniformSphereMeasure ℂ)) := by
  rw [polydiskSliceMarginal]

/-- Almost-everywhere evaluation of `polydiskSliceMarginal n f z i` on `Circle`. -/
theorem coeFn_polydiskSliceMarginal (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n))
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) :
    ⇑(polydiskSliceMarginal n f z i) =ᵐ[uniformSphereMeasure ℂ]
      polydiskSliceMarginalFun n f z i :=
  (memLp_polydiskSliceMarginalFun n f z i).coeFn_toLp

private lemma polydiskPoissonKernelCircle_update_eq_split {n : ℕ}
    (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) (w : ℂ)
    (p : Circle × ({j : Fin n // j ≠ i} → Circle)) :
    polydiskPoissonKernelCircle n (Function.update z.1 i w)
        (fun k ↦ (((Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p k : Circle) :
          sphere (0 : ℂ) 1)) =
      diskPoissonKernelCircle w p.1 * restPolydiskKernel z i p.2 := by
  have hprod_eq :
      (∏ k : Fin n,
          diskPoissonKernelCircle (Function.update z.1 i w k)
            ((Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p k)) =
        (∏ k : Fin n,
          if k = i then diskPoissonKernelCircle w p.1
          else diskPoissonKernelCircle (z.1 k)
            ((Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p k)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      simp [Equiv.piSplitAt_symm_apply]
    · rw [Function.update_of_ne hk]
      simp only [hk, ↓reduceIte]
  rw [polydiskPoissonKernelCircle_eq_prod_disk_harm, hprod_eq,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_bij (fun (k : Fin n) (hk : k ∈ Finset.univ.erase i) ↦
      (⟨k, (Finset.mem_erase.mp hk).1⟩ : {j : Fin n // j ≠ i}))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    exact Subtype.ext_iff.mp h
  · intro b _
    exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.eta b b.2⟩
  · intro k hk
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [hne, ↓reduceIte]
    have hsymm : (Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p k = p.2 ⟨k, hne⟩ := by
      simp [Equiv.piSplitAt_symm_apply, hne]
    rw [hsymm]

/-- Coordinate disintegration of `polydiskPoissonIntegral`: for fixed $z \in \mathbb{D}^n$,
coordinate $i \in \mathrm{Fin}\, n$, and $w \in \mathbb{D}$, varying the $i$-th coordinate of $z$
gives the 1D circle Poisson integral of `polydiskSliceMarginal n f z i` at $w$. -/
theorem polydiskPoissonIntegral_update_eq_poissonIntegralCircle (n : ℕ)
    (f : Lp ℂ 1 (torusCircleMeasure n)) (z : ball (0 : Fin n → ℂ) 1) (i : Fin n)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    polydiskPoissonIntegral n f (Function.update z.1 i w) =
      poissonIntegralCircle (polydiskSliceMarginal n f z i) w := by
  let kw : C(Circle, ℂ) :=
    ⟨fun ζ₀ ↦ (diskPoissonKernelCircle w ζ₀ : ℂ),
      continuous_ofReal.comp (continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp hw))⟩
  have hint_prod : Integrable
      (fun p : Circle × ({j : Fin n // j ≠ i} → Circle) ↦
        kw p.1 * ((restPolydiskKernel z i p.2 : ℂ) *
          f ((splitTorusMeasurableEquiv n i).symm p)))
      ((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i)) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn kw.continuous.continuousOn
    have hcont_kw : Continuous fun p : Circle × ({j : Fin n // j ≠ i} → Circle) ↦ kw p.1 :=
      kw.continuous.comp continuous_fst
    exact (integrable_splitTorus_kernel_mul f z i).bdd_mul
      hcont_kw.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC p.1 (mem_univ p.1))
  have hmp :
      polydiskPoissonIntegral n f (Function.update z.1 i w) =
        ∫ p : Circle × ({j : Fin n // j ≠ i} → Circle),
          kw p.1 * ((restPolydiskKernel z i p.2 : ℂ) *
            f ((splitTorusMeasurableEquiv n i).symm p))
          ∂((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i)) := by
    rw [polydiskPoissonIntegral_def,
      ← (measurePreserving_splitTorusMeasurableEquiv_symm n i).integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    let ζ : Fin n → Circle := (splitTorusMeasurableEquiv n i).symm p
    have hζ_eq : (fun k ↦ (ζ k : sphere (0 : ℂ) 1)) =
        fun k ↦ (((Equiv.piSplitAt i (fun _ : Fin n ↦ Circle)).symm p k : Circle) :
          sphere (0 : ℂ) 1) :=
      rfl
    change (polydiskPoissonKernelCircle n (Function.update z.1 i w)
        (fun k ↦ (ζ k : sphere (0 : ℂ) 1)) : ℂ) * f ζ =
      kw p.1 * ((restPolydiskKernel z i p.2 : ℂ) * f ζ)
    rw [hζ_eq, polydiskPoissonKernelCircle_update_eq_split z i w p]
    simp only [kw, ContinuousMap.coe_mk, Complex.ofReal_mul]
    ring
  have hfub :
      (∫ p : Circle × ({j : Fin n // j ≠ i} → Circle),
        kw p.1 * ((restPolydiskKernel z i p.2 : ℂ) *
          f ((splitTorusMeasurableEquiv n i).symm p))
        ∂((uniformSphereMeasure ℂ : Measure Circle).prod (restTorusMeasure n i))) =
      ∫ ζ₀ : Circle,
        kw ζ₀ * polydiskSliceMarginalFun n f z i ζ₀ ∂(uniformSphereMeasure ℂ) := by
    have hprod_eq := @MeasureTheory.integral_prod Circle ({j : Fin n // j ≠ i} → Circle) ℂ
      _ _ (uniformSphereMeasure ℂ : Measure Circle) (restTorusMeasure n i) _ _ _
      (inferInstance : SFinite (uniformSphereMeasure ℂ)) _ hint_prod
    refine hprod_eq.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ζ₀ ↦ ?_)
    dsimp only
    rw [polydiskSliceMarginalFun_eq_rest, ← integral_const_mul]
  have hae_marg :
      (fun ζ₀ : Circle ↦
          (diskPoissonKernelCircle w ζ₀ : ℂ) * polydiskSliceMarginal n f z i ζ₀)
        =ᵐ[uniformSphereMeasure ℂ]
      fun ζ₀ : Circle ↦ kw ζ₀ * polydiskSliceMarginalFun n f z i ζ₀ := by
    filter_upwards [coeFn_polydiskSliceMarginal n f z i] with ζ₀ hζ₀
    have hζ₀' : polydiskSliceMarginal n f z i ζ₀ = polydiskSliceMarginalFun n f z i ζ₀ := hζ₀
    rw [hζ₀']
    rfl
  rw [hmp, hfub, poissonIntegralCircle_def]
  exact (integral_congr_ae hae_marg).symm

/-- **Polydisk Proposition 1 (`\label{Poisson-int}` on $\mathbb{D}^n$)**: for every
$f \in L^1(\mathbb{T}^n)$, its polydisk Poisson integral `polydiskPoissonIntegral n f` is
$n$-harmonic on $\mathbb{D}^n$, i.e., harmonic on $\mathbb{D}$ in each complex coordinate
separately when the remaining $n - 1$ coordinates are held fixed. -/
theorem harmonicOnNhd_polydiskPoissonIntegral (n : ℕ)
    (f : Lp ℂ 1 (torusCircleMeasure n)) (i : Fin n) (z : ball (0 : Fin n → ℂ) 1) :
    HarmonicOnNhd
      (fun w : ℂ ↦ polydiskPoissonIntegral n f (Function.update z.1 i w))
      (ball 0 1) := by
  intro w hw
  have heq : (fun t : ℂ ↦ polydiskPoissonIntegral n f (Function.update z.1 i t)) =ᶠ[𝓝 w]
      poissonIntegralCircle (polydiskSliceMarginal n f z i) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    exact polydiskPoissonIntegral_update_eq_poissonIntegralCircle n f z i ht
  exact (harmonicAt_congr_nhds heq).mpr
    (harmonicOnNhd_poissonIntegralCircle (polydiskSliceMarginal n f z i) w hw)

private lemma diskPoissonKernelCircle_nonneg_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (ζ : Circle) : 0 ≤ diskPoissonKernelCircle z ζ := by
  rw [diskPoissonKernelCircle_def]
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact div_nonneg (by nlinarith [norm_nonneg z, hnorm]) (sq_nonneg _)

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Joint continuity of `polydiskPoissonIntegral n f` on $\mathbb{D}^n$ for any
$f \in L^1(\mathbb{T}^n)$. -/
theorem continuousOn_polydiskPoissonIntegral (n : ℕ)
    (f : Lp ℂ 1 (torusCircleMeasure n)) :
    ContinuousOn (polydiskPoissonIntegral n f) (ball (0 : Fin n → ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  let r₀ : ℝ := (‖z₀.1‖ + 1) / 2
  have hz₀_norm : ‖z₀.1‖ < 1 := mem_ball_zero_iff.mp z₀.2
  have hr₀_gt : ‖z₀.1‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have h1_sub_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  let C : ℝ := ((1 : ℝ) / (1 - r₀) ^ 2) ^ n
  let F : ball (0 : Fin n → ℂ) 1 → (Fin n → Circle) → ℂ := fun z ζ ↦
    (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * f ζ
  have hf_meas : AEStronglyMeasurable (⇑f : (Fin n → Circle) → ℂ) (torusCircleMeasure n) :=
    (Lp.memLp f).aestronglyMeasurable
  have hF_meas : ∀ z : ball (0 : Fin n → ℂ) 1,
      AEStronglyMeasurable (F z) (torusCircleMeasure n) :=
    fun z ↦ (continuous_ofReal.comp
      (continuous_polydiskPoissonKernelCircle z.2)).aestronglyMeasurable.mul hf_meas
  have hbound_int : Integrable (fun ζ : Fin n → Circle ↦ C * ‖f ζ‖) (torusCircleMeasure n) :=
    ((Lp.memLp f).integrable le_rfl).norm.const_mul C
  have h_bound : ∀ᶠ z : ball (0 : Fin n → ℂ) 1 in 𝓝 z₀,
      ∀ᵐ ζ : Fin n → Circle ∂(torusCircleMeasure n), ‖F z ζ‖ ≤ C * ‖f ζ‖ := by
    have hball_nhds : {z : ball (0 : Fin n → ℂ) 1 | ‖z.1‖ < r₀} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds hr₀_gt
    filter_upwards [hball_nhds] with z hz
    refine Eventually.of_forall fun ζ ↦ ?_
    have hker_nn : 0 ≤
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) :=
      polydiskPoissonKernelCircle_nonneg (mem_polydisk_coord z) _
    have hker_le :
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) ≤ C := by
      rw [polydiskPoissonKernelCircle_eq_prod_disk_harm]
      have hterm : ∀ i : Fin n,
          diskPoissonKernelCircle (z.1 i) (ζ i) ≤ (1 : ℝ) / (1 - r₀) ^ 2 := by
        intro i
        rw [diskPoissonKernelCircle_def]
        have hzi : ‖z.1 i‖ ≤ r₀ :=
          ((pi_norm_lt_iff (by positivity : 0 < r₀)).mp hz i).le
        have hnum_le : 1 - ‖z.1 i‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z.1 i‖]
        have hden_ge : (1 - r₀) ^ 2 ≤ ‖(ζ i : ℂ) - z.1 i‖ ^ 2 := by
          have hrev : 1 - r₀ ≤ ‖(ζ i : ℂ) - z.1 i‖ := by
            calc 1 - r₀ ≤ ‖(ζ i : ℂ)‖ - ‖z.1 i‖ := by
                  rw [Circle.norm_coe]; linarith
              _ ≤ ‖(ζ i : ℂ) - z.1 i‖ := norm_sub_norm_le _ _
          exact pow_le_pow_left₀ h1_sub_pos.le hrev 2
        rw [div_eq_mul_inv, one_div]
        simpa using mul_le_mul hnum_le (inv_anti₀ (sq_pos_of_pos h1_sub_pos) hden_ge)
          (inv_nonneg.mpr (sq_nonneg _)) zero_le_one
      have hprod :
          (∏ i : Fin n, diskPoissonKernelCircle (z.1 i) (ζ i)) ≤
            ∏ _i : Fin n, ((1 : ℝ) / (1 - r₀) ^ 2) :=
        finset_prod_le_prod_of_nonneg Finset.univ _ _
          (fun i _ ↦ diskPoissonKernelCircle_nonneg_of_mem_ball (mem_polydisk_coord z i) _)
          (fun i _ ↦ hterm i)
      simpa [C] using hprod
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
    exact mul_le_mul_of_nonneg_right hker_le (norm_nonneg _)
  have h_lim : ∀ᵐ ζ : Fin n → Circle ∂(torusCircleMeasure n),
      Tendsto (fun z : ball (0 : Fin n → ℂ) 1 ↦ F z ζ) (𝓝 z₀) (𝓝 (F z₀ ζ)) := by
    refine Eventually.of_forall fun ζ ↦ ?_
    have hcontK : Continuous fun z : ball (0 : Fin n → ℂ) 1 ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := by
      have hfun : (fun z : ball (0 : Fin n → ℂ) 1 ↦
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)) =
          fun z ↦ ((∏ i : Fin n, diskPoissonKernelCircle (z.1 i) (ζ i) : ℝ) : ℂ) := by
        ext z
        rw [polydiskPoissonKernelCircle_eq_prod_disk_harm]
      rw [hfun]
      refine continuous_ofReal.comp (continuous_finsetProd Finset.univ fun i _ ↦ ?_)
      simp_rw [diskPoissonKernelCircle_def]
      refine Continuous.div ?_ ?_ fun z ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
      · exact continuous_const.sub (((continuous_apply i).comp continuous_subtype_val).norm.pow 2)
      · exact (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).norm.pow 2
      · intro h
        have hz : ‖z.1 i‖ < 1 := mem_ball_zero_iff.mp (mem_polydisk_coord z i)
        have heq : ‖(ζ i : ℂ)‖ = ‖z.1 i‖ := congrArg norm (sub_eq_zero.mp h)
        rw [Circle.norm_coe] at heq
        linarith
    exact (hcontK.tendsto z₀).mul_const (f ζ)
  have hlim_int :
      Tendsto (fun z : ball (0 : Fin n → ℂ) 1 ↦
          ∫ ζ : Fin n → Circle, F z ζ ∂(torusCircleMeasure n))
        (𝓝 z₀)
        (𝓝 (∫ ζ : Fin n → Circle, F z₀ ζ ∂(torusCircleMeasure n))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := F) (bound := fun ζ ↦ C * ‖f ζ‖) (Eventually.of_forall hF_meas) h_bound hbound_int h_lim
  have heq_fn :
      (ball (0 : Fin n → ℂ) 1).domRestrict (polydiskPoissonIntegral n f) =
        fun z : ball (0 : Fin n → ℂ) 1 ↦
          ∫ ζ : Fin n → Circle, F z ζ ∂(torusCircleMeasure n) := by
    ext z
    exact polydiskPoissonIntegral_def n f z.1
  rw [ContinuousAt, heq_fn]
  exact hlim_int

/-- Real-valued Polydisk Proposition 1: for every real-valued $f \in L^1(\mathbb{T}^n; \mathbb{R})$,
`polydiskPoissonIntegralReal n f` is $n$-harmonic on $\mathbb{D}^n$. -/
theorem harmonicOnNhd_polydiskPoissonIntegralReal (n : ℕ)
    (f : Lp ℝ 1 (torusCircleMeasure n)) (i : Fin n) (z : ball (0 : Fin n → ℂ) 1) :
    HarmonicOnNhd
      (fun w : ℂ ↦ polydiskPoissonIntegralReal n f (Function.update z.1 i w))
      (ball 0 1) := by
  let fc : Lp ℂ 1 (torusCircleMeasure n) :=
    (Complex.ofRealCLM.comp_memLp f).toLp (Complex.ofRealCLM ∘ ⇑f)
  have hfc_ae : ⇑fc =ᵐ[torusCircleMeasure n] fun ζ : Fin n → Circle ↦ (f ζ : ℂ) :=
    (Complex.ofRealCLM.comp_memLp f).coeFn_toLp
  have heq : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      (polydiskPoissonIntegral n fc (Function.update z.1 i w)).re =
        polydiskPoissonIntegralReal n f (Function.update z.1 i w) := by
    intro w hw
    have hx : Function.update z.1 i w ∈ ball (0 : Fin n → ℂ) 1 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro j
      by_cases hj : j = i
      · subst hj
        simp [Function.update_self, mem_ball_zero_iff.mp hw]
      · rw [Function.update_of_ne hj]
        exact mem_ball_zero_iff.mp (mem_polydisk_coord z j)
    let K : (Fin n → Circle) → ℝ :=
      fun ζ ↦ polydiskPoissonKernelCircle n (Function.update z.1 i w)
        (fun j ↦ (ζ j : sphere (0 : ℂ) 1))
    have hcontK : Continuous K := continuous_polydiskPoissonKernelCircle hx
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK.continuousOn
    have hint : Integrable (fun ζ : Fin n → Circle ↦ (K ζ : ℂ) * fc ζ)
        (torusCircleMeasure n) :=
      ((Lp.memLp fc).integrable le_rfl).bdd_mul
        (continuous_ofReal.comp hcontK).aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ by simpa using hC ζ (mem_univ ζ))
    rw [polydiskPoissonIntegral_def, polydiskPoissonIntegralReal_def]
    change Complex.reCLM (∫ ζ : Fin n → Circle, (K ζ : ℂ) * fc ζ ∂(torusCircleMeasure n)) =
      ∫ ζ : Fin n → Circle, K ζ * f ζ ∂(torusCircleMeasure n)
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae ?_
    filter_upwards [hfc_ae] with ζ hζ
    have hζ' : fc ζ = (f ζ : ℂ) := hζ
    rw [Complex.reCLM_apply, hζ', ← Complex.ofReal_mul, Complex.ofReal_re]
  intro w hw
  have heq_nhds :
      (fun t : ℂ ↦ polydiskPoissonIntegralReal n f (Function.update z.1 i t)) =ᶠ[𝓝 w]
      fun t : ℂ ↦ (polydiskPoissonIntegral n fc (Function.update z.1 i t)).re := by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    exact (heq ht).symm
  exact (harmonicAt_congr_nhds heq_nhds).mpr
    ((harmonicOnNhd_polydiskPoissonIntegral n fc i z w hw).comp_CLM Complex.reCLM)

end Papers.arxiv_2511_16489
