module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# Core Definitions for Optimal Sub-Gaussian Variance Proxies

Foundational definitions and invariance APIs for sub-Gaussian random variables, optimal variance
proxies, the discrepancy function `g_Y`, critical proxy sets `L_c^*` and `S_c^*`, and the canonical
3-mass probability measure on `ℝ`.

## Main declarations

* `Papers.arxiv_2510_06132.IsVarianceProxy`, `Papers.arxiv_2510_06132.IsSubgaussian`,
  `Papers.arxiv_2510_06132.optimalVarianceProxy`,
  `Papers.arxiv_2510_06132.IsStrictlySubgaussian`: Definition 1.1 on `Mathlib`'s
  `ProbabilityTheory.HasSubgaussianMGF` and `ProbabilityTheory.variance`.
* `Papers.arxiv_2510_06132.variance_le_optimalVarianceProxy`,
  `Papers.arxiv_2510_06132.optimalVarianceProxy_const_mul_add`: variance lower bound, law
  invariance, and affine scaling.
* `Papers.arxiv_2510_06132.centeredCGF`, `Papers.arxiv_2510_06132.gFun`,
  `Papers.arxiv_2510_06132.critLambdaSet`, `Papers.arxiv_2510_06132.critProxySet`:
  Section 2 variation-analysis objects and derivative identities.
* `Papers.arxiv_2510_06132.threeMassMeasure`: 3-mass distribution on `{-a, 0, a}` bridged to
  `TauCeti.Probability.categoricalMeasure`.

## Source correspondence

* `arxive.tex` (Section 1, Definition 1.1; Section 2, Equation (2),
  sets `L_c^*`, `S_c^*`; Section 3, 3-mass PMF).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_06132

section SubgaussianDefs

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {v w : ℝ}

/-- A positive real number `v` is a variance proxy for `X` under `P` if `X - P[X]` has
sub-Gaussian moment-generating function with parameter `v`. -/
def IsVarianceProxy (X : Ω → ℝ) (P : Measure Ω) (v : ℝ) : Prop :=
  0 < v ∧ HasSubgaussianMGF (fun ω ↦ X ω - P[X]) v.toNNReal P

/-- Unfolding lemma for `IsVarianceProxy`. -/
lemma isVarianceProxy_def :
    IsVarianceProxy X P v ↔ 0 < v ∧ HasSubgaussianMGF (fun ω ↦ X ω - P[X]) v.toNNReal P :=
  Iff.rfl

/-- A real random variable `X` is sub-Gaussian under `P` if it admits a positive variance proxy. -/
def IsSubgaussian (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ v : ℝ, IsVarianceProxy X P v

/-- Unfolding lemma for `IsSubgaussian`. -/
lemma isSubgaussian_def : IsSubgaussian X P ↔ ∃ v : ℝ, IsVarianceProxy X P v :=
  Iff.rfl

/-- The optimal sub-Gaussian variance proxy of `X` under `P` is the infimum of all positive
variance proxies `v` of `X`. -/
def optimalVarianceProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  sInf {v : ℝ | IsVarianceProxy X P v}

/-- Unfolding lemma for `optimalVarianceProxy`. -/
lemma optimalVarianceProxy_def :
    optimalVarianceProxy X P = sInf {v : ℝ | IsVarianceProxy X P v} := rfl

/-- A sub-Gaussian random variable `X` is strictly sub-Gaussian under `P` if its optimal variance
proxy equals its variance. -/
def IsStrictlySubgaussian (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  IsSubgaussian X P ∧ optimalVarianceProxy X P = variance X P

/-- Unfolding lemma for `IsStrictlySubgaussian`. -/
lemma isStrictlySubgaussian_def :
    IsStrictlySubgaussian X P ↔ IsSubgaussian X P ∧ optimalVarianceProxy X P = variance X P :=
  Iff.rfl

/-- A variance proxy remains valid when increased. -/
lemma isVarianceProxy_mono (hv : IsVarianceProxy X P v) (hvw : v ≤ w) :
    IsVarianceProxy X P w := by
  refine ⟨lt_of_lt_of_le hv.1 hvw, ?_⟩
  refine ⟨hv.2.integrable_exp_mul, fun t ↦ ?_⟩
  refine (hv.2.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
  have h1 : (v.toNNReal : ℝ) ≤ (w.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hv.1.le, Real.coe_toNNReal _ (lt_of_lt_of_le hv.1 hvw).le]
    exact hvw
  nlinarith [sq_nonneg t]

/-- A sub-Gaussian random variable under a probability measure is integrable. -/
lemma isVarianceProxy_integrable [IsProbabilityMeasure P] (hv : IsVarianceProxy X P v) :
    Integrable X P := by
  have hsub : Integrable (fun ω ↦ X ω - P[X]) P := hv.2.integrable
  have heq : (fun ω ↦ X ω - P[X]) + (fun _ ↦ P[X]) = X :=
    funext fun ω ↦ sub_add_cancel _ _
  exact heq ▸ hsub.add (integrable_const P[X])

/-- A sub-Gaussian random variable under a probability measure belongs to `L^p(P)` for every
finite exponent `p`. -/
lemma isVarianceProxy_memLp [IsProbabilityMeasure P] (hv : IsVarianceProxy X P v) (p : ℝ≥0) :
    MemLp X p P := by
  have heq : (fun ω ↦ X ω - P[X]) + (fun _ ↦ P[X]) = X :=
    funext fun ω ↦ sub_add_cancel _ _
  exact heq ▸ (hv.2.memLp p).add (memLp_const P[X])

/-- Every variance proxy implies all exponential moments of `X - P[X]` are finite. -/
lemma isVarianceProxy_integrableExpSet_eq_univ (hv : IsVarianceProxy X P v) :
    integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ :=
  hv.2.integrableExpSet_eq_univ

/-- Optimal variance proxies are always nonnegative. -/
lemma optimalVarianceProxy_nonneg : 0 ≤ optimalVarianceProxy X P := by
  rw [optimalVarianceProxy_def]
  apply Real.sInf_nonneg
  intro v hv
  exact hv.1.le

/-- Any sub-Gaussian random variable has bounded-below proxy set. -/
lemma bddBelow_isVarianceProxy : BddBelow {v : ℝ | IsVarianceProxy X P v} :=
  ⟨0, fun _ hv ↦ hv.1.le⟩

/-- Every real number strictly above `optimalVarianceProxy X P` is a variance proxy whenever `X`
is sub-Gaussian. -/
lemma isVarianceProxy_of_gt (hsub : IsSubgaussian X P) {s : ℝ}
    (hs : optimalVarianceProxy X P < s) : IsVarianceProxy X P s := by
  obtain ⟨v₀, hv₀⟩ := hsub
  obtain ⟨v, hv, hvs⟩ := exists_lt_of_csInf_lt ⟨v₀, hv₀⟩ hs
  exact isVarianceProxy_mono hv hvs.le

/-- If `X` is sub-Gaussian under `P`, then `optimalVarianceProxy X P` itself achieves the
sub-Gaussian MGF bound. -/
lemma hasSubgaussianMGF_optimalVarianceProxy (hsub : IsSubgaussian X P) :
    HasSubgaussianMGF (fun ω ↦ X ω - P[X]) (optimalVarianceProxy X P).toNNReal P where
  integrable_exp_mul t := hsub.choose_spec.2.integrable_exp_mul t
  mgf_le t := by
    have hseq (n : ℕ) :
        mgf (fun ω ↦ X ω - P[X]) P t ≤
          Real.exp ((optimalVarianceProxy X P + 1 / ((n : ℝ) + 1)) * t ^ 2 / 2) := by
      have hgt : optimalVarianceProxy X P < optimalVarianceProxy X P + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hp := isVarianceProxy_of_gt hsub hgt
      have hpos : 0 < optimalVarianceProxy X P + 1 / ((n : ℝ) + 1) := hp.1
      have hle := hp.2.mgf_le t
      rwa [Real.coe_toNNReal _ hpos.le] at hle
    have htend :
        Tendsto (fun n : ℕ ↦
          Real.exp ((optimalVarianceProxy X P + 1 / ((n : ℝ) + 1)) * t ^ 2 / 2))
          atTop (𝓝 (Real.exp ((optimalVarianceProxy X P : ℝ) * t ^ 2 / 2))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((tendsto_const_nhds.add h0).mul_const (t ^ 2)).div_const 2
    have hlim := ge_of_tendsto htend (Eventually.of_forall hseq)
    rwa [Real.coe_toNNReal _ optimalVarianceProxy_nonneg]

/-- If `s ≥ 0` satisfies the sub-Gaussian MGF bound for `X - P[X]`, then
`optimalVarianceProxy X P ≤ s`. -/
lemma optimalVarianceProxy_le_of_hasSubgaussianMGF {s : ℝ} (hs : 0 ≤ s)
    (hmgf : HasSubgaussianMGF (fun ω ↦ X ω - P[X]) s.toNNReal P) :
    optimalVarianceProxy X P ≤ s := by
  have hsub : IsSubgaussian X P := ⟨s + 1, by positivity, by
    refine ⟨hmgf.integrable_exp_mul, fun t ↦ (hmgf.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (by linarith)]
    nlinarith [sq_nonneg t]⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  apply csInf_le bddBelow_isVarianceProxy
  refine ⟨by linarith, ⟨hmgf.integrable_exp_mul, fun t ↦ ?_⟩⟩
  refine (hmgf.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (by linarith)]
  nlinarith [sq_nonneg t]

/-- Characterization of `optimalVarianceProxy X P ≤ s` for positive `s` when `X` is sub-Gaussian. -/
lemma optimalVarianceProxy_le_iff_of_pos (hsub : IsSubgaussian X P) {s : ℝ} (hs : 0 < s) :
    optimalVarianceProxy X P ≤ s ↔ IsVarianceProxy X P s := by
  refine ⟨fun h ↦ ⟨hs, ?_⟩, fun h ↦ csInf_le bddBelow_isVarianceProxy h⟩
  have hopt := hasSubgaussianMGF_optimalVarianceProxy hsub
  refine ⟨hopt.integrable_exp_mul, fun t ↦ (hopt.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Real.coe_toNNReal _ optimalVarianceProxy_nonneg, Real.coe_toNNReal _ hs.le]
  nlinarith [sq_nonneg t]

end SubgaussianDefs

section CGFAndGFun

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- The centered cumulant-generating function `M_Y(λ) = log E[exp(λ (Y - E[Y]))]`. -/
def centeredCGF (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) : ℝ :=
  cgf (fun ω ↦ X ω - P[X]) P lam

/-- Unfolding lemma for `centeredCGF`. -/
lemma centeredCGF_def (lam : ℝ) :
    centeredCGF X P lam = cgf (fun ω ↦ X ω - P[X]) P lam := rfl

/-- At `λ = 0`, `centeredCGF X P 0 = 0` on any zero or probability measure. -/
@[simp]
lemma centeredCGF_zero [IsZeroOrProbabilityMeasure P] : centeredCGF X P 0 = 0 := by
  simp [centeredCGF]

/-- `centeredCGF X P` agrees with `cgf X P lam - lam * P[X]` on `integrableExpSet X P`. -/
lemma centeredCGF_eq_cgf_sub [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : lam ∈ integrableExpSet X P) :
    centeredCGF X P lam = cgf X P lam - lam * P[X] := by
  rw [centeredCGF_def, cgf, cgf]
  have heq : (fun ω ↦ exp (lam * (X ω - P[X]))) =
      fun ω ↦ exp (-(lam * P[X])) * exp (lam * X ω) := by
    ext ω
    rw [← Real.exp_add]
    ring_nf
  rw [mgf, heq, integral_const_mul, ← mgf,
    Real.log_mul (Real.exp_pos _).ne' (mgf_pos hlam).ne', Real.log_exp]
  ring

/-- The discrepancy function `g_Y(λ; σ²) = (1/2) λ² σ² - M_Y(λ)` from Equation (2). -/
def gFun (X : Ω → ℝ) (P : Measure Ω) (s lam : ℝ) : ℝ :=
  1 / 2 * lam ^ 2 * s - centeredCGF X P lam

/-- Unfolding lemma for `gFun`. -/
lemma gFun_def (s lam : ℝ) :
    gFun X P s lam = 1 / 2 * lam ^ 2 * s - centeredCGF X P lam := rfl

/-- At `λ = 0`, `gFun X P s 0 = 0` on any zero or probability measure. -/
@[simp]
lemma gFun_zero [IsZeroOrProbabilityMeasure P] (s : ℝ) : gFun X P s 0 = 0 := by
  simp [gFun]

/-- The critical-point set `L_c^*` from Section 2: nonzero points `λ_c` satisfying
`λ_c M_Y'(λ_c) - 2 M_Y(λ_c) = 0` that are local minima of `g_Y(·; M_Y'(λ_c) / λ_c)`. -/
def critLambdaSet (X : Ω → ℝ) (P : Measure Ω) : Set ℝ :=
  {lam : ℝ | lam ≠ 0 ∧
    lam * deriv (centeredCGF X P) lam - 2 * centeredCGF X P lam = 0 ∧
    IsLocalMin (gFun X P (deriv (centeredCGF X P) lam / lam)) lam}

/-- The critical variance-proxy set `S_c^* = { M_Y'(λ_c) / λ_c | λ_c ∈ L_c^* }` from Section 2. -/
def critProxySet (X : Ω → ℝ) (P : Measure Ω) : Set ℝ :=
  (fun lam ↦ deriv (centeredCGF X P) lam / lam) '' critLambdaSet X P

/-- Extended critical-point set `L_c = L_c^* ∪ {0}` from Section 2. -/
def critLambdaFull (X : Ω → ℝ) (P : Measure Ω) : Set ℝ :=
  critLambdaSet X P ∪ {0}

/-- Extended critical-proxy set `S_c = S_c^* ∪ {Var[X]}` from Section 2. -/
def critProxyFull (X : Ω → ℝ) (P : Measure Ω) : Set ℝ :=
  critProxySet X P ∪ {variance X P}

/-- Unfolding lemma for `critLambdaSet`. -/
lemma critLambdaSet_def (X : Ω → ℝ) (P : Measure Ω) :
    critLambdaSet X P = {lam : ℝ | lam ≠ 0 ∧
      lam * deriv (centeredCGF X P) lam - 2 * centeredCGF X P lam = 0 ∧
      IsLocalMin (gFun X P (deriv (centeredCGF X P) lam / lam)) lam} := rfl

/-- Membership characterization for `critLambdaSet`. -/
lemma mem_critLambdaSet_iff {lam : ℝ} :
    lam ∈ critLambdaSet X P ↔ lam ≠ 0 ∧
      lam * deriv (centeredCGF X P) lam - 2 * centeredCGF X P lam = 0 ∧
      IsLocalMin (gFun X P (deriv (centeredCGF X P) lam / lam)) lam := Iff.rfl

/-- Unfolding lemma for `critProxySet`. -/
lemma critProxySet_def (X : Ω → ℝ) (P : Measure Ω) :
    critProxySet X P = (fun lam ↦ deriv (centeredCGF X P) lam / lam) '' critLambdaSet X P := rfl

/-- Membership characterization for `critProxySet`. -/
lemma mem_critProxySet_iff {s : ℝ} :
    s ∈ critProxySet X P ↔
      ∃ lam ∈ critLambdaSet X P, deriv (centeredCGF X P) lam / lam = s := Iff.rfl

/-- Unfolding lemma for `critLambdaFull`. -/
lemma critLambdaFull_def (X : Ω → ℝ) (P : Measure Ω) :
    critLambdaFull X P = critLambdaSet X P ∪ {0} := rfl

/-- Unfolding lemma for `critProxyFull`. -/
lemma critProxyFull_def (X : Ω → ℝ) (P : Measure Ω) :
    critProxyFull X P = critProxySet X P ∪ {variance X P} := rfl

/-- When `X` has all exponential moments finite under `P`, so does `X - P[X]`. -/
lemma integrableExpSet_sub_mean_eq_univ (hexp : integrableExpSet X P = Set.univ) :
    integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have ht : Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
    have hmem : t ∈ integrableExpSet X P := by rw [hexp]; trivial
    exact hmem
  have heq : (fun ω ↦ Real.exp (t * (X ω - P[X]))) =
      fun ω ↦ Real.exp (-(t * P[X])) * Real.exp (t * X ω) := by
    ext ω
    rw [← Real.exp_add]
    ring_nf
  rw [heq]
  exact ht.const_mul _

/-- Conversely, finite exponential moments for `X - P[X]` imply finite exponential moments for
`X`. -/
lemma integrableExpSet_eq_univ_of_sub_mean
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) :
    integrableExpSet X P = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have ht : Integrable (fun ω ↦ Real.exp (t * (X ω - P[X]))) P := by
    have hmem : t ∈ integrableExpSet (fun ω ↦ X ω - P[X]) P := by rw [hexp]; trivial
    exact hmem
  have heq : (fun ω ↦ Real.exp (t * X ω)) =
      fun ω ↦ Real.exp (t * P[X]) * Real.exp (t * (X ω - P[X])) := by
    ext ω
    rw [← Real.exp_add]
    ring_nf
  rw [heq]
  exact ht.const_mul _

/-- Smoothness (`ContDiff ℝ ⊤`) of `centeredCGF X P` when all exponential moments exist. -/
lemma contDiff_centeredCGF (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) :
    ContDiff ℝ ⊤ (centeredCGF X P) := by
  rw [← contDiffOn_univ]
  have hsub : Set.univ ⊆ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P) := by
    rw [hexp, interior_univ]
  exact (analyticOnNhd_cgf.mono hsub).contDiffOn uniqueDiffOn_univ

/-- Smoothness (`ContDiff ℝ ⊤`) of `gFun X P s` when all exponential moments exist. -/
lemma contDiff_gFun (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) (s : ℝ) :
    ContDiff ℝ ⊤ (gFun X P s) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).mul contDiff_const).sub (contDiff_centeredCGF hexp)

/-- First derivative of `centeredCGF X P` at `0` vanishes on any probability space with
`0 ∈ interior (integrableExpSet (X - P[X]) P)`. -/
lemma deriv_centeredCGF_zero [IsProbabilityMeasure P]
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P)) :
    deriv (centeredCGF X P) 0 = 0 := by
  rw [show centeredCGF X P = cgf (fun ω ↦ X ω - P[X]) P from rfl, deriv_cgf_zero hexp]
  have hint : Integrable X P := by
    have hsub := integrable_of_mem_interior_integrableExpSet hexp
    have heq : (fun ω ↦ X ω - P[X]) + (fun _ ↦ P[X]) = X :=
      funext fun ω ↦ sub_add_cancel _ _
    exact heq ▸ hsub.add (integrable_const P[X])
  rw [integral_sub hint (integrable_const P[X]), integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_self, zero_div]

/-- Second derivative of `centeredCGF X P` equals the variance under the tilted probability
measure `P.tilted (lam * (X - P[X]) ·)`, and is therefore always nonnegative. -/
lemma iteratedDeriv_two_centeredCGF_eq_variance_tilted {lam : ℝ}
    (hlam : lam ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P)) :
    iteratedDeriv 2 (centeredCGF X P) lam =
      Var[fun ω ↦ X ω - P[X]; P.tilted (fun ω ↦ lam * (X ω - P[X]))] :=
  (variance_tilted_mul hlam).symm

/-- Nonnegativity of the second derivative of `centeredCGF X P` on the interior of the
exponential-integrability domain. -/
lemma iteratedDeriv_two_centeredCGF_nonneg {lam : ℝ}
    (hlam : lam ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P)) :
    0 ≤ iteratedDeriv 2 (centeredCGF X P) lam := by
  rw [iteratedDeriv_two_centeredCGF_eq_variance_tilted hlam]
  exact variance_nonneg _ _

/-- At `λ = 0`, the second derivative of `centeredCGF X P` equals `Var[X; P]`. -/
lemma iteratedDeriv_two_centeredCGF_zero [IsProbabilityMeasure P]
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P)) :
    iteratedDeriv 2 (centeredCGF X P) 0 = variance X P := by
  rw [iteratedDeriv_two_centeredCGF_eq_variance_tilted hexp]
  have htilt : P.tilted (fun ω ↦ (0 : ℝ) * (X ω - P[X])) = P := by
    simp
  rw [htilt]
  have hmeas : AEStronglyMeasurable X P := by
    have hsub := (aemeasurable_of_mem_interior_integrableExpSet hexp).aestronglyMeasurable
    have heq : (fun ω ↦ X ω - P[X]) + (fun _ ↦ P[X]) = X :=
      funext fun ω ↦ sub_add_cancel _ _
    exact heq ▸ hsub.add (aestronglyMeasurable_const)
  exact variance_sub_const hmeas P[X]

/-- First derivative of `gFun X P s` in `λ`. -/
lemma deriv_gFun (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) (s lam : ℝ) :
    deriv (gFun X P s) lam = lam * s - deriv (centeredCGF X P) lam := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2 * s) (lam * s) lam := by
    convert ((hasDerivAt_pow 2 lam).const_mul (1 / 2 : ℝ)).mul_const s using 1
    ring
  have hd2 : DifferentiableAt ℝ (centeredCGF X P) lam :=
    (contDiff_centeredCGF hexp).differentiable (by simp) lam
  exact (hd1.sub hd2.hasDerivAt).deriv

/-- First derivative of `gFun X P s` vanishes at `0`. -/
lemma deriv_gFun_zero [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) (s : ℝ) :
    deriv (gFun X P s) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P) := by
    rw [hexp, interior_univ]; trivial
  rw [deriv_gFun hexp s 0, zero_mul, deriv_centeredCGF_zero h0, sub_zero]

/-- Second derivative of `gFun X P s` in `λ`. -/
lemma iteratedDeriv_two_gFun (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (s lam : ℝ) :
    iteratedDeriv 2 (gFun X P s) lam = s - iteratedDeriv 2 (centeredCGF X P) lam := by
  have hsub : gFun X P s = (fun t ↦ 1 / 2 * t ^ 2 * s) - centeredCGF X P := rfl
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 / 2 * t ^ 2 * s) lam :=
    ((contDiff_const.mul (contDiff_id.pow 2)).mul contDiff_const).contDiffAt
  have h2 : ContDiffAt ℝ 2 (centeredCGF X P) lam :=
    (contDiff_centeredCGF hexp).contDiffAt.of_le (by simp)
  rw [hsub, iteratedDeriv_sub h1 h2]
  have hquad : iteratedDeriv 2 (fun t : ℝ ↦ 1 / 2 * t ^ 2 * s) lam = s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ ↦ 1 / 2 * t ^ 2 * s) = fun t ↦ t * s := by
      ext t
      exact (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const s |>.congr_deriv
        (by ring)).deriv
    rw [hd1]
    exact ((hasDerivAt_id lam).mul_const s |>.congr_deriv (by ring)).deriv
  rw [hquad]

/-- At `λ = 0`, the second derivative of `gFun X P s` equals `s - Var[X; P]`. -/
lemma iteratedDeriv_two_gFun_zero [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) (s : ℝ) :
    iteratedDeriv 2 (gFun X P s) 0 = s - variance X P := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P) := by
    rw [hexp, interior_univ]; trivial
  rw [iteratedDeriv_two_gFun hexp s 0, iteratedDeriv_two_centeredCGF_zero h0]

/-- Equivalence between `IsVarianceProxy X P s` and global nonnegativity of `gFun X P s` when
all exponential moments of `X - P[X]` exist. -/
lemma isVarianceProxy_iff_gFun_nonneg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ) {s : ℝ} (hs : 0 < s) :
    IsVarianceProxy X P s ↔ ∀ lam : ℝ, 0 ≤ gFun X P s lam := by
  have hint (lam : ℝ) : Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
    have hmem : lam ∈ integrableExpSet (fun ω ↦ X ω - P[X]) P := by rw [hexp]; trivial
    exact hmem
  constructor
  · intro hv lam
    have hcgf := hv.2.cgf_le lam
    rw [Real.coe_toNNReal _ hs.le] at hcgf
    rw [gFun_def, centeredCGF_def]
    linarith
  · intro hg
    refine ⟨hs, ⟨hint, fun lam ↦ ?_⟩⟩
    have hpos : 0 < mgf (fun ω ↦ X ω - P[X]) P lam := mgf_pos (hint lam)
    have hcgf : centeredCGF X P lam ≤ 1 / 2 * lam ^ 2 * s := by
      have := hg lam
      rw [gFun_def] at this
      linarith
    rw [centeredCGF_def, cgf] at hcgf
    rw [← Real.log_le_log_iff hpos (Real.exp_pos _), Real.log_exp, Real.coe_toNNReal _ hs.le]
    linarith

/-- Every variance proxy is at least the variance `Var[X; P]`. -/
lemma variance_le_of_isVarianceProxy [IsProbabilityMeasure P] {s : ℝ}
    (hs : IsVarianceProxy X P s) : variance X P ≤ s := by
  have hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ :=
    isVarianceProxy_integrableExpSet_eq_univ hs
  have hint : Integrable X P := isVarianceProxy_integrable hs
  have hmean : P[fun ω ↦ X ω - P[X]] = 0 := by
    rw [integral_sub hint (integrable_const P[X]), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hsub (t : ℝ) (ht : 0 < t) :
      Set.Icc 0 t ⊆ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P) := by
    rw [hexp, interior_univ]
    exact Set.subset_univ _
  have hbound (n : ℕ) : ∃ u ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      iteratedDeriv 2 (centeredCGF X P) u ≤ s := by
    have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨u, hu, heq⟩ :=
      exists_cgf_eq_iteratedDeriv_two_cgf_mul ht hmean (hsub _ ht)
    refine ⟨u, hu, ?_⟩
    have hle := hs.2.cgf_le (1 / ((n : ℝ) + 1))
    rw [Real.coe_toNNReal _ hs.1.le, heq] at hle
    have ht2 : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 / 2 := by positivity
    change iteratedDeriv 2 (cgf (fun ω ↦ X ω - P[X]) P) u ≤ s
    nlinarith
  choose u hu_mem hu_le using hbound
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact fun n ↦ (hu_mem n).1.le
    · exact fun n ↦ (hu_mem n).2.le
  have hcont : ContinuousAt (iteratedDeriv 2 (centeredCGF X P)) 0 :=
    ((contDiff_centeredCGF hexp).continuous_iteratedDeriv 2 (by simp)).continuousAt
  have hlim := le_of_tendsto (hcont.tendsto.comp hu_tend) (Eventually.of_forall hu_le)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P) := by
    rw [hexp, interior_univ]; trivial
  rwa [iteratedDeriv_two_centeredCGF_zero h0] at hlim

/-- The optimal variance proxy is bounded below by the variance whenever `X` is sub-Gaussian. -/
lemma variance_le_optimalVarianceProxy [IsProbabilityMeasure P]
    (hsub : IsSubgaussian X P) : variance X P ≤ optimalVarianceProxy X P :=
  le_csInf hsub fun _ hv ↦ variance_le_of_isVarianceProxy hv

end CGFAndGFun

section LawAndAffineInvariance

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}

/-- `IsVarianceProxy` is invariant under identical distributions. -/
lemma isVarianceProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y P Q)
    {v : ℝ} : IsVarianceProxy X P v ↔ IsVarianceProxy Y Q v := by
  have hmean : P[X] = Q[Y] := hXY.integral_eq
  have hsub : IdentDistrib (fun ω ↦ X ω - P[X]) (fun ω' ↦ Y ω' - Q[Y]) P Q := by
    rw [hmean]
    exact hXY.comp (measurable_id.sub_const Q[Y])
  constructor <;> intro hv
  · exact ⟨hv.1, hv.2.congr_identDistrib hsub⟩
  · exact ⟨hv.1, hv.2.congr_identDistrib hsub.symm⟩

/-- `IsSubgaussian` is invariant under identical distributions. -/
lemma isSubgaussian_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y P Q) :
    IsSubgaussian X P ↔ IsSubgaussian Y Q := by
  simp only [isSubgaussian_def, isVarianceProxy_congr_identDistrib hXY]

/-- `optimalVarianceProxy` is invariant under identical distributions. -/
lemma optimalVarianceProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y P Q) :
    optimalVarianceProxy X P = optimalVarianceProxy Y Q := by
  simp only [optimalVarianceProxy_def]
  congr 1
  ext v
  exact isVarianceProxy_congr_identDistrib hXY

/-- `IsStrictlySubgaussian` is invariant under identical distributions. -/
lemma isStrictlySubgaussian_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y P Q) :
    IsStrictlySubgaussian X P ↔ IsStrictlySubgaussian Y Q := by
  rw [isStrictlySubgaussian_def, isStrictlySubgaussian_def,
    isSubgaussian_congr_identDistrib hXY,
    optimalVarianceProxy_congr_identDistrib hXY,
    ← variance_id_map hXY.aemeasurable_fst, ← variance_id_map hXY.aemeasurable_snd,
    hXY.map_eq]

/-- `optimalVarianceProxy X P` equals `optimalVarianceProxy id (P.map X)` for a.e.-measurable
random variables. -/
lemma optimalVarianceProxy_id_map {X : Ω → ℝ} (hX : AEMeasurable X P) :
    optimalVarianceProxy X P = optimalVarianceProxy id (P.map X) :=
  optimalVarianceProxy_congr_identDistrib ⟨hX, measurable_id.aemeasurable, by simp⟩

/-- `IsStrictlySubgaussian X P` is equivalent to `IsStrictlySubgaussian id (P.map X)`. -/
lemma isStrictlySubgaussian_id_map {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsStrictlySubgaussian X P ↔ IsStrictlySubgaussian id (P.map X) :=
  isStrictlySubgaussian_congr_identDistrib ⟨hX, measurable_id.aemeasurable, by simp⟩

/-- Variance proxy under affine transformation `a * X + b` for `a ≠ 0` and integrable `X`. -/
lemma isVarianceProxy_const_mul_add_iff [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {a b v : ℝ} (ha : a ≠ 0) :
    IsVarianceProxy (fun ω ↦ a * X ω + b) P (a ^ 2 * v) ↔ IsVarianceProxy X P v := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hmean : P[fun ω ↦ a * X ω + b] = a * P[X] + b := by
    rw [integral_add (hX.const_mul a) (integrable_const b), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcentered : (fun ω ↦ (a * X ω + b) - P[fun ω ↦ a * X ω + b]) =
      fun ω ↦ a * (X ω - P[X]) := by
    ext ω
    rw [hmean]
    ring
  have heq1 (t : ℝ) :
      (fun ω ↦ Real.exp (t * (X ω - P[X]))) =
        fun ω ↦ Real.exp (t * a⁻¹ * (a * X ω + b - P[fun ω ↦ a * X ω + b])) := by
    ext ω
    congr 1
    have hpt : a * X ω + b - P[fun ω ↦ a * X ω + b] = a * (X ω - P[X]) :=
      congrFun hcentered ω
    rw [hpt]
    field_simp
  have heq2 (t : ℝ) :
      (fun ω ↦ Real.exp (t * (a * X ω + b - P[fun ω ↦ a * X ω + b]))) =
        fun ω ↦ Real.exp (t * a * (X ω - P[X])) := by
    ext ω
    congr 1
    have hpt : a * X ω + b - P[fun ω ↦ a * X ω + b] = a * (X ω - P[X]) :=
      congrFun hcentered ω
    rw [hpt]
    ring
  constructor
  · intro hv
    have hv_pos : 0 < v := pos_of_mul_pos_right hv.1 ha2.le
    refine ⟨hv_pos, ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · rw [heq1]
      exact hv.2.integrable_exp_mul (t * a⁻¹)
    · have hle := hv.2.mgf_le (t * a⁻¹)
      rw [Real.coe_toNNReal _ hv.1.le] at hle
      rw [mgf, heq1]
      refine hle.trans (Real.exp_le_exp.mpr ?_)
      rw [Real.coe_toNNReal _ hv_pos.le]
      field_simp
      exact le_rfl
  · intro hv
    refine ⟨mul_pos ha2 hv.1, ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · rw [heq2]
      exact hv.2.integrable_exp_mul (t * a)
    · have hle := hv.2.mgf_le (t * a)
      rw [Real.coe_toNNReal _ hv.1.le] at hle
      rw [mgf, heq2]
      refine hle.trans (Real.exp_le_exp.mpr ?_)
      rw [Real.coe_toNNReal _ (mul_pos ha2 hv.1).le]
      ring_nf
      exact le_rfl

/-- Optimal variance proxy scales quadratically under affine transformations `a * X + b`
when `X` is integrable and `a ≠ 0`. -/
lemma optimalVarianceProxy_const_mul_add [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {a b : ℝ} (ha : a ≠ 0) :
    optimalVarianceProxy (fun ω ↦ a * X ω + b) P = a ^ 2 * optimalVarianceProxy X P := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  rw [optimalVarianceProxy_def, optimalVarianceProxy_def]
  have hset : {w : ℝ | IsVarianceProxy (fun ω ↦ a * X ω + b) P w} =
      (fun v ↦ a ^ 2 * v) '' {v : ℝ | IsVarianceProxy X P v} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hw
      refine ⟨w / a ^ 2, ?_, by field_simp⟩
      rwa [← isVarianceProxy_const_mul_add_iff hX ha, show a ^ 2 * (w / a ^ 2) = w by field_simp]
    · rintro ⟨v, hv, rfl⟩
      exact (isVarianceProxy_const_mul_add_iff hX ha).mpr hv
  rw [hset]
  by_cases hne : {v : ℝ | IsVarianceProxy X P v}.Nonempty
  · have hbdd : BddBelow ((fun v ↦ a ^ 2 * v) '' {v : ℝ | IsVarianceProxy X P v}) :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact mul_nonneg ha2.le hu.1.le⟩
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' ha2]
      exact le_csInf hne fun v hv ↦ (div_le_iff₀' ha2).mpr (csInf_le hbdd ⟨v, hv, rfl⟩)
    · have hne_im : ((fun v ↦ a ^ 2 * v) '' {v : ℝ | IsVarianceProxy X P v}).Nonempty :=
        ⟨a ^ 2 * hne.some, hne.some, hne.some_mem, rfl⟩
      refine le_csInf hne_im ?_
      rintro _ ⟨v, hv, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le bddBelow_isVarianceProxy hv) ha2.le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Strict sub-Gaussianity is invariant under non-degenerate affine transformations `a * X + b`. -/
lemma isStrictlySubgaussian_const_mul_add_iff [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {a b : ℝ} (ha : a ≠ 0) :
    IsStrictlySubgaussian (fun ω ↦ a * X ω + b) P ↔ IsStrictlySubgaussian X P := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hsub_iff : IsSubgaussian (fun ω ↦ a * X ω + b) P ↔ IsSubgaussian X P := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w / a ^ 2, (isVarianceProxy_const_mul_add_iff hX ha).mp
        (by simpa [mul_div_cancel₀ _ ha2.ne'] using hw)⟩
    · rintro ⟨v, hv⟩
      exact ⟨a ^ 2 * v, (isVarianceProxy_const_mul_add_iff hX ha).mpr hv⟩
  have hvar : variance (fun ω ↦ a * X ω + b) P = a ^ 2 * variance X P := by
    rw [variance_add_const (hX.aestronglyMeasurable.const_mul a) b, variance_const_mul]
  rw [isStrictlySubgaussian_def, isStrictlySubgaussian_def, hsub_iff,
    optimalVarianceProxy_const_mul_add hX ha, hvar, mul_right_inj' ha2.ne']

end LawAndAffineInvariance

section ThreeMassMeasure

/-- The 3-mass discrete distribution supported on `{-a, 0, a}` assigning masses `p₁` to `-a`,
`1 - p₁ - p₂` to `0`, and `p₂` to `a`. -/
def threeMassMeasure (a p₁ p₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₁ • Measure.dirac (-a) +
    ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac 0 +
    ENNReal.ofReal p₂ • Measure.dirac a

/-- Unfolding lemma for `threeMassMeasure`. -/
lemma threeMassMeasure_def (a p₁ p₂ : ℝ) :
    threeMassMeasure a p₁ p₂ =
      ENNReal.ofReal p₁ • Measure.dirac (-a) +
        ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac 0 +
        ENNReal.ofReal p₂ • Measure.dirac a := rfl

/-- When `0 ≤ p₁`, `0 ≤ p₂`, and `p₁ + p₂ ≤ 1`, `threeMassMeasure a p₁ p₂` is a probability
measure. -/
lemma isProbabilityMeasure_threeMassMeasure {a p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) : IsProbabilityMeasure (threeMassMeasure a p₁ p₂) := by
  refine ⟨?_⟩
  rw [threeMassMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [show 1 - p₁ - p₂ = 1 - (p₁ + p₂) by ring,
    ← ENNReal.ofReal_add hp₁ (sub_nonneg.mpr hp₃), ← ENNReal.ofReal_add (by linarith) hp₂]
  simp [show p₁ + (1 - (p₁ + p₂)) + p₂ = 1 by ring]

/-- Bridge connecting `threeMassMeasure a p₁ p₂` to `TauCeti.Probability.categoricalMeasure` on
`Fin 3`. -/
lemma threeMassMeasure_eq_map_categoricalMeasure {a p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) :
    threeMassMeasure a p₁ p₂ =
      (TauCeti.Probability.categoricalMeasure
        { weights := Finsupp.equivFunOnFinite.symm fun i : Fin 3 ↦
            if i = 0 then NNReal.mk p₁ hp₁
            else if i = 1 then NNReal.mk (1 - p₁ - p₂) (by linarith)
            else NNReal.mk p₂ hp₂
          nonneg := fun _ ↦ bot_le
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
            apply NNReal.coe_injective
            simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.isValue, ↓reduceIte, one_ne_zero,
              Fin.reduceEq, NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one]
            ring }).map
        (fun i : Fin 3 ↦ if i = 0 then -a else if i = 1 then 0 else a) := by
  set f : Fin 3 → ℝ := fun i ↦ if i = 0 then -a else if i = 1 then 0 else a
  have hf : Measurable f := measurable_of_finite f
  rw [TauCeti.Probability.categoricalMeasure_def, Fin.sum_univ_three]
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf,
    Measure.map_dirac' hf]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.isValue, ↓reduceIte, one_ne_zero,
    Fin.reduceEq, f]
  rw [threeMassMeasure_def, ENNReal.ofReal_eq_coe_nnreal hp₁,
    ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 1 - p₁ - p₂), ENNReal.ofReal_eq_coe_nnreal hp₂]

/-- Integration against `threeMassMeasure a p₁ p₂` evaluates to the three-point weighted sum. -/
lemma integral_threeMassMeasure {a p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂threeMassMeasure a p₁ p₂ =
      p₁ * f (-a) + (1 - p₁ - p₂) * f 0 + p₂ * f a := by
  have h1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac (-a)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f (ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h3 : Integrable f (ENNReal.ofReal p₂ • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [threeMassMeasure_def, integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p₁ - p₂), ENNReal.toReal_ofReal hp₂]

/-- Every function is integrable against `threeMassMeasure a p₁ p₂`. -/
lemma integrable_threeMassMeasure (a p₁ p₂ : ℝ) (f : ℝ → ℝ) :
    Integrable f (threeMassMeasure a p₁ p₂) := by
  have h1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac (-a)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f (ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h3 : Integrable f (ENNReal.ofReal p₂ • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [threeMassMeasure_def]
  exact (h1.add_measure h2).add_measure h3

/-- All exponential moments of `id` under `threeMassMeasure a p₁ p₂` are finite. -/
lemma integrableExpSet_threeMassMeasure (a p₁ p₂ : ℝ) :
    integrableExpSet id (threeMassMeasure a p₁ p₂) = Set.univ := by
  ext t
  simp [integrableExpSet, integrable_threeMassMeasure]

/-- Exact characterization of `HasLaw X (threeMassMeasure a p₁ p₂) P` in terms of support on
`{-a, 0, a}` and point masses. -/
lemma hasLaw_threeMassMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a p₁ p₂ : ℝ} (ha : 0 < a) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) :
    HasLaw X (threeMassMeasure a p₁ p₂) P ↔
      AEMeasurable X P ∧ (∀ᵐ ω ∂P, X ω = -a ∨ X ω = 0 ∨ X ω = a) ∧
        P.real {ω | X ω = -a} = p₁ ∧ P.real {ω | X ω = 0} = 1 - p₁ - p₂ ∧
        P.real {ω | X ω = a} = p₂ := by
  have hne1 : -a ≠ (0 : ℝ) := by linarith
  have hne2 : -a ≠ a := by linarith
  have hne3 : (0 : ℝ) ≠ a := by linarith
  have : IsProbabilityMeasure (threeMassMeasure a p₁ p₂) :=
    isProbabilityMeasure_threeMassMeasure hp₁ hp₂ hp₃
  have hsupp_eq : 0 ≤ 1 - p₁ - p₂ := by linarith
  have hnull3 : threeMassMeasure a p₁ p₂ ({-a, 0, a}ᶜ) = 0 := by
    rw [threeMassMeasure_def]
    simp [hne1, hne2, hne3]
  constructor
  · intro hX
    refine ⟨hX.aemeasurable, ?_, ?_, ?_, ?_⟩
    · have hae : ∀ᵐ x ∂threeMassMeasure a p₁ p₂, x = -a ∨ x = 0 ∨ x = a := by
        rw [ae_iff]
        convert hnull3 using 2
        ext x; simp [not_or]
      exact (ae_map_iff hX.aemeasurable (by measurability)).mp (hX.map_eq ▸ hae)
    · rw [show {ω | X ω = -a} = X ⁻¹' {-a} by rfl,
        ← map_measureReal_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _),
        hX.map_eq, measureReal_def, threeMassMeasure_def]
      simp [Measure.dirac_apply', hne1.symm, hne2.symm, ENNReal.toReal_ofReal hp₁]
    · rw [show {ω | X ω = 0} = X ⁻¹' {0} by rfl,
        ← map_measureReal_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _),
        hX.map_eq, measureReal_def, threeMassMeasure_def]
      simp [Measure.dirac_apply', hne1, hne3.symm, ENNReal.toReal_ofReal hsupp_eq]
    · rw [show {ω | X ω = a} = X ⁻¹' {a} by rfl,
        ← map_measureReal_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _),
        hX.map_eq, measureReal_def, threeMassMeasure_def]
      simp [Measure.dirac_apply', hne2, hne3, ENNReal.toReal_ofReal hp₂]
  · rintro ⟨hm, hsupp, hm1, hm0, hm2⟩
    refine ⟨hm, ?_⟩
    ext s hs
    have ht_meas : MeasurableSet ({-a, 0, a} : Set ℝ) := by measurability
    have hcover : P.map X (s ∩ {-a, 0, a}) = P.map X s := by
      have hnull : P.map X ({-a, 0, a}ᶜ) = 0 := by
        rw [Measure.map_apply_of_aemeasurable hm (by measurability),
          show X ⁻¹' ({-a, 0, a} : Set ℝ)ᶜ = {ω | ¬(X ω = -a ∨ X ω = 0 ∨ X ω = a)} by
            ext ω; simp [not_or],
          ← ae_iff]
        exact hsupp
      rw [← measure_inter_add_sdiff s ht_meas]
      have hdiff : P.map X (s \ {-a, 0, a}) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl s _) hnull
      rw [hdiff, add_zero]
    have hcover3 : threeMassMeasure a p₁ p₂ (s ∩ {-a, 0, a}) = threeMassMeasure a p₁ p₂ s := by
      rw [← measure_inter_add_sdiff s ht_meas]
      rw [measure_mono_null (Set.sdiff_subset_compl s _) hnull3, add_zero]
    rw [← hcover, ← hcover3]
    have hpt (c : ℝ) (hc : P.real {ω | X ω = c} = (threeMassMeasure a p₁ p₂).real {c}) :
        P.map X {c} = threeMassMeasure a p₁ p₂ {c} := by
      rw [← ofReal_measureReal (measure_ne_top _ _),
        ← ofReal_measureReal (measure_ne_top (threeMassMeasure a p₁ p₂) {c})]
      congr 1
      rw [← hc, measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hm (measurableSet_singleton c)]
      rfl
    have hma : P.map X {-a} = threeMassMeasure a p₁ p₂ {-a} := by
      refine hpt (-a) ?_
      rw [hm1, measureReal_def, threeMassMeasure_def]
      simp [Measure.dirac_apply', hne1.symm, hne2.symm, ENNReal.toReal_ofReal hp₁]
    have hm0' : P.map X {0} = threeMassMeasure a p₁ p₂ {0} := by
      refine hpt 0 ?_
      rw [hm0, measureReal_def, threeMassMeasure_def]
      simp [Measure.dirac_apply', hne1, hne3.symm, ENNReal.toReal_ofReal hsupp_eq]
    have hm2' : P.map X {a} = threeMassMeasure a p₁ p₂ {a} := by
      refine hpt a ?_
      rw [hm2, measureReal_def, threeMassMeasure_def]
      simp [Measure.dirac_apply', hne2, hne3, ENNReal.toReal_ofReal hp₂]
    have hsunion : s ∩ {-a, 0, a} = (s ∩ {-a}) ∪ (s ∩ {0}) ∪ (s ∩ {a}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      tauto
    have hsplit (μ : Measure ℝ) :
        μ (s ∩ {-a, 0, a}) = μ (s ∩ {-a}) + μ (s ∩ {0}) + μ (s ∩ {a}) := by
      rw [hsunion, measure_union, measure_union]
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne1 (hx1.2.symm.trans hx2.2)
      · exact hs.inter (measurableSet_singleton _)
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rcases hx1 with hx1 | hx1
          · exact hne2 (hx1.2.symm.trans hx2.2)
          · exact hne3 (hx1.2.symm.trans hx2.2)
      · exact hs.inter (measurableSet_singleton _)
    have hcap (c : ℝ) (hc : P.map X {c} = threeMassMeasure a p₁ p₂ {c}) :
        P.map X (s ∩ {c}) = threeMassMeasure a p₁ p₂ (s ∩ {c}) := by
      by_cases hmem : c ∈ s
      · simpa [hmem] using hc
      · simp [hmem]
    rw [hsplit, hsplit, hcap (-a) hma, hcap 0 hm0', hcap a hm2']

end ThreeMassMeasure

end Papers.arxiv_2510_06132
