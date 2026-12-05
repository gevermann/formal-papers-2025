module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2508_16813.CompactSupremum
public import Papers.arxiv_2508_16813.GlobalSupremum

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries

/-!
# Almost Sure Suprema Bounds and Joint Non-Vacuity Witnesses

Borel–Cantelli almost sure bounds for independent sequences of spherical random weight-$k$ cusp
forms across all admissible even weights ($k \ge 12$, $k \ne 14$) modeled on the canonical
infinite product probability space `Measure.infinitePi`, together with concrete non-degenerate
intended-domain joint non-vacuity witnesses (`K = fdTrunc 2`, weights `k = 12` and `k = 24`):

1. **Canonical product space for independent random cusp forms (`admissibleWeight`,
   `admissibleWeightProb`, `admissibleWeight_surjective`)**: infinite product probability measure
   over all admissible even weights $k_n \ge 12$ ($k_n \ne 14$), proving mutual independence via
   `ProbabilityTheory.iIndepFun_infinitePi` and exact marginal law
   `sphereProb (dimCuspForm (admissibleWeight n))`.
2. **Almost sure compact and global supremum bounds (`almost_sure_compact_sup_eventually_le`,
   `almost_sure_compact_sup_le`, `almost_sure_global_sup_eventually_le`,
   `almost_sure_global_sup_le`)**: Borel–Cantelli consequences of `cor_exp_decay_prob` and
   `cor_exp_decay_prob_glob` yielding $\sup_{z \in K} |h_k(z)| \le C \sqrt{\log k}$ and
   $\sup_{z \in \mathcal{D}} |h_k(z)| \le C k^{1/4} \sqrt{\log k}$ almost surely.
3. **Intended-domain joint non-vacuity witnesses**: explicit verification that
   `K = fdTrunc 2`, `k = 12` (`dimCuspForm 12 = 1`), and `k = 24` (`dimCuspForm 24 = 2`) with
   `peterssonBasis k` jointly satisfy the hypotheses of all principal theorems.

## Source correspondence

Formalizes Section 2.2.1 ("Almost sure bounds for the supremum", lines 486–498) of
`random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16813

open Filter MeasureTheory ProbabilityTheory Set
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real

/-! ### 1. Independent Product Probability Space Across Admissible Weights -/

section ProductProbabilityModel

/-- Indexing of admissible even weights `k ≥ 12` (`k ≠ 14`): `0 ↦ 12`, `n + 1 ↦ 2 * n + 16`. -/
def admissibleWeight : ℕ → ℕ
  | 0 => 12
  | n + 1 => 2 * n + 16

/-- Unfolding lemma for `admissibleWeight` at `0`. -/
@[simp] theorem admissibleWeight_zero : admissibleWeight 0 = 12 := by rfl

/-- Unfolding lemma for `admissibleWeight` at successors. -/
@[simp] theorem admissibleWeight_succ (n : ℕ) : admissibleWeight (n + 1) = 2 * n + 16 := by rfl

/-- Every `admissibleWeight n` is an even integer at least `12` and distinct from `14`. -/
theorem admissibleWeight_spec (n : ℕ) :
    Even (admissibleWeight n) ∧ 12 ≤ admissibleWeight n ∧ admissibleWeight n ≠ 14 := by
  cases n with
  | zero => rw [admissibleWeight_zero]; exact ⟨⟨6, rfl⟩, by norm_num, by norm_num⟩
  | succ n => rw [admissibleWeight_succ]; exact ⟨⟨n + 8, by omega⟩, by omega, by omega⟩

/-- Every admissible even weight `k ≥ 12` (`k ≠ 14`) equals `admissibleWeight n` for a unique
`n : ℕ`. -/
theorem admissibleWeight_surjective {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k) (hk14 : k ≠ 14) :
    ∃! n : ℕ, admissibleWeight n = k := by
  rcases eq_or_lt_of_le hk12 with rfl | hgt
  · refine ⟨0, admissibleWeight_zero, fun m hm ↦ ?_⟩
    cases m with
    | zero => rfl
    | succ m => rw [admissibleWeight_succ] at hm; omega
  · obtain ⟨m, rfl⟩ := hk
    have hm8 : 8 ≤ m := by omega
    refine ⟨m - 8 + 1, ?_, fun n hn ↦ ?_⟩
    · dsimp only; rw [admissibleWeight_succ]; omega
    · cases n with
      | zero => rw [admissibleWeight_zero] at hn; omega
      | succ n => rw [admissibleWeight_succ] at hn; omega

/-- Lower linear bound `2 * n + 12 ≤ admissibleWeight n`. -/
theorem two_mul_add_twelve_le_admissibleWeight (n : ℕ) : 2 * n + 12 ≤ admissibleWeight n := by
  cases n <;> simp only [admissibleWeight_zero, admissibleWeight_succ] <;> omega

/-- Strict monotonicity of `admissibleWeight`. -/
theorem admissibleWeight_strictMono : StrictMono admissibleWeight := by
  intro a b hab
  cases a <;> cases b <;>
    simp only [admissibleWeight_zero, admissibleWeight_succ] at hab ⊢ <;> omega

/-- For every `n : ℕ`, `1 ≤ dimCuspForm (admissibleWeight n)`. -/
theorem one_le_dimCuspForm_admissibleWeight (n : ℕ) :
    1 ≤ dimCuspForm (admissibleWeight n) :=
  let ⟨he, h12, h14⟩ := admissibleWeight_spec n
  (dimCuspForm_pos_iff he).mpr ⟨h12, h14⟩

/-- Coordinate probability space for independent spherical random cusp forms across all
admissible weights `admissibleWeight n`. -/
abbrev AdmissibleSphereProd : Type := ∀ n : ℕ, SphereSample (dimCuspForm (admissibleWeight n))

/-- Every factor measure `sphereProb (dimCuspForm (admissibleWeight n))` is a probability
measure. -/
theorem isProbabilityMeasure_sphereProb_admissible (n : ℕ) :
    IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
  isProbabilityMeasure_sphereProb (one_le_dimCuspForm_admissibleWeight n)

/-- Canonical infinite product probability measure `Measure.infinitePi` of independent uniform
spherical draws across all admissible weights `admissibleWeight n`. -/
def admissibleWeightProb : Measure AdmissibleSphereProd :=
  let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
    isProbabilityMeasure_sphereProb_admissible
  Measure.infinitePi (fun n ↦ sphereProb (dimCuspForm (admissibleWeight n)))

/-- Unfolding lemma for `admissibleWeightProb`. -/
theorem admissibleWeightProb_def :
    admissibleWeightProb =
      let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
        isProbabilityMeasure_sphereProb_admissible
      Measure.infinitePi (fun n ↦ sphereProb (dimCuspForm (admissibleWeight n))) := by
  rw [admissibleWeightProb]

/-- `admissibleWeightProb` is a probability measure. -/
theorem isProbabilityMeasure_admissibleWeightProb :
    IsProbabilityMeasure admissibleWeightProb := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
    isProbabilityMeasure_sphereProb_admissible
  rw [admissibleWeightProb_def]
  exact inferInstance

/-- Joint mutual independence of coordinate draws `(ω ↦ ω n)` under `admissibleWeightProb`. -/
theorem iIndepFun_eval_admissibleWeightProb :
    iIndepFun (fun n (ω : AdmissibleSphereProd) ↦ ω n) admissibleWeightProb := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
    isProbabilityMeasure_sphereProb_admissible
  rw [admissibleWeightProb_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ u ↦ u) fun _ ↦ measurable_id

/-- Mutual independence of the sequence of random normalized cusp forms
`n ↦ (ω ↦ normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n))` on `admissibleWeightProb`.
-/
theorem iIndepFun_normalizedRandomCuspForm_admissibleWeightProb
    (B : ∀ n, Fin (dimCuspForm (admissibleWeight n)) →
      CuspForm 𝒮ℒ (admissibleWeight n : ℤ)) :
    iIndepFun (fun n (ω : AdmissibleSphereProd) ↦
      normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) admissibleWeightProb := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
    isProbabilityMeasure_sphereProb_admissible
  rw [admissibleWeightProb_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (X := fun n u ↦ normalizedRandomCuspForm (admissibleWeight n) (B n) u)
    fun n ↦ Measurable.of_eval fun z ↦
      (continuous_normalizedRandomCuspForm_fst (admissibleWeight n) (B n) z).measurable

/-- Marginal law of each coordinate `ω ↦ ω n` under `admissibleWeightProb` equals
`sphereProb (dimCuspForm (admissibleWeight n))`. -/
theorem hasLaw_eval_admissibleWeightProb (n : ℕ) :
    HasLaw (fun ω : AdmissibleSphereProd ↦ ω n)
      (sphereProb (dimCuspForm (admissibleWeight n))) admissibleWeightProb := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
    isProbabilityMeasure_sphereProb_admissible
  rw [admissibleWeightProb_def]
  exact ⟨(measurable_pi_apply n).aemeasurable,
    Measure.infinitePi_map_eval (μ := fun m ↦ sphereProb (dimCuspForm (admissibleWeight m))) n⟩

/-- Mutual independence and exact spherical marginal laws for arbitrary observables `F n`
measurable on `SphereSample (dimCuspForm (admissibleWeight n))`. -/
theorem iIndepFun_and_hasLaw_admissibleWeightProb {α : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)]
    (F : ∀ n, SphereSample (dimCuspForm (admissibleWeight n)) → α n)
    (hF : ∀ n, Measurable (F n)) :
    iIndepFun (fun n (ω : AdmissibleSphereProd) ↦ F n (ω n)) admissibleWeightProb ∧
      ∀ n, HasLaw (fun ω : AdmissibleSphereProd ↦ F n (ω n))
        ((sphereProb (dimCuspForm (admissibleWeight n))).map (F n)) admissibleWeightProb := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (sphereProb (dimCuspForm (admissibleWeight n))) :=
    isProbabilityMeasure_sphereProb_admissible
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [admissibleWeightProb_def]; exact ProbabilityTheory.iIndepFun_infinitePi hF
  · exact HasLaw.comp (X := fun ω : AdmissibleSphereProd ↦ ω n) (Y := F n)
      ⟨(hF n).aemeasurable, rfl⟩ (hasLaw_eval_admissibleWeightProb n)

end ProductProbabilityModel

/-! ### 2. Almost Sure Compact and Global Supremum Bounds via Borel–Cantelli -/

section AlmostSureBounds

private lemma summable_two_div_admissibleWeight_sq :
    Summable fun n : ℕ ↦ (2 : ℝ) / (admissibleWeight n : ℝ) ^ 2 := by
  have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (h1.mul_left 2)
  have hle : (n : ℝ) + 1 ≤ (admissibleWeight n : ℝ) := by
    exact_mod_cast (by have := two_mul_add_twelve_le_admissibleWeight n; omega :
      n + 1 ≤ admissibleWeight n)
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ (admissibleWeight n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left zero_le_two (by positivity) hsq

private lemma two_exp_neg_two_log_le_two_div_sq {k : ℕ} (hk12 : 12 ≤ k) :
    2 * Real.exp (-2 * Real.log (k : ℝ)) ≤ 2 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [show (-2 : ℝ) * Real.log (k : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (k : ℝ)) by
      push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hk_pos, div_eq_mul_inv]

private lemma log_admissibleWeight_pos (n : ℕ) : 0 < Real.log (admissibleWeight n : ℝ) := by
  have h12 : (12 : ℝ) ≤ (admissibleWeight n : ℝ) := by
    exact_mod_cast (admissibleWeight_spec n).2.1
  exact Real.log_pos (by linarith)

private lemma ae_eventually_le_of_summable_tail
    (X : ℕ → AdmissibleSphereProd → ℝ) (f : ℕ → ℝ)
    (hsum : Summable fun n : ℕ ↦ admissibleWeightProb.real {ω | f n < X n ω}) :
    ∀ᵐ ω ∂admissibleWeightProb, ∀ᶠ n in atTop, X n ω ≤ f n := by
  have : IsProbabilityMeasure admissibleWeightProb := isProbabilityMeasure_admissibleWeightProb
  have hlim0 : admissibleWeightProb (limsup (fun n ↦ {ω | f n < X n ω}) atTop) = 0 :=
    ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
  have hae : ∀ᵐ ω ∂admissibleWeightProb, ω ∉ limsup (fun n ↦ {ω | f n < X n ω}) atTop := by
    rw [ae_iff]; simp_rw [not_not]; exact hlim0
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem] at hω
  simp only [Filter.not_frequently, not_lt, Set.mem_ofPred_eq] at hω
  exact hω

private lemma ae_forall_le_of_eventually_le
    (X : ℕ → AdmissibleSphereProd → ℝ) (g : ℕ → ℝ)
    (hg : ∀ n : ℕ, 0 < g n)
    (hevent : ∀ᵐ ω ∂admissibleWeightProb, ∃ C₀ > 0, ∀ᶠ n in atTop, X n ω ≤ C₀ * g n) :
    ∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ, X n ω ≤ C * g n := by
  filter_upwards [hevent] with ω ⟨C₀, hC₀, hω⟩
  rw [Filter.eventually_atTop] at hω
  obtain ⟨N, hN⟩ := hω
  let S : Finset ℕ := Finset.range N
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨C₀, hC₀, fun n ↦ hN n (Nat.zero_le n)⟩
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
    have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr hN_pos⟩
    refine ⟨max C₀ (S.sup' hS fun n ↦ X n ω / g n), lt_of_lt_of_le hC₀ (le_max_left _ _),
      fun n ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · have hmem : n ∈ S := Finset.mem_range.mpr hn
      have hdiv : X n ω / g n ≤ max C₀ (S.sup' hS fun m ↦ X m ω / g m) :=
        (Finset.le_sup' (fun m ↦ X m ω / g m) hmem).trans (le_max_right _ _)
      exact (div_le_iff₀ (hg n)).mp hdiv
    · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg n).le)

/-- Almost sure compact supremum bound (Section 2.2.1): for any compact subset
`K ⊆ ModularGroup.fd` of positive hyperbolic area and any family of Petersson-orthonormal bases
`B n` indexed over all admissible weights `admissibleWeight n`, there exists a constant `C > 0`
depending only on `K` such that under `admissibleWeightProb` (where the weight-`admissibleWeight n`
fields are mutually independent with spherical laws), almost surely for all sufficiently large `n`,
`supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
  C * Real.sqrt (Real.log (admissibleWeight n))`. -/
theorem almost_sure_compact_sup_eventually_le {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K)
    (B : ∀ n : ℕ, Fin (dimCuspForm (admissibleWeight n)) →
      CuspForm 𝒮ℒ (admissibleWeight n : ℤ))
    (hB : ∀ n : ℕ, IsPeterssonONB (B n)) :
    ∃ C > 0, ∀ᵐ ω ∂admissibleWeightProb, ∀ᶠ n in atTop,
      supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
        C * Real.sqrt (Real.log (admissibleWeight n)) := by
  obtain ⟨c₀, c₁, c, hc₀_pos, hc₀₁, hc_pos, hdec⟩ := cor_exp_decay_prob hK hK_fd hvol
  have hc₁_pos : 0 < c₁ := hc₀_pos.trans hc₀₁
  let A : ℝ := Real.sqrt (2 / c)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  refine ⟨c₁ + A, by positivity, ?_⟩
  have htail_le (n : ℕ) :
      admissibleWeightProb.real
          {ω | (c₁ + A) * Real.sqrt (Real.log (admissibleWeight n)) <
            supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n))} ≤
        2 / (admissibleWeight n : ℝ) ^ 2 := by
    have hlog_pos := log_admissibleWeight_pos n
    let r : ℝ := A * Real.sqrt (Real.log (admissibleWeight n))
    have hr_pos : 0 < r := mul_pos hA_pos (Real.sqrt_pos.mpr hlog_pos)
    have hr_eq : (c₁ + A) * Real.sqrt (Real.log (admissibleWeight n)) =
        c₁ * Real.sqrt (Real.log (admissibleWeight n)) + r := by dsimp only [r]; ring
    let E₀ : Set (SphereSample (dimCuspForm (admissibleWeight n))) :=
      {u | c₁ * Real.sqrt (Real.log (admissibleWeight n)) + r <
        supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) u)}
    have hE_eq : {ω : AdmissibleSphereProd |
        (c₁ + A) * Real.sqrt (Real.log (admissibleWeight n)) <
          supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n))} =
        (fun ω : AdmissibleSphereProd ↦ ω n) ⁻¹' E₀ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₀, hr_eq]
    have hE_meas : MeasurableSet E₀ := measurableSet_lt measurable_const
      (measurable_supNormOn_normalizedRandomCuspForm (admissibleWeight n) (B n) K)
    have hlaw := hasLaw_eval_admissibleWeightProb n
    have hprob_eq : admissibleWeightProb.real ((fun ω : AdmissibleSphereProd ↦ ω n) ⁻¹' E₀) =
        (sphereProb (dimCuspForm (admissibleWeight n))).real E₀ := by
      rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply n) hE_meas,
        hlaw.map_eq]
    rw [hE_eq, hprob_eq]
    obtain ⟨he, h12, h14⟩ := admissibleWeight_spec n
    have hbd := (hdec he h12 h14 (hB n) hr_pos).1
    have hexp_eq : -c * r ^ 2 = -2 * Real.log (admissibleWeight n : ℝ) := by
      dsimp only [r, A]
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_pos.le]
      field_simp [hc_pos.ne']
    rw [hexp_eq] at hbd
    exact hbd.trans (two_exp_neg_two_log_le_two_div_sq h12)
  exact ae_eventually_le_of_summable_tail
    (fun n ω ↦ supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)))
    (fun n ↦ (c₁ + A) * Real.sqrt (Real.log (admissibleWeight n)))
    (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) htail_le
      summable_two_div_admissibleWeight_sq)

/-- Almost sure compact supremum bound for all admissible weights: almost surely under
`admissibleWeightProb`, there exists `C > 0` (random) such that for every `n : ℕ`,
`supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
  C * Real.sqrt (Real.log (admissibleWeight n))`. -/
theorem almost_sure_compact_sup_le {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K)
    (B : ∀ n : ℕ, Fin (dimCuspForm (admissibleWeight n)) →
      CuspForm 𝒮ℒ (admissibleWeight n : ℤ))
    (hB : ∀ n : ℕ, IsPeterssonONB (B n)) :
    ∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ,
      supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
        C * Real.sqrt (Real.log (admissibleWeight n)) := by
  obtain ⟨C₀, hC₀, hev⟩ := almost_sure_compact_sup_eventually_le hK hK_fd hvol B hB
  refine ae_forall_le_of_eventually_le
    (fun n ω ↦ supNormOn K (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)))
    (fun n ↦ Real.sqrt (Real.log (admissibleWeight n)))
    (fun n ↦ Real.sqrt_pos.mpr (log_admissibleWeight_pos n)) ?_
  filter_upwards [hev] with ω hω
  exact ⟨C₀, hC₀, hω⟩

/-- Almost sure global supremum bound (Section 2.2.1): there exists an absolute constant `C > 0`
such that for any family of Petersson-orthonormal bases `B n` indexed over all admissible weights
`admissibleWeight n`, almost surely under `admissibleWeightProb` for all sufficiently large `n`,
`supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
  C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (admissibleWeight n))`. -/
theorem almost_sure_global_sup_eventually_le
    (B : ∀ n : ℕ, Fin (dimCuspForm (admissibleWeight n)) →
      CuspForm 𝒮ℒ (admissibleWeight n : ℤ))
    (hB : ∀ n : ℕ, IsPeterssonONB (B n)) :
    ∃ C > 0, ∀ᵐ ω ∂admissibleWeightProb, ∀ᶠ n in atTop,
      supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
        C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n)) := by
  obtain ⟨c₁, c, hc₁_pos, hc_pos, hdec⟩ := cor_exp_decay_prob_glob
  let A : ℝ := Real.sqrt (2 / c)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  refine ⟨c₁ + A, by positivity, ?_⟩
  have htail_le (n : ℕ) :
      admissibleWeightProb.real
          {ω | (c₁ + A) * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
              Real.sqrt (Real.log (admissibleWeight n)) <
            supNormOn ModularGroup.fd
              (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n))} ≤
        2 / (admissibleWeight n : ℝ) ^ 2 := by
    have hk_pos : (0 : ℝ) < admissibleWeight n := by
      exact_mod_cast (by have := (admissibleWeight_spec n).2.1; omega : 0 < admissibleWeight n)
    have hlog_pos := log_admissibleWeight_pos n
    let r : ℝ :=
      A * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (admissibleWeight n))
    have hr_pos : 0 < r := by positivity
    have hr_eq : (c₁ + A) * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n)) =
        c₁ * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n)) + r := by
      dsimp only [r]; ring
    let E₀ : Set (SphereSample (dimCuspForm (admissibleWeight n))) :=
      {u | c₁ * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n)) + r <
        supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) u)}
    have hE_eq : {ω : AdmissibleSphereProd |
        (c₁ + A) * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
            Real.sqrt (Real.log (admissibleWeight n)) <
          supNormOn ModularGroup.fd
            (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n))} =
        (fun ω : AdmissibleSphereProd ↦ ω n) ⁻¹' E₀ := by
      ext ω
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hr_eq]
    have hE_meas : MeasurableSet E₀ := measurableSet_lt measurable_const
      (measurable_supNormOn_normalizedRandomCuspForm (admissibleWeight n) (B n) ModularGroup.fd)
    have hlaw := hasLaw_eval_admissibleWeightProb n
    have hprob_eq : admissibleWeightProb.real ((fun ω : AdmissibleSphereProd ↦ ω n) ⁻¹' E₀) =
        (sphereProb (dimCuspForm (admissibleWeight n))).real E₀ := by
      rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply n) hE_meas,
        hlaw.map_eq]
    rw [hE_eq, hprob_eq]
    obtain ⟨he, h12, h14⟩ := admissibleWeight_spec n
    have hbd := hdec he h12 h14 (hB n) hr_pos
    have hexp_eq : -c * r ^ 2 / (admissibleWeight n : ℝ) ^ (1 / 2 : ℝ) =
        -2 * Real.log (admissibleWeight n : ℝ) := by
      have hsq_rpow : ((admissibleWeight n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
          (admissibleWeight n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]; norm_num
      have hr_pos_half : 0 < (admissibleWeight n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos hk_pos _
      dsimp only [r, A]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsq_rpow, Real.sq_sqrt hlog_pos.le]
      field_simp [hc_pos.ne', hr_pos_half.ne']
    rw [hexp_eq] at hbd
    exact hbd.trans (two_exp_neg_two_log_le_two_div_sq h12)
  exact ae_eventually_le_of_summable_tail
    (fun n ω ↦ supNormOn ModularGroup.fd
      (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)))
    (fun n ↦ (c₁ + A) * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
      Real.sqrt (Real.log (admissibleWeight n)))
    (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) htail_le
      summable_two_div_admissibleWeight_sq)

/-- Almost sure global supremum bound for all admissible weights: almost surely under
`admissibleWeightProb`, there exists `C > 0` (random) such that for every `n : ℕ`,
`supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
  C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (admissibleWeight n))`. -/
theorem almost_sure_global_sup_le
    (B : ∀ n : ℕ, Fin (dimCuspForm (admissibleWeight n)) →
      CuspForm 𝒮ℒ (admissibleWeight n : ℤ))
    (hB : ∀ n : ℕ, IsPeterssonONB (B n)) :
    ∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ,
      supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
        C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n)) := by
  obtain ⟨C₀, hC₀, hev⟩ := almost_sure_global_sup_eventually_le B hB
  have hbd : ∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ,
      supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
        C * ((admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n))) := by
    refine ae_forall_le_of_eventually_le
      (fun n ω ↦ supNormOn ModularGroup.fd
        (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)))
      (fun n ↦ (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
        Real.sqrt (Real.log (admissibleWeight n)))
      (fun n ↦ mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by
          have := (admissibleWeight_spec n).2.1; omega : 0 < admissibleWeight n)) _)
        (Real.sqrt_pos.mpr (log_admissibleWeight_pos n))) ?_
    filter_upwards [hev] with ω hω
    refine ⟨C₀, hC₀, ?_⟩
    filter_upwards [hω] with n hn
    simpa only [mul_assoc] using hn
  filter_upwards [hbd] with ω ⟨C, hC, hω⟩
  exact ⟨C, hC, fun n ↦ by simpa only [mul_assoc] using hω n⟩

/-- Almost sure bound over all of `ℍ` (via `SL(2, ℤ)`-invariance `supNormOn_fd_eq_univ`):
almost surely under `admissibleWeightProb`, there exists `C > 0` such that for all `n : ℕ`,
`supNormOn Set.univ (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
  C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (admissibleWeight n))`. -/
theorem almost_sure_univ_sup_le
    (B : ∀ n : ℕ, Fin (dimCuspForm (admissibleWeight n)) →
      CuspForm 𝒮ℒ (admissibleWeight n : ℤ))
    (hB : ∀ n : ℕ, IsPeterssonONB (B n)) :
    ∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ,
      supNormOn Set.univ (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) ≤
        C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (admissibleWeight n)) := by
  filter_upwards [almost_sure_global_sup_le B hB] with ω ⟨C, hC, hω⟩
  refine ⟨C, hC, fun n ↦ ?_⟩
  have heq : supNormOn Set.univ (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) =
      supNormOn ModularGroup.fd (normalizedRandomCuspForm (admissibleWeight n) (B n) (ω n)) := by
    rw [normalizedRandomCuspForm_def, ← supNormOn_fd_eq_univ]
  exact heq ▸ hω n

end AlmostSureBounds

/-! ### 3. Concrete Intended-Domain Joint Non-Vacuity Witnesses (`K = fdTrunc 2`, `k = 12, 24`) -/

section NonVacuityWitnesses

/-- The space of level-one cusp forms of weight `12` has complex dimension `1` (spanned by
Ramanujan's discriminant function `Δ`). -/
@[simp] theorem dimCuspForm_12 : dimCuspForm 12 = 1 := by
  rw [dimCuspForm_eq ⟨6, rfl⟩]; decide

/-- Joint non-vacuity witness for the compact, global, and almost sure theorems on the
non-degenerate canonical subdomain `K = fdTrunc 2`, weights `k = 12` (`dimCuspForm 12 = 1`) and
`k = 24` (`dimCuspForm 24 = 2`), and the canonical Petersson-orthonormal bases `peterssonBasis k`:
all theorem hypotheses hold jointly and produce concrete quantitative bounds (`r = 1`) together
with strict exponential tail decay on `admissibleWeightProb`. -/
theorem witness_joint_compact_global_almost_sure :
    IsCompact (fdTrunc 2) ∧ fdTrunc 2 ⊆ ModularGroup.fd ∧
      0 < (volume : Measure ℍ) (fdTrunc 2) ∧
      dimCuspForm 12 = 1 ∧ dimCuspForm 24 = 2 ∧
      IsPeterssonONB (peterssonBasis 12) ∧ IsPeterssonONB (peterssonBasis 24) ∧
      (∃ c₀ c₁ C_K c : ℝ, 0 < c₀ ∧ c₀ < c₁ ∧ 0 < C_K ∧ 0 < c ∧
        (c₀ * Real.sqrt (Real.log 12) ≤
            ∫ u, supNormOn (fdTrunc 2) (normalizedRandomCuspForm 12 (peterssonBasis 12) u)
              ∂sphereProb (dimCuspForm 12) ∧
          ∫ u, supNormOn (fdTrunc 2) (normalizedRandomCuspForm 12 (peterssonBasis 12) u)
              ∂sphereProb (dimCuspForm 12) ≤
            c₁ * Real.sqrt (Real.log 12)) ∧
        (c₀ * Real.sqrt (Real.log 24) ≤
            ∫ u, supNormOn (fdTrunc 2) (normalizedRandomCuspForm 24 (peterssonBasis 24) u)
              ∂sphereProb (dimCuspForm 24) ∧
          ∫ u, supNormOn (fdTrunc 2) (normalizedRandomCuspForm 24 (peterssonBasis 24) u)
              ∂sphereProb (dimCuspForm 24) ≤
            c₁ * Real.sqrt (Real.log 24))) ∧
      (∃ c₁ c : ℝ, 0 < c₁ ∧ 0 < c ∧
        (sphereProb (dimCuspForm 24)).real
            {u | c₁ * Real.sqrt (Real.log 24) + 1 <
              supNormOn (fdTrunc 2) (normalizedRandomCuspForm 24 (peterssonBasis 24) u)} ≤
          2 * Real.exp (-c)) ∧
      (∃ c₀ c₁ C c : ℝ, 0 < c₀ ∧ c₀ < c₁ ∧ 0 < C ∧ 0 < c ∧
        (c₀ * (24 : ℝ) ^ (1 / 4 : ℝ) ≤
            ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm 24 (peterssonBasis 24) u)
              ∂sphereProb (dimCuspForm 24) ∧
          ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm 24 (peterssonBasis 24) u)
              ∂sphereProb (dimCuspForm 24) ≤
            c₁ * (24 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log 24))) ∧
      (∃ c₁ c : ℝ, 0 < c₁ ∧ 0 < c ∧
        (sphereProb (dimCuspForm 24)).real
            {u | c₁ * (24 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log 24) + 1 <
              supNormOn ModularGroup.fd (normalizedRandomCuspForm 24 (peterssonBasis 24) u)} ≤
          2 * Real.exp (-c / (24 : ℝ) ^ (1 / 2 : ℝ))) ∧
      (iIndepFun (fun n (ω : AdmissibleSphereProd) ↦
          normalizedRandomCuspForm (admissibleWeight n)
            (peterssonBasis (admissibleWeight n)) (ω n)) admissibleWeightProb ∧
        (∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ,
          supNormOn (fdTrunc 2)
              (normalizedRandomCuspForm (admissibleWeight n)
                (peterssonBasis (admissibleWeight n)) (ω n)) ≤
            C * Real.sqrt (Real.log (admissibleWeight n))) ∧
        (∀ᵐ ω ∂admissibleWeightProb, ∃ C > 0, ∀ n : ℕ,
          supNormOn ModularGroup.fd
              (normalizedRandomCuspForm (admissibleWeight n)
                (peterssonBasis (admissibleWeight n)) (ω n)) ≤
            C * (admissibleWeight n : ℝ) ^ (1 / 4 : ℝ) *
              Real.sqrt (Real.log (admissibleWeight n)))) := by
  have hK : IsCompact (fdTrunc 2) := isCompact_fdTrunc 2
  have hK_fd : fdTrunc 2 ⊆ ModularGroup.fd := fdTrunc_subset_fd 2
  have hvol : 0 < (volume : Measure ℍ) (fdTrunc 2) := volume_fdTrunc_pos le_rfl
  have hB12 : IsPeterssonONB (peterssonBasis 12) := peterssonBasis_isPeterssonONB 12
  have hB24 : IsPeterssonONB (peterssonBasis 24) := peterssonBasis_isPeterssonONB 24
  have hB : ∀ n : ℕ, IsPeterssonONB (peterssonBasis (admissibleWeight n)) :=
    fun n ↦ peterssonBasis_isPeterssonONB (admissibleWeight n)
  obtain ⟨c₀, c₁, C_K, c, hc₀, hc₀₁, hCK, hc, hcompact⟩ := thm_mean_mag_exp_conc hK hK_fd hvol
  obtain ⟨dc₀, dc₁, dc, hdc₀, hdc₀₁, hdc, hdec⟩ := cor_exp_decay_prob hK hK_fd hvol
  obtain ⟨gc₀, gc₁, gC, gc, hgc₀, hgc₀₁, hgC, hgc, hglob⟩ := thm_sup_bnd_glob
  obtain ⟨gdc₁, gdc, hgdc₁, hgdc, hgdec⟩ := cor_exp_decay_prob_glob
  have h12 := (hcompact (k := 12) ⟨6, rfl⟩ (by norm_num) (by norm_num) hB12).1
  have h24 := (hcompact (k := 24) ⟨12, rfl⟩ (by norm_num) (by norm_num) hB24).1
  have hdec24 := (hdec (k := 24) ⟨12, rfl⟩ (by norm_num) (by norm_num) hB24 (r := 1)
    one_pos).1
  have hg24 := (hglob (k := 24) ⟨12, rfl⟩ (by norm_num) (by norm_num) hB24).1
  have hgdec24 := hgdec (k := 24) ⟨12, rfl⟩ (by norm_num) (by norm_num) hB24 (r := 1) one_pos
  simp only [Nat.cast_ofNat, one_pow, mul_one] at h12 h24 hdec24 hg24 hgdec24
  exact ⟨hK, hK_fd, hvol, dimCuspForm_12, dimCuspForm_24, hB12, hB24,
    ⟨c₀, c₁, C_K, c, hc₀, hc₀₁, hCK, hc, h12, h24⟩,
    ⟨dc₁, dc, hdc₀.trans hdc₀₁, hdc, hdec24⟩,
    ⟨gc₀, gc₁, gC, gc, hgc₀, hgc₀₁, hgC, hgc, hg24⟩,
    ⟨gdc₁, gdc, hgdc₁, hgdc, hgdec24⟩,
    iIndepFun_normalizedRandomCuspForm_admissibleWeightProb
      (fun n ↦ peterssonBasis (admissibleWeight n)),
    almost_sure_compact_sup_le hK hK_fd hvol _ hB,
    almost_sure_global_sup_le _ hB⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_16813
