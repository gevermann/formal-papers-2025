module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Hicham Zoubeir,
   "Almost sure linear independence of absolutely continuous Hilbert space-valued random vectors
   with respect to a special class of Hilbert space probability measures", arXiv:2502.18908
   (dated 2025-10-05), https://arxiv.org/abs/2502.18908.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2502_18908.AffineNegligibility
public import Papers.arxiv_2502_18908.GramDeterminant
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Almost Sure Linear Independence of Hilbert Space-Valued Random Vectors

Formalizes Theorem 1.2, Section 2, and Remark 2.1 of El Idrissi and Zoubeir (`arXiv:2502.18908`):

1. **Equation (1) (`measure_pi_det_gram_eq_zero`)**: if `Q` is a `σ`-finite measure on a
   second-countable real inner product space `H` assigning measure zero to every
   finite-dimensional vector subspace of `H`, then by induction on `k` and the successive Gram
   determinant formula (`det_gram_eq_mul_infDist_sq`),
   $$Q^{\otimes (k+1)}\bigl(\{(v_0,\dots,v_k) \in H^{k+1} :
     \det \mathrm{Gram}(v_0,\dots,v_k) = 0\}\bigr) = 0.$$
2. **Equation (2) (`integral_comp_prefix_eq_integral_rnDeriv`)**: expectation identity
   $$\mathbb{E}[g(e_0,\dots,e_k)] = \int_{H^{k+1}} g(v)\, p^{(k)}(v)\, dQ^{\otimes (k+1)}(v)$$
   via the Radon–Nikodym derivative `p^{(k)} = ((e_0, ..., e_k)_* P).rnDeriv Q^{\otimes (k+1)}`.
3. **Markov bound & Laplace concentration (`prob_det_gram_gt_ge_one_sub_exp`,
   `tendsto_integral_exp_neg_mul_det_gram`, `prob_det_gram_pos_eq_one`)**: using Markov's
   inequality and Dominated Convergence as `t → +∞` on `E[exp(-t det G_k)]`, proves
   `P(det G_k > 0) = 1` for every `k : ℕ`.
4. **Main Theorem 1.2 (`almost_sure_linearIndependent`, `prob_linearIndependent_eq_one`)**:
   if `H` is an infinite-dimensional separable real Hilbert space, `Q` is a Borel probability
   measure on `H` vanishing on every finite-dimensional vector subspace, and `(e_0, ..., e_k)_* P`
   is absolutely continuous with respect to `Q^{\otimes (k+1)}` for all `k : ℕ`, then `(e_n)` is
   linearly independent `P`-almost surely.
5. **Remark 2.1 (`prefix_map_absolutelyContinuous_pi_of_iIndepFun`,
   `rnDeriv_prefix_map_pi_ae_eq_prod`)**: when `(e_n)` is mutually independent and each
   `(e_n)_* P ≪ Q`, every finite prefix `(e_0, ..., e_k)_* P` is absolutely continuous with
   respect to `Q^{\otimes (k+1)}` with Radon–Nikodym derivative equal `Q^{\otimes (k+1)}`-a.e. to
   the product `∏ i, ((e_i)_* P).rnDeriv Q (v i)`.
6. **Non-vacuity (`mainTheorem_joint_satisfiability`)**: constructs a concrete probability space
   and infinite-dimensional separable real Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2` jointly
   satisfying all hypotheses of Theorem 1.2.

## Main declarations

- `Papers.arxiv_2502_18908.measure_pi_det_gram_eq_zero`: Equation (1) of Section 2.
- `Papers.arxiv_2502_18908.integral_comp_prefix_eq_integral_rnDeriv`: Equation (2) of Section 2.
- `Papers.arxiv_2502_18908.prob_det_gram_gt_ge_one_sub_exp`: Markov lower bound for
  `P {ω | ε < det G_k}`.
- `Papers.arxiv_2502_18908.tendsto_integral_exp_neg_mul_det_gram`: Laplace limit
  `E[exp(-t det G_k)] → 0` as `t → +∞`.
- `Papers.arxiv_2502_18908.prob_det_gram_pos_eq_one`: `P {ω | 0 < det G_k} = 1`.
- `Papers.arxiv_2502_18908.almost_sure_linearIndependent`: Main Theorem 1.2.
- `Papers.arxiv_2502_18908.prob_linearIndependent_eq_one`: probability-`1` form of Theorem 1.2.
- `Papers.arxiv_2502_18908.prefix_map_absolutelyContinuous_pi_of_iIndepFun`: Remark 2.1(a).
- `Papers.arxiv_2502_18908.rnDeriv_prefix_map_pi_ae_eq_prod`: Remark 2.1(b).
- `Papers.arxiv_2502_18908.mainTheorem_joint_satisfiability`: joint satisfiability witness on
  `lp (fun _ : ℕ ↦ ℝ) 2`.
-/

namespace Papers.arxiv_2502_18908

open scoped ENNReal

public section

section GramVanishingNull

open MeasureTheory Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Continuity implies Borel measurability of `v ↦ (gram ℝ v).det` with respect to the product
`σ`-algebra on `n → H`. -/
theorem measurable_det_gram {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable fun v : n → H ↦ (gram ℝ v).det :=
  continuous_det_gram.measurable

/-- The zero locus `{v : n → H | (gram ℝ v).det = 0}` is measurable in `n → H`. -/
theorem measurableSet_det_gram_eq_zero {n : Type*} [Fintype n] [DecidableEq n] :
    MeasurableSet {v : n → H | (gram ℝ v).det = 0} :=
  measurable_det_gram (measurableSet_singleton 0)

/-- **Equation (1)** of `arXiv:2502.18908`:
if `Q` is a `σ`-finite Borel measure on `H` assigning measure zero to every finite-dimensional
vector subspace of `H`, then for every `k : ℕ`,
`Q^{\otimes (k+1)}({v : Fin (k + 1) → H | (gram ℝ v).det = 0}) = 0`. -/
theorem measure_pi_det_gram_eq_zero (Q : Measure H) [SigmaFinite Q]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0) :
    ∀ k : ℕ,
      Measure.pi (fun _ : Fin (k + 1) ↦ Q) {v : Fin (k + 1) → H | (gram ℝ v).det = 0} = 0
  | 0 => by
    rw [measure_pi_fin_one_eq_map]
    have hmeas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_apply hmeas measurableSet_det_gram_eq_zero]
    have hpre : ((fun (x : H) (_ : Fin 1) ↦ x) ⁻¹'
        {v : Fin 1 → H | (gram ℝ v).det = 0}) = ((⊥ : Submodule ℝ H) : Set H) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, det_gram_fin_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
        Submodule.bot_coe, Set.mem_singleton_iff]
    rw [hpre]
    exact hQ ⊥ inferInstance
  | k + 1 => by
    let Z : Set (Fin (k + 2) → H) := {v : Fin (k + 2) → H | (gram ℝ v).det = 0}
    let Z₁ : Set (Fin (k + 2) → H) := {v : Fin (k + 2) → H | (gram ℝ (Fin.init v)).det = 0}
    let Z₂ : Set (Fin (k + 2) → H) := Z \ Z₁
    have hZ₁_meas : MeasurableSet Z₁ :=
      (measurable_det_gram.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc))
        (measurableSet_singleton 0)
    have hZ₂_meas : MeasurableSet Z₂ := measurableSet_det_gram_eq_zero.diff hZ₁_meas
    have hsub : Z ⊆ Z₁ ∪ Z₂ := fun v hv ↦ by
      by_cases hv₁ : v ∈ Z₁
      · exact Or.inl hv₁
      · exact Or.inr ⟨hv, hv₁⟩
    have hμZ₁ : Measure.pi (fun _ : Fin (k + 2) ↦ Q) Z₁ = 0 := by
      rw [measure_pi_finSucc_apply Q hZ₁_meas]
      have hslice : ∀ y : H,
          Measure.pi (fun _ : Fin (k + 1) ↦ Q) {x : Fin (k + 1) → H | Fin.snoc x y ∈ Z₁} = 0 := by
        intro y
        have heq : {x : Fin (k + 1) → H | Fin.snoc x y ∈ Z₁} =
            {x : Fin (k + 1) → H | (gram ℝ x).det = 0} := by
          ext x
          simp [Z₁, Fin.init_snoc]
        rw [heq]
        exact measure_pi_det_gram_eq_zero Q hQ k
      rw [lintegral_congr fun y ↦ hslice y]
      exact lintegral_zero
    have hμZ₂ : Measure.pi (fun _ : Fin (k + 2) ↦ Q) Z₂ = 0 := by
      rw [measure_pi_finSucc_eq_map_snoc Q (k + 1),
        Measure.map_apply measurable_snocProd hZ₂_meas,
        Measure.prod_apply (measurable_snocProd hZ₂_meas)]
      have hfiber : ∀ x : Fin (k + 1) → H,
          Q (Prod.mk x ⁻¹' (snocProd ⁻¹' Z₂)) = 0 := by
        intro x
        have hsub_span : Prod.mk x ⁻¹' (snocProd ⁻¹' Z₂) ⊆
            (Submodule.span ℝ (Set.range x) : Set H) := by
          intro y hy
          rcases hy with ⟨hdet0, hdet_ne⟩
          have hor := (det_gram_eq_zero_iff_exists_infDist_zero (Fin.snoc x y)).mp hdet0
          simp only [Fin.init_snoc, Fin.snoc_last] at hor
          have hnot_x : ¬ (gram ℝ x).det = 0 := by
            intro hx0
            apply hdet_ne
            simpa [Z₁, Fin.init_snoc] using hx0
          rcases hor with hleft | hright
          · exact absurd hleft hnot_x
          · exact (infDist_span_eq_zero_iff_mem x y).mp hright
        have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range x)) :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
        exact measure_mono_null hsub_span (hQ (Submodule.span ℝ (Set.range x)) hfin)
      rw [lintegral_congr fun x ↦ hfiber x]
      exact lintegral_zero
    exact le_antisymm
      ((measure_mono hsub).trans ((measure_union_le Z₁ Z₂).trans (by simp [hμZ₁, hμZ₂])))
      bot_le

end GramVanishingNull

section MainTheorem

open MeasureTheory Matrix

/-- Finite prefix tuple `(e_0 ω, ..., e_k ω) : Fin (k + 1) → H` of a sequence `e : ℕ → Ω → H`. -/
@[expose] def prefixVec {Ω H : Type*} (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) : Fin (k + 1) → H :=
  fun i ↦ e i.val ω

@[simp]
theorem prefixVec_apply {Ω H : Type*} (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) (i : Fin (k + 1)) :
    prefixVec e k ω i = e i.val ω := rfl

@[fun_prop]
theorem measurable_prefixVec {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ) :
    Measurable (prefixVec e k) :=
  measurable_pi_iff.mpr fun i ↦ he i.val

/-- **Equation (2)** of `arXiv:2502.18908`:
for any measurable test function `g : (Fin (k + 1) → H) → ℝ`,
`∫ ω, g (prefixVec e k ω) ∂P` equals
`∫ v, g v * ((P.map (prefixVec e k)).rnDeriv Q^{\otimes (k+1)} v).toReal ∂Q^{\otimes (k+1)}`. -/
theorem integral_comp_prefix_eq_integral_rnDeriv
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q))
    {g : (Fin (k + 1) → H) → ℝ} (hg_meas : Measurable g) :
    ∫ ω, g (prefixVec e k ω) ∂P =
      ∫ v, g v *
        ((P.map (prefixVec e k)).rnDeriv (Measure.pi (fun _ : Fin (k + 1) ↦ Q)) v).toReal
        ∂(Measure.pi (fun _ : Fin (k + 1) ↦ Q)) := by
  have hmap : ∫ ω, g (prefixVec e k ω) ∂P = ∫ v, g v ∂(P.map (prefixVec e k)) :=
    (integral_map (measurable_prefixVec he k).aemeasurable hg_meas.aestronglyMeasurable).symm
  rw [hmap, ← integral_toReal_rnDeriv_mul hac]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  ring

private theorem integrable_exp_neg_mul_det_gram
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-t * (gram ℝ (prefixVec e k ω)).det)) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
  · exact (Real.measurable_exp.comp
      (measurable_const.mul (measurable_det_gram.comp (measurable_prefixVec he k))))
      |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg ht (det_gram_nonneg (prefixVec e k ω))
    linarith

/-- **Markov lower bound** in Section 2 of `arXiv:2502.18908`:
for all `ε > 0` and `t > 0`,
`P(det G_k > ε) ≥ 1 - E[exp(-t det G_k)] * exp(t * ε)`. -/
theorem prob_det_gram_gt_ge_one_sub_exp
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    {ε t : ℝ} (ht : 0 < t) :
    1 - (∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P) * Real.exp (t * ε) ≤
      (P {ω : Ω | ε < (gram ℝ (prefixVec e k ω)).det}).toReal := by
  let S : Set Ω := {ω : Ω | (gram ℝ (prefixVec e k ω)).det ≤ ε}
  have hS_meas : MeasurableSet S :=
    (measurable_det_gram.comp (measurable_prefixVec he k)) measurableSet_Iic
  have hcompl : Sᶜ = {ω : Ω | ε < (gram ℝ (prefixVec e k ω)).det} := by
    ext ω
    simp [S]
  have hS_le : (P S).toReal ≤
      (∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P) * Real.exp (t * ε) := by
    have hint_ind : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = (P S).toReal := by
      simp [integral_indicator hS_meas, Measure.real_def]
    rw [← hint_ind, mul_comm, ← integral_const_mul]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hS_meas)
      ((integrable_exp_neg_mul_det_gram he k (le_of_lt ht)).const_mul _) fun ω ↦ ?_
    by_cases hω : ω ∈ S
    · have hle : (gram ℝ (prefixVec e k ω)).det ≤ ε := hω
      simp only [Set.indicator_of_mem hω]
      have h1 : Real.exp (t * ε + -t * (gram ℝ (prefixVec e k ω)).det) ≥ 1 := by
        rw [ge_iff_le, Real.one_le_exp_iff]
        have hmul : t * (gram ℝ (prefixVec e k ω)).det ≤ t * ε :=
          mul_le_mul_of_nonneg_left hle (le_of_lt ht)
        linarith
      rw [← Real.exp_add]
      exact h1
    · simp only [Set.indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [← hcompl, prob_compl_eq_one_sub hS_meas,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]
  linarith

/-- **Laplace-transform limit** in Section 2 of `arXiv:2502.18908`:
`∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P → 0` as `t → +∞`, proved via Equation (2)
and Dominated Convergence. -/
theorem tendsto_integral_exp_neg_mul_det_gram
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {Q : Measure H} [IsProbabilityMeasure Q]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P)
      Filter.atTop (nhds 0) := by
  let ν : Measure (Fin (k + 1) → H) := Measure.pi (fun _ : Fin (k + 1) ↦ Q)
  let p : (Fin (k + 1) → H) → ℝ := fun v ↦
    ((P.map (prefixVec e k)).rnDeriv ν v).toReal
  have heq : ∀ t : ℝ,
      (∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P) =
        ∫ v, Real.exp (-t * (gram ℝ v).det) * p v ∂ν := by
    intro t
    have hg : Measurable fun v : Fin (k + 1) → H ↦ Real.exp (-t * (gram ℝ v).det) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_det_gram)
    exact integral_comp_prefix_eq_integral_rnDeriv he k hac hg
  simp_rw [heq]
  have hp_int : Integrable p ν :=
    integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv (P.map (prefixVec e k)) ν).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top (P.map (prefixVec e k)) ν).ne
  have hae_det_pos : ∀ᵐ v ∂ν, 0 < (gram ℝ v).det := by
    have hnull : ν {v : Fin (k + 1) → H | (gram ℝ v).det = 0} = 0 :=
      measure_pi_det_gram_eq_zero Q hQ k
    filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv
    exact lt_of_le_of_ne (det_gram_nonneg v) (Ne.symm hv)
  have h_lim : ∀ᵐ v ∂ν,
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * (gram ℝ v).det) * p v)
        Filter.atTop (nhds 0) := by
    filter_upwards [hae_det_pos] with v hv
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -t * (gram ℝ v).det)
        Filter.atTop Filter.atBot := by
      have hneg : Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot
      exact Filter.Tendsto.atBot_mul_const hv hneg
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * (gram ℝ v).det))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.mul_const (p v)
  have h_meas : ∀ᶠ t : ℝ in Filter.atTop,
      AEStronglyMeasurable (fun v ↦ Real.exp (-t * (gram ℝ v).det) * p v) ν := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hg : Measurable fun v : Fin (k + 1) → H ↦ Real.exp (-t * (gram ℝ v).det) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_det_gram)
    exact (hg.aestronglyMeasurable).mul hp_int.aestronglyMeasurable
  have h_bound : ∀ᶠ t : ℝ in Filter.atTop, ∀ᵐ v ∂ν,
      ‖Real.exp (-t * (gram ℝ v).det) * p v‖ ≤ p v := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have hexp_le : Real.exp (-t * (gram ℝ v).det) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hprod : 0 ≤ t * (gram ℝ v).det := mul_nonneg ht (det_gram_nonneg v)
      linarith
    have hp_nonneg : 0 ≤ p v := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hp_nonneg]
    exact mul_le_of_le_one_left hp_nonneg hexp_le
  simpa using tendsto_integral_filter_of_dominated_convergence p h_meas h_bound hp_int h_lim

/-- For each `k : ℕ`, the Gram determinant of `(e_0, ..., e_k)` is strictly positive `P`-almost
surely: `P {ω | 0 < (gram ℝ (prefixVec e k ω)).det} = 1`. -/
theorem prob_det_gram_pos_eq_one
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {Q : Measure H} [IsProbabilityMeasure Q]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    P {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} = 1 := by
  let Z : Set Ω := {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0}
  have hZ_meas : MeasurableSet Z :=
    (measurable_det_gram.comp (measurable_prefixVec he k)) (measurableSet_singleton 0)
  have hZ_null : P Z = 0 := by
    have hlim := tendsto_integral_exp_neg_mul_det_gram hQ he k hac
    have hle_ev : ∀ᶠ t : ℝ in Filter.atTop, (P Z).toReal ≤
        ∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hint_ind : ∫ ω, Z.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = (P Z).toReal := by
        simp [integral_indicator hZ_meas, Measure.real_def]
      rw [← hint_ind]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hZ_meas)
        (integrable_exp_neg_mul_det_gram he k ht) fun ω ↦ ?_
      by_cases hω : ω ∈ Z
      · have hdet : (gram ℝ (prefixVec e k ω)).det = 0 := hω
        simp [Z, hω, hdet]
      · simp [Z, hω, Real.exp_nonneg]
    have htoReal_le : (P Z).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle_ev
    have htoReal_eq : (P Z).toReal = 0 := le_antisymm htoReal_le ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (P Z)).mp htoReal_eq |>.resolve_right (measure_ne_top P Z)
  have hcompl : Zᶜ = {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} := by
    ext ω
    simp only [Z, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun hne ↦ lt_of_le_of_ne (det_gram_nonneg (prefixVec e k ω)) (Ne.symm hne),
      fun hpos ↦ ne_of_gt hpos⟩
  rw [← hcompl, prob_compl_eq_one_sub hZ_meas, hZ_null, tsub_zero]

/-- **Main Theorem 1.2** of `arXiv:2502.18908`:
let `(Ω, ℱ, P)` be a probability space, `H` an infinite-dimensional separable real inner product
space (in particular, a separable real Hilbert space), `Q` a Borel probability measure on `H`
assigning measure zero to every finite-dimensional vector subspace of `H`, and `(e_n)_{n ∈ ℕ}` a
sequence of `H`-valued random variables on `Ω` such that `(e_0, ..., e_k)_* P` is absolutely
continuous with respect to `Q^{\otimes (k+1)}` for every `k : ℕ`. Then `(e_n)_{n ∈ ℕ}` is
linearly independent `P`-almost surely.

Note on hypotheses: in `arXiv:2502.18908` (Theorem 1.2), the authors assume `H` is a complete
infinite-dimensional real Hilbert space (`hH : ¬ FiniteDimensional ℝ H`) and `Q` is complete
`σ`-finite; here completeness of `H` is not needed (since every finite-dimensional subspace of an
inner product space is automatically closed and admits orthogonal projections),
`IsProbabilityMeasure Q` already supplies `SigmaFinite Q`, `SecondCountableTopology H` identifies
the Borel `σ`-algebra of `H^{k+1}` with the product `σ`-algebra `MeasurableSpace.pi`, and `hH`
ensures that probability measures `Q` vanishing on all finite-dimensional subspaces exist (on a
finite-dimensional space `H`, `H` itself is finite-dimensional so `Q(H) = 0` would contradict
`Q(H) = 1`). -/
theorem almost_sure_linearIndependent
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (_hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H) [IsProbabilityMeasure Q]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hac : ∀ k : ℕ,
      P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) := by
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < (gram ℝ (prefixVec e k ω)).det := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hpos := prob_det_gram_pos_eq_one hQ he k (hac k)
    have hmeas : MeasurableSet {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} :=
      (measurable_det_gram.comp (measurable_prefixVec he k)) measurableSet_Ioi
    rw [ae_iff]
    have hcompl : {ω : Ω | ¬ 0 < (gram ℝ (prefixVec e k ω)).det} =
        {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det}ᶜ := rfl
    rw [hcompl, prob_compl_eq_zero_iff hmeas]
    exact hpos
  filter_upwards [hae_all] with ω hω
  rw [linearIndependent_iff']
  intro s g hg i hi
  let N : ℕ := s.sup id
  have hliN : LinearIndependent ℝ (prefixVec e N ω) :=
    (det_gram_pos_iff_linearIndependent (prefixVec e N ω)).mp (hω N)
  rw [Fintype.linearIndependent_iff] at hliN
  let g' : Fin (N + 1) → ℝ := fun j ↦ if j.val ∈ s then g j.val else 0
  have hsum_eq : ∑ j : Fin (N + 1), g' j • prefixVec e N ω j = ∑ n ∈ s, g n • e n ω := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.val ∈ s)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ∉ s),
        g' j • prefixVec e N ω j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hns : j.val ∉ s := (Finset.mem_filter.mp hj).2
      simp [g', hns]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (n : ℕ) (hn : n ∈ s) ↦
        (⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩ : Fin (N + 1)))
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun n hn ↦ by simp [g', hn, prefixVec])
  have hi_lt : i < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hgi0 : g' ⟨i, hi_lt⟩ = 0 := hliN g' (hsum_eq.trans hg) ⟨i, hi_lt⟩
  simpa [g', hi] using hgi0

/-- Probability-`1` formulation of **Main Theorem 1.2**:
`P {ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} = 1`. -/
theorem prob_linearIndependent_eq_one
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H) [IsProbabilityMeasure Q]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hac : ∀ k : ℕ,
      P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} = 1 := by
  have hset : {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} =
      ⋂ k : ℕ, {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, det_gram_pos_iff_linearIndependent]
    refine ⟨fun hli k ↦ hli.comp (fun i : Fin (k + 1) ↦ i.val) Fin.val_injective, fun hli ↦ ?_⟩
    rw [linearIndependent_iff']
    intro s g hg i hi
    let N : ℕ := s.sup id
    have hliN := hli N
    rw [Fintype.linearIndependent_iff] at hliN
    let g' : Fin (N + 1) → ℝ := fun j ↦ if j.val ∈ s then g j.val else 0
    have hsum_eq : ∑ j : Fin (N + 1), g' j • prefixVec e N ω j = ∑ n ∈ s, g n • e n ω := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.val ∈ s)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ∉ s),
          g' j • prefixVec e N ω j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hns : j.val ∉ s := (Finset.mem_filter.mp hj).2
        simp [g', hns]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun (n : ℕ) (hn : n ∈ s) ↦
          (⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩ : Fin (N + 1)))
        (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        (fun a₁ _ a₂ _ h ↦ Fin.mk.inj h)
        (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
        (fun n hn ↦ by simp [g', hn, prefixVec])
    have hi_lt : i < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hgi0 : g' ⟨i, hi_lt⟩ = 0 := hliN g' (hsum_eq.trans hg) ⟨i, hi_lt⟩
    simpa [g', hi] using hgi0
  have hmeas : MeasurableSet {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} := by
    rw [hset]
    exact MeasurableSet.iInter fun k ↦
      (measurable_det_gram.comp (measurable_prefixVec he k)) measurableSet_Ioi
  rw [← prob_compl_eq_zero_iff hmeas]
  exact ae_iff.mp (almost_sure_linearIndependent hH Q hQ he hac)

end MainTheorem

section Remark2_1

open MeasureTheory

/-- Helper for Remark 2.1: a finite product of `withDensity` measures on `Fin (k + 1) → H`
equals `withDensity` of the product measure with respect to the product of densities. -/
private theorem pi_withDensity_fin {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (f : ℕ → H → ℝ≥0∞) (hf_meas : ∀ n : ℕ, Measurable (f n))
    (hf_prob : ∀ n : ℕ, IsProbabilityMeasure (Q.withDensity (f n))) :
    ∀ k : ℕ,
      Measure.pi (fun i : Fin (k + 1) ↦ Q.withDensity (f i.val)) =
        (Measure.pi (fun _ : Fin (k + 1) ↦ Q)).withDensity
          (fun v : Fin (k + 1) → H ↦ ∏ i : Fin (k + 1), f i.val (v i))
  | 0 => by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hprod_meas : Measurable (fun v : Fin 1 → H ↦ ∏ i : Fin 1, f i.val (v i)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ ↦
        (hf_meas i.val).comp (measurable_pi_apply i)
    have hmap_meas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one,
      withDensity_apply _ (hs 0), measure_pi_fin_one_eq_map,
      setLIntegral_map (MeasurableSet.univ_pi hs) hprod_meas hmap_meas]
    have hpre : (fun (x : H) (_ : Fin 1) ↦ x) ⁻¹' (Set.univ.pi s) = s 0 := by
      ext x
      simp [Set.mem_pi, Fin.forall_fin_one]
    rw [hpre]
    simp
  | k + 1 => by
    have ih := pi_withDensity_fin Q f hf_meas hf_prob k
    have hprod_meas_succ :
        Measurable (fun v : Fin (k + 2) → H ↦ ∏ i : Fin (k + 2), f i.val (v i)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ ↦
        (hf_meas i.val).comp (measurable_pi_apply i)
    have hprod_meas :
        Measurable (fun x : Fin (k + 1) → H ↦ ∏ j : Fin (k + 1), f j.val (x j)) :=
      Finset.measurable_fun_prod Finset.univ fun j _ ↦
        (hf_meas j.val).comp (measurable_pi_apply j)
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpi_init :
        (∏ j : Fin (k + 1), (Q.withDensity (f j.castSucc.val)) (s j.castSucc)) =
          (Measure.pi (fun j : Fin (k + 1) ↦ Q.withDensity (f j.val)))
            (Set.univ.pi fun j : Fin (k + 1) ↦ s j.castSucc) :=
      (Measure.pi_pi (fun j : Fin (k + 1) ↦ Q.withDensity (f j.val)) _).symm
    rw [Fin.prod_univ_castSucc, hpi_init, ih,
      withDensity_apply _ (MeasurableSet.univ_pi hs),
      withDensity_apply (s := Set.univ.pi fun j : Fin (k + 1) ↦ s j.castSucc)
        _ (MeasurableSet.univ_pi fun j ↦ hs j.castSucc),
      withDensity_apply _ (hs (Fin.last (k + 1))),
      measure_pi_finSucc_eq_map_snoc Q (k + 1),
      setLIntegral_map (MeasurableSet.univ_pi hs) hprod_meas_succ measurable_snocProd]
    have hpre : snocProd ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (Fin.init s)) ×ˢ (s (Fin.last (k + 1))) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, snocProd_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, Fin.init_def]
      refine ⟨fun h ↦ ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using h j.castSucc,
          by simpa [Fin.snoc_last] using h (Fin.last (k + 1))⟩,
        fun ⟨hx, hy⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hy)
          (fun j ↦ by simpa [Fin.snoc_castSucc] using hx j) i⟩
    have hfun : (fun p : (Fin (k + 1) → H) × H ↦
          ∏ i : Fin (k + 2), f i.val (snocProd p i)) =
        fun p : (Fin (k + 1) → H) × H ↦
          (∏ j : Fin (k + 1), f j.val (p.1 j)) * f (k + 1) p.2 := by
      ext ⟨x, y⟩
      simp [snocProd_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hA_meas : MeasurableSet (Set.univ.pi (Fin.init s)) :=
      MeasurableSet.univ_pi fun j ↦ hs j.castSucc
    have hB_meas : MeasurableSet (s (Fin.last (k + 1))) := hs (Fin.last (k + 1))
    rw [hpre, hfun, ← lintegral_indicator (hA_meas.prod hB_meas)]
    have hind_eq :
        ((Set.univ.pi (Fin.init s)) ×ˢ (s (Fin.last (k + 1)))).indicator
          (fun p : (Fin (k + 1) → H) × H ↦
            (∏ j : Fin (k + 1), f j.val (p.1 j)) * f (k + 1) p.2) =
        fun p : (Fin (k + 1) → H) × H ↦
          ((Set.univ.pi (Fin.init s)).indicator
            (fun x : Fin (k + 1) → H ↦ ∏ j : Fin (k + 1), f j.val (x j)) p.1) *
          ((s (Fin.last (k + 1))).indicator (f (k + 1)) p.2) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ Set.univ.pi (Fin.init s) <;> by_cases hy : y ∈ s (Fin.last (k + 1)) <;>
        simp [hx, hy]
    rw [hind_eq,
      lintegral_prod_mul (hprod_meas.indicator hA_meas).aemeasurable
        ((hf_meas (k + 1)).indicator hB_meas).aemeasurable,
      lintegral_indicator hA_meas, lintegral_indicator hB_meas]
    rfl

private theorem prefix_map_eq_withDensity_prod
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hac : ∀ n : ℕ, P.map (e n) ≪ Q) (k : ℕ) :
    P.map (prefixVec e k) =
      (Measure.pi (fun _ : Fin (k + 1) ↦ Q)).withDensity
        (fun v : Fin (k + 1) → H ↦
          ∏ i : Fin (k + 1), ((P.map (e i.val)).rnDeriv Q) (v i)) := by
  have hindep_fin : ProbabilityTheory.iIndepFun (fun i : Fin (k + 1) ↦ e i.val) P :=
    hindep.precomp Fin.val_injective
  have hpi : P.map (prefixVec e k) = Measure.pi (fun i : Fin (k + 1) ↦ P.map (e i.val)) :=
    hindep_fin.map_fun_eq_pi_map fun i ↦ (he i.val).aemeasurable
  let f : ℕ → H → ℝ≥0∞ := fun n x ↦ (P.map (e n)).rnDeriv Q x
  have hwd : ∀ n : ℕ, Q.withDensity (f n) = P.map (e n) := fun n ↦
    Measure.withDensity_rnDeriv_eq (P.map (e n)) Q (hac n)
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (Q.withDensity (f n)) := fun n ↦
    ⟨by rw [hwd n, Measure.map_apply (he n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [hpi]
  have hcongr : (fun i : Fin (k + 1) ↦ P.map (e i.val)) =
      fun i : Fin (k + 1) ↦ Q.withDensity (f i.val) :=
    funext fun i ↦ (hwd i.val).symm
  rw [hcongr]
  exact pi_withDensity_fin Q f
    (fun n ↦ Measure.measurable_rnDeriv _ _) hprob k

/-- **Remark 2.1 (part 1)** of `arXiv:2502.18908`:
if `(e_n)_{n ∈ ℕ}` is a mutually independent sequence of `H`-valued random variables
(`iIndepFun e P`) and each marginal law `(e_n)_* P` is absolutely continuous with respect to `Q`,
then for every `k : ℕ`, the joint law `(e_0, ..., e_k)_* P` is absolutely continuous with respect
to `Q^{\otimes (k+1)}`. -/
theorem prefix_map_absolutelyContinuous_pi_of_iIndepFun
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hac : ∀ n : ℕ, P.map (e n) ≪ Q) (k : ℕ) :
    P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q) := by
  rw [prefix_map_eq_withDensity_prod he hindep hac k]
  exact withDensity_absolutelyContinuous _ _

/-- **Remark 2.1 (part 2)** of `arXiv:2502.18908`:
under mutual independence and marginal absolute continuity `(e_n)_* P ≪ Q`, the Radon–Nikodym
derivative of `(e_0, ..., e_u)_* P` with respect to `Q^{\otimes (u+1)}` equals
`Q^{\otimes (u+1)}`-almost everywhere the product of the marginal Radon–Nikodym derivatives
`∏ i, ((e_i)_* P).rnDeriv Q (v i)`. -/
theorem rnDeriv_prefix_map_pi_ae_eq_prod
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hac : ∀ n : ℕ, P.map (e n) ≪ Q) (u : ℕ) :
    (P.map (prefixVec e u)).rnDeriv (Measure.pi (fun _ : Fin (u + 1) ↦ Q)) =ᵐ[
      Measure.pi (fun _ : Fin (u + 1) ↦ Q)]
        fun v : Fin (u + 1) → H ↦ ∏ i : Fin (u + 1), ((P.map (e i.val)).rnDeriv Q) (v i) := by
  rw [prefix_map_eq_withDensity_prod he hindep hac u]
  refine Measure.rnDeriv_withDensity _ ?_
  exact Finset.measurable_fun_prod Finset.univ fun i _ ↦
    (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)

end Remark2_1

section JointSatisfiability

open MeasureTheory

private noncomputable def finRatToL2 (p : (k : ℕ) × (Fin k → ℚ)) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ j : Fin p.1, lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (p.2 j : ℝ)

private theorem separableSpace_l2 :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine TopologicalSpace.SeparableSpace.of_denseRange finRatToL2 ?_
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hsum : HasSum (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) x :=
    lp.hasSum_single ENNReal.ofNat_ne_top x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := Filter.Eventually.exists (hsum (ε / 2) (half_pos hε))
  let N : ℕ := s.sup id
  let K : ℕ := N + 1
  let δ : ℝ := (ε / 2) / ((K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  choose r hr using fun i : ℕ ↦ exists_rat_near (x i) hδ
  let q : Fin K → ℚ := fun j ↦ if j.val ∈ s then r j.val else 0
  let p : (k : ℕ) × (Fin k → ℚ) := ⟨K, q⟩
  have hsum_s :
      (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) =
        ∑ j : Fin K, lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val
          (if j.val ∈ s then x j.val else 0) := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin K ↦ j.val ∈ s)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val ∉ s),
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hns : j.val ∉ s := (Finset.mem_filter.mp hj).2
      simp [hns]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (n : ℕ) (hn : n ∈ s) ↦
        (⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩ : Fin K))
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun n hn ↦ by simp [hn])
  have hdiff_le :
      dist (finRatToL2 p) (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) < ε / 2 := by
    rw [hsum_s, finRatToL2, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin K, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (q j : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0))‖
        ≤ ∑ j : Fin K, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (q j : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin K, δ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsub_single :
              lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (q j : ℝ) -
                lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0) =
              lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val
                ((q j : ℝ) - (if j.val ∈ s then x j.val else 0)) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, ← lp.single_neg, ← lp.single_add]
          rw [hsub_single, lp.norm_single, Real.norm_eq_abs]
          · by_cases hj : j.val ∈ s
            · simp only [q, hj, ↓reduceIte]
              rw [abs_sub_comm]
              exact le_of_lt (hr j.val)
            · simp [q, hj, le_of_lt hδ]
          · norm_num
      _ = (K : ℝ) * δ := by simp
      _ < ε / 2 := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < (K : ℝ) + 1)]
          nlinarith
  refine ⟨p, ?_⟩
  calc dist x (finRatToL2 p)
      ≤ dist x (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) +
          dist (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) (finRatToL2 p) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm x _, dist_comm _ (finRatToL2 p)]
        exact add_lt_add hs hdiff_le
    _ = ε := add_halves ε

private theorem infinitePi_nat_map_prefixVec
    {H : Type*} [MeasurableSpace H] (Q : Measure H) [IsProbabilityMeasure Q] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ Q)).map (prefixVec (fun (n : ℕ) (ω : ℕ → H) ↦ ω n) k) =
      Measure.pi (fun _ : Fin (k + 1) ↦ Q) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_prefixVec (fun n ↦ measurable_pi_apply n) k)
    (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set H := fun n ↦ if h : n < k + 1 then s ⟨n, h⟩ else Set.univ
  have hpre : (prefixVec (fun (n : ℕ) (ω : ℕ → H) ↦ ω n) k) ⁻¹' (Set.univ.pi s) =
      (Finset.range (k + 1) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, prefixVec_apply, t]
    refine ⟨fun h n hn ↦ by simp [hn, h ⟨n, hn⟩], fun h j ↦ ?_⟩
    simpa [j.isLt] using h j.val j.isLt
  have ht_meas : ∀ n ∈ Finset.range (k + 1), MeasurableSet (t n) := by
    intro n hn
    have hn' : n < k + 1 := Finset.mem_range.mp hn
    dsimp [t]
    rw [dite_eq_left hn']
    exact hs ⟨n, hn'⟩
  rw [hpre, Measure.infinitePi_pi _ ht_meas]
  symm
  refine Finset.prod_bij (fun (j : Fin (k + 1)) _ ↦ j.val)
    (fun j _ ↦ Finset.mem_range.mpr j.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ ?_)
  simp [t, Nat.lt_succ_iff.mp j.isLt]

/-- **Joint satisfiability witness for Main Theorem 1.2**:
on the infinite-dimensional separable real Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2` equipped with
its Borel `σ`-algebra, the Borel probability measure `Q = l2MomentMeasure 0` vanishes on every
finite-dimensional vector subspace of `H`, and the i.i.d. coordinate process `e n ω = ω n` on
`(ℕ → H, Measure.infinitePi (fun _ : ℕ ↦ Q))` satisfies all hypotheses and conclusions of
`almost_sure_linearIndependent`. -/
theorem mainTheorem_joint_satisfiability :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (Q : Measure (lp (fun _ : ℕ ↦ ℝ) 2))
      (e : ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2),
      @IsProbabilityMeasure Ω mΩ P ∧
      IsProbabilityMeasure Q ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        FiniteDimensional ℝ W → Q (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 0) ∧
      (∀ n : ℕ, @Measurable Ω (lp (fun _ : ℕ ↦ ℝ) 2) mΩ (borel _) (e n)) ∧
      (∀ k : ℕ,
        (@Measure.map Ω (Fin (k + 1) → lp (fun _ : ℕ ↦ ℝ) 2) mΩ _ (prefixVec e k) P) ≪
          Measure.pi (fun _ : Fin (k + 1) ↦ Q)) ∧
      (∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω)) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := separableSpace_l2
  have _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) :=
    UniformSpace.secondCountable_of_separable _
  let Q : Measure (lp (fun _ : ℕ ↦ ℝ) 2) := l2MomentMeasure 0
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_l2MomentMeasure 0
  let Ω := ℕ → lp (fun _ : ℕ ↦ ℝ) 2
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let e : ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ω ↦ ω n
  have he : ∀ n : ℕ, Measurable (e n) := fun n ↦ measurable_pi_apply n
  have hac : ∀ k : ℕ, P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q) := fun k ↦ by
    rw [infinitePi_nat_map_prefixVec Q k]
  have hQ : ∀ W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      FiniteDimensional ℝ W → Q (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
    intro W hW
    have hle : W.toAffineSubspace.direction ≤ W := by
      intro v hv
      have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ W.toAffineSubspace := W.zero_mem
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv h0
    have hdir : FiniteDimensional ℝ W.toAffineSubspace.direction :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact l2MomentMeasure_affineSubspace_eq_zero 0 W.toAffineSubspace hdir
  exact ⟨Ω, inferInstance, P, Q, e, inferInstance, inferInstance, infiniteDimensional_l2,
    hQ, he, hac, almost_sure_linearIndependent infiniteDimensional_l2 Q hQ he hac⟩

end JointSatisfiability

end

end Papers.arxiv_2502_18908
