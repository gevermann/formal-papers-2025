module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.CoarseLeveragePrelims
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Coarse Leverage Score Estimation via Uniform Subsampling (CLMMPS 2015)

This module formalizes the constant-depth recursive uniform-subsampling coarse leverage score
estimator of Li–Miller–Peng (2013) and Cohen–Lee–Musco–Musco–Peng–Sidford (2015), cited at
`main.tex:377, 547`: for any `n ≥ 2`, `1 ≤ d ≤ n`, `M : Matrix (Fin n) (Fin d) ℝ`, fixed
`θ₀, θ₁ > 0`, and `p ≥ 1`, `coarse_leverage_scores` produces `O(n^{θ₀ + 3 θ₁})`-oversampled
leverage scores with probability at least `1 - n^{-p}` in
`O(nd + n^{θ₀ + 3 θ₁} d^3 log n)` arithmetic operations (zero `log n` factor on `nd`).

## Main results

* `Papers.arxiv_2501_01801.CoarseSpace`, `Papers.arxiv_2501_01801.coarseMeasure`: static
  product probability space for the constant-depth recursive CLMMPS algorithm.
* `Papers.arxiv_2501_01801.coarseAlgEst`, `Papers.arxiv_2501_01801.coarseAlgOps`: coarse
  leverage score estimator and exact operation counter.
* `Papers.arxiv_2501_01801.coarse_leverage_scores`: end-to-end guarantee with probability
  `≥ 1 - n^{-p}` and `O(nd + n^{θ₀ + 3 θ₁} d^3 log n)` arithmetic operations.
-/

public section

namespace Papers.arxiv_2501_01801

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal

/-! ### Section 5: Recursive CLMMPS coarse leverage score estimator -/

/-- Static product probability space for the `depth`-level recursive CLMMPS coarse leverage score
estimator with branching factor `r` and `k` Gaussian JL columns per trial. -/
@[expose] def CoarseSpace (n d r k : ℕ) : ℕ → Type
  | 0 => PUnit
  | depth + 1 =>
      Fin r →
        ((Fin n → ℝ) ×
          CoarseSpace n d r k depth ×
          (Fin n → ℝ) ×
          Matrix (Fin k) (Fin d) ℝ ×
          (Fin d → ℝ))

/-- Measurable space instance on `CoarseSpace n d r k depth`. -/
@[instance_reducible] def coarseMeasurableSpace (n d r k : ℕ) :
    (depth : ℕ) → MeasurableSpace (CoarseSpace n d r k depth)
  | 0 => ⊤
  | depth + 1 =>
      let _ := coarseMeasurableSpace n d r k depth
      MeasurableSpace.pi

attribute [local instance] coarseMeasurableSpace

/-- Static product probability measure on `CoarseSpace n d r k depth`. -/
noncomputable def coarseMeasure (n d r k : ℕ) :
    (depth : ℕ) → Measure (CoarseSpace n d r k depth)
  | 0 => Measure.dirac PUnit.unit
  | depth + 1 =>
      Measure.pi fun _ : Fin r ↦
        (unitCubeMeasure n).prod
          ((coarseMeasure n d r k depth).prod
            ((unitCubeMeasure n).prod
              ((gaussianMatMeasure k d).prod
                (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1))))

theorem isProbabilityMeasure_coarseMeasure (n d r k : ℕ) :
    ∀ depth : ℕ, IsProbabilityMeasure (coarseMeasure n d r k depth)
  | 0 => Measure.dirac.isProbabilityMeasure
  | depth + 1 => by
      have := isProbabilityMeasure_coarseMeasure n d r k depth
      have : IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) :=
        Measure.pi.instIsProbabilityMeasure _
      unfold coarseMeasure
      exact Measure.pi.instIsProbabilityMeasure _

/-- Recursive CLMMPS coarse leverage score estimator returning estimates `τ : Fin n → ℝ` for
`maskRows M mask`. -/
noncomputable def coarseEst {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ) :
    (depth : ℕ) → Matrix (Fin n) (Fin d) ℝ → (Fin n → Bool) →
      CoarseSpace n d r k depth → Fin n → ℝ
  | 0, M, mask, _ => fun i ↦ leverageScore (maskRows M mask) i
  | depth + 1, M, mask, ω =>
      let τ_trial : Fin r → Fin n → ℝ := fun j ↦
        let trial := ω j
        let u_unif := trial.1
        let sub_ω := trial.2.1
        let u_samp := trial.2.2.1
        let G := trial.2.2.2.1
        let g := trial.2.2.2.2
        let bits := bernoulliOfUniform (fun _ ↦ q) u_unif
        let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
        let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω
        let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
        let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
        let S_bits := bernoulliOfUniform p_samp u_samp
        let S_mat := leverageSampleDiag p_samp S_bits
        let M_j := maskRows M mask_j
        let Qtilde := (S_mat * M_j)ᵀ * (S_mat * M_j)
        coarseTrialEst M mask Qtilde G g θ₁
      fun i ↦ Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun j ↦ τ_trial j i)

/-- Exact arithmetic operation counter for `coarseEst`. -/
noncomputable def coarseOps {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ) :
    (depth : ℕ) → Matrix (Fin n) (Fin d) ℝ → (Fin n → Bool) →
      CoarseSpace n d r k depth → ℕ
  | 0, _, mask, _ => 4 * activeCount mask * d * d + d * d * d
  | depth + 1, M, mask, ω =>
      r * activeCount mask +
      ∑ j : Fin r,
        let trial := ω j
        let u_unif := trial.1
        let sub_ω := trial.2.1
        let u_samp := trial.2.2.1
        let bits := bernoulliOfUniform (fun _ ↦ q) u_unif
        let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
        let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω
        let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
        let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
        let S_bits := bernoulliOfUniform p_samp u_samp
        activeCount mask +
          coarseOps hr q θ₁ δ_samp depth M mask_j sub_ω +
          (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
          2 * activeCount mask * d * (k + 1)

theorem coarseEst_nonneg {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ) :
    ∀ (depth : ℕ) (M : Matrix (Fin n) (Fin d) ℝ) (mask : Fin n → Bool)
      (ω : CoarseSpace n d r k depth) (i : Fin n),
      0 ≤ coarseEst hr q θ₁ δ_samp depth M mask ω i
  | 0, M, mask, _, i => leverageScore_nonneg (maskRows M mask) i
  | depth + 1, M, mask, ω, i => by
      unfold coarseEst
      dsimp only
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      exact coarseTrialEst_nonneg _ _ _ _ _ _ _

/-- Helper: joint measurability in `(M, rest)` of a single trial for fixed `bits : Fin n → Bool`. -/
private theorem measurable_coarseTrial_joint_fixed {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ)
    (depth : ℕ) (mask bits : Fin n → Bool)
    (hih_est : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × CoarseSpace n d r k depth ↦
      coarseEst (k := k) hr q θ₁ δ_samp depth p.1 (fun i ↦ mask i && bits i) p.2))
    (hih_ops : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × CoarseSpace n d r k depth ↦
      coarseOps (k := k) hr q θ₁ δ_samp depth p.1 (fun i ↦ mask i && bits i) p.2)) :
    let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
    let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
    let Dom := Matrix (Fin n) (Fin d) ℝ × CoarseSpace n d r k depth × (Fin n → ℝ) ×
      Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ)
    Measurable (fun x : Dom ↦
      let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1
      let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
      let S_bits := bernoulliOfUniform p_samp x.2.2.1
      let S_mat := leverageSampleDiag p_samp S_bits
      let Qtilde := (S_mat * maskRows x.1 mask_j)ᵀ * (S_mat * maskRows x.1 mask_j)
      coarseTrialEst x.1 mask Qtilde x.2.2.2.1 x.2.2.2.2 θ₁) ∧
    Measurable (fun x : Dom ↦
      let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1
      let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
      let S_bits := bernoulliOfUniform p_samp x.2.2.1
      activeCount mask + coarseOps (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1 +
        (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
        2 * activeCount mask * d * (k + 1)) := by
  classical
  intro mask_j α_samp Dom
  have hm_rec : Measurable (fun x : Dom ↦
      coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) :=
    hih_est.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_p : Measurable (fun x : Dom ↦
      leverageSampleProb (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [leverageSampleProb_eq]
    exact measurable_const.min (((measurable_pi_apply i).comp hm_rec).div_const α_samp)
  have hm_Sbits : Measurable (fun x : Dom ↦
      bernoulliOfUniform
        (leverageSampleProb (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp)
        x.2.2.1) :=
    measurable_bernoulliOfUniform_pair.comp
      (hm_p.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hm_Sdiag : ∀ i : Fin n, Measurable (fun x : Dom ↦
      let p := leverageSampleProb (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp
      if bernoulliOfUniform p x.2.2.1 i = true then (Real.sqrt (p i))⁻¹ else 0) := fun i ↦
    Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp hm_Sbits) measurable_const)
      ((((measurable_pi_apply i).comp hm_p).sqrt).inv) measurable_const
  have hm_row : ∀ (i : Fin n) (c : Fin d),
      Measurable (fun x : Dom ↦ maskRows x.1 mask_j i c) := fun i c ↦ by
    by_cases h : mask_j i = true
    · have heq : (fun x : Dom ↦ maskRows x.1 mask_j i c) = fun x ↦ x.1 i c := by
        funext x; simp [maskRows_apply, h]
      rw [heq]; exact (measurable_matrix_entry i c).comp measurable_fst
    · have hf : mask_j i = false := Bool.eq_false_iff.mpr h
      have heq : (fun x : Dom ↦ maskRows x.1 mask_j i c) = fun _ ↦ (0 : ℝ) := by
        funext x; simp [maskRows_apply, hf]
      rw [heq]; exact measurable_const
  have hm_Q : Measurable (fun x : Dom ↦
      let p := leverageSampleProb (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp
      let S := leverageSampleDiag p (bernoulliOfUniform p x.2.2.1)
      (S * maskRows x.1 mask_j)ᵀ * (S * maskRows x.1 mask_j)) := by
    refine Measurable.of_eval fun r₁ ↦ Measurable.of_eval fun c₁ ↦ ?_
    have hrew : ∀ x : Dom,
        let p := leverageSampleProb (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1)
          α_samp
        let S := leverageSampleDiag p (bernoulliOfUniform p x.2.2.1)
        ((S * maskRows x.1 mask_j)ᵀ * (S * maskRows x.1 mask_j)) r₁ c₁ =
          ∑ i : Fin n,
            ((if bernoulliOfUniform p x.2.2.1 i = true then (Real.sqrt (p i))⁻¹ else 0) *
              maskRows x.1 mask_j i r₁) *
            ((if bernoulliOfUniform p x.2.2.1 i = true then (Real.sqrt (p i))⁻¹ else 0) *
              maskRows x.1 mask_j i c₁) := fun x ↦ by
      dsimp only
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, leverageSampleDiag_eq, Matrix.diagonal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hb : bernoulliOfUniform (leverageSampleProb
          (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp) x.2.2.1 i = true
      · by_cases hp : leverageSampleProb
            (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp i = 0
        · simp [hb, hp]
        · simp [hb, hp]
      · simp [hb]
    simp_rw [hrew]
    exact Finset.measurable_sum _ fun i _ ↦
      ((hm_Sdiag i).mul (hm_row i r₁)).mul ((hm_Sdiag i).mul (hm_row i c₁))
  constructor
  · exact (measurable_coarseTrialEst_joint mask θ₁).comp
      (measurable_fst.prodMk (hm_Q.prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  · have hm_ac : Measurable (fun x : Dom ↦
        activeCount (bernoulliOfUniform
          (leverageSampleProb (coarseEst (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) α_samp)
          x.2.2.1)) :=
      (measurable_activeCount n).comp hm_Sbits
    have hm_ops_rec : Measurable (fun x : Dom ↦
        coarseOps (k := k) hr q θ₁ δ_samp depth x.1 mask_j x.2.1) :=
      hih_ops.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (((measurable_const.add hm_ops_rec).add
      ((((measurable_const.mul hm_ac).mul measurable_const).mul measurable_const
        |>.add measurable_const |>.add measurable_const))).add measurable_const)

/-- Joint measurability of `coarseEst` and `coarseOps` in `(M, ω)`. -/
theorem measurable_coarseEst_and_ops_joint {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ) :
    ∀ (depth : ℕ) (mask : Fin n → Bool),
      Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × CoarseSpace n d r k depth ↦
        coarseEst (k := k) hr q θ₁ δ_samp depth p.1 mask p.2) ∧
      Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × CoarseSpace n d r k depth ↦
        coarseOps (k := k) hr q θ₁ δ_samp depth p.1 mask p.2)
  | 0, mask => ⟨(measurable_leverageScore_maskRows mask).comp measurable_fst, measurable_const⟩
  | depth + 1, mask => by
      classical
      have hih := measurable_coarseEst_and_ops_joint (n := n) (d := d) (k := k) hr q θ₁ δ_samp depth
      let Rest := CoarseSpace n d r k depth × (Fin n → ℝ) × Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ)
      have hfin_dep : ∀ {γ : Type} [MeasurableSpace γ]
          (f : (Fin n → Bool) → Matrix (Fin n) (Fin d) ℝ × Rest → γ),
          (∀ bits, Measurable (f bits)) →
          Measurable (fun t : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) × Rest ↦
            f (bernoulliOfUniform (fun _ ↦ q) t.2.1) (t.1, t.2.2)) := by
        intro γ _ f hf s hs
        have hdecomp : (fun t : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) × Rest ↦
              f (bernoulliOfUniform (fun _ ↦ q) t.2.1) (t.1, t.2.2)) ⁻¹' s =
            ⋃ bits : Fin n → Bool,
              ((fun t : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) × Rest ↦
                bernoulliOfUniform (fun _ ↦ q) t.2.1) ⁻¹' {bits}) ∩
              ((fun t : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) × Rest ↦
                f bits (t.1, t.2.2)) ⁻¹' s) := by
          ext ⟨M, u, rest⟩
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨bits, heq, h⟩ ↦ by rwa [heq]⟩
        rw [hdecomp]
        exact MeasurableSet.iUnion fun bits ↦
          (((measurable_bernoulliOfUniform (fun _ ↦ q)).comp
            (measurable_fst.comp measurable_snd)) MeasurableSet.of_discrete).inter
            (((hf bits).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hs)
      have htrial_fixed : ∀ bits : Fin n → Bool, _ := fun bits ↦
        measurable_coarseTrial_joint_fixed hr q θ₁ δ_samp depth mask bits
          (hih (fun i ↦ mask i && bits i)).1 (hih (fun i ↦ mask i && bits i)).2
      let PDom := Matrix (Fin n) (Fin d) ℝ × CoarseSpace n d r k (depth + 1)
      constructor
      · refine Measurable.of_eval fun i ↦ ?_
        have hstep : (fun p : PDom ↦
            coarseEst (k := k) hr q θ₁ δ_samp (depth + 1) p.1 mask p.2 i) =
            fun p ↦ Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun j : Fin r ↦
              let trial := p.2 j
              let bits := bernoulliOfUniform (fun _ ↦ q) trial.1
              let mask_j : Fin n → Bool := fun t ↦ mask t && bits t
              let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth p.1 mask_j trial.2.1
              let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
              let p_samp : Fin n → ℝ := fun t ↦ leverageSampleProb τ_rec α_samp t
              let S_bits := bernoulliOfUniform p_samp trial.2.2.1
              let S_mat := leverageSampleDiag p_samp S_bits
              let Qtilde := (S_mat * maskRows p.1 mask_j)ᵀ * (S_mat * maskRows p.1 mask_j)
              coarseTrialEst p.1 mask Qtilde trial.2.2.2.1 trial.2.2.2.2 θ₁ i := rfl
        rw [hstep]
        have hm_j : ∀ j : Fin r, Measurable (fun p : PDom ↦
            let trial := p.2 j
            let bits := bernoulliOfUniform (fun _ ↦ q) trial.1
            let mask_j : Fin n → Bool := fun t ↦ mask t && bits t
            let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth p.1 mask_j trial.2.1
            let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
            let p_samp : Fin n → ℝ := fun t ↦ leverageSampleProb τ_rec α_samp t
            let S_bits := bernoulliOfUniform p_samp trial.2.2.1
            let S_mat := leverageSampleDiag p_samp S_bits
            let Qtilde := (S_mat * maskRows p.1 mask_j)ᵀ * (S_mat * maskRows p.1 mask_j)
            coarseTrialEst p.1 mask Qtilde trial.2.2.2.1 trial.2.2.2.2 θ₁ i) := fun j ↦
          ((measurable_pi_apply i).comp
            (hfin_dep (γ := Fin n → ℝ) _ fun bits ↦ (htrial_fixed bits).1)).comp
              (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
        have hinf : ∀ (s : Finset (Fin r)) (hs : s.Nonempty) (f : Fin r → PDom → ℝ),
            (∀ j, Measurable (f j)) → Measurable (fun p ↦ s.inf' hs fun j ↦ f j p) := by
          intro s hs f hf
          induction s using Finset.induction_on with
          | empty => exact absurd hs Finset.not_nonempty_empty
          | @insert a t hat ih =>
            by_cases ht : t.Nonempty
            · have hrew : (fun p ↦ (insert a t).inf' hs fun j ↦ f j p) =
                  fun p ↦ min (f a p) (t.inf' ht fun j ↦ f j p) := by
                ext p; exact Finset.inf'_insert ht _
              rw [hrew]; exact (hf a).min (ih ht)
            · have ht_eq : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
              subst ht_eq; simpa using hf a
        exact hinf Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ _ hm_j
      · have hops_step : (fun p : PDom ↦
            coarseOps (k := k) hr q θ₁ δ_samp (depth + 1) p.1 mask p.2) =
            fun p ↦
              r * activeCount mask +
              ∑ j : Fin r,
                let trial := p.2 j
                let bits := bernoulliOfUniform (fun _ ↦ q) trial.1
                let mask_j : Fin n → Bool := fun t ↦ mask t && bits t
                let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth p.1 mask_j trial.2.1
                let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
                let p_samp : Fin n → ℝ := fun t ↦ leverageSampleProb τ_rec α_samp t
                let S_bits := bernoulliOfUniform p_samp trial.2.2.1
                activeCount mask + coarseOps (k := k) hr q θ₁ δ_samp depth p.1 mask_j trial.2.1 +
                  (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
                  2 * activeCount mask * d * (k + 1) := rfl
        rw [hops_step]
        refine measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ?_)
        exact (hfin_dep (γ := ℕ) _ fun bits ↦ (htrial_fixed bits).2).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- Measurability of `coarseEst` and `coarseOps` on `CoarseSpace` for fixed `M`. -/
theorem measurable_coarseEst_and_ops {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ)
    (depth : ℕ) (M : Matrix (Fin n) (Fin d) ℝ) (mask : Fin n → Bool) :
    Measurable (coarseEst (k := k) hr q θ₁ δ_samp depth M mask) ∧
    Measurable (coarseOps (k := k) hr q θ₁ δ_samp depth M mask) :=
  let h := measurable_coarseEst_and_ops_joint (k := k) hr q θ₁ δ_samp depth mask
  ⟨h.1.comp (measurable_const.prodMk measurable_id),
    h.2.comp (measurable_const.prodMk measurable_id)⟩

private theorem measurable_coarseTrial_fixed {n d r k : ℕ} (hr : 1 ≤ r) (q θ₁ δ_samp : ℝ)
    (depth : ℕ) (M : Matrix (Fin n) (Fin d) ℝ) (mask bits : Fin n → Bool) :
    let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
    let α_samp := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
    Measurable (fun rest : CoarseSpace n d r k depth × (Fin n → ℝ) ×
        Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) ↦
      let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth M mask_j rest.1
      let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
      let S_bits := bernoulliOfUniform p_samp rest.2.1
      let S_mat := leverageSampleDiag p_samp S_bits
      let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
      coarseTrialEst M mask Qtilde rest.2.2.1 rest.2.2.2 θ₁) ∧
    Measurable (fun rest : CoarseSpace n d r k depth × (Fin n → ℝ) ×
        Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) ↦
      let τ_rec := coarseEst (k := k) hr q θ₁ δ_samp depth M mask_j rest.1
      let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
      let S_bits := bernoulliOfUniform p_samp rest.2.1
      activeCount mask + coarseOps (k := k) hr q θ₁ δ_samp depth M mask_j rest.1 +
        (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
        2 * activeCount mask * d * (k + 1)) :=
  let hih := measurable_coarseEst_and_ops_joint (k := k) hr q θ₁ δ_samp depth
    (fun i ↦ mask i && bits i)
  let h := measurable_coarseTrial_joint_fixed hr q θ₁ δ_samp depth mask bits hih.1 hih.2
  ⟨h.1.comp (measurable_const.prodMk measurable_id),
    h.2.comp (measurable_const.prodMk measurable_id)⟩

/-- Row-count budget after `L - depth` uniform subsamplings at rate `q` with slack `T_log`. -/
noncomputable def levelRowBudget (n : ℕ) (q T_log : ℝ) (L depth : ℕ) : ℝ :=
  (2 * q) ^ (L - depth) * (n : ℝ) +
    T_log * ∑ j ∈ Finset.range (L - depth), (2 * q) ^ j

theorem levelRowBudget_step {n L depth : ℕ} (hdepth : depth < L) (q T_log : ℝ) :
    2 * q * levelRowBudget n q T_log L (depth + 1) + T_log =
      levelRowBudget n q T_log L depth := by
  have hsub : L - depth = (L - (depth + 1)) + 1 := by omega
  unfold levelRowBudget
  rw [hsub, Finset.sum_range_succ']
  have hsum : 2 * q * ∑ j ∈ Finset.range (L - (depth + 1)), (2 * q) ^ j =
      ∑ j ∈ Finset.range (L - (depth + 1)), (2 * q) ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [pow_succ', pow_zero, mul_add, ← mul_assoc, mul_left_comm (2 * q) T_log, hsum]
  ring

/-- Tree node-count bound: `treeNodes r depth = ∑_{j=0}^{depth} r^j`. -/
def treeNodes (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 => 1 + r * treeNodes r depth

/-- Inductive guarantee for `coarseEst` and `coarseOps` at depth `depth ≤ L`:
with `S_sum = 8 n^{θ₀ + 3 θ₁} d`, if `activeCount mask ≤ levelRowBudget n q T_log L depth`, then
with probability at least `1 - (treeNodes r depth : ℝ) * (3 * r + 1) * n^{-(p + 2)}`:
1. `∀ i, leverageScore (maskRows M mask) i ≤ coarseEst ... i`,
2. `∑ i, coarseEst ... i ≤ S_sum`, and
3. `coarseOps ... ≤ (treeNodes r depth) * nodeOpsBound`. -/
theorem coarse_recursion_guarantee {n d r L : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {θ₀ θ₁ p : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hp : 1 ≤ p)
    (hr_ge : (p + 2) / θ₁ ≤ (r : ℝ))
    (h1_le : (1 : ℝ) ≤ blowUpConst θ₁ (p + 4) * Real.log (n : ℝ)) :
    let q : ℝ := (n : ℝ) ^ (-θ₀)
    let k : ℕ := blowUpDof θ₁ (p + 4)
    let δ_samp : ℝ := (n : ℝ) ^ (-(p + 3))
    let T_log : ℝ := (p + 3) * Real.log (n : ℝ)
    let S_sum : ℝ := 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)
    let α_samp : ℝ := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
    let leafRowMax : ℝ := levelRowBudget n q T_log L 0
    let sampRowMax : ℝ := 2 * S_sum / α_samp + Real.log (2 / δ_samp)
    let nodeOps : ℝ :=
      4 * leafRowMax * (d : ℝ) ^ 2 + (d : ℝ) ^ 3 +
      (r : ℝ) * (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
        2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ))
    ∀ (depth : ℕ) (_hdepth : depth ≤ L) (M : Matrix (Fin n) (Fin d) ℝ) (mask : Fin n → Bool),
      (activeCount mask : ℝ) ≤ levelRowBudget n q T_log L depth →
      1 - (treeNodes r depth : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2)) ≤
        (coarseMeasure n d r k depth).real {ω |
          (∀ i : Fin n, leverageScore (maskRows M mask) i ≤
            coarseEst hr q θ₁ δ_samp depth M mask ω i) ∧
          (∑ i : Fin n, coarseEst hr q θ₁ δ_samp depth M mask ω i ≤ S_sum) ∧
          (coarseOps hr q θ₁ δ_samp depth M mask ω : ℝ) ≤
            (treeNodes r depth : ℝ) * nodeOps} := by
  classical
  intro q k δ_samp T_log S_sum α_samp leafRowMax sampRowMax nodeOps
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn_pos (-θ₀)
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    calc (n : ℝ) ^ (-θ₀) ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hTlog_nn : 0 ≤ T_log := mul_nonneg (by linarith) hlogn_pos.le
  have hδs_pos : 0 < δ_samp := Real.rpow_pos_of_pos hn_pos _
  have hδs_lt1 : δ_samp < 1 := by
    dsimp only [δ_samp]
    calc (n : ℝ) ^ (-(p + 3)) < (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hα_pos : 0 < α_samp := by
    dsimp only [α_samp]; rw [leverageSampleAlpha_eq]
    have hrew : 2 * (d : ℝ) / (δ_samp / 2) = 4 * (d : ℝ) / δ_samp := by ring
    rw [hrew]
    have hlog : 0 < Real.log (4 * (d : ℝ) / δ_samp) := by
      refine Real.log_pos ?_
      rw [one_lt_div hδs_pos]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    positivity
  have hleaf_nn : 0 ≤ leafRowMax := by
    dsimp only [leafRowMax, levelRowBudget]
    exact add_nonneg (by positivity)
      (mul_nonneg hTlog_nn (Finset.sum_nonneg fun j _ ↦ by positivity))
  have hsamp_nn : 0 ≤ sampRowMax := by
    dsimp only [sampRowMax, S_sum]
    have hlog : 0 ≤ Real.log (2 / δ_samp) :=
      Real.log_nonneg ((one_le_div hδs_pos).mpr (by linarith))
    positivity
  have hnodeOps_nn : 0 ≤ nodeOps := by dsimp only [nodeOps]; positivity
  intro depth
  induction depth with
  | zero =>
    intro _ M mask hcard
    have hgood : PUnit.unit ∈ {ω : CoarseSpace n d r k 0 |
        (∀ i : Fin n, leverageScore (maskRows M mask) i ≤
          coarseEst hr q θ₁ δ_samp 0 M mask ω i) ∧
        (∑ i : Fin n, coarseEst hr q θ₁ δ_samp 0 M mask ω i ≤ S_sum) ∧
        (coarseOps hr q θ₁ δ_samp 0 M mask ω : ℝ) ≤ (treeNodes r 0 : ℝ) * nodeOps} := by
      refine ⟨fun i ↦ le_refl _, ?_, ?_⟩
      · calc ∑ i : Fin n, leverageScore (maskRows M mask) i
            ≤ (d : ℝ) := sum_leverageScore_le (maskRows M mask)
          _ ≤ S_sum := by
              dsimp only [S_sum]
              have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) :=
                Real.one_le_rpow hn1 (by linarith)
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              nlinarith
      · simp only [coarseOps, treeNodes, Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat]
        have h1 : 4 * (activeCount mask : ℝ) * (d : ℝ) * (d : ℝ) ≤
            4 * leafRowMax * (d : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (d : ℝ) ^ 2 by positivity)
          linarith [show 4 * (activeCount mask : ℝ) * (d : ℝ) * (d : ℝ) =
            4 * ((activeCount mask : ℝ) * (d : ℝ) ^ 2) by ring,
            show 4 * leafRowMax * (d : ℝ) ^ 2 = 4 * (leafRowMax * (d : ℝ) ^ 2) by ring]
        have hrest : 0 ≤ (r : ℝ) * (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
            2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ)) := by
          positivity
        dsimp only [nodeOps]
        linarith [show (d : ℝ) * (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 3 by ring]
    have : IsProbabilityMeasure (coarseMeasure n d r k 0) :=
      isProbabilityMeasure_coarseMeasure n d r k 0
    have huniv : {ω : CoarseSpace n d r k 0 |
        (∀ i : Fin n, leverageScore (maskRows M mask) i ≤
          coarseEst hr q θ₁ δ_samp 0 M mask ω i) ∧
        (∑ i : Fin n, coarseEst hr q θ₁ δ_samp 0 M mask ω i ≤ S_sum) ∧
        (coarseOps hr q θ₁ δ_samp 0 M mask ω : ℝ) ≤ (treeNodes r 0 : ℝ) * nodeOps} = Set.univ := by
      ext ω
      cases ω
      exact ⟨fun _ ↦ trivial, fun _ ↦ hgood⟩
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    have hnn : 0 ≤ (treeNodes r 0 : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2)) := by positivity
    linarith
  | succ depth ih =>
    intro hdepth M mask hcard
    have : IsProbabilityMeasure (coarseMeasure n d r k depth) :=
      isProbabilityMeasure_coarseMeasure n d r k depth
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) :=
      Measure.pi.instIsProbabilityMeasure _
    have : IsProbabilityMeasure (coarseMeasure n d r k (depth + 1)) :=
      isProbabilityMeasure_coarseMeasure n d r k (depth + 1)
    set μ_trial : Measure ((Fin n → ℝ) × CoarseSpace n d r k depth × (Fin n → ℝ) ×
        Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ)) :=
      (unitCubeMeasure n).prod
        ((coarseMeasure n d r k depth).prod
          ((unitCubeMeasure n).prod
            ((gaussianMatMeasure k d).prod
              (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1))))
    have : IsProbabilityMeasure μ_trial := inferInstance
    set M₀ : Matrix (Fin n) (Fin d) ℝ := maskRows M mask
    set fail_sub : ℝ := (treeNodes r depth : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2))
    have hfail_sub_nn : 0 ≤ fail_sub := by dsimp only [fail_sub]; positivity
    -- Define the single-trial good event.
    set TrialGood : Set ((Fin n → ℝ) × CoarseSpace n d r k depth × (Fin n → ℝ) ×
        Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ)) :=
      {t |
        let bits := bernoulliOfUniform (fun _ ↦ q) t.1
        let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
        let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j t.2.1
        let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
        let S_bits := bernoulliOfUniform p_samp t.2.2.1
        let S_mat := leverageSampleDiag p_samp S_bits
        let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
        let τ_j := coarseTrialEst M mask Qtilde t.2.2.2.1 t.2.2.2.2 θ₁
        (∀ i : Fin n, leverageScore M₀ i ≤ τ_j i) ∧
        (∀ i : Fin n, τ_j i ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
          leverageScore (maskRows M₀ (Function.update bits i true)) i) ∧
        ((activeCount mask + coarseOps hr q θ₁ δ_samp depth M mask_j t.2.1 +
          (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
          2 * activeCount mask * d * (k + 1) : ℕ) : ℝ) ≤
          (treeNodes r depth : ℝ) * nodeOps +
            ((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
              2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ))}
    -- Step 1: Prove `TrialGood` is measurable.
    have hTrialGood_m : MeasurableSet TrialGood := by
      have hfin : ∀ bits : Fin n → Bool,
          let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
          MeasurableSet {rest : CoarseSpace n d r k depth × (Fin n → ℝ) ×
              Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) |
            let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j rest.1
            let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
            let S_bits := bernoulliOfUniform p_samp rest.2.1
            let S_mat := leverageSampleDiag p_samp S_bits
            let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
            let τ_j := coarseTrialEst M mask Qtilde rest.2.2.1 rest.2.2.2 θ₁
            (∀ i : Fin n, leverageScore M₀ i ≤ τ_j i) ∧
            (∀ i : Fin n, τ_j i ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
              leverageScore (maskRows M₀ (Function.update bits i true)) i) ∧
            ((activeCount mask + coarseOps hr q θ₁ δ_samp depth M mask_j rest.1 +
              (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
              2 * activeCount mask * d * (k + 1) : ℕ) : ℝ) ≤
              (treeNodes r depth : ℝ) * nodeOps +
                ((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
                  2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ))} := by
        intro bits mask_j
        have hm_pair := measurable_coarseTrial_fixed (k := k) hr q θ₁ δ_samp depth M mask bits
        have hm_τ := hm_pair.1
        let Rest := CoarseSpace n d r k depth × (Fin n → ℝ) ×
          Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ)
        let τ_fn : Rest → Fin n → ℝ := fun rest ↦
          let p := leverageSampleProb (coarseEst hr q θ₁ δ_samp depth M mask_j rest.1) α_samp
          let S := leverageSampleDiag p (bernoulliOfUniform p rest.2.1)
          coarseTrialEst M mask ((S * maskRows M mask_j)ᵀ * (S * maskRows M mask_j))
            rest.2.2.1 rest.2.2.2 θ₁
        have hm_ops : Measurable (fun rest : Rest ↦
            ((activeCount mask + coarseOps hr q θ₁ δ_samp depth M mask_j rest.1 +
              (2 * activeCount (bernoulliOfUniform
                (leverageSampleProb (coarseEst hr q θ₁ δ_samp depth M mask_j rest.1) α_samp)
                rest.2.1) * d * d + 4 * d * d * d + 2 * d * d * k) +
              2 * activeCount mask * d * (k + 1) : ℕ) : ℝ)) :=
          measurable_from_top.comp hm_pair.2
        have hs1 : MeasurableSet {rest : Rest | ∀ i : Fin n, leverageScore M₀ i ≤ τ_fn rest i} := by
          have : {rest : Rest | ∀ i : Fin n, leverageScore M₀ i ≤ τ_fn rest i} =
              ⋂ i : Fin n, {rest : Rest | leverageScore M₀ i ≤ τ_fn rest i} := by ext rest; simp
          rw [this]
          exact MeasurableSet.iInter fun i ↦
            measurableSet_le measurable_const ((measurable_pi_apply i).comp hm_τ)
        have hs2 : MeasurableSet {rest : Rest | ∀ i : Fin n,
            τ_fn rest i ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
              leverageScore (maskRows M₀ (Function.update bits i true)) i} := by
          have : {rest : Rest | ∀ i : Fin n,
              τ_fn rest i ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
                leverageScore (maskRows M₀ (Function.update bits i true)) i} =
              ⋂ i : Fin n, {rest : Rest | τ_fn rest i ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
                leverageScore (maskRows M₀ (Function.update bits i true)) i} := by ext rest; simp
          rw [this]
          exact MeasurableSet.iInter fun i ↦
            measurableSet_le ((measurable_pi_apply i).comp hm_τ) measurable_const
        exact hs1.inter (hs2.inter (measurableSet_le hm_ops measurable_const))
      have hdecomp : TrialGood = ⋃ bits : Fin n → Bool,
          (bernoulliOfUniform (fun _ ↦ q) ⁻¹' {bits}) ×ˢ
            {rest : CoarseSpace n d r k depth × (Fin n → ℝ) ×
                Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) |
              let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
              let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j rest.1
              let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
              let S_bits := bernoulliOfUniform p_samp rest.2.1
              let S_mat := leverageSampleDiag p_samp S_bits
              let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
              let τ_j := coarseTrialEst M mask Qtilde rest.2.2.1 rest.2.2.2 θ₁
              (∀ i : Fin n, leverageScore M₀ i ≤ τ_j i) ∧
              (∀ i : Fin n, τ_j i ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
                leverageScore (maskRows M₀ (Function.update bits i true)) i) ∧
              ((activeCount mask + coarseOps hr q θ₁ δ_samp depth M mask_j rest.1 +
                (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
                2 * activeCount mask * d * (k + 1) : ℕ) : ℝ) ≤
                (treeNodes r depth : ℝ) * nodeOps +
                  ((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
                    2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 +
                    2 * (d : ℝ) ^ 2 * (k : ℝ))} := by
        ext ⟨u, rest⟩
        simp only [TrialGood, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨bits, heq, h⟩ ↦ by rwa [heq]⟩
      rw [hdecomp]
      exact MeasurableSet.iUnion fun bits ↦
        MeasurableSet.prod
          ((measurable_bernoulliOfUniform (fun _ ↦ q)) MeasurableSet.of_discrete)
          (hfin bits)
    -- Step 2: Lower bound `μ_trial.real TrialGood` via 3 nested Tonelli steps.
    have hTrialGood_prob :
        1 - (fail_sub + 3 * (n : ℝ) ^ (-(p + 3))) ≤ μ_trial.real TrialGood := by
      -- Outer layer: `u_unif` satisfies `activeCount mask_j ≤ levelRowBudget ... depth`.
      set A₁ : Set (Fin n → ℝ) :=
        bernoulliOfUniform (fun _ ↦ q) ⁻¹'
          {bits : Fin n → Bool | (activeCount (fun i ↦ mask i && bits i) : ℝ) ≤
            levelRowBudget n q T_log L depth}
      have hA₁_m : MeasurableSet A₁ :=
        (measurable_bernoulliOfUniform (fun _ ↦ q)) MeasurableSet.of_discrete
      have hA₁_prob : 1 - (n : ℝ) ^ (-(p + 3)) ≤ (unitCubeMeasure n).real A₁ := by
        have hstep_eq := levelRowBudget_step (n := n) (L := L) (depth := depth) (by omega) q T_log
        have htail := bernoulli_masked_card_tail (T := T_log) mask hq0.le hq1
        have hexp_eq : Real.exp (-T_log) = (n : ℝ) ^ (-(p + 3)) := by
          dsimp only [T_log]
          rw [Real.rpow_def_of_pos hn_pos]
          congr 1; ring
        have hsub : {bits : Fin n → Bool | levelRowBudget n q T_log L depth <
            (activeCount (fun i ↦ mask i && bits i) : ℝ)} ⊆
            {bits : Fin n → Bool | 2 * q * (activeCount mask : ℝ) + T_log ≤
              (activeCount (fun i ↦ mask i && bits i) : ℝ)} := by
          intro bits hlt
          simp only [Set.mem_ofPred_eq] at hlt ⊢
          have h1 : 2 * q * (activeCount mask : ℝ) ≤
              2 * q * levelRowBudget n q T_log L (depth + 1) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
          linarith
        have hbad : (unitCubeMeasure n).real A₁ᶜ ≤ (n : ℝ) ^ (-(p + 3)) := by
          have hcompl : A₁ᶜ = bernoulliOfUniform (fun _ ↦ q) ⁻¹'
              {bits : Fin n → Bool | levelRowBudget n q T_log L depth <
                (activeCount (fun i ↦ mask i && bits i) : ℝ)} := by
            ext u; simp [A₁, not_le]
          have : IsProbabilityMeasure (bernoulliSampleMeasure fun _ : Fin n ↦ q) :=
            isProbabilityMeasure_bernoulliSampleMeasure (fun _ ↦ hq0.le) (fun _ ↦ hq1)
          rw [hcompl, unitCubeMeasure_real_preimage_bernoulliOfUniform
            (fun _ ↦ hq0.le) (fun _ ↦ hq1)]
          have hm := ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (μ := bernoulliSampleMeasure (fun _ : Fin n ↦ q)) hsub)
          linarith [hm, htail, hexp_eq]
        have hadd := probReal_add_probReal_compl (μ := unitCubeMeasure n) hA₁_m
        linarith
      have hrew_sum : fail_sub + 3 * (n : ℝ) ^ (-(p + 3)) =
          (n : ℝ) ^ (-(p + 3)) + (fail_sub + (n : ℝ) ^ (-(p + 3)) + (n : ℝ) ^ (-(p + 3))) := by ring
      rw [hrew_sum]
      refine prod_event_measure_sub_ge hA₁_m hTrialGood_m
        (by positivity) (by positivity) hA₁_prob ?_
      intro u_unif hu_unif
      set bits : Fin n → Bool := bernoulliOfUniform (fun _ ↦ q) u_unif
      set mask_j : Fin n → Bool := fun i ↦ mask i && bits i
      have hcard_j : (activeCount mask_j : ℝ) ≤ levelRowBudget n q T_log L depth := hu_unif
      -- Second layer: `sub_ω` satisfies the IH on `(M, mask_j)`.
      set A₂ : Set (CoarseSpace n d r k depth) :=
        {sub_ω |
          (∀ i : Fin n, leverageScore (maskRows M mask_j) i ≤
            coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω i) ∧
          (∑ i : Fin n, coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω i ≤ S_sum) ∧
          (coarseOps hr q θ₁ δ_samp depth M mask_j sub_ω : ℝ) ≤ (treeNodes r depth : ℝ) * nodeOps}
      have hA₂_m : MeasurableSet A₂ := by
        have hih_m := measurable_coarseEst_and_ops (k := k) hr q θ₁ δ_samp depth M mask_j
        have hs1 : MeasurableSet {sub_ω : CoarseSpace n d r k depth |
            ∀ i : Fin n, leverageScore (maskRows M mask_j) i ≤
              coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω i} := by
          have : {sub_ω : CoarseSpace n d r k depth |
              ∀ i : Fin n, leverageScore (maskRows M mask_j) i ≤
                coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω i} =
              ⋂ i : Fin n, {sub_ω : CoarseSpace n d r k depth |
                leverageScore (maskRows M mask_j) i ≤
                  coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω i} := by ext; simp
          rw [this]
          exact MeasurableSet.iInter fun i ↦
            measurableSet_le measurable_const ((measurable_pi_apply i).comp hih_m.1)
        have hs2 : MeasurableSet {sub_ω : CoarseSpace n d r k depth |
            ∑ i : Fin n, coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω i ≤ S_sum} :=
          measurableSet_le
            (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hih_m.1)
            measurable_const
        have hs3 : MeasurableSet {sub_ω : CoarseSpace n d r k depth |
            (coarseOps hr q θ₁ δ_samp depth M mask_j sub_ω : ℝ) ≤
              (treeNodes r depth : ℝ) * nodeOps} :=
          measurableSet_le (measurable_from_top.comp hih_m.2) measurable_const
        exact hs1.inter (hs2.inter hs3)
      have hA₂_prob : 1 - fail_sub ≤ (coarseMeasure n d r k depth).real A₂ :=
        ih (by omega) M mask_j hcard_j
      have hslice1_m : MeasurableSet {b | (u_unif, b) ∈ TrialGood} :=
        hTrialGood_m.preimage (measurable_const.prodMk measurable_id)
      have hrew2 : fail_sub + (n : ℝ) ^ (-(p + 3)) + (n : ℝ) ^ (-(p + 3)) =
          fail_sub + ((n : ℝ) ^ (-(p + 3)) + (n : ℝ) ^ (-(p + 3))) := by ring
      rw [hrew2]
      refine prod_event_measure_sub_ge hA₂_m hslice1_m hfail_sub_nn (by positivity) hA₂_prob ?_
      intro sub_ω hsub_ω
      set τ_rec : Fin n → ℝ := coarseEst hr q θ₁ δ_samp depth M mask_j sub_ω
      set p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
      have hp0 : ∀ i, 0 ≤ p_samp i := fun i ↦ by
        dsimp only [p_samp]; rw [leverageSampleProb_eq]
        exact le_min zero_le_one (div_nonneg
          (coarseEst_nonneg hr q θ₁ δ_samp depth M mask_j sub_ω i) hα_pos.le)
      have hp1 : ∀ i, p_samp i ≤ 1 := fun i ↦ by
        dsimp only [p_samp]; rw [leverageSampleProb_eq]; exact min_le_left _ _
      -- Third layer: `u_samp` gives `(1 ± 1/2)` sketch `Qtilde` and `|S_bits| ≤ sampRowMax`.
      set A₃ : Set (Fin n → ℝ) :=
        bernoulliOfUniform p_samp ⁻¹'
          {S_bits : Fin n → Bool |
            IsApproxLoewner (1 / 2)
              ((leverageSampleDiag p_samp S_bits * maskRows M mask_j)ᵀ *
                (leverageSampleDiag p_samp S_bits * maskRows M mask_j))
              ((maskRows M mask_j)ᵀ * maskRows M mask_j) ∧
            (activeCount S_bits : ℝ) ≤ sampRowMax}
      have hA₃_m : MeasurableSet A₃ :=
        (measurable_bernoulliOfUniform p_samp) MeasurableSet.of_discrete
      have hA₃_prob : 1 - (n : ℝ) ^ (-(p + 3)) ≤ (unitCubeMeasure n).real A₃ := by
        rw [unitCubeMeasure_real_preimage_bernoulliOfUniform hp0 hp1]
        have hsamp_full := leverage_score_sampling_with_size (n := n) (d := d) hd
          (maskRows M mask_j) hsub_ω.1 (ε := 1 / 2) (by norm_num) (by norm_num) hδs_pos hδs_lt1
        have : IsProbabilityMeasure (bernoulliSampleMeasure p_samp) := hsamp_full.2.1
        refine le_trans hsamp_full.2.2 ?_
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
        intro S_bits ⟨hlo, hsz⟩
        have hsz' : (activeCount S_bits : ℝ) ≤
            2 * (∑ i : Fin n, τ_rec i) / α_samp + Real.log (2 / δ_samp) := by
          rw [activeCount_eq]; exact hsz
        refine ⟨hlo, le_trans hsz' ?_⟩
        dsimp only [sampRowMax]
        have hsum_le := hsub_ω.2.1
        have h1 : 2 * (∑ i : Fin n, τ_rec i) / α_samp ≤ 2 * S_sum / α_samp := by gcongr
        linarith
      have hslice2_m : MeasurableSet {b | (u_unif, sub_ω, b) ∈ TrialGood} :=
        hslice1_m.preimage (measurable_const.prodMk measurable_id)
      refine prod_event_measure_sub_ge hA₃_m hslice2_m (by positivity) (by positivity) hA₃_prob ?_
      intro u_samp hu_samp
      set S_bits : Fin n → Bool := bernoulliOfUniform p_samp u_samp
      set S_mat : Matrix (Fin n) (Fin n) ℝ := leverageSampleDiag p_samp S_bits
      set Qtilde : Matrix (Fin d) (Fin d) ℝ :=
        (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
      have hmask_eq : maskRows M₀ bits = maskRows M mask_j := by
        ext i c
        simp only [M₀, mask_j, maskRows_apply]
        cases mask i <;> cases bits i <;> simp
      have hQlo : IsApproxLoewner (1 / 2) Qtilde ((maskRows M₀ bits)ᵀ * maskRows M₀ bits) := by
        rw [hmask_eq]; exact hu_samp.1
      have hp4 : p + 3 + 1 = p + 4 := by ring
      have hgauss := coarseTrialEst_gauss_prob (n := n) (d := d) hn M Qtilde (θ₁ := θ₁)
        (p := p + 3) hθ₁ (by rwa [hp4])
      dsimp only at hgauss
      rw [hp4] at hgauss
      refine le_trans hgauss (measureReal_mono ?_)
      intro pair ⟨hker, hjl⟩
      have hbounds := coarseTrialEst_bounds hn M mask bits hθ₁ hQlo hker hjl
      refine ⟨fun i ↦ (hbounds i).1, fun i ↦ (hbounds i).2, ?_⟩
      -- Bound trial operation count.
      have hac_n : (activeCount mask : ℝ) ≤ (n : ℝ) := by exact_mod_cast activeCount_le mask
      have hrec_ops : (coarseOps hr q θ₁ δ_samp depth M mask_j sub_ω : ℝ) ≤
          (treeNodes r depth : ℝ) * nodeOps := hsub_ω.2.2
      have hS_ops : (activeCount S_bits : ℝ) ≤ sampRowMax := hu_samp.2
      have h2Sd : 2 * (activeCount S_bits : ℝ) * (d : ℝ) * (d : ℝ) ≤
          2 * sampRowMax * (d : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hS_ops (show 0 ≤ (d : ℝ) ^ 2 by positivity)
        linarith [show 2 * (activeCount S_bits : ℝ) * (d : ℝ) * (d : ℝ) =
          2 * ((activeCount S_bits : ℝ) * (d : ℝ) ^ 2) by ring,
          show 2 * sampRowMax * (d : ℝ) ^ 2 = 2 * (sampRowMax * (d : ℝ) ^ 2) by ring]
      have h2nd : 2 * (activeCount mask : ℝ) * (d : ℝ) * ((k : ℝ) + 1) ≤
          2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) := by gcongr
      push_cast
      linarith [hac_n, hrec_ops, h2Sd, h2nd,
        show (d : ℝ) * (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 3 by ring,
        show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
    -- Step 3: Intersect `∀ j : Fin r, TrialGood (ω j)` with CLMMPS multi-trial Markov event.
    set AllTrials : Set (CoarseSpace n d r k (depth + 1)) :=
      ⋂ j : Fin r, {ω | ω j ∈ TrialGood}
    have hAllTrials_m : ∀ j : Fin r, MeasurableSet {ω : CoarseSpace n d r k (depth + 1) |
        ω j ∈ TrialGood} := fun j ↦ hTrialGood_m.preimage (measurable_pi_apply j)
    have hAllTrials_each : ∀ j : Fin r,
        1 - (fail_sub + 3 * (n : ℝ) ^ (-(p + 3))) ≤
          (coarseMeasure n d r k (depth + 1)).real {ω | ω j ∈ TrialGood} := by
      intro j
      have hmp := measurePreserving_eval (fun _ : Fin r ↦ μ_trial) j
      have heq : (coarseMeasure n d r k (depth + 1)).real {ω | ω j ∈ TrialGood} =
          μ_trial.real TrialGood := by
        rw [Measure.real, Measure.real]
        change ((Measure.pi fun _ : Fin r ↦ μ_trial) ((fun ω ↦ ω j) ⁻¹' TrialGood)).toReal = _
        rw [← Measure.map_apply (measurable_pi_apply j) hTrialGood_m, hmp.map_eq]
      rw [heq]; exact hTrialGood_prob
    have hAllTrials_prob :
        1 - (r : ℝ) * (fail_sub + 3 * (n : ℝ) ^ (-(p + 3))) ≤
          (coarseMeasure n d r k (depth + 1)).real AllTrials := by
      have h := prob_iInter_fin_ge (μ := coarseMeasure n d r k (depth + 1)) _ hAllTrials_m
        hAllTrials_each
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linarith
    -- CLMMPS multi-trial Markov on the `u_unif` projections `(fun ω j ↦ (ω j).1)`.
    set CLMMPSGood : Set (CoarseSpace n d r k (depth + 1)) :=
      {ω | ∃ j : Fin r,
        ∑ i : Fin n,
          leverageScore (maskRows M₀
            (Function.update (bernoulliOfUniform (fun _ ↦ q) (ω j).1) i true)) i ≤
        (n : ℝ) ^ θ₁ * ((d : ℝ) / q)}
    have hCLMMPS_m : MeasurableSet CLMMPSGood := by
      have h1 : CLMMPSGood = ⋃ j : Fin r, (fun ω : CoarseSpace n d r k (depth + 1) ↦
          bernoulliOfUniform (fun _ ↦ q) (ω j).1) ⁻¹'
          {bits | ∑ i : Fin n, leverageScore (maskRows M₀ (Function.update bits i true)) i ≤
            (n : ℝ) ^ θ₁ * ((d : ℝ) / q)} := by
        ext ω; simp [CLMMPSGood]
      rw [h1]
      exact MeasurableSet.iUnion fun j ↦
        ((measurable_bernoulliOfUniform (fun _ ↦ q)).comp
          (measurable_fst.comp (measurable_pi_apply j))) MeasurableSet.of_discrete
    have hCLMMPS_prob : 1 - (n : ℝ) ^ (-(p + 2)) ≤
        (coarseMeasure n d r k (depth + 1)).real CLMMPSGood := by
      have hM_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ θ₁ := Real.one_le_rpow hn1 hθ₁.le
      have hmk := clmmps_multi_trial_markov (r := r) M mask hq0 hq1 hM_ge1
      have hpow_le : ((n : ℝ) ^ θ₁)⁻¹ ^ r ≤ (n : ℝ) ^ (-(p + 2)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have h1 : p + 2 ≤ θ₁ * (r : ℝ) := (div_le_iff₀ hθ₁).mp hr_ge |> fun h ↦ by linarith
        linarith
      -- Relate `coarseMeasure` via `Measure.pi_map_pi` of `Prod.fst` to `Measure.pi`.
      have hfst_map : (coarseMeasure n d r k (depth + 1)).map
          (fun (ω : CoarseSpace n d r k (depth + 1)) (j : Fin r) ↦ (ω j).1) =
          Measure.pi fun _ : Fin r ↦ unitCubeMeasure n := by
        have hfst_one : μ_trial.map Prod.fst = unitCubeMeasure n := by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        have hsf : ∀ _ : Fin r, SigmaFinite (μ_trial.map Prod.fst) :=
          fun _ ↦ by rw [hfst_one]; infer_instance
        change (Measure.pi fun _ : Fin r ↦ μ_trial).map (fun ω j ↦ Prod.fst (ω j)) = _
        rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
        simp_rw [hfst_one]
      have hset_m : MeasurableSet {u : Fin r → Fin n → ℝ |
          ∃ j : Fin r,
            ∑ i : Fin n,
              leverageScore (maskRows M₀
                (Function.update (bernoulliOfUniform (fun _ ↦ q) (u j)) i true)) i ≤
            (n : ℝ) ^ θ₁ * ((d : ℝ) / q)} := by
        have : {u : Fin r → Fin n → ℝ |
            ∃ j : Fin r,
              ∑ i : Fin n,
                leverageScore (maskRows M₀
                  (Function.update (bernoulliOfUniform (fun _ ↦ q) (u j)) i true)) i ≤
              (n : ℝ) ^ θ₁ * ((d : ℝ) / q)} =
            ⋃ j : Fin r, (fun u : Fin r → Fin n → ℝ ↦
              bernoulliOfUniform (fun _ ↦ q) (u j)) ⁻¹'
              {bits | ∑ i : Fin n, leverageScore (maskRows M₀ (Function.update bits i true)) i ≤
                (n : ℝ) ^ θ₁ * ((d : ℝ) / q)} := by ext u; simp
        rw [this]
        exact MeasurableSet.iUnion fun j ↦
          ((measurable_bernoulliOfUniform (fun _ ↦ q)).comp (measurable_pi_apply j))
            MeasurableSet.of_discrete
      have hproj_m : Measurable (fun (ω : CoarseSpace n d r k (depth + 1)) (j : Fin r) ↦ (ω j).1) :=
        Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)
      have heq : (coarseMeasure n d r k (depth + 1)).real CLMMPSGood =
          (Measure.pi fun _ : Fin r ↦ unitCubeMeasure n).real {u |
            ∃ j : Fin r,
              ∑ i : Fin n,
                leverageScore (maskRows M₀
                  (Function.update (bernoulliOfUniform (fun _ ↦ q) (u j)) i true)) i ≤
              (n : ℝ) ^ θ₁ * ((d : ℝ) / q)} := by
        rw [Measure.real, Measure.real, ← hfst_map, Measure.map_apply hproj_m hset_m]
        rfl
      rw [heq]
      linarith [hmk, hpow_le]
    -- Combine `AllTrials` and `CLMMPSGood`.
    have hinter_prob :
        1 - ((r : ℝ) * (fail_sub + 3 * (n : ℝ) ^ (-(p + 3))) + (n : ℝ) ^ (-(p + 2))) ≤
          (coarseMeasure n d r k (depth + 1)).real (AllTrials ∩ CLMMPSGood) := by
      have hAT_m : MeasurableSet AllTrials := MeasurableSet.iInter hAllTrials_m
      have hcompl : (AllTrials ∩ CLMMPSGood)ᶜ = AllTrialsᶜ ∪ CLMMPSGoodᶜ := Set.compl_inter _ _
      have hbad : (coarseMeasure n d r k (depth + 1)).real (AllTrials ∩ CLMMPSGood)ᶜ ≤
          (r : ℝ) * (fail_sub + 3 * (n : ℝ) ^ (-(p + 3))) + (n : ℝ) ^ (-(p + 2)) := by
        rw [hcompl]
        have hu := measureReal_union_le (μ := coarseMeasure n d r k (depth + 1))
          AllTrialsᶜ CLMMPSGoodᶜ
        have ha1 := probReal_add_probReal_compl (μ := coarseMeasure n d r k (depth + 1)) hAT_m
        have ha2 := probReal_add_probReal_compl (μ := coarseMeasure n d r k (depth + 1)) hCLMMPS_m
        linarith [hu, ha1, ha2, hAllTrials_prob, hCLMMPS_prob]
      have ha := probReal_add_probReal_compl (μ := coarseMeasure n d r k (depth + 1))
        (hAT_m.inter hCLMMPS_m)
      linarith
    have hfail_bound :
        (r : ℝ) * (fail_sub + 3 * (n : ℝ) ^ (-(p + 3))) + (n : ℝ) ^ (-(p + 2)) ≤
          (treeNodes r (depth + 1) : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2)) := by
      have hpow_le : (n : ℝ) ^ (-(p + 3)) ≤ (n : ℝ) ^ (-(p + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h1 : (r : ℝ) * (3 * (n : ℝ) ^ (-(p + 3))) ≤ 3 * (r : ℝ) * (n : ℝ) ^ (-(p + 2)) := by
        have := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 3 * (r : ℝ) by positivity)
        linarith
      simp only [treeNodes, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      dsimp only [fail_sub]
      linarith [h1, show (1 + (r : ℝ) * (treeNodes r depth : ℝ)) * (3 * (r : ℝ) + 1) *
          (n : ℝ) ^ (-(p + 2)) =
          (r : ℝ) * ((treeNodes r depth : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2))) +
          3 * (r : ℝ) * (n : ℝ) ^ (-(p + 2)) + (n : ℝ) ^ (-(p + 2)) by ring]
    have hsub_good : AllTrials ∩ CLMMPSGood ⊆
        {ω : CoarseSpace n d r k (depth + 1) |
          (∀ i : Fin n, leverageScore M₀ i ≤ coarseEst hr q θ₁ δ_samp (depth + 1) M mask ω i) ∧
          (∑ i : Fin n, coarseEst hr q θ₁ δ_samp (depth + 1) M mask ω i ≤ S_sum) ∧
          (coarseOps hr q θ₁ δ_samp (depth + 1) M mask ω : ℝ) ≤
            (treeNodes r (depth + 1) : ℝ) * nodeOps} := by
      intro ω ⟨hAT, hCL⟩
      have hAT' : ∀ j : Fin r, ω j ∈ TrialGood := by
        intro j; exact Set.mem_iInter.mp hAT j
      rcases hCL with ⟨jstar, hjstar⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        unfold coarseEst; dsimp only
        exact Finset.le_inf' _ _ fun j _ ↦ (hAT' j).1 i
      · calc ∑ i : Fin n, coarseEst hr q θ₁ δ_samp (depth + 1) M mask ω i
            ≤ ∑ i : Fin n,
                let t := ω jstar
                let bits := bernoulliOfUniform (fun _ ↦ q) t.1
                let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
                let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j t.2.1
                let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
                let S_bits := bernoulliOfUniform p_samp t.2.2.1
                let S_mat := leverageSampleDiag p_samp S_bits
                let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
                coarseTrialEst M mask Qtilde t.2.2.2.1 t.2.2.2.2 θ₁ i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hstep_i : coarseEst hr q θ₁ δ_samp (depth + 1) M mask ω i =
                  Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun j : Fin r ↦
                    let t := ω j
                    let bits := bernoulliOfUniform (fun _ ↦ q) t.1
                    let mask_j : Fin n → Bool := fun i' ↦ mask i' && bits i'
                    let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j t.2.1
                    let p_samp : Fin n → ℝ := fun i' ↦ leverageSampleProb τ_rec α_samp i'
                    let S_bits := bernoulliOfUniform p_samp t.2.2.1
                    let S_mat := leverageSampleDiag p_samp S_bits
                    let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
                    coarseTrialEst M mask Qtilde t.2.2.2.1 t.2.2.2.2 θ₁ i) := rfl
              rw [hstep_i]
              exact Finset.inf'_le (f := fun j : Fin r ↦
                let t := ω j
                let bits := bernoulliOfUniform (fun _ ↦ q) t.1
                let mask_j : Fin n → Bool := fun i' ↦ mask i' && bits i'
                let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j t.2.1
                let p_samp : Fin n → ℝ := fun i' ↦ leverageSampleProb τ_rec α_samp i'
                let S_bits := bernoulliOfUniform p_samp t.2.2.1
                let S_mat := leverageSampleDiag p_samp S_bits
                let Qtilde := (S_mat * maskRows M mask_j)ᵀ * (S_mat * maskRows M mask_j)
                coarseTrialEst M mask Qtilde t.2.2.2.1 t.2.2.2.2 θ₁ i) (Finset.mem_univ jstar)
          _ ≤ ∑ i : Fin n, 8 * (n : ℝ) ^ (2 * θ₁) *
                leverageScore (maskRows M₀
                  (Function.update (bernoulliOfUniform (fun _ ↦ q) (ω jstar).1) i true)) i :=
              Finset.sum_le_sum fun i _ ↦ (hAT' jstar).2.1 i
          _ = 8 * (n : ℝ) ^ (2 * θ₁) * ∑ i : Fin n,
                leverageScore (maskRows M₀
                  (Function.update (bernoulliOfUniform (fun _ ↦ q) (ω jstar).1) i true)) i := by
              rw [← Finset.mul_sum]
          _ ≤ 8 * (n : ℝ) ^ (2 * θ₁) * ((n : ℝ) ^ θ₁ * ((d : ℝ) / q)) :=
              mul_le_mul_of_nonneg_left hjstar (by positivity)
          _ = S_sum := by
              dsimp only [S_sum, q]
              rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
              have h1 : (n : ℝ) ^ (2 * θ₁) * ((n : ℝ) ^ θ₁ * ((d : ℝ) * (n : ℝ) ^ θ₀)) =
                  ((n : ℝ) ^ (2 * θ₁) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₀) * (d : ℝ) := by ring
              have hexp : 2 * θ₁ + θ₁ + θ₀ = θ₀ + 3 * θ₁ := by ring
              rw [mul_assoc, h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← mul_assoc, hexp]
      · have hac_n : (activeCount mask : ℝ) ≤ (n : ℝ) := by exact_mod_cast activeCount_le mask
        unfold coarseOps
        have hsum_ops :
            ((∑ j : Fin r,
              let trial := ω j
              let bits := bernoulliOfUniform (fun _ ↦ q) trial.1
              let mask_j : Fin n → Bool := fun i ↦ mask i && bits i
              let τ_rec := coarseEst hr q θ₁ δ_samp depth M mask_j trial.2.1
              let p_samp : Fin n → ℝ := fun i ↦ leverageSampleProb τ_rec α_samp i
              let S_bits := bernoulliOfUniform p_samp trial.2.2.1
              activeCount mask +
                coarseOps hr q θ₁ δ_samp depth M mask_j trial.2.1 +
                (2 * activeCount S_bits * d * d + 4 * d * d * d + 2 * d * d * k) +
                2 * activeCount mask * d * (k + 1) : ℕ) : ℝ) ≤
            (r : ℝ) * ((treeNodes r depth : ℝ) * nodeOps +
              ((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
                2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ))) := by
          rw [Nat.cast_sum]
          calc _ ≤ ∑ _j : Fin r,
                  ((treeNodes r depth : ℝ) * nodeOps +
                    ((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
                      2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 +
                      2 * (d : ℝ) ^ 2 * (k : ℝ))) :=
                Finset.sum_le_sum fun j _ ↦ (hAT' j).2.2
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have htree_eq : (treeNodes r (depth + 1) : ℝ) * nodeOps =
            nodeOps + (r : ℝ) * ((treeNodes r depth : ℝ) * nodeOps) := by
          simp only [treeNodes, Nat.cast_add, Nat.cast_one, Nat.cast_mul]; ring
        have hextra : (r : ℝ) * (activeCount mask : ℝ) ≤ (r : ℝ) * (n : ℝ) := by gcongr
        have hnode_ge :
            (r : ℝ) * (n : ℝ) + (r : ℝ) * ((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
              2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ)) ≤
            nodeOps := by
          dsimp only [nodeOps]
          have h0 : 0 ≤ 4 * leafRowMax * (d : ℝ) ^ 2 + (d : ℝ) ^ 3 := by positivity
          linarith
        rw [Nat.cast_add, Nat.cast_mul, htree_eq]
        linarith [hsum_ops, hextra, hnode_ge]
    exact le_trans (by linarith [hfail_bound]) (le_trans hinter_prob (measureReal_mono hsub_good))

/-- Branching factor `r(θ₁, p)` for the CLMMPS coarse leverage score estimator. -/
noncomputable def coarseBranch (θ₁ p : ℝ) : ℕ :=
  max 1 ⌈(p + 2) / θ₁⌉₊

/-- Recursion depth `L(θ₀)` for the CLMMPS coarse leverage score estimator. -/
noncomputable def coarseDepth (θ₀ : ℝ) : ℕ :=
  max 1 ⌈1 / θ₀⌉₊

/-- Small-`n` exact-fallback threshold depending only on `(θ₀, θ₁, p)`. -/
noncomputable def coarseThresh (θ₀ θ₁ p : ℝ) : ℕ :=
  max 2 (max (treeNodes (coarseBranch θ₁ p) (coarseDepth θ₀) * (3 * coarseBranch θ₁ p + 1))
    ⌈Real.exp (1 / blowUpConst θ₁ (p + 4))⌉₊)

/-- Unified coarse leverage score estimator on the static probability space
`CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀)`: uses exact
leverage scores below `coarseThresh θ₀ θ₁ p` and the recursive CLMMPS algorithm above it. -/
noncomputable def coarseAlgEst {n d : ℕ} (θ₀ θ₁ p : ℝ) (M : Matrix (Fin n) (Fin d) ℝ)
    (ω : CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀)) :
    Fin n → ℝ :=
  if n < coarseThresh θ₀ θ₁ p then fun i ↦ leverageScore M i
  else coarseEst (le_max_left 1 _) ((n : ℝ) ^ (-θ₀)) θ₁ ((n : ℝ) ^ (-(p + 3)))
    (coarseDepth θ₀) M (fun _ ↦ true) ω

/-- Arithmetic operation counter for `coarseAlgEst`. -/
noncomputable def coarseAlgOps {n d : ℕ} (θ₀ θ₁ p : ℝ) (M : Matrix (Fin n) (Fin d) ℝ)
    (ω : CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀)) : ℕ :=
  if n < coarseThresh θ₀ θ₁ p then 4 * n * d * d + d * d * d
  else coarseOps (le_max_left 1 _) ((n : ℝ) ^ (-θ₀)) θ₁ ((n : ℝ) ^ (-(p + 3)))
    (coarseDepth θ₀) M (fun _ ↦ true) ω

theorem measurable_coarseAlgEst_joint {n d : ℕ} (θ₀ θ₁ p : ℝ) :
    Measurable (fun x : Matrix (Fin n) (Fin d) ℝ ×
        CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀) ↦
      coarseAlgEst θ₀ θ₁ p x.1 x.2) := by
  by_cases h : n < coarseThresh θ₀ θ₁ p
  · have heq : (fun x : Matrix (Fin n) (Fin d) ℝ ×
        CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀) ↦
        coarseAlgEst θ₀ θ₁ p x.1 x.2) =
        fun x ↦ fun i ↦ leverageScore (maskRows x.1 (fun _ ↦ true)) i := by
      funext ⟨M, ω⟩; unfold coarseAlgEst; simp only [h, ↓reduceIte]
      funext i; congr 1; ext r c; simp [maskRows_apply]
    rw [heq]
    exact (measurable_leverageScore_maskRows (fun _ ↦ true)).comp measurable_fst
  · have heq : (fun x : Matrix (Fin n) (Fin d) ℝ ×
        CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀) ↦
        coarseAlgEst θ₀ θ₁ p x.1 x.2) =
        fun x ↦ coarseEst (le_max_left 1 _) ((n : ℝ) ^ (-θ₀)) θ₁ ((n : ℝ) ^ (-(p + 3)))
          (coarseDepth θ₀) x.1 (fun _ ↦ true) x.2 := by
      funext ⟨M, ω⟩; unfold coarseAlgEst; simp [h]
    rw [heq]
    exact (measurable_coarseEst_and_ops_joint (le_max_left 1 _) _ _ _ (coarseDepth θ₀) _).1

theorem measurable_coarseAlgOps_joint {n d : ℕ} (θ₀ θ₁ p : ℝ) :
    Measurable (fun x : Matrix (Fin n) (Fin d) ℝ ×
        CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀) ↦
      coarseAlgOps θ₀ θ₁ p x.1 x.2) := by
  by_cases h : n < coarseThresh θ₀ θ₁ p
  · have heq : (fun x : Matrix (Fin n) (Fin d) ℝ ×
        CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀) ↦
        coarseAlgOps θ₀ θ₁ p x.1 x.2) = fun _ ↦ 4 * n * d * d + d * d * d := by
      funext ⟨M, ω⟩; unfold coarseAlgOps; simp [h]
    rw [heq]; exact measurable_const
  · have heq : (fun x : Matrix (Fin n) (Fin d) ℝ ×
        CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀) ↦
        coarseAlgOps θ₀ θ₁ p x.1 x.2) =
        fun x ↦ coarseOps (le_max_left 1 _) ((n : ℝ) ^ (-θ₀)) θ₁ ((n : ℝ) ^ (-(p + 3)))
          (coarseDepth θ₀) x.1 (fun _ ↦ true) x.2 := by
      funext ⟨M, ω⟩; unfold coarseAlgOps; simp [h]
    rw [heq]
    exact (measurable_coarseEst_and_ops_joint (le_max_left 1 _) _ _ _ (coarseDepth θ₀) _).2

theorem measurable_coarseAlgEst {n d : ℕ} (θ₀ θ₁ p : ℝ) (M : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (coarseAlgEst θ₀ θ₁ p M) :=
  (measurable_coarseAlgEst_joint θ₀ θ₁ p).comp (measurable_const.prodMk measurable_id)

theorem measurable_coarseAlgOps {n d : ℕ} (θ₀ θ₁ p : ℝ) (M : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (coarseAlgOps θ₀ θ₁ p M) :=
  (measurable_coarseAlgOps_joint θ₀ θ₁ p).comp (measurable_const.prodMk measurable_id)

theorem coarseAlgEst_nonneg {n d : ℕ} (θ₀ θ₁ p : ℝ) (M : Matrix (Fin n) (Fin d) ℝ)
    (ω : CoarseSpace n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀))
    (i : Fin n) : 0 ≤ coarseAlgEst θ₀ θ₁ p M ω i := by
  unfold coarseAlgEst
  split_ifs
  · exact leverageScore_nonneg M i
  · exact coarseEst_nonneg _ _ _ _ _ _ _ _ _

/-- **Main Coarse Leverage Score Theorem (LMP 2013 / CLMMPS 2015, cited at `main.tex:377, 547`)**:
For any fixed constants `θ₀ > 0`, `θ₁ > 0`, and `p ≥ 1`, there exists a constant `C > 0`
(depending only on `θ₀, θ₁, p`) such that for all `n ≥ 2`, `1 ≤ d ≤ n`, and any matrix
`M : Matrix (Fin n) (Fin d) ℝ`, on the static product probability space
`coarseMeasure n d (coarseBranch θ₁ p) (blowUpDof θ₁ (p + 4)) (coarseDepth θ₀)`, with probability
at least `1 - n^{-p}`, `coarseAlgEst θ₀ θ₁ p M ω` satisfies:
1. `leverageScore M i ≤ τ i` for every `i : Fin n`,
2. `∑ i, τ i ≤ 8 * n^{θ₀ + 3 θ₁} * d`, and
3. `(coarseAlgOps θ₀ θ₁ p M ω : ℝ) ≤ C * (n * d + n^{θ₀ + 3 θ₁} * d^3 * log n)`
   (zero `log n` factor on the leading `n * d` term). -/
theorem coarse_leverage_scores {θ₀ θ₁ p : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (_hn : 2 ≤ n) (_hd : 1 ≤ d) (_hdn : d ≤ n)
      (M : Matrix (Fin n) (Fin d) ℝ),
      let r := coarseBranch θ₁ p
      let k := blowUpDof θ₁ (p + 4)
      let L := coarseDepth θ₀
      let μ := coarseMeasure n d r k L
      IsProbabilityMeasure μ ∧
      1 - (n : ℝ) ^ (-p) ≤ μ.real {ω |
        (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ p M ω i) ∧
        (∑ i : Fin n, coarseAlgEst θ₀ θ₁ p M ω i ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
        (coarseAlgOps θ₀ θ₁ p M ω : ℝ) ≤
          C * ((n : ℝ) * (d : ℝ) + (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))} := by
  set r : ℕ := coarseBranch θ₁ p
  set k : ℕ := blowUpDof θ₁ (p + 4)
  set L : ℕ := coarseDepth θ₀
  set N0 : ℕ := coarseThresh θ₀ θ₁ p
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hL1 : 1 ≤ L := le_max_left 1 _
  -- Construct explicit constant `C` depending only on `(θ₀, θ₁, p)`.
  set C_leaf : ℝ := (2 : ℝ) ^ L * (2 + (L : ℝ) * (p + 3))
  set C_samp : ℝ := 16 * 96 * (p + 6) + (p + 5)
  set C_node : ℝ :=
    4 * C_leaf + 2 + (r : ℝ) * (2 + 2 * ((k : ℝ) + 1) + 2 * C_samp + 8 + 4 * (k : ℝ))
  set C_big : ℝ := max (2 * (4 * (N0 : ℝ) + 1)) ((treeNodes r L : ℝ) * C_node * 4) + 1
  have hC_pos : 0 < C_big := by
    have : 0 ≤ max (2 * (4 * (N0 : ℝ) + 1)) ((treeNodes r L : ℝ) * C_node * 4) := by
      refine le_trans ?_ (le_max_left _ _); positivity
    linarith
  refine ⟨C_big, hC_pos, ?_⟩
  intro n d hn hd hdn M
  dsimp only
  set μ := coarseMeasure n d r k L
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_coarseMeasure n d r k L
  refine ⟨hprob, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h1 hn2)
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) := Real.one_le_rpow hn1 (by linarith)
  by_cases hsmall : n < N0
  · have hgood : ∀ ω : CoarseSpace n d r k L,
        (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ p M ω i) ∧
        (∑ i : Fin n, coarseAlgEst θ₀ θ₁ p M ω i ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
        (coarseAlgOps θ₀ θ₁ p M ω : ℝ) ≤
          C_big * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
      intro ω
      have hest : coarseAlgEst θ₀ θ₁ p M ω = fun i ↦ leverageScore M i := by
        unfold coarseAlgEst; exact ite_eq_left hsmall
      have hops : coarseAlgOps θ₀ θ₁ p M ω = 4 * n * d * d + d * d * d := by
        unfold coarseAlgOps; exact ite_eq_left hsmall
      rw [hest, hops]
      refine ⟨fun _ ↦ le_refl _, ?_, ?_⟩
      · calc ∑ i : Fin n, leverageScore M i ≤ (d : ℝ) := sum_leverageScore_le M
          _ ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) := by nlinarith
      · have hn_le : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hsmall.le
        have h1 : ((4 * n * d * d + d * d * d : ℕ) : ℝ) ≤ (4 * (N0 : ℝ) + 1) * (d : ℝ) ^ 3 := by
          push_cast
          have hd2_le : (d : ℝ) * (d : ℝ) ≤ (d : ℝ) ^ 3 := by
            calc (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 * 1 := by ring
              _ ≤ (d : ℝ) ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
              _ = (d : ℝ) ^ 3 := by ring
          have hnd2 : (n : ℝ) * (d : ℝ) * (d : ℝ) ≤ (N0 : ℝ) * (d : ℝ) ^ 3 := by
            calc (n : ℝ) * (d : ℝ) * (d : ℝ) = (n : ℝ) * ((d : ℝ) * (d : ℝ)) := by ring
              _ ≤ (N0 : ℝ) * (d : ℝ) ^ 3 := mul_le_mul hn_le hd2_le (by positivity) (by positivity)
          linarith [show (d : ℝ) * (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 3 by ring]
        have h2 : (d : ℝ) ^ 3 ≤ 2 * ((n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
          have hmul : (1 : ℝ) ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (2 * Real.log (n : ℝ)) :=
            one_le_mul_of_one_le_of_one_le hpow_ge1 (by linarith)
          have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (d : ℝ) ^ 3 by positivity)
          linarith
        have hC_ge : 2 * (4 * (N0 : ℝ) + 1) ≤ C_big := by
          dsimp only [C_big]
          linarith [le_max_left (2 * (4 * (N0 : ℝ) + 1)) ((treeNodes r L : ℝ) * C_node * 4)]
        have hnd0 : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
        have hterm0 : 0 ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ) := by positivity
        calc ((4 * n * d * d + d * d * d : ℕ) : ℝ)
            ≤ (4 * (N0 : ℝ) + 1) * (d : ℝ) ^ 3 := h1
          _ ≤ (4 * (N0 : ℝ) + 1) *
              (2 * ((n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * (4 * (N0 : ℝ) + 1) *
              ((n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
              ring
          _ ≤ C_big * ((n : ℝ) * (d : ℝ) +
                (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
              have ha := mul_le_mul_of_nonneg_right hC_ge hterm0
              have hb := mul_le_mul_of_nonneg_left (show (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 *
                Real.log (n : ℝ) ≤ (n : ℝ) * (d : ℝ) +
                  (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ) by linarith) hC_pos.le
              linarith
    have huniv : {ω : CoarseSpace n d r k L |
        (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ p M ω i) ∧
        (∑ i : Fin n, coarseAlgEst θ₀ θ₁ p M ω i ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
        (coarseAlgOps θ₀ θ₁ p M ω : ℝ) ≤
          C_big * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))} = Set.univ := by
      ext ω; simp [hgood ω]
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    have : 0 ≤ (n : ℝ) ^ (-p) := Real.rpow_nonneg hn_pos.le _
    linarith
  · push Not at hsmall
    have hr_ge : (p + 2) / θ₁ ≤ (r : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have hL_ge : 1 / θ₀ ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have h1_le : (1 : ℝ) ≤ blowUpConst θ₁ (p + 4) * Real.log (n : ℝ) := by
      have hc_pos : 0 < blowUpConst θ₁ (p + 4) := blowUpConst_pos θ₁ (p + 4)
      have hexp_le : Real.exp (1 / blowUpConst θ₁ (p + 4)) ≤ (n : ℝ) := by
        have h1 : (⌈Real.exp (1 / blowUpConst θ₁ (p + 4))⌉₊ : ℝ) ≤ (n : ℝ) := by
          have hnat : ⌈Real.exp (1 / blowUpConst θ₁ (p + 4))⌉₊ ≤ n :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsmall
          exact_mod_cast hnat
        exact le_trans (Nat.le_ceil _) h1
      have hlog_ge : 1 / blowUpConst θ₁ (p + 4) ≤ Real.log (n : ℝ) := by
        calc 1 / blowUpConst θ₁ (p + 4) = Real.log (Real.exp (1 / blowUpConst θ₁ (p + 4))) :=
              (Real.log_exp _).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
      exact (div_le_iff₀' hc_pos).mp hlog_ge
    have hrec := coarse_recursion_guarantee (n := n) (d := d) (r := r) (L := L) hn hd hr1
      hθ₀ hθ₁ hp hr_ge h1_le L (le_refl L) M (fun _ ↦ true)
    have hcard_top : (activeCount (fun _ : Fin n ↦ true) : ℝ) ≤
        levelRowBudget n ((n : ℝ) ^ (-θ₀)) ((p + 3) * Real.log (n : ℝ)) L L := by
      rw [activeCount_const_true]; unfold levelRowBudget
      simp
    have hrec' := hrec hcard_top
    have hmask_top : maskRows M (fun _ : Fin n ↦ true) = M := by
      ext i c; simp [maskRows_apply]
    rw [hmask_top] at hrec'
    -- Bound failure probability `≤ n^{-p}`.
    have hfail_le : (treeNodes r L : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2)) ≤
        (n : ℝ) ^ (-p) := by
      have hnt : ((treeNodes r L * (3 * r + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hnat : treeNodes r L * (3 * r + 1) ≤ n :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsmall
        exact_mod_cast hnat
      push_cast at hnt
      have h1 : (treeNodes r L : ℝ) * (3 * (r : ℝ) + 1) * (n : ℝ) ^ (-(p + 2)) ≤
          (n : ℝ) * (n : ℝ) ^ (-(p + 2)) :=
        mul_le_mul_of_nonneg_right hnt (Real.rpow_nonneg hn_pos.le _)
      have h2 : (n : ℝ) * (n : ℝ) ^ (-(p + 2)) = (n : ℝ) ^ (-(p + 1)) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(p + 2))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p + 2)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(p + 2)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(p + 1)) := by congr 1; ring
      have h3 : (n : ℝ) ^ (-(p + 1)) ≤ (n : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      linarith
    -- Bound `(treeNodes r L) * nodeOps ≤ C_big * (n * d + n^{θ₀ + 3 θ₁} * d^3 * log n)`.
    set q : ℝ := (n : ℝ) ^ (-θ₀)
    set δ_samp : ℝ := (n : ℝ) ^ (-(p + 3))
    set T_log : ℝ := (p + 3) * Real.log (n : ℝ)
    set S_sum : ℝ := 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)
    set α_samp : ℝ := leverageSampleAlpha d (1 / 2) (δ_samp / 2)
    set leafRowMax : ℝ := levelRowBudget n q T_log L 0
    set sampRowMax : ℝ := 2 * S_sum / α_samp + Real.log (2 / δ_samp)
    have hq0 : 0 < q := Real.rpow_pos_of_pos hn_pos _
    have hq1 : q ≤ 1 := by
      calc q = (n : ℝ) ^ (-θ₀) := rfl
        _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hleaf_le : leafRowMax ≤ C_leaf * Real.log (n : ℝ) := by
      dsimp only [leafRowMax, levelRowBudget]
      rw [Nat.sub_zero]
      have hqL : q ^ L * (n : ℝ) ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        calc (n : ℝ) ^ (-θ₀ * (L : ℝ)) * (n : ℝ)
            = (n : ℝ) ^ (-θ₀ * (L : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (-θ₀ * (L : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
          _ ≤ (n : ℝ) ^ (0 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
              have : 1 ≤ θ₀ * (L : ℝ) := (div_le_iff₀ hθ₀).mp hL_ge |> fun h ↦ by linarith
              linarith
          _ = 1 := Real.rpow_zero _
      have hterm1 : (2 * q) ^ L * (n : ℝ) ≤ (2 : ℝ) ^ L * 2 * Real.log (n : ℝ) := by
        rw [mul_pow, mul_assoc]
        have h1 : (2 : ℝ) ^ L * (q ^ L * (n : ℝ)) ≤ (2 : ℝ) ^ L * 1 :=
          mul_le_mul_of_nonneg_left hqL (by positivity)
        have h2 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
        calc (2 : ℝ) ^ L * (q ^ L * (n : ℝ)) ≤ (2 : ℝ) ^ L * 1 := h1
          _ ≤ (2 : ℝ) ^ L * (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 : ℝ) ^ L * 2 * Real.log (n : ℝ) := by ring
      have hsum_q : ∑ j ∈ Finset.range L, (2 * q) ^ j ≤ (L : ℝ) * (2 : ℝ) ^ L := by
        calc ∑ j ∈ Finset.range L, (2 * q) ^ j
            ≤ ∑ _j ∈ Finset.range L, (2 : ℝ) ^ L := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjL : j ≤ L := (Finset.mem_range.mp hj).le
              calc (2 * q) ^ j ≤ (2 : ℝ) ^ j :=
                    pow_le_pow_left₀ (by positivity) (by linarith) j
                _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hjL
          _ = (L : ℝ) * (2 : ℝ) ^ L := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hterm2 : T_log * ∑ j ∈ Finset.range L, (2 * q) ^ j ≤
          (p + 3) * (L : ℝ) * (2 : ℝ) ^ L * Real.log (n : ℝ) := by
        dsimp only [T_log]
        have := mul_le_mul_of_nonneg_left hsum_q (show 0 ≤ (p + 3) * Real.log (n : ℝ) by positivity)
        linarith
      dsimp only [C_leaf]
      linarith
    have hsamp_le : sampRowMax ≤ C_samp * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (n : ℝ) := by
      have hlog_4d : Real.log (4 * (d : ℝ) / δ_samp) ≤ (p + 6) * Real.log (n : ℝ) := by
        have h4d_le : 4 * (d : ℝ) / δ_samp ≤ (n : ℝ) ^ (p + 6) := by
          dsimp only [δ_samp]
          rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
          have h4n : 4 * (d : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
            have h1 : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
              have : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) hn2 (by norm_num)
              have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
              linarith
            calc 4 * (d : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) :=
                  mul_le_mul h1 hdn_r (by positivity) (by positivity)
              _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((2 : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ (3 : ℝ) := by norm_num
          calc 4 * (d : ℝ) * (n : ℝ) ^ (p + 3) ≤ (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (p + 3) :=
                mul_le_mul_of_nonneg_right h4n (by positivity)
            _ = (n : ℝ) ^ (3 + (p + 3)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (p + 6) := by congr 1; ring
        calc Real.log (4 * (d : ℝ) / δ_samp) ≤ Real.log ((n : ℝ) ^ (p + 6)) :=
              Real.log_le_log (by positivity) h4d_le
          _ = (p + 6) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
      have hlog_2 : Real.log (2 / δ_samp) ≤ (p + 5) * Real.log (n : ℝ) := by
        have h2_le : 2 / δ_samp ≤ (n : ℝ) ^ (p + 5) := by
          dsimp only [δ_samp]
          rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
          calc 2 * (n : ℝ) ^ (p + 3) ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (p + 3) := by
                have h2n : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
                  have : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow (by norm_num) hn2 (by norm_num)
                  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
                  linarith
                exact mul_le_mul_of_nonneg_right h2n (by positivity)
            _ = (n : ℝ) ^ (2 + (p + 3)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (p + 5) := by congr 1; ring
        calc Real.log (2 / δ_samp) ≤ Real.log ((n : ℝ) ^ (p + 5)) :=
              Real.log_le_log (by positivity) h2_le
          _ = (p + 5) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
      have h1_α : 2 * S_sum / α_samp ≤ 16 * 96 * (p + 6) * (n : ℝ) ^ (θ₀ + 3 * θ₁) *
          (d : ℝ) * Real.log (n : ℝ) := by
        dsimp only [α_samp, S_sum]; rw [leverageSampleAlpha_eq]
        have hlog_pos : 0 < Real.log (4 * (d : ℝ) / δ_samp) := by
          refine Real.log_pos ?_
          rw [one_lt_div (Real.rpow_pos_of_pos hn_pos _)]
          have hδ1 : δ_samp < 1 := by
            dsimp only [δ_samp]
            calc (n : ℝ) ^ (-(p + 3)) < (n : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
              _ = 1 := Real.rpow_zero _
          linarith
        have harg : 2 * (d : ℝ) / (δ_samp / 2) = 4 * (d : ℝ) / δ_samp := by ring
        rw [harg]
        have hrew : 2 * (8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) /
            ((1 / 2 : ℝ) ^ 2 / (3 * Real.log (4 * (d : ℝ) / δ_samp))) =
            16 * 12 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (4 * (d : ℝ) / δ_samp) := by
          field_simp [hlog_pos.ne']; ring
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hlog_4d
          (show 0 ≤ 16 * 12 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) by positivity)
        have hle2 : 16 * 12 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * ((p + 6) * Real.log (n : ℝ)) ≤
            16 * 96 * (p + 6) * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (n : ℝ) := by
          have hnn : 0 ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * (p + 6) * Real.log (n : ℝ) := by
            positivity
          linarith
        linarith
      have h2_ge : (p + 5) * Real.log (n : ℝ) ≤
          (p + 5) * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) :=
          one_le_mul_of_one_le_of_one_le hpow_ge1 hd1
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p + 5) * Real.log (n : ℝ) by positivity)
        linarith
      dsimp only [sampRowMax, C_samp]
      linarith
    have hops_le :
        (treeNodes r L : ℝ) *
          (4 * leafRowMax * (d : ℝ) ^ 2 + (d : ℝ) ^ 3 +
            (r : ℝ) * (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
              2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ))) ≤
        C_big * ((n : ℝ) * (d : ℝ) + (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
      refine coarse_tree_ops_combine hn2 hd1 hlog2 hpow_ge1 (by positivity) (by positivity)
        (Nat.cast_nonneg _) hleaf_le hsamp_le ?_
      have h1 : (treeNodes r L : ℝ) * C_node ≤ (treeNodes r L : ℝ) * C_node * 4 := by
        have : 0 ≤ (treeNodes r L : ℝ) * C_node := by positivity
        linarith
      have h2 : (treeNodes r L : ℝ) * C_node * 4 ≤ C_big := by
        dsimp only [C_big]
        linarith [le_max_right (2 * (4 * (N0 : ℝ) + 1)) ((treeNodes r L : ℝ) * C_node * 4)]
      exact le_trans h1 h2
    have hsub : {ω : CoarseSpace n d r k L |
        (∀ i : Fin n, leverageScore M i ≤
          coarseEst hr1 q θ₁ δ_samp L M (fun _ ↦ true) ω i) ∧
        (∑ i : Fin n, coarseEst hr1 q θ₁ δ_samp L M (fun _ ↦ true) ω i ≤ S_sum) ∧
        (coarseOps hr1 q θ₁ δ_samp L M (fun _ ↦ true) ω : ℝ) ≤
          (treeNodes r L : ℝ) *
            (4 * leafRowMax * (d : ℝ) ^ 2 + (d : ℝ) ^ 3 +
              (r : ℝ) * (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
                2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ)))} ⊆
        {ω : CoarseSpace n d r k L |
          (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ p M ω i) ∧
          (∑ i : Fin n, coarseAlgEst θ₀ θ₁ p M ω i ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
          (coarseAlgOps θ₀ θ₁ p M ω : ℝ) ≤
            C_big * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))} := by
      intro ω ⟨h1, h2, h3⟩
      have hnot : ¬ (n < N0) := not_lt.mpr hsmall
      have hest : coarseAlgEst θ₀ θ₁ p M ω =
          coarseEst hr1 q θ₁ δ_samp L M (fun _ ↦ true) ω := by
        unfold coarseAlgEst; exact ite_eq_right hnot
      have hops : coarseAlgOps θ₀ θ₁ p M ω =
          coarseOps hr1 q θ₁ δ_samp L M (fun _ ↦ true) ω := by
        unfold coarseAlgOps; exact ite_eq_right hnot
      change (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ p M ω i) ∧
        (∑ i : Fin n, coarseAlgEst θ₀ θ₁ p M ω i ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
        (coarseAlgOps θ₀ θ₁ p M ω : ℝ) ≤
          C_big * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))
      rw [hest, hops]
      exact ⟨h1, h2, le_trans h3 hops_le⟩
    exact le_trans (by linarith [hfail_le]) (le_trans hrec' (measureReal_mono hsub))

end Papers.arxiv_2501_01801

end
