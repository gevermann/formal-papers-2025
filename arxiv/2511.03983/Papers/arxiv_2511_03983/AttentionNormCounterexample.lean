module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Menezes, Barbara Su, Xinze Feng,
   Yehya Farhat, Hamza Shili, Anastasios Kyrillidis, "TwIST: Rigging the Lottery in Transformers
   with Independent Subnetwork Training", arXiv:2511.03983 (v1),
   https://arxiv.org/abs/2511.03983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03983.AttentionCounterexamples

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample for Multi-Head Attention Norm Scaling (`arXiv:2511.03983v1`)

This module proves the exact refutation of `thm:attn_scale_factor` from Appendix A of
`arXiv:2511.03983v1` on the canonical product Gaussian probability space `AttnSample` under all
standing and local hypotheses (`IsGaussianEntries`, `IsMHAHeInit`, and weight-input independence).

## Main declarations

- `Papers.arxiv_2511_03983.attn_scale_factor_exact_gap_every_dim`: at `N = 2`, `H = 2`,
  `H' = 1`, `d_head = 1`, for every `d_model ≥ 1` and token `i : Fin 2`,
  `√(1 / 2) * E[‖(Y_attn)_i‖] - E[‖(Y'_attn)_i‖] ≥ (1 / 12000000000) * √d_model`.
- `Papers.arxiv_2511_03983.not_thm_attn_scale_factor_castLE` and
  `Papers.arxiv_2511_03983.not_thm_attn_scale_factor`: formal refutations of
  `thm:attn_scale_factor` (`submission.tex:931-945`) under all standing and local hypotheses.

## Source correspondence

- `submission.tex`: `thm:attn_scale_factor` (lines 931–945),
  `arXiv:2511.03983v1`.

## Formalization notes

- `thm:attn_scale_factor` (`submission.tex:931-945`) is false for `N = 2`, `H = 2`, `H' = 1`,
  `d_head = 1`, and every `d_model ≥ 1`: strict Jensen inequality on
  `√((A₀² + A₁²) / 2) - (|A₀| + |A₁|) / 2` produces a positive linear gap in `√d_model`
  because `A₀` and `A₁` have non-degenerate fluctuations with positive joint probability on
  `{|A₀| ≥ 1, |A₁| ≤ 1 / 5}`. See `Papers/arxiv-2511.03983/README.md`.
-/

public section

namespace Papers.arxiv_2511_03983

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped NNReal ENNReal

section AttnNormCounterexample

private noncomputable def attnQKVVar' (d_model : ℕ) : ℝ≥0 :=
  ⟨1 / (d_model : ℝ), by positivity⟩

private noncomputable def twoTokenHeadWeight {d_model : ℕ} (i : Fin 2) (h : Fin 2)
    (x₀ x₁ : Fin d_model → ℝ) (wR : Fin 2 × Fin 2 × Fin d_model → ℝ) (r : Fin 2) : ℝ :=
  attentionWeights (fullMask 2 2)
    (fun s (_ : Fin 1) ↦ ∑ k : Fin d_model, wR (h, 0, k) * (if s = i then x₀ k else x₁ k))
    (fun s (_ : Fin 1) ↦ ∑ k : Fin d_model, wR (h, 1, k) * (if s = i then x₀ k else x₁ k)) i r

private lemma twoTokenHeadWeight_nonneg {d_model : ℕ} (i h : Fin 2)
    (x₀ x₁ : Fin d_model → ℝ) (wR : Fin 2 × Fin 2 × Fin d_model → ℝ) (r : Fin 2) :
    0 ≤ twoTokenHeadWeight i h x₀ x₁ wR r := by
  dsimp only [twoTokenHeadWeight]
  exact attentionWeights_nonneg (fullMask 2 2) _ _ i r

private lemma twoTokenHeadWeight_sum {d_model : ℕ} (i h : Fin 2)
    (x₀ x₁ : Fin d_model → ℝ) (wR : Fin 2 × Fin 2 × Fin d_model → ℝ) :
    twoTokenHeadWeight i h x₀ x₁ wR i +
      twoTokenHeadWeight i h x₀ x₁ wR (if i = 0 then 1 else 0) = 1 := by
  let q : Fin 2 → Fin 1 → ℝ :=
    fun s _ ↦ ∑ k : Fin d_model, wR (h, 0, k) * (if s = i then x₀ k else x₁ k)
  let k : Fin 2 → Fin 1 → ℝ :=
    fun s _ ↦ ∑ k : Fin d_model, wR (h, 1, k) * (if s = i then x₀ k else x₁ k)
  change attentionWeights (fullMask 2 2) q k i i +
      attentionWeights (fullMask 2 2) q k i (if i = 0 then 1 else 0) = 1
  rw [← sum_fin2_eq_add_other i (attentionWeights (fullMask 2 2) q k i)]
  exact sum_univ_attentionWeights_eq_one q k (fullMask_nonempty (by decide : 0 < 2) i)

private lemma twoTokenHeadWeight_eq {d_model : ℕ} (i h r : Fin 2)
    (ω : AttnSample 2 2 d_model 1) :
    let i' : Fin 2 := if i = 0 then 1 else 0
    twoTokenHeadWeight i h (fun k ↦ ω.1 (i, k)) (fun k ↦ ω.1 (i', k))
        (fun p ↦ ω.2.1 (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2)) r =
      mhaTwoTokenWeight (attnSampleM 2 2 d_model 1 ω) h (attnSampleX ω) i r := by
  intro i'
  have hb := ((isZeroBiasMHA_iff _).mp
    (((isMHAHeInit_iff _ _).mp (isMHAHeInit_attnSampleM 2 2 d_model 1)).1 ω)).2 h
  have htok : ∀ s k, (if s = i then ω.1 (i, k) else ω.1 (i', k)) = attnSampleX ω s k := by
    intro s k
    fin_cases i <;> fin_cases s <;> simp [i', attnSampleX_apply]
  have hwq : (fun s (_ : Fin 1) ↦ ∑ k : Fin d_model,
      ω.2.1 (h, (0 : Fin 2).castLE (by decide : 2 ≤ 3), 0, k) *
        (if s = i then ω.1 (i, k) else ω.1 (i', k))) =
      fun s ↦ ((attnSampleM 2 2 d_model 1 ω).heads h).wq.eval (attnSampleX ω s) := by
    ext s a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, attnSampleM_wq_weight,
      hb.1, Pi.zero_apply, add_zero, htok]
    rfl
  have hwk : (fun s (_ : Fin 1) ↦ ∑ k : Fin d_model,
      ω.2.1 (h, (1 : Fin 2).castLE (by decide : 2 ≤ 3), 0, k) *
        (if s = i then ω.1 (i, k) else ω.1 (i', k))) =
      fun s ↦ ((attnSampleM 2 2 d_model 1 ω).heads h).wk.eval (attnSampleX ω s) := by
    ext s a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, attnSampleM_wk_weight,
      hb.2.1, Pi.zero_apply, add_zero, htok]
    rfl
  dsimp only [twoTokenHeadWeight]
  rw [mhaTwoTokenWeight_def, hwq, hwk]

private lemma twoTokenHeadWeight_measurable {d_model : ℕ} (i h r : Fin 2) :
    Measurable (fun p : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) ↦
      twoTokenHeadWeight i h p.1 p.2.1 p.2.2 r) := by
  let sc : ((Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin 2 × Fin 2 × Fin d_model → ℝ)) →
      Fin 2 → ℝ := fun p s ↦
    attentionScore 1
      (fun _ : Fin 1 ↦ ∑ k : Fin d_model, p.2.2 (h, 0, k) * p.1 k)
      (fun _ : Fin 1 ↦ ∑ k : Fin d_model, p.2.2 (h, 1, k) * (if s = i then p.1 k else p.2.1 k))
  have hsc : ∀ s : Fin 2, Measurable (fun p ↦ sc p s) := fun s ↦ by
    simp only [sc, attentionScore_def, Fin.sum_univ_one]
    refine (Measurable.mul ?_ ?_).div_const _
    · exact Finset.measurable_sum _ fun k _ ↦ by fun_prop
    · refine Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply (h, (1 : Fin 2), k)).comp
          (measurable_snd.comp measurable_snd)).mul ?_
      split_ifs <;> fun_prop
  have hrew : (fun p : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) ↦
      twoTokenHeadWeight i h p.1 p.2.1 p.2.2 r) =
      fun p ↦ Real.exp (sc p r) /
        (Real.exp (sc p i) + Real.exp (sc p (if i = 0 then 1 else 0))) := by
    ext p
    have hqi : (fun _ : Fin 1 ↦ ∑ k : Fin d_model,
        p.2.2 (h, 0, k) * (if i = i then p.1 k else p.2.1 k)) =
        fun _ : Fin 1 ↦ ∑ k : Fin d_model, p.2.2 (h, 0, k) * p.1 k := by
      simp only [↓reduceIte]
    dsimp only [twoTokenHeadWeight]
    rw [attentionWeights_of_mem _ _ _ _ (mem_fullMask i r), Finset.softmax_apply, fullMask_def,
      sum_fin2_eq_add_other i (fun s ↦ Real.exp (attentionScore 1 _ _)), hqi]
  rw [hrew]
  exact (hsc r).exp.div ((hsc i).exp.add (hsc _).exp)

private lemma measurable_twoTokenHeadWeight_comp {α : Type*} [MeasurableSpace α]
    {d_model : ℕ} (i h r : Fin 2)
    {f₁ f₂ : α → Fin d_model → ℝ} {f₃ : α → Fin 2 × Fin 2 × Fin d_model → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable (fun x ↦ twoTokenHeadWeight i h (f₁ x) (f₂ x) (f₃ x) r) := by
  have hcomp : (fun x ↦ twoTokenHeadWeight i h (f₁ x) (f₂ x) (f₃ x) r) =
      (fun p : (Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin 2 × Fin 2 × Fin d_model → ℝ) ↦
        twoTokenHeadWeight i h p.1 p.2.1 p.2.2 r) ∘ (fun x ↦ (f₁ x, f₂ x, f₃ x)) := rfl
  rw [hcomp]
  exact (twoTokenHeadWeight_measurable i h r).comp (hf₁.prodMk (hf₂.prodMk hf₃))

private lemma measurePreserving_attnNormProj {d_model : ℕ} (i : Fin 2) :
    let i' : Fin 2 := if i = 0 then 1 else 0
    let μX : Measure (Fin d_model → ℝ) := gaussianPi (Fin d_model) 1
    let μRest : Measure (Fin 2 × Fin 2 × Fin d_model → ℝ) :=
      gaussianPi (Fin 2 × Fin 2 × Fin d_model) (attnQKVVar' d_model)
    let μV : Measure (Fin d_model → ℝ) := gaussianPi (Fin d_model) (attnQKVVar' d_model)
    MeasurePreserving
      (fun ω : AttnSample 2 2 d_model 1 ↦
        (fun k ↦ ω.1 (i, k), fun k ↦ ω.1 (i', k),
          fun p : Fin 2 × Fin 2 × Fin d_model ↦
            ω.2.1 (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2),
          fun k ↦ ω.2.1 (0, 2, 0, k), fun k ↦ ω.2.1 (1, 2, 0, k)))
      (attnInitMeasure 2 2 d_model 1) (μX.prod (μX.prod (μRest.prod (μV.prod μV)))) := by
  intro i' μX μRest μV
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin 3 × Fin 1 × Fin d_model)
    ⟨1 / (d_model : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin 3 × Fin 1 × Fin d_model)
    (attnQKVVar' d_model)
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (2 * 1))
    ⟨1 / ((2 * 1 : ℕ) : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin 2 × Fin d_model) (attnQKVVar' d_model)
  have := isProbabilityMeasure_gaussianPi (Fin d_model) (attnQKVVar' d_model)
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin d_model) (attnQKVVar' d_model)
  have hmpX : MeasurePreserving
      (fun (x : Fin 2 × Fin d_model → ℝ) ↦ (fun k ↦ x (i, k), fun k ↦ x (i', k)))
      (gaussianPi (Fin 2 × Fin d_model) 1) (μX.prod μX) := by
    have he_inj : Function.Injective (fun k : Fin d_model ↦ (i, k)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hg_inj : Function.Injective (fun k : Fin d_model ↦ (i', k)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hdisj : Disjoint (Set.range fun k : Fin d_model ↦ (i, k))
        (Set.range fun k : Fin d_model ↦ (i', k)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
      exact other_fin2_ne i (Prod.ext_iff.mp hk₂).1.symm
    refine ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), ?_⟩
    rw [gaussianPi_def, TauCeti.Probability.infinitePi_map_pair_comp _ hg_inj hdisj,
      Measure.map_infinitePi_infinitePi_of_inj he_inj]
    simp only [μX, gaussianPi_def]
  have hmpW1 : MeasurePreserving
      (fun (w : Fin 2 × Fin 3 × Fin 1 × Fin d_model → ℝ) ↦
        (fun p : Fin 2 × Fin 2 × Fin d_model ↦
            w (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2),
          fun q : Fin 2 × Fin d_model ↦ w (q.1, 2, 0, q.2)))
      (gaussianPi (Fin 2 × Fin 3 × Fin 1 × Fin d_model) (attnQKVVar' d_model))
      (μRest.prod (gaussianPi (Fin 2 × Fin d_model) (attnQKVVar' d_model))) := by
    let e₁ : Fin 2 × Fin 2 × Fin d_model → Fin 2 × Fin 3 × Fin 1 × Fin d_model :=
      fun p ↦ (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2)
    let g₁ : Fin 2 × Fin d_model → Fin 2 × Fin 3 × Fin 1 × Fin d_model :=
      fun q ↦ (q.1, 2, 0, q.2)
    have he₁_inj : Function.Injective e₁ := fun p₁ p₂ h ↦ by
      dsimp only [e₁] at h
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      have h21 : p₁.2.1 = p₂.2.1 :=
        Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val (Prod.ext_iff.mp h2).1)
      have h22 := (Prod.ext_iff.mp (Prod.ext_iff.mp h2).2).2
      exact Prod.ext h1 (Prod.ext h21 h22)
    have hg₁_inj : Function.Injective g₁ := fun q₁ q₂ h ↦ by
      dsimp only [g₁] at h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      rcases Prod.ext_iff.mp h2 with ⟨_, h3⟩
      exact Prod.ext h1 (Prod.ext_iff.mp h3).2
    have hdisj₁ : Disjoint (Set.range e₁) (Set.range g₁) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      dsimp only [e₁, g₁] at hq
      have hc : (p.2.1.castLE (by decide : 2 ≤ 3) : Fin 3) = 2 :=
        (Prod.ext_iff.mp (Prod.ext_iff.mp hq).2).1.symm
      have hv := congrArg Fin.val hc
      simp only [Fin.val_castLE, Fin.val_two] at hv
      exact absurd hv p.2.1.isLt.ne
    refine ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), ?_⟩
    rw [gaussianPi_def, TauCeti.Probability.infinitePi_map_pair_comp _ hg₁_inj hdisj₁,
      Measure.map_infinitePi_infinitePi_of_inj he₁_inj]
    simp only [μRest, gaussianPi_def]
  have hmpW2 : MeasurePreserving
      (fun (u : Fin 2 × Fin d_model → ℝ) ↦ (fun k ↦ u (0, k), fun k ↦ u (1, k)))
      (gaussianPi (Fin 2 × Fin d_model) (attnQKVVar' d_model)) (μV.prod μV) := by
    have he₂_inj : Function.Injective (fun k : Fin d_model ↦ ((0 : Fin 2), k)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hg₂_inj : Function.Injective (fun k : Fin d_model ↦ ((1 : Fin 2), k)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hdisj₂ : Disjoint (Set.range fun k : Fin d_model ↦ ((0 : Fin 2), k))
        (Set.range fun k : Fin d_model ↦ ((1 : Fin 2), k)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
      have h10 : (1 : Fin 2) = 0 := (Prod.ext_iff.mp hk₂).1
      exact absurd h10 (by decide)
    refine ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), ?_⟩
    rw [gaussianPi_def, TauCeti.Probability.infinitePi_map_pair_comp _ hg₂_inj hdisj₂,
      Measure.map_infinitePi_infinitePi_of_inj he₂_inj]
    simp only [μV, gaussianPi_def]
  have hmpW := ((MeasurePreserving.id μRest).prod hmpW2).comp hmpW1
  have hmp_top : MeasurePreserving
      (fun ω : AttnSample 2 2 d_model 1 ↦ (ω.1, ω.2.1))
      (attnInitMeasure 2 2 d_model 1)
      ((gaussianPi (Fin 2 × Fin d_model) 1).prod
        (gaussianPi (Fin 2 × Fin 3 × Fin 1 × Fin d_model) (attnQKVVar' d_model))) := by
    rw [attnInitMeasure_def]
    exact (MeasurePreserving.id _).prod measurePreserving_fst
  exact (measurePreserving_prodAssoc μX μX (μRest.prod (μV.prod μV))).comp
    ((hmpX.prod hmpW).comp hmp_top)

private lemma twoTokenHead_var_bounds {d_model : ℕ} (hd_m : 0 < d_model) (i h : Fin 2)
    {x₀ x₁ : Fin d_model → ℝ}
    (hx₀ : (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, x₀ k ^ 2 ∧
      ∑ k : Fin d_model, x₀ k ^ 2 ≤ 16 * (d_model : ℝ))
    (hx₁ : (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, x₁ k ^ 2 ∧
      ∑ k : Fin d_model, x₁ k ^ 2 ≤ 16 * (d_model : ℝ) ∧
      0 ≤ ∑ k : Fin d_model, x₀ k * x₁ k)
    (wR : Fin 2 × Fin 2 × Fin d_model → ℝ) :
    let i' : Fin 2 := if i = 0 then 1 else 0
    let z : Fin d_model → ℝ := fun k ↦
      twoTokenHeadWeight i h x₀ x₁ wR i * x₀ k +
        twoTokenHeadWeight i h x₀ x₁ wR i' * x₁ k
    let v : ℝ := (attnQKVVar' d_model : ℝ) * ∑ k : Fin d_model, z k ^ 2
    (1 / 4 : ℝ) ≤ v ∧ v ≤ 16 := by
  intro i' z v
  let a := twoTokenHeadWeight i h x₀ x₁ wR i
  let b := twoTokenHeadWeight i h x₀ x₁ wR i'
  have ha_nn : 0 ≤ a := twoTokenHeadWeight_nonneg i h x₀ x₁ wR i
  have hb_nn : 0 ≤ b := twoTokenHeadWeight_nonneg i h x₀ x₁ wR i'
  have hab : a + b = 1 := twoTokenHeadWeight_sum i h x₀ x₁ wR
  have hexp : ∑ k : Fin d_model, z k ^ 2 =
      a ^ 2 * (∑ k : Fin d_model, x₀ k ^ 2) +
        2 * a * b * (∑ k : Fin d_model, x₀ k * x₁ k) +
        b ^ 2 * (∑ k : Fin d_model, x₁ k ^ 2) := by
    have hk : ∀ k : Fin d_model, z k ^ 2 =
        a ^ 2 * x₀ k ^ 2 + 2 * a * b * (x₀ k * x₁ k) + b ^ 2 * x₁ k ^ 2 := fun k ↦ by
      dsimp only [z, a, b]; ring
    simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_lo : (d_model : ℝ) / 4 ≤ ∑ k : Fin d_model, z k ^ 2 := by
    have hcross : 0 ≤ 2 * a * b * (∑ k : Fin d_model, x₀ k * x₁ k) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ha_nn) hb_nn) hx₁.2.2
    have hsq_half : (1 / 2 : ℝ) ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    rw [hexp]
    have h1 : a ^ 2 * ((d_model : ℝ) / 2) ≤ a ^ 2 * ∑ k : Fin d_model, x₀ k ^ 2 :=
      mul_le_mul_of_nonneg_left hx₀.1 (sq_nonneg a)
    have h2 : b ^ 2 * ((d_model : ℝ) / 2) ≤ b ^ 2 * ∑ k : Fin d_model, x₁ k ^ 2 :=
      mul_le_mul_of_nonneg_left hx₁.1 (sq_nonneg b)
    have hdm_nn : (0 : ℝ) ≤ d_model := Nat.cast_nonneg _
    nlinarith
  have hsum_hi : ∑ k : Fin d_model, z k ^ 2 ≤ 16 * (d_model : ℝ) := by
    have hpt : ∀ k : Fin d_model, z k ^ 2 ≤ a * x₀ k ^ 2 + b * x₁ k ^ 2 := fun k ↦ by
      have hid : a * x₀ k ^ 2 + b * x₁ k ^ 2 - z k ^ 2 = a * b * (x₀ k - x₁ k) ^ 2 := by
        dsimp only [z, a, b]
        calc
          a * x₀ k ^ 2 + b * x₁ k ^ 2 - (a * x₀ k + b * x₁ k) ^ 2
              = a * (a + b) * x₀ k ^ 2 + b * (a + b) * x₁ k ^ 2 - (a * x₀ k + b * x₁ k) ^ 2 := by
                rw [hab, mul_one, mul_one]
          _ = a * b * (x₀ k - x₁ k) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (x₀ k - x₁ k) ^ 2 :=
        mul_nonneg (mul_nonneg ha_nn hb_nn) (sq_nonneg _)
      linarith
    have hle : ∑ k : Fin d_model, z k ^ 2 ≤ ∑ k : Fin d_model, (a * x₀ k ^ 2 + b * x₁ k ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ hpt k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have h1 : a * ∑ k : Fin d_model, x₀ k ^ 2 ≤ a * (16 * (d_model : ℝ)) :=
      mul_le_mul_of_nonneg_left hx₀.2 ha_nn
    have h2 : b * ∑ k : Fin d_model, x₁ k ^ 2 ≤ b * (16 * (d_model : ℝ)) :=
      mul_le_mul_of_nonneg_left hx₁.2.1 hb_nn
    nlinarith
  have hdm_pos : (0 : ℝ) < d_model := Nat.cast_pos.mpr hd_m
  have hv_eq : v = (∑ k : Fin d_model, z k ^ 2) / (d_model : ℝ) := by
    change (1 / (d_model : ℝ)) * (∑ k : Fin d_model, z k ^ 2) = _
    ring
  rw [hv_eq, le_div_iff₀ hdm_pos, div_le_iff₀ hdm_pos]
  exact ⟨by linarith, by linarith⟩

private lemma attnNormEvent_prob_ge {d_model : ℕ} (hd_m : 0 < d_model) (i : Fin 2) :
    (1 / 46080000 : ℝ) ≤ (attnInitMeasure 2 2 d_model 1).real
      {ω | 1 ≤ |evalZeroBiasHead (mhaHeadWeights (attnSampleM 2 2 d_model 1 ω) 0)
            (attnSampleX ω) i 0| ∧
          |evalZeroBiasHead (mhaHeadWeights (attnSampleM 2 2 d_model 1 ω) 1)
            (attnSampleX ω) i 0| ≤ 1 / 5} := by
  let P := attnInitMeasure 2 2 d_model 1
  let M := attnSampleM 2 2 d_model 1
  let X := attnSampleX (H := 2) (N := 2) (d_model := d_model) (d_head := 1)
  let i' : Fin 2 := if i = 0 then 1 else 0
  let μX : Measure (Fin d_model → ℝ) := gaussianPi (Fin d_model) 1
  let μRest : Measure (Fin 2 × Fin 2 × Fin d_model → ℝ) :=
    gaussianPi (Fin 2 × Fin 2 × Fin d_model) (attnQKVVar' d_model)
  let μV : Measure (Fin d_model → ℝ) := gaussianPi (Fin d_model) (attnQKVVar' d_model)
  have := isProbabilityMeasure_gaussianPi (Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin 2 × Fin d_model) (attnQKVVar' d_model)
  have := isProbabilityMeasure_gaussianPi (Fin d_model) (attnQKVVar' d_model)
  let zVec : Fin 2 → (Fin d_model → ℝ) → (Fin d_model → ℝ) →
      (Fin 2 × Fin 2 × Fin d_model → ℝ) → Fin d_model → ℝ :=
    fun h x₀ x₁ wR k ↦
      twoTokenHeadWeight i h x₀ x₁ wR i * x₀ k +
        twoTokenHeadWeight i h x₀ x₁ wR i' * x₁ k
  let E_X0 : Set (Fin d_model → ℝ) :=
    {x₀ | (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, x₀ k ^ 2 ∧
      ∑ k : Fin d_model, x₀ k ^ 2 ≤ 16 * (d_model : ℝ)}
  let E_X1 : (Fin d_model → ℝ) → Set (Fin d_model → ℝ) := fun x₀ ↦
    {x₁ | (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, x₁ k ^ 2 ∧
      ∑ k : Fin d_model, x₁ k ^ 2 ≤ 16 * (d_model : ℝ) ∧
      0 ≤ ∑ k : Fin d_model, x₀ k * x₁ k}
  let E : Set ((Fin d_model → ℝ) × (Fin d_model → ℝ) ×
      (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ)) :=
    {z | (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, z.1 k ^ 2 ∧
      ∑ k : Fin d_model, z.1 k ^ 2 ≤ 16 * (d_model : ℝ) ∧
      (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, z.2.1 k ^ 2 ∧
      ∑ k : Fin d_model, z.2.1 k ^ 2 ≤ 16 * (d_model : ℝ) ∧
      0 ≤ ∑ k : Fin d_model, z.1 k * z.2.1 k ∧
      (1 : ℝ) ≤ |∑ k : Fin d_model, z.2.2.2.1 k * zVec 0 z.1 z.2.1 z.2.2.1 k| ∧
      |∑ k : Fin d_model, z.2.2.2.2 k * zVec 1 z.1 z.2.1 z.2.2.1 k| ≤ 1 / 5}
  have hEX0_meas : MeasurableSet E_X0 :=
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
      (measurable_pi_apply k).pow_const 2)).inter
      (measurableSet_le (Finset.measurable_sum _ fun k _ ↦
        (measurable_pi_apply k).pow_const 2) measurable_const)
  have hE_meas : MeasurableSet E := by
    have hm1 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
        ∑ k : Fin d_model, z.1 k ^ 2) :=
      Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp measurable_fst).pow_const 2
    have hm2 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
        ∑ k : Fin d_model, z.2.1 k ^ 2) :=
      Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).pow_const 2
    have hm3 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
        ∑ k : Fin d_model, z.1 k * z.2.1 k) :=
      Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_fst).mul
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
    have hm_wt : ∀ h r : Fin 2, Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
        twoTokenHeadWeight i h z.1 z.2.1 z.2.2.1 r) := fun h r ↦
      measurable_twoTokenHeadWeight_comp i h r measurable_fst
        (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hm_zVec : ∀ (h : Fin 2) (k : Fin d_model),
        Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
          zVec h z.1 z.2.1 z.2.2.1 k) := fun h k ↦
      ((hm_wt h i).mul ((measurable_pi_apply k).comp measurable_fst)).add
        ((hm_wt h i').mul ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))
    have hm4 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
        |∑ k : Fin d_model, z.2.2.2.1 k * zVec 0 z.1 z.2.1 z.2.2.1 k|) :=
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_fst.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul (hm_zVec 0 k))
    have hm5 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin 2 × Fin 2 × Fin d_model → ℝ) × (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
        |∑ k : Fin d_model, z.2.2.2.2 k * zVec 1 z.1 z.2.1 z.2.2.1 k|) :=
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul (hm_zVec 1 k))
    exact (measurableSet_le measurable_const hm1).inter
      ((measurableSet_le hm1 measurable_const).inter
        ((measurableSet_le measurable_const hm2).inter
          ((measurableSet_le hm2 measurable_const).inter
            ((measurableSet_le measurable_const hm3).inter
              ((measurableSet_le measurable_const hm4).inter
                (measurableSet_le hm5 measurable_const))))))
  have hV_indep : iIndepFun (fun k (v : Fin d_model → ℝ) ↦ v k) μV := by
    dsimp only [μV]; rw [gaussianPi_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hV_law : ∀ k : Fin d_model, HasLaw (fun v : Fin d_model → ℝ ↦ v k)
      (gaussianReal 0 (attnQKVVar' d_model)) μV := fun k ↦ by
    dsimp only [μV]; rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : Fin d_model ↦ gaussianReal 0 (attnQKVVar' d_model)) k).hasLaw
  have hE_prob : (1 / 46080000 : ℝ) ≤ (μX.prod (μX.prod (μRest.prod (μV.prod μV)))).real E := by
    have h1 := gaussianPi_norm_sq_le_16_and_ge_half_prob hd_m
    have hslice1 : ∀ x₀ ∈ E_X0, (1 / 96 : ℝ) * ((1 : ℝ) * ((1 / 200 : ℝ) * (1 / 50 : ℝ))) ≤
        (μX.prod (μRest.prod (μV.prod μV))).real {y | (x₀, y) ∈ E} := by
      intro x₀ hx₀
      have hEX1_meas : MeasurableSet (E_X1 x₀) :=
        (measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
          (measurable_pi_apply k).pow_const 2)).inter
          ((measurableSet_le (Finset.measurable_sum _ fun k _ ↦
            (measurable_pi_apply k).pow_const 2) measurable_const).inter
            (measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
              measurable_const.mul (measurable_pi_apply k))))
      have hE1_meas : MeasurableSet {y | (x₀, y) ∈ E} :=
        hE_meas.preimage (measurable_const.prodMk measurable_id)
      have h2 := dotProduct_nonneg_and_norm_prob_ge hd_m x₀
      refine prod_event_prob_ge hE1_meas hEX1_meas (by norm_num) (by norm_num) h2 ?_
      intro x₁ hx₁
      have hE2_meas : MeasurableSet {p | (x₀, x₁, p) ∈ E} :=
        hE1_meas.preimage (measurable_const.prodMk measurable_id)
      have huniv : (1 : ℝ) ≤ μRest.real Set.univ := by simp [measureReal_def, measure_univ]
      refine prod_event_prob_ge hE2_meas MeasurableSet.univ (by norm_num) (by norm_num) huniv ?_
      intro wR _
      have hE3_meas : MeasurableSet {q | (x₀, x₁, wR, q) ∈ E} :=
        hE2_meas.preimage (measurable_const.prodMk measurable_id)
      let v₀ : ℝ≥0 := ⟨(attnQKVVar' d_model : ℝ) * ∑ k, zVec 0 x₀ x₁ wR k ^ 2, by positivity⟩
      let v₁ : ℝ≥0 := ⟨(attnQKVVar' d_model : ℝ) * ∑ k, zVec 1 x₀ x₁ wR k ^ 2, by positivity⟩
      have hv₀ := twoTokenHead_var_bounds hd_m i 0 hx₀ hx₁ wR
      have hv₁ := twoTokenHead_var_bounds hd_m i 1 hx₀ hx₁ wR
      dsimp only at hv₀ hv₁
      have hv₀_pos : 0 < (v₀ : ℝ) := lt_of_lt_of_le (by norm_num) hv₀.1
      have hv₁_pos : 0 < (v₁ : ℝ) := lt_of_lt_of_le (by norm_num) hv₁.1
      let A₀_ev : Set (Fin d_model → ℝ) := {v | (1 : ℝ) ≤ |∑ k, v k * zVec 0 x₀ x₁ wR k|}
      have hA₀_meas : MeasurableSet A₀_ev := measurableSet_le measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          (measurable_pi_apply k).mul measurable_const))
      have hA₀_prob : (1 / 200 : ℝ) ≤ μV.real A₀_ev := by
        have hsum_law : HasLaw (fun v : Fin d_model → ℝ ↦ ∑ k, v k * zVec 0 x₀ x₁ wR k)
            (gaussianReal 0 v₀) μV :=
          hasLaw_sum_mul_const_gaussianReal hV_indep hV_law (zVec 0 x₀ x₁ wR)
        let G : (Fin d_model → ℝ) → ℝ := fun v ↦
          (Real.sqrt (v₀ : ℝ))⁻¹ * ∑ k, v k * zVec 0 x₀ x₁ wR k
        have hG_law : HasLaw G (gaussianReal 0 1) μV := by
          have hmul := gaussianReal_mul_const hsum_law (Real.sqrt (v₀ : ℝ))⁻¹
          have hvar : NNReal.mk (((Real.sqrt (v₀ : ℝ))⁻¹) ^ 2) (sq_nonneg _) * v₀ = 1 := by
            ext
            change ((Real.sqrt (v₀ : ℝ))⁻¹) ^ 2 * (v₀ : ℝ) = 1
            rw [inv_pow, Real.sq_sqrt hv₀_pos.le, inv_mul_cancel₀ hv₀_pos.ne']
          have hfn : (fun v ↦ (∑ k, v k * zVec 0 x₀ x₁ wR k) * (Real.sqrt (v₀ : ℝ))⁻¹) = G := by
            ext v; dsimp only [G]; ring
          simpa only [mul_zero, hvar, hfn] using hmul
        have htail := gaussianReal_abs_ge_two hG_law
        have hsub : {v | (2 : ℝ) ≤ |G v|} ⊆ A₀_ev := fun v hv ↦ by
          change (2 : ℝ) ≤ |G v| at hv
          change (1 : ℝ) ≤ |∑ k, v k * zVec 0 x₀ x₁ wR k|
          have hsqrt_pos : 0 < Real.sqrt (v₀ : ℝ) := Real.sqrt_pos.mpr hv₀_pos
          have hv₀_ge : (1 / 4 : ℝ) ≤ (v₀ : ℝ) := hv₀.1
          have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (v₀ : ℝ) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.sqrt_le_sqrt (by linarith)
          have hG_eq : |∑ k, v k * zVec 0 x₀ x₁ wR k| = Real.sqrt (v₀ : ℝ) * |G v| := by
            rw [show ∑ k, v k * zVec 0 x₀ x₁ wR k = Real.sqrt (v₀ : ℝ) * G v by
              dsimp only [G]; rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul],
              abs_mul, abs_of_pos hsqrt_pos]
          rw [hG_eq]; nlinarith
        exact htail.trans (measureReal_mono hsub (measure_ne_top μV _))
      refine prod_event_prob_ge hE3_meas hA₀_meas (by norm_num) (by norm_num) hA₀_prob ?_
      intro v₀_vec hv₀_vec
      have hA₁_prob : (1 / 50 : ℝ) ≤ μV.real {v | |∑ k, v k * zVec 1 x₀ x₁ wR k| ≤ 1 / 5} := by
        have hsum_law : HasLaw (fun v : Fin d_model → ℝ ↦ ∑ k, v k * zVec 1 x₀ x₁ wR k)
            (gaussianReal 0 v₁) μV :=
          hasLaw_sum_mul_const_gaussianReal hV_indep hV_law (zVec 1 x₀ x₁ wR)
        let G : (Fin d_model → ℝ) → ℝ := fun v ↦
          (Real.sqrt (v₁ : ℝ))⁻¹ * ∑ k, v k * zVec 1 x₀ x₁ wR k
        have hG_law : HasLaw G (gaussianReal 0 1) μV := by
          have hmul := gaussianReal_mul_const hsum_law (Real.sqrt (v₁ : ℝ))⁻¹
          have hvar : NNReal.mk (((Real.sqrt (v₁ : ℝ))⁻¹) ^ 2) (sq_nonneg _) * v₁ = 1 := by
            ext
            change ((Real.sqrt (v₁ : ℝ))⁻¹) ^ 2 * (v₁ : ℝ) = 1
            rw [inv_pow, Real.sq_sqrt hv₁_pos.le, inv_mul_cancel₀ hv₁_pos.ne']
          have hfn : (fun v ↦ (∑ k, v k * zVec 1 x₀ x₁ wR k) * (Real.sqrt (v₁ : ℝ))⁻¹) = G := by
            ext v; dsimp only [G]; ring
          simpa only [mul_zero, hvar, hfn] using hmul
        have htail := gaussianReal_abs_le_inv20 hG_law
        have hsub : {v | |G v| ≤ (1 / 20 : ℝ)} ⊆ {v | |∑ k, v k * zVec 1 x₀ x₁ wR k| ≤ 1 / 5} := by
          intro v hv
          change |G v| ≤ (1 / 20 : ℝ) at hv
          change |∑ k, v k * zVec 1 x₀ x₁ wR k| ≤ 1 / 5
          have hsqrt_pos : 0 < Real.sqrt (v₁ : ℝ) := Real.sqrt_pos.mpr hv₁_pos
          have hv₁_le : (v₁ : ℝ) ≤ 16 := hv₁.2
          have hsqrt_le : Real.sqrt (v₁ : ℝ) ≤ 4 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
            exact Real.sqrt_le_sqrt (by linarith)
          have hG_eq : |∑ k, v k * zVec 1 x₀ x₁ wR k| = Real.sqrt (v₁ : ℝ) * |G v| := by
            rw [show ∑ k, v k * zVec 1 x₀ x₁ wR k = Real.sqrt (v₁ : ℝ) * G v by
              dsimp only [G]; rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul],
              abs_mul, abs_of_pos hsqrt_pos]
          rw [hG_eq]; nlinarith [abs_nonneg (G v)]
        exact htail.trans (measureReal_mono hsub (measure_ne_top μV _))
      have hsub : {v | |∑ k, v k * zVec 1 x₀ x₁ wR k| ≤ 1 / 5} ⊆
          {v | (x₀, x₁, wR, v₀_vec, v) ∈ E} := fun v hv ↦
        ⟨hx₀.1, hx₀.2, hx₁.1, hx₁.2.1, hx₁.2.2, hv₀_vec, hv⟩
      exact hA₁_prob.trans (measureReal_mono hsub (measure_ne_top μV _))
    have htot := prod_event_prob_ge hE_meas hEX0_meas (by norm_num) (by norm_num) h1 hslice1
    linarith
  have hmp := measurePreserving_attnNormProj (d_model := d_model) i
  have hpre : P.real {ω | (fun ω ↦
        (fun k ↦ ω.1 (i, k), fun k ↦ ω.1 (i', k),
          fun p : Fin 2 × Fin 2 × Fin d_model ↦
            ω.2.1 (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2),
          fun k ↦ ω.2.1 (0, 2, 0, k), fun k ↦ ω.2.1 (1, 2, 0, k))) ω ∈ E} =
      (μX.prod (μX.prod (μRest.prod (μV.prod μV)))).real E :=
    hmp.measureReal_preimage hE_meas.nullMeasurableSet
  have hsub : {ω : AttnSample 2 2 d_model 1 | (fun ω ↦
        (fun k ↦ ω.1 (i, k), fun k ↦ ω.1 (i', k),
          fun p : Fin 2 × Fin 2 × Fin d_model ↦
            ω.2.1 (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2),
          fun k ↦ ω.2.1 (0, 2, 0, k), fun k ↦ ω.2.1 (1, 2, 0, k))) ω ∈ E} ⊆
      {ω | 1 ≤ |evalZeroBiasHead (mhaHeadWeights (M ω) 0) (X ω) i 0| ∧
        |evalZeroBiasHead (mhaHeadWeights (M ω) 1) (X ω) i 0| ≤ 1 / 5} := by
    rintro ω ⟨_, _, _, _, _, h0, h1⟩
    have hzero := ((isMHAHeInit_iff P M).mp (isMHAHeInit_attnSampleM 2 2 d_model 1)).1 ω
    have hev : ∀ h : Fin 2, evalZeroBiasHead (mhaHeadWeights (M ω) h) (X ω) i 0 =
        ∑ k : Fin d_model, ω.2.1 (h, 2, 0, k) *
          zVec h (fun k ↦ ω.1 (i, k)) (fun k ↦ ω.1 (i', k))
            (fun p ↦ ω.2.1 (p.1, p.2.1.castLE (by decide : 2 ≤ 3), 0, p.2.2)) k := fun h ↦ by
      rw [evalZeroBiasHead_twoTokens hzero h (X ω) i 0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [attnSampleM_wv_weight]
      congr 1
      dsimp only [X, M, i', zVec]
      rw [twoTokenHeadWeight_eq i h i ω, twoTokenHeadWeight_eq i h (if i = 0 then 1 else 0) ω,
        attnSampleX_apply, attnSampleX_apply]
    exact ⟨by simpa only [← hev 0] using h0, by simpa only [← hev 1] using h1⟩
  exact hE_prob.trans (hpre.symm.trans_le (measureReal_mono hsub (measure_ne_top P _)))

/-- Exact quantitative gap for `thm:attn_scale_factor` at `N = 2`, `H = 2`, `H' = 1`, `d_head = 1`,
valid for every model dimension `d_model ≥ 1` and token `i : Fin 2`. -/
theorem attn_scale_factor_exact_gap_every_dim {d_model : ℕ} (hd_m : 0 < d_model) (i : Fin 2) :
    (1 / 12000000000 : ℝ) * Real.sqrt (d_model : ℝ) ≤
      Real.sqrt ((1 : ℝ) / 2) *
        ∫ ω, ‖WithLp.toLp 2 ((attnSampleM 2 2 d_model 1 ω).eval
          (fullMask 2 2) (attnSampleX ω) (attnSampleX ω) i)‖ ∂(attnInitMeasure 2 2 d_model 1) -
      ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (attnSampleM 2 2 d_model 1 ω)
          (Fin.castLEEmb (by decide : 1 ≤ 2))).eval
          (fullMask 2 2) (attnSampleX ω) (attnSampleX ω) i)‖ ∂(attnInitMeasure 2 2 d_model 1) := by
  let P := attnInitMeasure 2 2 d_model 1
  let M := attnSampleM 2 2 d_model 1
  let X := attnSampleX (H := 2) (N := 2) (d_model := d_model) (d_head := 1)
  let ι : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide : 1 ≤ 2)
  have hM := isMHAHeInit_attnSampleM 2 2 d_model 1
  have hX := isGaussianEntries_attnSampleX 2 2 d_model 1
  have hM' := (isMHAHeInit_iff P M).mp hM
  have hx_mem : ∀ r k, MemLp (fun ω ↦ X ω r k) 2 P :=
    fun r k ↦ memLp_gaussian_entry hX r k 2 (by simp)
  have hind := indepFun_attnSampleM_x 2 2 d_model 1
  let A₀ : AttnSample 2 2 d_model 1 → ℝ :=
    fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) 0) (X ω) i 0
  let A₁ : AttnSample 2 2 d_model 1 → ℝ :=
    fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) 1) (X ω) i 0
  let C : AttnSample 2 2 d_model 1 → Fin d_model → Fin 2 → ℝ :=
    fun ω k r ↦ (M ω).wo.weight k (finProdFinEquiv (r, (0 : Fin 1)))
  have hA₀_mem : MemLp A₀ 2 P := evalZeroBiasHead_memLp_two (by decide : 0 < 2) hM hx_mem hind 0 i 0
  have hA₁_mem : MemLp A₁ 2 P := evalZeroBiasHead_memLp_two (by decide : 0 < 2) hM hx_mem hind 1 i 0
  have hC_gauss : IsGaussianEntries P C ⟨1 / 2, by norm_num⟩ := by
    have hWo := (isGaussianEntries_iff P _ _).mp hM'.2.2.2.1
    have hv : (⟨1 / ((2 * 1 : ℕ) : ℝ), by positivity⟩ : ℝ≥0) = ⟨1 / 2, by norm_num⟩ := by
      ext; norm_num
    rw [hv] at hWo
    let g : Fin d_model × Fin 2 → Fin d_model × Fin (2 * 1) :=
      fun q ↦ (q.1, finProdFinEquiv (q.2, (0 : Fin 1)))
    have hg_inj : Function.Injective g := fun q₁ q₂ h ↦
      Prod.ext (Prod.ext_iff.mp h).1
        (Prod.ext_iff.mp (finProdFinEquiv.injective (Prod.ext_iff.mp h).2)).1
    refine (isGaussianEntries_iff P C _).mpr ⟨?_, fun k r ↦ ?_⟩
    · simpa only [Function.comp_def, g, C, mhaWoWeights_def] using hWo.1.precomp hg_inj
    · simpa only [C, mhaWoWeights_def] using hWo.2 k (finProdFinEquiv (r, (0 : Fin 1)))
  have hind_pair : IndepFun (fun ω ↦ (A₀ ω, A₁ ω)) C P := by
    have hx_meas : AEMeasurable X P := aemeasurable_pi_iff.mpr fun r ↦
      aemeasurable_pi_iff.mpr fun k ↦ (hx_mem r k).aestronglyMeasurable.aemeasurable
    have hHeads_meas : AEMeasurable (fun ω h ↦ mhaHeadWeights (M ω) h) P := by
      refine aemeasurable_pi_iff.mpr fun h ↦ ?_
      have hproj := (hM'.2.2.1 h).2
      have h0 : AEMeasurable (fun ω ↦ (mhaHeadWeights (M ω) h).1) P := by
        simpa only [mhaHeadProj_zero] using aemeasurable_of_isGaussianEntries (hproj 0)
      have h1 : AEMeasurable (fun ω ↦ (mhaHeadWeights (M ω) h).2.1) P := by
        simpa only [mhaHeadProj_one] using aemeasurable_of_isGaussianEntries (hproj 1)
      have h2 : AEMeasurable (fun ω ↦ (mhaHeadWeights (M ω) h).2.2) P := by
        simpa only [mhaHeadProj_two] using aemeasurable_of_isGaussianEntries (hproj 2)
      exact h0.prodMk (h1.prodMk h2)
    have hind_top : IndepFun (fun ω ↦ (X ω, fun h ↦ mhaHeadWeights (M ω) h))
        (fun ω ↦ mhaWoWeights (M ω)) P := by
      have hind' : IndepFun X (fun ω ↦ (fun h ↦ mhaHeadWeights (M ω) h, mhaWoWeights (M ω))) P := by
        simpa only [mhaWeightPair_def] using hind.symm
      exact indepFun_prod_left_of_indepFun_prod_right hx_meas hHeads_meas
        (aemeasurable_of_isGaussianEntries hM'.2.2.2.1) hind' hM'.2.2.2.2
    have hφ : Measurable (fun q : (Fin 2 → Fin d_model → ℝ) ×
        (Fin 2 → (Fin 1 → Fin d_model → ℝ) × (Fin 1 → Fin d_model → ℝ) ×
          (Fin 1 → Fin d_model → ℝ)) ↦
        (evalZeroBiasHead (q.2 0) q.1 i 0, evalZeroBiasHead (q.2 1) q.1 i 0)) := by
      have hev := measurable_evalZeroBiasHead (N := 2) (d_model := d_model) (d_k := 1) (d_v := 1)
        (by decide : 0 < 2)
      have harg0 : Measurable (fun q : (Fin 2 → Fin d_model → ℝ) ×
          (Fin 2 → (Fin 1 → Fin d_model → ℝ) × (Fin 1 → Fin d_model → ℝ) ×
            (Fin 1 → Fin d_model → ℝ)) ↦ (q.2 0, q.1)) :=
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd).prodMk measurable_fst
      have harg1 : Measurable (fun q : (Fin 2 → Fin d_model → ℝ) ×
          (Fin 2 → (Fin 1 → Fin d_model → ℝ) × (Fin 1 → Fin d_model → ℝ) ×
            (Fin 1 → Fin d_model → ℝ)) ↦ (q.2 1, q.1)) :=
        ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd).prodMk measurable_fst
      have h0 : Measurable (fun q : (Fin 2 → Fin d_model → ℝ) ×
          (Fin 2 → (Fin 1 → Fin d_model → ℝ) × (Fin 1 → Fin d_model → ℝ) ×
            (Fin 1 → Fin d_model → ℝ)) ↦ evalZeroBiasHead (q.2 0) q.1 i 0) :=
        ((measurable_pi_apply (0 : Fin 1)).comp ((measurable_pi_apply i).comp hev)).comp harg0
      have h1 : Measurable (fun q : (Fin 2 → Fin d_model → ℝ) ×
          (Fin 2 → (Fin 1 → Fin d_model → ℝ) × (Fin 1 → Fin d_model → ℝ) ×
            (Fin 1 → Fin d_model → ℝ)) ↦ evalZeroBiasHead (q.2 1) q.1 i 0) :=
        ((measurable_pi_apply (0 : Fin 1)).comp ((measurable_pi_apply i).comp hev)).comp harg1
      exact h0.prodMk h1
    have hψ : Measurable (fun Wo : Fin d_model → Fin (2 * 1) → ℝ ↦
        fun (k : Fin d_model) (r : Fin 2) ↦ Wo k (finProdFinEquiv (r, (0 : Fin 1)))) := by
      fun_prop
    simpa only [Function.comp_def, A₀, A₁, C, mhaWoWeights_def] using hind_top.comp hφ hψ
  have hind_A₀ : IndepFun A₀ C P := hind_pair.comp measurable_fst measurable_id
  have hfull_eq : (fun ω ↦ ‖WithLp.toLp 2 ((M ω).eval (fullMask 2 2) (X ω) (X ω) i)‖) =
      fun ω ↦ ‖WithLp.toLp 2 (fun k : Fin d_model ↦ A₀ ω * C ω k 0 + A₁ ω * C ω k 1)‖ := by
    ext ω
    congr 2
    ext k
    let ι_id : Fin 2 ↪ Fin 2 := (Equiv.refl (Fin 2)).toEmbedding
    have hMid : mhaSubnet (M ω) ι_id = M ω := by
      ext <;> simp only [mhaSubnet_heads, mhaSubnet_wo_weight, mhaSubnet_wo_bias,
        Equiv.coe_toEmbedding, Equiv.refl_apply, Prod.mk.eta, Equiv.apply_symm_apply, ι_id]
    rw [← hMid, mhaSubnet_eval_eq_sum (hM'.1 ω) ι_id (X ω) i k,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Equiv.coe_toEmbedding, Equiv.refl_apply, ι_id,
      Fin.sum_univ_two, Fin.sum_univ_one]
    dsimp only [A₀, A₁, C]
    ring
  have hsub_eq : (fun ω ↦ ‖WithLp.toLp 2 ((mhaSubnet (M ω) ι).eval (fullMask 2 2)
        (X ω) (X ω) i)‖) =
      fun ω ↦ ‖WithLp.toLp 2 (fun k : Fin d_model ↦ A₀ ω * C ω k 0)‖ := by
    ext ω
    congr 2
    ext k
    rw [mhaSubnet_eval_eq_sum (hM'.1 ω) ι (X ω) i k,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Equiv.symm_apply_apply, Fin.castLEEmb_apply, Fin.castLE_zero, ι]
    dsimp only [A₀, C]
    ring
  have hfull_exp := expected_norm_linear_comb_gaussianEntries hC_gauss hA₀_mem hA₁_mem hind_pair
  have hsub_exp := expected_norm_single_col_gaussianEntries hC_gauss hA₀_mem hind_A₀
  have hA_id : ∫ ω, |A₀ ω| ∂P = ∫ ω, |A₁ ω| ∂P := by
    have hid := identDistrib_evalZeroBiasHead (by decide : 0 < 2) hM hx_mem hind (0 : Fin 2) 1
    have hcont : Measurable (fun g : Fin 2 → Fin 1 → ℝ ↦ |g i 0|) :=
      continuous_abs.measurable.comp ((measurable_pi_apply 0).comp (measurable_pi_apply i))
    simpa only [Function.comp_def, A₀, A₁] using (hid.comp hcont).integral_eq
  let D : AttnSample 2 2 d_model 1 → ℝ :=
    fun ω ↦ Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) / Real.sqrt 2 - (|A₀ ω| + |A₁ ω|) / 2
  have hnorm_mem : MemLp (fun ω ↦ Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2)) 2 P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2)) P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hA₀_mem.aestronglyMeasurable.pow 2).add (hA₁_mem.aestronglyMeasurable.pow 2))
    refine (hA₀_mem.abs.add hA₁_mem.abs).of_le hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Pi.abs_apply]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
        (add_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← Real.sqrt_sq (add_nonneg (abs_nonneg (A₀ ω)) (abs_nonneg (A₁ ω)))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_abs (A₀ ω), sq_abs (A₁ ω), abs_nonneg (A₀ ω), abs_nonneg (A₁ ω)]
  have hD_int : Integrable D P :=
    ((hnorm_mem.integrable one_le_two).div_const _).sub
      (((hA₀_mem.abs.integrable one_le_two).add (hA₁_mem.abs.integrable one_le_two)).div_const _)
  have hD_nonneg : ∀ ω, 0 ≤ D ω := fun ω ↦ by
    have hle := sum_abs_div_sqrt2_le_norm |A₀ ω| |A₁ ω| (abs_nonneg _) (abs_nonneg _)
    rw [sq_abs, sq_abs] at hle
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hdiv := div_le_div_of_nonneg_right hle (Real.sqrt_pos.mpr zero_lt_two).le
    rw [div_div, ← sq, hsq2] at hdiv
    dsimp only [D]
    linarith
  let E_A : Set (AttnSample 2 2 d_model 1) := {ω | 1 ≤ |A₀ ω| ∧ |A₁ ω| ≤ 1 / 5}
  have hD_ge_on : ∀ ω ∈ E_A, (1 / 10 : ℝ) ≤ D ω := by
    intro ω ⟨h0, h1⟩
    have hsqrt2_lt : Real.sqrt 2 < 17 / 12 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hinv_gt : (12 / 17 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [show (12 / 17 : ℝ) = (17 / 12 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)).mpr hsqrt2_lt
    have hnorm_ge : |A₀ ω| ≤ Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg (A₀ ω)), sq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (A₁ ω)))
    have hdiv_ge : |A₀ ω| * (Real.sqrt 2)⁻¹ ≤ Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) / Real.sqrt 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnorm_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))
    dsimp only [D]
    have hmain : |A₀ ω| * ((Real.sqrt 2)⁻¹ - 1 / 2) ≤
        |A₀ ω| * (Real.sqrt 2)⁻¹ - |A₀ ω| / 2 := by ring_nf; rfl
    have h0' : (7 / 34 : ℝ) ≤ |A₀ ω| * ((Real.sqrt 2)⁻¹ - 1 / 2) := by nlinarith
    linarith
  have hprobA := attnNormEvent_prob_ge hd_m i
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hD_nonneg) hD_int
    (1 / 10 : ℝ)
  have hA_sub : E_A ⊆ {ω | (1 / 10 : ℝ) ≤ D ω} := fun ω hω ↦ hD_ge_on ω hω
  have hD_ge : (1 / 460800000 : ℝ) ≤ ∫ ω, D ω ∂P := by
    have hm := measureReal_mono hA_sub (measure_ne_top P _)
    change (1 / 46080000 : ℝ) ≤ P.real E_A at hprobA
    nlinarith
  have hD_eq : ∫ ω, D ω ∂P = Real.sqrt ((1 : ℝ) / 2) * ∫ ω, Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) ∂P -
      ∫ ω, |A₀ ω| ∂P := by
    have hsqrt_half : Real.sqrt ((1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by rw [one_div, Real.sqrt_inv]
    have h1 : Integrable (fun ω ↦ Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) / Real.sqrt 2) P :=
      (hnorm_mem.integrable one_le_two).div_const _
    have h2 : Integrable (fun ω ↦ (|A₀ ω| + |A₁ ω|) / 2) P :=
      ((hA₀_mem.abs.integrable one_le_two).add (hA₁_mem.abs.integrable one_le_two)).div_const _
    have ha0_int : Integrable (fun ω ↦ |A₀ ω|) P := hA₀_mem.abs.integrable one_le_two
    have ha1_int : Integrable (fun ω ↦ |A₁ ω|) P := hA₁_mem.abs.integrable one_le_two
    change ∫ ω, (Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) / Real.sqrt 2 - (|A₀ ω| + |A₁ ω|) / 2) ∂P = _
    rw [integral_sub h1 h2, integral_div, integral_div, integral_add ha0_int ha1_int, ← hA_id,
      hsqrt_half, div_eq_inv_mul]
    ring
  have hC' := (isGaussianEntries_iff P C _).mp hC_gauss
  let vC : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hC0_indep : iIndepFun (fun k ω ↦ C ω k 0) P :=
    hC'.1.precomp (g := fun k : Fin d_model ↦ (k, (0 : Fin 2))) fun _ _ h ↦ (Prod.mk.inj h).1
  have hC0_law : ∀ k : Fin d_model,
      HasLaw (fun ω ↦ C ω k 0) (gaussianReal 0 vC) P :=
    fun k ↦ hC'.2 k 0
  have hcol_ge : (1 / 24 : ℝ) * Real.sqrt (d_model : ℝ) ≤
      ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P := by
    have hv_coe : (vC : ℝ) = 1 / 2 := rfl
    have hv_pos : (0 : ℝ) < (vC : ℝ) := by rw [hv_coe]; norm_num
    have hge := gaussianEntries_col_expected_norm_ge hd_m hv_pos hC0_indep hC0_law
    have hsqrt_eq : Real.sqrt ((d_model : ℝ) * (vC : ℝ) / 2) =
        (1 / 2 : ℝ) * Real.sqrt (d_model : ℝ) := by
      rw [hv_coe,
        show (d_model : ℝ) * (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 * (d_model : ℝ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_eq] at hge
    linarith
  rw [hfull_eq, hsub_eq, hfull_exp, hsub_exp]
  have hfactor : Real.sqrt ((1 : ℝ) / 2) *
        ((∫ ω, Real.sqrt (A₀ ω ^ 2 + A₁ ω ^ 2) ∂P) *
          ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P) -
        (∫ ω, |A₀ ω| ∂P) * ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P =
      (∫ ω, D ω ∂P) * ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P := by
    rw [hD_eq]; ring
  rw [hfactor]
  have h1 : (1 / 460800000 : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (d_model : ℝ)) ≤
      (∫ ω, D ω ∂P) * ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P :=
    mul_le_mul hD_ge hcol_ge (by positivity) (by linarith)
  have h2 : (1 / 12000000000 : ℝ) * Real.sqrt (d_model : ℝ) ≤
      (1 / 460800000 : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (d_model : ℝ)) := by
    have hnn : 0 ≤ Real.sqrt (d_model : ℝ) := Real.sqrt_nonneg _
    nlinarith
  exact h2.trans h1

/-- Disproof of `thm:attn_scale_factor` (`submission.tex:931-945`) at `N = 2`, `H = 2`, `H' = 1`,
`d_head = 1` with `Fin.castLEEmb`: no threshold `D : ℕ` makes the un-squared norm equality hold for
all `d_model ≥ D`. -/
theorem not_thm_attn_scale_factor_castLE :
    ¬ (∃ D : ℕ, ∀ (d_model : ℕ), D ≤ d_model → 0 < d_model →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Fin 2 → Fin d_model → ℝ) (M : Ω → MultiHeadAttention 2 d_model 1 1),
        IsGaussianEntries P (fun ω j r ↦ X ω j r) 1 → IsMHAHeInit P M →
        IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P →
        ∀ i : Fin 2,
          ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (M ω) (Fin.castLEEmb (by decide : 1 ≤ 2))).eval
              (fullMask 2 2) (X ω) (X ω) i)‖ ∂P =
            Real.sqrt ((1 : ℝ) / 2) *
              ∫ ω, ‖WithLp.toLp 2 ((M ω).eval (fullMask 2 2) (X ω) (X ω) i)‖ ∂P) := by
  rintro ⟨D, hclaim⟩
  let d_model := max D 1
  have hd_D : D ≤ d_model := le_max_left D 1
  have hd_pos : 0 < d_model := lt_of_lt_of_le Nat.zero_lt_one (le_max_right D 1)
  have heq := hclaim d_model hd_D hd_pos (attnInitMeasure 2 2 d_model 1) attnSampleX
    (attnSampleM 2 2 d_model 1) (isGaussianEntries_attnSampleX 2 2 d_model 1)
    (isMHAHeInit_attnSampleM 2 2 d_model 1) (indepFun_attnSampleM_x 2 2 d_model 1) 0
  have hgap := attn_scale_factor_exact_gap_every_dim hd_pos 0
  have hpos : (0 : ℝ) < (1 / 12000000000 : ℝ) * Real.sqrt (d_model : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))
  linarith

/-- Formal refutation of `thm:attn_scale_factor` (`submission.tex:931-945`) under all standing
and local hypotheses. -/
theorem not_thm_attn_scale_factor :
    ¬ (∃ D : ℕ, ∀ (H H' N d_model d_head : ℕ), 0 < H → 0 < H' → H' ≤ H → 0 < N →
      D ≤ d_model → 0 < d_model → 0 < d_head →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Fin N → Fin d_model → ℝ) (M : Ω → MultiHeadAttention H d_model d_head d_head),
        IsGaussianEntries P (fun ω j r ↦ X ω j r) 1 → IsMHAHeInit P M →
        IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P →
        ∀ (ι : Fin H' ↪ Fin H) (i : Fin N),
          ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i)‖ ∂P =
            Real.sqrt ((H' : ℝ) / (H : ℝ)) *
              ∫ ω, ‖WithLp.toLp 2 ((M ω).eval (fullMask N N) (X ω) (X ω) i)‖ ∂P) := by
  rintro ⟨D, hclaim⟩
  refine not_thm_attn_scale_factor_castLE ⟨D, fun d_model hd_D hd_pos Ω _ P _ X M hX hM hind i ↦ ?_⟩
  simpa using hclaim 2 1 2 d_model 1 (by decide) Nat.zero_lt_one (by decide) (by decide)
    hd_D hd_pos Nat.zero_lt_one P X M hX hM hind (Fin.castLEEmb (by decide : 1 ≤ 2)) i

end AttnNormCounterexample

end Papers.arxiv_2511_03983
