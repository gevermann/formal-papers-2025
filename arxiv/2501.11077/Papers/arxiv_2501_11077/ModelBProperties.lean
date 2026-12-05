module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.ModelBTrajectory
public import Papers.arxiv_2501_11077.StepRecursion
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Model B Degree-Count Recursions, Poisson-Binomial Vertex Law, and Special Regimes

Stochastic conditional degree-count recursions (Proposition 4.1(2)), the Poisson-binomial law of
`N_m - m₀` under deterministic duplication probabilities, pure-deletion conditional non-isolation
decay, and isolated-clique trajectory invariance for Model B (`arXiv:2501.11077v1`, under standard
Lean axioms).

## Main declarations

* Proposition 4.1(2) recursions:
  `Papers.«arxiv-2501.11077».condExp_sub_modelBDegreeCount_zero_succ`,
  `Papers.«arxiv-2501.11077».condExp_sub_modelBDegreeCount_pos_succ`.
* Structural laws and special regimes:
  `Papers.«arxiv-2501.11077».condExp_modelB_not_isolated_of_zero_q`,
  `Papers.«arxiv-2501.11077».hasLaw_modelBVertCount_sub`,
  `Papers.«arxiv-2501.11077».ae_isIsolatedCliques_modelBGraph_of_zero_one`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Section 2 (`\label{sec:newmodel}`, line 232): `hasLaw_modelBVertCount_sub` (`N_m - m₀` follows
  a Poisson-binomial distribution).
* Remark 2.1(4) (line 244): `ae_isIsolatedCliques_modelBGraph_of_zero_one`.
* Proposition 4.1(2) (`\label{prop:recursion}`, `\eqref{eq:new_nmk_diff}`,
  `\eqref{eq:new_nm0_diff3}`, lines 469–476): `condExp_sub_modelBDegreeCount_zero_succ` and
  `condExp_sub_modelBDegreeCount_pos_succ`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Proposition 4.1(2) conditional degree-count recursions for Model B -/

/-- Conditional expectation of the one-step isolated-vertex increment `N_{m,0} - N_{m-1,0}`
given `ddFiltration m₀ (m - 1)` in Model B under adapted parameter sequences `p_seq`, `q_seq`,
and `r_seq`. -/
theorem condExp_sub_modelBDegreeCount_zero_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hp_ad : StronglyAdapted (ddFiltration m₀) p_seq)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hr_ad : StronglyAdapted (ddFiltration m₀) r_seq)
    (hp₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] p_seq (m - 1))
    (hp₁ : p_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hr₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] r_seq (m - 1))
    (hr₁ : r_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦
        (modelBDegreeCount G₀ m 0 ω : ℝ) - (modelBDegreeCount G₀ (m - 1) 0 ω : ℝ) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦
        q_seq (m - 1) ω * (1 - 2 * r_seq (m - 1) ω) *
            ((modelBDegreeCount G₀ (m - 1) 0 ω : ℝ) / (modelBVertCount G₀ (m - 1) ω : ℝ)) +
          q_seq (m - 1) ω * (1 - r_seq (m - 1) ω) *
            (∑ j ∈ Finset.Icc 1 (m - 2),
              ((modelBDegreeCount G₀ (m - 1) j ω : ℝ) / (modelBVertCount G₀ (m - 1) ω : ℝ)) *
                (p_seq (m - 1) ω) ^ j) +
          (1 - q_seq (m - 1) ω) *
            (1 + ((modelBDegreeCount G₀ (m - 1) 1 ω : ℝ) -
              (modelBDegreeCount G₀ (m - 1) 0 ω : ℝ)) /
              (modelBVertCount G₀ (m - 1) ω : ℝ)) := by
  refine (condExp_sub_modelBDegreeCount_succ hm₀ hm G₀ hp_ad hq_ad hr_ad
    hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ 0).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hn : 1 ≤ modelBVertCount G₀ (m - 1) ω := pos_modelBVertCount hm₀ G₀ ω
  have hM : modelBVertCount G₀ (m - 1) ω - 1 ≤ m - 2 := by
    have := modelBVertCount_le hm₀ (by omega : m₀ ≤ m - 1) G₀ ω; omega
  simpa only [degreeCount_modelBGraph] using
    modelBStepExpectation_degreeCount_zero_sub_of_pred_le hn hM
      (p_seq (m - 1) ω) (q_seq (m - 1) ω) (r_seq (m - 1) ω) (modelBGraph G₀ (m - 1) ω)

/-- Conditional expectation of the one-step positive-degree increment `N_{m,k} - N_{m-1,k}`
(`1 ≤ k`) given `ddFiltration m₀ (m - 1)` in Model B under adapted parameter sequences `p_seq`,
`q_seq`, and `r_seq`. -/
theorem condExp_sub_modelBDegreeCount_pos_succ {m₀ m k : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (hk : 1 ≤ k) (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hp_ad : StronglyAdapted (ddFiltration m₀) p_seq)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hr_ad : StronglyAdapted (ddFiltration m₀) r_seq)
    (hp₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] p_seq (m - 1))
    (hp₁ : p_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hr₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] r_seq (m - 1))
    (hr₁ : r_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦
        (modelBDegreeCount G₀ m k ω : ℝ) - (modelBDegreeCount G₀ (m - 1) k ω : ℝ) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦
        let N := (modelBVertCount G₀ (m - 1) ω : ℝ)
        let p := p_seq (m - 1) ω
        let q := q_seq (m - 1) ω
        let r := r_seq (m - 1) ω
        ((modelBDegreeCount G₀ (m - 1) (k - 1) ω : ℝ) / N) * q *
            (r + r * (1 - p) ^ (k - 1) + (1 - p) * ((k - 1 : ℕ) : ℝ)) -
          ((modelBDegreeCount G₀ (m - 1) k ω : ℝ) / N) * q * (r + (1 - p) * (k : ℝ)) +
          q * (1 - r) * (∑ j ∈ Finset.Icc k (m - 2),
            ((modelBDegreeCount G₀ (m - 1) j ω : ℝ) / N) * (Nat.choose j k : ℝ) *
              p ^ (j - k) * (1 - p) ^ k) +
          q * r * (∑ j ∈ Finset.Icc k (m - 2),
            ((modelBDegreeCount G₀ (m - 1) j ω : ℝ) / N) * (Nat.choose j (k - 1) : ℝ) *
              p ^ (j - k + 1) * (1 - p) ^ (k - 1)) +
          (1 - q) * ((k + 1 : ℕ) : ℝ) *
            (((modelBDegreeCount G₀ (m - 1) (k + 1) ω : ℝ) -
              (modelBDegreeCount G₀ (m - 1) k ω : ℝ)) / N) := by
  refine (condExp_sub_modelBDegreeCount_succ hm₀ hm G₀ hp_ad hq_ad hr_ad
    hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hn : 1 ≤ modelBVertCount G₀ (m - 1) ω := pos_modelBVertCount hm₀ G₀ ω
  have hM : modelBVertCount G₀ (m - 1) ω - 1 ≤ m - 2 := by
    have := modelBVertCount_le hm₀ (by omega : m₀ ≤ m - 1) G₀ ω; omega
  simpa only [degreeCount_modelBGraph] using
    modelBStepExpectation_degreeCount_pos_sub_of_pred_le hn hk hM
      (p_seq (m - 1) ω) (q_seq (m - 1) ω) (r_seq (m - 1) ω) (modelBGraph G₀ (m - 1) ω)

/-! ### 2. Pure-deletion non-isolation bound, Poisson-binomial law, and isolated cliques -/

/-- One-step conditional non-isolation bound under pure deletion (`q_m = 0`) in Model B:
for any initial vertex `i : Fin m₀`, the conditional probability of not yet being isolated drops
by at least a factor `1 - (m - 1)⁻¹`. -/
theorem condExp_modelB_not_isolated_of_zero_q {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) {p r : ℕ → ℝ}
    (hp₀ : 0 ≤ p (m - 1)) (hp₁ : p (m - 1) ≤ 1) (hr₀ : 0 ≤ r (m - 1)) (hr₁ : r (m - 1) ≤ 1)
    (i : Fin m₀) :
    (modelBDetMeasure G₀ p (fun _ ↦ 0) r)[fun ω ↦
        if vertexDegree (modelBGraph G₀ m ω)
          ⟨i.val, lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)⟩ = 0
        then (0 : ℝ) else 1 | ddFiltration m₀ (m - 1)] ≤ᵐ[modelBDetMeasure G₀ p (fun _ ↦ 0) r]
      fun ω ↦ (1 - ((m - 1 : ℕ) : ℝ)⁻¹) *
        (if vertexDegree (modelBGraph G₀ (m - 1) ω)
          ⟨i.val, lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)⟩ = 0
        then (0 : ℝ) else 1) := by
  let F : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ := fun st ↦
    if h : i.val < st.1 then (if vertexDegree st.2 ⟨i.val, h⟩ = 0 then 0 else 1) else 0
  have hF_eq (k : ℕ) (ω : ddTrajSpace m₀) :
      (if vertexDegree (modelBGraph G₀ k ω)
          ⟨i.val, lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)⟩ = 0
        then (0 : ℝ) else 1) = F (modelBGraphPairAt G₀ (k - m₀) ω) := by
    have hi : i.val < (modelBGraphPairAt G₀ (k - m₀) ω).1 :=
      lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)
    dsimp only [F]; simp only [hi, ↓reduceDIte, modelBGraph_def]
  simp_rw [hF_eq]
  rw [modelBDetMeasure_def]
  have hce := condExp_modelBGraphPair_succ hm₀ hm G₀
    (p_seq := fun k _ ↦ p k) (q_seq := fun _ _ ↦ 0) (r_seq := fun k _ ↦ r k)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ ↦ hp₀) (Filter.Eventually.of_forall fun _ ↦ hp₁)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ hr₀) (Filter.Eventually.of_forall fun _ ↦ hr₁) F
  refine hce.le.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  change modelBStepExpectation (p (m - 1)) 0 (r (m - 1)) (modelBGraph G₀ (m - 1) ω)
    (fun H ↦ F ⟨_, H⟩) (fun H ↦ F ⟨_, H⟩) ≤ _
  rw [modelBStepExpectation_zero_q]
  let n := modelBVertCount G₀ (m - 1) ω
  let G := modelBGraph G₀ (m - 1) ω
  have hn_ge : m₀ ≤ n := le_modelBVertCount hm₀ G₀ ω
  have hn_le : n ≤ m - 1 := modelBVertCount_le hm₀ (by omega : m₀ ≤ m - 1) G₀ ω
  have hi : i.val < n := lt_of_lt_of_le i.isLt hn_ge
  let i' : Fin n := ⟨i.val, hi⟩
  have hF_prev : F (modelBGraphPairAt G₀ (m - 1 - m₀) ω) =
      if vertexDegree G i' = 0 then 0 else 1 := (hF_eq (m - 1) ω).symm
  rw [hF_prev]
  by_cases hdeg : vertexDegree G i' = 0
  · simp only [hdeg, ↓reduceIte, mul_zero]
    have hall : ∀ v : Fin n, F ⟨n, delOnlyStepGraph G v⟩ = 0 := fun v ↦ by
      dsimp only [F]; simp only [hi, ↓reduceDIte]
      have hle : vertexDegree (delOnlyStepGraph G v) i' = 0 :=
        Nat.eq_zero_of_le_zero ((vertexDegree_mono (delOnlyStepGraph_le G v) i').trans_eq hdeg)
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot
    change (n : ℝ)⁻¹ * ∑ v : Fin n, F ⟨n, delOnlyStepGraph G v⟩ ≤ 0
    simp [hall]
  · simp only [hdeg, ↓reduceIte, mul_one]
    have hsum_le : ∑ v : Fin n, F ⟨n, delOnlyStepGraph G v⟩ ≤ (n : ℝ) - 1 := by
      have hterm : ∀ v : Fin n,
          F ⟨n, delOnlyStepGraph G v⟩ ≤ if v = i' then (0 : ℝ) else 1 := fun v ↦ by
        dsimp only [F]; simp only [hi, ↓reduceDIte]
        by_cases hvi : v = i'
        · simp only [hvi, ↓reduceIte]
          have hself : vertexDegree (delOnlyStepGraph G i') i' = 0 :=
            vertexDegree_delOnlyStepGraph_self G i'
          change (if vertexDegree (delOnlyStepGraph G i') i' = 0 then (0 : ℝ) else 1) ≤ 0
          simp only [hself, ↓reduceIte, le_rfl]
        · simp only [hvi, ↓reduceIte]; split_ifs <;> norm_num
      calc ∑ v : Fin n, F ⟨n, delOnlyStepGraph G v⟩
          ≤ ∑ v : Fin n, (if v = i' then (0 : ℝ) else 1) := Finset.sum_le_sum fun v _ ↦ hterm v
        _ = (n : ℝ) - 1 := by
          rw [Finset.sum_ite]
          simp [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i'),
            Nat.cast_sub (by omega : 1 ≤ n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos (Nat.cast_le.mpr hn_le)
    calc (n : ℝ)⁻¹ * ∑ v : Fin n, F ⟨n, delOnlyStepGraph G v⟩
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 - (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      _ ≤ 1 - ((m - 1 : ℕ) : ℝ)⁻¹ := sub_le_sub_left hinv 1

/-- In Model B with deterministic duplication probabilities `q_k ∈ [0, 1]`, the number of new
vertices `N_m - m₀` has the Poisson-binomial distribution with parameters
`(q_{m₀}, …, q_{m - 1})`. -/
theorem hasLaw_modelBVertCount_sub {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (p r : ℕ → ℝ) (q : ℕ → unitInterval) :
    HasLaw (fun ω ↦ modelBVertCount G₀ m ω - m₀)
      (TauCeti.Probability.poissonBinomialMeasure (fun i : Fin (m - m₀) ↦ q (m₀ + i.val)))
      (modelBDetMeasure G₀ p (fun k ↦ (q k : ℝ)) r) := by
  let μ := modelBDetMeasure G₀ p (fun k ↦ (q k : ℝ)) r
  let X : ℕ → ddTrajSpace m₀ → ℕ := fun t ω ↦
    ∑ s ∈ Finset.range t, if (ω (s + 1)).1 = true then 1 else 0
  have hX_eq : (fun ω ↦ modelBVertCount G₀ m ω - m₀) = X (m - m₀) := by
    ext ω; rw [modelBVertCount_eq_add_sum_isDup hm₀, Nat.add_sub_cancel_left]
  rw [hX_eq]
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦
    (stronglyMeasurable_ddFiltration_of_congr (m₀ := m₀) (m := m₀ + t) (g := X t)
      fun ω₁ ω₂ h ↦ Finset.sum_congr rfl fun s hs ↦ by
        rw [h (s + 1) (by have := Finset.mem_range.mp hs; omega)]).measurable.mono
      ((ddFiltration m₀).le (m₀ + t)) le_rfl
  have hpgf : ∀ (t : ℕ) (z : ℝ),
      ∫ ω, z ^ X t ω ∂μ =
        ∏ i : Fin t, (1 - (q (m₀ + i.val) : ℝ) + (q (m₀ + i.val) : ℝ) * z) := by
    intro t z
    induction t with
    | zero => simp [X, μ]
    | succ t ih =>
      let f : ddTrajSpace m₀ → ℝ := fun ω ↦ z ^ X t ω
      let g : ddTrajSpace m₀ → ℝ := fun ω ↦
        1 + (z - 1) * (if (ω (t + 1)).1 = true then 1 else 0)
      have hfg_eq : (fun ω : ddTrajSpace m₀ ↦ z ^ X (t + 1) ω) = f * g := by
        ext ω; dsimp [f, g, X]; rw [Finset.sum_range_succ, pow_add]
        cases (ω (t + 1)).1 <;> simp
      have hf_congr : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ (m₀ + t) - m₀, ω₁ s = ω₂ s) →
          f ω₁ = f ω₂ := fun ω₁ ω₂ h ↦ by
        dsimp [f, X]; congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [h (s + 1) (by have := Finset.mem_range.mp hs; omega)]
      have hg_congr : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ (m₀ + t + 1) - m₀, ω₁ s = ω₂ s) →
          g ω₁ = g ω₂ := fun ω₁ ω₂ h ↦ by
        dsimp [g]; rw [h (t + 1) (by omega)]
      have hfg_congr : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ (m₀ + t + 1) - m₀, ω₁ s = ω₂ s) →
          (f * g) ω₁ = (f * g) ω₂ := fun ω₁ ω₂ h ↦ by
        dsimp [Pi.mul_apply]
        rw [hf_congr ω₁ ω₂ fun s hs ↦ h s (by omega), hg_congr ω₁ ω₂ h]
      have hf_sm : StronglyMeasurable[ddFiltration m₀ (m₀ + t)] f :=
        stronglyMeasurable_ddFiltration_of_congr hf_congr
      have hg_int : Integrable g μ := integrable_of_congr hg_congr μ
      have hfg_int : Integrable (f * g) μ := integrable_of_congr hfg_congr μ
      let c : ℝ := 1 - (q (m₀ + t) : ℝ) + (q (m₀ + t) : ℝ) * z
      have hce_dup : μ[fun ω : ddTrajSpace m₀ ↦ if (ω (t + 1)).1 = true then (1 : ℝ) else 0 |
          ddFiltration m₀ (m₀ + t)] =ᵐ[μ] fun _ ↦ (q (m₀ + t) : ℝ) := by
        dsimp only [μ]; rw [modelBDetMeasure_def]
        exact condExp_modelB_isDup_at G₀ (fun k _ ↦ p k) (q_seq := fun k _ ↦ (q k : ℝ))
          (fun k _ ↦ r k) t stronglyMeasurable_const
          (Filter.Eventually.of_forall fun _ ↦ (q (m₀ + t)).2.1)
          (Filter.Eventually.of_forall fun _ ↦ (q (m₀ + t)).2.2)
      have hce_g : μ[g | ddFiltration m₀ (m₀ + t)] =ᵐ[μ] fun _ ↦ c := by
        have hg_def : g = (fun _ ↦ (1 : ℝ)) + (z - 1) •
            (fun ω : ddTrajSpace m₀ ↦ if (ω (t + 1)).1 = true then (1 : ℝ) else 0) := by
          ext ω; simp [g]
        have hint1 : Integrable (fun _ : ddTrajSpace m₀ ↦ (1 : ℝ)) μ := integrable_const 1
        have hint2 : Integrable (fun ω : ddTrajSpace m₀ ↦
            if (ω (t + 1)).1 = true then (1 : ℝ) else 0) μ :=
          integrable_of_congr (m := m₀ + t + 1) (fun ω₁ ω₂ h ↦ by
            rw [h (t + 1) (by omega)]) μ
        rw [hg_def]
        refine (condExp_add hint1 (hint2.smul (z - 1)) _).trans ?_
        have hconst : μ[fun _ : ddTrajSpace m₀ ↦ (1 : ℝ) | ddFiltration m₀ (m₀ + t)] =ᵐ[μ]
            fun _ ↦ (1 : ℝ) := by
          rw [condExp_const ((ddFiltration m₀).le (m₀ + t)) (1 : ℝ)]
        have hsmul : μ[(z - 1) • (fun ω : ddTrajSpace m₀ ↦
            if (ω (t + 1)).1 = true then (1 : ℝ) else 0) | ddFiltration m₀ (m₀ + t)] =ᵐ[μ]
            fun _ ↦ (z - 1) * (q (m₀ + t) : ℝ) := by
          refine (condExp_smul (z - 1) _ _).trans ?_
          filter_upwards [hce_dup] with ω hω
          simp [hω]
        filter_upwards [hconst, hsmul] with ω h₁ h₂
        simp only [Pi.add_apply, h₁, h₂, c]; ring
      rw [hfg_eq, ← integral_condExp ((ddFiltration m₀).le (m₀ + t))]
      have hpull : μ[f * g | ddFiltration m₀ (m₀ + t)] =ᵐ[μ] fun ω ↦ f ω * c := by
        refine (condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int).trans ?_
        filter_upwards [hce_g] with ω hω
        simp [hω]
      rw [integral_congr_ae hpull, integral_mul_const, ih, Fin.prod_univ_castSucc]
      rfl
  refine ⟨(hX_meas (m - m₀)).aemeasurable, ?_⟩
  have _ : IsFiniteMeasure (μ.map (X (m - m₀))) := Measure.isFiniteMeasure_map μ (X (m - m₀))
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun z _ ↦ ?_
  rw [TauCeti.Probability.pgf_map (hX_meas (m - m₀)).aemeasurable,
    TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_poissonBinomialMeasure]
  exact hpgf (m - m₀) z

private def isIsolatedCliquesInd {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical exact if IsIsolatedCliques G then 0 else 1

private lemma isIsolatedCliquesInd_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) :
    0 ≤ isIsolatedCliquesInd G := by
  dsimp [isIsolatedCliquesInd]; split_ifs <;> norm_num

private lemma isIsolatedCliquesInd_le_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    isIsolatedCliquesInd G ≤ 1 := by
  dsimp [isIsolatedCliquesInd]; split_ifs <;> norm_num

private lemma isIsolatedCliquesInd_of_true {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIsolatedCliques G) : isIsolatedCliquesInd G = 0 := by
  dsimp [isIsolatedCliquesInd]; simp [hG]

/-- Trajectory isolated-clique invariance in Model B (`p_k = 0`, `r_k = 1`): if `G₀` consists of
isolated cliques, then `G_m` almost surely consists of isolated cliques for every `m`. -/
theorem ae_isIsolatedCliques_modelBGraph_of_zero_one {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (m : ℕ)
    {G₀ : SimpleGraph (Fin m₀)} (hG₀ : IsIsolatedCliques G₀) (q : ℕ → ℝ) :
    ∀ᵐ ω ∂modelBDetMeasure G₀ (fun _ ↦ 0) q (fun _ ↦ 1),
      IsIsolatedCliques (modelBGraph G₀ m ω) := by
  let q' : ℕ → ℝ := fun k ↦ clampUnit (q k)
  have hmeas_eq : modelBDetMeasure G₀ (fun _ ↦ 0) q (fun _ ↦ 1) =
      modelBDetMeasure G₀ (fun _ ↦ 0) q' (fun _ ↦ 1) := by
    have h := modelBDetMeasure_clampUnit G₀ (fun _ ↦ 0) q (fun _ ↦ 1)
    have h0 : (fun _ : ℕ ↦ clampUnit 0) = fun _ ↦ 0 :=
      funext fun _ ↦ clampUnit_eq_self le_rfl zero_le_one
    have h1 : (fun _ : ℕ ↦ clampUnit 1) = fun _ ↦ 1 :=
      funext fun _ ↦ clampUnit_eq_self zero_le_one le_rfl
    simpa only [h0, h1] using h
  rw [hmeas_eq]
  let F : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ := fun st ↦ isIsolatedCliquesInd st.2
  let bad : ℕ → ddTrajSpace m₀ → ℝ := fun t ω ↦ F (modelBGraphPairAt G₀ (m₀ + t - m₀) ω)
  have hbad_congr : ∀ t (ω₁ ω₂ : ddTrajSpace m₀),
      (∀ s ≤ (m₀ + t) - m₀, ω₁ s = ω₂ s) → bad t ω₁ = bad t ω₂ := fun t ω₁ ω₂ h ↦ by
    dsimp [bad]; rw [modelBGraphPairAt_congr G₀ (m₀ + t - m₀) h]
  have hbad_int : ∀ t,
      Integrable (bad t) (modelBDetMeasure G₀ (fun _ ↦ 0) q' (fun _ ↦ 1)) :=
    fun t ↦ integrable_of_congr (hbad_congr t) _
  have hint_zero : ∀ t : ℕ,
      ∫ ω, bad t ω ∂modelBDetMeasure G₀ (fun _ ↦ 0) q' (fun _ ↦ 1) = 0 := by
    intro t
    induction t with
    | zero =>
      have h0 : ∀ ω, bad 0 ω = 0 := fun ω ↦ by
        dsimp [bad, F]
        have hst : ∀ st : Σ n : ℕ, SimpleGraph (Fin n),
            st = ⟨m₀, G₀⟩ → isIsolatedCliquesInd st.2 = 0 := by
          rintro _ rfl; exact isIsolatedCliquesInd_of_true hG₀
        exact hst _ (by simp)
      simp [h0]
    | succ t ih =>
      have hce := condExp_modelBGraphPair_succ (m₀ := m₀) (m := m₀ + (t + 1)) hm₀ (by omega) G₀
        (p_seq := fun _ _ ↦ 0) (q_seq := fun k _ ↦ q' k) (r_seq := fun _ _ ↦ 1)
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ stronglyMeasurable_const)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)
        (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
        (Filter.Eventually.of_forall fun _ ↦ clampUnit_nonneg _)
        (Filter.Eventually.of_forall fun _ ↦ clampUnit_le_one _)
        (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) F
      have hm_pred : m₀ + (t + 1) - 1 = m₀ + t := by omega
      dsimp only [bad]
      rw [modelBDetMeasure_def, ← integral_condExp ((ddFiltration m₀).le (m₀ + (t + 1) - 1)),
        integral_congr_ae hce, ← modelBDetMeasure_def]
      have hstep_le : ∀ ω,
          modelBStepExpectation (0 : ℝ) (q' (m₀ + (t + 1) - 1)) (1 : ℝ)
            (modelBGraph G₀ (m₀ + (t + 1) - 1) ω)
            (fun H ↦ F ⟨_, H⟩) (fun H ↦ F ⟨_, H⟩) ≤ bad t ω := by
        intro ω
        rw [hm_pred]
        dsimp [bad, F]
        rw [← modelBGraph_def]
        by_cases hG : IsIsolatedCliques (modelBGraph G₀ (m₀ + t) ω)
        · rw [isIsolatedCliquesInd_of_true hG, modelBStepExpectation_zero_one]
          have hdup : ∀ v, isIsolatedCliquesInd
              (dupDivStepGraph (modelBGraph G₀ (m₀ + t) ω) v true (fun _ ↦ true)) = 0 :=
            fun v ↦ isIsolatedCliquesInd_of_true (hG.dupDivStepGraph_true_all v)
          have hdel : ∀ v, isIsolatedCliquesInd
              (delOnlyStepGraph (modelBGraph G₀ (m₀ + t) ω) v) = 0 :=
            fun v ↦ isIsolatedCliquesInd_of_true (hG.delOnlyStepGraph v)
          simp [hdup, hdel]
        · have hbad1 : isIsolatedCliquesInd (modelBGraph G₀ (m₀ + t) ω) = 1 := by
            dsimp [isIsolatedCliquesInd]; simp [hG]
          rw [hbad1]
          have hle1 : modelBStepExpectation (0 : ℝ) (q' (m₀ + t)) (1 : ℝ)
              (modelBGraph G₀ (m₀ + t) ω)
              (fun H ↦ isIsolatedCliquesInd H) (fun H ↦ isIsolatedCliquesInd H) ≤
              modelBStepExpectation (0 : ℝ) (q' (m₀ + t)) (1 : ℝ)
                (modelBGraph G₀ (m₀ + t) ω) (fun _ ↦ 1) (fun _ ↦ 1) :=
            modelBStepExpectation_mono le_rfl zero_le_one (clampUnit_nonneg _)
              (clampUnit_le_one _) zero_le_one le_rfl _
              (fun H ↦ isIsolatedCliquesInd_le_one H) (fun H ↦ isIsolatedCliquesInd_le_one H)
          rw [modelBStepExpectation_const (pos_modelBVertCount hm₀ G₀ ω)] at hle1
          exact hle1
      have hnonneg_ce : 0 ≤ᵐ[modelBDetMeasure G₀ (fun _ ↦ 0) q' (fun _ ↦ 1)] fun ω ↦
          modelBStepExpectation (0 : ℝ) (q' (m₀ + (t + 1) - 1)) (1 : ℝ)
            (modelBGraph G₀ (m₀ + (t + 1) - 1) ω)
            (fun H ↦ F ⟨_, H⟩) (fun H ↦ F ⟨_, H⟩) :=
        Filter.Eventually.of_forall fun ω ↦
          modelBStepExpectation_nonneg le_rfl zero_le_one (clampUnit_nonneg _)
            (clampUnit_le_one _) zero_le_one le_rfl _
            (fun _ ↦ isIsolatedCliquesInd_nonneg _) (fun _ ↦ isIsolatedCliquesInd_nonneg _)
      have hle_int := integral_mono_of_nonneg hnonneg_ce (hbad_int t)
        (Filter.Eventually.of_forall hstep_le)
      have hge_int := integral_nonneg_of_ae hnonneg_ce
      linarith [ih]
  have hae_bad := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ isIsolatedCliquesInd_nonneg _)
    (hbad_int (m - m₀))).mp (hint_zero (m - m₀))
  filter_upwards [hae_bad] with ω hω
  dsimp [bad, F, isIsolatedCliquesInd] at hω
  have hsub : m₀ + (m - m₀) - m₀ = m - m₀ := Nat.add_sub_cancel_left _ _
  rw [hsub, ← modelBGraph_def] at hω
  by_contra hnot
  exact one_ne_zero (by simpa only [hnot, ↓reduceIte] using hω)

end Papers.arxiv_2501_11077
