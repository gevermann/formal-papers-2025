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

public import Papers.arxiv_2501_11077.TrajectorySpace
public import Papers.arxiv_2501_11077.StepExpectation

/-!
# Model B Stochastic Trajectory Process and Conditional Expectations

Canonical stochastic trajectory construction for Model B (variable vertex count `N_m` with adapted
or deterministic step parameters `(p_k, q_k, r_k)`), proving pathwise vertex/degree bounds and the
one-step conditional expectation bridges (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* Model B trajectory and measures: `Papers.«arxiv-2501.11077».modelBGraphPairAt`,
  `Papers.«arxiv-2501.11077».modelBVertCount`, `Papers.«arxiv-2501.11077».modelBGraph`,
  `Papers.«arxiv-2501.11077».modelBDegreeCount`, `Papers.«arxiv-2501.11077».modelBMeasure`,
  `Papers.«arxiv-2501.11077».modelBDetMeasure`,
  `Papers.«arxiv-2501.11077».modelBDetMeasure_clampUnit`.
* Conditional expectation bridges:
  `Papers.«arxiv-2501.11077».condExp_modelBGraphPair_pair_succ`,
  `Papers.«arxiv-2501.11077».condExp_modelBGraphPair_succ`,
  `Papers.«arxiv-2501.11077».condExp_modelBDegreeCount_succ`,
  `Papers.«arxiv-2501.11077».condExp_sub_modelBDegreeCount_succ`,
  `Papers.«arxiv-2501.11077».condExp_modelB_isDup_at`,
  `Papers.«arxiv-2501.11077».condExp_modelB_isDup_succ`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Section 2 (`\label{sec:newmodel}`, lines 225–234): `modelBVertCount`, `modelBGraph`,
  `modelBDegreeCount`, `modelBMeasure`, `modelBDetMeasure`, and `vertexDegree_modelBGraph_le_pred`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Model B recursive graph-pair trajectory and pathwise bounds -/

private def modelBStepPair (m₀ t : ℕ) (st : Σ n : ℕ, SimpleGraph (Fin n))
    (y : ddStepOutcome m₀ (t + 1)) : Σ n : ℕ, SimpleGraph (Fin n) :=
  if hn : 1 ≤ st.1 then
    if hn_le : st.1 ≤ max m₀ 1 + t then
      let v : Fin st.1 := if hv : y.2.1.val < st.1 then ⟨y.2.1.val, hv⟩ else ⟨0, hn⟩
      let keepNbr : Fin st.1 → Bool :=
        fun u ↦ y.2.2.2 ⟨u.val, lt_of_lt_of_le u.isLt hn_le⟩
      if y.1 then ⟨st.1 + 1, dupDivStepGraph st.2 v y.2.2.1 keepNbr⟩
      else ⟨st.1, delOnlyStepGraph st.2 v⟩
    else st
  else st

/-- Recursive trajectory `⟨N_{m₀ + t}, G_{m₀ + t}⟩` for Model B on `ddTrajSpace m₀`. -/
def modelBGraphPairAt {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) :
    (t : ℕ) → ddTrajSpace m₀ → Σ n : ℕ, SimpleGraph (Fin n)
  | 0, _ => ⟨m₀, G₀⟩
  | t + 1, ω => modelBStepPair m₀ t (modelBGraphPairAt G₀ t ω) (ω (t + 1))

@[simp] theorem modelBGraphPairAt_zero {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    modelBGraphPairAt G₀ 0 ω = ⟨m₀, G₀⟩ := by rfl

/-- `modelBGraphPairAt G₀ t` depends only on trajectory coordinates `≤ t`. -/
theorem modelBGraphPairAt_congr {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (t : ℕ)
    {ω₁ ω₂ : ddTrajSpace m₀} (h : ∀ s ≤ t, ω₁ s = ω₂ s) :
    modelBGraphPairAt G₀ t ω₁ = modelBGraphPairAt G₀ t ω₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact congrArg₂ (modelBStepPair m₀ t)
      (ih fun s hs ↦ h s (Nat.le_succ_of_le hs)) (h (t + 1) le_rfl)

/-- Vertex-count bounds `1 ≤ (modelBGraphPairAt G₀ t ω).1 ≤ max m₀ 1 + t` when `1 ≤ m₀`. -/
theorem modelBGraphPairAt_fst_bounds {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (t : ℕ) (ω : ddTrajSpace m₀) :
    1 ≤ (modelBGraphPairAt G₀ t ω).1 ∧ (modelBGraphPairAt G₀ t ω).1 ≤ max m₀ 1 + t := by
  induction t with
  | zero => simp [hm₀]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    dsimp [modelBGraphPairAt, modelBStepPair]
    simp only [h1, h2, ↓reduceDIte]
    cases (ω (t + 1)).1 <;> simp <;> omega

/-- Step equation for `modelBGraphPairAt G₀ (t + 1) ω` when `1 ≤ m₀`. -/
theorem modelBGraphPairAt_succ {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (t : ℕ) (ω : ddTrajSpace m₀) :
    modelBGraphPairAt G₀ (t + 1) ω =
      let st := modelBGraphPairAt G₀ t ω
      let hbounds := modelBGraphPairAt_fst_bounds hm₀ G₀ t ω
      let y := ω (t + 1)
      let v : Fin st.1 := if hv : y.2.1.val < st.1 then ⟨y.2.1.val, hv⟩ else ⟨0, hbounds.1⟩
      let keepNbr : Fin st.1 → Bool :=
        fun u ↦ y.2.2.2 ⟨u.val, lt_of_lt_of_le u.isLt hbounds.2⟩
      if y.1 then ⟨st.1 + 1, dupDivStepGraph st.2 v y.2.2.1 keepNbr⟩
      else ⟨st.1, delOnlyStepGraph st.2 v⟩ := by
  have hbounds := modelBGraphPairAt_fst_bounds hm₀ G₀ t ω
  dsimp [modelBGraphPairAt, modelBStepPair]
  simp only [hbounds.1, hbounds.2, ↓reduceDIte]

/-- Vertex count `N_m` at time `m` in Model B. -/
abbrev modelBVertCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ)
    (ω : ddTrajSpace m₀) : ℕ :=
  (modelBGraphPairAt G₀ (m - m₀) ω).1

theorem modelBVertCount_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ)
    (ω : ddTrajSpace m₀) :
    modelBVertCount G₀ m ω = (modelBGraphPairAt G₀ (m - m₀) ω).1 := by rfl

/-- Graph `G_m` at time `m` in Model B, on vertex set `Fin (modelBVertCount G₀ m ω)`. -/
def modelBGraph {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ) (ω : ddTrajSpace m₀) :
    SimpleGraph (Fin (modelBVertCount G₀ m ω)) :=
  (modelBGraphPairAt G₀ (m - m₀) ω).2

theorem modelBGraph_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ) (ω : ddTrajSpace m₀) :
    modelBGraph G₀ m ω = (modelBGraphPairAt G₀ (m - m₀) ω).2 := by rfl

/-- Number `N_{m,k}` of vertices of degree `k` at time `m` in Model B. -/
def modelBDegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (ω : ddTrajSpace m₀) : ℕ :=
  degreeCount (modelBGraph G₀ m ω) k

theorem modelBDegreeCount_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (ω : ddTrajSpace m₀) :
    modelBDegreeCount G₀ m k ω = degreeCount (modelBGraph G₀ m ω) k := by rfl

/-- `modelBVertCount G₀ m` depends only on trajectory coordinates `≤ m - m₀`. -/
theorem modelBVertCount_congr {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ)
    {ω₁ ω₂ : ddTrajSpace m₀} (h : ∀ s ≤ m - m₀, ω₁ s = ω₂ s) :
    modelBVertCount G₀ m ω₁ = modelBVertCount G₀ m ω₂ :=
  congrArg Sigma.fst (modelBGraphPairAt_congr G₀ (m - m₀) h)

/-- `modelBDegreeCount G₀ m k` depends only on trajectory coordinates `≤ m - m₀`. -/
theorem modelBDegreeCount_congr {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    {ω₁ ω₂ : ddTrajSpace m₀} (h : ∀ s ≤ m - m₀, ω₁ s = ω₂ s) :
    modelBDegreeCount G₀ m k ω₁ = modelBDegreeCount G₀ m k ω₂ := by
  dsimp [modelBDegreeCount, modelBGraph, modelBVertCount]
  rw [modelBGraphPairAt_congr G₀ (m - m₀) h]

@[simp] theorem modelBVertCount_of_le {m₀ m : ℕ} (hm : m ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    modelBVertCount G₀ m ω = m₀ := by
  simp [modelBVertCount, Nat.sub_eq_zero_of_le hm]

theorem modelBVertCount_init {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    modelBVertCount G₀ m₀ ω = m₀ :=
  modelBVertCount_of_le le_rfl G₀ ω

@[simp] theorem modelBDegreeCount_of_le {m₀ m : ℕ} (hm : m ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (k : ℕ) (ω : ddTrajSpace m₀) :
    modelBDegreeCount G₀ m k ω = degreeCount G₀ k := by
  have h0 : modelBGraphPairAt G₀ (m - m₀) ω = ⟨m₀, G₀⟩ := by
    simp [Nat.sub_eq_zero_of_le hm]
  have hst : ∀ st : Σ n : ℕ, SimpleGraph (Fin n),
      st = ⟨m₀, G₀⟩ → degreeCount st.2 k = degreeCount G₀ k := by
    rintro _ rfl; rfl
  exact hst _ h0

theorem modelBDegreeCount_init {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (k : ℕ)
    (ω : ddTrajSpace m₀) :
    modelBDegreeCount G₀ m₀ k ω = degreeCount G₀ k :=
  modelBDegreeCount_of_le le_rfl G₀ k ω

@[simp] theorem degreeCount_modelBGraph {m₀ m k : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    degreeCount (modelBGraph G₀ m ω) k = modelBDegreeCount G₀ m k ω := by rfl

private lemma modelBGraphPairAt_fst_eq_add_sum_isDup {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) (t : ℕ) (ω : ddTrajSpace m₀) :
    (modelBGraphPairAt G₀ t ω).1 =
      m₀ + ∑ s ∈ Finset.range t, if (ω (s + 1)).1 = true then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [modelBGraphPairAt_succ hm₀, Finset.sum_range_succ, ← Nat.add_assoc, ← ih]
    rcases ω (t + 1) with ⟨isDup, _, _, _⟩
    cases isDup <;> simp

/-- Exact pathwise vertex-count formula `N_m = m₀ + ∑_{s=0}^{m-m₀-1} 1_{dup at s+1}` in Model B. -/
theorem modelBVertCount_eq_add_sum_isDup {m₀ m : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    modelBVertCount G₀ m ω =
      m₀ + ∑ s ∈ Finset.range (m - m₀), if (ω (s + 1)).1 = true then 1 else 0 :=
  modelBGraphPairAt_fst_eq_add_sum_isDup hm₀ G₀ (m - m₀) ω

/-- Lower bound `m₀ ≤ N_m` in Model B for `1 ≤ m₀`. -/
theorem le_modelBVertCount {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    m₀ ≤ modelBVertCount G₀ m ω := by
  rw [modelBVertCount_eq_add_sum_isDup hm₀]; exact Nat.le_add_right _ _

/-- Positivity `0 < N_m` in Model B for `1 ≤ m₀`. -/
theorem pos_modelBVertCount {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    0 < modelBVertCount G₀ m ω :=
  lt_of_lt_of_le hm₀ (le_modelBVertCount hm₀ G₀ ω)

/-- Upper bound `N_m ≤ m` in Model B for `1 ≤ m₀` and `m₀ ≤ m`. -/
theorem modelBVertCount_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    modelBVertCount G₀ m ω ≤ m := by
  have h := (modelBGraphPairAt_fst_bounds hm₀ G₀ (m - m₀) ω).2
  dsimp [modelBVertCount]; omega

/-- Upper bound `N_{m,k} ≤ N_m` in Model B. -/
theorem modelBDegreeCount_le_vertCount {m₀ m : ℕ} (G₀ : SimpleGraph (Fin m₀)) (k : ℕ)
    (ω : ddTrajSpace m₀) :
    modelBDegreeCount G₀ m k ω ≤ modelBVertCount G₀ m ω :=
  degreeCount_le _ k

/-- Every vertex in `G_m` in Model B has degree at most `m - 1` when `1 ≤ m₀ ≤ m`. -/
theorem vertexDegree_modelBGraph_le_pred {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) (v : Fin (modelBVertCount G₀ m ω)) :
    vertexDegree (modelBGraph G₀ m ω) v ≤ m - 1 :=
  (vertexDegree_le_pred _ v).trans (Nat.sub_le_sub_right (modelBVertCount_le hm₀ hm G₀ ω) 1)

/-- Upper bound `N_{m,k} ≤ m` in Model B when `1 ≤ m₀ ≤ m`. -/
theorem modelBDegreeCount_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) (ω : ddTrajSpace m₀) :
    modelBDegreeCount G₀ m k ω ≤ m :=
  (degreeCount_le _ k).trans (modelBVertCount_le hm₀ hm G₀ ω)

/-- Vanishing `N_{m,k} = 0` for `k ≥ m ≥ m₀` in Model B. -/
theorem modelBDegreeCount_eq_zero_of_ge {m₀ m k : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (hk : m ≤ k) (ω : ddTrajSpace m₀) :
    modelBDegreeCount G₀ m k ω = 0 :=
  degreeCount_eq_zero_of_ge _ ((modelBVertCount_le hm₀ hm G₀ ω).trans hk)

@[simp] theorem sum_modelBDegreeCount_range {m₀ m : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (ω : ddTrajSpace m₀) :
    ∑ k ∈ Finset.range (modelBVertCount G₀ m ω), modelBDegreeCount G₀ m k ω =
      modelBVertCount G₀ m ω :=
  sum_degreeCount_range _

/-- `modelBVertCount G₀` (cast to `ℝ`) is strongly adapted to `ddFiltration m₀`. -/
theorem stronglyAdapted_modelBVertCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) :
    StronglyAdapted (ddFiltration m₀) (fun m ω ↦ (modelBVertCount G₀ m ω : ℝ)) :=
  fun m ↦ stronglyMeasurable_ddFiltration_of_congr fun _ _ h ↦
    congrArg Nat.cast (modelBVertCount_congr G₀ m h)

/-- `modelBDegreeCount G₀ · k` (cast to `ℝ`) is strongly adapted to `ddFiltration m₀`. -/
theorem stronglyAdapted_modelBDegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    StronglyAdapted (ddFiltration m₀) (fun m ω ↦ (modelBDegreeCount G₀ m k ω : ℝ)) :=
  fun m ↦ stronglyMeasurable_ddFiltration_of_congr fun _ _ h ↦
    congrArg Nat.cast (modelBDegreeCount_congr G₀ m k h)

/-- `modelBVertCount G₀ m` is integrable under every finite measure on `ddTrajSpace m₀`. -/
theorem integrable_modelBVertCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ)
    (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ (modelBVertCount G₀ m ω : ℝ)) μ :=
  integrable_of_congr (fun _ _ h ↦ congrArg Nat.cast (modelBVertCount_congr G₀ m h)) μ

/-- `modelBDegreeCount G₀ m k` is integrable under every finite measure on `ddTrajSpace m₀`. -/
theorem integrable_modelBDegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ (modelBDegreeCount G₀ m k ω : ℝ)) μ :=
  integrable_of_congr (fun _ _ h ↦ congrArg Nat.cast (modelBDegreeCount_congr G₀ m k h)) μ

/-! ### 2. Model B probability measures and one-step conditional expectation bridges -/

private def modelBStepWeight {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ)
    (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) (y : ddStepOutcome m₀ (t + 1)) : ℝ :=
  let ω₀ := extendPrefix u
  let n := (modelBGraphPairAt G₀ t ω₀).1
  let n' := max 1 (min n (max m₀ 1 + t))
  let p' := clampUnit (p_seq (m₀ + t) ω₀)
  let q' := clampUnit (q_seq (m₀ + t) ω₀)
  let r' := clampUnit (r_seq (m₀ + t) ω₀)
  let (isDup, v_raw, keepParent, keepNbr) := y
  (if isDup then q' else 1 - q') *
    (if v_raw.val < n' then (n' : ℝ)⁻¹ else 0) *
    (if keepParent then r' else 1 - r') *
    dupDivNbrWeight p' keepNbr

private lemma modelBStepWeight_nonneg {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ)
    (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) (y : ddStepOutcome m₀ (t + 1)) :
    0 ≤ modelBStepWeight G₀ p_seq q_seq r_seq t u y := by
  rcases y with ⟨isDup, v_raw, keepParent, keepNbr⟩
  have hp₀ := clampUnit_nonneg (p_seq (m₀ + t) (extendPrefix u))
  have hp₁ := clampUnit_le_one (p_seq (m₀ + t) (extendPrefix u))
  have hq₀ := clampUnit_nonneg (q_seq (m₀ + t) (extendPrefix u))
  have hq₁ := clampUnit_le_one (q_seq (m₀ + t) (extendPrefix u))
  have hr₀ := clampUnit_nonneg (r_seq (m₀ + t) (extendPrefix u))
  have hr₁ := clampUnit_le_one (r_seq (m₀ + t) (extendPrefix u))
  dsimp [modelBStepWeight]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (dupDivNbrWeight_nonneg hp₀ hp₁ keepNbr)
  · cases isDup <;> simp <;> linarith
  · split_ifs <;> positivity
  · cases keepParent <;> simp <;> linarith

private lemma sum_ite_val_lt {N n' : ℕ} (hn'1 : 1 ≤ n') (hn'N : n' ≤ N) :
    ∑ v : Fin N, (if v.val < n' then (n' : ℝ)⁻¹ else 0) = 1 := by
  let S : Finset (Fin N) := Finset.univ.filter fun v : Fin N ↦ v.val < n'
  have hcard : #S = n' := by
    have hbij : Finset.image (Fin.castLE hn'N) Finset.univ = S := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
      refine ⟨?_, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
      rintro ⟨x, rfl⟩; exact x.isLt
    rw [← hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hn'N), Finset.card_univ,
      Fintype.card_fin]
  have hsum : ∑ v : Fin N, (if v.val < n' then (n' : ℝ)⁻¹ else 0) = ∑ _ ∈ S, (n' : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
  have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hn'_ne]

private lemma sum_modelBStepPart {N n' : ℕ} (hn'1 : 1 ≤ n') (hn'N : n' ≤ N)
    (p' q_part r' : ℝ) :
    (∑ x : Fin N, ∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
      q_part * (if x.val < n' then (n' : ℝ)⁻¹ else 0) *
        (if x_1 = true then r' else 1 - r') * dupDivNbrWeight p' x_2) = q_part := by
  have hnbr (x : Fin N) (x_1 : Bool) :
      (∑ x_2 : Fin N → Bool,
        q_part * (if x.val < n' then (n' : ℝ)⁻¹ else 0) *
          (if x_1 = true then r' else 1 - r') * dupDivNbrWeight p' x_2) =
        q_part * (if x.val < n' then (n' : ℝ)⁻¹ else 0) *
          (if x_1 = true then r' else 1 - r') := by
    rw [← Finset.mul_sum, sum_dupDivNbrWeight, mul_one]
  have hbool (x : Fin N) :
      (∑ x_1 : Bool, q_part * (if x.val < n' then (n' : ℝ)⁻¹ else 0) *
        (if x_1 = true then r' else 1 - r')) =
        q_part * (if x.val < n' then (n' : ℝ)⁻¹ else 0) := by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  simp_rw [hnbr, hbool]
  rw [← Finset.mul_sum, sum_ite_val_lt hn'1 hn'N, mul_one]

private lemma sum_modelBStepWeight {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ)
    (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) :
    ∑ y : ddStepOutcome m₀ (t + 1), modelBStepWeight G₀ p_seq q_seq r_seq t u y = 1 := by
  let N := max m₀ 1 + t
  let ω₀ := extendPrefix u
  let n' := max 1 (min (modelBGraphPairAt G₀ t ω₀).1 N)
  let p' := clampUnit (p_seq (m₀ + t) ω₀)
  let q' := clampUnit (q_seq (m₀ + t) ω₀)
  let r' := clampUnit (r_seq (m₀ + t) ω₀)
  change ∑ y : Bool × Fin N × Bool × (Fin N → Bool),
    (if y.1 then q' else 1 - q') * (if y.2.1.val < n' then (n' : ℝ)⁻¹ else 0) *
      (if y.2.2.1 then r' else 1 - r') * dupDivNbrWeight p' y.2.2.2 = 1
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [sum_modelBStepPart (by omega) (by omega), sum_modelBStepPart (by omega) (by omega)]
  ring

private def modelBKernel {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ) :
    Kernel (∀ i : Finset.Iic t, ddStepOutcome m₀ i) (ddStepOutcome m₀ (t + 1)) where
  toFun u := finiteWeightMeasure (modelBStepWeight G₀ p_seq q_seq r_seq t u)
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelModelBKernel {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ) :
    IsMarkovKernel (modelBKernel G₀ p_seq q_seq r_seq t) :=
  ⟨fun u ↦ isProbabilityMeasure_finiteWeightMeasure
    (modelBStepWeight_nonneg G₀ p_seq q_seq r_seq t u)
    (sum_modelBStepWeight G₀ p_seq q_seq r_seq t u)⟩

/-- Canonical trajectory probability measure on `ddTrajSpace m₀` for Model B with adapted
(or deterministic) parameter processes `(p_seq, q_seq, r_seq)`. -/
def modelBMeasure {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) : Measure (ddTrajSpace m₀) :=
  Kernel.traj (modelBKernel G₀ p_seq q_seq r_seq) 0 default

/-- `modelBMeasure G₀ p_seq q_seq r_seq` is a probability measure. -/
instance instIsProbabilityMeasureModelBMeasure {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) :
    IsProbabilityMeasure (modelBMeasure G₀ p_seq q_seq r_seq) := by
  dsimp [modelBMeasure]; infer_instance

/-- Trajectory probability measure for Model B with deterministic sequences `(p, q, r)`. -/
def modelBDetMeasure {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p q r : ℕ → ℝ) : Measure (ddTrajSpace m₀) :=
  modelBMeasure G₀ (fun k _ ↦ p k) (fun k _ ↦ q k) (fun k _ ↦ r k)

theorem modelBDetMeasure_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p q r : ℕ → ℝ) :
    modelBDetMeasure G₀ p q r =
      modelBMeasure G₀ (fun k _ ↦ p k) (fun k _ ↦ q k) (fun k _ ↦ r k) := by rfl

/-- `modelBDetMeasure G₀ p q r` is a probability measure. -/
instance instIsProbabilityMeasureModelBDetMeasure {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p q r : ℕ → ℝ) :
    IsProbabilityMeasure (modelBDetMeasure G₀ p q r) := by
  dsimp [modelBDetMeasure]; infer_instance

private lemma sum_valid_fin_to_fin_n {N n : ℕ} (hnN : n ≤ N) (g : Fin n → ℝ) :
    ∑ v_raw : Fin N, (if hv : v_raw.val < n then g ⟨v_raw.val, hv⟩ else 0) = ∑ v : Fin n, g v := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin N ↦ v.val < n)]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ ¬ v.val < n),
      (if hv : v.val < n then g ⟨v.val, hv⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun v hv ↦
      dite_eq_right_iff.mpr fun hv' ↦ absurd hv' (Finset.mem_filter.mp hv).2
  rw [hzero, add_zero]
  refine (Finset.sum_nbij (Fin.castLE hnN)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩)
    (Fin.castLE_injective hnN).injOn
    (fun v_raw hv ↦ ⟨⟨v_raw.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun v _ ↦ by simp [v.isLt])).symm

private def prodBoolWeight {ι : Type*} [Fintype ι] (p : ℝ) (f : ι → Bool) : ℝ :=
  ∏ i : ι, if f i then 1 - p else p

private lemma sum_prodBoolWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ f : ι → Bool, prodBoolWeight p f = 1 := by
  simp_rw [prodBoolWeight]
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then 1 - p else p)]; simp

private lemma sum_keepNbr_split {N n : ℕ} (hnN : n ≤ N) (p : ℝ)
    (h : (Fin n → Bool) → ℝ) :
    ∑ keepNbr_raw : Fin N → Bool,
      dupDivNbrWeight p keepNbr_raw *
        h (fun u : Fin n ↦ keepNbr_raw ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩) =
      ∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr * h keepNbr := by
  let R := {w : Fin N // ¬ w.val < n}
  let eSplit : Fin N ≃ Fin n ⊕ R :=
    { toFun := fun w ↦ if hw : w.val < n then Sum.inl ⟨w.val, hw⟩ else Sum.inr ⟨w, hw⟩
      invFun := Sum.elim (Fin.castLE hnN) Subtype.val
      left_inv := fun w ↦ by dsimp; split_ifs with hw <;> exact Fin.ext rfl
      right_inv := fun z ↦ by
        rcases z with v | ⟨w, hw⟩
        · simp [v.isLt]
        · simp [hw] }
  let eNbr : (Fin N → Bool) ≃ (Fin n → Bool) × (R → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) eSplit).trans
      (Equiv.sumArrowEquivProdArrow (Fin n) R Bool)
  rw [Fintype.sum_equiv eNbr _ (fun pair : (Fin n → Bool) × (R → Bool) ↦
    (dupDivNbrWeight p pair.1 * prodBoolWeight p pair.2) * h pair.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun keepNbr _ ↦ ?_
    have hmul : ∑ keepRest : R → Bool,
        (dupDivNbrWeight p keepNbr * prodBoolWeight p keepRest) * h keepNbr =
        (dupDivNbrWeight p keepNbr * h keepNbr) *
          ∑ keepRest : R → Bool, prodBoolWeight p keepRest := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, sum_prodBoolWeight (ι := R), mul_one]
  · intro keepNbr_raw
    have hwt : dupDivNbrWeight p keepNbr_raw =
        dupDivNbrWeight p (eNbr keepNbr_raw).1 * prodBoolWeight p (eNbr keepNbr_raw).2 := by
      simp only [dupDivNbrWeight_def, prodBoolWeight]
      rw [Fintype.prod_equiv eSplit
        (fun w : Fin N ↦ if keepNbr_raw w = true then 1 - p else p)
        (fun z : Fin n ⊕ R ↦ if keepNbr_raw (eSplit.symm z) = true then 1 - p else p)
        (fun w ↦ by simp), Fintype.prod_sum_type]
      rfl
    have hfn : (fun u : Fin n ↦ keepNbr_raw ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩) =
        (eNbr keepNbr_raw).1 := by
      ext u; simp [eNbr, eSplit]; rfl
    rw [hwt, hfn]

private lemma integral_modelBKernel {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i)
    (hp₀ : 0 ≤ p_seq (m₀ + t) (extendPrefix u)) (hp₁ : p_seq (m₀ + t) (extendPrefix u) ≤ 1)
    (hq₀ : 0 ≤ q_seq (m₀ + t) (extendPrefix u)) (hq₁ : q_seq (m₀ + t) (extendPrefix u) ≤ 1)
    (hr₀ : 0 ≤ r_seq (m₀ + t) (extendPrefix u)) (hr₁ : r_seq (m₀ + t) (extendPrefix u) ≤ 1)
    (fDup : SimpleGraph (Fin ((modelBGraphPairAt G₀ t (extendPrefix u)).1 + 1)) → ℝ)
    (fDel : SimpleGraph (Fin (modelBGraphPairAt G₀ t (extendPrefix u)).1) → ℝ) :
    (∫ y,
      (let st := modelBGraphPairAt G₀ t (extendPrefix u)
       let hbounds := modelBGraphPairAt_fst_bounds hm₀ G₀ t (extendPrefix u)
       let v : Fin st.1 := if hv : y.2.1.val < st.1 then ⟨y.2.1.val, hv⟩ else ⟨0, hbounds.1⟩
       let keepNbr : Fin st.1 → Bool :=
         fun w ↦ y.2.2.2 ⟨w.val, lt_of_lt_of_le w.isLt hbounds.2⟩
       if y.1 then fDup (dupDivStepGraph st.2 v y.2.2.1 keepNbr)
       else fDel (delOnlyStepGraph st.2 v)) ∂modelBKernel G₀ p_seq q_seq r_seq t u) =
      modelBStepExpectation (p_seq (m₀ + t) (extendPrefix u))
        (q_seq (m₀ + t) (extendPrefix u)) (r_seq (m₀ + t) (extendPrefix u))
        (modelBGraphPairAt G₀ t (extendPrefix u)).2 fDup fDel := by
  let ω₀ := extendPrefix u
  let st := modelBGraphPairAt G₀ t ω₀
  have hbounds := modelBGraphPairAt_fst_bounds hm₀ G₀ t ω₀
  have h1 : 1 ≤ st.1 := hbounds.1
  have h2 : st.1 ≤ max m₀ 1 + t := hbounds.2
  have hn' : max 1 (min st.1 (max m₀ 1 + t)) = st.1 := by omega
  let p := p_seq (m₀ + t) ω₀
  let q := q_seq (m₀ + t) ω₀
  let r := r_seq (m₀ + t) ω₀
  have hclamp : clampUnit p = p ∧ clampUnit q = q ∧ clampUnit r = r :=
    ⟨clampUnit_eq_self hp₀ hp₁, clampUnit_eq_self hq₀ hq₁, clampUnit_eq_self hr₀ hr₁⟩
  dsimp [modelBKernel]
  rw [integral_finiteWeightMeasure (modelBStepWeight_nonneg G₀ p_seq q_seq r_seq t u)]
  let N := max m₀ 1 + t
  change ∑ y : Bool × Fin N × Bool × (Fin N → Bool),
    ((if y.1 then clampUnit q else 1 - clampUnit q) *
      (if y.2.1.val < max 1 (min st.1 N) then ((max 1 (min st.1 N) : ℕ) : ℝ)⁻¹ else 0) *
      (if y.2.2.1 then clampUnit r else 1 - clampUnit r) *
      dupDivNbrWeight (clampUnit p) y.2.2.2) *
      (if y.1 then
        fDup (dupDivStepGraph st.2
          (if hv : y.2.1.val < st.1 then ⟨y.2.1.val, hv⟩ else ⟨0, h1⟩) y.2.2.1
          (fun w ↦ y.2.2.2 ⟨w.val, lt_of_lt_of_le w.isLt h2⟩))
       else
        fDel (delOnlyStepGraph st.2
          (if hv : y.2.1.val < st.1 then ⟨y.2.1.val, hv⟩ else ⟨0, h1⟩))) =
    modelBStepExpectation p q r st.2 fDup fDel
  rw [hn', hclamp.1, hclamp.2.1, hclamp.2.2]
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  have htrue :
      (∑ x : Fin N, ∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
        (q * (if x.val < st.1 then (st.1 : ℝ)⁻¹ else 0) *
          (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
          fDup (dupDivStepGraph st.2
            (if hv : x.val < st.1 then ⟨x.val, hv⟩ else ⟨0, h1⟩) x_1
            (fun w ↦ x_2 ⟨w.val, lt_of_lt_of_le w.isLt h2⟩))) =
        q * dupDivExpectation p r st.2 fDup := by
    have hsplit_v (x : Fin N) :
        (∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
          (q * (if x.val < st.1 then (st.1 : ℝ)⁻¹ else 0) *
            (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
            fDup (dupDivStepGraph st.2
              (if hv : x.val < st.1 then ⟨x.val, hv⟩ else ⟨0, h1⟩) x_1
              (fun w ↦ x_2 ⟨w.val, lt_of_lt_of_le w.isLt h2⟩))) =
          if hv : x.val < st.1 then
            (q * (st.1 : ℝ)⁻¹) * ∑ keepParent : Bool, (if keepParent = true then r else 1 - r) *
              ∑ keepNbr : Fin st.1 → Bool,
                dupDivNbrWeight p keepNbr *
                  fDup (dupDivStepGraph st.2 ⟨x.val, hv⟩ keepParent keepNbr)
          else 0 := by
      split_ifs with hv
      · simp only [← Finset.mul_sum, mul_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun keepParent _ ↦
          congrArg ((if keepParent = true then r else 1 - r) * ·) ?_
        exact sum_keepNbr_split h2 p
          (fun keepNbr ↦ fDup (dupDivStepGraph st.2 ⟨x.val, hv⟩ keepParent keepNbr))
      · simp
    simp_rw [hsplit_v]
    rw [sum_valid_fin_to_fin_n h2 (fun v : Fin st.1 ↦
      (q * (st.1 : ℝ)⁻¹) * ∑ keepParent : Bool, (if keepParent = true then r else 1 - r) *
        ∑ keepNbr : Fin st.1 → Bool,
          dupDivNbrWeight p keepNbr * fDup (dupDivStepGraph st.2 v keepParent keepNbr)),
      dupDivExpectation_def, ← Finset.mul_sum]
    ring
  have hfalse :
      (∑ x : Fin N, ∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
        ((1 - q) * (if x.val < st.1 then (st.1 : ℝ)⁻¹ else 0) *
          (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
          fDel (delOnlyStepGraph st.2
            (if hv : x.val < st.1 then ⟨x.val, hv⟩ else ⟨0, h1⟩))) =
        (1 - q) * ((st.1 : ℝ)⁻¹ * ∑ v : Fin st.1, fDel (delOnlyStepGraph st.2 v)) := by
    have hsplit_v (x : Fin N) :
        (∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
          ((1 - q) * (if x.val < st.1 then (st.1 : ℝ)⁻¹ else 0) *
            (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
            fDel (delOnlyStepGraph st.2
              (if hv : x.val < st.1 then ⟨x.val, hv⟩ else ⟨0, h1⟩))) =
          if hv : x.val < st.1 then
            (1 - q) * ((st.1 : ℝ)⁻¹ * fDel (delOnlyStepGraph st.2 ⟨x.val, hv⟩))
          else 0 := by
      split_ifs with hv
      · simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dupDivNbrWeight]
        simp only [mul_one, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        ring
      · simp
    simp_rw [hsplit_v]
    rw [sum_valid_fin_to_fin_n h2 (fun v : Fin st.1 ↦
      (1 - q) * ((st.1 : ℝ)⁻¹ * fDel (delOnlyStepGraph st.2 v)))]
    simp_rw [← Finset.mul_sum]
  rw [modelBStepExpectation_def]
  exact congrArg₂ (· + ·) htrue hfalse

/-- General one-step conditional expectation formula for any pair observable `g(st_{m-1}, st_m)`
of Model B at time `m ≥ m₀ + 1`. -/
theorem condExp_modelBGraphPair_pair_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hp_ad : StronglyAdapted (ddFiltration m₀) p_seq)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hr_ad : StronglyAdapted (ddFiltration m₀) r_seq)
    (hp₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] p_seq (m - 1))
    (hp₁ : p_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hr₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] r_seq (m - 1))
    (hr₁ : r_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (g : (Σ n : ℕ, SimpleGraph (Fin n)) → (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦
        g (modelBGraphPairAt G₀ (m - 1 - m₀) ω) (modelBGraphPairAt G₀ (m - m₀) ω) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦ modelBStepExpectation (p_seq (m - 1) ω) (q_seq (m - 1) ω) (r_seq (m - 1) ω)
        (modelBGraph G₀ (m - 1) ω)
        (fun H ↦ g (modelBGraphPairAt G₀ (m - 1 - m₀) ω) ⟨_, H⟩)
        (fun H ↦ g (modelBGraphPairAt G₀ (m - 1 - m₀) ω) ⟨_, H⟩) := by
  set t := m - 1 - m₀
  have hm_eq : m - 1 = m₀ + t := by omega
  have hm_sub : m - m₀ = t + 1 := by omega
  let Φ : (∀ i : Finset.Iic t, ddStepOutcome m₀ i) → ddStepOutcome m₀ (t + 1) → ℝ := fun u y ↦
    g (modelBGraphPairAt G₀ t (extendPrefix u))
      (modelBStepPair m₀ t (modelBGraphPairAt G₀ t (extendPrefix u)) y)
  have hΦ_eq : (fun ω : ddTrajSpace m₀ ↦
      g (modelBGraphPairAt G₀ (m - 1 - m₀) ω) (modelBGraphPairAt G₀ (m - m₀) ω)) =
      fun ω ↦ Φ (frestrictLe t ω) (ω (t + 1)) := by
    ext ω
    have hprev : modelBGraphPairAt G₀ t (extendPrefix (frestrictLe t ω)) =
        modelBGraphPairAt G₀ t ω :=
      modelBGraphPairAt_congr G₀ t fun s hs ↦ extendPrefix_apply_of_le _ hs
    rw [hm_sub]; dsimp [Φ, modelBGraphPairAt]; rw [hprev]
  have hce : (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦ Φ (frestrictLe t ω) (ω (t + 1)) |
      ddFiltration m₀ (m₀ + t)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦ ∫ y, Φ (frestrictLe t ω) y ∂modelBKernel G₀ p_seq q_seq r_seq t (frestrictLe t ω) :=
    condExp_traj_step (modelBKernel G₀ p_seq q_seq r_seq) t Φ
  have hfil : ddFiltration m₀ (m - 1) = ddFiltration m₀ (m₀ + t) := by rw [hm_eq]
  rw [hΦ_eq, hfil]
  filter_upwards [hce, hp₀, hp₁, hq₀, hq₁, hr₀, hr₁]
    with ω hce_ω hp₀_ω hp₁_ω hq₀_ω hq₁_ω hr₀_ω hr₁_ω
  rw [hce_ω]
  have hp_ext : p_seq (m₀ + t) (extendPrefix (frestrictLe t ω)) = p_seq (m - 1) ω := by
    rw [← hm_eq]; exact stronglyMeasurable_ddFiltration_apply_extendPrefix (hp_ad (m - 1)) ω
  have hq_ext : q_seq (m₀ + t) (extendPrefix (frestrictLe t ω)) = q_seq (m - 1) ω := by
    rw [← hm_eq]; exact stronglyMeasurable_ddFiltration_apply_extendPrefix (hq_ad (m - 1)) ω
  have hr_ext : r_seq (m₀ + t) (extendPrefix (frestrictLe t ω)) = r_seq (m - 1) ω := by
    rw [← hm_eq]; exact stronglyMeasurable_ddFiltration_apply_extendPrefix (hr_ad (m - 1)) ω
  have hprev : modelBGraphPairAt G₀ t (extendPrefix (frestrictLe t ω)) =
      modelBGraphPairAt G₀ t ω :=
    modelBGraphPairAt_congr G₀ t fun s hs ↦ extendPrefix_apply_of_le _ hs
  have hint_eq :
      (∫ y, Φ (frestrictLe t ω) y ∂modelBKernel G₀ p_seq q_seq r_seq t (frestrictLe t ω)) =
        ∫ y,
          (let st := modelBGraphPairAt G₀ t (extendPrefix (frestrictLe t ω))
           let hbounds := modelBGraphPairAt_fst_bounds hm₀ G₀ t (extendPrefix (frestrictLe t ω))
           let v : Fin st.1 := if hv : y.2.1.val < st.1 then ⟨y.2.1.val, hv⟩ else ⟨0, hbounds.1⟩
           let keepNbr : Fin st.1 → Bool :=
             fun w ↦ y.2.2.2 ⟨w.val, lt_of_lt_of_le w.isLt hbounds.2⟩
           if y.1 then g st ⟨st.1 + 1, dupDivStepGraph st.2 v y.2.2.1 keepNbr⟩
           else g st ⟨st.1, delOnlyStepGraph st.2 v⟩)
          ∂modelBKernel G₀ p_seq q_seq r_seq t (frestrictLe t ω) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hbounds := modelBGraphPairAt_fst_bounds hm₀ G₀ t (extendPrefix (frestrictLe t ω))
    dsimp [Φ, modelBStepPair]
    simp only [hbounds.1, hbounds.2, ↓reduceDIte]
    cases y.1 <;> rfl
  rw [hint_eq, integral_modelBKernel hm₀ G₀ p_seq q_seq r_seq (frestrictLe t ω)
    (hp_ext ▸ hp₀_ω) (hp_ext ▸ hp₁_ω) (hq_ext ▸ hq₀_ω) (hq_ext ▸ hq₁_ω)
    (hr_ext ▸ hr₀_ω) (hr_ext ▸ hr₁_ω)
    (fun H ↦ g (modelBGraphPairAt G₀ t (extendPrefix (frestrictLe t ω))) ⟨_, H⟩)
    (fun H ↦ g (modelBGraphPairAt G₀ t (extendPrefix (frestrictLe t ω))) ⟨_, H⟩),
    hp_ext, hq_ext, hr_ext, hprev]
  rfl

/-- One-step conditional expectation formula for any observable `F ⟨N_m, G_m⟩` of Model B. -/
theorem condExp_modelBGraphPair_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hp_ad : StronglyAdapted (ddFiltration m₀) p_seq)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hr_ad : StronglyAdapted (ddFiltration m₀) r_seq)
    (hp₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] p_seq (m - 1))
    (hp₁ : p_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hr₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] r_seq (m - 1))
    (hr₁ : r_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (F : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦ F (modelBGraphPairAt G₀ (m - m₀) ω) |
        ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦ modelBStepExpectation (p_seq (m - 1) ω) (q_seq (m - 1) ω) (r_seq (m - 1) ω)
        (modelBGraph G₀ (m - 1) ω) (fun H ↦ F ⟨_, H⟩) (fun H ↦ F ⟨_, H⟩) :=
  condExp_modelBGraphPair_pair_succ hm₀ hm G₀ hp_ad hq_ad hr_ad hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
    (fun _ st ↦ F st)

/-- One-step conditional expectation of `N_{m,k}` given `ℱ_{m - 1}` in Model B. -/
theorem condExp_modelBDegreeCount_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hp_ad : StronglyAdapted (ddFiltration m₀) p_seq)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hr_ad : StronglyAdapted (ddFiltration m₀) r_seq)
    (hp₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] p_seq (m - 1))
    (hp₁ : p_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hr₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] r_seq (m - 1))
    (hr₁ : r_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (k : ℕ) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦ (modelBDegreeCount G₀ m k ω : ℝ) |
        ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦ modelBStepExpectation (p_seq (m - 1) ω) (q_seq (m - 1) ω) (r_seq (m - 1) ω)
        (modelBGraph G₀ (m - 1) ω)
        (fun H ↦ (degreeCount H k : ℝ)) (fun H ↦ (degreeCount H k : ℝ)) :=
  condExp_modelBGraphPair_succ hm₀ hm G₀ hp_ad hq_ad hr_ad hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
    (fun st ↦ (degreeCount st.2 k : ℝ))

/-- One-step conditional expectation of `N_{m,k} - N_{m-1,k}` given `ℱ_{m - 1}` in Model B. -/
theorem condExp_sub_modelBDegreeCount_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hp_ad : StronglyAdapted (ddFiltration m₀) p_seq)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hr_ad : StronglyAdapted (ddFiltration m₀) r_seq)
    (hp₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] p_seq (m - 1))
    (hp₁ : p_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (hr₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] r_seq (m - 1))
    (hr₁ : r_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1)
    (k : ℕ) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦
        (modelBDegreeCount G₀ m k ω : ℝ) - (modelBDegreeCount G₀ (m - 1) k ω : ℝ) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦ modelBStepExpectation (p_seq (m - 1) ω) (q_seq (m - 1) ω) (r_seq (m - 1) ω)
        (modelBGraph G₀ (m - 1) ω)
        (fun H ↦ (degreeCount H k : ℝ) - (modelBDegreeCount G₀ (m - 1) k ω : ℝ))
        (fun H ↦ (degreeCount H k : ℝ) - (modelBDegreeCount G₀ (m - 1) k ω : ℝ)) :=
  condExp_modelBGraphPair_pair_succ hm₀ hm G₀ hp_ad hq_ad hr_ad hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
    (fun st₁ st₂ ↦ (degreeCount st₂.2 k : ℝ) - (degreeCount st₁.2 k : ℝ))

/-- Clamping deterministic parameter sequences to `[0, 1]` leaves `modelBDetMeasure` unchanged. -/
theorem modelBDetMeasure_clampUnit {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p q r : ℕ → ℝ) :
    modelBDetMeasure G₀ p q r = modelBDetMeasure G₀ (fun k ↦ clampUnit (p k))
      (fun k ↦ clampUnit (q k)) (fun k ↦ clampUnit (r k)) := by
  have hkern : modelBKernel G₀ (fun k _ ↦ p k) (fun k _ ↦ q k) (fun k _ ↦ r k) =
      modelBKernel G₀ (fun k _ ↦ clampUnit (p k)) (fun k _ ↦ clampUnit (q k))
        (fun k _ ↦ clampUnit (r k)) := by
    funext t; ext u : 1; dsimp [modelBKernel]; congr 1; funext y; simp [modelBStepWeight]
  simp only [modelBDetMeasure_def, modelBMeasure, hkern]

/-- Conditional probability `ℙ((ω (t + 1)).1 = true | ℱ_{m₀ + t}) = q_seq (m₀ + t)` in Model B. -/
theorem condExp_modelB_isDup_at {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq : ℕ → ddTrajSpace m₀ → ℝ) {q_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (r_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ)
    (hq_sm : StronglyMeasurable[ddFiltration m₀ (m₀ + t)] (q_seq (m₀ + t)))
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m₀ + t))
    (hq₁ : q_seq (m₀ + t) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦
        if (ω (t + 1)).1 = true then (1 : ℝ) else 0 |
          ddFiltration m₀ (m₀ + t)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m₀ + t) := by
  let Φ : (∀ i : Finset.Iic t, ddStepOutcome m₀ i) → ddStepOutcome m₀ (t + 1) → ℝ :=
    fun _ y ↦ if y.1 = true then 1 else 0
  have hce : (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦ Φ (frestrictLe t ω) (ω (t + 1)) |
      ddFiltration m₀ (m₀ + t)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq]
      fun ω ↦ ∫ y, Φ (frestrictLe t ω) y ∂modelBKernel G₀ p_seq q_seq r_seq t (frestrictLe t ω) :=
    condExp_traj_step (modelBKernel G₀ p_seq q_seq r_seq) t Φ
  filter_upwards [hce, hq₀, hq₁] with ω hce_ω hq₀_ω hq₁_ω
  rw [hce_ω]; dsimp [Φ, modelBKernel]
  rw [integral_finiteWeightMeasure (modelBStepWeight_nonneg G₀ p_seq q_seq r_seq t _)]
  let N := max m₀ 1 + t; let ω₀ := extendPrefix (frestrictLe t ω)
  let n' := max 1 (min (modelBGraphPairAt G₀ t ω₀).1 N)
  let p' := clampUnit (p_seq (m₀ + t) ω₀); let q' := clampUnit (q_seq (m₀ + t) ω₀)
  let r' := clampUnit (r_seq (m₀ + t) ω₀)
  have hsum : (∑ y : ddStepOutcome m₀ (t + 1), modelBStepWeight G₀ p_seq q_seq r_seq t
      (frestrictLe t ω) y * (if y.1 = true then (1 : ℝ) else 0)) = q' := by
    change ∑ y : Bool × Fin N × Bool × (Fin N → Bool),
      ((if y.1 then q' else 1 - q') * (if y.2.1.val < n' then (n' : ℝ)⁻¹ else 0) *
        (if y.2.2.1 then r' else 1 - r') * dupDivNbrWeight p' y.2.2.2) *
        (if y.1 = true then 1 else 0) = q'
    simp only [Fintype.sum_prod_type]; rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    exact sum_modelBStepPart (by omega) (by omega) p' q' r'
  have hq_ext : q_seq (m₀ + t) ω₀ = q_seq (m₀ + t) ω := by
    have h := stronglyMeasurable_ddFiltration_apply_extendPrefix hq_sm ω
    rwa [Nat.add_sub_cancel_left] at h
  rw [hsum]; dsimp [q']; rw [hq_ext, clampUnit_eq_self hq₀_ω hq₁_ω]

/-- Conditional probability `ℙ(step m is duplication | ℱ_{m - 1}) = q_{m - 1}` in Model B. -/
theorem condExp_modelB_isDup_succ {m₀ m : ℕ} (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (p_seq : ℕ → ddTrajSpace m₀ → ℝ)
    {q_seq : ℕ → ddTrajSpace m₀ → ℝ} (r_seq : ℕ → ddTrajSpace m₀ → ℝ)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hq₀ : 0 ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1))
    (hq₁ : q_seq (m - 1) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 1) :
    (modelBMeasure G₀ p_seq q_seq r_seq)[fun ω ↦
        if (ω (m - 1 - m₀ + 1)).1 = true then (1 : ℝ) else 0 |
          ddFiltration m₀ (m - 1)] =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq (m - 1) := by
  have hm_eq : m₀ + (m - 1 - m₀) = m - 1 := by omega
  have hraw := condExp_modelB_isDup_at G₀ p_seq r_seq (m - 1 - m₀)
    (hm_eq.symm ▸ hq_ad (m - 1)) (hm_eq.symm ▸ hq₀) (hm_eq.symm ▸ hq₁)
  simpa only [hm_eq] using hraw

end Papers.arxiv_2501_11077
