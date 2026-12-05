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
# Model A Stochastic Trajectory Process and Conditional Expectations

Canonical stochastic graph process `(G_m)_{m ≥ m₀}`, degree-count process `N_{m,k}`, Ionescu-Tulcea
probability measure `modelAMeasure`, and one-step conditional expectation bridges for Model A of
duplication-divergence random graphs with edge deletion (`arXiv:2501.11077v1`, under standard Lean
axioms).

## Main declarations

* Model A trajectory and degree counts: `Papers.«arxiv-2501.11077».modelAGraphAt`,
  `Papers.«arxiv-2501.11077».modelAGraph`, `Papers.«arxiv-2501.11077».modelAGraph_succ`,
  `Papers.«arxiv-2501.11077».modelADegreeCount`, `Papers.«arxiv-2501.11077».modelAMeasure`.
* Conditional expectation bridges and pathwise transitions:
  `Papers.«arxiv-2501.11077».condExp_modelAGraph_pair_succ`,
  `Papers.«arxiv-2501.11077».condExp_modelAGraph_succ`,
  `Papers.«arxiv-2501.11077».condExp_modelADegreeCount_succ`,
  `Papers.«arxiv-2501.11077».condExp_sub_modelADegreeCount_succ`,
  `Papers.«arxiv-2501.11077».condExp_sq_sub_modelADegreeCount_succ`,
  `Papers.«arxiv-2501.11077».ae_forall_modelAGraph_step`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Section 2 (`\label{sec:newmodel}`, lines 214–225) and Section 3 (`\label{sec:results}`,
  lines 252–255): `modelAGraph`, `modelADegreeCount`, and `modelAMeasure`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Model A trajectory process, canonical probability measure, and conditional expectation -/

/-- Recursive graph trajectory `(G_{m₀ + t})_{t ≥ 0}` for Model A on `ddTrajSpace m₀`. -/
def modelAGraphAt {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) :
    (t : ℕ) → ddTrajSpace m₀ → SimpleGraph (Fin (m₀ + t))
  | 0, _ => castFinGraph (Nat.add_zero m₀).symm G₀
  | t + 1, ω =>
    if hm₀ : 1 ≤ m₀ then
      let hmax : max m₀ 1 + t = m₀ + t := by omega
      let (isDup, v_raw, keepParent, keepNbr_raw) := ω (t + 1)
      let v : Fin (m₀ + t) := Fin.cast hmax v_raw
      let keepNbr : Fin (m₀ + t) → Bool := fun u ↦ keepNbr_raw (Fin.cast hmax.symm u)
      if isDup then dupDivStepGraph (modelAGraphAt G₀ t ω) v keepParent keepNbr
      else delAddStepGraph (modelAGraphAt G₀ t ω) v
    else ⊥

@[simp] theorem modelAGraphAt_zero {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    modelAGraphAt G₀ 0 ω = castFinGraph (Nat.add_zero m₀).symm G₀ := by rfl

/-- Step equation for `modelAGraphAt G₀ (t + 1) ω` when `1 ≤ m₀`. -/
theorem modelAGraphAt_succ {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (t : ℕ) (ω : ddTrajSpace m₀) :
    modelAGraphAt G₀ (t + 1) ω =
      let hmax : max m₀ 1 + t = m₀ + t := by omega
      let (isDup, v_raw, keepParent, keepNbr_raw) := ω (t + 1)
      let v : Fin (m₀ + t) := Fin.cast hmax v_raw
      let keepNbr : Fin (m₀ + t) → Bool := fun u ↦ keepNbr_raw (Fin.cast hmax.symm u)
      if isDup then dupDivStepGraph (modelAGraphAt G₀ t ω) v keepParent keepNbr
      else delAddStepGraph (modelAGraphAt G₀ t ω) v := by
  dsimp [modelAGraphAt]
  split_ifs
  rfl

/-- `modelAGraphAt G₀ t` depends only on trajectory coordinates `≤ t`. -/
theorem modelAGraphAt_congr {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (t : ℕ)
    {ω₁ ω₂ : ddTrajSpace m₀} (h : ∀ s ≤ t, ω₁ s = ω₂ s) :
    modelAGraphAt G₀ t ω₁ = modelAGraphAt G₀ t ω₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases hm₀ : 1 ≤ m₀
    · simp only [modelAGraphAt_succ hm₀]
      rw [ih fun s hs ↦ h s (Nat.le_succ_of_le hs), h (t + 1) le_rfl]
    · simp [modelAGraphAt, hm₀]

/-- Model A graph `G_m` at integer time `m ≥ m₀` on `ddTrajSpace m₀`. -/
def modelAGraph {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ) (hm : m₀ ≤ m)
    (ω : ddTrajSpace m₀) : SimpleGraph (Fin m) :=
  castFinGraph (by omega) (modelAGraphAt G₀ (m - m₀) ω)

theorem modelAGraph_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ) (hm : m₀ ≤ m)
    (ω : ddTrajSpace m₀) :
    modelAGraph G₀ m hm ω = castFinGraph (by omega) (modelAGraphAt G₀ (m - m₀) ω) := by rfl

@[simp] theorem modelAGraph_init {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    modelAGraph G₀ m₀ le_rfl ω = G₀ := by
  have h : ∀ (d : ℕ) (hd : d = 0) (hm : m₀ + d = m₀),
      castFinGraph hm (modelAGraphAt G₀ d ω) = G₀ := by
    rintro _ rfl hm; simp
  rw [modelAGraph_def]
  exact h (m₀ - m₀) (Nat.sub_self m₀) (by omega)

/-- `modelAGraph G₀ m hm` depends only on trajectory coordinates `≤ m - m₀`. -/
theorem modelAGraph_congr {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m : ℕ) (hm : m₀ ≤ m)
    {ω₁ ω₂ : ddTrajSpace m₀} (h : ∀ s ≤ m - m₀, ω₁ s = ω₂ s) :
    modelAGraph G₀ m hm ω₁ = modelAGraph G₀ m hm ω₂ := by
  simp only [modelAGraph_def]
  rw [modelAGraphAt_congr G₀ (m - m₀) h]

private lemma castFinGraph_dupDivStepGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (v : Fin m) (keepParent : Bool) (keepNbr : Fin m → Bool) :
    castFinGraph (congrArg (· + 1) h) (dupDivStepGraph G v keepParent keepNbr) =
      dupDivStepGraph (castFinGraph h G) (Fin.cast h v) keepParent
        (fun u ↦ keepNbr (Fin.cast h.symm u)) := by
  cases h; simp

private lemma castFinGraph_delAddStepGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (v : Fin m) :
    castFinGraph (congrArg (· + 1) h) (delAddStepGraph G v) =
      delAddStepGraph (castFinGraph h G) (Fin.cast h v) := by
  cases h; simp

/-- One-step transition identity expressing `modelAGraph G₀ m` in terms of
`modelAGraph G₀ (m - 1)` and `ω ((m - 1 - m₀) + 1)`. -/
theorem modelAGraph_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    modelAGraph G₀ m (by omega) ω =
      let hidx : max m₀ 1 + (m - 1 - m₀) = m - 1 := by omega
      let y := ω ((m - 1 - m₀) + 1)
      let v : Fin (m - 1) := Fin.cast hidx y.2.1
      let keepNbr : Fin (m - 1) → Bool := fun u ↦ y.2.2.2 (Fin.cast hidx.symm u)
      castFinGraph (by omega : m - 1 + 1 = m)
        (if y.1 then dupDivStepGraph (modelAGraph G₀ (m - 1) (by omega) ω) v y.2.2.1 keepNbr
         else delAddStepGraph (modelAGraph G₀ (m - 1) (by omega) ω) v) := by
  have hprev : modelAGraphAt G₀ (m - 1 - m₀) ω =
      castFinGraph (by omega : m - 1 = m₀ + (m - 1 - m₀))
        (modelAGraph G₀ (m - 1) (by omega) ω) := by
    simp [modelAGraph_def]
  have hstep : ∀ (d : ℕ) (hd : d = (m - 1 - m₀) + 1) (hmd : m₀ + d = m),
      castFinGraph hmd (modelAGraphAt G₀ d ω) =
        let hidx : max m₀ 1 + (m - 1 - m₀) = m - 1 := by omega
        let y := ω ((m - 1 - m₀) + 1)
        let v : Fin (m - 1) := Fin.cast hidx y.2.1
        let keepNbr : Fin (m - 1) → Bool := fun u ↦ y.2.2.2 (Fin.cast hidx.symm u)
        castFinGraph (by omega : m - 1 + 1 = m)
          (if y.1 then dupDivStepGraph (modelAGraph G₀ (m - 1) (by omega) ω) v y.2.2.1 keepNbr
           else delAddStepGraph (modelAGraph G₀ (m - 1) (by omega) ω) v) := by
    rintro _ rfl hmd
    rw [modelAGraphAt_succ hm₀, hprev]
    dsimp only
    rcases ω ((m - 1 - m₀) + 1) with ⟨isDup, v_raw, keepParent, keepNbr_raw⟩
    have hv : Fin.cast (by omega : max m₀ 1 + (m - 1 - m₀) = m₀ + (m - 1 - m₀)) v_raw =
        Fin.cast (by omega : m - 1 = m₀ + (m - 1 - m₀))
          (Fin.cast (by omega : max m₀ 1 + (m - 1 - m₀) = m - 1) v_raw) := Fin.ext rfl
    cases isDup
    · simp only [Bool.false_eq_true, ↓reduceIte, hv]
      rw [← castFinGraph_delAddStepGraph (by omega : m - 1 = m₀ + (m - 1 - m₀)),
        castFinGraph_trans]
    · simp only [↓reduceIte, hv]
      have hnbr : (fun u : Fin (m₀ + (m - 1 - m₀)) ↦
          keepNbr_raw (Fin.cast (by omega : m₀ + (m - 1 - m₀) = max m₀ 1 + (m - 1 - m₀)) u)) =
          fun u ↦ keepNbr_raw (Fin.cast (by omega : m - 1 = max m₀ 1 + (m - 1 - m₀))
            (Fin.cast (by omega : m₀ + (m - 1 - m₀) = m - 1) u)) :=
        funext fun _ ↦ congrArg keepNbr_raw (Fin.ext rfl)
      have hdup := castFinGraph_dupDivStepGraph (by omega : m - 1 = m₀ + (m - 1 - m₀))
        (modelAGraph G₀ (m - 1) (by omega) ω)
        (Fin.cast (by omega : max m₀ 1 + (m - 1 - m₀) = m - 1) v_raw) keepParent
        (fun u ↦ keepNbr_raw (Fin.cast (by omega : m - 1 = max m₀ 1 + (m - 1 - m₀)) u))
      rw [hnbr, ← hdup, castFinGraph_trans]
  rw [modelAGraph_def]
  exact hstep (m - m₀) (by omega) (by omega)

/-- Number `N_{m,k}` of vertices of degree `k` at time `m` in Model A. -/
def modelADegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (ω : ddTrajSpace m₀) : ℕ :=
  degreeCount (modelAGraphAt G₀ (m - m₀) ω) k

theorem modelADegreeCount_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (ω : ddTrajSpace m₀) :
    modelADegreeCount G₀ m k ω = degreeCount (modelAGraphAt G₀ (m - m₀) ω) k := by rfl

@[simp] theorem modelADegreeCount_of_le {m₀ m : ℕ} (hm : m ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (k : ℕ) (ω : ddTrajSpace m₀) :
    modelADegreeCount G₀ m k ω = degreeCount G₀ k := by
  rw [modelADegreeCount_def, Nat.sub_eq_zero_of_le hm]; simp

/-- Initial value `N_{m₀, k} = degreeCount G₀ k` in Model A. -/
theorem modelADegreeCount_init {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (k : ℕ)
    (ω : ddTrajSpace m₀) :
    modelADegreeCount G₀ m₀ k ω = degreeCount G₀ k :=
  modelADegreeCount_of_le le_rfl G₀ k ω

@[simp] theorem degreeCount_modelAGraph {m₀ m : ℕ} (hm : m₀ ≤ m) (G₀ : SimpleGraph (Fin m₀))
    (k : ℕ) (ω : ddTrajSpace m₀) :
    degreeCount (modelAGraph G₀ m hm ω) k = modelADegreeCount G₀ m k ω := by
  simp [modelAGraph_def, modelADegreeCount_def]

/-- Upper bound `N_{m,k} ≤ m` in Model A for `m ≥ m₀`. -/
theorem modelADegreeCount_le {m₀ m : ℕ} (hm : m₀ ≤ m) (G₀ : SimpleGraph (Fin m₀))
    (k : ℕ) (ω : ddTrajSpace m₀) :
    modelADegreeCount G₀ m k ω ≤ m := by
  rw [← degreeCount_modelAGraph hm]
  exact degreeCount_le _ k

/-- Vanishing `N_{m,k} = 0` for `k ≥ m ≥ m₀` in Model A. -/
theorem modelADegreeCount_eq_zero_of_ge {m₀ m k : ℕ} (hm : m₀ ≤ m) (hk : m ≤ k)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    modelADegreeCount G₀ m k ω = 0 := by
  rw [← degreeCount_modelAGraph hm]
  exact degreeCount_eq_zero_of_ge _ hk

@[simp] theorem sum_modelADegreeCount_range {m₀ m : ℕ} (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) :
    ∑ k ∈ Finset.range m, modelADegreeCount G₀ m k ω = m := by
  simp_rw [← degreeCount_modelAGraph hm]
  exact sum_degreeCount_range _

/-- `modelADegreeCount G₀ m k` depends only on trajectory coordinates `≤ m - m₀`. -/
theorem modelADegreeCount_congr {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    {ω₁ ω₂ : ddTrajSpace m₀} (h : ∀ s ≤ m - m₀, ω₁ s = ω₂ s) :
    modelADegreeCount G₀ m k ω₁ = modelADegreeCount G₀ m k ω₂ := by
  simp only [modelADegreeCount_def]
  rw [modelAGraphAt_congr G₀ (m - m₀) h]

/-- `ℕ`-valued `modelADegreeCount` is strongly adapted to `ddFiltration m₀`. -/
theorem stronglyAdapted_modelADegreeCount_nat {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    StronglyAdapted (ddFiltration m₀) (fun m ω ↦ modelADegreeCount G₀ m k ω) :=
  fun m ↦ stronglyMeasurable_ddFiltration_of_congr fun _ _ h ↦ modelADegreeCount_congr G₀ m k h

/-- Real-cast `modelADegreeCount` is strongly adapted to `ddFiltration m₀`. -/
theorem stronglyAdapted_modelADegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    StronglyAdapted (ddFiltration m₀) (fun m ω ↦ (modelADegreeCount G₀ m k ω : ℝ)) :=
  fun m ↦ stronglyMeasurable_ddFiltration_of_congr fun _ _ h ↦
    congrArg Nat.cast (modelADegreeCount_congr G₀ m k h)

/-- `modelADegreeCount G₀ m k` is integrable under every finite measure on `ddTrajSpace m₀`. -/
theorem integrable_modelADegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ (modelADegreeCount G₀ m k ω : ℝ)) μ :=
  integrable_of_congr (fun _ _ h ↦ congrArg Nat.cast (modelADegreeCount_congr G₀ m k h)) μ

/-- Squared degree-count increment `(N_{m,k} - N_{m-1,k})^2` is integrable under any finite
measure on `ddTrajSpace m₀`. -/
theorem integrable_sq_sub_modelADegreeCount {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (m k : ℕ)
    (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦
      ((modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2) μ := by
  refine integrable_of_congr (m := m) (fun ω₁ ω₂ h ↦ ?_) μ
  have h1 : modelADegreeCount G₀ m k ω₁ = modelADegreeCount G₀ m k ω₂ :=
    modelADegreeCount_congr G₀ m k h
  have h2 : modelADegreeCount G₀ (m - 1) k ω₁ = modelADegreeCount G₀ (m - 1) k ω₂ :=
    modelADegreeCount_congr G₀ (m - 1) k fun s hs ↦
      h s (le_trans hs (Nat.sub_le_sub_right (Nat.sub_le m 1) m₀))
  rw [h1, h2]

private def modelAStepWeight (m₀ t : ℕ) (p q r : ℝ) (y : ddStepOutcome m₀ (t + 1)) : ℝ :=
  let p' := clampUnit p
  let q' := clampUnit q
  let r' := clampUnit r
  let (isDup, _, keepParent, keepNbr) := y
  (if isDup then q' else 1 - q') * (((max m₀ 1 + t : ℕ) : ℝ)⁻¹) *
    (if keepParent then r' else 1 - r') * dupDivNbrWeight p' keepNbr

private lemma modelAStepWeight_nonneg (m₀ t : ℕ) (p q r : ℝ) (y : ddStepOutcome m₀ (t + 1)) :
    0 ≤ modelAStepWeight m₀ t p q r y := by
  rcases y with ⟨isDup, _, keepParent, keepNbr⟩
  have hp₀ := clampUnit_nonneg p
  have hp₁ := clampUnit_le_one p
  have hq₀ := clampUnit_nonneg q
  have hq₁ := clampUnit_le_one q
  have hr₀ := clampUnit_nonneg r
  have hr₁ := clampUnit_le_one r
  dsimp [modelAStepWeight]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (by positivity)) ?_)
    (dupDivNbrWeight_nonneg hp₀ hp₁ keepNbr)
  · cases isDup <;> simp <;> linarith
  · cases keepParent <;> simp <;> linarith

private lemma sum_modelAStepWeight (m₀ t : ℕ) (p q r : ℝ) :
    ∑ y : ddStepOutcome m₀ (t + 1), modelAStepWeight m₀ t p q r y = 1 := by
  let N := max m₀ 1 + t
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ∑ y : Bool × Fin N × Bool × (Fin N → Bool),
    (if y.1 then clampUnit q else 1 - clampUnit q) * ((N : ℝ)⁻¹) *
      (if y.2.2.1 then clampUnit r else 1 - clampUnit r) *
      dupDivNbrWeight (clampUnit p) y.2.2.2 = 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  simp_rw [← Finset.mul_sum, sum_dupDivNbrWeight, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN]; ring

private def modelAKernel (m₀ : ℕ) (p q r : ℝ) (t : ℕ) :
    Kernel (∀ i : Finset.Iic t, ddStepOutcome m₀ i) (ddStepOutcome m₀ (t + 1)) where
  toFun _ := finiteWeightMeasure (modelAStepWeight m₀ t p q r)
  measurable' := measurable_const

private instance instIsMarkovKernelModelAKernel (m₀ : ℕ) (p q r : ℝ) (t : ℕ) :
    IsMarkovKernel (modelAKernel m₀ p q r t) :=
  ⟨fun _ ↦ isProbabilityMeasure_finiteWeightMeasure
    (modelAStepWeight_nonneg m₀ t p q r) (sum_modelAStepWeight m₀ t p q r)⟩

/-- Canonical trajectory probability measure on `ddTrajSpace m₀` for Model A with parameters
`(p, q, r)` (clamped outside `[0, 1]` so it is unconditionally a probability measure). -/
def modelAMeasure (m₀ : ℕ) (p q r : ℝ) : Measure (ddTrajSpace m₀) :=
  Kernel.traj (modelAKernel m₀ p q r) 0 default

/-- `modelAMeasure m₀ p q r` is a probability measure on `ddTrajSpace m₀`. -/
instance instIsProbabilityMeasureModelAMeasure (m₀ : ℕ) (p q r : ℝ) :
    IsProbabilityMeasure (modelAMeasure m₀ p q r) := by
  dsimp [modelAMeasure]; infer_instance

private lemma integral_modelAKernel {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) (G : SimpleGraph (Fin (m₀ + t)))
    (f : SimpleGraph (Fin (m₀ + t + 1)) → ℝ) :
    (∫ y,
      (let hmax : max m₀ 1 + t = m₀ + t := by omega
       let (isDup, v_raw, keepParent, keepNbr_raw) := y
       let v : Fin (m₀ + t) := Fin.cast hmax v_raw
       let keepNbr : Fin (m₀ + t) → Bool := fun w ↦ keepNbr_raw (Fin.cast hmax.symm w)
       f (if isDup then dupDivStepGraph G v keepParent keepNbr else delAddStepGraph G v))
      ∂modelAKernel m₀ p q r t u) =
      modelAStepExpectation p q r G f := by
  have hmax : max m₀ 1 + t = m₀ + t := by omega
  have hclamp : clampUnit p = p ∧ clampUnit q = q ∧ clampUnit r = r :=
    ⟨clampUnit_eq_self hp₀ hp₁, clampUnit_eq_self hq₀ hq₁, clampUnit_eq_self hr₀ hr₁⟩
  dsimp [modelAKernel]
  rw [integral_finiteWeightMeasure (modelAStepWeight_nonneg m₀ t p q r)]
  let N := max m₀ 1 + t
  change ∑ y : Bool × Fin N × Bool × (Fin N → Bool),
    ((if y.1 then clampUnit q else 1 - clampUnit q) * ((N : ℝ)⁻¹) *
      (if y.2.2.1 then clampUnit r else 1 - clampUnit r) *
      dupDivNbrWeight (clampUnit p) y.2.2.2) *
      f (if y.1 then dupDivStepGraph G (Fin.cast hmax y.2.1) y.2.2.1
          (fun w ↦ y.2.2.2 (Fin.cast hmax.symm w))
        else delAddStepGraph G (Fin.cast hmax y.2.1)) =
    modelAStepExpectation p q r G f
  rw [hclamp.1, hclamp.2.1, hclamp.2.2]
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  have htrue :
      (∑ x : Fin N, ∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
        (q * (N : ℝ)⁻¹ * (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
          f (dupDivStepGraph G (Fin.cast hmax x) x_1
            (fun w ↦ x_2 (Fin.cast hmax.symm w)))) =
        q * dupDivExpectation p r G f := by
    rw [dupDivExpectation_def]
    have hN : (N : ℝ) = ((m₀ + t : ℕ) : ℝ) := congrArg Nat.cast hmax
    rw [← hN, Fintype.sum_equiv (Fin.castOrderIso hmax).toEquiv _
      (fun v : Fin (m₀ + t) ↦ ∑ keepParent : Bool,
        (q * (N : ℝ)⁻¹ * (if keepParent = true then r else 1 - r)) *
          ∑ keepNbr : Fin (m₀ + t) → Bool,
            dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v keepParent keepNbr))]
    · simp only [← Finset.mul_sum, mul_assoc]
    · intro v_raw
      simp only [← Finset.mul_sum, mul_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun keepParent _ ↦
        congrArg ((if keepParent = true then r else 1 - r) * ·) ?_
      let eNbr : (Fin N → Bool) ≃ (Fin (m₀ + t) → Bool) :=
        Equiv.piCongrLeft' (fun _ ↦ Bool) (Fin.castOrderIso hmax).toEquiv
      refine Fintype.sum_equiv eNbr _ (fun keepNbr : Fin (m₀ + t) → Bool ↦
        dupDivNbrWeight p keepNbr * f (dupDivStepGraph G (Fin.cast hmax v_raw) keepParent keepNbr))
        fun keepNbr_raw ↦ ?_
      have hwt : dupDivNbrWeight p (eNbr keepNbr_raw) = dupDivNbrWeight p keepNbr_raw := by
        simp only [dupDivNbrWeight_def]
        exact (Fintype.prod_equiv (Fin.castOrderIso hmax).toEquiv
          (fun w : Fin N ↦ if keepNbr_raw w = true then 1 - p else p)
          (fun u : Fin (m₀ + t) ↦ if eNbr keepNbr_raw u = true then 1 - p else p)
          fun w ↦ by simp [eNbr]).symm
      have hfn : (fun w ↦ keepNbr_raw (Fin.cast hmax.symm w)) = eNbr keepNbr_raw := by
        ext w; simp [eNbr]
      rw [hwt, hfn]
  have hfalse :
      (∑ x : Fin N, ∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
        ((1 - q) * (N : ℝ)⁻¹ * (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
          f (delAddStepGraph G (Fin.cast hmax x))) =
        (1 - q) * (((m₀ + t : ℕ) : ℝ)⁻¹ * ∑ v : Fin (m₀ + t), f (delAddStepGraph G v)) := by
    have hN : (N : ℝ) = ((m₀ + t : ℕ) : ℝ) := congrArg Nat.cast hmax
    have hinner (v_raw : Fin N) :
        (∑ x_1 : Bool, ∑ x_2 : Fin N → Bool,
          ((1 - q) * (N : ℝ)⁻¹ * (if x_1 = true then r else 1 - r) * dupDivNbrWeight p x_2) *
            f (delAddStepGraph G (Fin.cast hmax v_raw))) =
          (1 - q) * ((N : ℝ)⁻¹ * f (delAddStepGraph G (Fin.cast hmax v_raw))) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dupDivNbrWeight]
      simp only [mul_one, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hinner, ← Finset.mul_sum, ← hN]
    congr 2
    exact Fintype.sum_equiv (Fin.castOrderIso hmax).toEquiv _ _ fun _ ↦ rfl
  rw [modelAStepExpectation_def]
  exact congrArg₂ (· + ·) htrue hfalse

private lemma modelAStepExpectation_castFinGraph {m n : ℕ} (h : m = n) (p q r : ℝ)
    (G : SimpleGraph (Fin m)) (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p q r (castFinGraph h G) f =
      modelAStepExpectation p q r G (fun H ↦ f (castFinGraph (congrArg (· + 1) h) H)) := by
  cases h; simp [castFinGraph_rfl]

/-- General one-step conditional expectation formula for any observable `g(G_{m-1}, G_m)` of
Model A at time `m ≥ m₀ + 1`. -/
theorem condExp_modelAGraph_pair_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀))
    (g : SimpleGraph (Fin (m - 1)) → SimpleGraph (Fin m) → ℝ) :
    (modelAMeasure m₀ p q r)[fun ω ↦
        g (modelAGraph G₀ (m - 1) (by omega) ω) (modelAGraph G₀ m (by omega) ω) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ modelAStepExpectation p q r (modelAGraph G₀ (m - 1) (by omega) ω)
        (fun H ↦ g (modelAGraph G₀ (m - 1) (by omega) ω)
          (castFinGraph (by omega : m - 1 + 1 = m) H)) := by
  set t := m - 1 - m₀
  have hm_eq : m - 1 = m₀ + t := by omega
  let Φ : (∀ i : Finset.Iic t, ddStepOutcome m₀ i) → ddStepOutcome m₀ (t + 1) → ℝ := fun u y ↦
    let Gprev := modelAGraph G₀ (m - 1) (by omega) (extendPrefix u)
    let hidx : max m₀ 1 + t = m - 1 := by omega
    let (isDup, v_raw, keepParent, keepNbr_raw) := y
    let v : Fin (m - 1) := Fin.cast hidx v_raw
    let keepNbr : Fin (m - 1) → Bool := fun w ↦ keepNbr_raw (Fin.cast hidx.symm w)
    g Gprev (castFinGraph (by omega : m - 1 + 1 = m)
      (if isDup then dupDivStepGraph Gprev v keepParent keepNbr else delAddStepGraph Gprev v))
  have hΦ_eq : (fun ω : ddTrajSpace m₀ ↦
      g (modelAGraph G₀ (m - 1) (by omega) ω) (modelAGraph G₀ m (by omega) ω)) =
      fun ω ↦ Φ (frestrictLe t ω) (ω (t + 1)) := by
    ext ω
    have hprev : modelAGraph G₀ (m - 1) (by omega) (extendPrefix (frestrictLe t ω)) =
        modelAGraph G₀ (m - 1) (by omega) ω :=
      modelAGraph_congr G₀ (m - 1) (by omega) fun s hs ↦
        extendPrefix_apply_of_le _ (by have : m - 1 - m₀ = t := rfl; omega)
    rw [modelAGraph_succ hm₀ hm G₀ ω]; dsimp [Φ]; rw [hprev]
    rcases ω (t + 1) with ⟨isDup, v_raw, keepParent, keepNbr_raw⟩; rfl
  have hce := condExp_traj_step (modelAKernel m₀ p q r) t Φ
  have hfil : ddFiltration m₀ (m - 1) = ddFiltration m₀ (m₀ + t) := by rw [hm_eq]
  rw [hΦ_eq, hfil]
  refine hce.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hprev : modelAGraph G₀ (m - 1) (by omega) (extendPrefix (frestrictLe t ω)) =
      modelAGraph G₀ (m - 1) (by omega) ω :=
    modelAGraph_congr G₀ (m - 1) (by omega) fun s hs ↦
      extendPrefix_apply_of_le _ (by have : m - 1 - m₀ = t := rfl; omega)
  let Gprev := modelAGraph G₀ (m - 1) (by omega) ω
  have hΦ_u : ∀ y : ddStepOutcome m₀ (t + 1), Φ (frestrictLe t ω) y =
      let hmax : max m₀ 1 + t = m₀ + t := by omega
      let (isDup, v_raw, keepParent, keepNbr_raw) := y
      let v : Fin (m₀ + t) := Fin.cast hmax v_raw
      let keepNbr : Fin (m₀ + t) → Bool := fun w ↦ keepNbr_raw (Fin.cast hmax.symm w)
      g Gprev (castFinGraph (by omega : m - 1 + 1 = m)
        (castFinGraph (congrArg (· + 1) hm_eq.symm)
          (if isDup then dupDivStepGraph (castFinGraph hm_eq Gprev) v keepParent keepNbr
           else delAddStepGraph (castFinGraph hm_eq Gprev) v))) := by
    intro ⟨isDup, v_raw, keepParent, keepNbr_raw⟩
    dsimp [Φ]; rw [hprev]
    change g Gprev _ = g Gprev _
    congr 1; dsimp only [Gprev]
    have hv : Fin.cast (by omega : max m₀ 1 + t = m₀ + t) v_raw =
        Fin.cast hm_eq (Fin.cast (by omega : max m₀ 1 + t = m - 1) v_raw) := Fin.ext rfl
    cases isDup
    · simp only [Bool.false_eq_true, ↓reduceIte, hv]
      rw [← castFinGraph_delAddStepGraph hm_eq (modelAGraph G₀ (m - 1) (by omega) ω),
        castFinGraph_trans, castFinGraph_trans]
    · simp only [↓reduceIte, hv]
      have hnbr : (fun w : Fin (m₀ + t) ↦
          keepNbr_raw (Fin.cast (by omega : m₀ + t = max m₀ 1 + t) w)) =
          fun w ↦ keepNbr_raw (Fin.cast (by omega : m - 1 = max m₀ 1 + t)
            (Fin.cast hm_eq.symm w)) :=
        funext fun _ ↦ congrArg keepNbr_raw (Fin.ext rfl)
      have hdup := castFinGraph_dupDivStepGraph hm_eq (modelAGraph G₀ (m - 1) (by omega) ω)
        (Fin.cast (by omega : max m₀ 1 + t = m - 1) v_raw) keepParent
        (fun w ↦ keepNbr_raw (Fin.cast (by omega : m - 1 = max m₀ 1 + t) w))
      rw [hnbr, ← hdup, castFinGraph_trans, castFinGraph_trans]
  simp_rw [hΦ_u]
  rw [integral_modelAKernel hm₀ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (frestrictLe t ω) (castFinGraph hm_eq Gprev)
    (fun H ↦ g Gprev (castFinGraph (by omega : m - 1 + 1 = m)
      (castFinGraph (congrArg (· + 1) hm_eq.symm) H)))]
  rw [modelAStepExpectation_castFinGraph hm_eq]
  refine congrArg (modelAStepExpectation p q r Gprev) (funext fun H ↦ ?_)
  rw [castFinGraph_trans, castFinGraph_trans]

/-- One-step conditional expectation of `f (G_m)` given `ℱ_{m - 1}` in Model A. -/
theorem condExp_modelAGraph_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀))
    (f : SimpleGraph (Fin m) → ℝ) :
    (modelAMeasure m₀ p q r)[fun ω ↦ f (modelAGraph G₀ m (by omega) ω) |
        ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ modelAStepExpectation p q r (modelAGraph G₀ (m - 1) (by omega) ω)
        (fun H ↦ f (castFinGraph (by omega : m - 1 + 1 = m) H)) :=
  condExp_modelAGraph_pair_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ (fun _ H ↦ f H)

/-- One-step conditional expectation of `N_{m,k}` given `ℱ_{m - 1}` in Model A. -/
theorem condExp_modelADegreeCount_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    (modelAMeasure m₀ p q r)[fun ω ↦ (modelADegreeCount G₀ m k ω : ℝ) |
        ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ modelAStepExpectation p q r (modelAGraph G₀ (m - 1) (by omega) ω)
        (fun H ↦ (degreeCount H k : ℝ)) := by
  have h1 : (fun ω : ddTrajSpace m₀ ↦ (modelADegreeCount G₀ m k ω : ℝ)) =
      fun ω ↦ (degreeCount (modelAGraph G₀ m (by omega) ω) k : ℝ) :=
    funext fun ω ↦ by rw [degreeCount_modelAGraph]
  rw [h1]
  refine (condExp_modelAGraph_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
    (fun H ↦ (degreeCount H k : ℝ))).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [degreeCount_castFinGraph]

/-- One-step conditional expectation of `N_{m,k} - N_{m-1,k}` given `ℱ_{m - 1}` in Model A. -/
theorem condExp_sub_modelADegreeCount_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    (modelAMeasure m₀ p q r)[fun ω ↦
        (modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ) |
          ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ modelAStepExpectation p q r (modelAGraph G₀ (m - 1) (by omega) ω)
        (fun H ↦ (degreeCount H k : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) := by
  have h1 : (fun ω : ddTrajSpace m₀ ↦
      (modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) =
      fun ω ↦ (degreeCount (modelAGraph G₀ m (by omega) ω) k : ℝ) -
        (degreeCount (modelAGraph G₀ (m - 1) (by omega) ω) k : ℝ) :=
    funext fun ω ↦ by simp [degreeCount_modelAGraph]
  rw [h1]
  refine (condExp_modelAGraph_pair_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
    (fun G H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ))).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [degreeCount_castFinGraph, degreeCount_modelAGraph]

/-- One-step conditional expectation of `(N_{m,k} - N_{m-1,k})^2` given `ℱ_{m - 1}` in Model A. -/
theorem condExp_sq_sub_modelADegreeCount_succ {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    (modelAMeasure m₀ p q r)[fun ω ↦
        ((modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2 |
          ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ modelAStepExpectation p q r (modelAGraph G₀ (m - 1) (by omega) ω)
        (fun H ↦ ((degreeCount H k : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2) := by
  have h1 : (fun ω : ddTrajSpace m₀ ↦
      ((modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2) =
      fun ω ↦ ((degreeCount (modelAGraph G₀ m (by omega) ω) k : ℝ) -
        (degreeCount (modelAGraph G₀ (m - 1) (by omega) ω) k : ℝ)) ^ 2 :=
    funext fun ω ↦ by simp [degreeCount_modelAGraph]
  rw [h1]
  refine (condExp_modelAGraph_pair_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
    (fun G H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2)).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [degreeCount_castFinGraph, degreeCount_modelAGraph]

/-- Almost-sure simultaneous one-step transition property for Model A: if a transition predicate
`P` has zero failure expectation under `modelAStepExpectation p q r G` for every finite graph `G`
on `n ≥ m₀` vertices, then `P (G_{m-1} ω) (G_m ω)` holds for all `m ≥ m₀ + 1` almost surely. -/
theorem ae_forall_modelAGraph_step {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀))
    (P : ∀ n, SimpleGraph (Fin n) → SimpleGraph (Fin (n + 1)) → Prop)
    (hstep : ∀ n ≥ m₀, ∀ G : SimpleGraph (Fin n),
      modelAStepExpectation p q r G
        (fun H ↦ @ite ℝ (P n G H) (Classical.propDecidable _) 0 1) = 0) :
    ∀ᵐ ω ∂modelAMeasure m₀ p q r, ∀ m : ℕ, ∀ hm : m₀ + 1 ≤ m,
      P (m - 1) (modelAGraph G₀ (m - 1) (by omega) ω)
        (castFinGraph (by omega : m = m - 1 + 1) (modelAGraph G₀ m (by omega) ω)) := by
  classical
  rw [ae_all_iff]
  intro m
  by_cases hm : m₀ + 1 ≤ m
  · let μ := modelAMeasure m₀ p q r
    let g : SimpleGraph (Fin (m - 1)) → SimpleGraph (Fin m) → ℝ := fun G H ↦
      if P (m - 1) G (castFinGraph (by omega : m = m - 1 + 1) H) then 0 else 1
    let X : ddTrajSpace m₀ → ℝ := fun ω ↦
      g (modelAGraph G₀ (m - 1) (by omega) ω) (modelAGraph G₀ m (by omega) ω)
    have hX_int : Integrable X μ := by
      refine integrable_of_congr (m := m) (fun ω₁ ω₂ h ↦ ?_) μ
      dsimp [X]
      rw [modelAGraph_congr G₀ (m - 1) (by omega) (fun s hs ↦ h s (by omega)),
        modelAGraph_congr G₀ m (by omega) h]
    have hce : μ[X | ddFiltration m₀ (m - 1)] =ᵐ[μ] 0 := by
      refine (condExp_modelAGraph_pair_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ g).trans
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp [g]
      have hcast : ∀ H : SimpleGraph (Fin (m - 1 + 1)),
          castFinGraph (by omega : m = m - 1 + 1) (castFinGraph (by omega : m - 1 + 1 = m) H) =
            H := fun H ↦ by rw [castFinGraph_trans, castFinGraph_rfl]
      simp_rw [hcast]
      exact hstep (m - 1) (by omega) _
    have hint0 : ∫ ω, X ω ∂μ = 0 := by
      rw [← integral_condExp ((ddFiltration m₀).le (m - 1)), integral_congr_ae hce]
      simp
    have hX_nn : 0 ≤ᵐ[μ] X := Filter.Eventually.of_forall fun ω ↦ by
      dsimp [X, g]; split_ifs <;> norm_num
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hX_nn hX_int).mp hint0
    filter_upwards [hae0] with ω hω _
    dsimp [X, g] at hω
    by_contra hnot
    simp [hnot] at hω
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hm

end Papers.arxiv_2501_11077
