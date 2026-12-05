module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Tutberidze, "Maximal operators of $T$
   means with respect to the Vilenkin system", arXiv:2509.19321 (v1),
   https://arxiv.org/abs/2509.19321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Vilenkin.FejerKernel
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.Atomic
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.Basic
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.FejerMaximal

/-!
# Definitions for Maximal Operators of $T$ Means on Vilenkin Groups

Core definitions and `@[simp]` unfolding lemmas from Section 2 (`Preliminaries`) of Giorgi
Tutberidze, *Maximal operators of $T$ means with respect to the Vilenkin system*
(`arXiv:2509.19321v1`), reusing the canonical `Vilenkin` carriers and `Vilenkin.eWeakLpNorm`.
-/

public section

open Filter MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_19321

/-- Extended $\mathrm{weak}\text{-}L_p(G_m)$ quasinorm for complex-valued functions
`g : Group m → ℂ`, defined via `Vilenkin.eWeakLpNorm`. -/
noncomputable def eWeakLpNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (g : Group m → ℂ) : ℝ≥0∞ :=
  Vilenkin.eWeakLpNorm m hm p (fun x ↦ ‖g x‖ₑ)

@[simp]
theorem eWeakLpNorm_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (g : Group m → ℂ) :
    eWeakLpNorm m hm p g = Vilenkin.eWeakLpNorm m hm p (fun x ↦ ‖g x‖ₑ) := by rfl

/-- Supremum bound `\lambda = \sup_{n \in \mathbb{N}} m_n` of a bounded Vilenkin sequence `m`. -/
noncomputable def supBound (m : ℕ → ℕ) : ℕ :=
  sSup (Set.range m)

theorem supBound_def (m : ℕ → ℕ) : supBound m = sSup (Set.range m) := by rfl

/-- Cumulative weight sum `Q_n = \sum_{k=0}^{n-1} q_k` for a sequence `q : ℕ → ℝ`. -/
def sumWeight (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, q k

theorem sumWeight_def (q : ℕ → ℝ) (n : ℕ) :
    sumWeight q n = ∑ k ∈ Finset.range n, q k := by rfl

@[simp]
theorem sumWeight_zero (q : ℕ → ℝ) : sumWeight q 0 = 0 := by
  simp [sumWeight_def]

@[simp]
theorem sumWeight_one (q : ℕ → ℝ) : sumWeight q 1 = q 0 := by
  simp [sumWeight_def]

theorem sumWeight_succ (q : ℕ → ℝ) (n : ℕ) :
    sumWeight q (n + 1) = sumWeight q n + q n :=
  Finset.sum_range_succ q n

/-- The `n`-th $T$ kernel `F_n(x) = Q_n^{-1} \sum_{k=0}^{n-1} q_k D_k(x)` on `Vilenkin.Group m`. -/
noncomputable def tKernel (m : ℕ → ℕ) (q : ℕ → ℝ) (n : ℕ) (x : Group m) : ℂ :=
  ((sumWeight q n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (q k : ℂ) * dirichletKernel m k x

theorem tKernel_def (m : ℕ → ℕ) (q : ℕ → ℝ) (n : ℕ) (x : Group m) :
    tKernel m q n x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (q k : ℂ) * dirichletKernel m k x := by
  rfl

@[simp]
theorem tKernel_zero (m : ℕ → ℕ) (q : ℕ → ℝ) (x : Group m) : tKernel m q 0 x = 0 := by
  simp [tKernel_def]

@[simp]
theorem tKernel_one (m : ℕ → ℕ) (q : ℕ → ℝ) (x : Group m) : tKernel m q 1 x = 0 := by
  simp [tKernel_def]

/-- The `n`-th Nörlund mean `t_n f(x) = Q_n^{-1} \sum_{k=1}^n q_{n - k} S_k f(x)` (line 281). -/
noncomputable def norlundMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  ((sumWeight q n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Icc 1 n, (q (n - k) : ℂ) * partialSum m hm k f x

theorem norlundMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    norlundMean m hm q n f x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (q (n - k) : ℂ) * partialSum m hm k f x := by rfl

/-- The `n`-th $T$ mean `T_n f(x) = Q_n^{-1} \sum_{k=0}^{n-1} q_k S_k f(x)` for a function
`f : Group m → ℂ` (equation `\label{nor}`, line 285). -/
noncomputable def tMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  ((sumWeight q n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (q k : ℂ) * partialSum m hm k f x

theorem tMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    tMean m hm q n f x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (q k : ℂ) * partialSum m hm k f x := by
  rfl

@[simp]
theorem tMean_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : Group m → ℂ) (x : Group m) : tMean m hm q 0 f x = 0 := by
  simp [tMean_def]

@[simp]
theorem tMean_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : Group m → ℂ) (x : Group m) : tMean m hm q 1 f x = 0 := by
  simp [tMean_def, partialSum_zero]

/-- The `n`-th martingale $T$ mean `T_n f(x) = Q_n^{-1} \sum_{k=0}^{n-1} q_k S_k f(x)` for a
martingale `f : ℕ → Group m → ℂ` (equation `\label{nor}`, line 285). -/
noncomputable def martingaleTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  ((sumWeight q n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (q k : ℂ) * martingalePartialSum m hm k f x

theorem martingaleTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleTMean m hm q n f x =
      ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.range n, (q k : ℂ) * martingalePartialSum m hm k f x := by rfl

@[simp]
theorem martingaleTMean_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) : martingaleTMean m hm q 0 f x = 0 := by
  simp [martingaleTMean_def]

@[simp]
theorem martingaleTMean_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) : martingaleTMean m hm q 1 f x = 0 := by
  simp [martingaleTMean_def, martingalePartialSum_def]

/-- The maximal operator `T^* f(x) = \sup_{n \in \mathbb{N}} \|T_n f(x)\|` for a martingale. -/
noncomputable def tMaximal (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ‖martingaleTMean m hm q n f x‖ₑ

theorem tMaximal_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    tMaximal m hm q f x = ⨆ n : ℕ, ‖martingaleTMean m hm q n f x‖ₑ := by rfl

/-- The maximal operator `T^* f(x) = \sup_{n \in \mathbb{N}} \|T_n f(x)\|` for a function. -/
noncomputable def tMaximalFun (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ‖tMean m hm q n f x‖ₑ

theorem tMaximalFun_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ)
    (f : Group m → ℂ) (x : Group m) :
    tMaximalFun m hm q f x = ⨆ n : ℕ, ‖tMean m hm q n f x‖ₑ := by rfl

/-- Cesàro binomial coefficient `A_n^\alpha = \prod_{j=1}^n (\alpha + j) / j` (`A_0^\alpha = 1`). -/
noncomputable def cesaroBinom (α : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (α + (j : ℝ)) / (j : ℝ)

theorem cesaroBinom_def (α : ℝ) (n : ℕ) :
    cesaroBinom α n = ∏ j ∈ Finset.Icc 1 n, (α + (j : ℝ)) / (j : ℝ) := by rfl

@[simp]
theorem cesaroBinom_zero (α : ℝ) : cesaroBinom α 0 = 1 := by
  simp [cesaroBinom_def]

theorem cesaroBinom_succ (α : ℝ) (n : ℕ) :
    cesaroBinom α (n + 1) = cesaroBinom α n * ((α + ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
  rw [cesaroBinom_def, cesaroBinom_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- The `n`-th `(C, \alpha)` Cesàro mean `\sigma_n^\alpha f` (line 308). -/
noncomputable def cesaroMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  ((cesaroBinom α n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Icc 1 n, (cesaroBinom (α - 1) (n - k) : ℂ) * partialSum m hm k f x

theorem cesaroMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    cesaroMean m hm α n f x = ((cesaroBinom α n : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Icc 1 n, (cesaroBinom (α - 1) (n - k) : ℂ) * partialSum m hm k f x := by rfl

/-- Weight sequence `q_k = A_k^{\alpha - 1}` of the inverse `(C, \alpha)`-means `U_n^\alpha`. -/
noncomputable def invCesaroWeight (α : ℝ) (k : ℕ) : ℝ :=
  cesaroBinom (α - 1) k

theorem invCesaroWeight_def (α : ℝ) (k : ℕ) :
    invCesaroWeight α k = cesaroBinom (α - 1) k := by rfl

@[simp]
theorem invCesaroWeight_zero (α : ℝ) : invCesaroWeight α 0 = 1 := by
  simp [invCesaroWeight_def]

/-- The `n`-th inverse `(C, \alpha)`-mean `U_n^\alpha f` as a $T$ mean
(`Q_n = A_{n - 1}^\alpha`). -/
noncomputable def invCesaroMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  tMean m hm (invCesaroWeight α) n f x

theorem invCesaroMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    invCesaroMean m hm α n f x = tMean m hm (invCesaroWeight α) n f x := by rfl

/-- The `n`-th martingale inverse `(C, \alpha)`-mean `U_n^\alpha f`. -/
noncomputable def martingaleInvCesaroMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  martingaleTMean m hm (invCesaroWeight α) n f x

theorem martingaleInvCesaroMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleInvCesaroMean m hm α n f x =
      martingaleTMean m hm (invCesaroWeight α) n f x := by rfl

/-- Maximal operator `U^{\alpha, *} f` of the inverse `(C, \alpha)`-means (line 377). -/
noncomputable def invCesaroMaximal (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  tMaximal m hm (invCesaroWeight α) f x

theorem invCesaroMaximal_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    invCesaroMaximal m hm α f x = tMaximal m hm (invCesaroWeight α) f x := by rfl

/-- Inverse `(C, \alpha)`-mean with the literal `1 / A_n^\alpha` denominator of line 318. -/
noncomputable def invCesaroMeanPaper (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  ((cesaroBinom α n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.range n, (invCesaroWeight α k : ℂ) * partialSum m hm k f x

theorem invCesaroMeanPaper_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    invCesaroMeanPaper m hm α n f x =
      ((cesaroBinom α n : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.range n, (invCesaroWeight α k : ℂ) * partialSum m hm k f x := by rfl

/-- Martingale inverse `(C, \alpha)`-mean with the literal `1 / A_n^\alpha` denominator. -/
noncomputable def martingaleInvCesaroMeanPaper (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  ((cesaroBinom α n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.range n, (invCesaroWeight α k : ℂ) * martingalePartialSum m hm k f x

theorem martingaleInvCesaroMeanPaper_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleInvCesaroMeanPaper m hm α n f x =
      ((cesaroBinom α n : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.range n, (invCesaroWeight α k : ℂ) * martingalePartialSum m hm k f x := by rfl

/-- Maximal operator of `martingaleInvCesaroMeanPaper`. -/
noncomputable def invCesaroMaximalPaper (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ‖martingaleInvCesaroMeanPaper m hm α n f x‖ₑ

theorem invCesaroMaximalPaper_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    invCesaroMaximalPaper m hm α f x =
      ⨆ n : ℕ, ‖martingaleInvCesaroMeanPaper m hm α n f x‖ₑ := by rfl

/-- Weight sequence `{q_0 = 1, q_k = k^{\alpha - 1} : k \in \mathbb{N}_+}` of `V_n^\alpha`. -/
noncomputable def powerTWeight (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k + 1 : ℕ) : ℝ) ^ (α - 1)

@[simp]
theorem powerTWeight_zero (α : ℝ) : powerTWeight α 0 = 1 := by rfl

@[simp]
theorem powerTWeight_succ (α : ℝ) (k : ℕ) :
    powerTWeight α (k + 1) = ((k + 1 : ℕ) : ℝ) ^ (α - 1) := by rfl

/-- The `n`-th power $T$ mean `V_n^\alpha f` for functions `f : Group m → ℂ` (line 325). -/
noncomputable def powerTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  tMean m hm (powerTWeight α) n f x

theorem powerTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    powerTMean m hm α n f x = tMean m hm (powerTWeight α) n f x := by rfl

/-- The `n`-th martingale power $T$ mean `V_n^\alpha f`. -/
noncomputable def martingalePowerTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  martingaleTMean m hm (powerTWeight α) n f x

theorem martingalePowerTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingalePowerTMean m hm α n f x =
      martingaleTMean m hm (powerTWeight α) n f x := by rfl

/-- Maximal operator `V^{\alpha, *} f` of the power $T$ means (line 378). -/
noncomputable def powerTMaximal (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  tMaximal m hm (powerTWeight α) f x

theorem powerTMaximal_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    powerTMaximal m hm α f x = tMaximal m hm (powerTWeight α) f x := by rfl

/-- Weight sequence `{q_0 = 0, q_k = 1 / k : k \in \mathbb{N}_+}` for Riesz's logarithmic means. -/
noncomputable def rieszLogWeight : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : ℝ)⁻¹

@[simp]
theorem rieszLogWeight_zero : rieszLogWeight 0 = 0 := by rfl

@[simp]
theorem rieszLogWeight_succ (k : ℕ) :
    rieszLogWeight (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by rfl

/-- The `n`-th Riesz logarithmic mean `R_n f = l_n^{-1} \sum_{k=1}^{n-1} S_k f / k` (line 332). -/
noncomputable def rieszLogMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  tMean m hm rieszLogWeight n f x

theorem rieszLogMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    rieszLogMean m hm n f x = tMean m hm rieszLogWeight n f x := by rfl

/-- The `n`-th Nörlund logarithmic mean `L_n f = l_n^{-1} \sum_{k=1}^{n-1} S_k f / (n - k)`
(line 333). -/
noncomputable def norlundLogMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  ((sumWeight rieszLogWeight n : ℝ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℝ)⁻¹ : ℂ) * partialSum m hm k f x

theorem norlundLogMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    norlundLogMean m hm n f x = ((sumWeight rieszLogWeight n : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℝ)⁻¹ : ℂ) * partialSum m hm k f x := by rfl

/-- The `n`-th martingale Riesz logarithmic mean `R_n f`. -/
noncomputable def martingaleRieszLogMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  martingaleTMean m hm rieszLogWeight n f x

theorem martingaleRieszLogMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleRieszLogMean m hm n f x =
      martingaleTMean m hm rieszLogWeight n f x := by rfl

/-- Maximal operator `R^* f` of Riesz's logarithmic means (line 372). -/
noncomputable def rieszLogMaximal (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  tMaximal m hm rieszLogWeight f x

theorem rieszLogMaximal_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    rieszLogMaximal m hm f x = tMaximal m hm rieszLogWeight f x := by rfl

/-- Shifted positive natural logarithm `\log^+(x) = \log(1 + \max(0, x))` on `ℝ`. -/
noncomputable def posLog (x : ℝ) : ℝ :=
  Real.log (1 + max 0 x)

theorem posLog_def (x : ℝ) : posLog x = Real.log (1 + max 0 x) := by rfl

/-- Iterated positive logarithm `\log^{(\beta)}(x)` (`\beta`-fold iterate of `posLog`, line 341). -/
noncomputable def iterPosLog (β : ℕ) (x : ℝ) : ℝ :=
  (posLog^[β]) x

theorem iterPosLog_def (β : ℕ) (x : ℝ) : iterPosLog β x = (posLog^[β]) x := by rfl

@[simp]
theorem iterPosLog_zero (x : ℝ) : iterPosLog 0 x = x := by rfl

theorem iterPosLog_succ (β : ℕ) (x : ℝ) :
    iterPosLog (β + 1) x = posLog (iterPosLog β x) :=
  Function.iterate_succ_apply' posLog β x

/-- Weight sequence `{q_0 = 0, q_k = \log^{(\beta)}(k^\alpha) : k \in \mathbb{N}_+}` of
`B_n^{\alpha, \beta}` (lines 344–351). -/
noncomputable def iterLogTWeight (α : ℝ) (β : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => iterPosLog β (((k + 1 : ℕ) : ℝ) ^ α)

@[simp]
theorem iterLogTWeight_zero (α : ℝ) (β : ℕ) : iterLogTWeight α β 0 = 0 := by rfl

@[simp]
theorem iterLogTWeight_succ (α : ℝ) (β : ℕ) (k : ℕ) :
    iterLogTWeight α β (k + 1) = iterPosLog β (((k + 1 : ℕ) : ℝ) ^ α) := by rfl

/-- The `n`-th iterated-logarithm $T$ mean `B_n^{\alpha, \beta} f` (line 349). -/
noncomputable def iterLogTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  tMean m hm (iterLogTWeight α β) n f x

theorem iterLogTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    iterLogTMean m hm α β n f x = tMean m hm (iterLogTWeight α β) n f x := by rfl

/-- The `n`-th martingale iterated-logarithm $T$ mean `B_n^{\alpha, \beta} f`. -/
noncomputable def martingaleIterLogTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  martingaleTMean m hm (iterLogTWeight α β) n f x

theorem martingaleIterLogTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleIterLogTMean m hm α β n f x =
      martingaleTMean m hm (iterLogTWeight α β) n f x := by rfl

/-- Maximal operator `B^{\alpha, \beta, *} f` of the iterated-logarithm $T$ means (line 379). -/
noncomputable def iterLogTMaximal (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  tMaximal m hm (iterLogTWeight α β) f x

theorem iterLogTMaximal_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    iterLogTMaximal m hm α β f x = tMaximal m hm (iterLogTWeight α β) f x := by rfl

/-- Clamped natural logarithm `\max(0, \log x) = \log(\max(1, x))` on `ℝ`, agreeing with
`Real.log x` on `[1, \infty)`. -/
noncomputable def clampedLog (x : ℝ) : ℝ :=
  Real.log (max 1 x)

theorem clampedLog_def (x : ℝ) : clampedLog x = Real.log (max 1 x) := by rfl

/-- Iterated clamped natural logarithm `(\mathrm{clampedLog})^{[\beta]}(x)`. -/
noncomputable def clampedIterLog (β : ℕ) (x : ℝ) : ℝ :=
  (clampedLog^[β]) x

theorem clampedIterLog_def (β : ℕ) (x : ℝ) : clampedIterLog β x = (clampedLog^[β]) x := by rfl

@[simp]
theorem clampedIterLog_zero (x : ℝ) : clampedIterLog 0 x = x := by rfl

theorem clampedIterLog_succ (β : ℕ) (x : ℝ) :
    clampedIterLog (β + 1) x = clampedLog (clampedIterLog β x) :=
  Function.iterate_succ_apply' clampedLog β x

/-- Weight sequence `{q_0 = 0, q_k = \mathrm{clampedIterLog}(\beta, k^\alpha)}`. -/
noncomputable def clampedIterLogTWeight (α : ℝ) (β : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => clampedIterLog β (((k + 1 : ℕ) : ℝ) ^ α)

@[simp]
theorem clampedIterLogTWeight_zero (α : ℝ) (β : ℕ) : clampedIterLogTWeight α β 0 = 0 := by rfl

@[simp]
theorem clampedIterLogTWeight_succ (α : ℝ) (β : ℕ) (k : ℕ) :
    clampedIterLogTWeight α β (k + 1) = clampedIterLog β (((k + 1 : ℕ) : ℝ) ^ α) := by rfl

/-- Clamped iterated-logarithm $T$ mean on functions. -/
noncomputable def clampedIterLogTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) : ℂ :=
  tMean m hm (clampedIterLogTWeight α β) n f x

theorem clampedIterLogTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ) (n : ℕ)
    (f : Group m → ℂ) (x : Group m) :
    clampedIterLogTMean m hm α β n f x = tMean m hm (clampedIterLogTWeight α β) n f x := by rfl

/-- Clamped iterated-logarithm $T$ mean on martingales. -/
noncomputable def martingaleClampedIterLogTMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ)
    (n : ℕ) (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  martingaleTMean m hm (clampedIterLogTWeight α β) n f x

theorem martingaleClampedIterLogTMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ)
    (n : ℕ) (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleClampedIterLogTMean m hm α β n f x =
      martingaleTMean m hm (clampedIterLogTWeight α β) n f x := by rfl

/-- Maximal operator of `martingaleClampedIterLogTMean`. -/
noncomputable def clampedIterLogTMaximal (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ :=
  tMaximal m hm (clampedIterLogTWeight α β) f x

theorem clampedIterLogTMaximal_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α : ℝ) (β : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    clampedIterLogTMaximal m hm α β f x = tMaximal m hm (clampedIterLogTWeight α β) f x := by rfl

end Papers.arxiv_2509_19321
