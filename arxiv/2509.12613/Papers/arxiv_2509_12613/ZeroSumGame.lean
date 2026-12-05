module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.Korpelevich
public import Papers.arxiv_2509_12613.KorpelevichInvAvg
public import Papers.arxiv_2509_12613.Popov
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Moments.Variance

/-!
# Constrained Two-Player Zero-Sum Matrix Game Witness

Formalization of the Section 8 numerical example from `main.tex`
(`arXiv:2509.12613v3`) on canonical `EuclideanSpace ℝ (Fin 4)`:
- 4D box geometry `Y = [-1, 1]^4` (`boxSet4`, closed, convex, squared diameter `D = 16`),
- convex quadratic constraints `quadFun`, closed-form Hilbert subgradients `quadSubgrad`, and
  product-player constraint family `gGame` on `Fin 2 × Fin m`,
- Slater global error bound `slater_infDist_sq_le_of_convex` (`hc_reg` under uniform sampling),
- skew-symmetric bilinear operator `gameOp` (`M = 0`, `L = 3` for `A = !![2, 0; 0, 3]`) and
  Gaussian oracle `gameStochOp` (`σ = 1`),
- product space `(GameSampleSpace T α Nseq, gameMeasure T α Nseq)` (`Measure.pi`), proving
  unbiasedness, variance, uniform constraint regularity, and Korpelevich/Popov independence,
- concrete joint non-vacuity `zeroSumGame_joint_nonvacuity` witnessing `(0, 0, 0, 0) ∉ S`,
  Assumptions 1–6, and `thm_Kor1_decay_of_le`, `thm_Kor1_const_of_le`, `thm_Kor2_of_le`, and
  all three parts of `thm_Popov` simultaneously.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`), Section 8
(`\label{sec:simulation}`, lines 1480–1600): constrained two-player zero-sum matrix game,
Gaussian noise `𝒩(0, 0.5^2 I_4)` (`σ = 1`), `F(x) = [Az; -Aᵀy]`, uniform sampling over
`m = 1000` quadratic constraints per player, and verification of `\label{thm_Kor1}`, and
`\label{thm_Popov}`.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2509_12613

noncomputable section

private lemma continuous_to_euclid {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin n)} (hf : ∀ j, Continuous (fun x ↦ f x j)) :
    Continuous f := by
  rw [show f = fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ f x j) by ext x j; simp]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi hf)

section GeometryAndBox

/-- First player's `2`-dimensional strategy projection `y` from `x = (y, z) ∈ ℝ⁴`. -/
def player1Vec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ x ⟨i.1, by omega⟩

theorem player1Vec_def (x : EuclideanSpace ℝ (Fin 4)) :
    player1Vec x = WithLp.toLp 2 fun i : Fin 2 ↦ x ⟨i.1, by omega⟩ := by unfold player1Vec; rfl

@[simp, grind =]
theorem player1Vec_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    player1Vec x i = x ⟨i.1, by omega⟩ := by unfold player1Vec; rfl

/-- Second player's `2`-dimensional strategy projection `z` from `x = (y, z) ∈ ℝ⁴`. -/
def player2Vec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ x ⟨i.1 + 2, by omega⟩

theorem player2Vec_def (x : EuclideanSpace ℝ (Fin 4)) :
    player2Vec x = WithLp.toLp 2 fun i : Fin 2 ↦ x ⟨i.1 + 2, by omega⟩ := by
  unfold player2Vec; rfl

@[simp, grind =]
theorem player2Vec_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    player2Vec x i = x ⟨i.1 + 2, by omega⟩ := by unfold player2Vec; rfl

/-- Concatenation `(y, z) ∈ ℝ⁴` of two `2`-dimensional strategy vectors `y, z ∈ ℝ²`. -/
def gamePair (y z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ if h : j.1 < 2 then y ⟨j.1, h⟩ else z ⟨j.1 - 2, by omega⟩

theorem gamePair_def (y z : EuclideanSpace ℝ (Fin 2)) :
    gamePair y z = WithLp.toLp 2 fun j : Fin 4 ↦
      if h : j.1 < 2 then y ⟨j.1, h⟩ else z ⟨j.1 - 2, by omega⟩ := by unfold gamePair; rfl

@[simp, grind =]
theorem gamePair_apply (y z : EuclideanSpace ℝ (Fin 2)) (j : Fin 4) :
    gamePair y z j = if h : j.1 < 2 then y ⟨j.1, h⟩ else z ⟨j.1 - 2, by omega⟩ := by
  unfold gamePair; rfl

@[simp]
theorem player1Vec_gamePair (y z : EuclideanSpace ℝ (Fin 2)) :
    player1Vec (gamePair y z) = y := by ext i; fin_cases i <;> simp

@[simp]
theorem player2Vec_gamePair (y z : EuclideanSpace ℝ (Fin 2)) :
    player2Vec (gamePair y z) = z := by ext i; fin_cases i <;> simp

theorem continuous_player1Vec : Continuous player1Vec :=
  continuous_to_euclid fun i ↦ by
    rw [show (fun x ↦ player1Vec x i) = ⇑(EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 4)) by
      ext x; simp]
    exact (EuclideanSpace.proj _).continuous

theorem continuous_player2Vec : Continuous player2Vec :=
  continuous_to_euclid fun i ↦ by
    rw [show (fun x ↦ player2Vec x i) = ⇑(EuclideanSpace.proj (⟨i.1 + 2, by omega⟩ : Fin 4)) by
      ext x; simp]
    exact (EuclideanSpace.proj _).continuous

theorem norm_sq_eq_player1Vec_add_player2Vec (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = ‖player1Vec x‖ ^ 2 + ‖player2Vec x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
    player1Vec_apply, player2Vec_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
  norm_num; ring

theorem norm_gamePair_sq (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖gamePair y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_sq_eq_player1Vec_add_player2Vec, player1Vec_gamePair, player2Vec_gamePair]

/-- Player coordinate selector (`0` for player 1, `1` for player 2). -/
def playerProj (p : Fin 2) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  if p = 0 then player1Vec x else player2Vec x

theorem playerProj_def (p : Fin 2) (x : EuclideanSpace ℝ (Fin 4)) :
    playerProj p x = if p = 0 then player1Vec x else player2Vec x := by unfold playerProj; rfl

theorem playerProj_sub (p : Fin 2) (u v : EuclideanSpace ℝ (Fin 4)) :
    playerProj p (u - v) = playerProj p u - playerProj p v := by
  fin_cases p <;> ext i <;> simp [playerProj_def]

theorem playerProj_add_smul (p : Fin 2) (z h : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    playerProj p (z + t • h) = playerProj p z + t • playerProj p h := by
  fin_cases p <;> ext i <;> simp [playerProj_def]

theorem continuous_playerProj (p : Fin 2) : Continuous (playerProj p) := by
  fin_cases p <;> [change Continuous (playerProj 0); change Continuous (playerProj 1)]
  · rw [show playerProj 0 = player1Vec by ext x i; simp [playerProj_def]]
    exact continuous_player1Vec
  · rw [show playerProj 1 = player2Vec by ext x i; simp [playerProj_def]]
    exact continuous_player2Vec

/-- Player block embedding from `ℝ²` into `ℝ⁴` (`0` for player 1, `1` for player 2). -/
def embedPlayer (p : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  if p = 0 then gamePair u 0 else gamePair 0 u

theorem embedPlayer_def (p : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    embedPlayer p u = if p = 0 then gamePair u 0 else gamePair 0 u := by unfold embedPlayer; rfl

theorem inner_embedPlayer_left (p : Fin 2) (w : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 4)) : ⟪embedPlayer p w, v⟫_ℝ = ⟪w, playerProj p v⟫_ℝ := by
  fin_cases p <;>
    simp [embedPlayer_def, playerProj_def, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two]

@[simp]
theorem norm_embedPlayer (p : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖embedPlayer p w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  fin_cases p <;> simp [embedPlayer_def, norm_gamePair_sq]

theorem continuous_embedPlayer (p : Fin 2) : Continuous (embedPlayer p) := by
  refine continuous_to_euclid fun j ↦ ?_
  by_cases hp : p = 0 <;> by_cases hj : j.1 < 2
  · rw [show (fun u ↦ embedPlayer p u j) = ⇑(EuclideanSpace.proj (⟨j.1, hj⟩ : Fin 2)) by
      ext u; simp [embedPlayer_def, hp, hj]]; exact (EuclideanSpace.proj _).continuous
  · rw [show (fun u ↦ embedPlayer p u j) = fun _ ↦ 0 by ext u; simp [embedPlayer_def, hp, hj]]
    exact continuous_const
  · rw [show (fun u ↦ embedPlayer p u j) = fun _ ↦ 0 by ext u; simp [embedPlayer_def, hp, hj]]
    exact continuous_const
  · rw [show (fun u ↦ embedPlayer p u j) =
        ⇑(EuclideanSpace.proj (⟨j.1 - 2, by omega⟩ : Fin 2)) by
      ext u; simp [embedPlayer_def, hp, hj]]; exact (EuclideanSpace.proj _).continuous

/-- The 4D box constraint set `Y = [-1, 1]^4 ⊆ ℝ⁴`. -/
def boxSet4 : Set (EuclideanSpace ℝ (Fin 4)) := {x | ∀ j : Fin 4, x j ∈ Set.Icc (-1 : ℝ) 1}

theorem boxSet4_def :
    boxSet4 = {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, x j ∈ Set.Icc (-1 : ℝ) 1} := by
  unfold boxSet4; rfl

@[simp, grind =]
theorem mem_boxSet4_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ boxSet4 ↔ ∀ j : Fin 4, x j ∈ Set.Icc (-1 : ℝ) 1 := by simp [boxSet4_def]

theorem isClosed_boxSet4 : IsClosed boxSet4 := by
  rw [show boxSet4 = ⋂ j : Fin 4, (EuclideanSpace.proj j) ⁻¹' Set.Icc (-1 : ℝ) 1 by ext x; simp]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

theorem convex_boxSet4 : Convex ℝ boxSet4 := by
  intro x hx y hy a b ha hb hab j
  rw [mem_boxSet4_iff] at hx hy
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (convex_Icc (-1 : ℝ) 1) (hx j) (hy j) ha hb hab

theorem diam_boxSet4 : ∀ u ∈ boxSet4, ∀ v ∈ boxSet4, ‖u - v‖ ^ 2 ≤ 16 := by
  intro u hu v hv; rw [mem_boxSet4_iff] at hu hv; rw [EuclideanSpace.real_norm_sq_eq]
  have hc : ∀ j : Fin 4, (u j - v j) ^ 2 ≤ 4 := fun j ↦ by
    have ⟨h1, h2⟩ := hu j; have ⟨h3, h4⟩ := hv j; nlinarith
  exact (Finset.sum_le_sum fun j _ ↦ hc j).trans (by norm_num)

theorem playerProj_mem_Icc_of_mem_boxSet4 (p : Fin 2) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ boxSet4) (i : Fin 2) : playerProj p x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_boxSet4_iff] at hx
  fin_cases p
  · simpa [playerProj_def] using hx ⟨i.1, by omega⟩
  · simpa [playerProj_def] using hx ⟨i.1 + 2, by omega⟩

end GeometryAndBox

section QuadraticConstraints

/-- Convex quadratic constraint function `⟨u, B u⟩ + ⟨c, u⟩ - d` on `EuclideanSpace ℝ (Fin 2)`. -/
def quadFun (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (d : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, u i * B i j * u j) + (∑ i : Fin 2, c i * u i) - d

theorem quadFun_def (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (d : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    quadFun B c d u =
      (∑ i : Fin 2, ∑ j : Fin 2, u i * B i j * u j) + (∑ i : Fin 2, c i * u i) - d := by
  unfold quadFun; rfl

theorem continuous_quadFun (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (d : ℝ) :
    Continuous (quadFun B c d) := by
  rw [show quadFun B c d = fun u : EuclideanSpace ℝ (Fin 2) ↦
      (∑ i : Fin 2, ∑ j : Fin 2,
        (EuclideanSpace.proj i u) * B i j * (EuclideanSpace.proj j u)) +
        (∑ i : Fin 2, c i * (EuclideanSpace.proj i u)) - d by ext u; simp [quadFun_def]]
  fun_prop

theorem convexOn_quadFun_of_posSemidef {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosSemidef)
    (c : Fin 2 → ℝ) (d : ℝ) : ConvexOn ℝ Set.univ (quadFun B c d) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hid : a * quadFun B c d u + b * quadFun B c d v - quadFun B c d (a • u + b • v) =
      a * b * (WithLp.ofLp (u - v) ⬝ᵥ (B *ᵥ WithLp.ofLp (u - v))) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [quadFun_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]; ring
  have hpsd : 0 ≤ WithLp.ofLp (u - v) ⬝ᵥ (B *ᵥ WithLp.ofLp (u - v)) := by
    simpa using hB.dotProduct_mulVec_nonneg (WithLp.ofLp (u - v))
  simp only [smul_eq_mul]; linarith [mul_nonneg (mul_nonneg ha hb) hpsd]

/-- Closed-form gradient `(B + Bᵀ) u + c` of `quadFun B c d` at `u : EuclideanSpace ℝ (Fin 2)`. -/
def quadSubgrad (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((B + Bᵀ) *ᵥ WithLp.ofLp u + c)

theorem quadSubgrad_def (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    quadSubgrad B c u = WithLp.toLp 2 ((B + Bᵀ) *ᵥ WithLp.ofLp u + c) := by
  unfold quadSubgrad; rfl

@[simp, grind =]
theorem quadSubgrad_apply (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quadSubgrad B c u i = (∑ j : Fin 2, (B i j + B j i) * u j) + c i := by
  simp [quadSubgrad_def, Matrix.mulVec, dotProduct]

theorem continuous_quadSubgrad (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    Continuous (quadSubgrad B c) :=
  continuous_to_euclid fun i ↦ by
    rw [show (fun u ↦ quadSubgrad B c u i) = fun u ↦
        (∑ j : Fin 2, (B i j + B j i) * EuclideanSpace.proj j u) + c i by ext; simp]
    fun_prop

theorem quadFun_sub_sub_inner_quadSubgrad (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (d : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    quadFun B c d v - quadFun B c d u - ⟪quadSubgrad B c u, v - u⟫_ℝ =
      WithLp.ofLp (v - u) ⬝ᵥ (B *ᵥ WithLp.ofLp (v - u)) := by
  rw [quadFun_def, quadFun_def, PiLp.inner_apply]
  simp only [quadSubgrad_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]; ring

theorem quadSubgrad_mem_hilbertSubdiff {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosSemidef)
    (c : Fin 2 → ℝ) (d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    quadSubgrad B c u ∈ Optimization.hilbertSubdiff (quadFun B c d) u := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro v
  have hid := quadFun_sub_sub_inner_quadSubgrad B c d u v
  have hpsd : 0 ≤ WithLp.ofLp (v - u) ⬝ᵥ (B *ᵥ WithLp.ofLp (v - u)) := by
    simpa using hB.dotProduct_mulVec_nonneg (WithLp.ofLp (v - u))
  linarith

theorem norm_quadSubgrad_le (B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ∀ i : Fin 2, u i ∈ Set.Icc (-1 : ℝ) 1) :
    ‖quadSubgrad B c u‖ ≤
      Real.sqrt (∑ i : Fin 2, ((∑ j : Fin 2, |B i j + B j i|) + |c i|) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs : |quadSubgrad B c u i| ≤ (∑ j : Fin 2, |B i j + B j i|) + |c i| := by
    rw [quadSubgrad_apply]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) le_rfl)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hu j))
  rw [← sq_abs (quadSubgrad B c u i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Product-player quadratic constraint family indexed by `(p, i) : Fin 2 × Fin m`. -/
def gGame {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin m → Fin 2 → ℝ)
    (d : Fin m → ℝ) (a : Fin 2 × Fin m) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  quadFun (B a.2) (c a.2) (d a.2) (playerProj a.1 x)

theorem gGame_def {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin m → Fin 2 → ℝ)
    (d : Fin m → ℝ) (a : Fin 2 × Fin m) (x : EuclideanSpace ℝ (Fin 4)) :
    gGame B c d a x = quadFun (B a.2) (c a.2) (d a.2) (playerProj a.1 x) := by unfold gGame; rfl

theorem continuous_gGame {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin m → Fin 2 → ℝ)
    (d : Fin m → ℝ) (a : Fin 2 × Fin m) : Continuous (gGame B c d a) :=
  (continuous_quadFun (B a.2) (c a.2) (d a.2)).comp (continuous_playerProj a.1)

theorem convexOn_gGame {m : ℕ} {B : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (c : Fin m → Fin 2 → ℝ) (d : Fin m → ℝ) (a : Fin 2 × Fin m) :
    ConvexOn ℝ Set.univ (gGame B c d a) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩; rcases a with ⟨p, i⟩
  have hproj : playerProj p (s • u + t • v) = s • playerProj p u + t • playerProj p v := by
    fin_cases p <;> ext j <;> simp [playerProj_def]
  have hconv := (convexOn_quadFun_of_posSemidef (hB i) (c i) (d i)).2
    (Set.mem_univ (playerProj p u)) (Set.mem_univ (playerProj p v)) hs ht hst
  simpa only [gGame_def, hproj, smul_eq_mul] using hconv

/-- Closed-form subgradient selector for `gGame` on `EuclideanSpace ℝ (Fin 4)`. -/
def gameSubgradSel {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin m → Fin 2 → ℝ)
    (a : Fin 2 × Fin m) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  embedPlayer a.1 (quadSubgrad (B a.2) (c a.2) (playerProj a.1 x))

theorem gameSubgradSel_def {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin m → Fin 2 → ℝ)
    (a : Fin 2 × Fin m) (x : EuclideanSpace ℝ (Fin 4)) :
    gameSubgradSel B c a x = embedPlayer a.1 (quadSubgrad (B a.2) (c a.2) (playerProj a.1 x)) := by
  unfold gameSubgradSel; rfl

theorem continuous_gameSubgradSel {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin m → Fin 2 → ℝ) (a : Fin 2 × Fin m) : Continuous (gameSubgradSel B c a) :=
  (continuous_embedPlayer a.1).comp
    ((continuous_quadSubgrad (B a.2) (c a.2)).comp (continuous_playerProj a.1))

private lemma measurable_uncurry_of_discrete {α E F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [MeasurableSpace E] [MeasurableSpace F]
    {f : α → E → F} (hf : ∀ a, Measurable (f a)) : Measurable (Function.uncurry f) := by
  intro s hs
  rw [show Function.uncurry f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ (f a ⁻¹' s) by ext ⟨a, x⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.singleton a).prod ((hf a) hs)

theorem measurable_gGame {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin m → Fin 2 → ℝ)
    (d : Fin m → ℝ) : Measurable (Function.uncurry (gGame B c d)) :=
  measurable_uncurry_of_discrete fun a ↦ (continuous_gGame B c d a).measurable

theorem measurable_gameSubgradSel {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin m → Fin 2 → ℝ) : Measurable (Function.uncurry (gameSubgradSel B c)) :=
  measurable_uncurry_of_discrete fun a ↦ (continuous_gameSubgradSel B c a).measurable

theorem gameSubgradSel_mem_hilbertSubdiff_gGame {m : ℕ} {B : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (c : Fin m → Fin 2 → ℝ) (d : Fin m → ℝ)
    (a : Fin 2 × Fin m) (z : EuclideanSpace ℝ (Fin 4)) :
    gameSubgradSel B c a z ∈ Optimization.hilbertSubdiff (gGame B c d a) z := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  have hquad := Optimization.mem_hilbertSubdiff_iff.mp
    (quadSubgrad_mem_hilbertSubdiff (hB a.2) (c a.2) (d a.2) (playerProj a.1 z)) (playerProj a.1 y)
  rw [gameSubgradSel_def, inner_embedPlayer_left, playerProj_sub]
  simpa only [gGame_def] using hquad

theorem gameSubgradSel_mem_hilbertSubdiff_max_zero {m : ℕ} {B : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (c : Fin m → Fin 2 → ℝ) (d : Fin m → ℝ)
    (a : Fin 2 × Fin m) (z : EuclideanSpace ℝ (Fin 4)) (hpos : 0 < max (gGame B c d a z) 0) :
    gameSubgradSel B c a z ∈
      Optimization.hilbertSubdiff (fun y ↦ max (gGame B c d a y) 0) z := by
  have hga : 0 < gGame B c d a z := (lt_max_iff.mp hpos).resolve_right (by linarith)
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp
    (gameSubgradSel_mem_hilbertSubdiff_gGame hB c d a z) y
  rw [max_eq_left hga.le]; exact hsub.trans (le_max_left _ _)

theorem eq_gameSubgradSel_of_mem_hilbertSubdiff {m : ℕ} {B : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (c : Fin m → Fin 2 → ℝ) (d : Fin m → ℝ)
    (a : Fin 2 × Fin m) {z w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ Optimization.hilbertSubdiff (gGame B c d a) z) :
    w = gameSubgradSel B c a z := by
  let s₀ := gameSubgradSel B c a z; by_contra hne
  let h : EuclideanSpace ℝ (Fin 4) := w - s₀
  have hh_sq_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  let C : ℝ := WithLp.ofLp (playerProj a.1 h) ⬝ᵥ (B a.2 *ᵥ WithLp.ofLp (playerProj a.1 h))
  have hC_nn : 0 ≤ C := by
    simpa [C] using (hB a.2).dotProduct_mulVec_nonneg (WithLp.ofLp (playerProj a.1 h))
  let t : ℝ := ‖h‖ ^ 2 / (2 * (C + 1)); have ht_pos : 0 < t := div_pos hh_sq_pos (by linarith)
  have hsub_w := Optimization.mem_hilbertSubdiff_iff.mp hw (z + t • h)
  rw [add_sub_cancel_left, real_inner_smul_right] at hsub_w
  have hquad_exp := quadFun_sub_sub_inner_quadSubgrad (B a.2) (c a.2) (d a.2)
    (playerProj a.1 z) (playerProj a.1 (z + t • h))
  have hdiff : playerProj a.1 (z + t • h) - playerProj a.1 z = t • playerProj a.1 h := by
    rw [playerProj_add_smul, add_sub_cancel_left]
  have hC_eq : WithLp.ofLp (t • playerProj a.1 h) ⬝ᵥ
      (B a.2 *ᵥ WithLp.ofLp (t • playerProj a.1 h)) = t ^ 2 * C := by
    simp only [C, WithLp.ofLp_smul, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul,
      smul_dotProduct]; ring
  have hinn_eq : ⟪quadSubgrad (B a.2) (c a.2) (playerProj a.1 z), t • playerProj a.1 h⟫_ℝ =
      t * ⟪s₀, h⟫_ℝ := by rw [real_inner_smul_right, ← inner_embedPlayer_left]; rfl
  rw [← gGame_def, ← gGame_def, hdiff, hC_eq, hinn_eq] at hquad_exp
  have h_le : t * ⟪w - s₀, h⟫_ℝ ≤ t ^ 2 * C := by rw [inner_sub_left]; linarith
  rw [show ⟪w - s₀, h⟫_ℝ = ‖h‖ ^ 2 from real_inner_self_eq_norm_sq h] at h_le
  have hdiv : ‖h‖ ^ 2 ≤ t * C := (mul_le_mul_iff_right₀ ht_pos).mp (by linarith [sq t])
  have hhalf : t * C ≤ ‖h‖ ^ 2 / 2 := by
    have hc_le : C / (2 * (C + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
    calc t * C = ‖h‖ ^ 2 * (C / (2 * (C + 1))) := by dsimp [t]; ring
      _ ≤ ‖h‖ ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hc_le hh_sq_pos.le
      _ = ‖h‖ ^ 2 / 2 := by ring
  linarith

theorem norm_subgrad_gGame_le_of_boxSet4 {m : ℕ} [NeZero m] {B : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (c : Fin m → Fin 2 → ℝ) (d : Fin m → ℝ) :
    ∃ M_g > 0, ∀ a : Fin 2 × Fin m, ∀ z ∈ boxSet4,
      ∀ w ∈ Optimization.hilbertSubdiff (gGame B c d a) z, ‖w‖ ≤ M_g := by
  let bound : Fin m → ℝ := fun i ↦
    Real.sqrt (∑ k : Fin 2, ((∑ j : Fin 2, |B i k j + B i j k|) + |c i k|) ^ 2)
  let M_g : ℝ := max (Finset.univ.sup' Finset.univ_nonempty bound) 1
  refine ⟨M_g, lt_max_of_lt_right zero_lt_one, fun a z hz w hw ↦ ?_⟩
  rw [eq_gameSubgradSel_of_mem_hilbertSubdiff hB c d a hw, gameSubgradSel_def, norm_embedPlayer]
  exact (norm_quadSubgrad_le (B a.2) (c a.2)
    (playerProj_mem_Icc_of_mem_boxSet4 a.1 hz)).trans
    ((Finset.le_sup' bound (Finset.mem_univ a.2)).trans (le_max_left _ _))

end QuadraticConstraints

section SlaterErrorBound

/-- General Slater global error bound (`Assumption 5` / `hc_reg`): for a bounded convex set `Y`,
finite convex constraints `g : α → H → ℝ`, and a strict Slater point `p₀ ∈ Y` with
`∀ a, g a p₀ ≤ -δ` (`0 < δ`), every `x ∈ Y` satisfies
`dist(x, S)^2 ≤ ((card α * D) / δ^2) * (card α)⁻¹ * ∑ a, (max (g a x) 0)^2`. -/
theorem slater_infDist_sq_le_of_convex {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype α] [Nonempty α] {Y : Set H} (hYconv : Convex ℝ Y) {D δ : ℝ}
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) {g : α → H → ℝ}
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a)) {p₀ : H} (hp₀ : p₀ ∈ Y) (hδ : 0 < δ)
    (hslater : ∀ a, g a p₀ ≤ -δ) {x : H} (hx : x ∈ Y) :
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤
      ((Fintype.card α : ℝ) * D / δ ^ 2) *
        ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, (max (g a x) 0) ^ 2) := by
  have hD : 0 ≤ D := by simpa using hdiam p₀ hp₀ p₀ hp₀
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  let M_x : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a : α ↦ max (g a x) 0
  have hM_nn : 0 ≤ M_x := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    exact (le_max_right _ _).trans (Finset.le_sup' (fun a : α ↦ max (g a x) 0)
      (Finset.mem_univ a₀))
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hxS : x ∈ feasibleSet Y g := mem_feasibleSet_iff.mpr ⟨fun a ↦ max_eq_right_iff.mp
      (le_antisymm ((Finset.le_sup' (fun b : α ↦ max (g b x) 0) (Finset.mem_univ a)).trans_eq
        hM0.symm) (le_max_right _ _)), hx⟩
    rw [Metric.infDist_zero_of_mem hxS, zero_pow two_ne_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hcard_pos.le hD) (sq_nonneg δ))
      (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · let t : ℝ := M_x / (M_x + δ); have hden_pos : 0 < M_x + δ := add_pos hMpos hδ
    have ht_pos : 0 < t := div_pos hMpos hden_pos
    have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (lt_add_of_pos_right M_x hδ)
    let z : H := (1 - t) • x + t • p₀
    have hzY : z ∈ Y := hYconv hx hp₀ (sub_nonneg.mpr ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
    have hz_feas : ∀ a, g a z ≤ 0 := fun a ↦ by
      have hconv := (hgconv a).2 (Set.mem_univ x) (Set.mem_univ p₀)
        (sub_nonneg.mpr ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      have hga_le : g a x ≤ M_x :=
        (le_max_left _ _).trans (Finset.le_sup' (fun b : α ↦ max (g b x) 0) (Finset.mem_univ a))
      have h1 := mul_le_mul_of_nonneg_left hga_le (sub_nonneg.mpr ht_lt1.le)
      have h2 := mul_le_mul_of_nonneg_left (hslater a) ht_pos.le
      have hzero : (1 - t) * M_x + t * (-δ) = 0 := by dsimp [t]; field_simp [hden_pos.ne']; ring
      linarith
    have hinf_le : Metric.infDist x (feasibleSet Y g) ≤ t * ‖x - p₀‖ := by
      have hxz : x - z = t • (x - p₀) := by dsimp [z]; module
      have hdist : dist x z = t * ‖x - p₀‖ := by
        rw [dist_eq_norm, hxz, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (Metric.infDist_le_dist_of_mem (mem_feasibleSet_iff.mpr ⟨hz_feas, hzY⟩)).trans_eq hdist
    have hinf_sq : Metric.infDist x (feasibleSet Y g) ^ 2 ≤ (D / δ ^ 2) * M_x ^ 2 := by
      calc Metric.infDist x (feasibleSet Y g) ^ 2
          ≤ (t * ‖x - p₀‖) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
        _ = t ^ 2 * ‖x - p₀‖ ^ 2 := by ring
        _ ≤ (M_x / δ) ^ 2 * D := mul_le_mul (pow_le_pow_left₀ ht_pos.le
              (div_le_div_of_nonneg_left hMpos.le hδ (by linarith)) 2)
              (hdiam x hx p₀ hp₀) (sq_nonneg _) (sq_nonneg _)
        _ = (D / δ ^ 2) * M_x ^ 2 := by ring
    obtain ⟨a_max, _, ha_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : α ↦ max (g a x) 0)
    have hM_sq_le : M_x ^ 2 ≤ ∑ a : α, (max (g a x) 0) ^ 2 := by
      change M_x = max (g a_max x) 0 at ha_max; rw [ha_max]
      exact Finset.single_le_sum (fun a _ ↦ sq_nonneg (max (g a x) 0)) (Finset.mem_univ a_max)
    have hid_rhs : ((Fintype.card α : ℝ) * D / δ ^ 2) *
          ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, (max (g a x) 0) ^ 2) =
        (D / δ ^ 2) * ∑ a : α, (max (g a x) 0) ^ 2 := by field_simp [hcard_pos.ne']
    rw [hid_rhs]
    exact hinf_sq.trans (mul_le_mul_of_nonneg_left hM_sq_le (div_nonneg hD (sq_nonneg δ)))

end SlaterErrorBound

section GameOperatorAndOracle

/-- Skew-symmetric saddle-point operator `F(y, z) = (Az, -Aᵀy)` on `EuclideanSpace ℝ (Fin 4)`. -/
def gameOp (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  gamePair
    (WithLp.toLp 2 fun i : Fin 2 ↦ ∑ j : Fin 2, A i j * (player2Vec x) j)
    (WithLp.toLp 2 fun j : Fin 2 ↦ -∑ i : Fin 2, A i j * (player1Vec x) i)

theorem gameOp_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    gameOp A x = gamePair
      (WithLp.toLp 2 fun i : Fin 2 ↦ ∑ j : Fin 2, A i j * (player2Vec x) j)
      (WithLp.toLp 2 fun j : Fin 2 ↦ -∑ i : Fin 2, A i j * (player1Vec x) i) := by
  unfold gameOp; rfl

theorem gameOp_sub (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    gameOp A u - gameOp A v = gameOp A (u - v) := by
  ext j; fin_cases j <;> simp [gameOp_def, Fin.sum_univ_two] <;> ring

theorem continuous_gameOp (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (gameOp A) := by
  have h1 : Continuous player1Vec := continuous_player1Vec
  have h2 : Continuous player2Vec := continuous_player2Vec
  refine continuous_to_euclid fun j ↦ ?_
  rw [show (fun x ↦ gameOp A x j) = fun x ↦
      if h : j.1 < 2 then ∑ l : Fin 2, A ⟨j.1, h⟩ l * EuclideanSpace.proj l (player2Vec x)
      else -∑ i : Fin 2, A i ⟨j.1 - 2, by omega⟩ * EuclideanSpace.proj i (player1Vec x) by
    ext x; fin_cases j <;> simp [gameOp_def, Fin.sum_univ_two]]
  split_ifs <;> fun_prop

theorem measurable_gameOp (A : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (gameOp A) :=
  (continuous_gameOp A).measurable

theorem gameOp_inner_self_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ⟪gameOp A x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [gameOp_def, gamePair_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    Fin.sum_univ_two, player1Vec_apply, player2Vec_apply, Fin.isValue]; norm_num; ring

theorem gameOp_isMonotone (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Set (EuclideanSpace ℝ (Fin 4))) :
    GameTheory.IsMonotoneOperatorOn Y (gameOp A) := by
  intro u _ v _; rw [gameOp_sub, gameOp_inner_self_eq_zero]

theorem gameOp_lipschitz (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    ‖gameOp A u - gameOp A v‖ ≤
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2) * ‖u - v‖ := by
  rw [gameOp_sub]; set w := u - v
  let frobSq : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2
  have hfrob_nn : 0 ≤ frobSq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∑ i : Fin 2, (∑ j : Fin 2, A i j * player2Vec w j) ^ 2 ≤
      frobSq * ‖player2Vec w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j ↦ player2Vec w j)
  have h2 : ∑ j : Fin 2, (-∑ i : Fin 2, A i j * player1Vec w i) ^ 2 ≤
      frobSq * ‖player1Vec w‖ ^ 2 := by
    have hswap : frobSq = ∑ j : Fin 2, ∑ i : Fin 2, (A i j) ^ 2 := Finset.sum_comm
    rw [EuclideanSpace.real_norm_sq_eq, hswap, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [neg_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ A i j) (fun i ↦ player1Vec w i)
  have hsq : ‖gameOp A w‖ ^ 2 ≤ frobSq * ‖w‖ ^ 2 := by
    rw [gameOp_def, norm_gamePair_sq, norm_sq_eq_player1Vec_add_player2Vec w, mul_add]
    simp only [EuclideanSpace.real_norm_sq_eq] at h1 h2 ⊢; linarith
  have hle : ‖gameOp A w‖ ≤ Real.sqrt (frobSq * ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_mul hfrob_nn, Real.sqrt_sq (norm_nonneg w)] at hle

/-- Concrete payoff matrix `A = !![2, 0; 0, 3]` from Section 8 (`eigenvalues ∈ [0, 4]`). -/
def gameMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, 3]

theorem gameMatrix_def : gameMatrix = !![(2 : ℝ), 0; 0, 3] := by unfold gameMatrix; rfl

theorem gameOp_gameMatrix_lipschitz (u v : EuclideanSpace ℝ (Fin 4)) :
    ‖gameOp gameMatrix u - gameOp gameMatrix v‖ ≤ 3 * ‖u - v‖ := by
  rw [gameOp_sub]; set w := u - v
  have hsq : ‖gameOp gameMatrix w‖ ^ 2 ≤ 9 * ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [gameOp_def, gameMatrix_def, gamePair_apply, player1Vec_apply, player2Vec_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]; norm_num; nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
  have hle := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (norm_nonneg w)] at hle
  exact hle

/-- Stochastic game oracle `Fhat(x, r) = F(x) + r` on `EuclideanSpace ℝ (Fin 4) × (Fin 4 → ℝ)`. -/
def gameStochOp (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (r : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  gameOp A x + (EuclideanSpace.equiv (Fin 4) ℝ).symm r

theorem gameStochOp_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (r : Fin 4 → ℝ) :
    gameStochOp A x r = gameOp A x + (EuclideanSpace.equiv (Fin 4) ℝ).symm r := by
  unfold gameStochOp; rfl

theorem continuous_gameStochOp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (Function.uncurry (gameStochOp A)) := by
  rw [show Function.uncurry (gameStochOp A) = fun p : EuclideanSpace ℝ (Fin 4) × (Fin 4 → ℝ) ↦
      gameOp A p.1 + (EuclideanSpace.equiv (Fin 4) ℝ).symm p.2 by
    ext ⟨x, r⟩ i; simp [gameStochOp_def]]
  exact ((continuous_gameOp A).comp continuous_fst).add
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp continuous_snd)

theorem measurable_gameStochOp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (Function.uncurry (gameStochOp A)) := (continuous_gameStochOp A).measurable

end GameOperatorAndOracle

section ProductProbabilitySpace

/-- Independent random sample sites for horizon `T` and inner sample schedule `Nseq`. -/
inductive SampleSite (T : ℕ) (Nseq : ℕ → ℕ) : Type
  | xi (slot : Fin 2) (k : Fin (T + 2))
  | omega (t : Fin (T + 1)) (i : Fin (Nseq t.1))
  deriving DecidableEq

instance instFintypeSampleSite (T : ℕ) (Nseq : ℕ → ℕ) : Fintype (SampleSite T Nseq) :=
  let e : SampleSite T Nseq ≃
      (Fin 2 × Fin (T + 2)) ⊕ (Σ t : Fin (T + 1), Fin (Nseq t.1)) :=
    { toFun := fun | .xi s k => Sum.inl (s, k) | .omega t i => Sum.inr ⟨t, i⟩
      invFun := fun | Sum.inl (s, k) => .xi s k | Sum.inr ⟨t, i⟩ => .omega t i
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Sample value type at site `e`: `Fin 4 → ℝ` for Gaussian noise, `α` for constraints. -/
@[expose]
def SampleVal (α : Type) {T : ℕ} {Nseq : ℕ → ℕ} : SampleSite T Nseq → Type
  | .xi _ _ => Fin 4 → ℝ
  | .omega _ _ => α

instance instMeasurableSpaceSampleVal (α : Type) [MeasurableSpace α] {T : ℕ} {Nseq : ℕ → ℕ}
    (e : SampleSite T Nseq) : MeasurableSpace (SampleVal α e) :=
  match e with
  | .xi _ _ => inferInstanceAs (MeasurableSpace (Fin 4 → ℝ))
  | .omega _ _ => inferInstanceAs (MeasurableSpace α)

/-- Per-site marginal probability measure: `𝒩(0, 0.5^2 I_4)` for `.xi` and uniform on `α`
for `.omega`. -/
def siteMeasure (T : ℕ) (α : Type) [Fintype α] [MeasurableSpace α]
    (Nseq : ℕ → ℕ) (e : SampleSite T Nseq) : Measure (SampleVal α e) :=
  match e with
  | .xi _ _ => Measure.pi (fun _ : Fin 4 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0))
  | .omega _ _ => (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

@[simp]
theorem siteMeasure_xi (T : ℕ) (α : Type) [Fintype α] [MeasurableSpace α]
    (Nseq : ℕ → ℕ) (slot : Fin 2) (k : Fin (T + 2)) :
    siteMeasure T α Nseq (SampleSite.xi slot k) =
      Measure.pi (fun _ : Fin 4 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) := by
  unfold siteMeasure; rfl

@[simp]
theorem siteMeasure_omega (T : ℕ) (α : Type) [Fintype α] [MeasurableSpace α]
    (Nseq : ℕ → ℕ) (t : Fin (T + 1)) (i : Fin (Nseq t.1)) :
    siteMeasure T α Nseq (SampleSite.omega t i) =
      (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := by unfold siteMeasure; rfl

instance instIsProbabilityMeasureSiteMeasure (T : ℕ) (α : Type) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (Nseq : ℕ → ℕ) (e : SampleSite T Nseq) :
    IsProbabilityMeasure (siteMeasure T α Nseq e) := by
  cases e with
  | xi slot k =>
      change IsProbabilityMeasure
        (Measure.pi (fun _ : Fin 4 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)))
      infer_instance
  | omega t i =>
      change IsProbabilityMeasure ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count)
      refine ⟨?_⟩; rw [smul_apply, smul_eq_mul, Measure.count_univ]
      change (Fintype.card α : ℝ≥0∞)⁻¹ * (ENat.card α : ℝ≥0∞) = 1
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]; push_cast
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)

/-- Product sample space for all Gaussian and constraint samples over horizon `T`. -/
abbrev GameSampleSpace (T : ℕ) (α : Type) (Nseq : ℕ → ℕ) : Type :=
  ∀ e : SampleSite T Nseq, SampleVal α e

/-- Product probability measure on `GameSampleSpace T α Nseq`. -/
def gameMeasure (T : ℕ) (α : Type) [Fintype α] [MeasurableSpace α]
    (Nseq : ℕ → ℕ) : Measure (GameSampleSpace T α Nseq) :=
  Measure.pi (siteMeasure T α Nseq)

theorem gameMeasure_def (T : ℕ) (α : Type) [Fintype α] [MeasurableSpace α]
    (Nseq : ℕ → ℕ) : gameMeasure T α Nseq = Measure.pi (siteMeasure T α Nseq) := by
  unfold gameMeasure; rfl

instance instIsProbabilityMeasureGameMeasure (T : ℕ) (α : Type) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (Nseq : ℕ → ℕ) : IsProbabilityMeasure (gameMeasure T α Nseq) := by
  rw [gameMeasure_def]; infer_instance

/-- Coordinate Gaussian noise sample `ξ` at `(slot, k)` (totalized to `0` for `T + 2 ≤ k`). -/
def gameXi {T : ℕ} {α : Type} {Nseq : ℕ → ℕ} (slot : Fin 2) (k : ℕ)
    (s : GameSampleSpace T α Nseq) : Fin 4 → ℝ :=
  if hk : k < T + 2 then s (.xi slot ⟨k, hk⟩) else 0

theorem gameXi_def {T : ℕ} {α : Type} {Nseq : ℕ → ℕ} (slot : Fin 2) (k : ℕ)
    (s : GameSampleSpace T α Nseq) :
    gameXi slot k s = if hk : k < T + 2 then s (.xi slot ⟨k, hk⟩) else 0 := by
  unfold gameXi; rfl

private lemma gameXi_eq_of_lt {T : ℕ} {α : Type} {Nseq : ℕ → ℕ} (slot : Fin 2) {k : ℕ}
    (hk : k < T + 2) (s : GameSampleSpace T α Nseq) :
    gameXi slot k s = s (.xi slot ⟨k, hk⟩) := by unfold gameXi; simp only [hk, ↓reduceDIte]; rfl

private lemma gameXi_eq_zero {T : ℕ} {α : Type} {Nseq : ℕ → ℕ} (slot : Fin 2) {k : ℕ}
    (hk : ¬ k < T + 2) (s : GameSampleSpace T α Nseq) : gameXi slot k s = 0 := by
  unfold gameXi; simp only [hk, ↓reduceDIte]

theorem measurable_gameXi {T : ℕ} {α : Type} [MeasurableSpace α] {Nseq : ℕ → ℕ}
    (slot : Fin 2) (k : ℕ) : Measurable (gameXi (T := T) (α := α) (Nseq := Nseq) slot k) := by
  by_cases hk : k < T + 2
  · rw [show gameXi (T := T) (α := α) (Nseq := Nseq) slot k = fun s ↦ s (.xi slot ⟨k, hk⟩) from
      funext (gameXi_eq_of_lt slot hk)]; exact measurable_pi_apply _
  · rw [show gameXi (T := T) (α := α) (Nseq := Nseq) slot k = fun _ ↦ 0 from
      funext (gameXi_eq_zero slot hk)]; exact measurable_const

/-- Coordinate constraint index sample `ω_t^i` (`1 ≤ i ≤ Nseq t`, `t ≤ T`). -/
def gameOmega {T : ℕ} {α : Type} [Nonempty α] {Nseq : ℕ → ℕ} (t i : ℕ)
    (s : GameSampleSpace T α Nseq) : α :=
  if h : t < T + 1 ∧ 1 ≤ i ∧ i ≤ Nseq t then
    s (.omega ⟨t, h.1⟩ ⟨i - 1, by dsimp; omega⟩)
  else Classical.arbitrary α

theorem gameOmega_def {T : ℕ} {α : Type} [Nonempty α] {Nseq : ℕ → ℕ} (t i : ℕ)
    (s : GameSampleSpace T α Nseq) :
    gameOmega t i s =
      if h : t < T + 1 ∧ 1 ≤ i ∧ i ≤ Nseq t then
        s (.omega ⟨t, h.1⟩ ⟨i - 1, by dsimp; omega⟩)
      else Classical.arbitrary α := by unfold gameOmega; rfl

private lemma gameOmega_eq_of_mem {T : ℕ} {α : Type} [Nonempty α] {Nseq : ℕ → ℕ} {t i : ℕ}
    (ht : t < T + 1) (hi1 : 1 ≤ i) (hiN : i ≤ Nseq t) (s : GameSampleSpace T α Nseq) :
    gameOmega t i s = s (.omega ⟨t, ht⟩ ⟨i - 1, by dsimp; omega⟩) := by
  unfold gameOmega; simp only [ht, hi1, hiN, and_self, ↓reduceDIte]; rfl

private lemma gameOmega_eq_arb {T : ℕ} {α : Type} [Nonempty α] {Nseq : ℕ → ℕ} {t i : ℕ}
    (h : ¬ (t < T + 1 ∧ 1 ≤ i ∧ i ≤ Nseq t)) (s : GameSampleSpace T α Nseq) :
    gameOmega t i s = Classical.arbitrary α := by
  unfold gameOmega; simp only [h, ↓reduceDIte]

theorem measurable_gameOmega {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} (t i : ℕ) :
    Measurable (gameOmega (T := T) (α := α) (Nseq := Nseq) t i) := by
  by_cases h : t < T + 1 ∧ 1 ≤ i ∧ i ≤ Nseq t
  · rw [show gameOmega (T := T) (α := α) (Nseq := Nseq) t i =
        fun s ↦ s (.omega ⟨t, h.1⟩ ⟨i - 1, by dsimp; omega⟩) from
      funext (gameOmega_eq_of_mem h.1 h.2.1 h.2.2)]; exact measurable_pi_apply _
  · rw [show gameOmega (T := T) (α := α) (Nseq := Nseq) t i = fun _ ↦ Classical.arbitrary α from
      funext (gameOmega_eq_arb h)]; exact measurable_const

private lemma mp_integral_comp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (MeasureTheory.integral_map hf.measurable.aemeasurable hg).symm

/-- The Gaussian noise coordinate `gameXi slot k` pushes `gameMeasure` forward to the product
of four `𝒩(0, 1 / 4)` marginals for `k < T + 2`. -/
theorem measurePreserving_site_xi {T : ℕ} {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {Nseq : ℕ → ℕ} (slot : Fin 2) {k : ℕ} (hk : k < T + 2) :
    MeasurePreserving (gameXi (T := T) (α := α) (Nseq := Nseq) slot k)
      (gameMeasure T α Nseq)
      (Measure.pi (fun _ : Fin 4 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0))) := by
  rw [show gameXi (T := T) (α := α) (Nseq := Nseq) slot k =
      Function.eval (SampleSite.xi slot ⟨k, hk⟩) from funext (gameXi_eq_of_lt slot hk),
    gameMeasure_def]
  exact MeasureTheory.measurePreserving_eval (siteMeasure T α Nseq) (SampleSite.xi slot ⟨k, hk⟩)

/-- The constraint index coordinate `gameOmega t i` pushes `gameMeasure` forward to the uniform
measure on `α` for `t < T + 1` and `1 ≤ i ≤ Nseq t`. -/
theorem measurePreserving_site_omega {T : ℕ} {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {Nseq : ℕ → ℕ} {t i : ℕ} (ht : t < T + 1) (hi1 : 1 ≤ i)
    (hiN : i ≤ Nseq t) :
    MeasurePreserving (gameOmega (T := T) (α := α) (Nseq := Nseq) t i)
      (gameMeasure T α Nseq) ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count) := by
  rw [show gameOmega (T := T) (α := α) (Nseq := Nseq) t i =
      Function.eval (SampleSite.omega ⟨t, ht⟩ ⟨i - 1, by dsimp; omega⟩) from
      funext (gameOmega_eq_of_mem ht hi1 hiN), gameMeasure_def]
  exact MeasureTheory.measurePreserving_eval (siteMeasure T α Nseq)
    (SampleSite.omega ⟨t, ht⟩ ⟨i - 1, by dsimp; omega⟩)

theorem game_stochOp_unbiased_and_variance {T : ℕ} {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {Nseq : ℕ → ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (slot : Fin 2) {k : ℕ} (hk : k < T + 2) :
    let P := gameMeasure T α Nseq
    let ξ_s := gameXi (T := T) (α := α) (Nseq := Nseq) slot k
    Integrable (fun s ↦ gameStochOp A x (ξ_s s)) P ∧
      ∫ s, gameStochOp A x (ξ_s s) ∂P = gameOp A x ∧
      Integrable (fun s ↦ ‖gameStochOp A x (ξ_s s) - gameOp A x‖ ^ 2) P ∧
      ∫ s, ‖gameStochOp A x (ξ_s s) - gameOp A x‖ ^ 2 ∂P = 1 := by
  intro P ξ_s
  let μg : Measure ℝ := ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)
  let μξ : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ μg)
  let R : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
  have hmp : MeasurePreserving ξ_s P μξ := measurePreserving_site_xi slot hk
  have hid_int : Integrable (fun t : ℝ ↦ t) μg :=
    memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal 1)
  have hid_sq_int : Integrable (fun t : ℝ ↦ t ^ 2) μg :=
    (ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := (1 / 4 : ℝ≥0))).integrable_sq
  have hid_mean : ∫ t : ℝ, t ∂μg = 0 := ProbabilityTheory.integral_id_gaussianReal
  have hid_var : ∫ t : ℝ, t ^ 2 ∂μg = 1 / 4 := by
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0))
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [μg, hid_mean] using hv
  have hev_mp : ∀ j : Fin 4, MeasurePreserving (fun r : Fin 4 → ℝ ↦ r j) μξ μg :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ μg)
  have hcoord_int : ∀ j : Fin 4, Integrable (fun r : Fin 4 → ℝ ↦ r j) μξ :=
    fun j ↦ (hev_mp j).integrable_comp_of_integrable hid_int
  have hcoord_sq_int : ∀ j : Fin 4, Integrable (fun r : Fin 4 → ℝ ↦ (r j) ^ 2) μξ :=
    fun j ↦ (hev_mp j).integrable_comp_of_integrable hid_sq_int
  have hcoord_mean : ∀ j : Fin 4, ∫ r : Fin 4 → ℝ, r j ∂μξ = 0 := fun j ↦ by
    rw [← hid_mean]; exact mp_integral_comp (hev_mp j) (g := fun t : ℝ ↦ t) (by fun_prop)
  have hcoord_sq_mean : ∀ j : Fin 4, ∫ r : Fin 4 → ℝ, (r j) ^ 2 ∂μξ = 1 / 4 := fun j ↦ by
    rw [← hid_var]; exact mp_integral_comp (hev_mp j) (g := fun t : ℝ ↦ t ^ 2) (by fun_prop)
  have hR_int : Integrable R μξ :=
    MeasureTheory.Integrable.of_eval_piLp (fun j ↦ by simpa [R] using hcoord_int j)
  have hR_mean : ∫ r : Fin 4 → ℝ, R r ∂μξ = 0 := by
    ext j
    have hev := MeasureTheory.eval_integral_piLp (q := 2)
      (fun k ↦ by simpa [R] using hcoord_int k) j
    simpa [R, hcoord_mean j] using hev
  have hFhat_int : Integrable (fun r : Fin 4 → ℝ ↦ gameStochOp A x r) μξ := by
    simpa [gameStochOp_def, R] using (integrable_const (gameOp A x)).add hR_int
  have hFhat_mean : ∫ s, gameStochOp A x (ξ_s s) ∂P = gameOp A x := by
    have hcont : Continuous fun r : Fin 4 → ℝ ↦ gameStochOp A x r :=
      (continuous_gameStochOp A).comp (continuous_const.prodMk continuous_id)
    rw [mp_integral_comp hmp (g := fun r : Fin 4 → ℝ ↦ gameStochOp A x r)
      hcont.aestronglyMeasurable]
    simp_rw [gameStochOp_def]; change ∫ y : Fin 4 → ℝ, gameOp A x + R y ∂μξ = gameOp A x
    rw [integral_add (integrable_const (gameOp A x)) hR_int, integral_const, hR_mean]; simp
  have hsq_eq : ∀ r : Fin 4 → ℝ,
      ‖gameStochOp A x r - gameOp A x‖ ^ 2 = ∑ j : Fin 4, (r j) ^ 2 := fun r ↦ by
    rw [gameStochOp_def, add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]; simp
  have hsq_int : Integrable (fun r : Fin 4 → ℝ ↦ ‖gameStochOp A x r - gameOp A x‖ ^ 2) μξ := by
    simp_rw [hsq_eq]; exact integrable_finsetSum Finset.univ fun j _ ↦ hcoord_sq_int j
  have hsq_mean : ∫ s, ‖gameStochOp A x (ξ_s s) - gameOp A x‖ ^ 2 ∂P = 1 := by
    rw [mp_integral_comp hmp (g := fun r : Fin 4 → ℝ ↦ ‖gameStochOp A x r - gameOp A x‖ ^ 2)
      hsq_int.aestronglyMeasurable]
    simp_rw [hsq_eq]; rw [integral_finsetSum Finset.univ fun j _ ↦ hcoord_sq_int j]
    simp_rw [hcoord_sq_mean]; norm_num
  exact ⟨hmp.integrable_comp_of_integrable hFhat_int, hFhat_mean,
    hmp.integrable_comp_of_integrable hsq_int, hsq_mean⟩

theorem game_uniform_hc_reg {T : ℕ} {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Nseq : ℕ → ℕ} {Y : Set (EuclideanSpace ℝ (Fin 4))}
    (hYconv : Convex ℝ Y) {D δ : ℝ} (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {g : α → EuclideanSpace ℝ (Fin 4) → ℝ} (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    {p₀ : EuclideanSpace ℝ (Fin 4)} (hp₀ : p₀ ∈ Y) (hδ : 0 < δ) (hslater : ∀ a, g a p₀ ≤ -δ)
    {t i : ℕ} (ht : t < T + 1) (hi1 : 1 ≤ i) (hiN : i ≤ Nseq t)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ Y) :
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤
      ((Fintype.card α : ℝ) * D / δ ^ 2) *
        ∫ s, (max (g (gameOmega (T := T) (α := α) (Nseq := Nseq) t i s) x) 0) ^ 2
          ∂(gameMeasure T α Nseq) := by
  have hmp := measurePreserving_site_omega (T := T) (α := α) (Nseq := Nseq) ht hi1 hiN
  have hint_eq : ∫ s, (max (g (gameOmega (T := T) (α := α) (Nseq := Nseq) t i s) x) 0) ^ 2
        ∂(gameMeasure T α Nseq) = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (max (g a x) 0) ^ 2 := by
    rw [mp_integral_comp hmp (g := fun a : α ↦ (max (g a x) 0) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable, integral_smul_measure,
      MeasureTheory.integral_count]
    simp [ENNReal.toReal_inv, smul_eq_mul]
  rw [hint_eq]; exact slater_infDist_sq_le_of_convex hYconv hdiam hgconv hp₀ hδ hslater hx

section FiltrationIndependence

@[instance_reducible]
private def siteSigma {T : ℕ} {α : Type} [MeasurableSpace α] {Nseq : ℕ → ℕ}
    (e : SampleSite T Nseq) : MeasurableSpace (GameSampleSpace T α Nseq) :=
  (instMeasurableSpaceSampleVal α e).comap (fun s ↦ s e)

private lemma iIndep_siteSigma {T : ℕ} {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} :
    iIndep (siteSigma (T := T) (α := α) (Nseq := Nseq)) (gameMeasure T α Nseq) := by
  have hind : iIndepFun (fun e (s : GameSampleSpace T α Nseq) ↦ s e) (gameMeasure T α Nseq) := by
    rw [gameMeasure_def]; exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  exact hind.iIndep

private lemma siteSigma_le {T : ℕ} {α : Type} [MeasurableSpace α] {Nseq : ℕ → ℕ}
    (e : SampleSite T Nseq) :
    siteSigma (T := T) (α := α) (Nseq := Nseq) e ≤
      (inferInstance : MeasurableSpace (GameSampleSpace T α Nseq)) :=
  (measurable_pi_apply e).comap_le

private def siteRank {T : ℕ} {Nseq : ℕ → ℕ} : SampleSite T Nseq → ℕ × ℕ
  | .xi 0 k => (k.1, 0)
  | .xi 1 k => (k.1, 1)
  | .omega t i => (t.1, 2 + i.1)

private def siteLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private lemma siteLt_irrefl (a : ℕ × ℕ) : ¬ siteLt a a := by rintro (h | ⟨_, h⟩) <;> omega

private lemma siteLt_trans {a b c : ℕ × ℕ} (hab : siteLt a b) (hbc : siteLt b c) :
    siteLt a c := by unfold siteLt at hab hbc ⊢; omega

private def siteSetBelow (T : ℕ) (Nseq : ℕ → ℕ) (r : ℕ × ℕ) : Set (SampleSite T Nseq) :=
  {e | siteLt (siteRank e) r}

private lemma siteSetBelow_mono {T : ℕ} {Nseq : ℕ → ℕ} {r₁ r₂ : ℕ × ℕ} (h : siteLt r₁ r₂) :
    siteSetBelow T Nseq r₁ ⊆ siteSetBelow T Nseq r₂ := fun _ he ↦ siteLt_trans he h

private lemma siteSigma_le_below {T : ℕ} {α : Type} [MeasurableSpace α] {Nseq : ℕ → ℕ}
    {e : SampleSite T Nseq} {r : ℕ × ℕ} (he : siteLt (siteRank e) r) :
    siteSigma (T := T) (α := α) (Nseq := Nseq) e ≤ ⨆ e' ∈ siteSetBelow T Nseq r, siteSigma e' :=
  le_iSup_of_le e (le_iSup (fun _ : e ∈ siteSetBelow T Nseq r ↦ siteSigma e) he)

private lemma indep_siteSigma_of_not_below {T : ℕ} {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {Nseq : ℕ → ℕ} {m : MeasurableSpace (GameSampleSpace T α Nseq)}
    {e₀ : SampleSite T Nseq} {r : ℕ × ℕ}
    (hm : m ≤ ⨆ e ∈ siteSetBelow T Nseq r, siteSigma e) (he₀ : ¬ siteLt (siteRank e₀) r) :
    Indep (siteSigma e₀) m (gameMeasure T α Nseq) := by
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (siteSigma_le (T := T) (α := α) (Nseq := Nseq))
    (iIndep_siteSigma (T := T) (α := α) (Nseq := Nseq))
    (Set.disjoint_singleton_left.mpr he₀ :
      Disjoint ({e₀} : Set (SampleSite T Nseq)) (siteSetBelow T Nseq r))
  exact ProbabilityTheory.indep_of_indep_of_le_right (ProbabilityTheory.indep_of_indep_of_le_left
    hind (le_iSup_of_le e₀ (le_iSup (fun _ : e₀ ∈ ({e₀} : Set _) ↦ siteSigma e₀) rfl))) hm

private lemma comap_gameXi_le {T : ℕ} {α : Type} [MeasurableSpace α] {Nseq : ℕ → ℕ}
    (slot : Fin 2) {k : ℕ} (hk : k < T + 2) :
    (inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap
        (gameXi (T := T) (α := α) (Nseq := Nseq) slot k) ≤ siteSigma (.xi slot ⟨k, hk⟩) := by
  rw [show gameXi (T := T) (α := α) (Nseq := Nseq) slot k = fun s ↦ s (.xi slot ⟨k, hk⟩) from
    funext (gameXi_eq_of_lt slot hk)]; exact le_rfl

private lemma comap_gameXi_le_below {T : ℕ} {α : Type} [MeasurableSpace α] {Nseq : ℕ → ℕ}
    (slot : Fin 2) {k : ℕ} (hk : k < T + 2) {r : ℕ × ℕ} (hlt : siteLt (k, slot.1) r) :
    (inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap
        (gameXi (T := T) (α := α) (Nseq := Nseq) slot k) ≤
      ⨆ e ∈ siteSetBelow T Nseq r, siteSigma e := by
  have hs : siteRank (SampleSite.xi (T := T) (Nseq := Nseq) slot ⟨k, hk⟩) = (k, slot.1) := by
    fin_cases slot <;> rfl
  exact (comap_gameXi_le slot hk).trans (siteSigma_le_below (hs ▸ hlt))

private lemma comap_gameOmega_le {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} {t i : ℕ} (ht : t < T + 1) (hi1 : 1 ≤ i) (hiN : i ≤ Nseq t) :
    (inferInstance : MeasurableSpace α).comap
        (gameOmega (T := T) (α := α) (Nseq := Nseq) t i) ≤
      siteSigma (SampleSite.omega ⟨t, ht⟩ ⟨i - 1, by dsimp; omega⟩) := by
  rw [show gameOmega (T := T) (α := α) (Nseq := Nseq) t i =
      fun s ↦ s (SampleSite.omega ⟨t, ht⟩ ⟨i - 1, by dsimp; omega⟩) from
    funext (gameOmega_eq_of_mem ht hi1 hiN)]; exact le_rfl

private lemma indep_gameXi_of_below {T : ℕ} {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {Nseq : ℕ → ℕ} {m : MeasurableSpace (GameSampleSpace T α Nseq)}
    (slot : Fin 2) {k : ℕ} (hk : k < T + 2)
    (hm : m ≤ ⨆ e ∈ siteSetBelow T Nseq (k, slot.1), siteSigma e) :
    Indep ((inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap
      (gameXi (T := T) (α := α) (Nseq := Nseq) slot k)) m (gameMeasure T α Nseq) := by
  have hs : siteRank (SampleSite.xi (T := T) (Nseq := Nseq) slot ⟨k, hk⟩) = (k, slot.1) := by
    fin_cases slot <;> rfl
  exact ProbabilityTheory.indep_of_indep_of_le_left
    (indep_siteSigma_of_not_below hm (by rw [hs]; exact siteLt_irrefl _)) (comap_gameXi_le slot hk)

private lemma indep_gameOmega_of_below {T : ℕ} {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] {Nseq : ℕ → ℕ} {m : MeasurableSpace (GameSampleSpace T α Nseq)}
    {t i : ℕ} (ht : t < T + 1) (hi1 : 1 ≤ i) (hiN : i ≤ Nseq t)
    (hm : m ≤ ⨆ e ∈ siteSetBelow T Nseq (t, 2 + (i - 1)), siteSigma e) :
    Indep ((inferInstance : MeasurableSpace α).comap
      (gameOmega (T := T) (α := α) (Nseq := Nseq) t i)) m (gameMeasure T α Nseq) :=
  ProbabilityTheory.indep_of_indep_of_le_left
    (indep_siteSigma_of_not_below hm (by simpa [siteRank] using siteLt_irrefl (t, 2 + (i - 1))))
    (comap_gameOmega_le ht hi1 hiN)

private lemma feasFilt_le_siteLt {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} {m₀ : MeasurableSpace (GameSampleSpace T α Nseq)}
    {t r : ℕ} (ht : t < T + 1) (hr : r ≤ Nseq t)
    (hm₀ : m₀ ≤ ⨆ e ∈ siteSetBelow T Nseq (t, 2), siteSigma e) :
    feasFilt m₀ (gameOmega (T := T) (α := α) (Nseq := Nseq) t) r ≤
      ⨆ e ∈ siteSetBelow T Nseq (t, 2 + r), siteSigma e := by
  induction r with
  | zero => simpa [feasFilt_zero] using hm₀
  | succ k ih =>
      rw [feasFilt_succ]
      refine sup_le ((ih (Nat.le_of_succ_le hr)).trans (iSup_le_iSup_of_subset
        (siteSetBelow_mono (Or.inr ⟨rfl, by omega⟩)))) ?_
      exact (comap_gameOmega_le ht (Nat.succ_pos k) hr).trans
        (siteSigma_le_below (by dsimp [siteRank, siteLt]; exact Or.inr ⟨rfl, by omega⟩))

private lemma korFiltU_le_siteLt {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} :
    ∀ k ≤ T,
      korFiltU ⊥ (gameXi (T := T) (α := α) (Nseq := Nseq) 0)
          (gameXi 1) gameOmega Nseq k ≤
        ⨆ e ∈ siteSetBelow T Nseq (k + 1, 0), siteSigma e := by
  intro k hk
  induction k with
  | zero => rw [korFiltU_zero]; exact bot_le
  | succ m ih =>
      rw [korFiltU_succ]
      have hV_le : korFiltV ⊥ (gameXi (T := T) (α := α) (Nseq := Nseq) 0)
            (gameXi 1) gameOmega Nseq m ≤
          ⨆ e ∈ siteSetBelow T Nseq (m + 1, 2), siteSigma e := by
        rw [korFiltV_def, korFiltMid_def]
        exact sup_le (sup_le ((ih (Nat.le_of_succ_le hk)).trans (iSup_le_iSup_of_subset
            (siteSetBelow_mono (Or.inr ⟨rfl, by omega⟩))))
          (comap_gameXi_le_below 0 (by omega) (Or.inr ⟨rfl, by simp⟩)))
          (comap_gameXi_le_below 1 (by omega) (Or.inr ⟨rfl, by simp⟩))
      exact (feasFilt_le_siteLt (by omega) le_rfl hV_le).trans
        (iSup_le_iSup_of_subset (siteSetBelow_mono (Or.inl (Nat.lt_succ_self (m + 1)))))

private lemma korFiltV_le_siteLt {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    korFiltV ⊥ (gameXi (T := T) (α := α) (Nseq := Nseq) 0)
        (gameXi 1) gameOmega Nseq (t - 1) ≤
      ⨆ e ∈ siteSetBelow T Nseq (t, 2), siteSigma e := by
  have hU := korFiltU_le_siteLt (T := T) (α := α) (Nseq := Nseq) (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at hU
  rw [korFiltV_def, korFiltMid_def, show t - 1 + 1 = t by omega]
  exact sup_le
    (sup_le (hU.trans (iSup_le_iSup_of_subset (siteSetBelow_mono (Or.inr ⟨rfl, by omega⟩))))
      (comap_gameXi_le_below 0 (by omega) (Or.inr ⟨rfl, by simp⟩)))
    (comap_gameXi_le_below 1 (by omega) (Or.inr ⟨rfl, by simp⟩))

theorem game_korFilt_indep {T : ℕ} {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} :
    (∀ k ∈ Finset.Icc 1 (T + 1),
      Indep ((inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap
          (gameXi (T := T) (α := α) (Nseq := Nseq) 0 k))
        (korFiltU ⊥ (gameXi 0) (gameXi 1) gameOmega Nseq (k - 1)) (gameMeasure T α Nseq)) ∧
    (∀ k ∈ Finset.Icc 1 (T + 1),
      Indep ((inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap
          (gameXi (T := T) (α := α) (Nseq := Nseq) 1 k))
        (korFiltMid ⊥ (gameXi 0) (gameXi 1) gameOmega Nseq (k - 1)) (gameMeasure T α Nseq)) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep ((inferInstance : MeasurableSpace α).comap
          (gameOmega (T := T) (α := α) (Nseq := Nseq) t i))
        (feasFilt (korFiltV ⊥ (gameXi 0) (gameXi 1) gameOmega Nseq (t - 1))
          (gameOmega t) (i - 1)) (gameMeasure T α Nseq)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; have hk_b := Finset.mem_Icc.mp hk
    have hm := korFiltU_le_siteLt (T := T) (α := α) (Nseq := Nseq) (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hm; exact indep_gameXi_of_below 0 (by omega) hm
  · intro k hk; have hk_b := Finset.mem_Icc.mp hk
    have hU := korFiltU_le_siteLt (T := T) (α := α) (Nseq := Nseq) (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hU; refine indep_gameXi_of_below 1 (by omega) ?_
    rw [korFiltMid_def, show k - 1 + 1 = k by omega]
    exact sup_le (hU.trans (iSup_le_iSup_of_subset (siteSetBelow_mono (Or.inr ⟨rfl, by omega⟩))))
      (comap_gameXi_le_below 0 (by omega) (Or.inr ⟨rfl, by simp⟩))
  · intro t ht i hi; have ht_b := Finset.mem_Icc.mp ht; have hi_b := Finset.mem_Icc.mp hi
    exact indep_gameOmega_of_below (by omega) hi_b.1 hi_b.2 (feasFilt_le_siteLt (by omega)
      (by omega : i - 1 ≤ Nseq t) (korFiltV_le_siteLt ht_b.1 ht_b.2))

private lemma popovFiltX_le_siteLt {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} :
    ∀ k ≤ T,
      popovFiltX ⊥ (gameXi (T := T) (α := α) (Nseq := Nseq) 0) gameOmega Nseq k ≤
        ⨆ e ∈ siteSetBelow T Nseq (k + 1, 0), siteSigma e := by
  intro k hk
  induction k with
  | zero => rw [popovFiltX_zero]; exact bot_le
  | succ m ih =>
      rw [popovFiltX_succ, popovFiltV_def, popovFiltU_def]
      have hV_le : (popovFiltX ⊥ (gameXi (T := T) (α := α) (Nseq := Nseq) 0) gameOmega Nseq m ⊔
            (inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap (gameXi 0 m)) ⊔
            (inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap (gameXi 0 (m + 1)) ≤
          ⨆ e ∈ siteSetBelow T Nseq (m + 1, 2), siteSigma e :=
        sup_le (sup_le ((ih (Nat.le_of_succ_le hk)).trans (iSup_le_iSup_of_subset
            (siteSetBelow_mono (Or.inr ⟨rfl, by omega⟩))))
          (comap_gameXi_le_below 0 (by omega) (Or.inl (by omega))))
          (comap_gameXi_le_below 0 (by omega) (Or.inr ⟨rfl, by simp⟩))
      exact (feasFilt_le_siteLt (by omega) le_rfl hV_le).trans
        (iSup_le_iSup_of_subset (siteSetBelow_mono (Or.inl (Nat.lt_succ_self (m + 1)))))

private lemma popovFiltV_le_siteLt {T : ℕ} {α : Type} [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    popovFiltV ⊥ (gameXi (T := T) (α := α) (Nseq := Nseq) 0) gameOmega Nseq (t - 1) ≤
      ⨆ e ∈ siteSetBelow T Nseq (t, 2), siteSigma e := by
  have hX := popovFiltX_le_siteLt (T := T) (α := α) (Nseq := Nseq) (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at hX
  rw [popovFiltV_def, popovFiltU_def, show t - 1 + 1 = t by omega]
  exact sup_le
    (sup_le (hX.trans (iSup_le_iSup_of_subset (siteSetBelow_mono (Or.inr ⟨rfl, by omega⟩))))
      (comap_gameXi_le_below 0 (by omega) (Or.inl (by omega))))
    (comap_gameXi_le_below 0 (by omega) (Or.inr ⟨rfl, by simp⟩))

theorem game_popovFilt_indep {T : ℕ} {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    {Nseq : ℕ → ℕ} :
    (∀ k ∈ Finset.Icc 1 (T + 1),
      Indep ((inferInstance : MeasurableSpace (Fin 4 → ℝ)).comap
          (gameXi (T := T) (α := α) (Nseq := Nseq) 0 k))
        (popovFiltU ⊥ (gameXi 0) gameOmega Nseq (k - 1)) (gameMeasure T α Nseq)) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep ((inferInstance : MeasurableSpace α).comap
          (gameOmega (T := T) (α := α) (Nseq := Nseq) t i))
        (feasFilt (popovFiltV ⊥ (gameXi 0) gameOmega Nseq (t - 1))
          (gameOmega t) (i - 1)) (gameMeasure T α Nseq)) := by
  refine ⟨?_, ?_⟩
  · intro k hk; have hk_b := Finset.mem_Icc.mp hk
    have hX := popovFiltX_le_siteLt (T := T) (α := α) (Nseq := Nseq) (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hX; refine indep_gameXi_of_below 0 (by omega) ?_
    rw [popovFiltU_def]; exact sup_le hX (comap_gameXi_le_below 0 (by omega) (Or.inl (by omega)))
  · intro t ht i hi; have ht_b := Finset.mem_Icc.mp ht; have hi_b := Finset.mem_Icc.mp hi
    exact indep_gameOmega_of_below (by omega) hi_b.1 hi_b.2 (feasFilt_le_siteLt (by omega)
      (by omega : i - 1 ≤ Nseq t) (popovFiltV_le_siteLt ht_b.1 ht_b.2))

end FiltrationIndependence

end ProductProbabilitySpace

section ConcreteGameNonVacuity

/-- Section 8 quadratic constraint matrix `B_i = (1 + i / 2000) • I_2` (`i < 1000`). -/
def gameConstrB (i : Fin 1000) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + (i : ℝ) / 2000) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem gameConstrB_def (i : Fin 1000) :
    gameConstrB i = (1 + (i : ℝ) / 2000) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold gameConstrB; rfl

/-- Section 8 linear constraint vector `c_i = (-6, -6)`. -/
def gameConstrC : Fin 1000 → Fin 2 → ℝ := fun _ _ ↦ (-6 : ℝ)

theorem gameConstrC_def : gameConstrC = fun (_ : Fin 1000) (_ : Fin 2) ↦ (-6 : ℝ) := by
  unfold gameConstrC; rfl

/-- Section 8 scalar constraint offset `d_i = -1`. -/
def gameConstrD : Fin 1000 → ℝ := fun _ ↦ (-1 : ℝ)

theorem gameConstrD_def : gameConstrD = fun _ : Fin 1000 ↦ (-1 : ℝ) := by unfold gameConstrD; rfl

/-- Section 8 combined quadratic constraint family on `Fin 2 × Fin 1000`. -/
def gameG : (Fin 2 × Fin 1000) → EuclideanSpace ℝ (Fin 4) → ℝ :=
  gGame gameConstrB gameConstrC gameConstrD

theorem gameG_def : gameG = gGame gameConstrB gameConstrC gameConstrD := by unfold gameG; rfl

/-- Section 8 exact subgradient selector on `Fin 2 × Fin 1000`. -/
def gameSel : (Fin 2 × Fin 1000) → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  gameSubgradSel gameConstrB gameConstrC

theorem gameSel_def : gameSel = gameSubgradSel gameConstrB gameConstrC := by
  unfold gameSel; rfl

/-- Concrete strict Slater interior point `p₀ = (3/4, 3/4, 3/4, 3/4) ∈ S`. -/
def gameSlaterPt : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ (3 / 4 : ℝ))

theorem gameSlaterPt_def : gameSlaterPt = WithLp.toLp 2 (fun _ : Fin 4 ↦ (3 / 4 : ℝ)) := by
  unfold gameSlaterPt; rfl

/-- Nonzero fallback direction `d₀ = (1, 1, 1, 1)` for `feasDirection`. -/
def gameD0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))

theorem gameD0_def : gameD0 = WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ)) := by unfold gameD0; rfl

theorem gameConstrB_posSemidef (i : Fin 1000) : (gameConstrB i).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [gameConstrB_def]) fun x ↦ ?_
  simp only [gameConstrB_def, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue]; norm_num
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i.1
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem gameSlaterPt_mem_boxSet4 : gameSlaterPt ∈ boxSet4 := by
  rw [mem_boxSet4_iff]; intro j; simp [gameSlaterPt_def]; norm_num

theorem gameG_slater_margin (a : Fin 2 × Fin 1000) : gameG a gameSlaterPt ≤ -6 := by
  rcases a with ⟨p, i⟩
  have hi_le : (i : ℝ) ≤ 1000 := by exact_mod_cast i.2.le
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hproj : ∀ k : Fin 2, playerProj p gameSlaterPt k = 3 / 4 := fun k ↦ by
    fin_cases p <;> simp [playerProj_def, gameSlaterPt_def]
  have heval : gameG (p, i) gameSlaterPt = (1 + (i : ℝ) / 2000) * (9 / 8) - 8 := by
    simp only [gameG_def, gGame_def, quadFun_def, Fin.sum_univ_two, hproj, gameConstrB_def,
      gameConstrC_def, gameConstrD_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue]; norm_num; ring
  rw [heval]; linarith

theorem gameSlaterPt_mem_feasibleSet : gameSlaterPt ∈ feasibleSet boxSet4 gameG :=
  mem_feasibleSet_iff.mpr ⟨fun a ↦ (gameG_slater_margin a).trans (by norm_num),
    gameSlaterPt_mem_boxSet4⟩

theorem zero_notMem_feasibleSet_gameG :
    (0 : EuclideanSpace ℝ (Fin 4)) ∉ feasibleSet boxSet4 gameG := by
  intro hmem; have hle := (mem_feasibleSet_iff.mp hmem).1 (0, 0)
  have hval : gameG (0, 0) 0 = 1 := by
    simp [gameG_def, gGame_def, quadFun_def, playerProj_def, gameConstrD_def]
  linarith

theorem norm_subgrad_gameG_le_13 (a : Fin 2 × Fin 1000) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ boxSet4) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ Optimization.hilbertSubdiff (gameG a) z) : ‖w‖ ≤ 13 := by
  rw [gameG_def] at hw
  rw [eq_gameSubgradSel_of_mem_hilbertSubdiff gameConstrB_posSemidef gameConstrC gameConstrD a hw,
    gameSubgradSel_def, norm_embedPlayer]
  refine (norm_quadSubgrad_le (gameConstrB a.2) (gameConstrC a.2)
    (playerProj_mem_Icc_of_mem_boxSet4 a.1 hz)).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
  have hi_le : (a.2 : ℝ) ≤ 1000 := by exact_mod_cast a.2.2.le
  have hi_nn : (0 : ℝ) ≤ a.2 := Nat.cast_nonneg _
  have hrow : ∀ k : Fin 2,
      ((∑ j : Fin 2, |gameConstrB a.2 k j + gameConstrB a.2 j k|) + |gameConstrC a.2 k|) ^ 2 ≤
        81 := fun k ↦ by
    have hsum : (∑ j : Fin 2, |gameConstrB a.2 k j + gameConstrB a.2 j k|) +
        |gameConstrC a.2 k| = 2 * (1 + (a.2 : ℝ) / 2000) + 6 := by
      fin_cases k <;> simp only [Fin.sum_univ_two, gameConstrB_def, gameConstrC_def,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, abs_zero,
        abs_neg, Nat.abs_ofNat] <;> rw [abs_of_nonneg (by positivity)] <;> ring
    rw [hsum]; nlinarith
  exact (Finset.sum_le_sum fun k _ ↦ hrow k).trans (by norm_num)

/-- **Joint Non-Vacuity Theorem (Section 8 Constrained Zero-Sum Game):**
On the Section 8 constrained two-player zero-sum matrix game over `Y = [-1, 1]^4` (`D = 16`),
payoff matrix `A = !![2, 0; 0, 3]` (`L = 3`, `M = 0`), `m = 1000` convex quadratic constraints
per player (`2000` total), Slater point `p₀ = (3/4, 3/4, 3/4, 3/4)` (`δ = 6`, `c = 8000 / 9`,
`M_g = 13`), Gaussian noise `𝒩(0, 0.5^2 I_4)` (`σ = 1`), `w₄ = 1 / 10`, `αbar = 1 / 10`,
`β = 1`, `x₀ _ = p₀`, horizon `T ≥ 2`, and any sample schedule `Nseq t ≥ 1`:
1. `(0, 0, 0, 0) ∉ feasibleSet boxSet4 gameG`,
2. all standing Assumptions 1–6 hold simultaneously, and
3. `thm_Kor1_decay_of_le`, `thm_Kor1_const_of_le`, `thm_Kor2_of_le`, and all three parts of
   `thm_Popov` hold simultaneously on `GameSampleSpace T (Fin 2 × Fin 1000) Nseq`. -/
theorem zeroSumGame_joint_nonvacuity {T : ℕ} (hT : 2 ≤ T) (Nseq : ℕ → ℕ)
    (hN : ∀ t, 1 ≤ Nseq t) :
    let P := gameMeasure T (Fin 2 × Fin 1000) Nseq
    let S := feasibleSet boxSet4 gameG
    let F := gameOp gameMatrix
    let Fhat := gameStochOp gameMatrix
    let ξ₁ := gameXi (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq) 0
    let ξ₂ := gameXi (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq) 1
    let ω := gameOmega (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq)
    let x₀ : GameSampleSpace T (Fin 2 × Fin 1000) Nseq → EuclideanSpace ℝ (Fin 4) :=
      fun _ ↦ gameSlaterPt
    let c : ℝ := 8000 / 9
    let M_g : ℝ := 13
    let q : ℝ := (1 : ℝ) * (2 - 1) / (c * M_g ^ 2)
    let w₄ : ℝ := 1 / 10
    let αbar : ℝ := 1 / 10
    let B : ℝ := boundedOpConst F 3 0 16 (0 : EuclideanSpace ℝ (Fin 4))
    let αkorDim : ℕ → ℝ := cappedStep αbar (Real.sqrt (1 - w₄) / (Real.sqrt 2 * 3))
    let αkorConst : ℕ → ℝ :=
      fun _ ↦ min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * 3))
    let γkorInv : ℕ → ℝ := fun k ↦ (αkorDim k)⁻¹
    let xKorDim : ℕ → GameSampleSpace T (Fin 2 × Fin 1000) Nseq → EuclideanSpace ℝ (Fin 4) :=
      fun k s ↦ korpelevichX boxSet4 gameG gameSel gameD0 1 Fhat αkorDim Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xKorConst : ℕ → GameSampleSpace T (Fin 2 × Fin 1000) Nseq → EuclideanSpace ℝ (Fin 4) :=
      fun k s ↦ korpelevichX boxSet4 gameG gameSel gameD0 1 Fhat αkorConst Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let αpopDim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let αpopConst : ℕ → ℝ := fun _ ↦ αbar / Real.sqrt T
    let γpopInv : ℕ → ℝ := fun k ↦ (αpopDim k)⁻¹
    let xPopDim : ℕ → GameSampleSpace T (Fin 2 × Fin 1000) Nseq → EuclideanSpace ℝ (Fin 4) :=
      fun k s ↦ popovX boxSet4 gameG gameSel gameD0 1 Fhat αpopDim Nseq
        (fun j ↦ ξ₁ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xPopConst : ℕ → GameSampleSpace T (Fin 2 × Fin 1000) Nseq → EuclideanSpace ℝ (Fin 4) :=
      fun k s ↦ popovX boxSet4 gameG gameSel gameD0 1 Fhat αpopConst Nseq
        (fun j ↦ ξ₁ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let Kkor : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * (0 : ℝ) ^ 2 + 13 * (1 : ℝ) ^ 2
    let Kpop : ℝ := ((1 - q) / q + 3) * B ^ 2 + 8 * (1 : ℝ) ^ 2
    (0 : EuclideanSpace ℝ (Fin 4)) ∉ S ∧
    (IsClosed boxSet4 ∧ Convex ℝ boxSet4 ∧ (∀ u ∈ boxSet4, ∀ v ∈ boxSet4, ‖u - v‖ ^ 2 ≤ 16)) ∧
    (S.Nonempty ∧ (∀ a, Continuous (gameG a)) ∧ (∀ a, ConvexOn ℝ Set.univ (gameG a))) ∧
    (∀ a, ∀ z ∈ boxSet4, ∀ d ∈ Optimization.hilbertSubdiff (gameG a) z, ‖d‖ ≤ M_g) ∧
    (GameTheory.IsMonotoneOperatorOn boxSet4 F ∧
      (∀ u ∈ boxSet4, ∀ v ∈ boxSet4, ‖F u - F v‖ ≤ 3 * ‖u - v‖ + 0)) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ boxSet4,
      Metric.infDist x S ^ 2 ≤ c * ∫ s, (max (gameG (ω t i s) x) 0) ^ 2 ∂P) ∧
    (∀ slot : Fin 2, ∀ k ≤ T + 1, ∀ x : EuclideanSpace ℝ (Fin 4),
      ∫ s, Fhat x (gameXi slot k s) ∂P = F x ∧
      ∫ s, ‖Fhat x (gameXi slot k s) - F x‖ ^ 2 ∂P = 1) ∧
    (∫ s, modDualGap S F (weightedAvg T αkorDim (fun k ↦ xKorDim k s)) ∂P ≤
      Real.sqrt 2 * 16 / (αbar * Real.sqrt T) +
        ((αbar / Real.sqrt 2) * Kkor * Real.log ((T : ℝ) + 1)) / Real.sqrt T +
        ∫ s, infeasTerm S F (weightedAvg T αkorDim (fun k ↦ xKorDim k s))
          (projectedWeightedAvg S T αkorDim (fun k ↦ xKorDim k s)) ∂P) ∧
    (∫ s, modDualGap S F (weightedAvg T αkorConst (fun k ↦ xKorConst k s)) ∂P ≤
      16 / (αbar * Real.sqrt T) + αbar * Kkor / Real.sqrt T +
        ∫ s, infeasTerm S F (weightedAvg T αkorConst (fun k ↦ xKorConst k s))
          (projectedWeightedAvg S T αkorConst (fun k ↦ xKorConst k s)) ∂P) ∧
    (∫ s, modDualGap S F (weightedAvg T γkorInv (fun k ↦ xKorDim k s)) ∂P ≤
      (3 * 16 / αbar + αbar * Kkor) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
        ∫ s, infeasTerm S F (weightedAvg T γkorInv (fun k ↦ xKorDim k s))
          (projectedWeightedAvg S T γkorInv (fun k ↦ xKorDim k s)) ∂P) ∧
    (∫ s, modDualGap S F (weightedAvg T αpopDim (fun k ↦ xPopDim k s)) ∂P ≤
      (Real.sqrt 2 * 16 / αbar + (αbar / Real.sqrt 2) * Kpop * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T +
        ∫ s, infeasTerm S F (weightedAvg T αpopDim (fun k ↦ xPopDim k s))
          (projectedWeightedAvg S T αpopDim (fun k ↦ xPopDim k s)) ∂P) ∧
    (∫ s, modDualGap S F ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xPopConst k s) ∂P ≤
      (16 / αbar + αbar * Kpop) / Real.sqrt T +
        ∫ s, infeasTerm S F ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xPopConst k s)
          (projectedWeightedAvg S T (fun _ ↦ (1 : ℝ)) (fun k ↦ xPopConst k s)) ∂P) ∧
    (∫ s, modDualGap S F (weightedAvg T γpopInv (fun k ↦ xPopDim k s)) ∂P ≤
      (3 * 16 / αbar + αbar * Kpop) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
        ∫ s, infeasTerm S F (weightedAvg T γpopInv (fun k ↦ xPopDim k s))
          (projectedWeightedAvg S T γpopInv (fun k ↦ xPopDim k s)) ∂P) := by
  intro P S F Fhat ξ₁ ξ₂ ω x₀ c M_g q w₄ αbar B αkorDim αkorConst γkorInv xKorDim xKorConst
    αpopDim αpopConst γpopInv xPopDim xPopConst Kkor Kpop
  have hT1 : 1 ≤ T := by omega
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 4)) ∈ boxSet4 :=
    mem_boxSet4_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hg_cont : ∀ a, Continuous (gameG a) := gameG_def.symm ▸ continuous_gGame _ _ _
  have hg_conv : ∀ a, ConvexOn ℝ Set.univ (gameG a) :=
    gameG_def.symm ▸ convexOn_gGame gameConstrB_posSemidef _ _
  have hsel : ∀ a, ∀ z ∈ boxSet4, 0 < max (gameG a z) 0 →
      gameSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (gameG a y) 0) z := fun a _ _ h ↦ by
    rw [gameG_def] at h ⊢; rw [gameSel_def]
    exact gameSubgradSel_mem_hilbertSubdiff_max_zero gameConstrB_posSemidef gameConstrC
      gameConstrD a _ h
  have hMg_bd : ∀ a, ∀ z ∈ boxSet4, ∀ d ∈ Optimization.hilbertSubdiff (gameG a) z, ‖d‖ ≤ M_g :=
    fun a _ hz _ hw ↦ norm_subgrad_gameG_le_13 a hz hw
  have hmono : GameTheory.IsMonotoneOperatorOn boxSet4 F := gameOp_isMonotone gameMatrix boxSet4
  have hgrowth : ∀ u ∈ boxSet4, ∀ v ∈ boxSet4, ‖F u - F v‖ ≤ 3 * ‖u - v‖ + 0 :=
    fun u _ v _ ↦ by simpa only [add_zero] using gameOp_gameMatrix_lipschitz u v
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hq_lt : (1 : ℝ) * (2 - 1) / (c * M_g ^ 2) < 1 := by dsimp [c, M_g]; norm_num
  have hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ boxSet4,
      Metric.infDist x S ^ 2 ≤ c * ∫ s, (max (gameG (ω t i s) x) 0) ^ 2 ∂P :=
    fun t ht i hi x hx ↦
      (game_uniform_hc_reg (T := T) (Nseq := Nseq) convex_boxSet4 diam_boxSet4 hg_conv
        gameSlaterPt_mem_boxSet4 (by norm_num : (0 : ℝ) < 6) gameG_slater_margin
        (by have := (Finset.mem_Icc.mp ht).2; omega : t < T + 1)
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hx).trans_eq
        (by congr 1; dsimp [c]; simp [Fintype.card_prod]; norm_num)
  have hxi_all := fun slot k (hk : k ≤ T + 1) x ↦ game_stochOp_unbiased_and_variance
    (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq) gameMatrix x slot (by omega : k < T + 2)
  have hkor_ind := game_korFilt_indep (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq)
  have hpop_ind := game_popovFilt_indep (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq)
  have hα_decay_le : αbar ≤ Real.sqrt (1 - w₄) / 3 := by
    dsimp [αbar, w₄]
    linarith [Real.le_sqrt_of_sq_le (by norm_num : (3 / 10 : ℝ) ^ 2 ≤ 1 - 1 / 10)]
  have hα_const_le : αbar / Real.sqrt T ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * 3) := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : αbar / Real.sqrt T ≤ αbar / Real.sqrt 2 := div_le_div_of_nonneg_left
      (by dsimp [αbar]; norm_num) h2 (Real.sqrt_le_sqrt (by exact_mod_cast hT))
    exact h1.trans (by dsimp [αbar, w₄]; rw [div_le_div_iff₀ h2 (by positivity)]; nlinarith)
  have hξ_m (slot : Fin 2) := fun k (_ : k ∈ Finset.Icc 1 (T + 1)) ↦
    measurable_gameXi (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq) slot k
  have hω_m := fun t (_ : t ∈ Finset.Icc 1 T) i (_ : i ∈ Finset.Icc 1 (Nseq t)) ↦
    measurable_gameOmega (T := T) (α := Fin 2 × Fin 1000) (Nseq := Nseq) t i
  have hξ_varInt (slot : Fin 2) := fun k (hk : k ∈ Finset.Icc 1 (T + 1)) x (_ : x ∈ boxSet4) ↦
    (hxi_all slot k (Finset.mem_Icc.mp hk).2 x).2.2.1
  have hξ_var (slot : Fin 2) := fun k (hk : k ∈ Finset.Icc 1 (T + 1)) x (_ : x ∈ boxSet4) ↦
    le_of_eq_of_le (hxi_all slot k (Finset.mem_Icc.mp hk).2 x).2.2.2
      (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 2)
  have hSne : S.Nonempty := ⟨gameSlaterPt, gameSlaterPt_mem_feasibleSet⟩
  have hx0Y : ∀ s, x₀ s ∈ boxSet4 := fun _ ↦ gameSlaterPt_mem_boxSet4
  have hξ_i (slot : Fin 2) := fun k (hk : k ∈ Finset.Icc 1 (T + 1)) x (_ : x ∈ boxSet4) ↦
    (hxi_all slot k (Finset.mem_Icc.mp hk).2 x).1
  have hξ_e (slot : Fin 2) := fun k (hk : k ∈ Finset.Icc 1 (T + 1)) x (_ : x ∈ boxSet4) ↦
    (hxi_all slot k (Finset.mem_Icc.mp hk).2 x).2.1
  have hg_m : Measurable (Function.uncurry gameG) := gameG_def.symm ▸ measurable_gGame _ _ _
  have hs_m : Measurable (Function.uncurry gameSel) := by
    rw [gameSel_def]; exact measurable_gameSubgradSel gameConstrB gameConstrC
  have hFm := measurable_gameOp gameMatrix
  have hFhm := measurable_gameStochOp gameMatrix
  have hkor1_dim := thm_Kor1_decay_of_le (P := P) isClosed_boxSet4 convex_boxSet4 gameD0
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
    (by norm_num) hg_m hs_m hg_cont hg_conv hsel (by norm_num) hMg_bd hSne diam_boxSet4 hFm hFhm
    (by norm_num : (0 : ℝ) < 3) le_rfl hmono hgrowth h0_mem gameSlaterPt_mem_feasibleSet hT1
    hα_decay_le Nseq (fun k _ ↦ hN k) bot_le measurable_const hx0Y ξ₁ ξ₂ ω (hξ_m 0) (hξ_m 1) hω_m
    hkor_ind.1 hkor_ind.2.1 hkor_ind.2.2 hc_pos hq_lt hc_reg (hξ_i 1) (hξ_e 1) (hξ_varInt 0)
    (hξ_var 0) (hξ_varInt 1) (hξ_var 1)
  have hkor1_const := thm_Kor1_const_of_le (P := P) isClosed_boxSet4 convex_boxSet4 gameD0
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
    (by norm_num) hg_m hs_m hg_cont hg_conv hsel (by norm_num) hMg_bd hSne diam_boxSet4 hFm hFhm
    (by norm_num : (0 : ℝ) < 3) le_rfl hmono hgrowth h0_mem gameSlaterPt_mem_feasibleSet hT1
    hα_const_le Nseq (fun k _ ↦ hN k) bot_le measurable_const hx0Y ξ₁ ξ₂ ω (hξ_m 0) (hξ_m 1) hω_m
    hkor_ind.1 hkor_ind.2.1 hkor_ind.2.2 hc_pos hq_lt hc_reg (hξ_i 1) (hξ_e 1) (hξ_varInt 0)
    (hξ_var 0) (hξ_varInt 1) (hξ_var 1)
  have hkor2 := thm_Kor2_of_le (P := P) isClosed_boxSet4 convex_boxSet4 gameD0
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
    (by norm_num) hg_m hs_m hg_cont hg_conv hsel (by norm_num) hMg_bd hSne diam_boxSet4 hFm hFhm
    (by norm_num : (0 : ℝ) < 3) le_rfl hmono hgrowth h0_mem gameSlaterPt_mem_feasibleSet hT
    hα_decay_le Nseq (fun k _ ↦ hN k) bot_le measurable_const hx0Y ξ₁ ξ₂ ω (hξ_m 0) (hξ_m 1) hω_m
    hkor_ind.1 hkor_ind.2.1 hkor_ind.2.2 hc_pos hq_lt hc_reg (hξ_i 1) (hξ_e 1) (hξ_varInt 0)
    (hξ_var 0) (hξ_varInt 1) (hξ_var 1)
  have hpop := thm_Popov (P := P) (αbar := αbar) isClosed_boxSet4 convex_boxSet4 gameD0
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by dsimp [αbar]; norm_num)
    hg_m hs_m hg_cont hg_conv hsel (by norm_num) hMg_bd hSne diam_boxSet4 hFm hFhm
    (by norm_num : (0 : ℝ) ≤ 3) le_rfl hmono hgrowth h0_mem gameSlaterPt_mem_feasibleSet
    hT1 Nseq (fun k _ ↦ hN k) bot_le measurable_const hx0Y ξ₁ ω (fun j _ ↦ measurable_gameXi 0 j)
    hω_m hpop_ind.1 hpop_ind.2 hc_pos hq_lt hc_reg (hξ_i 0) (hξ_e 0) (hξ_varInt 0) (hξ_var 0)
  exact ⟨zero_notMem_feasibleSet_gameG, ⟨isClosed_boxSet4, convex_boxSet4, diam_boxSet4⟩,
    ⟨hSne, hg_cont, hg_conv⟩, hMg_bd, ⟨hmono, hgrowth⟩, hc_reg,
    fun slot k hk x ↦ ⟨(hxi_all slot k hk x).2.1, (hxi_all slot k hk x).2.2.2⟩,
    hkor1_dim, hkor1_const, hkor2, hpop.1, hpop.2.1, hpop.2.2 hT⟩

end ConcreteGameNonVacuity

end

end Papers.arxiv_2509_12613
