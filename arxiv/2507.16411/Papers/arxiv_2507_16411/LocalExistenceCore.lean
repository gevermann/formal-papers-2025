module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.MildSolution

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small-Time Local Existence, Restart Continuation, and Volterra Core

Formalizes the Volterra integral continuity and contraction estimates, Duhamel cocycle
decomposition, small-time local existence and uniqueness via Banach fixed-point contraction on
$C([0, T_0], C_0(\mathbf{H}_n, \mathbb{R}))$, uniform restart continuation, and nonnegativity
propagation for the semilinear mixed heat equation on the $n$-dimensional Heisenberg group
(`arXiv:2507.16411`, Theorem 1.2 `\label{Local}` and Remark 1.1(c)).

## Main declarations

* `Papers.arxiv_2507_16411.norm_duhamelOperator_sub_split_le`,
  `Papers.arxiv_2507_16411.historyMemoryTerm`,
  `Papers.arxiv_2507_16411.duhamelOperator_add_eq`,
  `Papers.arxiv_2507_16411.exists_extension_aux`.
* `Papers.arxiv_2507_16411.existsUnique_isGeneralMildSolutionOn_small_time`,
  `Papers.arxiv_2507_16411.exists_extension_isGeneralMildSolutionOn`,
  `Papers.arxiv_2507_16411.nonneg_of_isGeneralMildSolutionOn`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Theorem 1.2 (`\label{Local}`, lines 190–201) & Remark 1.1(c) (line 228):
  `existsUnique_isGeneralMildSolutionOn_small_time`,
  `exists_extension_isGeneralMildSolutionOn`,
  `nonneg_of_isGeneralMildSolutionOn`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-- Continuous functions vanishing at infinity on the $n$-dimensional Heisenberg group. -/
abbrev C₀H (n : ℕ) := C₀(HeisenbergGroupN n, ℝ)

/-- $L^r(\mathbf{H}_n)$ space with respect to Haar volume measure. -/
noncomputable abbrev LpH (n : ℕ) (r : ℝ) :=
  Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n))

/-- Heisenberg heat semigroup acting on $C_0(\mathbf{H}_n, \mathbb{R})$. -/
noncomputable abbrev S₀ (n : ℕ) (hn : 1 ≤ n) :=
  heisenbergHeatSemigroupZeroAtInfty n hn

/-- Heisenberg heat semigroup acting on $L^r(\mathbf{H}_n)$ for $1 \le r < \infty$. -/
noncomputable abbrev SLp (n : ℕ) (hn : 1 ≤ n) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :=
  heisenbergHeatSemigroupLp n hn (ENNReal.ofReal r)

/-- Definitional unfolding of `SLp`. -/
theorem SLp_def (n : ℕ) (hn : 1 ≤ n) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :
    SLp n hn r = heisenbergHeatSemigroupLp n hn (ENNReal.ofReal r) := rfl

/-! ### 1. Contraction Step Size, Interval Clamping, and Volterra Bounds -/

section Helpers

variable {n : ℕ}

/-- Contraction constant controlling the small-time Picard step size. -/
noncomputable def smallStepConst (c₁ p₁ c₂ p₂ γ M : ℝ) : ℝ :=
  (c₁ / ((1 - γ) * (2 - γ))) * (M ^ p₁ + 2 * M ^ (p₁ - 1)) + c₂ * (M ^ p₂ + 2 * M ^ (p₂ - 1)) + 1

/-- Small-time step bound guaranteeing contraction of the Duhamel operator on a ball of radius
`M`. -/
noncomputable def smallStepOfBound (c₁ p₁ c₂ p₂ γ M : ℝ) : ℝ :=
  min 1 (min (M / (2 * smallStepConst c₁ p₁ c₂ p₂ γ M))
    (1 / (2 * smallStepConst c₁ p₁ c₂ p₂ γ M)))

lemma smallStepConst_pos {c₁ p₁ c₂ p₂ γ M : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hγ : γ < 1) (hM : 0 < M) : 0 < smallStepConst c₁ p₁ c₂ p₂ γ M := by
  have : 0 < 1 - γ := sub_pos.mpr hγ; have : 0 < 2 - γ := by linarith
  dsimp [smallStepConst]; positivity

lemma smallStepOfBound_pos {c₁ p₁ c₂ p₂ γ M : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hγ : γ < 1) (hM : 0 < M) : 0 < smallStepOfBound c₁ p₁ c₂ p₂ γ M :=
  lt_min zero_lt_one (lt_min (div_pos hM (mul_pos two_pos (smallStepConst_pos hc₁ hc₂ hγ hM)))
    (div_pos one_pos (mul_pos two_pos (smallStepConst_pos hc₁ hc₂ hγ hM))))

lemma smallStepOfBound_le_one (c₁ p₁ c₂ p₂ γ M : ℝ) :
    smallStepOfBound c₁ p₁ c₂ p₂ γ M ≤ 1 := min_le_left _ _

lemma smallStepOfBound_bounds {c₁ p₁ c₂ p₂ γ M : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hγ : γ < 1) (hM : 0 < M) :
    c₁ * ((smallStepOfBound c₁ p₁ c₂ p₂ γ M) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ +
      c₂ * (smallStepOfBound c₁ p₁ c₂ p₂ γ M) * M ^ p₂ ≤ M / 2 ∧
    2 * c₁ * ((smallStepOfBound c₁ p₁ c₂ p₂ γ M) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
      2 * c₂ * (smallStepOfBound c₁ p₁ c₂ p₂ γ M) * M ^ (p₂ - 1) ≤ 1 / 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have h2γ : 0 < 2 - γ := by linarith
  let δ := smallStepOfBound c₁ p₁ c₂ p₂ γ M; let K := smallStepConst c₁ p₁ c₂ p₂ γ M
  have hδ : 0 < δ := smallStepOfBound_pos hc₁ hc₂ hγ hM
  have hK : 0 < K := smallStepConst_pos hc₁ hc₂ hγ hM
  have hpow_le : δ ^ (2 - γ) / ((1 - γ) * (2 - γ)) ≤ δ / ((1 - γ) * (2 - γ)) :=
    div_le_div_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge hδ
      (smallStepOfBound_le_one _ _ _ _ _ _) (by linarith)).trans_eq (Real.rpow_one _))
      (mul_pos h1γ h2γ).le
  have hδKM : δ * K ≤ M / 2 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hK.le).trans_eq
      (by have hKne := hK.ne'; dsimp [K] at hKne ⊢; field_simp [hKne])
  have hδK1 : δ * K ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hK.le).trans_eq
      (by have hKne := hK.ne'; dsimp [K] at hKne ⊢; field_simp [hKne])
  have := Real.rpow_nonneg hM.le (p₁ - 1); have := Real.rpow_nonneg hM.le (p₂ - 1)
  have := Real.rpow_nonneg hM.le p₁; have := Real.rpow_nonneg hM.le p₂
  refine ⟨le_trans ?_ hδKM, le_trans ?_ hδK1⟩
  · have h1 : c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ ≤
        δ * ((c₁ / ((1 - γ) * (2 - γ))) * (M ^ p₁ + 2 * M ^ (p₁ - 1))) := by
      calc _ ≤ c₁ * (δ / ((1 - γ) * (2 - γ))) * M ^ p₁ := by gcongr
        _ = δ * ((c₁ / ((1 - γ) * (2 - γ))) * M ^ p₁) := by ring
        _ ≤ _ := by gcongr; linarith
    have h2 : c₂ * δ * M ^ p₂ ≤ δ * (c₂ * (M ^ p₂ + 2 * M ^ (p₂ - 1))) := by
      rw [show c₂ * δ * M ^ p₂ = δ * (c₂ * M ^ p₂) by ring]; gcongr; linarith
    dsimp [K, smallStepConst]; linarith [hδ.le]
  · have h1 : 2 * c₁ * (δ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) ≤
        δ * ((c₁ / ((1 - γ) * (2 - γ))) * (M ^ p₁ + 2 * M ^ (p₁ - 1))) := by
      calc _ ≤ 2 * c₁ * (δ / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) := by gcongr
        _ = δ * ((c₁ / ((1 - γ) * (2 - γ))) * (2 * M ^ (p₁ - 1))) := by ring
        _ ≤ _ := by gcongr; linarith
    have h2 : 2 * c₂ * δ * M ^ (p₂ - 1) ≤ δ * (c₂ * (M ^ p₂ + 2 * M ^ (p₂ - 1))) := by
      rw [show 2 * c₂ * δ * M ^ (p₂ - 1) = δ * (c₂ * (2 * M ^ (p₂ - 1))) by ring]
      gcongr; linarith
    dsimp [K, smallStepConst]; linarith [hδ.le]

lemma smallStepOfBound_le_bounds {c₁ p₁ c₂ p₂ γ M τ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hγ : γ < 1) (hM : 0 < M) (hτ₀ : 0 ≤ τ) (hτ : τ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ M) :
    c₁ * (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ p₁ + c₂ * τ * M ^ p₂ ≤ M / 2 ∧
    2 * c₁ * (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
      2 * c₂ * τ * M ^ (p₂ - 1) ≤ 1 / 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have h2γ : 0 < 2 - γ := by linarith
  have hp_le := Real.rpow_le_rpow hτ₀ hτ h2γ.le
  obtain ⟨hg, hl⟩ := smallStepOfBound_bounds hc₁ hc₂ hγ hM
  refine ⟨le_trans ?_ hg, le_trans ?_ hl⟩ <;> gcongr

private lemma uIcc_sub_left {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : uIcc 0 a ⊆ uIcc 0 b := by
  rw [uIcc_of_le ha, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_right hab

private lemma uIcc_sub_right {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : uIcc a b ⊆ uIcc 0 b := by
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha

lemma step_induction_Icc {P : ℝ → Prop} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (h0 : P 0) (hstep : ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T → P t₀ → P (min (t₀ + δ) T)) : P T := by
  have hind : ∀ k : ℕ, P (min ((k : ℝ) * δ) T) := by
    intro k; induction k with
    | zero => simpa [hT.le] using h0
    | succ k ih =>
      have hmin : min (min ((k : ℝ) * δ) T + δ) T = min (((k + 1 : ℕ) : ℝ) * δ) T := by
        push_cast; rw [← min_add_add_right, min_assoc, min_eq_right (by linarith : T ≤ T + δ)]
        congr 1; ring
      rw [← hmin]; exact hstep _ (le_min (mul_nonneg (Nat.cast_nonneg k) hδ.le) hT.le)
        (min_le_right _ _) ih
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  simpa [min_eq_right ((div_lt_iff₀ hδ).mp hk).le] using hind k

lemma abs_zeroAtInfty_le_norm (v : C₀H n) (η : HeisenbergGroupN n) : |v η| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    BoundedContinuousFunction.norm_coe_le_norm v.toBCF η

lemma norm_zeroAtInfty_le {v : C₀H n} {M : ℝ} (hM : 0 ≤ M) (h : ∀ η, |v η| ≤ M) :
    ‖v‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hM).mpr fun η ↦ by simpa [Real.norm_eq_abs] using h η

/-- Clamps a real number `t` to `[0, T]` when `0 ≤ T`. -/
def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampIcc_of_mem {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    clampIcc (ht.1.trans ht.2) t = ⟨t, ht⟩ := by
  ext; dsimp [clampIcc]; rw [min_eq_left ht.2, max_eq_right ht.1]

/-- Constant extension of a continuous map on `[0, T]` to `ℝ` via `clampIcc`. -/
noncomputable def extendIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (w : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E := w (clampIcc hT t)

/-- Definitional unfolding of `extendIcc`. -/
theorem extendIcc_def {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (w : C(Icc (0 : ℝ) T, E)) :
    extendIcc hT w = fun t ↦ w (clampIcc hT t) := by
  unfold extendIcc; rfl

/-- Pointwise evaluation of `extendIcc`. -/
@[simp, grind =]
theorem extendIcc_apply {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (w : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    extendIcc hT w t = w (clampIcc hT t) := by
  unfold extendIcc; rfl

lemma continuous_extendIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (w : C(Icc (0 : ℝ) T, E)) : Continuous (extendIcc hT w) :=
  (map_continuous w).comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)

lemma norm_extendIcc_le {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (w : C(Icc (0 : ℝ) T, E)) (t : ℝ) : ‖extendIcc hT w t‖ ≤ ‖w‖ :=
  ContinuousMap.norm_coe_le_norm w (clampIcc hT t)

/-- Restricts a function continuous on `[0, T]` to `C(Icc 0 T, E)`. -/
def restrictIcc {E : Type*} [TopologicalSpace E] (T : ℝ)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t ↦ g t.1, hg.comp_continuous continuous_subtype_val fun t ↦ t.2⟩

/-- Definitional unfolding of `restrictIcc`. -/
theorem restrictIcc_def {E : Type*} [TopologicalSpace E] (T : ℝ)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    (restrictIcc T hg : Icc (0 : ℝ) T → E) = fun t ↦ g t.1 := by
  unfold restrictIcc; rfl

/-- Pointwise evaluation of `restrictIcc`. -/
@[simp, grind =]
theorem restrictIcc_apply {E : Type*} [TopologicalSpace E] (T : ℝ)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (t : Icc (0 : ℝ) T) :
    restrictIcc T hg t = g t.1 := by
  unfold restrictIcc; rfl

lemma continuousOn_glue_Icc {E : Type*} [TopologicalSpace E] {t₀ δ : ℝ}
    (ht₀ : 0 ≤ t₀) (hδ : 0 ≤ δ) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 t₀)) (hg : ContinuousOn g (Icc 0 δ)) (hg₀ : g 0 = f t₀) :
    ContinuousOn (fun t ↦ if t ≤ t₀ then f t else g (t - t₀)) (Icc 0 (t₀ + δ)) := by
  rw [← Icc_union_Icc_eq_Icc ht₀ (by linarith)]
  refine (hf.congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim).union_of_isClosed
    ((hg.comp (continuous_sub_right t₀).continuousOn
      (fun (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + δ)) ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩)).congr
      fun t ht ↦ ?_) isClosed_Icc isClosed_Icc
  dsimp only [Function.comp_def]; split_ifs with h
  · rw [le_antisymm h ht.1, sub_self, hg₀]
  · rfl

lemma continuous_compZeroAtInfty' {c p : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0) :
    Continuous (hf.compZeroAtInfty (X := HeisenbergGroupN n) hp hf₀) := by
  rw [Metric.continuous_iff]; intro v₀ ε hε
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  let M : ℝ := 2 * (c + 1) * (‖v₀‖ + 1) ^ (p - 1)
  have hM : 0 < M := by have := hf.1; dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hnv : ‖v‖ ≤ ‖v₀‖ + 1 := by
    have := norm_add_le v₀ (v - v₀); rw [add_sub_cancel] at this
    linarith [lt_of_lt_of_le hv (min_le_left _ _)]
  calc ‖hf.compZeroAtInfty hp hf₀ v - hf.compZeroAtInfty hp hf₀ v₀‖
      ≤ c * ‖v - v₀‖ * (‖v‖ ^ (p - 1) + ‖v₀‖ ^ (p - 1)) :=
        hf.norm_compZeroAtInfty_sub_le hp hf₀ v v₀
    _ ≤ (c + 1) * ‖v - v₀‖ * (2 * (‖v₀‖ + 1) ^ (p - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hf.1]) (norm_nonneg _))
          (by linarith [Real.rpow_le_rpow (norm_nonneg v) hnv hp1,
            Real.rpow_le_rpow (norm_nonneg v₀) (by linarith : ‖v₀‖ ≤ ‖v₀‖ + 1) hp1])
          (by positivity) (mul_nonneg (by linarith [hf.1]) (norm_nonneg _))
    _ = M * ‖v - v₀‖ := by dsimp [M]; ring
    _ < ε := (mul_lt_mul_of_pos_left (lt_of_lt_of_le hv (min_le_right _ _)) hM).trans_eq
        (mul_div_cancel₀ ε hM.ne')

lemma intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty (hn : 1 ≤ n)
    {T t : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T) {h : ℝ → C₀H n} (hh : ContinuousOn h (Icc 0 T)) :
    IntervalIntegrable (fun s : ℝ ↦ S₀ n hn (t - s) (h s)) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀]
  exact (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
    ((continuous_const.sub continuous_id).continuousOn.prodMk
      (hh.mono (Icc_subset_Icc_right htT)))

lemma intervalIntegral_sub_rpow_const_of_le {γ a b C : ℝ} (hγ : γ < 1) (hab : a ≤ b) :
    ∫ τ in a..b, (b - τ) ^ (-γ) * C = C * ((b - a) ^ (1 - γ) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rcases hab.eq_or_lt with rfl | _
  · simp [Real.zero_rpow h1γ.ne']
  · let L : ℝ := b - a
    have heq : ∫ τ in a..b, (b - τ) ^ (-γ) * C = ∫ r in (0 : ℝ)..L, (L - r) ^ (-γ) * C := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun r : ℝ ↦ (L - r) ^ (-γ) * C) a (a := a) (b := b)
      simp only [sub_self] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        dsimp [L]; rw [show b - a - (τ - a) = b - τ by ring]
    rw [heq, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-γ)) L,
      sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < -γ)),
      Real.zero_rpow (by linarith : -γ + 1 ≠ 0), sub_zero, show -γ + 1 = 1 - γ by ring]
    dsimp [L]; ring

lemma integrableOn_Ioc_sub_rpow_const {γ a b C : ℝ} (hγ : γ < 1) (hab : a ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ (b - τ) ^ (-γ) * C) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · let L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hlt
    have h0 : IntegrableOn (fun r : ℝ ↦ (L - r) ^ (-γ) * C) (Ioo 0 L) :=
      ((integrableOn_Ioo_sub_rpow_mul_rpow (a := γ) (b := 0) (t := L) hγ zero_lt_one hL).congr_fun
        (fun _ _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioo).mul_const C
    simpa [L, sub_sub_eq_add_sub, add_sub_cancel] using
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr h0).comp_sub_right a

lemma intervalIntegrable_volterra {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {γ T s : ℝ} (hγ : γ < 1) (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    {F : ℝ → G} (hF : ContinuousOn F (Icc 0 T)) :
    IntervalIntegrable (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • F τ) volume 0 s := by
  rcases hs₀.eq_or_lt with rfl | _
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀]
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    have hsc : ContinuousOn (fun τ : ℝ ↦ (s - τ) ^ (-γ)) (Ioo 0 s) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ hτ ↦
        Or.inl (sub_pos.mpr hτ.2).ne'
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀).mp
      (integrableOn_Ioc_sub_rpow_const (a := 0) (b := s) (C := max M₀ 0) hγ hs₀)).mono'
      ((hsc.smul (hF.mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_right hsT)))).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
    exact mul_le_mul_of_nonneg_left ((hM₀ τ ⟨hτ.1.le, hτ.2.le.trans hsT⟩).trans (le_max_left _ _))
      (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)

lemma continuousOn_volterraIntegral {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {γ T : ℝ} (hγ : γ < 1) (_hT : 0 ≤ T)
    {F : ℝ → G} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, ((s - τ) ^ (-γ)) • F τ) (Icc 0 T) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right _ _
  have hM_bdd : ∀ τ ∈ Icc 0 T, ‖F τ‖ ≤ M := fun τ hτ ↦ (hM₀ τ hτ).trans (le_max_left _ _)
  have hdiff_le : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      ‖(∫ τ in (0 : ℝ)..s₂, ((s₂ - τ) ^ (-γ)) • F τ) -
        (∫ τ in (0 : ℝ)..s₁, ((s₁ - τ) ^ (-γ)) • F τ)‖ ≤
        M * ((2 * |s₂ - s₁| ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂T; have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂
    have hint₂ := intervalIntegrable_volterra hγ hs₂ hs₂T hF
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint₂.mono_set (uIcc_sub_left hs₁ hs₁₂)) (hint₂.mono_set (uIcc_sub_right hs₁ hs₁₂)),
      add_sub_right_comm, ← intervalIntegral.integral_sub
        (hint₂.mono_set (uIcc_sub_left hs₁ hs₁₂))
        (intervalIntegrable_volterra hγ hs₁ (hs₁₂.trans hs₂T) hF)]
    have htail : ‖∫ τ in s₁..s₂, ((s₂ - τ) ^ (-γ)) • F τ‖ ≤
        M * ((s₂ - s₁) ^ (1 - γ) / (1 - γ)) :=
      (intervalIntegral.norm_integral_le_of_norm_le hs₁₂ (Eventually.of_forall fun τ hτ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
        exact mul_le_mul_of_nonneg_left (hM_bdd τ ⟨hs₁.trans hτ.1.le, hτ.2.trans hs₂T⟩)
          (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _))
        (integrableOn_Ioc_sub_rpow_const hγ hs₁₂)).trans_eq
        (intervalIntegral_sub_rpow_const_of_le hγ hs₁₂)
    have hhead : ‖∫ τ in (0 : ℝ)..s₁, (((s₂ - τ) ^ (-γ)) • F τ - ((s₁ - τ) ^ (-γ)) • F τ)‖ ≤
        M * (((s₂ - s₁) ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
      rcases hs₁.eq_or_lt with rfl | _
      · simp only [intervalIntegral.integral_same, norm_zero, sub_zero]
        exact mul_nonneg hM
          (div_nonneg (add_nonneg (Real.rpow_nonneg hs₂ _) (abs_nonneg _)) h1γ.le)
      · have hint_a :=
          (integrableOn_Ioc_sub_rpow_const (a := 0) (b := s₂) (C := M) hγ hs₂).mono_set
            (uIcc_sub_left hs₁ hs₁₂)
        have hint_b := integrableOn_Ioc_sub_rpow_const (a := 0) (b := s₁) (C := M) hγ hs₁
        have hb₁ := intervalIntegral_sub_rpow_const_of_le (a := 0) (b := s₁) (C := M) hγ hs₁
        rw [sub_zero] at hb₁
        have hb₂ : ∫ τ in (0 : ℝ)..s₁, (s₂ - τ) ^ (-γ) * M =
            M * ((s₂ ^ (1 - γ) - (s₂ - s₁) ^ (1 - γ)) / (1 - γ)) := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals hint_a
            ((integrableOn_Ioc_sub_rpow_const (a := 0) (b := s₂) (C := M) hγ hs₂).mono_set
              (uIcc_sub_right hs₁ hs₁₂))
          have hfe := intervalIntegral_sub_rpow_const_of_le (a := 0) (b := s₂) (C := M) hγ hs₂
          have hte := intervalIntegral_sub_rpow_const_of_le (a := s₁) (b := s₂) (C := M) hγ hs₁₂
          rw [sub_zero] at hfe; rw [sub_div]; linarith [hadj, hfe, hte]
        have hstep1 :
            ‖∫ τ in (0 : ℝ)..s₁, (((s₂ - τ) ^ (-γ)) • F τ - ((s₁ - τ) ^ (-γ)) • F τ)‖ ≤
              ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M :=
          intervalIntegral.norm_integral_le_of_norm_le hs₁
            (Eventually.of_forall fun τ hτ ↦ by
              rw [← sub_smul, norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hM_bdd τ ⟨hτ.1.le, hτ.2.trans (hs₁₂.trans hs₂T)⟩)
                (abs_nonneg _))
            (((hint_a.sub hint_b).abs).congr_ae (Eventually.of_forall fun τ ↦ by
              dsimp only; rw [← sub_mul, abs_mul, abs_of_nonneg hM]))
        have habs_le : ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M ≤
            M * (((s₂ - s₁) ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
          by_cases hγ₀ : 0 ≤ γ
          · have heq : ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M =
                ∫ τ in (0 : ℝ)..s₁, ((s₁ - τ) ^ (-γ) * M - (s₂ - τ) ^ (-γ) * M) := by
              rw [intervalIntegral.integral_of_le hs₁, intervalIntegral.integral_of_le hs₁,
                integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
              rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos
                (sub_pos.mpr hτ.2) (by linarith) (neg_nonpos.mpr hγ₀))), neg_sub, sub_mul]
            rw [heq, intervalIntegral.integral_sub hint_b hint_a, hb₁, hb₂, ← mul_sub, ← sub_div]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (by linarith [neg_le_abs (s₂ ^ (1 - γ) - s₁ ^ (1 - γ))]) h1γ.le) hM
          · have heq : ∫ τ in (0 : ℝ)..s₁, |(s₂ - τ) ^ (-γ) - (s₁ - τ) ^ (-γ)| * M =
                ∫ τ in (0 : ℝ)..s₁, ((s₂ - τ) ^ (-γ) * M - (s₁ - τ) ^ (-γ) * M) := by
              rw [intervalIntegral.integral_of_le hs₁, intervalIntegral.integral_of_le hs₁,
                integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
              rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow
                (sub_pos.mpr hτ.2).le (by linarith) (by linarith))), sub_mul]
            rw [heq, intervalIntegral.integral_sub hint_a hint_b, hb₂, hb₁, ← mul_sub, ← sub_div]
            have : 0 ≤ (s₂ - s₁) ^ (1 - γ) := Real.rpow_nonneg (sub_nonneg.mpr hs₁₂) _
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (by linarith [le_abs_self (s₂ ^ (1 - γ) - s₁ ^ (1 - γ))]) h1γ.le) hM
        exact hstep1.trans habs_le
    calc ‖(∫ τ in (0 : ℝ)..s₁, _) + (∫ τ in s₁..s₂, _)‖
        ≤ ‖∫ τ in (0 : ℝ)..s₁, _‖ + ‖∫ τ in s₁..s₂, _‖ := norm_add_le _ _
      _ ≤ M * (((s₂ - s₁) ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) +
            M * ((s₂ - s₁) ^ (1 - γ) / (1 - γ)) := add_le_add hhead htail
      _ = M * ((2 * |s₂ - s₁| ^ (1 - γ) + |s₂ ^ (1 - γ) - s₁ ^ (1 - γ)|) / (1 - γ)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs₁₂)]; ring
  rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
  let modFn : ℝ × ℝ → ℝ := fun p ↦
    M * ((2 * |p.2 - p.1| ^ (1 - γ) + |p.2 ^ (1 - γ) - p.1 ^ (1 - γ)|) / (1 - γ))
  have hmod_cont : ContinuousOn modFn (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.add
      (continuousOn_const.mul
        ((continuous_abs.comp (continuous_snd.sub continuous_fst)).continuousOn.rpow_const
          fun _ _ ↦ Or.inr h1γ.le))
      (continuous_abs.comp_continuousOn
        ((continuous_snd.continuousOn.rpow_const fun _ _ ↦ Or.inr h1γ.le).sub
          (continuous_fst.continuousOn.rpow_const fun _ _ ↦ Or.inr h1γ.le)))) _)
  obtain ⟨η, hη, hη_lt⟩ := Metric.continuousWithinAt_iff.mp (hmod_cont (s₀, s₀) ⟨hs₀, hs₀⟩) ε hε
  refine ⟨η, hη, fun s hs hd ↦ ?_⟩
  have hmod_lt := hη_lt (⟨hs₀, hs⟩ : (s₀, s) ∈ Icc 0 T ×ˢ Icc 0 T)
    (by simpa [Prod.dist_eq, dist_self] using hd)
  have hmod0 : modFn (s₀, s₀) = 0 := by dsimp [modFn]; simp [Real.zero_rpow h1γ.ne']
  rw [hmod0, Real.dist_eq, sub_zero] at hmod_lt; rw [dist_eq_norm]
  rcases le_total s₀ s with hs₀s | hss₀
  · refine (hdiff_le hs₀.1 hs₀s hs.2).trans_lt (lt_of_le_of_lt ?_ (lt_of_abs_lt hmod_lt))
    dsimp [modFn]; rw [abs_of_nonneg (sub_nonneg.mpr hs₀s),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs₀.1 hs₀s h1γ.le))]
  · rw [norm_sub_rev]
    refine (hdiff_le hs.1 hss₀ hs₀.2).trans_lt (lt_of_le_of_lt ?_ (lt_of_abs_lt hmod_lt))
    dsimp [modFn]; rw [abs_sub_comm s s₀, abs_sub_comm (s ^ (1 - γ)) _,
      abs_of_nonneg (sub_nonneg.mpr hss₀),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hss₀ h1γ.le))]

lemma continuousOn_shiftedVolterra {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {γ t₀ δ : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (hδ : 0 ≤ δ)
    {F : ℝ → G} (hF : ContinuousOn F (Icc 0 t₀)) :
    ContinuousOn (fun r : ℝ ↦ ∫ σ in (0 : ℝ)..t₀, ((t₀ + r - σ) ^ (-γ)) • F σ) (Icc 0 δ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rcases ht₀.eq_or_lt with rfl | _
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : G)) (Icc 0 δ)).congr
      fun r _ ↦ by simp
  · let Fcl : ℝ → G := fun s ↦ F (clampIcc ht₀ s)
    have hFcl : ContinuousOn Fcl univ :=
      hF.comp (continuous_const.max (continuous_id.min continuous_const)).continuousOn
        fun s _ ↦ (clampIcc ht₀ s).2
    refine (ContinuousOn.sub ((continuousOn_volterraIntegral hγ (add_nonneg ht₀ hδ)
      (hFcl.mono (subset_univ _))).comp (continuous_const.add continuous_id).continuousOn
      fun (r : ℝ) (hr : r ∈ Icc 0 δ) ↦ ⟨add_nonneg ht₀ hr.1, by dsimp; linarith [hr.2]⟩)
      (((continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr h1γ.le).div_const
        (1 - γ)).smul
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ F t₀) (Icc 0 δ)))).congr fun r hr ↦ ?_
    have hfull := intervalIntegrable_volterra hγ (add_nonneg ht₀ hr.1)
      le_rfl (hFcl.mono (subset_univ _))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hfull.mono_set (uIcc_sub_left ht₀ (by linarith [hr.1])))
      (hfull.mono_set (uIcc_sub_right ht₀ (by linarith [hr.1])))
    have hc1 : ∫ σ in (0 : ℝ)..t₀, ((t₀ + r - σ) ^ (-γ)) • F σ =
        ∫ s in (0 : ℝ)..t₀, ((t₀ + r - s) ^ (-γ)) • Fcl s :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ by
        rw [uIoc_of_le ht₀] at hσ; dsimp [Fcl]; rw [clampIcc_of_mem ⟨hσ.1.le, hσ.2⟩])
    have hc2 : ∫ s in t₀..(t₀ + r), ((t₀ + r - s) ^ (-γ)) • Fcl s =
        (r ^ (1 - γ) / (1 - γ)) • F t₀ := by
      have hcongr : ∫ s in t₀..(t₀ + r), ((t₀ + r - s) ^ (-γ)) • Fcl s =
          ∫ s in t₀..(t₀ + r), ((t₀ + r - s) ^ (-γ)) • F t₀ :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le (by linarith [hr.1])] at hs
          have hcl : clampIcc ht₀ s = ⟨t₀, ⟨ht₀, le_rfl⟩⟩ := by
            ext; dsimp [clampIcc]; rw [min_eq_right hs.1.le, max_eq_right ht₀]
          dsimp [Fcl]; rw [hcl])
      rw [hcongr, intervalIntegral.integral_smul_const]
      simpa using congrArg (· • F t₀)
        (intervalIntegral_sub_rpow_const_of_le (a := t₀) (b := t₀ + r) (C := 1)
          hγ (by linarith [hr.1]))
    dsimp only [Function.comp_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, id_eq]
    rw [hc1, ← hadj, hc2]; exact (add_sub_cancel_right _ _).symm

lemma norm_volterraPlusLinearDuhamel_sub_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (S : ℝ → G →L[ℝ] G) (hS_le : ∀ r x, ‖S r x‖ ≤ ‖x‖)
    {γ δ τ A B : ℝ} (hγ : γ < 1) (hτ₀ : 0 ≤ τ) (hτδ : τ ≤ δ)
    {F₁ F₂ G₁ G₂ : ℝ → G}
    (hF₁ : ContinuousOn F₁ (Icc 0 δ)) (hF₂ : ContinuousOn F₂ (Icc 0 δ))
    (hG₁ : ContinuousOn G₁ (Icc 0 δ)) (hG₂ : ContinuousOn G₂ (Icc 0 δ))
    (hint : ∀ {h : ℝ → G}, ContinuousOn h (Icc 0 δ) →
      IntervalIntegrable (fun s : ℝ ↦ S (τ - s) (h s)) volume 0 τ)
    (hF_sub : ∀ ρ ∈ Icc 0 τ, ‖F₁ ρ - F₂ ρ‖ ≤ A) (hG_sub : ∀ s ∈ Icc 0 τ, ‖G₁ s - G₂ s‖ ≤ B) :
    ‖((∫ s in (0 : ℝ)..τ, S (τ - s) (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) • F₁ ρ)) +
        (∫ s in (0 : ℝ)..τ, S (τ - s) (G₁ s))) -
      ((∫ s in (0 : ℝ)..τ, S (τ - s) (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) • F₂ ρ)) +
        (∫ s in (0 : ℝ)..τ, S (τ - s) (G₂ s)))‖ ≤
      (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * A + τ * B := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have hδ₀ : 0 ≤ δ := hτ₀.trans hτδ
  rw [add_sub_add_comm,
    ← intervalIntegral.integral_sub (hint (continuousOn_volterraIntegral hγ hδ₀ hF₁))
      (hint (continuousOn_volterraIntegral hγ hδ₀ hF₂)),
    ← intervalIntegral.integral_sub (hint hG₁) (hint hG₂)]
  have h1 : ‖∫ s in (0 : ℝ)..τ, (S (τ - s) (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) • F₁ ρ) -
      S (τ - s) (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) • F₂ ρ))‖ ≤
      (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * A := by
    calc _ ≤ ∫ s in (0 : ℝ)..τ, (A / (1 - γ)) * s ^ (1 - γ) :=
          intervalIntegral.norm_integral_le_of_norm_le hτ₀
            (Eventually.of_forall fun s hs ↦ by
              rw [← map_sub, ← intervalIntegral.integral_sub
                (intervalIntegrable_volterra hγ hs.1.le (hs.2.trans hτδ) hF₁)
                (intervalIntegrable_volterra hγ hs.1.le (hs.2.trans hτδ) hF₂)]
              refine (hS_le _ _).trans ?_
              calc ‖∫ ρ in (0 : ℝ)..s, _‖ ≤ ∫ ρ in (0 : ℝ)..s, (s - ρ) ^ (-γ) * A :=
                    intervalIntegral.norm_integral_le_of_norm_le hs.1.le
                      (Eventually.of_forall fun ρ hρ ↦ by
                        rw [← smul_sub, norm_smul,
                          Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hρ.2) _)]
                        exact mul_le_mul_of_nonneg_left (hF_sub ρ ⟨hρ.1.le, hρ.2.trans hs.2⟩)
                          (Real.rpow_nonneg (sub_nonneg.mpr hρ.2) _))
                      (integrableOn_Ioc_sub_rpow_const hγ hs.1.le)
                _ = (A / (1 - γ)) * s ^ (1 - γ) := by
                    rw [intervalIntegral_sub_rpow_const_of_le hγ hs.1.le, sub_zero]; ring)
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - γ)).const_mul _)
      _ = (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * A := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < 1 - γ)),
            Real.zero_rpow (by linarith : 1 - γ + 1 ≠ 0), sub_zero,
            show 1 - γ + 1 = 2 - γ by ring]
          simp only [div_eq_mul_inv, mul_inv]; ring
  have h2 : ‖∫ s in (0 : ℝ)..τ, (S (τ - s) (G₁ s) - S (τ - s) (G₂ s))‖ ≤ τ * B :=
    (intervalIntegral.norm_integral_le_of_norm_le hτ₀ (Eventually.of_forall fun s hs ↦ by
      rw [← map_sub]; exact (hS_le _ _).trans (hG_sub s ⟨hs.1.le, hs.2⟩))
      intervalIntegrable_const).trans_eq (by simp)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma norm_compZeroAtInfty_diff_le {c p M R : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0) (hR : 0 ≤ R)
    {u v : C₀H n} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (huv : ‖u - v‖ ≤ R) :
    ‖hf.compZeroAtInfty hp hf₀ u - hf.compZeroAtInfty hp hf₀ v‖ ≤ 2 * c * M ^ (p - 1) * R := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  calc _ ≤ c * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) :=
        hf.norm_compZeroAtInfty_sub_le hp hf₀ u v
    _ ≤ c * R * (M ^ (p - 1) + M ^ (p - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left huv hf.1)
          (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hu hp1)
            (Real.rpow_le_rpow (norm_nonneg _) hv hp1))
          (by positivity) (mul_nonneg hf.1 hR)
    _ = 2 * c * M ^ (p - 1) * R := by ring

lemma norm_heatDuhamel_split_le (hn : 1 ≤ n) {t₀ t₁ t B₀ B₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (htt₁ : t ≤ t₁) (_hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    {H : ℝ → C₀H n} (hH : IntervalIntegrable (fun s ↦ S₀ n hn (t - s) (H s)) volume 0 t)
    (hb₀ : ∀ s ∈ Ioc 0 t₀, ‖H s‖ ≤ B₀) (hb₁ : ∀ s ∈ Ioc t₀ t, ‖H s‖ ≤ B₁) :
    ‖∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (H s)‖ ≤ t₀ * B₀ + (t₁ - t₀) * B₁ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hH.mono_set (uIcc_sub_left ht₀ ht₀t)) (hH.mono_set (uIcc_sub_right ht₀ ht₀t))]
  have hp₀ : ‖∫ s in (0 : ℝ)..t₀, S₀ n hn (t - s) (H s)‖ ≤ t₀ * B₀ :=
    (intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall fun s hs ↦
      (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _).trans (hb₀ s hs))
      (intervalIntegrable_const (c := B₀))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
  have hp₁ : ‖∫ s in t₀..t, S₀ n hn (t - s) (H s)‖ ≤ (t₁ - t₀) * B₁ :=
    (intervalIntegral.norm_integral_le_of_norm_le ht₀t (Eventually.of_forall fun s hs ↦
      (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _).trans (hb₁ s hs))
      (intervalIntegrable_const (c := B₁))).trans
      (by rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right htt₁ t₀) hB₁)
  exact (norm_add_le _ _).trans (add_le_add hp₀ hp₁)

/-- Split-interval Lipschitz bound for `duhamelOperator` on `[0, t₀]` and `[t₀, t₁]`. -/
theorem norm_duhamelOperator_sub_split_le (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t₀ t₁ t M₀ M₁ R₀ R₁ : ℝ} (hγ : γ < 1)
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T)
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (u₀ : C₀H n) {u v : ℝ → C₀H n}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hub₀ : ∀ s ∈ Icc 0 t₀, ‖u s‖ ≤ M₀) (hvb₀ : ∀ s ∈ Icc 0 t₀, ‖v s‖ ≤ M₀)
    (hub₁ : ∀ s ∈ Icc t₀ t₁, ‖u s‖ ≤ M₁) (hvb₁ : ∀ s ∈ Icc t₀ t₁, ‖v s‖ ≤ M₁)
    (huv₀ : ∀ s ∈ Icc 0 t₀, ‖u s - v s‖ ≤ R₀) (huv₁ : ∀ s ∈ Icc t₀ t₁, ‖u s - v s‖ ≤ R₁) :
    ‖duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u t -
        duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v t‖ ≤
      (2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₀ ^ (p₁ - 1) +
        2 * c₂ * T * M₀ ^ (p₂ - 1)) * R₀ +
      (2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₁ ^ (p₁ - 1) +
        2 * c₂ * (t₁ - t₀) * M₁ ^ (p₂ - 1)) * R₁ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have h2γ : 0 < 2 - γ := by linarith
  have ht_nn : 0 ≤ t := ht₀.trans ht₀t; have htT : t ≤ T := htt₁.trans ht₁T
  have hM₀ : 0 ≤ M₀ := (norm_nonneg (u 0)).trans (hub₀ 0 ⟨le_rfl, ht₀⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (u t₀)).trans (hub₁ t₀ ⟨le_rfl, ht₀t.trans htt₁⟩)
  let S := S₀ n hn; let mem := memoryTerm (n := n) hf hp₁ hf₀ γ
  let loc := hg.compZeroAtInfty (X := HeisenbergGroupN n) hp₂ hg₀
  have hint_mem_u := intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht_nn htT
    (continuousOn_memoryTerm hf hp₁ hf₀ hγ hu)
  have hint_mem_v := intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht_nn htT
    (continuousOn_memoryTerm hf hp₁ hf₀ hγ hv)
  have hint_loc_u := intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht_nn htT
    ((continuous_compZeroAtInfty' hg hp₂ hg₀).comp_continuousOn hu)
  have hint_loc_v := intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht_nn htT
    ((continuous_compZeroAtInfty' hg hp₂ hg₀).comp_continuousOn hv)
  dsimp only [Function.comp_def] at hint_loc_u hint_loc_v
  rw [duhamelOperator_def, duhamelOperator_def,
    show ∀ a b c d e : C₀H n, (a + b + c) - (a + d + e) = (b - d) + (c - e) by intros; abel,
    ← intervalIntegral.integral_sub hint_mem_u hint_mem_v,
    ← intervalIntegral.integral_sub hint_loc_u hint_loc_v]
  let K₀ : ℝ := 2 * c₁ * M₀ ^ (p₁ - 1) * R₀; let K₁ : ℝ := 2 * c₁ * M₁ ^ (p₁ - 1) * R₁
  have hK₀ : 0 ≤ K₀ := by have := hf.1; dsimp [K₀]; positivity
  have hK₁ : 0 ≤ K₁ := by have := hf.1; dsimp [K₁]; positivity
  have hmem_s : ∀ s ∈ Ioc 0 t, ‖mem u s - mem v s‖ ≤
      (K₀ / (1 - γ)) * s ^ (1 - γ) +
        if t₀ < s then (K₁ / (1 - γ)) * (s - t₀) ^ (1 - γ) else 0 := by
    intro s hs
    have hpt : ∀ {M R : ℝ}, 0 ≤ R → ∀ {τ : ℝ}, τ ∈ Ioc 0 s → ‖u τ‖ ≤ M → ‖v τ‖ ≤ M →
        ‖u τ - v τ‖ ≤ R → ‖((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
          ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ)‖ ≤
          (s - τ) ^ (-γ) * (2 * c₁ * M ^ (p₁ - 1) * R) := fun {M R} hR {τ} hτ huτ hvτ huvτ ↦ by
      have hsm : ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) -
          ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (v τ) =
          ((s - τ) ^ (-γ)) • (hf.compZeroAtInfty hp₁ hf₀ (u τ) -
            hf.compZeroAtInfty hp₁ hf₀ (v τ)) := by ext η; simp [mul_sub]
      rw [hsm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
      exact mul_le_mul_of_nonneg_left (norm_compZeroAtInfty_diff_le hf hp₁ hf₀ hR huτ hvτ huvτ)
        (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
    by_cases hst₀ : t₀ < s
    · simp only [hst₀, ↓reduceIte]
      have hint_u := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs.1.le (hs.2.trans htT) hu
      have hint_v := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs.1.le (hs.2.trans htT) hv
      dsimp only [mem]; rw [memoryTerm_def, memoryTerm_def,
        ← intervalIntegral.integral_sub hint_u hint_v,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((hint_u.sub hint_v).mono_set (uIcc_sub_left ht₀ hst₀.le))
          ((hint_u.sub hint_v).mono_set (uIcc_sub_right ht₀ hst₀.le))]
      have hint_full := integrableOn_Ioc_sub_rpow_const (b := s) (C := K₀) hγ hs.1.le
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set (uIcc_sub_left ht₀ hst₀.le))
        (hint_full.mono_set (uIcc_sub_right ht₀ hst₀.le))
      have hfull_eq :=
        intervalIntegral_sub_rpow_const_of_le (a := 0) (b := s) (C := K₀) hγ hs.1.le
      rw [sub_zero] at hfull_eq
      have htail_nn : 0 ≤ ∫ τ in t₀..s, (s - τ) ^ (-γ) * K₀ :=
        intervalIntegral.integral_nonneg hst₀.le fun τ hτ ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _) hK₀
      have hp0 :=
        (intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall fun τ hτ ↦
          hpt hR₀ ⟨hτ.1, hτ.2.trans hst₀.le⟩ (hub₀ τ ⟨hτ.1.le, hτ.2⟩) (hvb₀ τ ⟨hτ.1.le, hτ.2⟩)
            (huv₀ τ ⟨hτ.1.le, hτ.2⟩)) (hint_full.mono_set (uIcc_sub_left ht₀ hst₀.le))).trans
        (by have := hadj.trans hfull_eq
            have hle0 : ∫ τ in (0 : ℝ)..t₀, (s - τ) ^ (-γ) * K₀ ≤
                K₀ * (s ^ (1 - γ) / (1 - γ)) := by linarith
            calc ∫ τ in (0 : ℝ)..t₀, (s - τ) ^ (-γ) * K₀ ≤ K₀ * (s ^ (1 - γ) / (1 - γ)) := hle0
              _ = (K₀ / (1 - γ)) * s ^ (1 - γ) := by ring)
      have hp1 := (intervalIntegral.norm_integral_le_of_norm_le hst₀.le
        (Eventually.of_forall fun τ hτ ↦
          hpt hR₁ ⟨ht₀.trans_lt hτ.1, hτ.2⟩ (hub₁ τ ⟨hτ.1.le, hτ.2.trans (hs.2.trans htt₁)⟩)
            (hvb₁ τ ⟨hτ.1.le, hτ.2.trans (hs.2.trans htt₁)⟩)
            (huv₁ τ ⟨hτ.1.le, hτ.2.trans (hs.2.trans htt₁)⟩))
        (integrableOn_Ioc_sub_rpow_const hγ hst₀.le)).trans_eq
        (intervalIntegral_sub_rpow_const_of_le hγ hst₀.le)
      exact (norm_add_le _ _).trans (add_le_add hp0 (hp1.trans_eq (by ring)))
    · simp only [hst₀, ↓reduceIte, add_zero]
      exact (norm_memoryTerm_sub_le hf hp₁ hf₀ hγ hs.1.le (not_lt.mp hst₀) hR₀
        (hu.mono (Icc_subset_Icc_right (ht₀t.trans htT)))
        (hv.mono (Icc_subset_Icc_right (ht₀t.trans htT)))
        hub₀ hvb₀ huv₀).trans_eq (by dsimp [K₀]; ring)
  have hint_s1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - γ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - γ)
  have hint_s2 : IntervalIntegrable (fun s : ℝ ↦ (s - t₀) ^ (1 - γ)) volume t₀ t := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t₀)
      (by linarith : -1 < 1 - γ)).comp_sub_right t₀
  have hint_rpow_shift : ∀ a b : ℝ, a ≤ b →
      ∫ s in a..b, (s - a) ^ (1 - γ) = (b - a) ^ (2 - γ) / (2 - γ) := fun a b hab ↦ by
    rw [intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦ r ^ (1 - γ)) a,
      sub_self, integral_rpow (Or.inl (by linarith : -1 < 1 - γ)),
      Real.zero_rpow (by linarith : 1 - γ + 1 ≠ 0), sub_zero, show 1 - γ + 1 = 2 - γ by ring]
  have hmem_head : ‖∫ s in (0 : ℝ)..t₀, (S (t - s) (mem u s) - S (t - s) (mem v s))‖ ≤
      (K₀ / (1 - γ)) * (∫ s in (0 : ℝ)..t₀, s ^ (1 - γ)) :=
    (intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall fun s hs ↦ by
      rw [← map_sub]; refine (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _).trans ?_
      simpa [ite_eq_right (not_lt.mpr hs.2)] using hmem_s s ⟨hs.1, hs.2.trans ht₀t⟩)
      ((hint_s1.mono_set (uIcc_sub_left ht₀ ht₀t)).const_mul _)).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  have hmem_tail : ‖∫ s in t₀..t, (S (t - s) (mem u s) - S (t - s) (mem v s))‖ ≤
      (K₀ / (1 - γ)) * (∫ s in t₀..t, s ^ (1 - γ)) +
        (K₁ / (1 - γ)) * ((t - t₀) ^ (2 - γ) / (2 - γ)) := by
    have hi_t0t := hint_s1.mono_set (uIcc_sub_right ht₀ ht₀t)
    exact (intervalIntegral.norm_integral_le_of_norm_le ht₀t (Eventually.of_forall fun s hs ↦ by
      rw [← map_sub]; refine (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _).trans ?_
      have hms := hmem_s s ⟨ht₀.trans_lt hs.1, hs.2⟩
      simp only [hs.1, ↓reduceIte] at hms; exact hms)
      ((hi_t0t.const_mul _).add (hint_s2.const_mul _))).trans_eq (by
      rw [intervalIntegral.integral_add (hi_t0t.const_mul _) (hint_s2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_rpow_shift t₀ t ht₀t])
  have hmem_tot : ‖∫ s in (0 : ℝ)..t, (S (t - s) (mem u s) - S (t - s) (mem v s))‖ ≤
      2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₀ ^ (p₁ - 1) * R₀ +
        2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₁ ^ (p₁ - 1) * R₁ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hint_mem_u.sub hint_mem_v).mono_set (uIcc_sub_left ht₀ ht₀t))
      ((hint_mem_u.sub hint_mem_v).mono_set (uIcc_sub_right ht₀ ht₀t))]
    have hadj_s := intervalIntegral.integral_add_adjacent_intervals
      (hint_s1.mono_set (uIcc_sub_left ht₀ ht₀t)) (hint_s1.mono_set (uIcc_sub_right ht₀ ht₀t))
    have htT_pow : t ^ (2 - γ) ≤ T ^ (2 - γ) := Real.rpow_le_rpow ht_nn htT h2γ.le
    have htt₁_pow : (t - t₀) ^ (2 - γ) ≤ (t₁ - t₀) ^ (2 - γ) :=
      Real.rpow_le_rpow (sub_nonneg.mpr ht₀t) (sub_le_sub_right htt₁ t₀) h2γ.le
    have hint_t : ∫ s in (0 : ℝ)..t, s ^ (1 - γ) = t ^ (2 - γ) / (2 - γ) := by
      simpa using hint_rpow_shift 0 t ht_nn
    have h1 : (K₀ / (1 - γ)) * (∫ s in (0 : ℝ)..t, s ^ (1 - γ)) ≤
        (K₀ / (1 - γ)) * (T ^ (2 - γ) / (2 - γ)) := by rw [hint_t]; gcongr
    have h2 : (K₁ / (1 - γ)) * ((t - t₀) ^ (2 - γ) / (2 - γ)) ≤
        (K₁ / (1 - γ)) * ((t₁ - t₀) ^ (2 - γ) / (2 - γ)) := by gcongr
    calc ‖(∫ s in (0 : ℝ)..t₀, _) + (∫ s in t₀..t, _)‖
        ≤ ‖∫ s in (0 : ℝ)..t₀, _‖ + ‖∫ s in t₀..t, _‖ := norm_add_le _ _
      _ ≤ (K₀ / (1 - γ)) * (T ^ (2 - γ) / (2 - γ)) +
            (K₁ / (1 - γ)) * ((t₁ - t₀) ^ (2 - γ) / (2 - γ)) := by
          have : (K₀ / (1 - γ)) * (∫ s in (0 : ℝ)..t₀, s ^ (1 - γ)) +
              (K₀ / (1 - γ)) * (∫ s in t₀..t, s ^ (1 - γ)) =
              (K₀ / (1 - γ)) * (∫ s in (0 : ℝ)..t, s ^ (1 - γ)) := by rw [← mul_add, hadj_s]
          linarith [hmem_head, hmem_tail]
      _ = 2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₀ ^ (p₁ - 1) * R₀ +
            2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₁ ^ (p₁ - 1) * R₁ := by
          dsimp [K₀, K₁]; field_simp [h1γ.ne', h2γ.ne']
  let L₀ : ℝ := 2 * c₂ * M₀ ^ (p₂ - 1) * R₀; let L₁ : ℝ := 2 * c₂ * M₁ ^ (p₂ - 1) * R₁
  have hL₀ : 0 ≤ L₀ := by have := hg.1; dsimp [L₀]; positivity
  have hL₁ : 0 ≤ L₁ := by have := hg.1; dsimp [L₁]; positivity
  have hloc_tot : ‖∫ s in (0 : ℝ)..t, (S (t - s) (loc (u s)) - S (t - s) (loc (v s)))‖ ≤
      2 * c₂ * T * M₀ ^ (p₂ - 1) * R₀ + 2 * c₂ * (t₁ - t₀) * M₁ ^ (p₂ - 1) * R₁ := by
    have h1 : ‖∫ s in (0 : ℝ)..t, (S (t - s) (loc (u s)) - S (t - s) (loc (v s)))‖ ≤
        t₀ * L₀ + (t₁ - t₀) * L₁ := by
      simpa only [S, loc, ← map_sub] using norm_heatDuhamel_split_le hn ht₀ ht₀t htt₁ hL₀ hL₁
        ((hint_loc_u.sub hint_loc_v).congr fun s _ ↦ (map_sub _ _ _).symm)
        (fun s hs ↦ norm_compZeroAtInfty_diff_le hg hp₂ hg₀ hR₀ (hub₀ s ⟨hs.1.le, hs.2⟩)
          (hvb₀ s ⟨hs.1.le, hs.2⟩) (huv₀ s ⟨hs.1.le, hs.2⟩))
        (fun s hs ↦ norm_compZeroAtInfty_diff_le hg hp₂ hg₀ hR₁
          (hub₁ s ⟨hs.1.le, hs.2.trans htt₁⟩)
          (hvb₁ s ⟨hs.1.le, hs.2.trans htt₁⟩) (huv₁ s ⟨hs.1.le, hs.2.trans htt₁⟩))
    have : t₀ * L₀ ≤ T * L₀ := mul_le_mul_of_nonneg_right (ht₀t.trans htT) hL₀
    exact (h1.trans (add_le_add this le_rfl)).trans_eq (by dsimp [L₀, L₁]; ring)
  calc ‖(∫ s in (0 : ℝ)..t, _) + (∫ s in (0 : ℝ)..t, _)‖
      ≤ ‖∫ s in (0 : ℝ)..t, _‖ + ‖∫ s in (0 : ℝ)..t, _‖ := norm_add_le _ _
    _ ≤ (2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₀ ^ (p₁ - 1) +
          2 * c₂ * T * M₀ ^ (p₂ - 1)) * R₀ +
        (2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₁ ^ (p₁ - 1) +
          2 * c₂ * (t₁ - t₀) * M₁ ^ (p₂ - 1)) * R₁ := by linarith [hmem_tot, hloc_tot]

end Helpers

/-! ### 2. Small-Time Local Existence, Nonnegativity, and Restart Continuation -/

section LocalExistenceAndContinuation

variable {n : ℕ}

/-- Historical contribution on `[0, t₀]` to the memory integral at restarted time `t₀ + r`. -/
noncomputable def historyMemoryTerm {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) (γ t₀ : ℝ)
    (u : ℝ → C₀H n) (r : ℝ) : C₀H n :=
  ∫ σ in (0 : ℝ)..t₀, ((t₀ + r - σ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u σ)

/-- Definitional unfolding of `historyMemoryTerm`. -/
theorem historyMemoryTerm_def {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0) (γ t₀ : ℝ)
    (u : ℝ → C₀H n) (r : ℝ) :
    historyMemoryTerm hf hp₁ hf₀ γ t₀ u r =
      ∫ σ in (0 : ℝ)..t₀, ((t₀ + r - σ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u σ) := by
  unfold historyMemoryTerm; rfl

lemma intervalIntegrable_historyMemory_integrand {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {γ t₀ r : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (hr : 0 ≤ r)
    {u : ℝ → C₀H n} (hu : ContinuousOn u (Icc 0 t₀)) :
    IntervalIntegrable
      (fun σ : ℝ ↦ ((t₀ + r - σ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u σ)) volume 0 t₀ := by
  rcases ht₀.eq_or_lt with rfl | _
  · exact IntervalIntegrable.refl
  · have hcl : ContinuousOn (fun s ↦ hf.compZeroAtInfty hp₁ hf₀ (u (clampIcc ht₀ s)))
        (Icc 0 (t₀ + r)) :=
      (continuous_compZeroAtInfty' hf hp₁ hf₀).comp_continuousOn
        (hu.comp (continuous_const.max (continuous_id.min continuous_const)).continuousOn
          fun s _ ↦ (clampIcc ht₀ s).2)
    exact ((intervalIntegrable_volterra hγ (by linarith : 0 ≤ t₀ + r) le_rfl hcl).mono_set
      (uIcc_sub_left ht₀ (by linarith))).congr fun σ hσ ↦ by
        rw [uIoc_of_le ht₀] at hσ; rw [clampIcc_of_mem ⟨hσ.1.le, hσ.2⟩]

lemma integral_shift_sub_rpow {γ t₀ r C : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (hr : 0 ≤ r) :
    ∫ σ in (0 : ℝ)..t₀, (t₀ + r - σ) ^ (-γ) * C =
      C * (((t₀ + r) ^ (1 - γ) - r ^ (1 - γ)) / (1 - γ)) := by
  have hf1 := integrableOn_Ioc_sub_rpow_const (a := 0) (b := t₀ + r) (C := C) hγ (by linarith)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf1.mono_set (uIcc_sub_left ht₀ (by linarith)))
    (hf1.mono_set (uIcc_sub_right ht₀ (by linarith)))
  have hfe :=
    intervalIntegral_sub_rpow_const_of_le (a := 0) (b := t₀ + r) (C := C) hγ (by linarith)
  have hte := intervalIntegral_sub_rpow_const_of_le (a := t₀) (b := t₀ + r) (C :=
    C) hγ (by linarith)
  rw [sub_zero] at hfe; rw [add_sub_cancel_left] at hte; rw [sub_div]; linarith [hadj, hfe, hte]

lemma norm_historyMemoryTerm_le {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {γ T_bd t₀ r R : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (ht₀_bd : t₀ ≤ T_bd)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hR : 0 ≤ R) {u : ℝ → C₀H n} (hub : ∀ σ ∈ Icc 0 t₀, ‖u σ‖ ≤ R) :
    ‖historyMemoryTerm hf hp₁ hf₀ γ t₀ u r‖ ≤ c₁ * ((T_bd + 1) ^ (1 - γ) / (1 - γ)) * R ^ p₁ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have hc₁ : 0 ≤ c₁ := hf.1
  rcases ht₀.eq_or_lt with rfl | _
  · rw [historyMemoryTerm_def]
    simp only [intervalIntegral.integral_same, norm_zero]; positivity
  · have hint_0 := (integrableOn_Ioc_sub_rpow_const (a := 0) (b := t₀ + r)
      (C := c₁ * R ^ p₁) hγ (by linarith)).mono_set (uIcc_sub_left ht₀ (by linarith))
    have hpow_le : (t₀ + r) ^ (1 - γ) ≤ (T_bd + 1) ^ (1 - γ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1γ.le
    calc ‖historyMemoryTerm hf hp₁ hf₀ γ t₀ u r‖
        ≤ ∫ σ in (0 : ℝ)..t₀, (t₀ + r - σ) ^ (-γ) * (c₁ * R ^ p₁) :=
          intervalIntegral.norm_integral_le_of_norm_le ht₀ (Eventually.of_forall fun σ hσ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hσ.2, hr₀]) _)]
            exact mul_le_mul_of_nonneg_left ((hf.norm_compZeroAtInfty_le hp₁ hf₀ (u σ)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
                (hub σ ⟨hσ.1.le, hσ.2⟩) (zero_lt_one.trans hp₁).le) hc₁))
              (Real.rpow_nonneg (by linarith [hσ.2, hr₀]) _)) hint_0
      _ = (c₁ * R ^ p₁) * (((t₀ + r) ^ (1 - γ) - r ^ (1 - γ)) / (1 - γ)) :=
          integral_shift_sub_rpow hγ ht₀ hr₀
      _ ≤ (c₁ * R ^ p₁) * ((t₀ + r) ^ (1 - γ) / (1 - γ)) := by
          gcongr; linarith [Real.rpow_nonneg hr₀ (1 - γ)]
      _ ≤ c₁ * ((T_bd + 1) ^ (1 - γ) / (1 - γ)) * R ^ p₁ := by
          have : (c₁ * R ^ p₁) * ((t₀ + r) ^ (1 - γ) / (1 - γ)) ≤
              (c₁ * R ^ p₁) * ((T_bd + 1) ^ (1 - γ) / (1 - γ)) := by gcongr
          linarith

lemma continuousOn_historyMemoryTerm {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {γ t₀ δ : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (hδ : 0 ≤ δ) {u : ℝ → C₀H n}
    (hu : ContinuousOn u (Icc 0 t₀)) :
    ContinuousOn (historyMemoryTerm hf hp₁ hf₀ γ t₀ u) (Icc 0 δ) :=
  continuousOn_shiftedVolterra hγ ht₀ hδ
    ((continuous_compZeroAtInfty' hf hp₁ hf₀).comp_continuousOn hu)

/-- Cocycle decomposition of `duhamelOperator` at time $t_0 + \tau$ ($\tau \ge 0$). -/
theorem duhamelOperator_add_eq (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ t₀ τ : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ)
    (u₀ : C₀H n) {u w uExt : ℝ → C₀H n}
    (hu_sol : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t₀ u)
    (hw_cont : ContinuousOn w (Icc 0 τ)) (huExt_cont : ContinuousOn uExt (Icc 0 (t₀ + τ)))
    (huExt_left : EqOn uExt u (Icc 0 t₀)) (huExt_right : ∀ r ∈ Icc 0 τ, uExt (t₀ + r) = w r) :
    duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ uExt (t₀ + τ) =
      S₀ n hn τ (u t₀) +
        (∫ r in (0 : ℝ)..τ, S₀ n hn (τ - r) (historyMemoryTerm hf hp₁ hf₀ γ t₀ u r)) +
        duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 w τ := by
  let S := S₀ n hn; let mem := memoryTerm (n := n) hf hp₁ hf₀ γ
  have hsplit_duhamel : ∀ (h : ℝ → C₀H n), ContinuousOn h (Icc 0 (t₀ + τ)) →
      (∫ s in (0 : ℝ)..(t₀ + τ), S (t₀ + τ - s) (h s)) =
        S τ (∫ s in (0 : ℝ)..t₀, S (t₀ - s) (h s)) + (∫ r in (0 : ℝ)..τ,
          S (τ - r) (h (t₀ + r))) := by
    intro h hh
    have hi := intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn (by linarith) le_rfl hh
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_sub_left ht₀ (by linarith))) (hi.mono_set (uIcc_sub_right ht₀
        (by linarith)))]
    congr 1
    · have hcongr : ∫ s in (0 : ℝ)..t₀, S (t₀ + τ - s) (h s) = ∫ s in (0 : ℝ)..t₀,
      S τ (S (t₀ - s) (h s)) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht₀] at hs; rw [show t₀ + τ - s = τ + (t₀ - s) by ring]
          dsimp only [S]
          rw [← heisenbergHeatSemigroupZeroAtInfty_add hn hτ (sub_nonneg.mpr hs.2)])
      rw [hcongr]; exact (S τ).intervalIntegral_comp_comm
        (intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht₀ (by linarith) hh)
    · have hshift := intervalIntegral.integral_comp_add_right
        (fun s : ℝ ↦ S (t₀ + τ - s) (h s)) t₀ (a := 0) (b := τ)
      rw [zero_add, add_comm τ t₀] at hshift; rw [← hshift]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ by
        rw [show t₀ + τ - (r + t₀) = τ - r by ring, show r + t₀ = t₀ + r by ring])
  have hmem_head_eq : (∫ s in (0 : ℝ)..t₀, S (t₀ - s) (mem uExt s)) =
      (∫ s in (0 : ℝ)..t₀, S (t₀ - s) (mem u s)) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht₀] at hs; congr 1; dsimp only [mem]; rw [memoryTerm_def, memoryTerm_def]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ by
        rw [uIoc_of_le hs.1.le] at hσ; rw [huExt_left ⟨hσ.1.le, hσ.2.trans hs.2⟩]))
  have hloc_head_eq : (∫ s in (0 : ℝ)..t₀, S (t₀ - s) (hg.compZeroAtInfty hp₂ hg₀ (uExt s))) =
      (∫ s in (0 : ℝ)..t₀, S (t₀ - s) (hg.compZeroAtInfty hp₂ hg₀ (u s))) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht₀] at hs; rw [huExt_left ⟨hs.1.le, hs.2⟩])
  have hmem_tail_eq : (∫ r in (0 : ℝ)..τ, S (τ - r) (mem uExt (t₀ + r))) =
      (∫ r in (0 : ℝ)..τ, S (τ - r) (historyMemoryTerm hf hp₁ hf₀ γ t₀ u r)) +
      (∫ r in (0 : ℝ)..τ, S (τ - r) (mem w r)) := by
    have hcongr : ∫ r in (0 : ℝ)..τ, S (τ - r) (mem uExt (t₀ + r)) =
        ∫ r in (0 : ℝ)..τ,
          (S (τ - r) (historyMemoryTerm hf hp₁ hf₀ γ t₀ u r) + S (τ - r) (mem w r)) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
        rw [uIoc_of_le hτ] at hr
        have hint_all := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ
          (by linarith [hr.1] : 0 ≤ t₀ + r) (le_rfl : t₀ + r ≤ t₀ + r)
          (huExt_cont.mono (Icc_subset_Icc_right (by linarith [hr.2] : t₀ + r ≤ t₀ + τ)))
        dsimp only [mem]; rw [memoryTerm_def, ← map_add]; congr 1
        conv_lhs =>
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_all.mono_set (uIcc_sub_left ht₀ (by linarith [hr.1])))
            (hint_all.mono_set (uIcc_sub_right ht₀ (by linarith [hr.1])))]
        congr 1
        · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ by
            rw [uIoc_of_le ht₀] at hσ; rw [huExt_left ⟨hσ.1.le, hσ.2⟩])
        · rw [memoryTerm_def]
          have hshift := intervalIntegral.integral_comp_add_right
            (fun σ : ℝ ↦ ((t₀ + r - σ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (uExt σ)) t₀
            (a := 0) (b := r)
          rw [zero_add, add_comm r t₀] at hshift; rw [← hshift]
          exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ hρ ↦ by
            rw [uIoc_of_le hr.1.le] at hρ
            rw [show t₀ + r - (ρ + t₀) = r - ρ by ring, show ρ + t₀ = t₀ + ρ by ring,
              huExt_right ρ ⟨hρ.1.le, hρ.2.trans hr.2⟩]))
    rw [hcongr, intervalIntegral.integral_add
      (intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn hτ le_rfl
        (continuousOn_historyMemoryTerm hf hp₁ hf₀ hγ ht₀ hτ hu_sol.1))
      (intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn hτ le_rfl
        (continuousOn_memoryTerm hf hp₁ hf₀ hγ hw_cont))]
  have hloc_tail_eq :
      (∫ r in (0 : ℝ)..τ, S (τ - r) (hg.compZeroAtInfty hp₂ hg₀ (uExt (t₀ + r)))) =
      (∫ r in (0 : ℝ)..τ, S (τ - r) (hg.compZeroAtInfty hp₂ hg₀ (w r))) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hτ] at hr; rw [huExt_right r ⟨hr.1.le, hr.2⟩])
  rw [duhamelOperator_def, hsplit_duhamel _ (continuousOn_memoryTerm hf hp₁ hf₀ hγ huExt_cont)]
  have hloc_split :=
    hsplit_duhamel _ ((continuous_compZeroAtInfty' hg hp₂ hg₀).comp_continuousOn huExt_cont)
  dsimp only [Function.comp_def] at hloc_split
  rw [hloc_split, hmem_head_eq, hloc_head_eq, hmem_tail_eq, hloc_tail_eq]
  change S (t₀ + τ) u₀ + _ + _ = S τ (u t₀) + _ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 w τ
  rw [hu_sol.2 t₀ ⟨ht₀, le_rfl⟩, duhamelOperator_def, duhamelOperator_def,
    show t₀ + τ = τ + t₀ by ring, show S = S₀ n hn by rfl,
    ← heisenbergHeatSemigroupZeroAtInfty_add hn hτ ht₀]
  simp only [map_add, map_zero, zero_add]; abel

lemma exists_contraction_step_c0 (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ R M δ : ℝ} (hγ : γ < 1) (_hR : 0 ≤ R) (hM : 0 < M) (hδ : 0 < δ)
    (hδ_step : δ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ M) (hRM : 2 * (R + 1) ≤ M)
    (nonnegMode : Bool) (hf_nn : nonnegMode = true → ∀ a, 0 ≤ a → 0 ≤ f a)
    (hg_nn : nonnegMode = true → ∀ a, 0 ≤ a → 0 ≤ g a)
    {forcing : ℝ → C₀H n} (hforcing_cont : ContinuousOn forcing (Icc 0 δ))
    (hforcing_le : ∀ τ ∈ Icc 0 δ, ‖forcing τ‖ ≤ R + 1)
    (hforcing_nn : nonnegMode = true → ∀ τ ∈ Icc 0 δ, ∀ η, 0 ≤ forcing τ η) :
    ∃ w : ℝ → C₀H n, ContinuousOn w (Icc 0 δ) ∧ (∀ τ ∈ Icc 0 δ, ‖w τ‖ ≤ M) ∧
      (nonnegMode = true → ∀ τ ∈ Icc 0 δ, ∀ η, 0 ≤ w τ η) ∧
      ∀ τ ∈ Icc 0 δ, w τ = forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 w τ := by
  obtain ⟨hgrow, hlip⟩ := smallStepOfBound_le_bounds hf.1 hg.1 hγ hM hδ.le hδ_step
  have : CompactSpace (Icc (0 : ℝ) δ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := C(Icc (0 : ℝ) δ, C₀H n)
  let s : Set E := {w : E | ‖w‖ ≤ M ∧
    (nonnegMode = true → ∀ (τ : Icc (0 : ℝ) δ) (η : HeisenbergGroupN n), 0 ≤ w τ η)}
  have hs_closed : IsClosed s := by
    by_cases hm : nonnegMode = true
    · rw [show s = {w : E | ‖w‖ ≤ M} ∩ ⋂ (τ : Icc (0 : ℝ) δ) (η : HeisenbergGroupN n),
      {w : E | 0 ≤ w τ η} by
        ext w; simp [s, hm]]
      refine IsClosed.inter (isClosed_le (continuous_norm (E := E)) continuous_const)
        (isClosed_iInter fun τ ↦ isClosed_iInter fun η ↦
          isClosed_le continuous_const ((zeroAtInftyEvalCLM n η).continuous.comp
            (continuous_eval_const τ)))
    · rw [show s = {w : E | ‖w‖ ≤ M} by ext w; simp [s, hm]]
      exact isClosed_le (continuous_norm (E := E)) continuous_const
  let Ψ : E → E := fun w ↦ restrictIcc δ
    (g := fun τ ↦ forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extendIcc hδ.le w) τ)
    (hforcing_cont.add (continuousOn_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ 0
      (continuous_extendIcc hδ.le w).continuousOn))
  have hmaps : MapsTo Ψ s s := by
    rintro w ⟨hw_norm, hw_nn⟩; refine ⟨?_, fun hm ⟨τ, hτ⟩ η ↦ ?_⟩
    · rw [ContinuousMap.norm_le _ hM.le]; rintro ⟨τ, hτ⟩
      have hdu := norm_duhamelOperator_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hτ.1 hτ.2 hM.le 0
        (fun r _ ↦ (norm_extendIcc_le hδ.le w r).trans hw_norm)
      rw [norm_zero, zero_add] at hdu
      change ‖forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extendIcc hδ.le w) τ‖ ≤ M
      calc _ ≤ ‖forcing τ‖ + ‖duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 _ τ‖ := norm_add_le _ _
        _ ≤ (R + 1) + M / 2 := add_le_add (hforcing_le τ hτ) (hdu.trans hgrow)
        _ ≤ M := by linarith
    · change 0 ≤
        (forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extendIcc hδ.le w) τ) η
      rw [add_apply]
      exact add_nonneg (hforcing_nn hm τ hτ η)
        (duhamelOperator_nonneg hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hτ.1 hτ.2 (fun _ ↦ le_rfl)
          (continuous_extendIcc hδ.le w).continuousOn
          (fun r _ ξ ↦ hw_nn hm (clampIcc hδ.le r) ξ) (hf_nn hm) (hg_nn hm) η)
  let K : ℝ≥0 := ⟨(1 / 2 : ℝ), by norm_num⟩
  have hcontract : ContractingWith K hmaps.restrict := by
    refine ⟨by change ((1 / 2 : ℝ) : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    change dist (Ψ w₁.1) (Ψ w₂.1) ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1
    rw [dist_eq_norm (Ψ w₁.1) (Ψ w₂.1), dist_eq_norm w₁.1 w₂.1]
    refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg (w₁.1 - w₂.1)))).mpr
      fun ⟨τ, hτ⟩ ↦ ?_
    rw [ContinuousMap.sub_apply]
    change ‖(forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extendIcc hδ.le w₁.1) τ) -
        (forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extendIcc hδ.le w₂.1) τ)‖ ≤
      (1 / 2 : ℝ) * ‖w₁.1 - w₂.1‖
    rw [show ∀ a b c : C₀H n, (a + b) - (a + c) = b - c by intros; abel]
    exact (norm_duhamelOperator_sub_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hτ.1 hτ.2 hM.le
      (norm_nonneg _) 0 (continuous_extendIcc hδ.le w₁.1).continuousOn
      (continuous_extendIcc hδ.le w₂.1).continuousOn
      (fun r _ ↦ (norm_extendIcc_le hδ.le w₁.1 r).trans w₁.property.1)
      (fun r _ ↦ (norm_extendIcc_le hδ.le w₂.1 r).trans w₂.property.1)
      (fun r _ ↦ ContinuousMap.norm_coe_le_norm (w₁.1 - w₂.1) (clampIcc hδ.le r))).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
  have h0_in_s : (0 : E) ∈ s :=
    ⟨(ContinuousMap.norm_le (0 : E) hM.le).mpr fun _ ↦ by simp [hM.le], fun _ _ _ ↦ le_rfl⟩
  obtain ⟨w, hw_mem, hw_fix, -, -⟩ := hcontract.exists_fixedPoint' hs_closed.isComplete hmaps
    h0_in_s (edist_ne_top _ _)
  refine ⟨extendIcc hδ.le w, (continuous_extendIcc hδ.le w).continuousOn,
    fun τ _ ↦ (norm_extendIcc_le hδ.le w τ).trans hw_mem.1,
    fun hm τ _ η ↦ hw_mem.2 hm (clampIcc hδ.le τ) η, fun τ hτ ↦ ?_⟩
  have hpt := congrArg (fun z : E ↦ z ⟨τ, hτ⟩) hw_fix
  dsimp only [Ψ] at hpt; rw [restrictIcc_apply] at hpt
  calc extendIcc hδ.le w τ = w ⟨τ, hτ⟩ := by simp [clampIcc_of_mem hτ]
    _ = forcing τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extendIcc hδ.le w) τ := hpt.symm

theorem exists_extension_aux (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ R T_bd : ℝ} (hγ : γ < 1) (hR : 0 ≤ R) (hT_bd : 0 ≤ T_bd) (nonnegMode : Bool)
    (hf_nn : nonnegMode = true → ∀ a, 0 ≤ a → 0 ≤ f a)
    (hg_nn : nonnegMode = true → ∀ a, 0 ≤ a → 0 ≤ g a) :
    ∃ δ > 0, ∀ {t₀ : ℝ}, 0 ≤ t₀ → t₀ ≤ T_bd →
      ∀ {u₀ : C₀H n} {u : ℝ → C₀H n},
        IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t₀ u →
        (∀ t ∈ Icc 0 t₀, ‖u t‖ ≤ R) → (nonnegMode = true → ∀ t ∈ Icc 0 t₀, ∀ η, 0 ≤ u t η) →
        ∃ uExt : ℝ → C₀H n, EqOn uExt u (Icc 0 t₀) ∧
          IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ (t₀ + δ) uExt ∧
          (nonnegMode = true → ∀ t ∈ Icc 0 (t₀ + δ), ∀ η, 0 ≤ uExt t η) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  let M : ℝ := 2 * (R + 1) + 1; have hM : 0 < M := by dsimp [M]; linarith
  let C_hist : ℝ := c₁ * ((T_bd + 1) ^ (1 - γ) / (1 - γ)) * R ^ p₁ + 1
  have hChist : 0 < C_hist := by have := hf.1; dsimp [C_hist]; positivity
  let δ : ℝ := min (smallStepOfBound c₁ p₁ c₂ p₂ γ M) (1 / C_hist)
  have hδ : 0 < δ := lt_min (smallStepOfBound_pos hf.1 hg.1 hγ hM) (by positivity)
  have hδ_le_step : δ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ M := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := hδ_le_step.trans (smallStepOfBound_le_one _ _ _ _ _ _)
  have hδ_hist : δ * C_hist ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hChist.le).trans_eq
      (one_div_mul_cancel hChist.ne')
  refine ⟨δ, hδ, fun {t₀} ht₀ ht₀_bd {u₀ u} hu_sol hub hu_nn ↦ ?_⟩
  let forcing : ℝ → C₀H n := fun τ ↦
    S₀ n hn τ (u t₀) + ∫ r in (0 : ℝ)..τ, S₀ n hn (τ - r) (historyMemoryTerm hf hp₁ hf₀ γ t₀ u r)
  have hforcing_le : ∀ τ ∈ Icc 0 δ, ‖forcing τ‖ ≤ R + 1 := fun τ hτ ↦ by
    have h1 := (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn τ (u t₀)).trans (hub t₀ ⟨ht₀,
      le_rfl⟩)
    have h2 : ‖∫ r in (0 : ℝ)..τ, S₀ n hn (τ - r) (historyMemoryTerm hf hp₁ hf₀ γ t₀ u r)‖ ≤ 1 :=
      (intervalIntegral.norm_integral_le_of_norm_le hτ.1 (Eventually.of_forall fun r hr ↦
        (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (τ - r) _).trans
          ((norm_historyMemoryTerm_le hf hp₁ hf₀ hγ ht₀ ht₀_bd hr.1.le
            ((hr.2.trans hτ.2).trans hδ_le_one) hR hub).trans
            (by change c₁ * ((T_bd + 1) ^ (1 - γ) / (1 - γ)) * R ^ p₁ ≤ C_hist
                dsimp [C_hist]; linarith)))
        intervalIntegrable_const).trans
        (by simpa using (mul_le_mul_of_nonneg_right hτ.2 hChist.le).trans hδ_hist)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hforcing_nn : nonnegMode = true → ∀ τ ∈ Icc 0 δ, ∀ η, 0 ≤ forcing τ η := fun hm τ hτ η ↦ by
    dsimp only [forcing]; rw [add_apply, zeroAtInfty_intervalIntegral_apply
      (intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn hτ.1 hτ.2
        (continuousOn_historyMemoryTerm hf hp₁ hf₀ hγ ht₀ hδ.le hu_sol.1))]
    refine add_nonneg
      (heisenbergHeatSemigroupZeroAtInfty_nonneg hn τ (hu_nn hm t₀ ⟨ht₀, le_rfl⟩) η)
      (intervalIntegral.integral_nonneg hτ.1 fun r hr ↦
        heisenbergHeatSemigroupZeroAtInfty_nonneg hn (τ - r) (fun ξ ↦ ?_) η)
    rw [historyMemoryTerm_def, zeroAtInfty_intervalIntegral_apply
      (intervalIntegrable_historyMemory_integrand hf hp₁ hf₀ hγ ht₀ hr.1 hu_sol.1)]
    exact intervalIntegral.integral_nonneg ht₀ fun σ hσ ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hσ.2, hr.1]) _)
        (hf_nn hm _ (hu_nn hm σ hσ ξ))
  obtain ⟨wExt, hwExt_cont, -, hwExt_nn, hwExt_fix⟩ := exists_contraction_step_c0 hn
    hf hp₁ hf₀ hg hp₂ hg₀ hγ hR hM hδ hδ_le_step (by dsimp [M]; linarith)
    nonnegMode hf_nn hg_nn ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn
      (u t₀)).continuousOn.add
      (continuousOn_heatDuhamel hn
        (continuousOn_historyMemoryTerm hf hp₁ hf₀ hγ ht₀ hδ.le hu_sol.1)))
    hforcing_le hforcing_nn
  let uExt : ℝ → C₀H n := fun t ↦ if t ≤ t₀ then u t else wExt (t - t₀)
  have huExt_left : EqOn uExt u (Icc 0 t₀) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have huExt_right : ∀ r ∈ Icc 0 δ, uExt (t₀ + r) = wExt r := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | _
    · simp only [add_zero, uExt, le_rfl, ↓reduceIte]
      have h0 := hwExt_fix 0 ⟨le_rfl, hδ.le⟩
      simp only [duhamelOperator_def, intervalIntegral.integral_same, map_zero, add_zero] at h0
      exact (h0.trans (by simp)).symm
    · dsimp [uExt]; rw [ite_eq_right (by linarith), add_sub_cancel_left]
  have hwExt0 : wExt 0 = u t₀ := (huExt_right 0 ⟨le_rfl, hδ.le⟩).symm.trans (by simp [uExt])
  have huExt_cont : ContinuousOn uExt (Icc 0 (t₀ + δ)) :=
    continuousOn_glue_Icc ht₀ hδ.le hu_sol.1 hwExt_cont hwExt0
  refine ⟨uExt, huExt_left, ⟨huExt_cont, fun t ht ↦ ?_⟩, fun hm t ht η ↦ ?_⟩
  · rcases le_total t t₀ with htt₀ | ht₀t
    · rw [huExt_left ⟨ht.1, htt₀⟩, hu_sol.2 t ⟨ht.1, htt₀⟩, duhamelOperator_def,
      duhamelOperator_def]
      congr 1
      · congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le ht.1] at hs; congr 1; rw [memoryTerm_def, memoryTerm_def]
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ by
          rw [uIoc_of_le hs.1.le] at hσ; rw [huExt_left ⟨hσ.1.le, (hσ.2.trans hs.2).trans htt₀⟩])
      · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; rw [huExt_left ⟨hs.1.le, hs.2.trans htt₀⟩])
    · let r : ℝ := t - t₀; have hr : r ∈ Icc 0 δ := ⟨sub_nonneg.mpr ht₀t, by linarith [ht.2]⟩
      rw [show t = t₀ + r by dsimp [r]; ring, huExt_right r hr, hwExt_fix r hr]
      exact (duhamelOperator_add_eq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ hr.1 u₀ hu_sol
        (hwExt_cont.mono (Icc_subset_Icc_right hr.2))
        (huExt_cont.mono (Icc_subset_Icc_right (by linarith [hr.2])))
        huExt_left (fun ρ hρ ↦ huExt_right ρ ⟨hρ.1, hρ.2.trans hr.2⟩)).symm
  · rcases le_total t t₀ with htt₀ | ht₀t
    · rw [huExt_left ⟨ht.1, htt₀⟩]; exact hu_nn hm t ⟨ht.1, htt₀⟩ η
    · let r : ℝ := t - t₀; have hr : r ∈ Icc 0 δ := ⟨sub_nonneg.mpr ht₀t, by linarith [ht.2]⟩
      rw [show t = t₀ + r by dsimp [r]; ring, huExt_right r hr]; exact hwExt_nn hm r hr η

/-- **Theorem 1.2 (Small-time local existence and uniqueness)**: for every
$u_0 \in C_0(\mathbf{H}_n, \mathbb{R})$ and power-Lipschitz nonlinearities $f, g$ with
$f(0) = g(0) = 0$, there exists $T_0 > 0$ and a unique generalized mild solution on $[0, T_0]$
(`FK22072025.tex`, lines 190–192 and Remark 1.1(c)). -/
theorem existsUnique_isGeneralMildSolutionOn_small_time (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    ∃ T₀ > 0, ∃ u : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T₀ u ∧
        ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
          IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T₀ v → EqOn v u (Icc 0 T₀) := by
  obtain ⟨T₀, hT₀, hex⟩ := exists_extension_aux hn hf hp₁ hf₀ hg hp₂ hg₀ hγ (norm_nonneg u₀)
    le_rfl false (by simp) (by simp)
  have hsol0 : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ 0 (fun _ ↦ u₀) :=
    ⟨continuousOn_const, fun t ht ↦ by
      have ht0 : t = 0 := by linarith [ht.1, ht.2]
      subst ht0; simp [duhamelOperator_def]⟩
  obtain ⟨u, -, hu, -⟩ := hex le_rfl le_rfl hsol0 (fun _ _ ↦ le_rfl) (by simp)
  rw [zero_add] at hu
  exact ⟨T₀, hT₀, u, hu, fun v hv ↦
    eq_on_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT₀ u₀ hv hu⟩

/-- **Theorem 1.2 (Restart continuation)**: for any $R \ge 0$ and
$T_{\mathrm{bd}} \ge 0$, there exists $\delta > 0$ depending only on
$(c_1, p_1, c_2, p_2, \gamma, R, T_{\mathrm{bd}})$ such that any generalized mild solution $u$ on
$[0, t_0]$ ($0 \le t_0 \le T_{\mathrm{bd}}$) satisfying $\|u(t)\|_{C_0} \le R$ on $[0, t_0]$
extends to a generalized mild solution on $[0, t_0 + \delta]$ (`FK22072025.tex`,
lines 191–197). -/
theorem exists_extension_isGeneralMildSolutionOn (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ R T_bd : ℝ} (hγ : γ < 1) (hR : 0 ≤ R) (hT_bd : 0 ≤ T_bd) :
    ∃ δ > 0, ∀ {t₀ : ℝ}, 0 ≤ t₀ → t₀ ≤ T_bd →
      ∀ {u₀ : C₀(HeisenbergGroupN n, ℝ)} {u : ℝ → C₀(HeisenbergGroupN n, ℝ)},
        IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t₀ u →
        (∀ t ∈ Icc 0 t₀, ‖u t‖ ≤ R) →
        ∃ uExt : ℝ → C₀(HeisenbergGroupN n, ℝ),
          EqOn uExt u (Icc 0 t₀) ∧
          IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ (t₀ + δ) uExt := by
  obtain ⟨δ, hδ, hex⟩ := exists_extension_aux hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hR hT_bd false
    (by simp) (by simp)
  exact ⟨δ, hδ, fun {t₀} ht₀ ht₀_bd {u₀ u} hu hub ↦
    let ⟨uExt, hleft, hsol, _⟩ := hex ht₀ ht₀_bd hu hub (by simp); ⟨uExt, hleft, hsol⟩⟩

/-- Nonnegativity preservation on $[0, T]$ for any generalized mild solution with $u_0 \ge 0$ and
$f, g \ge 0$ on $[0, \infty)$. -/
theorem nonneg_of_isGeneralMildSolutionOn (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η := by
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨δ, hδ, hex⟩ := exists_extension_aux hn hf hp₁ hf₀ hg hp₂ hg₀ hγ (le_max_right Mu₀ 0)
    hT.le true (fun _ ↦ hf_nn) (fun _ ↦ hg_nn)
  refine step_induction_Icc (P := fun b ↦ ∀ s ∈ Icc 0 b, ∀ η, 0 ≤ u s η) hT hδ
    (fun s hs η ↦ by
      have hs0 : s = 0 := by linarith [hs.1, hs.2]
      subst hs0; have h0 : u 0 = u₀ := by simpa [duhamelOperator_def] using hu.2 0 ⟨le_rfl, hT.le⟩
      rw [h0]; exact hu₀_nn η)
    (fun t₀ ht₀ ht₀T hnn₀ ↦ ?_)
  let t₁ : ℝ := min (t₀ + δ) T
  have ht₀₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀T; have ht₁T : t₁ ≤ T := min_le_right _ _
  obtain ⟨uExt, -, hsol_ext, hnn_ext⟩ := hex ht₀ ht₀T
    ⟨hu.1.mono (Icc_subset_Icc_right ht₀T), fun r hr ↦ hu.2 r ⟨hr.1, hr.2.trans ht₀T⟩⟩
    (fun r hr ↦ (hMu₀ r ⟨hr.1, hr.2.trans ht₀T⟩).trans (le_max_left _ _)) (fun _ ↦ hnn₀)
  rcases (ht₀.trans ht₀₁).eq_or_lt with ht₁0 | ht₁_pos
  · intro s hs η; have hs0 : s = 0 := by linarith [hs.1, hs.2]
    subst hs0; exact hnn₀ 0 ⟨le_rfl, ht₀⟩ η
  · have heq := eq_on_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₁_pos u₀
      ⟨hu.1.mono (Icc_subset_Icc_right ht₁T), fun r hr ↦ hu.2 r ⟨hr.1, hr.2.trans ht₁T⟩⟩
      ⟨hsol_ext.1.mono (Icc_subset_Icc_right (min_le_left _ _)),
        fun r hr ↦ hsol_ext.2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩⟩
    exact fun s hs η ↦ (heq hs).symm ▸ hnn_ext rfl s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ η

end LocalExistenceAndContinuation


end Papers.arxiv_2507_16411
