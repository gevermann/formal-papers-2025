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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2501_01801.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Approximate Fixed-Point Iteration (`thm:ccly2019`) and Streaming John Ellipsoids

This module formalizes the Cohen–Cousins–Lee–Yang fixed-point iteration analysis
(`thm:ccly2019`, `main.tex:589-596`) and the multi-pass lazy-update streaming algorithm
(`alg:john-ellipsoid-streaming` and `thm:streaming-john-ellipsoid`, `main.tex:409-440`):

- Variational geometric-mean bound `quadForm_inv_avg_le_geomMean`: for positive definite
  `Q_0, …, Q_{T-1}`, `aᵀ Q̄⁻¹ a ≤ (∏_t aᵀ Q_t⁻¹ a)^(1/T)`.
- Counterexample `ccly2019_last_iterate_unnormalized_counterexample` to the literal unnormalized
  final iterate `Aᵀ W^(T) A` of `main.tex:595`, together with the sharp repaired theorem
  `ccly2019_approx_fixed_point` for the normalized averaged quadratic
  `((1 + η)⁻¹ / T) ∑_{t < T} Aᵀ W^(t) A`.
- Sherman–Morrison rank-1 positive-definite inverse update (`sherman_morrison_rank1_update`)
  bridging directly to `PaperLib.LinearAlgebra.Matrix.Woodbury`.
- Counterexample `streaming_unscaled_init_counterexample` to the literal unscaled initialization
  `Q^(0) = ∑ a_i a_iᵀ` in `alg:john-ellipsoid-streaming` (`main.tex:428-437`), together with a
  genuine multi-pass row-streaming state machine (`StreamingState`, `streamingRowStep`,
  `streamingRun`, `streamingOutput`) and `streaming_john_ellipsoid`
  (`thm:streaming-john-ellipsoid`).

## Main definitions

- `Papers.arxiv_2501_01801.StreamingState`: streaming state holding at most `T` inverse
  quadratics, the current quadratic accumulator, and the row count (`O(d^2 T)` words).
- `Papers.arxiv_2501_01801.streamingRowStep`: per-row streaming transition (`O(d^2 T)` ops).
- `Papers.arxiv_2501_01801.streamingRun`: full `T + 1`-pass streaming execution over row stream.
- `Papers.arxiv_2501_01801.streamingOutput`: averaged approximate John ellipsoid quadratic.

## Main results

- `Papers.arxiv_2501_01801.quadForm_inv_avg_le_geomMean`: matrix-inverse AM–GM inequality.
- `Papers.arxiv_2501_01801.ccly2019_last_iterate_unnormalized_counterexample`: refutation of
  unnormalized last-iterate `main.tex:595`.
- `Papers.arxiv_2501_01801.ccly2019_approx_fixed_point`: repaired `thm:ccly2019`.
- `Papers.arxiv_2501_01801.sherman_morrison_rank1_update`: rank-1 PSD inverse update.
- `Papers.arxiv_2501_01801.streaming_unscaled_init_counterexample`: refutation of unscaled
  `Q^(0)` in `alg:john-ellipsoid-streaming`.
- `Papers.arxiv_2501_01801.streaming_john_ellipsoid`: `thm:streaming-john-ellipsoid`
  (`main.tex:409-412`).
-/

public section

open scoped BigOperators
open Matrix

namespace Papers.arxiv_2501_01801

/-! ### Positive-Definite Cauchy–Schwarz and Inverse-Average Geometric Mean Bound -/

/-- Positive-definite Cauchy–Schwarz inequality:
`(uᵀ M v)^2 ≤ (uᵀ M u) * (vᵀ M v)` for any real positive definite `M`. -/
theorem quadForm_posDef_cauchy_schwarz {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (u v : Fin d → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hb : 0 < v ⬝ᵥ (M *ᵥ v) := by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv
    have hsymm : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
      have hMT : Mᵀ = M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hM.isHermitian
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
    set s : ℝ := (u ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (M *ᵥ v))
    have hnn : 0 ≤ (u - s • v) ⬝ᵥ (M *ᵥ (u - s • v)) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (u - s • v)
    have hexp : (u - s • v) ⬝ᵥ (M *ᵥ (u - s • v)) =
        u ⬝ᵥ (M *ᵥ u) - 2 * s * (u ⬝ᵥ (M *ᵥ v)) + s ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm]
      ring
    rw [hexp] at hnn
    have hmul := mul_nonneg hnn hb.le
    have hsimp : (u ⬝ᵥ (M *ᵥ u) - 2 * s * (u ⬝ᵥ (M *ᵥ v)) + s ^ 2 * (v ⬝ᵥ (M *ᵥ v))) *
        (v ⬝ᵥ (M *ᵥ v)) =
        (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) - (u ⬝ᵥ (M *ᵥ v)) ^ 2 := by
      dsimp only [s]; field_simp [hb.ne']; ring
    linarith [hmul, hsimp]

/-- The unweighted average of `T ≥ 1` positive definite real matrices is positive definite. -/
theorem posDef_avg {d T : ℕ} (hT : 1 ≤ T) {Q : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ t, (Q t).PosDef) :
    (((1 / (T : ℝ)) • ∑ t : Fin T, Q t)).PosDef := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsum : (∑ t : Fin T, Q t).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun t _ ↦ (hQ t).isHermitian
    · simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
      have hne : (Finset.univ : Finset (Fin T)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact Finset.sum_pos
        (fun t _ ↦ by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp (hQ t)).2 hx) hne
  exact hsum.smul (div_pos one_pos hTpos)

/-- Matrix-inverse AM–GM inequality: for `T ≥ 1` positive definite matrices `Q_0, …, Q_{T-1}` and
average `Q̄ = (1 / T) ∑_t Q_t`, every vector `a` satisfies
`aᵀ Q̄⁻¹ a ≤ (∏_t aᵀ Q_t⁻¹ a) ^ (1 / T)`. -/
theorem quadForm_inv_avg_le_geomMean {d T : ℕ} (hT : 1 ≤ T)
    {Q : Fin T → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ t, (Q t).PosDef) (a : Fin d → ℝ) :
    let Qavg := (1 / (T : ℝ)) • ∑ t : Fin T, Q t
    a ⬝ᵥ (Qavg⁻¹ *ᵥ a) ≤ (∏ t : Fin T, a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) := by
  intro Qavg
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hQavg : Qavg.PosDef := posDef_avg hT hQ
  by_cases ha : a = 0
  · subst ha
    simp only [Matrix.mulVec_zero, dotProduct_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    positivity
  · set qbar : ℝ := a ⬝ᵥ (Qavg⁻¹ *ᵥ a)
    have hqbar_pos : 0 < qbar := by
      simpa [qbar] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQavg.inv).2 ha
    have hqt_pos : ∀ t : Fin T, 0 < a ⬝ᵥ ((Q t)⁻¹ *ᵥ a) := fun t ↦ by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp (hQ t).inv).2 ha
    set u : Fin d → ℝ := Qavg⁻¹ *ᵥ a
    have hQavg_u : Qavg *ᵥ u = a := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQavg.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    have hu_Qavg_u : u ⬝ᵥ (Qavg *ᵥ u) = qbar := by
      rw [hQavg_u, dotProduct_comm]
    -- For each `t`, Cauchy–Schwarz for `Q t` gives `qbar / (aᵀ Q_t⁻¹ a) ≤ (uᵀ Q_t u) / qbar`.
    have hstep : ∀ t : Fin T,
        qbar / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ≤ (u ⬝ᵥ (Q t *ᵥ u)) / qbar := by
      intro t
      set v : Fin d → ℝ := (Q t)⁻¹ *ᵥ a
      have hQv : Q t *ᵥ v = a := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hQ t).det_pos.ne'.isUnit,
          Matrix.one_mulVec]
      have hcs := quadForm_posDef_cauchy_schwarz (hQ t) u v
      rw [hQv] at hcs
      have hua : u ⬝ᵥ a = qbar := by rw [dotProduct_comm]
      have hva : v ⬝ᵥ a = a ⬝ᵥ ((Q t)⁻¹ *ᵥ a) := by rw [dotProduct_comm]
      rw [hua, hva] at hcs
      rw [div_le_div_iff₀ (hqt_pos t) hqbar_pos]
      nlinarith
    -- Average over `t`: `∑ (1 / T) * (qbar / q_t) ≤ 1`.
    have harith : ∑ t : Fin T, (1 / (T : ℝ)) * (qbar / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a))) ≤ 1 := by
      calc ∑ t : Fin T, (1 / (T : ℝ)) * (qbar / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)))
          ≤ ∑ t : Fin T, (1 / (T : ℝ)) * ((u ⬝ᵥ (Q t *ᵥ u)) / qbar) :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hstep t) (by positivity)
        _ = ((1 / (T : ℝ)) * ∑ t : Fin T, u ⬝ᵥ (Q t *ᵥ u)) / qbar := by
            rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
        _ = (u ⬝ᵥ (Qavg *ᵥ u)) / qbar := by
            congr 1
            simp only [Qavg, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
              dotProduct_sum, smul_eq_mul]
        _ = 1 := by rw [hu_Qavg_u, div_self hqbar_pos.ne']
    -- Apply weighted AM–GM with uniform weights `1 / T`.
    have hw_sum : ∑ _t : Fin T, (1 / (T : ℝ)) = 1 := by
      simp [Finset.sum_const, Fintype.card_fin, hTpos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin T ↦ 1 / (T : ℝ))
      (fun t : Fin T ↦ qbar / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)))
      (fun _ _ ↦ by positivity) hw_sum
      (fun t _ ↦ div_nonneg hqbar_pos.le (hqt_pos t).le)
    have hprod_eq : ∏ t : Fin T, (qbar / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a))) ^ (1 / (T : ℝ)) =
        qbar / (∏ t : Fin T, a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) := by
      have hdiv_rpow : ∀ t : Fin T,
          (qbar / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a))) ^ (1 / (T : ℝ)) =
            qbar ^ (1 / (T : ℝ)) / (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) :=
        fun t ↦ Real.div_rpow hqbar_pos.le (hqt_pos t).le _
      simp_rw [hdiv_rpow, Finset.prod_div_distrib]
      have hnum : ∏ _t : Fin T, qbar ^ (1 / (T : ℝ)) = qbar := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hqbar_pos.le, one_div, inv_mul_cancel₀ hTpos.ne', Real.rpow_one]
      have hden : ∏ t : Fin T, (a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) =
          (∏ t : Fin T, a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) := by
        symm
        induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
        | empty => simp
        | @insert t s ht ih =>
          rw [Finset.prod_insert ht, Finset.prod_insert ht,
            Real.mul_rpow (hqt_pos t).le (Finset.prod_nonneg fun r _ ↦ (hqt_pos r).le), ih]
      rw [hnum, hden]
    have hgm_le1 : qbar / (∏ t : Fin T, a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) ≤ 1 := by
      rw [← hprod_eq]
      exact le_trans hgm harith
    have hden_pos : 0 < (∏ t : Fin T, a ⬝ᵥ ((Q t)⁻¹ *ᵥ a)) ^ (1 / (T : ℝ)) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun t _ ↦ hqt_pos t) _
    exact (div_le_one hden_pos).mp hgm_le1

/-- Monotonicity of `IsApproxJohnEllipsoid` in the accuracy parameter `ε`. -/
theorem IsApproxJohnEllipsoid.mono {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {ε₁ ε₂ : ℝ} (hε1 : 0 < 1 + ε₁)
    (hle : ε₁ ≤ ε₂) (h : IsApproxJohnEllipsoid A ε₁ M) :
    IsApproxJohnEllipsoid A ε₂ M := by
  rw [isApproxJohnEllipsoid_iff] at h ⊢
  refine ⟨fun x hx ↦ h.1 ?_, h.2⟩
  have hε2 : 0 < 1 + ε₂ := by linarith
  have hr1 : 0 < 1 / Real.sqrt (1 + ε₁) := div_pos one_pos (Real.sqrt_pos.mpr hε1)
  have hr2 : 0 < 1 / Real.sqrt (1 + ε₂) := div_pos one_pos (Real.sqrt_pos.mpr hε2)
  rw [mem_smul_quadEllipsoid_iff hr2] at hx
  rw [mem_smul_quadEllipsoid_iff hr1]
  have hsq1 : (1 / Real.sqrt (1 + ε₁)) ^ 2 = (1 + ε₁)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hε1.le, one_div]
  have hsq2 : (1 / Real.sqrt (1 + ε₂)) ^ 2 = (1 + ε₂)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hε2.le, one_div]
  rw [hsq2] at hx
  rw [hsq1]
  have hinv : (1 + ε₂)⁻¹ ≤ (1 + ε₁)⁻¹ := inv_anti₀ hε1 (by linarith)
  exact le_trans hx hinv

/-! ### Counterexample and Repaired Theorem `thm:ccly2019` (`main.tex:589-596`) -/

/-- Counterexample to the literal unnormalized final-iterate statement of `thm:ccly2019`
(`main.tex:589-596`): for every `ε ∈ (0, 1)` and `T ≥ 1`, on `n = d = 1` with `A = !![1]`, the
weight sequence `w^(0) = 1`, `w^(t) = 1 + ε` (`t ≥ 1`) satisfies `w^(0)_i = d / n` and
`w^(t)_i = (1 ± ε) τ_i(√W^(t-1) A)` for all `t ≥ 1`, yet the unnormalized final quadratic
`Aᵀ W^(T) A = !![1 + ε]` violates `polytope A ⊆ √d • quadEllipsoid (Aᵀ W^(T) A)`. -/
theorem ccly2019_last_iterate_unnormalized_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let w : Fin (T + 1) → Fin 1 → ℝ := fun t _ ↦ if t.val = 0 then 1 else 1 + ε
    (∀ i, w 0 i = (1 : ℝ) / (1 : ℝ)) ∧
    (∀ (t : Fin T) (i : Fin 1),
      IsApproxScalar ε (w t.succ i)
        (leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w t.castSucc j)) * A) i)) ∧
    ¬ IsApproxJohnEllipsoid A ε (weightedGram A (w (Fin.last T))) := by
  intro A w
  have hA_pd : (Aᵀ * A).PosDef := by
    have heq : Aᵀ * A = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      change (Aᵀ * A) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      rw [Matrix.mul_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        A, Matrix.one_apply_eq, mul_one]
      rfl
    rw [heq]
    exact Matrix.PosDef.one
  have hw_pos : ∀ t i, 0 < w t i := fun t i ↦ by
    dsimp only [w]; split_ifs <;> linarith
  have htau1 : ∀ t : Fin (T + 1), ∀ i : Fin 1,
      leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w t j)) * A) i = 1 := by
    intro t i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hsum := sum_leverageScore_of_posDef (A := Matrix.diagonal (fun j ↦ Real.sqrt (w t j)) * A)
      (by
        rw [← weightedGram_eq_sqrt_transpose_mul A (fun j ↦ (hw_pos t j).le)]
        exact posDef_weightedGram hA_pd (hw_pos t))
    simpa using hsum
  refine ⟨fun i ↦ by simp [w], fun t i ↦ ?_, fun hjohn ↦ ?_⟩
  · rw [htau1 t.castSucc i, isApproxScalar_iff]
    have hne : (t.succ : Fin (T + 1)).val ≠ 0 := Nat.succ_ne_zero t.val
    simp only [w, hne, ↓reduceIte, mul_one]
    exact ⟨by linarith, le_refl _⟩
  · rw [isApproxJohnEllipsoid_iff] at hjohn
    have hmemP : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ polytope A := by
      rw [mem_polytope_iff]
      intro i
      simp [A, dotProduct]
    have hmemQ := hjohn.2 hmemP
    rw [Nat.cast_one, Real.sqrt_one, mem_smul_quadEllipsoid_iff zero_lt_one,
      quadForm_weightedGram] at hmemQ
    have hlast_ne : (Fin.last T).val ≠ 0 := by simp; omega
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, w, hlast_ne,
      ↓reduceIte, A, dotProduct, mul_one, one_pow] at hmemQ
    linarith

/-- Helper: elementary arithmetic step for `ccly2019_approx_fixed_point`:
for `ε ∈ (0, 1]`, `η ∈ [0, ε / 5]`, `T ≥ 1`, and `5 * ε⁻¹ * log (2 * n / d) ≤ T`,
`((1 + η) / (1 - η)) * ((1 + η) * n / d) ^ (1 / T) ≤ 1 + ε`. -/
private theorem ccly_rate_arith {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ ε / 5) {n d T : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hT : 1 ≤ T)
    (hT_ge : 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ (T : ℝ)) :
    ((1 + η) / (1 - η)) * (((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ))) ≤ 1 + ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h1mη : 0 < 1 - η := by linarith
  have hratio1 : (1 + η) / (1 - η) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ h1mη]
    nlinarith
  have h2nd_ge : (2 : ℝ) ≤ 2 * (n : ℝ) / (d : ℝ) := by
    have hnd : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
    have h1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hnd
    linarith [show 2 * (n : ℝ) / (d : ℝ) = 2 * ((n : ℝ) / (d : ℝ)) by ring]
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / (d : ℝ)) := Real.log_pos (by linarith)
  have hexp_arg : (1 / (T : ℝ)) * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ ε / 5 := by
    rw [one_div, inv_mul_le_iff₀ hT_pos]
    have hmul := mul_le_mul_of_nonneg_left hT_ge hε0.le
    have hsimp : ε * (5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))) =
        5 * Real.log (2 * (n : ℝ) / (d : ℝ)) := by
      field_simp [hε0.ne']
    linarith
  have hpow_le : ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ)) ≤ Real.exp (ε / 5) := by
    have h1 : (1 + η) * (n : ℝ) / (d : ℝ) ≤ 2 * (n : ℝ) / (d : ℝ) := by
      gcongr; linarith
    have hpos1 : 0 < (1 + η) * (n : ℝ) / (d : ℝ) := by positivity
    calc ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ))
        ≤ (2 * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ)) :=
          Real.rpow_le_rpow hpos1.le h1 (by positivity)
      _ = Real.exp ((1 / (T : ℝ)) * Real.log (2 * (n : ℝ) / (d : ℝ))) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ Real.exp (ε / 5) := Real.exp_le_exp.mpr hexp_arg
  have hexp_le : Real.exp (ε / 5) ≤ 1 + ε / 4 := by
    have h1 : 1 - ε / 5 ≤ Real.exp (-(ε / 5)) := by
      linarith [Real.add_one_le_exp (-(ε / 5))]
    have h1pos : 0 < 1 - ε / 5 := by linarith
    have h2 : Real.exp (ε / 5) ≤ (1 - ε / 5)⁻¹ := by
      have heq : Real.exp (ε / 5) = (Real.exp (-(ε / 5)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [heq]
      exact inv_anti₀ h1pos h1
    have h3 : (1 - ε / 5)⁻¹ ≤ 1 + ε / 4 := by
      rw [inv_le_iff_one_le_mul₀' h1pos]
      nlinarith
    exact le_trans h2 h3
  have hratio2 : ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ)) ≤ 1 + ε / 4 :=
    le_trans hpow_le hexp_le
  have hmul := mul_le_mul hratio1 hratio2 (by positivity) (by linarith)
  nlinarith

/-- **Repaired Theorem `thm:ccly2019` (`main.tex:589-596`, Cohen–Cousins–Lee–Yang 2019)**:
Given full-column-rank `A : Matrix (Fin n) (Fin d) ℝ` (`1 ≤ d ≤ n`), accuracy `ε ∈ (0, 1]`,
leverage-score approximation error `η ∈ [0, ε / 5]`, and `T ≥ max(1, 5 ε⁻¹ log(2 n / d))`, let
`w^(0)_i = d / n` and suppose for each `t < T` and `i : Fin n`,
`w^(t+1)_i = (1 ± η) τ_i(√W^(t) A)`.
Then the normalized averaged quadratic `Q̄ = ((1 + η)⁻¹ / T) ∑_{t < T} Aᵀ W^(t) A` is positive
definite and satisfies `IsApproxJohnEllipsoid A ε Q̄` (`(1 / √(1+ε)) Q ⊆ P ⊆ √d Q`). -/
theorem ccly2019_approx_fixed_point {n d T : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hT : 1 ≤ T)
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : (Aᵀ * A).PosDef)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ ε / 5)
    (hT_ge : 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ (T : ℝ))
    (w : Fin (T + 1) → Fin n → ℝ)
    (hw0 : ∀ i : Fin n, w 0 i = (d : ℝ) / (n : ℝ))
    (hw_step : ∀ (t : Fin T) (i : Fin n),
      IsApproxScalar η (w t.succ i)
        (leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w t.castSucc j)) * A) i)) :
    let Qbar : Matrix (Fin d) (Fin d) ℝ :=
      ((1 + η)⁻¹ / (T : ℝ)) • ∑ t : Fin T, weightedGram A (w t.castSucc)
    Qbar.PosDef ∧ IsApproxJohnEllipsoid A ε Qbar := by
  intro Qbar
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h1mη : 0 < 1 - η := by linarith
  have h1pη : 0 < 1 + η := by linarith
  -- Inductively establish positivity on nonzero rows, `PosDef` of `weightedGram A (w t)`,
  -- and upper bounds `w t i ≤ 1 + η` (for `t ≥ 1`) and `∑_i w t i ≤ (1 + η) * d`.
  have hinv : ∀ k : ℕ, (hk : k ≤ T) →
      (∀ i, 0 ≤ w ⟨k, by omega⟩ i) ∧
      (∀ i, A i ≠ 0 → 0 < w ⟨k, by omega⟩ i) ∧
      (weightedGram A (w ⟨k, by omega⟩)).PosDef ∧
      (∑ i : Fin n, w ⟨k, by omega⟩ i ≤ (1 + η) * (d : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hw0_pos : ∀ i, 0 < w 0 i := fun i ↦ by rw [hw0 i]; positivity
      refine ⟨fun i ↦ (hw0_pos i).le, fun i _ ↦ hw0_pos i, posDef_weightedGram hA hw0_pos, ?_⟩
      have hsum0 : ∑ i : Fin n, w 0 i = (d : ℝ) := by
        simp only [hw0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hn_pos.ne'
      change ∑ i : Fin n, w 0 i ≤ (1 + η) * (d : ℝ)
      rw [hsum0]
      nlinarith
    | succ k ih =>
      intro hk
      obtain ⟨hnn_k, hpos_k, hQ_k, _⟩ := ih (by omega)
      let t : Fin T := ⟨k, by omega⟩
      have htsucc : (⟨k + 1, by omega⟩ : Fin (T + 1)) = t.succ := rfl
      have htcast : (⟨k, by omega⟩ : Fin (T + 1)) = t.castSucc := rfl
      rw [htcast] at hnn_k hpos_k hQ_k
      have htau_eq : ∀ i,
          leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w t.castSucc j)) * A) i =
            w t.castSucc i * (A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i)) := fun i ↦ by
        rw [leverageScore_weighted A hnn_k i, Matrix.covariancePseudoInverse_of_posDef hQ_k]
      have hnn_next : ∀ i, 0 ≤ w t.succ i := fun i ↦ by
        have hlo := (isApproxScalar_iff.mp (hw_step t i)).1
        exact le_trans (mul_nonneg h1mη.le (leverageScore_nonneg _ i)) hlo
      have hpos_next : ∀ i, A i ≠ 0 → 0 < w t.succ i := fun i hAi ↦ by
        have hlo := (isApproxScalar_iff.mp (hw_step t i)).1
        rw [htau_eq i] at hlo
        have hq : 0 < A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i) := by
          simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ_k.inv).2 hAi
        exact lt_of_lt_of_le (mul_pos h1mη (mul_pos (hpos_k i hAi) hq)) hlo
      have hQ_next : (weightedGram A (w t.succ)).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x hx ↦ ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            weightedGram_eq]
          simp [Matrix.mul_assoc]
        · have hAx_ne : A *ᵥ x ≠ 0 := by
            intro h0
            have hq : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = 0 := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h0,
                dotProduct_zero]
            have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
            simp only [star_trivial] at hpos
            linarith
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (A *ᵥ x) i₀ ≠ 0 := by
            by_contra h
            push Not at h
            exact hAx_ne (funext h)
          have hAi₀ : A i₀ ≠ 0 := fun h0 ↦ hi₀ (by simp [Matrix.mulVec, h0])
          simp only [star_trivial, quadForm_weightedGram]
          exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hnn_next i) (sq_nonneg _))
            ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos_next i₀ hAi₀) (sq_pos_of_ne_zero hi₀)⟩
      have hsum_next : ∑ i : Fin n, w t.succ i ≤ (1 + η) * (d : ℝ) := by
        have hsum_tau :
            ∑ i : Fin n,
              leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w t.castSucc j)) * A) i =
              (d : ℝ) := by
          refine sum_leverageScore_of_posDef ?_
          rw [← weightedGram_eq_sqrt_transpose_mul A hnn_k]
          exact hQ_k
        calc ∑ i : Fin n, w t.succ i
            ≤ ∑ i : Fin n, (1 + η) *
                leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w t.castSucc j)) * A) i :=
              Finset.sum_le_sum fun i _ ↦ (isApproxScalar_iff.mp (hw_step t i)).2
          _ = (1 + η) * (d : ℝ) := by rw [← Finset.mul_sum, hsum_tau]
      simpa only [htsucc] using ⟨hnn_next, hpos_next, hQ_next, hsum_next⟩
  -- Define the averaged weight vector `wbar` and relate `Qbar = weightedGram A wbar`.
  let wbar : Fin n → ℝ := fun i ↦ ((1 + η)⁻¹ / (T : ℝ)) * ∑ t : Fin T, w t.castSucc i
  have hwbar_nn : ∀ i, 0 ≤ wbar i := fun i ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hinv t.val (by omega)).1 i)
  have hQbar_eq : Qbar = weightedGram A wbar := by
    dsimp only [Qbar, wbar]
    simp_rw [weightedGram_eq_sum_vecMulVec, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul]
  have hQ_pd : ∀ t : Fin T, (weightedGram A (w t.castSucc)).PosDef := fun t ↦
    (hinv t.val (by omega)).2.2.1
  set Qavg : Matrix (Fin d) (Fin d) ℝ := (1 / (T : ℝ)) • ∑ t : Fin T, weightedGram A (w t.castSucc)
  have hQavg_pd : Qavg.PosDef := posDef_avg hT hQ_pd
  have hQbar_smul : Qbar = (1 + η)⁻¹ • Qavg := by
    dsimp only [Qbar, Qavg]
    rw [smul_smul, div_eq_mul_inv, one_div]
  have hQbar_pd : Qbar.PosDef := by
    rw [hQbar_smul]
    exact hQavg_pd.smul (inv_pos.mpr h1pη)
  -- Total averaged weight is at most `d`.
  have hsum_wbar : ∑ i : Fin n, wbar i ≤ (d : ℝ) := by
    dsimp only [wbar]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hbound : ∑ t : Fin T, ∑ i : Fin n, w t.castSucc i ≤ (T : ℝ) * ((1 + η) * (d : ℝ)) := by
      calc ∑ t : Fin T, ∑ i : Fin n, w t.castSucc i
          ≤ ∑ _t : Fin T, ((1 + η) * (d : ℝ)) :=
            Finset.sum_le_sum fun t _ ↦ (hinv t.val (by omega)).2.2.2
        _ = (T : ℝ) * ((1 + η) * (d : ℝ)) := by simp
    calc ((1 + η)⁻¹ / (T : ℝ)) * ∑ t : Fin T, ∑ i : Fin n, w t.castSucc i
        ≤ ((1 + η)⁻¹ / (T : ℝ)) * ((T : ℝ) * ((1 + η) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (d : ℝ) := by field_simp [h1pη.ne', hT_pos.ne']
  -- Bound `a_iᵀ Qbar⁻¹ a_i ≤ 1 + ε` for every row `i`.
  have hquad_le : ∀ i : Fin n, A i ⬝ᵥ (Qbar⁻¹ *ᵥ A i) ≤ 1 + ε := by
    intro i
    by_cases hAi : A i = 0
    · rw [hAi]; simp; linarith
    · have hQbar_inv : Qbar⁻¹ = (1 + η) • Qavg⁻¹ := by
        rw [hQbar_smul, inv_smul_of_posDef (inv_ne_zero h1pη.ne') hQavg_pd, inv_inv]
      rw [hQbar_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hgm := quadForm_inv_avg_le_geomMean hT hQ_pd (A i)
      -- For each `t : Fin T`, `a_iᵀ Q_t⁻¹ a_i ≤ (1 - η)⁻¹ * (w (t+1) i / w t i)`.
      have hstep_t : ∀ t : Fin T,
          A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i) ≤
            (1 - η)⁻¹ * (w t.succ i / w t.castSucc i) := by
        intro t
        have hcast : (⟨t.val, by omega⟩ : Fin (T + 1)) = t.castSucc := rfl
        have hnn_t : ∀ j, 0 ≤ w t.castSucc j := by
          rw [← hcast]; exact (hinv t.val (by omega)).1
        have hw_pos_t : 0 < w t.castSucc i := by
          rw [← hcast]; exact (hinv t.val (by omega)).2.1 i hAi
        have hlo := (isApproxScalar_iff.mp (hw_step t i)).1
        rw [leverageScore_weighted A hnn_t i,
          Matrix.covariancePseudoInverse_of_posDef (hQ_pd t)] at hlo
        have h1 : A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i) ≤
            w t.succ i / ((1 - η) * w t.castSucc i) :=
          (le_div_iff₀' (mul_pos h1mη hw_pos_t)).mpr (by linarith)
        calc A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i)
            ≤ w t.succ i / ((1 - η) * w t.castSucc i) := h1
          _ = (1 - η)⁻¹ * (w t.succ i / w t.castSucc i) := by
              field_simp [h1mη.ne', hw_pos_t.ne']
      -- Telescoping product over `t : Fin T`.
      have htele : ∏ t : Fin T, (w t.succ i / w t.castSucc i) = w (Fin.last T) i / w 0 i := by
        have hrec : ∀ k : ℕ, (hk : k ≤ T) →
            ∏ t : Fin k, (w ⟨t.val + 1, by omega⟩ i / w ⟨t.val, by omega⟩ i) =
              w ⟨k, by omega⟩ i / w 0 i := by
          intro k
          induction k with
          | zero =>
            intro _
            have hw0_pos : 0 < w 0 i := (hinv 0 (Nat.zero_le T)).2.1 i hAi
            simp [div_self hw0_pos.ne']
          | succ k ihk =>
            intro hk
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihk (by omega)]
            have hwk_pos : 0 < w ⟨k, by omega⟩ i := (hinv k (by omega)).2.1 i hAi
            have hw0_pos : 0 < w 0 i := (hinv 0 (Nat.zero_le T)).2.1 i hAi
            field_simp [hwk_pos.ne', hw0_pos.ne']
        exact hrec T le_rfl
      -- Final weight `w (Fin.last T) i ≤ 1 + η` since leverage scores are `≤ 1`.
      have hlast_le : w (Fin.last T) i ≤ 1 + η := by
        let tLast : Fin T := ⟨T - 1, by omega⟩
        have hEq : Fin.last T = tLast.succ := by
          ext; simp [tLast]; omega
        rw [hEq]
        have hhi := (isApproxScalar_iff.mp (hw_step tLast i)).2
        have hle1 := leverageScore_le_one
          (Matrix.diagonal (fun j ↦ Real.sqrt (w tLast.castSucc j)) * A) i
        nlinarith
      have hprod_le : ∏ t : Fin T, A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i) ≤
          ((1 - η)⁻¹) ^ T * ((1 + η) * (n : ℝ) / (d : ℝ)) := by
        have hqt_nn : ∀ t : Fin T, 0 ≤ A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i) :=
          fun t ↦ by simpa using (hQ_pd t).inv.posSemidef.dotProduct_mulVec_nonneg (A i)
        calc ∏ t : Fin T, A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i)
            ≤ ∏ t : Fin T, ((1 - η)⁻¹ * (w t.succ i / w t.castSucc i)) :=
              Finset.prod_le_prod₀ (fun t _ ↦ hqt_nn t) (fun t _ ↦ hstep_t t)
          _ = ((1 - η)⁻¹) ^ T * ∏ t : Fin T, (w t.succ i / w t.castSucc i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ((1 - η)⁻¹) ^ T * (w (Fin.last T) i / w 0 i) := by rw [htele]
          _ ≤ ((1 - η)⁻¹) ^ T * ((1 + η) * (n : ℝ) / (d : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr h1mη.le) T)
              rw [hw0 i]
              have hdiv : w (Fin.last T) i / ((d : ℝ) / (n : ℝ)) =
                  w (Fin.last T) i * (n : ℝ) / (d : ℝ) := by field_simp [hd_pos.ne', hn_pos.ne']
              rw [hdiv]
              gcongr
      have hgm_bound : (∏ t : Fin T, A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i)) ^
          (1 / (T : ℝ)) ≤ (1 - η)⁻¹ * (((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ))) := by
        have hprod_nn : 0 ≤ ∏ t : Fin T, A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i) :=
          Finset.prod_nonneg fun t _ ↦ by
            simpa using (hQ_pd t).inv.posSemidef.dotProduct_mulVec_nonneg (A i)
        calc (∏ t : Fin T, A i ⬝ᵥ ((weightedGram A (w t.castSucc))⁻¹ *ᵥ A i)) ^ (1 / (T : ℝ))
            ≤ (((1 - η)⁻¹) ^ T * ((1 + η) * (n : ℝ) / (d : ℝ))) ^ (1 / (T : ℝ)) :=
              Real.rpow_le_rpow hprod_nn hprod_le (by positivity)
          _ = (((1 - η)⁻¹) ^ T) ^ (1 / (T : ℝ)) *
                ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ)) :=
              Real.mul_rpow (pow_nonneg (inv_nonneg.mpr h1mη.le) T) (by positivity)
          _ = (1 - η)⁻¹ * ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ)) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr h1mη.le), one_div,
                mul_inv_cancel₀ hT_pos.ne', Real.rpow_one]
      have harith := ccly_rate_arith hε0 hε1 hη0 hη hd hdn hT hT_ge
      calc (1 + η) * (A i ⬝ᵥ (Qavg⁻¹ *ᵥ A i))
          ≤ (1 + η) * ((1 - η)⁻¹ * ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans hgm hgm_bound) h1pη.le
        _ = ((1 + η) / (1 - η)) * ((1 + η) * (n : ℝ) / (d : ℝ)) ^ (1 / (T : ℝ)) := by ring
        _ ≤ 1 + ε := harith
  refine ⟨hQbar_pd, ?_⟩
  rw [hQbar_eq]
  rw [hQbar_eq] at hQbar_pd hquad_le
  exact isApproxJohnEllipsoid_of_weighted_quad hwbar_nn hsum_wbar hQbar_pd hε0.le hquad_le

/-! ### Sherman–Morrison Rank-1 Positive-Definite Inverse Update -/

/-- Exact rank-1 positive-definite inverse update (Sherman–Morrison, bridging to
`PaperLib.LinearAlgebra.Matrix.Woodbury`): for `Q.PosDef`, `c ≥ 0`, and `a : Fin d → ℝ`,
`Q + c • vecMulVec a a` is positive definite and its inverse equals
`Q⁻¹ - (c / (1 + c * (aᵀ Q⁻¹ a))) • vecMulVec (Q⁻¹ a) (Q⁻¹ a)`. -/
theorem sherman_morrison_rank1_update {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (a : Fin d → ℝ) :
    (Q + c • Matrix.vecMulVec a a).PosDef ∧
    (Q + c • Matrix.vecMulVec a a)⁻¹ =
      Q⁻¹ - (c / (1 + c * (a ⬝ᵥ (Q⁻¹ *ᵥ a)))) •
        Matrix.vecMulVec (Q⁻¹ *ᵥ a) (Q⁻¹ *ᵥ a) := by
  have hQunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ.det_pos.ne'.isUnit
  have hq_nn : 0 ≤ a ⬝ᵥ (Q⁻¹ *ᵥ a) := by
    simpa using hQ.inv.posSemidef.dotProduct_mulVec_nonneg a
  have hden : 1 + c * (a ⬝ᵥ (Q⁻¹ *ᵥ a)) ≠ 0 := by nlinarith
  have hpd : (Q + c • Matrix.vecMulVec a a).PosDef := by
    have hr1 : (c • Matrix.vecMulVec a a).PosSemidef := by
      have hv : (Matrix.vecMulVec a a).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x ↦ ?_⟩
        · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        · have : star x ⬝ᵥ (Matrix.vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; exact sq_nonneg _
      exact hv.smul hc
    exact hQ.add_posSemidef hr1
  have hinv := Matrix.sherman_morrison_inv_add_smul_vecMulVec hQunit c hden
  have hsymm : a ᵥ* Q⁻¹ = Q⁻¹ *ᵥ a := by
    have hT : (Q⁻¹)ᵀ = Q⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQ.inv.isHermitian
    rw [← Matrix.mulVec_transpose, hT]
  rw [hsymm] at hinv
  exact ⟨hpd, hinv⟩

/-! ### Streaming Algorithm (`alg:john-ellipsoid-streaming`, `thm:streaming-john-ellipsoid`) -/

/-- Literal unscaled quadratic sequence of `alg:john-ellipsoid-streaming` (`main.tex:428-437`):
`Q^(0) = ∑ a_i a_iᵀ` (omitting the `d / n` factor), `Q^(t) = ∑ w_i^(t) a_i a_iᵀ` where
`w_i^(t) = ∏_{r < t} a_iᵀ (Q^(r))⁺ a_i`. -/
noncomputable def literalStreamingQuad {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => ∑ i : Fin n, Matrix.vecMulVec (A i) (A i)
  | t + 1 =>
    ∑ i : Fin n,
      (∏ r : Fin (t + 1), A i ⬝ᵥ ((literalStreamingQuad A r.val).covariancePseudoInverse *ᵥ A i)) •
        Matrix.vecMulVec (A i) (A i)

/-- Counterexample to the literal unscaled initialization `Q^(0) = ∑ a_i a_iᵀ` in
`alg:john-ellipsoid-streaming` (`main.tex:428-437`): on `n = 2, d = 1` with `a_0 = a_1 = [1]`,
`Q^(0) = [2]` and `Q^(t) = [1]` for all `t ≥ 1`, so the returned average
`(1 / (T + 1)) ∑_{t = 0}^T Q^(t) = [(T + 2) / (T + 1)]` fails `polytope A ⊆ √1 • quadEllipsoid Q̄`
for every `T : ℕ` and every `ε : ℝ`. -/
theorem streaming_unscaled_init_counterexample (T : ℕ) (ε : ℝ) :
    let A : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 1
    let Qavg : Matrix (Fin 1) (Fin 1) ℝ :=
      (1 / ((T + 1 : ℕ) : ℝ)) • ∑ t : Fin (T + 1), literalStreamingQuad A t.val
    ¬ IsApproxJohnEllipsoid A ε Qavg := by
  intro A Qavg
  have hQ0 : literalStreamingQuad A 0 = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    rw [literalStreamingQuad]
    simp [A, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hQsucc : ∀ t : ℕ, literalStreamingQuad A (t + 1) = !![(1 : ℝ)] := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hpinv : ∀ r : Fin (t + 1),
          (literalStreamingQuad A r.val).covariancePseudoInverse =
            if r.val = 0 then !![(2 : ℝ)⁻¹] else !![(1 : ℝ)] := by
        intro r
        by_cases hr : r.val = 0
        · rw [hr, hQ0]
          simp only [↓reduceIte]
          have hpd : (!![(2 : ℝ)]).PosDef := by
            rw [Matrix.posDef_iff_dotProduct_mulVec]
            refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
            have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
            have : star x ⬝ᵥ (!![(2 : ℝ)] *ᵥ x) = 2 * (x 0) ^ 2 := by
              simp [Matrix.mulVec, dotProduct, sq]; ring
            rw [this]; positivity
          rw [Matrix.covariancePseudoInverse_of_posDef hpd]
          apply Matrix.inv_eq_right_inv
          ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
        · have hlt : r.val - 1 < t := by omega
          have hEq : r.val = (r.val - 1) + 1 := by omega
          simp only [hr, ↓reduceIte]
          rw [hEq, ih (r.val - 1) hlt]
          have h1 : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
            ext i j; fin_cases i; fin_cases j; simp
          rw [h1, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one]
          exact Matrix.inv_eq_right_inv (mul_one _)
      have hprod : ∀ i : Fin 2,
          ∏ r : Fin (t + 1),
              A i ⬝ᵥ ((literalStreamingQuad A r.val).covariancePseudoInverse *ᵥ A i) =
            (2 : ℝ)⁻¹ := by
        intro i
        rw [Fin.prod_univ_succ]
        have h0 : A i ⬝ᵥ ((literalStreamingQuad A 0).covariancePseudoInverse *ᵥ A i) = 2⁻¹ := by
          have hthis := hpinv 0
          simp only [Fin.val_zero, ↓reduceIte] at hthis
          rw [hthis]; simp [A, Matrix.mulVec, dotProduct]
        have hrest : ∀ r : Fin t,
            A i ⬝ᵥ ((literalStreamingQuad A r.succ.val).covariancePseudoInverse *ᵥ A i) = 1 := by
          intro r
          have hthis := hpinv r.succ
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte] at hthis
          change A i ⬝ᵥ ((literalStreamingQuad A (r.val + 1)).covariancePseudoInverse *ᵥ A i) = 1
          rw [hthis]; simp [A, Matrix.mulVec, dotProduct]
        simp only [Fin.val_zero]
        rw [h0, Finset.prod_eq_one (fun r _ ↦ hrest r), mul_one]
      rw [literalStreamingQuad]
      simp_rw [hprod]
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.vecMulVec_apply, A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      norm_num
  have hQavg_00 : Qavg 0 0 = ((T : ℝ) + 2) / ((T : ℝ) + 1) := by
    dsimp only [Qavg]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hQ0, hQsucc, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  intro hjohn
  rw [isApproxJohnEllipsoid_iff] at hjohn
  have hmemP : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ polytope A := by
    rw [mem_polytope_iff]; intro i; simp [A, dotProduct]
  have hmemQ := hjohn.2 hmemP
  rw [Nat.cast_one, Real.sqrt_one, mem_smul_quadEllipsoid_iff zero_lt_one] at hmemQ
  have hquad : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (Qavg *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = Qavg 0 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [hquad, hQavg_00] at hmemQ
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [one_pow, div_le_one hTpos] at hmemQ
  linarith

/-- State maintained by the multi-pass lazy-update streaming John ellipsoid algorithm.
Stores at most `T` past `d × d` inverse quadratics (`pastInv`), the current `d × d` quadratic
accumulator (`currQuad`), the pass-0 row count (`rowCount`), and the running sum of past
quadratics (`sumQuad`, `d × d`) for outputting the average without re-inverting. -/
structure StreamingState (d : ℕ) where
  /-- Current pass index (`0` for initialization pass, `t + 1` for iteration `t + 1`). -/
  pass : ℕ
  /-- Number of rows observed in pass 0 (1 word). -/
  rowCount : ℕ
  /-- Stored inverse quadratics `(Q^(0))⁻¹, …, (Q^(t-1))⁻¹` from completed passes (`≤ T d^2`). -/
  pastInv : List (Matrix (Fin d) (Fin d) ℝ)
  /-- Running sum `∑_{r < t} Q^(r)` of completed quadratics (`d^2` words). -/
  sumQuad : Matrix (Fin d) (Fin d) ℝ
  /-- Current-pass quadratic accumulator `Q^(t)` (`d^2` words). -/
  currQuad : Matrix (Fin d) (Fin d) ℝ

/-- Total memory usage (in real/integer words) of a `StreamingState d`:
`pastInv.length * d^2 + 2 * d^2 + 2`. -/
def StreamingState.spaceWords {d : ℕ} (st : StreamingState d) : ℕ :=
  (st.pastInv.length + 2) * (d * d) + 2

/-- Initial streaming state prior to pass 0. -/
def streamingInit (d : ℕ) : StreamingState d :=
  { pass := 0, rowCount := 0, pastInv := [], sumQuad := 0, currQuad := 0 }

/-- Arithmetic-operation cost of processing one incoming row `a : Fin d → ℝ` in state `st`:
on pass 0, `3 d^2 + 1` ops; on pass `t ≥ 1`, evaluating `t` quadratic forms `aᵀ P a` (`2 d^2 + 2 d`
each) plus `t` products and one rank-1 outer-product update (`3 d^2 + 2`). -/
def streamingRowOps {d : ℕ} (st : StreamingState d) : ℕ :=
  if st.pass = 0 then 3 * (d * d) + 1
  else st.pastInv.length * (2 * (d * d) + 2 * d + 1) + 3 * (d * d) + 2

/-- Exact per-row streaming transition (`alg:john-ellipsoid-streaming` with repaired `d / n`
initialization scaling): inspects ONLY the single incoming row `a : Fin d → ℝ` and the bounded
`StreamingState d`. -/
noncomputable def streamingRowStep {d : ℕ} (st : StreamingState d) (a : Fin d → ℝ) :
    StreamingState d :=
  if st.pass = 0 then
    { st with
      rowCount := st.rowCount + 1
      currQuad := st.currQuad + Matrix.vecMulVec a a }
  else
    let scale : ℝ := (d : ℝ) / (st.rowCount : ℝ)
    let w : ℝ := scale * (st.pastInv.map fun P ↦ a ⬝ᵥ (P *ᵥ a)).prod
    { st with
      currQuad := st.currQuad + w • Matrix.vecMulVec a a }

/-- End-of-pass state transition: scales `currQuad` by `d / rowCount` on pass 0, adds `Q^(t)` to
`sumQuad`, appends `(Q^(t))⁻¹` to `pastInv`, resets `currQuad := 0`, and increments `pass`. -/
noncomputable def streamingFinishPass {d : ℕ} (st : StreamingState d) : StreamingState d :=
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    if st.pass = 0 then ((d : ℝ) / (st.rowCount : ℝ)) • st.currQuad else st.currQuad
  { pass := st.pass + 1
    rowCount := st.rowCount
    pastInv := st.pastInv ++ [Q⁻¹]
    sumQuad := st.sumQuad + Q
    currQuad := 0 }

/-- Execute one full pass over a row stream `rows : List (Fin d → ℝ)`. -/
noncomputable def streamingPass {d : ℕ} (rows : List (Fin d → ℝ)) (st : StreamingState d) :
    StreamingState d :=
  streamingFinishPass (rows.foldl streamingRowStep st)

/-- Execute `T` passes over a row stream `rows : List (Fin d → ℝ)` from `streamingInit d`. -/
noncomputable def streamingRun {d : ℕ} (rows : List (Fin d → ℝ)) : ℕ → StreamingState d
  | 0 => streamingInit d
  | t + 1 => streamingPass rows (streamingRun rows t)

/-- Output approximate John ellipsoid quadratic after `T` passes: `(1 / T) • sumQuad`. -/
noncomputable def streamingOutput {d : ℕ} (rows : List (Fin d → ℝ)) (T : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (T : ℝ)) • (streamingRun rows T).sumQuad

/-- Exact CCLY fixed-point weight sequence for `A` (with `w^(0)_i = d / n`). -/
noncomputable def exactCCLYWeights {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ℕ → Fin n → ℝ
  | 0 => fun _ ↦ (d : ℝ) / (n : ℝ)
  | t + 1 => fun i ↦
      exactCCLYWeights A t i *
        (A i ⬝ᵥ ((weightedGram A (exactCCLYWeights A t))⁻¹ *ᵥ A i))

private theorem foldl_streamingRowStep_pass0 {d : ℕ} (rows : List (Fin d → ℝ))
    (st : StreamingState d) (hp : st.pass = 0) :
    let st' := rows.foldl streamingRowStep st
    st'.pass = 0 ∧ st'.rowCount = st.rowCount + rows.length ∧
      st'.pastInv = st.pastInv ∧ st'.sumQuad = st.sumQuad ∧
      st'.currQuad = st.currQuad + (rows.map fun a ↦ Matrix.vecMulVec a a).sum := by
  induction rows generalizing st with
  | nil => simp [hp]
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    let st1 : StreamingState d :=
      { st with rowCount := st.rowCount + 1, currQuad := st.currQuad + Matrix.vecMulVec a a }
    have hstep : streamingRowStep st a = st1 := by simp [streamingRowStep, st1, hp]
    rw [hstep]
    have hrec := ih st1 hp
    refine ⟨hrec.1, by rw [hrec.2.1]; dsimp only [st1]; omega,
      hrec.2.2.1, hrec.2.2.2.1, ?_⟩
    rw [hrec.2.2.2.2]
    dsimp only [st1]
    rw [add_assoc]

private theorem foldl_streamingRowStep_succ {d : ℕ} (rows : List (Fin d → ℝ))
    (st : StreamingState d) (hp : st.pass ≠ 0) :
    let st' := rows.foldl streamingRowStep st
    st'.pass = st.pass ∧ st'.rowCount = st.rowCount ∧
      st'.pastInv = st.pastInv ∧ st'.sumQuad = st.sumQuad ∧
      st'.currQuad = st.currQuad +
        (rows.map fun a ↦
          (((d : ℝ) / (st.rowCount : ℝ)) * (st.pastInv.map fun P ↦ a ⬝ᵥ (P *ᵥ a)).prod) •
            Matrix.vecMulVec a a).sum := by
  induction rows generalizing st with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    let st1 : StreamingState d :=
      { st with
        currQuad := st.currQuad +
          (((d : ℝ) / (st.rowCount : ℝ)) * (st.pastInv.map fun P ↦ a ⬝ᵥ (P *ᵥ a)).prod) •
            Matrix.vecMulVec a a }
    have hstep : streamingRowStep st a = st1 := by simp [streamingRowStep, st1, hp]
    rw [hstep]
    have hrec := ih st1 hp
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
    rw [hrec.2.2.2.2]
    dsimp only [st1]
    rw [add_assoc]

private theorem exactCCLYWeights_eq_prod {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∀ t (i : Fin n),
      exactCCLYWeights A t i =
        ((d : ℝ) / (n : ℝ)) *
          ((List.ofFn fun r : Fin t ↦ (weightedGram A (exactCCLYWeights A r.val))⁻¹).map
            fun P ↦ A i ⬝ᵥ (P *ᵥ A i)).prod := by
  intro t
  induction t with
  | zero => intro i; simp [exactCCLYWeights]
  | succ t ih =>
    intro i
    dsimp only [exactCCLYWeights]
    rw [ih i, List.ofFn_succ', List.map_concat, List.prod_concat, mul_assoc]
    rfl

private theorem streamingRun_invariant {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∀ t : ℕ, 1 ≤ t →
      let st := streamingRun (List.ofFn fun i : Fin n ↦ A i) t
      st.pass = t ∧ st.rowCount = n ∧ st.currQuad = 0 ∧
      st.pastInv =
        List.ofFn (fun r : Fin t ↦ (weightedGram A (exactCCLYWeights A r.val))⁻¹) ∧
      st.sumQuad = ∑ r : Fin t, weightedGram A (exactCCLYWeights A r.val) := by
  intro t ht
  set rows : List (Fin d → ℝ) := List.ofFn fun i : Fin n ↦ A i
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      dsimp only [streamingRun, streamingPass, streamingInit]
      have hfold := foldl_streamingRowStep_pass0 rows (streamingInit d) rfl
      dsimp only [streamingInit] at hfold
      rcases hfold with ⟨hp, hrc, hpi, hsq, hcq⟩
      simp only [streamingFinishPass, hp, ↓reduceIte, hrc, zero_add, hpi, List.nil_append, hsq,
        hcq]
      have hlen_rows : rows.length = n := List.length_ofFn
      have hQ0 : ((d : ℝ) / (rows.length : ℝ)) • (rows.map fun a ↦ Matrix.vecMulVec a a).sum =
          weightedGram A (exactCCLYWeights A 0) := by
        rw [hlen_rows, weightedGram_eq_sum_vecMulVec]
        dsimp only [rows]
        rw [List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
        rfl
      refine ⟨trivial, hlen_rows, trivial, ?_, ?_⟩
      · rw [hQ0, List.ofFn_succ, List.ofFn_zero]; rfl
      · rw [hQ0]; simp
    · have ht1 : 1 ≤ t := by omega
      obtain ⟨hp, hrc, hcq0, hpi, hsq⟩ := ih ht1
      dsimp only [streamingRun, streamingPass]
      have hfold := foldl_streamingRowStep_succ rows (streamingRun rows t) (by omega)
      rcases hfold with ⟨hp', hrc', hpi', hsq', hcq'⟩
      simp only [streamingFinishPass, hp', hp, ht0, ↓reduceIte, hrc', hrc, hpi', hpi, hsq', hsq,
        hcq', hcq0, zero_add]
      have hQt :
          (rows.map fun a ↦
            (((d : ℝ) / (n : ℝ)) *
              ((List.ofFn fun r : Fin t ↦
                (weightedGram A (exactCCLYWeights A r.val))⁻¹).map
                  fun P ↦ a ⬝ᵥ (P *ᵥ a)).prod) •
              Matrix.vecMulVec a a).sum =
          weightedGram A (exactCCLYWeights A t) := by
        dsimp only [rows]
        rw [List.map_ofFn, List.sum_ofFn, weightedGram_eq_sum_vecMulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← exactCCLYWeights_eq_prod A t i]
      refine ⟨trivial, trivial, trivial, ?_, ?_⟩
      · rw [hQt, List.ofFn_succ', List.concat_eq_append]; rfl
      · rw [hQt, Fin.sum_univ_castSucc]; rfl

/-- **Theorem `thm:streaming-john-ellipsoid` (`main.tex:409-412`)**:
Given full-column-rank `A : Matrix (Fin n) (Fin d) ℝ` (`1 ≤ d ≤ n`) presented row-by-row as a
stream `List.ofFn (fun i ↦ A i)` and `ε ∈ (0, 1)`, let
`T = max 1 ⌈5 ε⁻¹ log(2 n / d)⌉₊ = O(ε⁻¹ log(n / d))`. Running the repaired multi-pass
lazy-update streaming algorithm `streamingRun rows T` makes `T` passes over the stream, stores at
most `(T + 2) d^2 + 2 = O(d^2 T)` words in every pass, performs at most
`(2 T + 3) d^2 + 2 T d + T + 2 = O(d^2 T)` arithmetic operations per incoming row, and returns a
positive-definite quadratic `Q = streamingOutput rows T` satisfying `IsApproxJohnEllipsoid A ε Q`
(`(1 / √(1 + ε)) • Q_ell ⊆ P ⊆ √d • Q_ell`). -/
theorem streaming_john_ellipsoid {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : (Aᵀ * A).PosDef)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let T : ℕ := max 1 ⌈5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))⌉₊
    let rows : List (Fin d → ℝ) := List.ofFn fun i : Fin n ↦ A i
    let Q : Matrix (Fin d) (Fin d) ℝ := streamingOutput rows T
    1 ≤ T ∧
    (T : ℝ) ≤ 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) + 2 ∧
    (∀ t ≤ T, (streamingRun rows t).spaceWords ≤ (T + 2) * (d * d) + 2) ∧
    (∀ t < T, streamingRowOps (streamingRun rows t) ≤
      (2 * T + 3) * (d * d) + 2 * T * d + T + 2) ∧
    Q.PosDef ∧ IsApproxJohnEllipsoid A ε Q := by
  intro T rows Q
  have hT1 : 1 ≤ T := le_max_left 1 _
  have hT_ge : 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ (T : ℝ) := by
    have h1 := Nat.le_ceil (5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)))
    have h2 : (⌈5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))⌉₊ : ℝ) ≤ (T : ℝ) := by
      dsimp only [T]
      exact_mod_cast le_max_right 1 ⌈5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))⌉₊
    exact le_trans h1 h2
  have hT_le : (T : ℝ) ≤ 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) + 2 := by
    have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / (d : ℝ)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hnd : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
      have h1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hnd
      have h2 : 2 * (n : ℝ) / (d : ℝ) = 2 * ((n : ℝ) / (d : ℝ)) := by ring
      exact Real.log_nonneg (by linarith)
    have harg_nn : 0 ≤ 5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) := by positivity
    have hceil_lt := Nat.ceil_lt_add_one harg_nn
    have hmax : (T : ℝ) ≤ max (1 : ℝ) (⌈5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))⌉₊ : ℝ) := by
      dsimp only [T]; exact_mod_cast le_refl _
    exact le_trans hmax (max_le (by linarith) (by linarith))
  have hspace : ∀ t ≤ T, (streamingRun rows t).spaceWords ≤ (T + 2) * (d * d) + 2 := by
    intro t ht
    unfold StreamingState.spaceWords
    by_cases ht0 : t = 0
    · subst ht0
      simp only [streamingRun, streamingInit, List.length_nil]
      nlinarith
    · have hinv := streamingRun_invariant A t (by omega)
      have hlen : (streamingRun rows t).pastInv.length = t := by
        rw [hinv.2.2.2.1, List.length_ofFn]
      rw [hlen]
      nlinarith
  have hops : ∀ t < T, streamingRowOps (streamingRun rows t) ≤
      (2 * T + 3) * (d * d) + 2 * T * d + T + 2 := by
    intro t ht
    unfold streamingRowOps
    by_cases ht0 : t = 0
    · subst ht0
      simp only [streamingRun, streamingInit, ↓reduceIte]
      nlinarith
    · have hinv := streamingRun_invariant A t (by omega)
      have hne : (streamingRun rows t).pass ≠ 0 := by rw [hinv.1]; exact ht0
      have hlen : (streamingRun rows t).pastInv.length = t := by
        rw [hinv.2.2.2.1, List.length_ofFn]
      rw [ite_eq_right hne, hlen]
      have h1 : t * (d * d) ≤ T * (d * d) := Nat.mul_le_mul_right _ ht.le
      have h2 : t * d ≤ T * d := Nat.mul_le_mul_right _ ht.le
      nlinarith
  -- Correctness follows directly from `ccly2019_approx_fixed_point` with `η = 0`.
  have hccly := ccly2019_approx_fixed_point hd hdn hT1 hA hε0 hε1.le (le_refl 0) (by linarith)
    hT_ge (fun t ↦ exactCCLYWeights A t.val) (fun _ ↦ rfl) (fun t i ↦ ?_)
  · have hQ_eq : Q = ((1 + (0 : ℝ))⁻¹ / (T : ℝ)) •
        ∑ t : Fin T, weightedGram A (exactCCLYWeights A t.val) := by
      dsimp only [Q, streamingOutput]
      rw [(streamingRun_invariant A T hT1).2.2.2.2]
      simp
    rw [hQ_eq]
    exact ⟨hT1, hT_le, hspace, hops, hccly.1, hccly.2⟩
  · -- Show exact weight update matches `leverageScore` with `η = 0`.
    have hw_nn : ∀ k : ℕ, (∀ j, 0 ≤ exactCCLYWeights A k j) ∧
        (∀ j, A j ≠ 0 → 0 < exactCCLYWeights A k j) ∧
        (weightedGram A (exactCCLYWeights A k)).PosDef := by
      intro k
      induction k with
      | zero =>
        have hpos : ∀ j, 0 < exactCCLYWeights A 0 j := fun j ↦ by
          dsimp only [exactCCLYWeights]
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          positivity
        exact ⟨fun j ↦ (hpos j).le, fun j _ ↦ hpos j, posDef_weightedGram hA hpos⟩
      | succ k ihk =>
        obtain ⟨hnnk, hposk, hQk⟩ := ihk
        have hnn_s : ∀ j, 0 ≤ exactCCLYWeights A (k + 1) j := fun j ↦
          mul_nonneg (hnnk j) (by simpa using hQk.inv.posSemidef.dotProduct_mulVec_nonneg (A j))
        have hpos_s : ∀ j, A j ≠ 0 → 0 < exactCCLYWeights A (k + 1) j := fun j hAj ↦
          mul_pos (hposk j hAj)
            (by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hQk.inv).2 hAj)
        have hQs : (weightedGram A (exactCCLYWeights A (k + 1))).PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨?_, fun x hx ↦ ?_⟩
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, weightedGram_eq]
            simp [Matrix.mul_assoc]
          · have hAx_ne : A *ᵥ x ≠ 0 := by
              intro h0
              have hq : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = 0 := by
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h0,
                  dotProduct_zero]
              have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
              simp only [star_trivial] at hpos
              linarith
            obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (A *ᵥ x) i₀ ≠ 0 := by
              by_contra h; push Not at h; exact hAx_ne (funext h)
            have hAi₀ : A i₀ ≠ 0 := fun h0 ↦ hi₀ (by simp [Matrix.mulVec, h0])
            simp only [star_trivial, quadForm_weightedGram]
            exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn_s j) (sq_nonneg _))
              ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos_s i₀ hAi₀) (sq_pos_of_ne_zero hi₀)⟩
        exact ⟨hnn_s, hpos_s, hQs⟩
    have htau : leverageScore
        (Matrix.diagonal (fun j ↦ Real.sqrt (exactCCLYWeights A t.val j)) * A) i =
        exactCCLYWeights A (t.val + 1) i := by
      rw [leverageScore_weighted A (hw_nn t.val).1 i,
        Matrix.covariancePseudoInverse_of_posDef (hw_nn t.val).2.2]
      rfl
    rw [Fin.val_castSucc, htau]
    exact isApproxScalar_refl (le_refl 0) ((hw_nn (t.val + 1)).1 i)

end Papers.arxiv_2501_01801
