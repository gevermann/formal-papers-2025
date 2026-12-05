module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.CongestionModel
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Azuma

/-!
# Contracting-Drift Concentration Inequality

This module formalizes the contracting-drift Gaussian concentration inequality for all real $N
\ge \lambda$, together with counterexamples on the
configuration space `ConfigSpace 2 1 1` showing that the uniform tail bound fails when
$0 < N < \lambda$, under standard Lean axioms.

## Main declarations

* `lemGeneralRate`, `lemGeneralThreshold`, `measureReal_ge_pow_mul_add_div_sqrt_le_exp`.
* `exists_counterexample_lem_general_lt_lam`, `exists_counterexample_lem_general_of_lt_lam`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Lem:general}` (lines 473–534).

## Formalization Notes

In `\label{Lem:general}` (lines 476–486), $N$ is quantified over all $N > 0$, whereas the
comparison $x_t \le \bar{x}_t$ requires $1 - \lambda / N \ge 0$, i.e. $N \ge \lambda$. For
$0 < N < \lambda$, `exists_counterexample_lem_general_lt_lam` and
`exists_counterexample_lem_general_of_lt_lam` exhibit counterexamples on `ConfigSpace 2 1 1`, while
`measureReal_ge_pow_mul_add_div_sqrt_le_exp` proves the sharp bound for all $N \ge \lambda$.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_06071

/-! ### 3. Contracting-Drift Concentration (`Lem:general`) and $0 < N < \lambda$ Counterexample -/

/-- Explicit Gaussian tail rate $c(\lambda, C) = \lambda / (8 C^2 (1 + 1 / \lambda)^2)$ for the
contracting-drift concentration inequality. -/
noncomputable def lemGeneralRate (lam C : ℝ) : ℝ :=
  lam / (8 * (C * (1 + 1 / lam)) ^ 2)

/-- Explicit threshold $R_0(\lambda, C) = 2 C (1 + 1 / \lambda) / \sqrt{\lambda}$ for the
contracting-drift concentration inequality. -/
noncomputable def lemGeneralThreshold (lam C : ℝ) : ℝ :=
  2 * C * (1 + 1 / lam) / Real.sqrt lam

/-- Strict positivity of `lemGeneralRate` for $\lambda, C > 0$. -/
lemma lemGeneralRate_pos {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    0 < lemGeneralRate lam C := by
  unfold lemGeneralRate; positivity

/-- Strict positivity of `lemGeneralThreshold` for $\lambda, C > 0$. -/
lemma lemGeneralThreshold_pos {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    0 < lemGeneralThreshold lam C := by
  unfold lemGeneralThreshold; positivity

private noncomputable def linearizeRec {Ω : Type*} (α : ℝ) (X₀ : Ω → ℝ) (M : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => X₀
  | s + 1 => fun ω ↦ α * linearizeRec α X₀ M s ω + M s ω

private lemma linearizeRec_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (α : ℝ) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    {M : ℕ → Ω → ℝ} (hM : ∀ s, StronglyMeasurable[ℱ (s + 1)] (M s)) (s : ℕ) :
    StronglyMeasurable[ℱ s] (linearizeRec α X₀ M s) := by
  induction s with
  | zero => exact hX₀
  | succ s ih => exact ((ih.mono (ℱ.mono (Nat.le_succ s))).const_mul α).add (hM s)

private lemma linearizeRec_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (α : ℝ) {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ μ) {M : ℕ → Ω → ℝ}
    (hM : ∀ s, Integrable (M s) μ) (s : ℕ) :
    Integrable (linearizeRec α X₀ M s) μ := by
  induction s with
  | zero => exact hX₀
  | succ s ih => exact (ih.const_mul α).add (hM s)

/-- Repaired contracting-drift concentration inequality: for
$\lambda, C > 0$ and every real $N \ge \lambda$, if
$X_{s+1} \le (1 - \lambda / N) X_s + M_{s+1}$ with $|M_{s+1}| \le C / N$ and
$|\mathbb{E}[M_{s+1} \mid \mathcal{F}_s]| \le C / N^2$ almost surely for all $s < t$, then for all
$R \ge \mathrm{lemGeneralThreshold}(\lambda, C)$,
$\mathbb{P}(X_t \ge (1 - \lambda / N)^t X_0 + R / \sqrt{N}) \le
\exp(-\mathrm{lemGeneralRate}(\lambda, C) R^2)$. -/
theorem measureReal_ge_pow_mul_add_div_sqrt_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {lam C N : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hN : lam ≤ N)
    {X M : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) (hX_int : ∀ s, Integrable (X s) μ)
    (hM_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (M (s + 1)))
    (hM_int : ∀ s, Integrable (M (s + 1)) μ)
    (t : ℕ)
    (hrec : ∀ s < t, ∀ᵐ ω ∂μ, X (s + 1) ω ≤ (1 - lam / N) * X s ω + M (s + 1) ω)
    (hbdd : ∀ s < t, ∀ᵐ ω ∂μ, |M (s + 1) ω| ≤ C / N)
    (hdrift : ∀ s < t, ∀ᵐ ω ∂μ, |μ[M (s + 1) | ℱ s] ω| ≤ C / N ^ 2)
    {R : ℝ} (hR : lemGeneralThreshold lam C ≤ R) :
    μ.real {ω | (1 - lam / N) ^ t * X 0 ω + R / Real.sqrt N ≤ X t ω} ≤
      Real.exp (-lemGeneralRate lam C * R ^ 2) := by
  have hN_pos : 0 < N := lt_of_lt_of_le hlam hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hR_pos : 0 < R := lt_of_lt_of_le (lemGeneralThreshold_pos hlam hC) hR
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hemp : {ω | (1 - lam / N) ^ 0 * X 0 ω + R / Real.sqrt N ≤ X 0 ω} = ∅ := by
      ext ω; simp only [pow_zero, one_mul, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have : 0 < R / Real.sqrt N := div_pos hR_pos hsqrtN_pos
      linarith
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  · rcases eq_or_lt_of_le hN with rfl | hlam_lt
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
      have hae : ∀ᵐ ω ∂μ, X (s + 1) ω ≤ C / lam := by
        filter_upwards [hrec s (Nat.lt_succ_self s), hbdd s (Nat.lt_succ_self s)] with ω h1 h2
        rw [div_self hlam.ne', sub_self, zero_mul, zero_add] at h1
        exact h1.trans ((le_abs_self _).trans h2)
      have hstrict : C / lam < R / Real.sqrt lam := by
        have hth : C / lam < lemGeneralThreshold lam C / Real.sqrt lam := by
          unfold lemGeneralThreshold
          rw [div_div, ← sq, Real.sq_sqrt hlam.le]
          have : 0 < C / lam + 2 * C / lam ^ 2 := by positivity
          have heq : 2 * C * (1 + 1 / lam) / lam - C / lam = C / lam + 2 * C / lam ^ 2 := by
            field_simp [hlam.ne']; ring
          linarith
        exact lt_of_lt_of_le hth (div_le_div_of_nonneg_right hR (Real.sqrt_pos.mpr hlam).le)
      have hnull : μ {ω | (1 - lam / lam) ^ (s + 1) * X 0 ω + R / Real.sqrt lam ≤ X (s + 1) ω} =
          0 := measure_mono_null (fun ω hω ↦ by
            simp only [Set.mem_ofPred_eq, div_self hlam.ne', sub_self,
              zero_pow (Nat.succ_ne_zero s), zero_mul, zero_add] at hω ⊢
            linarith) (ae_iff.mp (hae.mono fun _ h ↦ h))
      rw [Measure.real, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
    · let α : ℝ := 1 - lam / N
      have hα_pos : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one hN_pos]; exact hlam_lt
      have hα_lt : α < 1 := by dsimp only [α]; linarith [div_pos hlam hN_pos]
      let Mt : ℕ → Ω → ℝ := fun s ω ↦ if s < t then M (s + 1) ω else 0
      have hMt_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Mt s) := fun s ↦ by
        by_cases hs : s < t
        · simpa [Mt, hs] using hM_meas s
        · simp [Mt, hs, stronglyMeasurable_const]
      have hMt_int : ∀ s, Integrable (Mt s) μ := fun s ↦ by
        by_cases hs : s < t
        · simpa [Mt, hs] using hM_int s
        · simp [Mt, hs]
      let Xbar := linearizeRec α (X 0) Mt
      have hle_bar : ∀ s ≤ t, ∀ᵐ ω ∂μ, X s ω ≤ Xbar s ω := by
        intro s hs
        induction s with
        | zero => exact Eventually.of_forall fun _ ↦ le_rfl
        | succ s ih =>
          have hst : s < t := Nat.lt_of_succ_le hs
          filter_upwards [ih hst.le, hrec s hst] with ω h1 h2
          calc X (s + 1) ω ≤ α * X s ω + M (s + 1) ω := h2
            _ ≤ α * Xbar s ω + Mt s ω := by
              change _ ≤ α * Xbar s ω + (if s < t then M (s + 1) ω else 0)
              rw [ite_eq_left hst]
              linarith [mul_le_mul_of_nonneg_left h1 hα_pos.le]
      let shift : ℝ := C / (N * lam)
      let Z : ℕ → Ω → ℝ := fun s ω ↦ (α ^ s)⁻¹ * (Xbar s ω - shift)
      have hZ_step : ∀ s ω, Z (s + 1) ω - Z s ω =
          (α ^ (s + 1))⁻¹ * (Mt s ω - (1 - α) * shift) := fun s ω ↦ by
        have hstep_bar : Xbar (s + 1) ω = α * Xbar s ω + Mt s ω := rfl
        dsimp only [Z]
        rw [hstep_bar, pow_succ, mul_inv]
        have hα0 : α ≠ 0 := hα_pos.ne'
        field_simp [hα0, pow_ne_zero s hα0]; ring
      have h1mα_shift : (1 - α) * shift = C / N ^ 2 := by
        dsimp only [α, shift]; field_simp [hN_pos.ne', hlam.ne']; ring
      have hZ_adp : StronglyAdapted ℱ Z := fun s ↦
        (((linearizeRec_stronglyAdapted α (hX_adp 0) hMt_meas s).sub
          stronglyMeasurable_const).const_mul (α ^ s)⁻¹)
      have hZ_int : ∀ s, Integrable (Z s) μ := fun s ↦
        ((linearizeRec_integrable α (hX_int 0) hMt_int s).sub (integrable_const _)).const_mul _
      have hZ_super : Supermartingale Z ℱ μ :=
        supermartingale_nat hZ_adp hZ_int fun s ↦ by
          have hdiff : Z (s + 1) - Z s =
              (α ^ (s + 1))⁻¹ • (Mt s - fun _ ↦ C / N ^ 2) := by
            ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hZ_step, h1mα_shift]
          have hce_le : μ[Z (s + 1) - Z s | ℱ s] ≤ᵐ[μ] 0 := by
            rw [hdiff]
            have hce_mt : μ[Mt s - fun _ ↦ C / N ^ 2 | ℱ s] ≤ᵐ[μ] 0 := by
              by_cases hs : s < t
              · filter_upwards [condExp_sub (hMt_int s) (integrable_const (C / N ^ 2)) (ℱ s),
                  hdrift s hs] with ω h1 h3
                rw [Pi.zero_apply, h1, Pi.sub_apply, condExp_const (ℱ.le s) (C / N ^ 2)]
                have hmt_eq : μ[Mt s | ℱ s] = μ[M (s + 1) | ℱ s] := by
                  congr 1; ext ω'; simp [Mt, hs]
                rw [hmt_eq]; linarith [(abs_le.mp h3).2]
              · have hmt0 : Mt s = 0 := by ext ω'; simp [Mt, hs]
                filter_upwards [condExp_sub (hMt_int s) (integrable_const (C / N ^ 2)) (ℱ s)]
                  with ω h1
                rw [Pi.zero_apply, h1, Pi.sub_apply, hmt0, condExp_zero, Pi.zero_apply,
                  condExp_const (ℱ.le s) (C / N ^ 2)]
                have : 0 ≤ C / N ^ 2 := by positivity
                linarith
            filter_upwards [condExp_smul ((α ^ (s + 1))⁻¹)
              (Mt s - fun _ ↦ C / N ^ 2) (ℱ s), hce_mt] with ω h1 h2
            rw [h1, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
          rw [← condExp_of_stronglyMeasurable (ℱ.le s) (hZ_adp s) (hZ_int s)]
          filter_upwards [condExp_sub (hZ_int (s + 1)) (hZ_int s) (ℱ s), hce_le] with ω h1 h3
          simp only [Pi.sub_apply, Pi.zero_apply] at h1 h3; linarith
      let B : ℝ := C * (1 + 1 / lam)
      have hB_pos : 0 < B := by positivity
      let b : ℕ → ℝ≥0 := fun s ↦ ⟨(α ^ (s + 1))⁻¹ * (B / N), by positivity⟩
      have hZ_bdd : ∀ s < t, ∀ᵐ ω ∂μ, |Z (s + 1) ω - Z s ω| ≤ (b s : ℝ) := fun s hs ↦ by
        filter_upwards [hbdd s hs] with ω hω
        rw [hZ_step, h1mα_shift, abs_mul, abs_of_pos (by positivity)]
        change _ ≤ (α ^ (s + 1))⁻¹ * (B / N)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hMt_eq : Mt s ω = M (s + 1) ω := by simp [Mt, hs]
        rw [hMt_eq]
        have hCN2 : C / N ^ 2 ≤ (C / lam) / N := by
          rw [sq, div_mul_eq_div_div]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left hC.le hlam hN) hN_pos.le
        have hCN2_pos : 0 < C / N ^ 2 := div_pos hC (sq_pos_of_pos hN_pos)
        have htri : |M (s + 1) ω - C / N ^ 2| ≤ |M (s + 1) ω| + C / N ^ 2 :=
          (abs_sub _ _).trans (by rw [abs_of_pos hCN2_pos])
        have hsum_B : C / N + (C / lam) / N = B / N := by dsimp only [B]; ring
        linarith
      let ε : ℝ := (α ^ t)⁻¹ * (R / (2 * Real.sqrt N))
      have hε_nn : 0 ≤ ε := by positivity
      have haz := hZ_super.measureReal_sub_ge_le_exp (b := b) t hZ_bdd hε_nn
      have hshift_le : (1 - α ^ t) * shift ≤ R / (2 * Real.sqrt N) := by
        have h1 : (1 - α ^ t) * shift ≤ shift :=
          mul_le_of_le_one_left (by positivity) (by linarith [pow_pos hα_pos t])
        have h2 : shift * Real.sqrt N ≤ R / 2 := by
          have hsqrt_le : Real.sqrt lam ≤ Real.sqrt N := Real.sqrt_le_sqrt hN
          have hN_ge : Real.sqrt lam * Real.sqrt N ≤ N := by
            calc Real.sqrt lam * Real.sqrt N ≤ Real.sqrt N * Real.sqrt N :=
                  mul_le_mul_of_nonneg_right hsqrt_le hsqrtN_pos.le
              _ = N := Real.mul_self_sqrt hN_pos.le
          have hsh : shift * Real.sqrt N ≤ C / (lam * Real.sqrt lam) := by
            dsimp only [shift]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hN_pos hlam)
              (mul_pos hlam (Real.sqrt_pos.mpr hlam))]
            calc C * Real.sqrt N * (lam * Real.sqrt lam) =
                  C * lam * (Real.sqrt lam * Real.sqrt N) := by ring
              _ ≤ C * lam * N := mul_le_mul_of_nonneg_left hN_ge (by positivity)
              _ = C * (N * lam) := by ring
          have hth : C / (lam * Real.sqrt lam) ≤ lemGeneralThreshold lam C / 2 := by
            unfold lemGeneralThreshold
            have : 0 < C / Real.sqrt lam := by positivity
            have heq : (2 * C * (1 + 1 / lam) / Real.sqrt lam) / 2 - C / (lam * Real.sqrt lam) =
                C / Real.sqrt lam := by field_simp [hlam.ne', (Real.sqrt_pos.mpr hlam).ne']; ring
            linarith
          linarith
        exact h1.trans ((le_div_iff₀' (by positivity)).mpr
          (by rw [mul_comm, ← mul_assoc]; linarith))
      have hmeas_le : μ.real {ω | α ^ t * X 0 ω + R / Real.sqrt N ≤ X t ω} ≤
          μ.real {ω | ε ≤ Z t ω - Z 0 ω} := by
        have hae_sub : ∀ᵐ ω ∂μ, α ^ t * X 0 ω + R / Real.sqrt N ≤ X t ω →
            ε ≤ Z t ω - Z 0 ω := by
          filter_upwards [hle_bar t le_rfl] with ω hbar hω
          have hbar' : α ^ t * X 0 ω + R / Real.sqrt N ≤ Xbar t ω := hω.trans hbar
          have hz_id : Xbar t ω - α ^ t * X 0 ω =
              α ^ t * (Z t ω - Z 0 ω) + (1 - α ^ t) * shift := by
            have h0_eq : Xbar 0 ω = X 0 ω := rfl
            dsimp only [Z]
            rw [h0_eq, pow_zero, inv_one, one_mul]
            have hαt : α ^ t ≠ 0 := pow_ne_zero t hα_pos.ne'
            field_simp [hαt]; ring
          have hge : R / (2 * Real.sqrt N) ≤ α ^ t * (Z t ω - Z 0 ω) := by
            have : R / Real.sqrt N = R / (2 * Real.sqrt N) + R / (2 * Real.sqrt N) := by ring
            linarith
          dsimp only [ε]
          calc (α ^ t)⁻¹ * (R / (2 * Real.sqrt N)) ≤
                (α ^ t)⁻¹ * (α ^ t * (Z t ω - Z 0 ω)) :=
              mul_le_mul_of_nonneg_left hge (by positivity)
            _ = Z t ω - Z 0 ω := inv_mul_cancel_left₀ (pow_ne_zero t hα_pos.ne') _
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
      refine hmeas_le.trans (haz.trans ?_)
      rw [Real.exp_le_exp]
      have hsum_sq : ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2 ≤
          (B ^ 2 / (lam * N)) * ((α ^ 2)⁻¹) ^ t := by
        let r : ℝ := (α ^ 2)⁻¹
        have hgeom : ∑ s ∈ Finset.range t, r ^ (s + 1) ≤ r ^ t / (1 - α ^ 2) := by
          have h1 : (r - 1) * ∑ s ∈ Finset.range t, r ^ (s + 1) = r * (r ^ t - 1) := by
            calc (r - 1) * ∑ s ∈ Finset.range t, r ^ (s + 1)
                = r * ((∑ s ∈ Finset.range t, r ^ s) * (r - 1)) := by
                  simp_rw [pow_succ']; rw [← Finset.mul_sum]; ring
              _ = r * (r ^ t - 1) := by rw [geom_sum_mul r t]
          have hr_sub : r - 1 = (1 - α ^ 2) * r := by
            dsimp only [r]; field_simp [hα_pos.ne']
          have h1mα2_pos : 0 < 1 - α ^ 2 := by nlinarith
          have hr_pos : 0 < r := by positivity
          rw [hr_sub] at h1
          have h2 : (1 - α ^ 2) * ∑ s ∈ Finset.range t, r ^ (s + 1) = r ^ t - 1 :=
            mul_left_cancel₀ hr_pos.ne' (by linarith)
          rw [le_div_iff₀ h1mα2_pos]; linarith
        have h1mα2_ge : lam / N ≤ 1 - α ^ 2 := by
          have : 1 - α ^ 2 = (lam / N) * (1 + α) := by dsimp only [α]; ring
          rw [this]; exact le_mul_of_one_le_right (by positivity) (by linarith)
        have hb_eq : ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2 =
            (B ^ 2 / N ^ 2) * ∑ s ∈ Finset.range t, r ^ (s + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          change ((α ^ (s + 1))⁻¹ * (B / N)) ^ 2 = (B ^ 2 / N ^ 2) * r ^ (s + 1)
          dsimp only [r]; rw [mul_pow, div_pow, inv_pow, ← pow_mul, mul_comm (s + 1) 2, pow_mul,
            inv_pow]
          ring
        rw [hb_eq]
        calc (B ^ 2 / N ^ 2) * ∑ s ∈ Finset.range t, r ^ (s + 1)
            ≤ (B ^ 2 / N ^ 2) * (r ^ t / (1 - α ^ 2)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ (B ^ 2 / N ^ 2) * (r ^ t / (lam / N)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (div_pos hlam hN_pos) h1mα2_ge)
                (by positivity)
          _ = (B ^ 2 / (lam * N)) * r ^ t := by field_simp [hN_pos.ne', hlam.ne']
      have hV_pos : 0 < 2 * ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2 := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
        refine mul_pos two_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, by simp, ?_⟩)
        change 0 < ((α ^ 1)⁻¹ * (B / N)) ^ 2; positivity
      have hexp_eq : -ε ^ 2 / (2 * ((B ^ 2 / (lam * N)) * ((α ^ 2)⁻¹) ^ t)) =
          -lemGeneralRate lam C * R ^ 2 := by
        dsimp only [ε, lemGeneralRate, B]
        have hα0 : α ≠ 0 := hα_pos.ne'
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hN_pos.le, inv_pow, inv_pow, ← pow_mul,
          ← pow_mul, mul_comm t 2]
        field_simp [hN_pos.ne', hlam.ne', hC.ne', pow_ne_zero (2 * t) hα0]
        ring
      rw [← hexp_eq, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hV_pos
        (mul_le_mul_of_nonneg_left hsum_sq two_pos.le)

/-- Counterexample on the genuine configuration carrier `ConfigSpace 2 1 1` showing that in
`\label{Lem:general}`, allowing $0 < N < \lambda$ violates the uniform Gaussian tail bound even for
a single fixed deterministic process ($X_0 = -1$, $X_{s+1} = 0$, $M_{s+1} = 0$) at $t = 2$. -/
theorem exists_counterexample_lem_general_lt_lam {lam C c R₀ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hc : 0 < c) (hR₀ : 0 < R₀) :
    ∃ (μ : Measure (ConfigSpace 2 1 1)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ConfigSpace 2 1 1)))
      (X M : ℕ → ConfigSpace 2 1 1 → ℝ),
      StronglyAdapted ℱ X ∧ (∀ s, Integrable (X s) μ) ∧
      (∀ s, StronglyMeasurable[ℱ (s + 1)] (M (s + 1))) ∧ (∀ s, Integrable (M (s + 1)) μ) ∧
      (∀ N : ℝ, 0 < N → N < lam → ∀ s : ℕ,
        (∀ᵐ ω ∂μ, X (s + 1) ω ≤ (1 - lam / N) * X s ω + M (s + 1) ω) ∧
        (∀ᵐ ω ∂μ, |M (s + 1) ω| ≤ C / N) ∧
        (∀ᵐ ω ∂μ, |μ[M (s + 1) | ℱ s] ω| ≤ C / N ^ 2)) ∧
      ∃ N : ℝ, 0 < N ∧ N < lam ∧ ∃ R : ℝ, R₀ ≤ R ∧ ∃ t : ℕ,
        Real.exp (-c * R ^ 2) <
          μ.real {ω | (1 - lam / N) ^ t * X 0 ω + R / Real.sqrt N ≤ X t ω} := by
  obtain ⟨σ₀⟩ := nonempty_configSpace_of_le (Q := 2) (n := 1) (κ := 1) (by omega)
  let μ : Measure (ConfigSpace 2 1 1) := Measure.dirac σ₀
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ConfigSpace 2 1 1)) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let X : ℕ → ConfigSpace 2 1 1 → ℝ := fun s _ ↦ if s = 0 then -1 else 0
  let M : ℕ → ConfigSpace 2 1 1 → ℝ := fun _ _ ↦ 0
  refine ⟨μ, hprob, ℱ, X, M, fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const _,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const _, ?_, ?_⟩
  · intro N hN0 hNlam s
    refine ⟨Eventually.of_forall fun _ ↦ ?_,
      Eventually.of_forall fun _ ↦ by simp only [M, abs_zero]; positivity,
      Eventually.of_forall fun ω ↦ by
        rw [show M (s + 1) = 0 from rfl, condExp_zero]
        simp only [Pi.zero_apply, abs_zero]; positivity⟩
    rcases s with _ | s
    · simp only [X, ↓reduceIte, Nat.succ_ne_zero, M, add_zero]
      have : 1 < lam / N := (one_lt_div hN0).mpr hNlam
      linarith
    · simp [X, M]
  · let R : ℝ := max R₀ (Real.sqrt (Real.log 2 / c))
    have hR_ge : R₀ ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR_ge
    let N₀ : ℝ := min (lam / 2) (min 1 (lam ^ 2 / (8 * R)))
    have hN₀_pos : 0 < N₀ := by positivity
    have hN₀_lt : N₀ < lam := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨N₀, hN₀_pos, hN₀_lt, R, hR_ge, 2, ?_⟩
    have hN₀_le_half : N₀ ≤ lam / 2 := min_le_left _ _
    have hN₀_le_one : N₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hN₀_le_R : N₀ ≤ lam ^ 2 / (8 * R) := (min_le_right _ _).trans (min_le_right _ _)
    have hdiv_ge : lam / (2 * N₀) ≤ lam / N₀ - 1 := by
      have : 2 * N₀ ≤ lam := by linarith
      have h1 : lam / (2 * N₀) + 1 ≤ lam / N₀ := by
        rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) hN₀_pos]
        nlinarith
      linarith
    have hsq_gt : R / Real.sqrt N₀ < (1 - lam / N₀) ^ 2 := by
      have hsqrt_ge : N₀ ≤ Real.sqrt N₀ := by
        calc N₀ = Real.sqrt N₀ * Real.sqrt N₀ := (Real.mul_self_sqrt hN₀_pos.le).symm
          _ ≤ 1 * Real.sqrt N₀ := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hN₀_le_one)
              (Real.sqrt_nonneg _)
          _ = Real.sqrt N₀ := one_mul _
      have h1 : R / Real.sqrt N₀ ≤ R / N₀ :=
        div_le_div_of_nonneg_left hR_pos.le hN₀_pos hsqrt_ge
      have h2 : R / N₀ < (lam / (2 * N₀)) ^ 2 := by
        rw [div_pow, mul_pow]
        have hRN : 8 * R * N₀ ≤ lam ^ 2 := (le_div_iff₀' (by positivity)).mp hN₀_le_R
        have hRN_mul : 8 * R * N₀ ^ 2 ≤ lam ^ 2 * N₀ := by
          calc 8 * R * N₀ ^ 2 = (8 * R * N₀) * N₀ := by ring
            _ ≤ lam ^ 2 * N₀ := mul_le_mul_of_nonneg_right hRN hN₀_pos.le
        have hRN2_pos : 0 < R * N₀ ^ 2 := mul_pos hR_pos (sq_pos_of_pos hN₀_pos)
        rw [div_lt_div_iff₀ hN₀_pos (by positivity)]
        linarith
      have h3 : (lam / (2 * N₀)) ^ 2 ≤ (1 - lam / N₀) ^ 2 := by
        have hpos_l : 0 ≤ lam / (2 * N₀) := by positivity
        nlinarith [hdiv_ge]
      exact (h1.trans_lt h2).trans_le h3
    have huniv : {ω : ConfigSpace 2 1 1 |
        (1 - lam / N₀) ^ 2 * X 0 ω + R / Real.sqrt N₀ ≤ X 2 ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, ↓reduceIte,
        OfNat.ofNat_ne_zero]
      linarith
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    have hR2_ge : Real.log 2 / c ≤ R ^ 2 := by
      have hge : Real.sqrt (Real.log 2 / c) ≤ R := le_max_right _ _
      calc Real.log 2 / c = (Real.sqrt (Real.log 2 / c)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) hc.le)).symm
        _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (Real.log 2 / c)]) hge
    have hexp_le : Real.exp (-c * R ^ 2) ≤ (2 : ℝ)⁻¹ := by
      have : -c * R ^ 2 ≤ -Real.log 2 := by
        have := (div_le_iff₀' hc).mp hR2_ge; linarith
      calc Real.exp (-c * R ^ 2) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr this
        _ = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log two_pos]
    linarith

/-- Pointwise-$N$ counterexample for any fixed $0 < N < \lambda$: for any candidate constants
$c, R_0 > 0$, there exists a deterministic process on `ConfigSpace 2 1 1` satisfying the
hypotheses of `\label{Lem:general}` at that $N$ while violating the tail bound at $t = 2$. -/
theorem exists_counterexample_lem_general_of_lt_lam {lam C N c R₀ : ℝ}
    (hC : 0 < C) (hN0 : 0 < N) (hNlam : N < lam) (hc : 0 < c) (hR₀ : 0 < R₀) :
    ∃ (μ : Measure (ConfigSpace 2 1 1)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ConfigSpace 2 1 1)))
      (X M : ℕ → ConfigSpace 2 1 1 → ℝ),
      StronglyAdapted ℱ X ∧ (∀ s, Integrable (X s) μ) ∧
      (∀ s, StronglyMeasurable[ℱ (s + 1)] (M (s + 1))) ∧ (∀ s, Integrable (M (s + 1)) μ) ∧
      (∀ s : ℕ,
        (∀ᵐ ω ∂μ, X (s + 1) ω ≤ (1 - lam / N) * X s ω + M (s + 1) ω) ∧
        (∀ᵐ ω ∂μ, |M (s + 1) ω| ≤ C / N) ∧
        (∀ᵐ ω ∂μ, |μ[M (s + 1) | ℱ s] ω| ≤ C / N ^ 2)) ∧
      ∃ R : ℝ, R₀ ≤ R ∧
        Real.exp (-c * R ^ 2) <
          μ.real {ω | (1 - lam / N) ^ 2 * X 0 ω + R / Real.sqrt N ≤ X 2 ω} := by
  obtain ⟨σ₀⟩ := nonempty_configSpace_of_le (Q := 2) (n := 1) (κ := 1) (by omega)
  let μ : Measure (ConfigSpace 2 1 1) := Measure.dirac σ₀
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ConfigSpace 2 1 1)) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let R : ℝ := max R₀ (Real.sqrt (Real.log 2 / c))
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR_ge
  have hgap : 0 < lam / N - 1 := sub_pos.mpr ((one_lt_div hN0).mpr hNlam)
  let K : ℝ := (R / Real.sqrt N) / (lam / N - 1) ^ 2 + 1
  let X : ℕ → ConfigSpace 2 1 1 → ℝ := fun s _ ↦ if s = 0 then -K else 0
  let M : ℕ → ConfigSpace 2 1 1 → ℝ := fun _ _ ↦ 0
  refine ⟨μ, hprob, ℱ, X, M, fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const _,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const _, ?_, R, hR_ge, ?_⟩
  · intro s
    refine ⟨Eventually.of_forall fun _ ↦ ?_,
      Eventually.of_forall fun _ ↦ by simp only [M, abs_zero]; positivity,
      Eventually.of_forall fun _ ↦ by
        rw [show M (s + 1) = 0 from rfl, condExp_zero]
        simp only [Pi.zero_apply, abs_zero]; positivity⟩
    rcases s with _ | s
    · simp only [X, ↓reduceIte, Nat.succ_ne_zero, M, add_zero]
      have hK_pos : 0 < K := by positivity
      nlinarith
    · simp [X, M]
  · have huniv : {ω : ConfigSpace 2 1 1 |
        (1 - lam / N) ^ 2 * X 0 ω + R / Real.sqrt N ≤ X 2 ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, ↓reduceIte,
        OfNat.ofNat_ne_zero]
      have hgap2 : (1 - lam / N) ^ 2 = (lam / N - 1) ^ 2 := by ring
      have hmul : (lam / N - 1) ^ 2 * K = R / Real.sqrt N + (lam / N - 1) ^ 2 := by
        dsimp only [K]; field_simp [(sq_pos_of_pos hgap).ne']
      have hgap2_pos : 0 < (lam / N - 1) ^ 2 := sq_pos_of_pos hgap
      rw [hgap2]; linarith
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    have hR2_ge : Real.log 2 / c ≤ R ^ 2 := by
      have hge : Real.sqrt (Real.log 2 / c) ≤ R := le_max_right _ _
      calc Real.log 2 / c = (Real.sqrt (Real.log 2 / c)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) hc.le)).symm
        _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (Real.log 2 / c)]) hge
    have hexp_le : Real.exp (-c * R ^ 2) ≤ (2 : ℝ)⁻¹ := by
      have : -c * R ^ 2 ≤ -Real.log 2 := by
        have := (div_le_iff₀' hc).mp hR2_ge; linarith
      calc Real.exp (-c * R ^ 2) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr this
        _ = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log two_pos]
    linarith


end Papers.arxiv_2502_06071
