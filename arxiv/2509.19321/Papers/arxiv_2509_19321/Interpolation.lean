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

public import PaperLib.Analysis.Vilenkin.MartingaleHardy.FejerMaximal
public import Papers.arxiv_2509_19321.Defs
public import Papers.arxiv_2509_19321.Prelims

/-!
# Fejér Maximal Bound, Marcinkiewicz Interpolation, and Almost-Everywhere Convergence

This module formalizes the interpolation and convergence machinery from Sections 1 and 2 of
Giorgi Tutberidze, *Maximal operators of $T$ means with respect to the Vilenkin system*
(`arXiv:2509.19321v1`), using only standard Lean axioms:

- Weisz's $(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$ bound for the Vilenkin--Fejér maximal
  operator (`theoremW1_weisz`, Theorem W1), using the canonical `Vilenkin.eWeakLpNorm`.
- Explicit $\mathbb{C}$-linear, $\sigma$-linear counterexample
  (`proposition2_unlocalized_counterexample`) refuting the literal statement of Proposition 2,
  which omits an $(L_\infty, L_\infty)$ hypothesis.
- $L^1(G_m)$ convergence of radix partial sums $S_{M_N} f \to f$
  (`tendsto_integral_norm_partialSum_radix_sub`), proved via the Vilenkin Hilbert basis.
- Repaired Marcinkiewicz interpolation theorem (`proposition2_weisz`, Weisz) for sublinear
  operators bounded from $H_p(G_m)$ to $\mathrm{weak}\text{-}L_p(G_m)$ and $L_\infty(G_m)$ to
  $L_\infty(G_m)$, proved via a stopping-time Calderón--Zygmund decomposition.
- Marcinkiewicz--Zygmund density principle (`ae_tendsto_of_weakTypeOneOne`) deducing
  almost-everywhere convergence on $L^1(G_m)$ from a weak-$(1,1)$ maximal estimate.

## Main declarations

- `Papers.arxiv_2509_19321.theoremW1_weisz`
- `Papers.arxiv_2509_19321.proposition2_unlocalized_counterexample`
- `Papers.arxiv_2509_19321.tendsto_integral_norm_partialSum_radix_sub`
- `Papers.arxiv_2509_19321.proposition2_weisz`
- `Papers.arxiv_2509_19321.ae_tendsto_of_weakTypeOneOne`

## Source correspondence

Corresponds to `G.Tuttberidze.tex` (`arXiv:2509.19321v1`):
- Section 1 (`Introduction`, lines 64--65): Theorem W1 (`theoremW1_weisz`).
- Section 2 (`Preliminaries`, lines 259--269): Proposition 2 (`\label{prop2}`, disproof
  `proposition2_unlocalized_counterexample` and sharp repair `proposition2_weisz`).
- Density machinery used in Section 3: `tendsto_integral_norm_partialSum_radix_sub` and
  `ae_tendsto_of_weakTypeOneOne`.

## Formalization notes

Proposition 2 (`\label{prop2}`, lines 259--269) omits the $(L_\infty, L_\infty)$ boundedness
hypothesis present in Weisz's martingale interpolation theorem; without it the conclusion is false
even for a rank-one $\sigma$-linear operator (`proposition2_unlocalized_counterexample`). Adding
the $(L_\infty, L_\infty)$ bound restores the weak-$(1,1)$ conclusion (`proposition2_weisz`).
-/

public section

open Filter MeasureTheory Set PaperLib.Vilenkin
open Vilenkin hiding eWeakLpNorm
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_19321

/-! ### Section 1: Theorem W1 -/

/-- Theorem W1 (Weisz): on a bounded Vilenkin group `G_m`, the Fejér maximal operator `σ^*` is
bounded from `H_{1/2}(G_m)` to `weak-L_{1/2}(G_m)`. -/
theorem theoremW1_weisz {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f :=
  Vilenkin.fejerMaximal_weakLp_half_le hm hbdd

/-! ### Section 2: Counterexample to the literal Proposition 2 without an $L_\infty$ bound -/

private noncomputable def counterexampleWeight (m : ℕ → ℕ) (p : ℝ) (x : Group m) : ℂ := by
  classical
  exact if hx : x = 0 then 0
    else (((radix m (Nat.find (Function.ne_iff.1 hx)) : ℝ) ^ (1 / p) : ℝ) : ℂ)

private lemma norm_counterexampleWeight_of_ne_zero {m : ℕ → ℕ} (p : ℝ) {x : Group m}
    (hx : x ≠ 0) :
    ‖counterexampleWeight m p x‖ = (radix m (Nat.find (Function.ne_iff.1 hx)) : ℝ) ^ (1 / p) := by
  classical
  unfold counterexampleWeight
  split_ifs with h
  · exact absurd h hx
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

private lemma tendsto_inv_two_pow_ennreal :
    Tendsto (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
  have heq : (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹) = fun N : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ N := by
    ext N; rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  rw [heq]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 (by norm_num))

private lemma haarMeasure_singleton_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    haarMeasure m hm ({0} : Set (Group m)) = 0 := by
  refine le_antisymm (ge_of_tendsto tendsto_inv_two_pow_ennreal (Eventually.of_forall fun N ↦ ?_))
    bot_le
  have hsub : ({0} : Set (Group m)) ⊆ zeroCylinder m N := fun x hx ↦ by
    rw [Set.mem_singleton_iff.1 hx, mem_zeroCylinder_iff]; intro _ _; rfl
  exact (measure_mono hsub).trans <| (haarMeasure_zeroCylinder hm N).trans_le <|
    ENNReal.inv_le_inv.2 (Nat.cast_le.2 (two_pow_le_radix hm N))

private lemma eWeakLpNorm_counterexampleWeight_le_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp0 : 0 < p) :
    eWeakLpNorm m hm p (counterexampleWeight m p) ≤ 1 := by
  classical
  rw [eWeakLpNorm_def, Vilenkin.eWeakLpNorm_le_iff]
  intro t
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp
  · have htend : Tendsto (fun n : ℕ ↦ (radix m n : ℝ) ^ (1 / p)) atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.2 hp0)).comp
        (tendsto_natCast_atTop_atTop.comp (radix_strictMono hm).tendsto_atTop)
    have hex : ∃ n : ℕ, (t : ℝ) < (radix m n : ℝ) ^ (1 / p) :=
      (tendsto_atTop.1 htend ((t : ℝ) + 1)).exists.imp fun n hn ↦ by linarith
    let n₀ := Nat.find hex
    have hsub : {x : Group m | (t : ℝ≥0∞) < ‖counterexampleWeight m p x‖ₑ} ⊆
        zeroCylinder m n₀ := fun x hx ↦ by
      have hx0 : x ≠ 0 := by rintro rfl; simp [counterexampleWeight] at hx
      have htk : (t : ℝ) < (radix m (Nat.find (Function.ne_iff.1 hx0)) : ℝ) ^ (1 / p) := by
        rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_coe_nnreal, ← ofReal_norm,
          norm_counterexampleWeight_of_ne_zero p hx0] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg t)).1 hx
      rw [mem_zeroCylinder_iff]
      intro j hj; by_contra hxj
      exact Nat.find_min (Function.ne_iff.1 hx0) (lt_of_lt_of_le hj (Nat.find_min' hex htk)) hxj
    have ht_le : (t : ℝ≥0∞) ≤ (radix m n₀ : ℝ≥0∞) ^ (1 / p) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.2 hp0.le)]
      exact ENNReal.ofReal_le_ofReal (Nat.find_spec hex).le
    calc (t : ℝ≥0∞) * haarMeasure m hm {x | (t : ℝ≥0∞) < ‖counterexampleWeight m p x‖ₑ} ^ (1 / p)
        ≤ (t : ℝ≥0∞) * ((radix m n₀ : ℝ≥0∞)⁻¹) ^ (1 / p) := by
          rw [← haarMeasure_zeroCylinder hm n₀]
          exact mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub)
            (one_div_nonneg.2 hp0.le)) _
      _ ≤ (radix m n₀ : ℝ≥0∞) ^ (1 / p) * ((radix m n₀ : ℝ≥0∞) ^ (1 / p))⁻¹ := by
          rw [ENNReal.inv_rpow]; exact mul_le_mul_left ht_le _
      _ ≤ 1 := ENNReal.mul_inv_le_one _

private lemma enorm_zero_zero_le_eMartingaleHardyNorm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} {f : ℕ → Group m → ℂ} (hf : MemMartingaleHardy m hm p f) :
    ‖f 0 0‖ₑ ≤ eMartingaleHardyNorm m hm p f := by
  obtain ⟨hp0, hmart, _⟩ := (memMartingaleHardy_iff).1 hf
  have hf0 : ∀ x : Group m, f 0 x = f 0 0 := fun x ↦
    ((stronglyMeasurable_cylinderFiltration_iff_dependsOn m 0 (f 0)).1
      (hmart.stronglyMeasurable 0)) fun k hk ↦
        absurd (Finset.mem_range.1 (Finset.mem_coe.1 hk)) (Nat.not_lt_zero k)
  have hle : ‖f 0 0‖ₑ ^ p ≤ ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := by
    calc ‖f 0 0‖ₑ ^ p = ∫⁻ _ : Group m, ‖f 0 0‖ₑ ^ p ∂haarMeasure m hm := by simp
      _ ≤ ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
            (by rw [← hf0 x, martingaleMaximal_def]; exact le_iSup (fun n ↦ ‖f n x‖ₑ) 0) hp0.le
  have hrpow := ENNReal.rpow_le_rpow hle (one_div_nonneg.2 hp0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← eMartingaleHardyNorm_def] at hrpow

/-- Counterexample to literal Proposition 2: without an `(L_\infty, L_\infty)`
boundedness assumption, for every Vilenkin group `G_m` and every `0 < p < 1` there exists a
`\mathbb{C}`-linear and `\sigma`-linear operator bounded from `H_p(G_m)` to `weak-L_p(G_m)` that
fails to map `L^1(G_m)` into `weak-L_1(G_m)`. -/
theorem proposition2_unlocalized_counterexample {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ T : (ℕ → Group m → ℂ) → Group m → ℂ,
      (∀ f₁ f₂ x, T (fun n y ↦ f₁ n y + f₂ n y) x = T f₁ x + T f₂ x) ∧
      (∀ (c : ℂ) f x, T (fun n y ↦ c * f n y) x = c * T f x) ∧
      (∀ (F : ℕ → ℕ → Group m → ℂ), Summable (fun k ↦ F k 0 0) →
        ∀ x, T (fun n y ↦ ∑' k, F k n y) x = ∑' k, T (F k) x) ∧
      (∀ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f →
        eWeakLpNorm m hm p (T f) ≤ eMartingaleHardyNorm m hm p f) ∧
      ∃ f : Group m → ℂ, Integrable f (haarMeasure m hm) ∧
        (∫ x, ‖f x‖ ∂haarMeasure m hm) = 1 ∧
        eWeakLpNorm m hm 1 (T (fun n ↦ partialSum m hm (radix m n) f)) = ⊤ := by
  let g : Group m → ℂ := counterexampleWeight m p
  let T : (ℕ → Group m → ℂ) → Group m → ℂ := fun f x ↦ f 0 0 * g x
  refine ⟨T, fun f₁ f₂ x ↦ add_mul _ _ _, fun c f x ↦ mul_assoc _ _ _,
    fun F hF x ↦ (hF.tsum_mul_right (g x)).symm, ?_, fun _ ↦ 1, integrable_const 1, by simp, ?_⟩
  · intro f hf
    rw [eWeakLpNorm_def, show (fun x ↦ ‖T f x‖ₑ) = fun x ↦ ‖f 0 0‖ₑ * ‖g x‖ₑ by
      ext x; simp [T, eNorm_mul]]
    by_cases h0 : f 0 0 = 0
    · rw [Vilenkin.eWeakLpNorm_le_iff]; intro t
      simp [h0, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
    · calc Vilenkin.eWeakLpNorm m hm p (fun x ↦ ‖f 0 0‖ₑ * ‖g x‖ₑ)
          ≤ ‖f 0 0‖ₑ * Vilenkin.eWeakLpNorm m hm p (fun x ↦ ‖g x‖ₑ) :=
            Vilenkin.eWeakLpNorm_const_mul_le hm hp0 (nnNorm_pos.2 h0) _
        _ = ‖f 0 0‖ₑ * eWeakLpNorm m hm p g := by rw [eWeakLpNorm_def]
        _ ≤ ‖f 0 0‖ₑ * 1 := mul_le_mul_right (eWeakLpNorm_counterexampleWeight_le_one hm hp0) _
        _ ≤ eMartingaleHardyNorm m hm p f := by
            rw [mul_one]; exact enorm_zero_zero_le_eMartingaleHardyNorm hm hf
  · have hTeq : T (fun n ↦ partialSum m hm (radix m n) (fun _ ↦ (1 : ℂ))) = g := by
      ext x; dsimp only [T]; rw [partialSum_radix_const_one m hm 0 0, one_mul]
    rw [hTeq, eWeakLpNorm_def]
    refine ENNReal.eq_top_of_forall_nnreal_le fun C ↦ ?_
    have htend : Tendsto (fun n : ℕ ↦ (radix m n : ℝ) ^ (1 / p - 1) / 2) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.2 (one_lt_one_div hp0 hp1))).comp
        (tendsto_natCast_atTop_atTop.comp (radix_strictMono hm).tendsto_atTop)).atTop_div_const
        (by norm_num)
    obtain ⟨n, hn⟩ := (tendsto_atTop.1 htend (C : ℝ)).exists
    have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
    have hrad_pos : (0 : ℝ) < (radix m n : ℝ) := Nat.cast_pos.2 (radix_pos hmpos n)
    let t : ℝ≥0 := ⟨(radix m n : ℝ) ^ (1 / p) / 2, by positivity⟩
    have hsub : zeroCylinder m n \ ({0} : Set (Group m)) ⊆
        {x : Group m | (t : ℝ≥0∞) < ‖g x‖ₑ} := fun x hx ↦ by
      classical
      have hnk : n ≤ Nat.find (Function.ne_iff.1 hx.2) := by
        by_contra hlt
        exact Nat.find_spec (Function.ne_iff.1 hx.2)
          (mem_zeroCylinder_iff.1 hx.1 _ (not_le.1 hlt))
      rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_coe_nnreal, ← ofReal_norm,
        norm_counterexampleWeight_of_ne_zero p hx.2]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg t)).2 <|
        lt_of_lt_of_le (half_lt_self (Real.rpow_pos_of_pos hrad_pos _))
          (Real.rpow_le_rpow hrad_pos.le (Nat.cast_le.2 (radix_le_radix hmpos hnk))
            (one_div_nonneg.2 hp0.le))
    have hmeas : haarMeasure m hm (zeroCylinder m n \ ({0} : Set (Group m))) =
        (radix m n : ℝ≥0∞)⁻¹ := by
      rw [measure_sdiff_null (haarMeasure_singleton_zero hm), haarMeasure_zeroCylinder hm n]
    calc (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ((radix m n : ℝ) ^ (1 / p - 1) / 2) := ENNReal.ofReal_le_ofReal hn
      _ = (t : ℝ≥0∞) * (radix m n : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_inv_of_pos hrad_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (t : ℝ) = (radix m n : ℝ) ^ (1 / p) / 2 from rfl, Real.rpow_sub hrad_pos,
            Real.rpow_one]; ring
      _ ≤ (t : ℝ≥0∞) * haarMeasure m hm {x | (t : ℝ≥0∞) < ‖g x‖ₑ} ^ (1 / (1 : ℝ)) := by
          rw [div_one, ENNReal.rpow_one, ← hmeas]; exact mul_le_mul_right (measure_mono hsub) _
      _ ≤ Vilenkin.eWeakLpNorm m hm 1 (fun x ↦ ‖g x‖ₑ) := Vilenkin.le_eWeakLpNorm m hm 1 _ t

/-! ### Section 3: $L^1(G_m)$ convergence of radix partial sums -/

private lemma coeFn_finset_sum_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) :
    ((∑ k ∈ s, f k : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ k ∈ s, (f k : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx; simpa [Finset.sum_empty] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private lemma tendsto_integral_norm_partialSum_radix_sub_of_memLp_two {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) {f : Group m → ℂ} (hf : MemLp f 2 (haarMeasure m hm)) :
    Tendsto (fun N ↦ ∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂haarMeasure m hm)
      atTop (𝓝 0) := by
  let μ := haarMeasure m hm
  let F : Lp ℂ 2 μ := hf.toLp f
  have hF_ae : (F : Group m → ℂ) =ᵐ[μ] f := hf.coeFn_toLp
  let b := vilenkinHilbertBasis m hm
  have hnorm_zero :
      Tendsto (fun n : ℕ ↦ ‖(∑ k ∈ Finset.range n, b.repr F k • b k) - F‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (b.hasSum_repr F).tendsto_sum_nat
  have hbound : ∀ n : ℕ, ∫ x, ‖partialSum m hm n f x - f x‖ ∂μ ≤
      ‖(∑ k ∈ Finset.range n, b.repr F k • b k) - F‖ := fun n ↦ by
    let S : Lp ℂ 2 μ := ∑ k ∈ Finset.range n, b.repr F k • b k
    have hS_ae : (S : Group m → ℂ) =ᵐ[μ] partialSum m hm n f := by
      have hsm : ∀ k ∈ Finset.range n,
          ((b.repr F k • b k : Lp ℂ 2 μ) : Group m → ℂ) =ᵐ[μ]
            fun x ↦ b.repr F k * vilenkinFun m k x := fun k _ ↦ by
        have hbk : (b k : Group m → ℂ) =ᵐ[μ] vilenkinFun m k := by
          rw [show b k = vilenkinL2 m hm k from congrFun (coe_vilenkinHilbertBasis m hm) k]
          exact coeFn_vilenkinL2 m hm k
        filter_upwards [Lp.coeFn_smul (b.repr F k) (b k), hbk] with x hx hv
        simpa [Pi.smul_apply, smul_eq_mul, hv] using hx
      filter_upwards [coeFn_finset_sum_lp (Finset.range n) (fun k ↦ b.repr F k • b k),
        (eventually_all_finset (Finset.range n)).2 hsm] with x hx hxk
      rw [hx, partialSum_def]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hxk k hk, vilenkinHilbertBasis_repr_apply m hm F k, fourierCoeff_congr_ae hm hF_ae k]
    have hdiff_ae : ((S - F : Lp ℂ 2 μ) : Group m → ℂ) =ᵐ[μ]
        fun x ↦ partialSum m hm n f x - f x := by
      filter_upwards [Lp.coeFn_sub S F, hS_ae, hF_ae] with x hsub hS' hF'
      rw [hsub, Pi.sub_apply, hS', hF']
    have hint : Integrable (fun x ↦ partialSum m hm n f x - f x) μ :=
      (integrable_partialSum m hm n f).sub (hf.integrable one_le_two)
    have he1 : eLpNorm (fun x ↦ partialSum m hm n f x - f x) 1 μ ≤
        eLpNorm (S - F : Lp ℂ 2 μ) 2 μ := by
      rw [← eLpNorm_congr_ae hdiff_ae]
      exact eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    have h1_eq : ENNReal.ofReal (∫ x, ‖partialSum m hm n f x - f x‖ ∂μ) =
        eLpNorm (fun x ↦ partialSum m hm n f x - f x) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hint]
    rw [Lp.norm_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top (S - F))).1 (h1_eq ▸ he1)
  exact squeeze_zero (fun N ↦ integral_nonneg fun x ↦ norm_nonneg _)
    (fun N ↦ hbound (radix m N)) (hnorm_zero.comp (radix_strictMono hm).tendsto_atTop)

/-- For every integrable function `f : Group m → ℂ`, the radix partial sums `S_{M_N} f` converge
to `f` in `L^1(G_m)`. -/
theorem tendsto_integral_norm_partialSum_radix_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    Tendsto (fun N ↦ ∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂haarMeasure m hm)
      atTop (𝓝 0) := by
  let μ := haarMeasure m hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let trunc : ℕ → Group m → ℂ := fun M x ↦ if ‖f x‖ ≤ (M : ℝ) then f x else 0
  have htrunc_meas : ∀ M, AEStronglyMeasurable (trunc M) μ := fun M ↦
    ((Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_id measurable_const).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have htrunc_tend : Tendsto (fun M : ℕ ↦ ∫ x, ‖f x - trunc M x‖ ∂μ) atTop (𝓝 0) := by
    have hdom : ∀ M : ℕ, ∀ᵐ x ∂μ, ‖‖f x - trunc M x‖‖ ≤ ‖f x‖ := fun M ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [trunc]; split_ifs <;> simp
    have hpt : ∀ᵐ x ∂μ, Tendsto (fun M : ℕ ↦ ‖f x - trunc M x‖) atTop (𝓝 0) :=
      ae_of_all _ fun x ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖f x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M₀] with M hM
        simp [trunc, hM₀.trans (Nat.cast_le.2 hM)]
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun M ↦ (hf.aestronglyMeasurable.sub (htrunc_meas M)).norm) hf.norm hdom hpt
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 htrunc_tend (ε / 3) (by positivity)
  have hM_lt : ∫ x, ‖f x - trunc M x‖ ∂μ < ε / 3 := by
    have h := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  have htrunc_memLp : MemLp (trunc M) 2 μ :=
    MemLp.of_bound (htrunc_meas M) (M : ℝ) (ae_of_all _ fun x ↦ by
      dsimp only [trunc]
      split_ifs with h
      · exact h
      · simp)
  have htrunc_int : Integrable (trunc M) μ := htrunc_memLp.integrable one_le_two
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1
    (tendsto_integral_norm_partialSum_radix_sub_of_memLp_two hm htrunc_memLp)
    (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hN_lt : ∫ x, ‖partialSum m hm (radix m N) (trunc M) x - trunc M x‖ ∂μ < ε / 3 := by
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  have hpt_le : ∀ x, ‖partialSum m hm (radix m N) f x - f x‖ ≤
      ‖partialSum m hm (radix m N) (f - trunc M) x‖ +
        ‖partialSum m hm (radix m N) (trunc M) x - trunc M x‖ + ‖f x - trunc M x‖ := fun x ↦ by
    have hlin : partialSum m hm (radix m N) f x - f x =
        partialSum m hm (radix m N) (f - trunc M) x +
          (partialSum m hm (radix m N) (trunc M) x - trunc M x) - (f x - trunc M x) := by
      rw [partialSum_sub hm (radix m N) hf htrunc_int x]; ring
    rw [hlin]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hint_diff : Integrable (f - trunc M) μ := hf.sub htrunc_int
  have h1 : Integrable (fun x ↦ ‖partialSum m hm (radix m N) (f - trunc M) x‖) μ :=
    (integrable_partialSum m hm (radix m N) (f - trunc M)).norm
  have h2 : Integrable (fun x ↦ ‖partialSum m hm (radix m N) (trunc M) x - trunc M x‖) μ :=
    ((integrable_partialSum m hm (radix m N) (trunc M)).sub htrunc_int).norm
  have h3 : Integrable (fun x ↦ ‖f x - trunc M x‖) μ := hint_diff.norm
  have h12 : Integrable (fun x ↦ ‖partialSum m hm (radix m N) (f - trunc M) x‖ +
      ‖partialSum m hm (radix m N) (trunc M) x - trunc M x‖) μ := h1.add h2
  have hle_int : ∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂μ ≤
      (∫ x, ‖partialSum m hm (radix m N) (f - trunc M) x‖ ∂μ) +
        (∫ x, ‖partialSum m hm (radix m N) (trunc M) x - trunc M x‖ ∂μ) +
        (∫ x, ‖f x - trunc M x‖ ∂μ) := by
    calc ∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂μ
        ≤ ∫ x, (‖partialSum m hm (radix m N) (f - trunc M) x‖ +
            ‖partialSum m hm (radix m N) (trunc M) x - trunc M x‖ + ‖f x - trunc M x‖) ∂μ :=
          integral_mono (((integrable_partialSum m hm (radix m N) f).sub hf).norm)
            (h12.add h3) hpt_le
      _ = _ := by rw [integral_add h12 h3, integral_add h1 h2]
  have hcontr : ∫ x, ‖partialSum m hm (radix m N) (f - trunc M) x‖ ∂μ ≤
      ∫ x, ‖f x - trunc M x‖ ∂μ := by
    simpa only [Pi.sub_apply] using integral_norm_partialSum_radix_le hm N hint_diff
  linarith

/-! ### Section 4: Sharp repaired Proposition 2 (Marcinkiewicz interpolation on $G_m$) -/

private noncomputable def radixAvg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (u : Group m → ℝ)
    (k : ℕ) (x : Group m) : ℝ :=
  (radix m k : ℝ) * ∫ y in cylinder m k x, u y ∂haarMeasure m hm

private def stopSet (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (u : Group m → ℝ) (s : ℝ)
    (k : ℕ) : Set (Group m) :=
  {x | (∀ j < k, radixAvg m hm u j x ≤ s) ∧ s < radixAvg m hm u k x}

private lemma measurableSet_cylinderFiltration_of_cylinder_subset {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) (k : ℕ) {S : Set (Group m)} (hS : ∀ x ∈ S, cylinder m k x ⊆ S) :
    MeasurableSet[cylinderFiltration m k] S := by
  have : ∀ j, Countable (ZMod (m j)) := fun j ↦ by
    have : NeZero (m j) := ⟨by linarith [hm j]⟩; infer_instance
  rw [cylinderFiltration_def]
  refine ⟨(Finset.range k).restrict '' S, MeasurableSet.of_discrete, ?_⟩
  ext y; simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hS x hx (mem_cylinder_iff.2 fun j hj ↦
    (congrFun hxy ⟨j, Finset.mem_range.2 hj⟩).symm), fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma setIntegral_partialSum_radix_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm))
    {S : Set (Group m)} (hS : MeasurableSet[cylinderFiltration m k] S) :
    ∫ x in S, partialSum m hm (radix m k) f x ∂haarMeasure m hm =
      ∫ x in S, f x ∂haarMeasure m hm :=
  (setIntegral_congr_ae (cylinderFiltration_le m k S hS)
    ((condExp_cylinderFiltration_eq_partialSum_radix hm k hf).mono fun _ hx _ ↦ hx.symm)).trans
    (setIntegral_condExp (cylinderFiltration_le m k) hf hS)

private lemma partialSum_radix_ofReal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ)
    {u : Group m → ℝ} (hu : Integrable u (haarMeasure m hm)) (x : Group m) :
    partialSum m hm (radix m k) (fun y ↦ (u y : ℂ)) x = (radixAvg m hm u k x : ℂ) := by
  have hcu : Integrable (fun y ↦ (u y : ℂ)) (haarMeasure m hm) :=
    Complex.ofRealCLM.integrable_comp hu
  rw [partialSum_radix_eq_setAverage hm k hcu x]
  have hcomm := Complex.ofRealCLM.integral_comp_comm (hu.integrableOn (s := cylinder m k x))
  simpa [radixAvg] using congrArg ((radix m k : ℂ) * ·) hcomm

private lemma radixAvg_cyl {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (u : Group m → ℝ) (k : ℕ)
    {x y : Group m} (hy : y ∈ cylinder m k x) :
    radixAvg m hm u k y = radixAvg m hm u k x := by
  have heq : cylinder m k y = cylinder m k x := by
    ext z; simp only [mem_cylinder_iff]
    exact ⟨fun hz j hj ↦ (hz j hj).trans (hy j hj), fun hz j hj ↦ (hz j hj).trans (hy j hj).symm⟩
  simp [radixAvg, heq]

private lemma stopSet_cyl {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (u : Group m → ℝ) (s : ℝ) (k : ℕ) :
    ∀ x ∈ stopSet m hm u s k, cylinder m k x ⊆ stopSet m hm u s k := fun x hx _ hy ↦
  ⟨fun j hj ↦ (radixAvg_cyl hm u j (cylinder_anti hj.le x hy)).trans_le (hx.1 j hj),
    (radixAvg_cyl hm u k hy).symm ▸ hx.2⟩

private lemma stopSet_disj {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (u : Group m → ℝ) (s : ℝ) :
    Pairwise (Function.onFun Disjoint (stopSet m hm u s)) := fun i j hij ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_le_of_gt hxi.2 (hxj.1 i hlt)
  · exact not_le_of_gt hxj.2 (hxi.1 j hgt)

private lemma iUnion_stopSet {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (u : Group m → ℝ) (s : ℝ) :
    (⋃ k, stopSet m hm u s k) = {x | ∃ k, s < radixAvg m hm u k x} := by
  classical
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, stopSet]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.2⟩,
    fun hx ↦ ⟨Nat.find hx, fun j hj ↦ not_lt.1 (Nat.find_min hx hj), Nat.find_spec hx⟩⟩

private lemma doob_weakOneOne_nonneg {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {u : Group m → ℝ} (hu : Integrable u (haarMeasure m hm)) (hu0 : ∀ x, 0 ≤ u x) (s : ℝ) :
    ENNReal.ofReal s * haarMeasure m hm {x | ∃ k, s < radixAvg m hm u k x} ≤
      ENNReal.ofReal (∫ x, u x ∂haarMeasure m hm) := by
  let μ := haarMeasure m hm
  let Ω := stopSet m hm u s
  have hΩ_fil : ∀ k, MeasurableSet[cylinderFiltration m k] (Ω k) := fun k ↦
    measurableSet_cylinderFiltration_of_cylinder_subset hm k (stopSet_cyl hm u s k)
  have hΩ_meas : ∀ k, MeasurableSet (Ω k) := fun k ↦ cylinderFiltration_le m k _ (hΩ_fil k)
  have hterm : ∀ k, ENNReal.ofReal s * μ (Ω k) ≤ ∫⁻ x in Ω k, ENNReal.ofReal (u x) ∂μ := fun k ↦ by
    have hfn_int : Integrable (radixAvg m hm u k) μ := by
      have hre : radixAvg m hm u k =
          fun x ↦ (partialSum m hm (radix m k) (fun y ↦ (u y : ℂ)) x).re := by
        ext x; rw [partialSum_radix_ofReal hm k hu x, Complex.ofReal_re]
      rw [hre]; exact (integrable_partialSum m hm (radix m k) _).re
    have hset_eq : ∫ x in Ω k, radixAvg m hm u k x ∂μ = ∫ x in Ω k, u x ∂μ := by
      have hcu : Integrable (fun y ↦ (u y : ℂ)) μ := Complex.ofRealCLM.integrable_comp hu
      have hC := setIntegral_partialSum_radix_eq hm k hcu (hΩ_fil k)
      simp_rw [partialSum_radix_ofReal hm k hu] at hC
      have hL := Complex.ofRealCLM.integral_comp_comm (hfn_int.integrableOn (s := Ω k))
      have hR := Complex.ofRealCLM.integral_comp_comm (hu.integrableOn (s := Ω k))
      exact Complex.ofReal_injective (hL.symm.trans (hC.trans hR))
    calc ENNReal.ofReal s * μ (Ω k) = ∫⁻ _ in Ω k, ENNReal.ofReal s ∂μ :=
          (setLIntegral_const (Ω k) _).symm
      _ ≤ ∫⁻ x in Ω k, ENNReal.ofReal (radixAvg m hm u k x) ∂μ :=
          setLIntegral_mono' (hΩ_meas k) fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.2.le
      _ = ENNReal.ofReal (∫ x in Ω k, radixAvg m hm u k x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hfn_int.integrableOn
            (ae_of_all _ fun x ↦ mul_nonneg (Nat.cast_nonneg _)
              (setIntegral_nonneg (measurableSet_cylinder m k x) fun y _ ↦ hu0 y))).symm
      _ = ∫⁻ x in Ω k, ENNReal.ofReal (u x) ∂μ := by
          rw [hset_eq, ofReal_integral_eq_lintegral_ofReal hu.integrableOn (ae_of_all _ hu0)]
  calc ENNReal.ofReal s * μ {x | ∃ k, s < radixAvg m hm u k x}
      = ∑' k, ENNReal.ofReal s * μ (Ω k) := by
        rw [← iUnion_stopSet hm u s, measure_iUnion (stopSet_disj hm u s) hΩ_meas,
          ENNReal.tsum_mul_left]
    _ ≤ ∑' k, ∫⁻ x in Ω k, ENNReal.ofReal (u x) ∂μ := tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ k, Ω k, ENNReal.ofReal (u x) ∂μ :=
        (lintegral_iUnion hΩ_meas (stopSet_disj hm u s) _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (u x) ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, u x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hu0)).symm

private lemma lintegral_rpow_le_of_tail_bounds {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp0 : 0 < p) {M : Group m → ℝ≥0∞} (hM_meas : Measurable M)
    {Ω : Set (Group m)} (hΩ_meas : MeasurableSet Ω) {lam I : ℝ} (hlam : 0 < lam)
    (hzero : ∀ x ∉ Ω, M x = 0)
    (hΩ : haarMeasure m hm Ω ≤ ENNReal.ofReal I / ENNReal.ofReal lam)
    (htail : ∀ s : ℝ, 0 < s →
      haarMeasure m hm {x | ENNReal.ofReal s < M x} ≤
        2 * ENNReal.ofReal I / ENNReal.ofReal s) :
    ∫⁻ x, M x ^ p ∂haarMeasure m hm ≤
      (1 + ENNReal.ofReal (2 ^ (p + 1)) * (1 - ENNReal.ofReal (2 ^ (p - 1)))⁻¹) *
        ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I := by
  let μ := haarMeasure m hm
  have htop_null : μ {x | M x = ⊤} = 0 := by
    have hle : ∀ k : ℕ, μ {x | M x = ⊤} ≤ 2 * ENNReal.ofReal I * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
      intro k
      have hsub : {x | M x = ⊤} ⊆ {x | ENNReal.ofReal ((2 ^ k : ℕ) : ℝ) < M x} := fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢; rw [hx]; exact ENNReal.ofReal_lt_top
      exact (measure_mono hsub).trans <| (htail _ (by positivity)).trans_eq <| by
        rw [ENNReal.ofReal_natCast, div_eq_mul_inv]
    have htend : Tendsto (fun k : ℕ ↦ 2 * ENNReal.ofReal I * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul tendsto_inv_two_pow_ennreal
        (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le
  let A₀ : Set (Group m) := Ω ∩ {x | M x ≤ ENNReal.ofReal lam}
  let Ak : ℕ → Set (Group m) := fun k ↦
    {x | ENNReal.ofReal (2 ^ k * lam) < M x ∧ M x ≤ ENNReal.ofReal (2 ^ (k + 1) * lam)}
  have hA₀_meas : MeasurableSet A₀ := hΩ_meas.inter (measurableSet_le hM_meas measurable_const)
  have hAk_meas : ∀ k, MeasurableSet (Ak k) := fun k ↦
    (measurableSet_lt measurable_const hM_meas).inter (measurableSet_le hM_meas measurable_const)
  have hcover : ∀ x, M x ≠ 0 → M x ≠ ⊤ → x ∈ A₀ ∪ ⋃ k : ℕ, Ak k := fun x hx0 hxtop ↦ by
    by_cases hle : M x ≤ ENNReal.ofReal lam
    · exact Or.inl ⟨by by_contra hnot; exact hx0 (hzero x hnot), hle⟩
    · right; push Not at hle
      have hgt : lam < (M x).toReal := by
        simpa [ENNReal.toReal_ofReal hlam.le] using ENNReal.toReal_strict_mono hxtop hle
      have hex : ∃ k : ℕ, (M x).toReal ≤ 2 ^ (k + 1) * lam := by
        obtain ⟨k, hk⟩ := exists_nat_gt ((M x).toReal / lam)
        have h1 : (M x).toReal < (k : ℝ) * lam := (div_lt_iff₀ hlam).1 hk
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast le_trans Nat.lt_two_pow_self.le
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
        exact ⟨k, by nlinarith⟩
      classical
      let k₀ := Nat.find hex
      have hk_lt : 2 ^ k₀ * lam < (M x).toReal := by
        cases hk : k₀ with
        | zero => simpa using hgt
        | succ j => exact not_le.1 (Nat.find_min hex (by omega : j < Nat.find hex))
      have hof : ENNReal.ofReal (M x).toReal = M x := ENNReal.ofReal_toReal hxtop
      refine Set.mem_iUnion.2 ⟨k₀, ?_, ?_⟩
      · rw [← hof]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hk_lt
      · rw [← hof]; exact ENNReal.ofReal_le_ofReal (Nat.find_spec hex)
  have hbase : ∫⁻ x in A₀, M x ^ p ∂μ ≤ ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I := by
    calc ∫⁻ x in A₀, M x ^ p ∂μ ≤ ENNReal.ofReal lam ^ p * μ A₀ :=
          (setLIntegral_mono' hA₀_meas fun _ hx ↦ ENNReal.rpow_le_rpow hx.2 hp0.le).trans_eq
            (setLIntegral_const A₀ _)
      _ ≤ ENNReal.ofReal lam ^ p * (ENNReal.ofReal I / ENNReal.ofReal lam) :=
          mul_le_mul_right ((measure_mono Set.inter_subset_left).trans hΩ) _
      _ = ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I := by
          rw [ENNReal.ofReal_rpow_of_pos hlam, div_eq_mul_inv,
            ← ENNReal.ofReal_inv_of_pos hlam, mul_comm (ENNReal.ofReal I), ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), Real.rpow_sub hlam,
            Real.rpow_one, div_eq_mul_inv]
  have hshell : ∀ k : ℕ, ∫⁻ x in Ak k, M x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ (p + 1)) * ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I *
        ENNReal.ofReal (2 ^ (p - 1)) ^ k := fun k ↦ by
    have h2k : (0 : ℝ) < 2 ^ k * lam := by positivity
    have h2k1 : (0 : ℝ) < 2 ^ (k + 1) * lam := by positivity
    have hsub_k : Ak k ⊆ {x | ENNReal.ofReal (2 ^ k * lam) < M x} := fun _ hx ↦ hx.1
    calc ∫⁻ x in Ak k, M x ^ p ∂μ ≤ ENNReal.ofReal (2 ^ (k + 1) * lam) ^ p * μ (Ak k) :=
          (setLIntegral_mono' (hAk_meas k) fun _ hx ↦ ENNReal.rpow_le_rpow hx.2 hp0.le).trans_eq
            (setLIntegral_const (Ak k) _)
      _ ≤ ENNReal.ofReal (2 ^ (k + 1) * lam) ^ p *
            (2 * ENNReal.ofReal I / ENNReal.ofReal (2 ^ k * lam)) :=
          mul_le_mul_right ((measure_mono hsub_k).trans (htail _ h2k)) _
      _ = ENNReal.ofReal (2 ^ (p + 1)) * ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I *
            ENNReal.ofReal (2 ^ (p - 1)) ^ k := by
          rw [ENNReal.ofReal_rpow_of_pos h2k1, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos h2k,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
          have hL : ENNReal.ofReal ((2 ^ (k + 1) * lam) ^ p) *
                (ENNReal.ofReal 2 * ENNReal.ofReal I * ENNReal.ofReal (2 ^ k * lam)⁻¹) =
              ENNReal.ofReal ((2 ^ (k + 1) * lam) ^ p * 2 * (2 ^ k * lam)⁻¹) *
                ENNReal.ofReal I := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (Real.rpow_nonneg h2k1.le _)]; ring
          have hR : ENNReal.ofReal (2 ^ (p + 1)) * ENNReal.ofReal (lam ^ (p - 1)) *
                ENNReal.ofReal I * ENNReal.ofReal ((2 ^ (p - 1)) ^ k) =
              ENNReal.ofReal (2 ^ (p + 1) * lam ^ (p - 1) * (2 ^ (p - 1)) ^ k) *
                ENNReal.ofReal I := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]; ring
          rw [hL, hR]; congr 2
          rw [Real.mul_rpow (by positivity) hlam.le, pow_succ,
            Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2), mul_inv,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
            Real.rpow_sub hlam, Real.rpow_one,
            show (p - 1) * (k : ℝ) = (k : ℝ) * p - (k : ℝ) by ring,
            Real.rpow_sub (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, div_eq_mul_inv]; ring
  have hmain : ∫⁻ x, M x ^ p ∂μ = ∫⁻ x in A₀ ∪ ⋃ k, Ak k, M x ^ p ∂μ := by
    rw [← lintegral_indicator (hA₀_meas.union (MeasurableSet.iUnion hAk_meas))]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 htop_null] with x hx
    by_cases h0 : M x = 0
    · by_cases hm' : x ∈ A₀ ∪ ⋃ k, Ak k <;> simp [hm', h0, ENNReal.zero_rpow_of_pos hp0]
    · rw [Set.indicator_of_mem (hcover x h0 hx)]
  calc ∫⁻ x, M x ^ p ∂μ
      ≤ (∫⁻ x in A₀, M x ^ p ∂μ) + ∑' k, ∫⁻ x in Ak k, M x ^ p ∂μ :=
        hmain.le.trans ((lintegral_union_le _ _ _).trans
          (add_le_add_right (lintegral_iUnion_le _ _) _))
    _ ≤ ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I +
          ∑' k, ENNReal.ofReal (2 ^ (p + 1)) * ENNReal.ofReal (lam ^ (p - 1)) *
            ENNReal.ofReal I * ENNReal.ofReal (2 ^ (p - 1)) ^ k :=
        add_le_add hbase (tsum_le_tsum hshell)
    _ = (1 + ENNReal.ofReal (2 ^ (p + 1)) * (1 - ENNReal.ofReal (2 ^ (p - 1)))⁻¹) *
          ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring

private lemma cz_decomp_nonneg {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) {u : Group m → ℝ} (hu : Integrable u (haarMeasure m hm))
    (hu0 : ∀ x, 0 ≤ u x) {lam : ℝ} (hlam : 0 < lam)
    (hI_lt : ∫ x, u x ∂haarMeasure m hm < lam) :
    ∃ g b : Group m → ℂ,
      Integrable g (haarMeasure m hm) ∧ Integrable b (haarMeasure m hm) ∧
      (∀ x, (u x : ℂ) = g x + b x) ∧
      (∀ x, ‖g x‖ ≤ (supBound m : ℝ) * lam) ∧
      ∫⁻ x, martingaleMaximal (fun n ↦ partialSum m hm (radix m n) b) x ^ p ∂haarMeasure m hm ≤
        (1 + ENNReal.ofReal (2 ^ (p + 1)) * (1 - ENNReal.ofReal (2 ^ (p - 1)))⁻¹) *
          ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal (∫ x, u x ∂haarMeasure m hm) := by
  let μ := haarMeasure m hm
  let B : ℕ := supBound m
  let f : Group m → ℂ := fun x ↦ (u x : ℂ)
  have hf_int : Integrable f μ := Complex.ofRealCLM.integrable_comp hu
  let I : ℝ := ∫ x, u x ∂μ
  let Ω := stopSet m hm u lam
  let Ω_tot : Set (Group m) := ⋃ k, Ω k
  have hfn_nonneg : ∀ k x, 0 ≤ radixAvg m hm u k x := fun k x ↦
    mul_nonneg (Nat.cast_nonneg _)
      (setIntegral_nonneg (measurableSet_cylinder m k x) fun y _ ↦ hu0 y)
  have hfn_step : ∀ k x, radixAvg m hm u (k + 1) x ≤ (B : ℝ) * radixAvg m hm u k x := fun k x ↦ by
    dsimp only [radixAvg]; rw [radix_succ, Nat.cast_mul, mul_assoc]
    have hset := setIntegral_mono_set hu.integrableOn (ae_of_all _ hu0)
      (Eventually.of_forall (cylinder_anti (Nat.le_succ k) x))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hset (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_supBound hbdd k)) (hfn_nonneg k x))
  have hΩ_zero : Ω 0 = ∅ := by
    ext x; simp only [Ω, stopSet, radixAvg, radix_zero, cylinder_zero, Measure.restrict_univ,
      Nat.cast_one, one_mul, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_lt]
    exact fun _ ↦ hI_lt.le
  have hΩ_fil : ∀ k, MeasurableSet[cylinderFiltration m k] (Ω k) := fun k ↦
    measurableSet_cylinderFiltration_of_cylinder_subset hm k (stopSet_cyl hm u lam k)
  have hΩ_meas : ∀ k, MeasurableSet (Ω k) := fun k ↦ cylinderFiltration_le m k _ (hΩ_fil k)
  have hΩ_tot_meas : MeasurableSet Ω_tot := MeasurableSet.iUnion hΩ_meas
  have hΩ_disj : Pairwise (Function.onFun Disjoint Ω) := stopSet_disj hm u lam
  have hΩ_le : ∀ k, ∀ x ∈ Ω k, radixAvg m hm u k x ≤ (B : ℝ) * lam := fun k x hx ↦ by
    cases k with
    | zero => rw [hΩ_zero] at hx; exact False.elim hx
    | succ j =>
      exact (hfn_step j x).trans
        (mul_le_mul_of_nonneg_left (hx.1 j (Nat.lt_succ_self j)) (Nat.cast_nonneg _))
  have hμΩ : μ Ω_tot ≤ ENNReal.ofReal I / ENNReal.ofReal lam := by
    rw [show Ω_tot = {x | ∃ k, lam < radixAvg m hm u k x} from iUnion_stopSet hm u lam]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hlam).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
      (by rw [mul_comm]; exact doob_weakOneOne_nonneg hm hu hu0 lam)
  let g₀ : Group m → ℂ := fun x ↦ ∑' k, (Ω k).indicator (fun y ↦ (radixAvg m hm u k y : ℂ)) x
  let g₁ : Group m → ℂ :=
    Ω_totᶜ.indicator (fun x ↦ if u x ≤ (B : ℝ) * lam then (u x : ℂ) else 0)
  let g : Group m → ℂ := fun x ↦ g₀ x + g₁ x
  have hg_of_mem : ∀ {k x}, x ∈ Ω k → g x = (radixAvg m hm u k x : ℂ) := fun {k x} hx ↦ by
    have hg1 : g₁ x = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_iUnion.2 ⟨k, hx⟩)) _
    have hg0 : g₀ x = (radixAvg m hm u k x : ℂ) := by
      dsimp only [g₀]
      rw [tsum_eq_single k (fun j hjk ↦ Set.indicator_of_notMem
        (Set.disjoint_left.1 (hΩ_disj hjk.symm) hx) _), Set.indicator_of_mem hx]
    simp [g, hg0, hg1]
  have hg_of_notMem : ∀ {x}, x ∉ Ω_tot →
      g x = if u x ≤ (B : ℝ) * lam then (u x : ℂ) else 0 := fun {x} hx ↦ by
    have h0k : ∀ k, (Ω k).indicator (fun y ↦ (radixAvg m hm u k y : ℂ)) x = 0 := fun k ↦
      Set.indicator_of_notMem (fun hxk ↦ hx (Set.mem_iUnion.2 ⟨k, hxk⟩)) _
    have hg0 : g₀ x = 0 := by simp [g₀, h0k]
    rw [show g x = g₀ x + g₁ x from rfl, hg0, zero_add]
    exact Set.indicator_of_mem (Set.mem_compl hx) _
  have hg_bound : ∀ x, ‖g x‖ ≤ (B : ℝ) * lam := fun x ↦ by
    by_cases hx : x ∈ Ω_tot
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.1 hx
      rw [hg_of_mem hxk, Complex.norm_real, Real.norm_of_nonneg (hfn_nonneg k x)]
      exact hΩ_le k x hxk
    · rw [hg_of_notMem hx]; split_ifs with hle
      · rwa [Complex.norm_real, Real.norm_of_nonneg (hu0 x)]
      · rw [norm_zero]; positivity
  have hg_int : Integrable g μ := by
    have hg0_meas : Measurable g₀ := by
      refine measurable_of_tendsto_metrizable
        (f := fun N x ↦ ∑ k ∈ Finset.range N, (Ω k).indicator (fun y ↦ (radixAvg m hm u k y : ℂ)) x)
        (fun N ↦ Finset.measurable_sum _ fun k _ ↦ ?_) (tendsto_pi_nhds.2 fun x ↦ ?_)
      · rw [show (fun y ↦ (radixAvg m hm u k y : ℂ)) = partialSum m hm (radix m k) f from
          funext fun y ↦ (partialSum_radix_ofReal hm k hu y).symm]
        exact (measurable_partialSum m hm (radix m k) f).indicator (hΩ_meas k)
      · by_cases hx : x ∈ Ω_tot
        · obtain ⟨k, hxk⟩ := Set.mem_iUnion.1 hx
          have hg0_eq : g₀ x = (radixAvg m hm u k x : ℂ) := by
            dsimp only [g₀]
            rw [tsum_eq_single k (fun j hjk ↦ Set.indicator_of_notMem
              (Set.disjoint_left.1 (hΩ_disj hjk.symm) hxk) _), Set.indicator_of_mem hxk]
          rw [hg0_eq]; refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop k] with N hN
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem
            (Set.disjoint_left.1 (hΩ_disj hjk.symm) hxk) _)
            (fun hkN ↦ absurd (Finset.mem_range.2 hN) hkN), Set.indicator_of_mem hxk]
        · have h0k : ∀ k, (Ω k).indicator (fun y ↦ (radixAvg m hm u k y : ℂ)) x = 0 := fun k ↦
            Set.indicator_of_notMem (fun hxk ↦ hx (Set.mem_iUnion.2 ⟨k, hxk⟩)) _
          have hg0_eq : g₀ x = 0 := by simp [g₀, h0k]
          rw [hg0_eq]; exact tendsto_const_nhds.congr fun N ↦ by simp [h0k]
    have hg1_meas : AEStronglyMeasurable g₁ μ :=
      (((Measurable.ite (measurableSet_le measurable_id measurable_const)
        Complex.continuous_ofReal.measurable measurable_const).comp_aemeasurable
          hu.aemeasurable).aestronglyMeasurable).indicator hΩ_tot_meas.compl
    exact Integrable.of_bound (hg0_meas.aestronglyMeasurable.add hg1_meas)
      ((B : ℝ) * lam) (ae_of_all _ hg_bound)
  have hg_eq_ae_compl : ∀ᵐ x ∂μ, x ∈ Ω_totᶜ → g x = f x := by
    let w : Group m → ℝ := fun x ↦ max (u x - (B : ℝ) * lam) 0
    have hw_int : Integrable w μ := (hu.sub (integrable_const _)).sup (integrable_const 0)
    have hw_le : ∀ N : ℕ, ∫ x in Ω_totᶜ, w x ∂μ ≤
        ∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂μ := fun N ↦ by
      have hpt : ∀ x ∈ Ω_totᶜ, w x ≤ ‖partialSum m hm (radix m N) f x - f x‖ := fun x hx ↦ by
        have hfn_le : radixAvg m hm u N x ≤ lam := by
          by_contra hlt; push Not at hlt
          exact hx (by rw [show Ω_tot = {y | ∃ k, lam < radixAvg m hm u k y} from
            iUnion_stopSet hm u lam]; exact ⟨N, hlt⟩)
        have h1B : (1 : ℝ) ≤ (B : ℝ) := by
          have := two_le_supBound hm hbdd; exact_mod_cast (by omega : 1 ≤ B)
        have hBlam : radixAvg m hm u N x ≤ (B : ℝ) * lam := by nlinarith
        have hnorm_eq : ‖partialSum m hm (radix m N) f x - f x‖ = |radixAvg m hm u N x - u x| := by
          rw [partialSum_radix_ofReal hm N hu x,
            show (radixAvg m hm u N x : ℂ) - f x = ((radixAvg m hm u N x - u x : ℝ) : ℂ) by
              simp [f], Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        exact max_le (by rw [abs_sub_comm]; linarith [le_abs_self (u x - radixAvg m hm u N x)])
          (abs_nonneg _)
      exact (setIntegral_mono_on hw_int.integrableOn
        (((integrable_partialSum m hm (radix m N) f).sub hf_int).norm).integrableOn
        hΩ_tot_meas.compl hpt).trans (setIntegral_le_integral
          (((integrable_partialSum m hm (radix m N) f).sub hf_int).norm)
          (ae_of_all _ fun _ ↦ norm_nonneg _))
    have hw_zero : ∫ x in Ω_totᶜ, w x ∂μ = 0 :=
      le_antisymm (ge_of_tendsto (tendsto_integral_norm_partialSum_radix_sub hm hf_int)
        (Eventually.of_forall hw_le))
        (setIntegral_nonneg hΩ_tot_meas.compl fun _ _ ↦ le_max_right _ _)
    have hae_w := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ le_max_right _ _) hw_int.integrableOn).1 hw_zero
    filter_upwards [(ae_restrict_iff' hΩ_tot_meas.compl).1 hae_w] with x hx hxc
    have hu_le : u x ≤ (B : ℝ) * lam := by
      have h0 : max (u x - (B : ℝ) * lam) 0 = 0 := hx hxc
      linarith [le_max_left (u x - (B : ℝ) * lam) (0 : ℝ)]
    rw [hg_of_notMem hxc, ite_eq_left_iff.2 (fun h ↦ absurd hu_le h)]
  have hSg_mem : ∀ {n k z}, k ≤ n → z ∈ Ω k →
      partialSum m hm (radix m n) g z = (radixAvg m hm u k z : ℂ) := fun {n k z} hkn hz ↦ by
    rw [partialSum_radix_eq_setAverage hm n hg_int z]
    have hcon : Set.EqOn g (fun _ ↦ (radixAvg m hm u k z : ℂ)) (cylinder m n z) := fun y hy ↦ by
      have hyk := cylinder_anti hkn z hy
      rw [hg_of_mem (stopSet_cyl hm u lam k z hz hyk), radixAvg_cyl hm u k hyk]
    rw [setIntegral_congr_fun (measurableSet_cylinder m n z) hcon, setIntegral_const,
      haarMeasure_real_cylinder hm n z, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (radix_ne_zero (fun j ↦ by linarith [hm j]) n)),
      one_mul]
  have hSg_notMem : ∀ {n z}, (∀ k ≤ n, z ∉ Ω k) →
      partialSum m hm (radix m n) g z = (radixAvg m hm u n z : ℂ) := fun {n z} hz ↦ by
    rw [partialSum_radix_eq_setAverage hm n hg_int z, ← partialSum_radix_ofReal hm n hu z,
      partialSum_radix_eq_setAverage hm n hf_int z]
    congr 1
    have hpart : cylinder m n z =
        (cylinder m n z ∩ Ω_totᶜ) ∪ ⋃ k : ℕ, (cylinder m n z ∩ Ω k) := by
      ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Ω_tot]; tauto
    have hdisj_k : Pairwise (Function.onFun Disjoint fun k ↦ cylinder m n z ∩ Ω k) :=
      fun i j hij ↦ (hΩ_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hdisj_c : Disjoint (cylinder m n z ∩ Ω_totᶜ) (⋃ k, cylinder m n z ∩ Ω k) := by
      rw [Set.disjoint_left]; intro y hyc hyu
      obtain ⟨k, _, hxk⟩ := Set.mem_iUnion.1 hyu; exact hyc.2 (Set.mem_iUnion.2 ⟨k, hxk⟩)
    have hm_c : MeasurableSet (cylinder m n z ∩ Ω_totᶜ) :=
      (measurableSet_cylinder m n z).inter hΩ_tot_meas.compl
    have hm_k : ∀ k, MeasurableSet (cylinder m n z ∩ Ω k) := fun k ↦
      (measurableSet_cylinder m n z).inter (hΩ_meas k)
    have hint_c : ∫ y in cylinder m n z ∩ Ω_totᶜ, g y ∂μ =
        ∫ y in cylinder m n z ∩ Ω_totᶜ, f y ∂μ :=
      setIntegral_congr_ae hm_c (hg_eq_ae_compl.mono fun _ hy hyin ↦ hy hyin.2)
    have hint_k : ∀ k, ∫ y in cylinder m n z ∩ Ω k, g y ∂μ =
        ∫ y in cylinder m n z ∩ Ω k, f y ∂μ := fun k ↦ by
      by_cases hkn : k ≤ n
      · have hemp : cylinder m n z ∩ Ω k = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hyc hyk
          exact hz k hkn (stopSet_cyl hm u lam k y hyk (cylinder_anti hkn y
            (mem_cylinder_iff.2 fun j hj ↦ (mem_cylinder_iff.1 hyc j hj).symm)))
        simp [hemp]
      · push Not at hkn
        have hfil : MeasurableSet[cylinderFiltration m k] (cylinder m n z ∩ Ω k) :=
          ((cylinderFiltration m).mono hkn.le _ (measurableSet_cylinder_fil m n z)).inter (hΩ_fil k)
        have hcon : Set.EqOn g (partialSum m hm (radix m k) f) (cylinder m n z ∩ Ω k) :=
          fun y hy ↦ by rw [hg_of_mem hy.2, partialSum_radix_ofReal hm k hu y]
        rw [setIntegral_congr_fun (hm_k k) hcon]
        exact setIntegral_partialSum_radix_eq hm k hf_int hfil
    rw [hpart, setIntegral_union hdisj_c (MeasurableSet.iUnion hm_k) hg_int.integrableOn
        hg_int.integrableOn,
      setIntegral_union hdisj_c (MeasurableSet.iUnion hm_k) hf_int.integrableOn
        hf_int.integrableOn,
      integral_iUnion hm_k hdisj_k hg_int.integrableOn,
      integral_iUnion hm_k hdisj_k hf_int.integrableOn, hint_c, tsum_congr hint_k]
  let b : Group m → ℂ := fun x ↦ f x - g x
  have hb_int : Integrable b μ := hf_int.sub hg_int
  let M : Group m → ℝ≥0∞ := martingaleMaximal (fun n ↦ partialSum m hm (radix m n) b)
  refine ⟨g, b, hg_int, hb_int, fun x ↦ by simp [b, f], hg_bound, ?_⟩
  have hM_zero : ∀ x ∉ Ω_tot, M x = 0 := fun x hx ↦ by
    dsimp only [M]; rw [martingaleMaximal_def]
    refine ENNReal.iSup_eq_zero.2 fun n ↦ ?_
    have hbn : partialSum m hm (radix m n) b x = 0 := by
      rw [show b = f - g from rfl, partialSum_sub hm (radix m n) hf_int hg_int x,
        partialSum_radix_ofReal hm n hu x,
        hSg_notMem (fun k _ hxk ↦ hx (Set.mem_iUnion.2 ⟨k, hxk⟩)), sub_self]
    simp [hbn]
  have hM_tail : ∀ s : ℝ, 0 < s →
      μ {x | ENNReal.ofReal s < M x} ≤ 2 * ENNReal.ofReal I / ENNReal.ofReal s := fun s hs ↦ by
    have hsub : {x | ENNReal.ofReal s < M x} ⊆ {x | ∃ k, s / 2 < radixAvg m hm u k x} := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx
      dsimp only [M] at hx; rw [martingaleMaximal_def, lt_iSup_iff] at hx
      obtain ⟨n, hn⟩ := hx
      by_cases hex : ∃ k ≤ n, x ∈ Ω k
      · obtain ⟨k, hkn, hxk⟩ := hex
        have hbn : partialSum m hm (radix m n) b x =
            (radixAvg m hm u n x : ℂ) - (radixAvg m hm u k x : ℂ) := by
          rw [show b = f - g from rfl, partialSum_sub hm (radix m n) hf_int hg_int x,
            partialSum_radix_ofReal hm n hu x, hSg_mem hkn hxk]
        rw [hbn, ← ofReal_norm] at hn
        have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).1 hn
        have hsum : ‖(radixAvg m hm u n x : ℂ) - (radixAvg m hm u k x : ℂ)‖ ≤
            radixAvg m hm u n x + radixAvg m hm u k x :=
          (norm_sub_le _ _).trans (by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hfn_nonneg n x),
              Real.norm_of_nonneg (hfn_nonneg k x)])
        by_cases h1 : s / 2 < radixAvg m hm u n x
        · exact ⟨n, h1⟩
        · exact ⟨k, by linarith⟩
      · push Not at hex
        have hbn : partialSum m hm (radix m n) b x = 0 := by
          rw [show b = f - g from rfl, partialSum_sub hm (radix m n) hf_int hg_int x,
            partialSum_radix_ofReal hm n hu x, hSg_notMem hex, sub_self]
        simp [hbn] at hn
    have hdiv : μ {x | ∃ k, s / 2 < radixAvg m hm u k x} ≤
        ENNReal.ofReal I / ENNReal.ofReal (s / 2) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (half_pos hs)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2
        (by rw [mul_comm]; exact doob_weakOneOne_nonneg hm hu hu0 (s / 2))
    calc μ {x | ENNReal.ofReal s < M x}
        ≤ ENNReal.ofReal I / ENNReal.ofReal (s / 2) := (measure_mono hsub).trans hdiv
      _ = 2 * ENNReal.ofReal I / ENNReal.ofReal s := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
            show ENNReal.ofReal 2 = 2 by norm_num, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hs).ne')
              (Or.inl ENNReal.ofReal_ne_top), inv_inv, div_eq_mul_inv]; ring
  exact lintegral_rpow_le_of_tail_bounds hm hp0
    (Measurable.iSup fun n ↦ (measurable_partialSum m hm (radix m n) b).eNorm)
    hΩ_tot_meas hlam hM_zero hμΩ hM_tail

private lemma proposition2_weisz_nonneg {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : (ℕ → Group m → ℂ) → Group m → ℝ≥0∞)
    (hadd : ∀ {f g : ℕ → Group m → ℂ},
      Martingale f (cylinderFiltration m) (haarMeasure m hm) →
      Martingale g (cylinderFiltration m) (haarMeasure m hm) →
      ∀ x, T (fun n y ↦ f n y + g n y) x ≤ T f x + T g x)
    {Cp Cinf : ℝ≥0∞} (hCp : Cp < ⊤) (hCinf : Cinf < ⊤)
    (hHp : ∀ f, MemMartingaleHardy m hm p f →
      Vilenkin.eWeakLpNorm m hm p (T f) ≤ Cp * eMartingaleHardyNorm m hm p f)
    (hLinf : ∀ {f : Group m → ℂ} {M : ℝ},
      Integrable f (haarMeasure m hm) → 0 ≤ M → (∀ x, ‖f x‖ ≤ M) →
        ∀ x, T (fun n ↦ partialSum m hm (radix m n) f) x ≤ Cinf * ENNReal.ofReal M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u : Group m → ℝ}, Integrable u (haarMeasure m hm) →
      (∀ x, 0 ≤ u x) →
      Vilenkin.eWeakLpNorm m hm 1
        (T (fun n ↦ partialSum m hm (radix m n) (fun x ↦ (u x : ℂ)))) ≤
        C * ENNReal.ofReal (∫ x, u x ∂haarMeasure m hm) := by
  let μ := haarMeasure m hm
  let B : ℕ := supBound m
  let Minf : ℝ := Cinf.toReal + 1
  have hMinf_pos : 0 < Minf := by positivity
  have hCinf_le : Cinf ≤ ENNReal.ofReal Minf := by
    rw [← ENNReal.ofReal_toReal hCinf.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
  let K : ℝ := Minf * (B : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let Cdyad : ℝ≥0∞ :=
    1 + ENNReal.ofReal (2 ^ (p + 1)) * (1 - ENNReal.ofReal (2 ^ (p - 1)))⁻¹
  have hCdyad_lt : Cdyad < ⊤ := by
    have hlt1 : (2 : ℝ) ^ (p - 1) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_neg.2 hp1)
    have hpos : (0 : ℝ≥0∞) < 1 - ENNReal.ofReal (2 ^ (p - 1)) :=
      tsub_pos_of_lt (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hlt1)
    exact ENNReal.add_lt_top.2
      ⟨by norm_num, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 hpos)⟩
  let C : ℝ≥0∞ := ENNReal.ofReal K * (Cp ^ p * Cdyad + 1)
  have hC_lt : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0.le hCp.ne) hCdyad_lt, by norm_num⟩)
  refine ⟨C, hC_lt, fun {u} hu hu0 ↦ ?_⟩
  let f : Group m → ℂ := fun x ↦ (u x : ℂ)
  let I : ℝ := ∫ x, u x ∂μ
  rw [Vilenkin.eWeakLpNorm_le_iff]; intro t
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp
  · let lam : ℝ := (t : ℝ) / K
    have hlam : 0 < lam := div_pos ht hK_pos
    by_cases hI_ge : lam ≤ I
    · calc (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) <
              T (fun n ↦ partialSum m hm (radix m n) f) x} ^ (1 / (1 : ℝ))
          ≤ (t : ℝ≥0∞) * 1 := by
            rw [div_one, ENNReal.rpow_one]; exact mul_le_mul_right prob_le_one _
        _ = ENNReal.ofReal K * ENNReal.ofReal lam := by
            rw [mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hK_pos.le,
              mul_div_cancel₀ _ hK_pos.ne']
        _ ≤ C * ENNReal.ofReal I := mul_le_mul'
            ((mul_one _).symm.trans_le (mul_le_mul_right le_add_self _))
            (ENNReal.ofReal_le_ofReal hI_ge)
    · push Not at hI_ge
      obtain ⟨g, b, hg_int, hb_int, hfg_pt, hg_bound, hM_int⟩ :=
        cz_decomp_nonneg hm hbdd hp0 hu hu0 hlam hI_ge
      have hb_memHp : MemMartingaleHardy m hm p (fun n ↦ partialSum m hm (radix m n) b) :=
        memMartingaleHardy_iff.2 ⟨hp0, isMartingale_partialSum_radix hm hb_int,
          lt_of_le_of_lt hM_int (ENNReal.mul_lt_top
            (ENNReal.mul_lt_top hCdyad_lt ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)⟩
      let tlam : ℝ≥0 := ⟨lam, hlam.le⟩
      have htlam : (tlam : ℝ≥0∞) = ENNReal.ofReal lam := by
        rw [ENNReal.ofReal_eq_coe_nnreal hlam.le]; rfl
      have hweak_b : ENNReal.ofReal lam *
            μ {x | ENNReal.ofReal lam < T (fun n ↦ partialSum m hm (radix m n) b) x} ^ (1 / p) ≤
          Cp * (Cdyad * ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I) ^ (1 / p) := by
        calc ENNReal.ofReal lam *
              μ {x | ENNReal.ofReal lam < T (fun n ↦ partialSum m hm (radix m n) b) x} ^ (1 / p)
            ≤ Vilenkin.eWeakLpNorm m hm p (T (fun n ↦ partialSum m hm (radix m n) b)) := by
              rw [← htlam]; exact Vilenkin.le_eWeakLpNorm m hm p _ tlam
          _ ≤ Cp * eMartingaleHardyNorm m hm p (fun n ↦ partialSum m hm (radix m n) b) :=
              hHp _ hb_memHp
          _ ≤ Cp * (Cdyad * ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal I) ^ (1 / p) := by
              rw [eMartingaleHardyNorm_def]
              exact mul_le_mul_right (ENNReal.rpow_le_rpow hM_int (one_div_nonneg.2 hp0.le)) Cp
      have hpow_b : ENNReal.ofReal lam *
            μ {x | ENNReal.ofReal lam < T (fun n ↦ partialSum m hm (radix m n) b) x} ≤
          Cp ^ p * Cdyad * ENNReal.ofReal I := by
        have hr := ENNReal.rpow_le_rpow hweak_b hp0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.rpow_one] at hr
        have hlam_p : ENNReal.ofReal lam ^ p =
            ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal lam := by
          rw [ENNReal.ofReal_rpow_of_pos hlam,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
          congr 1; rw [Real.rpow_sub hlam, Real.rpow_one, div_mul_cancel₀ _ hlam.ne']
        have hr' : (ENNReal.ofReal lam *
              μ {x | ENNReal.ofReal lam < T (fun n ↦ partialSum m hm (radix m n) b) x}) *
              ENNReal.ofReal (lam ^ (p - 1)) ≤
            (Cp ^ p * Cdyad * ENNReal.ofReal I) * ENNReal.ofReal (lam ^ (p - 1)) := by
          rw [hlam_p] at hr; simpa [mul_assoc, mul_left_comm, mul_comm] using hr
        exact (ENNReal.mul_le_mul_iff_left
          (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hlam _)).ne' ENNReal.ofReal_ne_top).1 hr'
      have hsub_t : {x | (t : ℝ≥0∞) < T (fun n ↦ partialSum m hm (radix m n) f) x} ⊆
          {x | ENNReal.ofReal lam < T (fun n ↦ partialSum m hm (radix m n) b) x} := fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        have hfg : (fun n ↦ partialSum m hm (radix m n) f) =
            fun n y ↦ partialSum m hm (radix m n) g y + partialSum m hm (radix m n) b y := by
          ext n y
          rw [show f = g + b from funext hfg_pt, partialSum_add hm (radix m n) hg_int hb_int y]
        have hTf : T (fun n ↦ partialSum m hm (radix m n) f) x ≤
            T (fun n ↦ partialSum m hm (radix m n) g) x +
              T (fun n ↦ partialSum m hm (radix m n) b) x := by
          rw [hfg]; exact hadd (isMartingale_partialSum_radix hm hg_int)
            (isMartingale_partialSum_radix hm hb_int) x
        have hTg : T (fun n ↦ partialSum m hm (radix m n) g) x ≤
            ENNReal.ofReal (Minf * (B : ℝ) * lam) :=
          (hLinf hg_int (by positivity) hg_bound x).trans <|
            (mul_le_mul_left hCinf_le _).trans_eq <| by
              rw [← ENNReal.ofReal_mul hMinf_pos.le, mul_assoc]
        have ht_eq : (t : ℝ≥0∞) = ENNReal.ofReal (Minf * (B : ℝ) * lam) + ENNReal.ofReal lam := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hlam.le]
          congr 1; rw [(mul_div_cancel₀ (t : ℝ) hK_pos.ne').symm]; dsimp only [K, lam]; ring
        by_contra hle; push Not at hle
        exact not_le_of_gt hx (hTf.trans ((add_le_add hTg hle).trans ht_eq.symm.le))
      calc (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) <
              T (fun n ↦ partialSum m hm (radix m n) f) x} ^ (1 / (1 : ℝ))
          = ENNReal.ofReal K * (ENNReal.ofReal lam *
              μ {x | (t : ℝ≥0∞) < T (fun n ↦ partialSum m hm (radix m n) f) x}) := by
            rw [div_one, ENNReal.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul hK_pos.le,
              mul_div_cancel₀ _ hK_pos.ne', ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal K * (Cp ^ p * Cdyad * ENNReal.ofReal I) :=
            mul_le_mul_right ((mul_le_mul_right (measure_mono hsub_t) _).trans hpow_b) _
        _ ≤ C * ENNReal.ofReal I := by
            rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_right le_self_add _) _

/-- Repaired Proposition 2 (`\label{prop2}`, Weisz): on a bounded Vilenkin group `G_m`, any
sublinear operator on martingales that is bounded from `H_p(G_m)` to `weak-L_p(G_m)` (`0 < p < 1`)
and from `L_\infty(G_m)` to `L_\infty(G_m)` is weak-type `(1, 1)` on `L^1(G_m)`. -/
theorem proposition2_weisz {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : (ℕ → Group m → ℂ) → Group m → ℝ≥0∞)
    (hadd : ∀ {f g : ℕ → Group m → ℂ},
      Martingale f (cylinderFiltration m) (haarMeasure m hm) →
      Martingale g (cylinderFiltration m) (haarMeasure m hm) →
      ∀ x, T (fun n y ↦ f n y + g n y) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℂ) {f : ℕ → Group m → ℂ},
      Martingale f (cylinderFiltration m) (haarMeasure m hm) →
      ∀ x, T (fun n y ↦ c * f n y) x ≤ ‖c‖ₑ * T f x)
    (hHp : ∃ Cp : ℝ≥0∞, Cp < ⊤ ∧ ∀ f, MemMartingaleHardy m hm p f →
      Vilenkin.eWeakLpNorm m hm p (T f) ≤ Cp * eMartingaleHardyNorm m hm p f)
    (hLinf : ∃ Cinf : ℝ≥0∞, Cinf < ⊤ ∧ ∀ {f : Group m → ℂ} {M : ℝ},
      Integrable f (haarMeasure m hm) → 0 ≤ M → (∀ x, ‖f x‖ ≤ M) →
        ∀ x, T (fun n ↦ partialSum m hm (radix m n) f) x ≤ Cinf * ENNReal.ofReal M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Group m → ℂ}, Integrable f (haarMeasure m hm) →
      Vilenkin.eWeakLpNorm m hm 1 (T (fun n ↦ partialSum m hm (radix m n) f)) ≤
        C * ENNReal.ofReal (∫ x, ‖f x‖ ∂haarMeasure m hm) := by
  obtain ⟨Cp, hCp, hHp⟩ := hHp
  obtain ⟨Cinf, hCinf, hLinf⟩ := hLinf
  obtain ⟨C₀, hC₀_lt, hC₀⟩ :=
    proposition2_weisz_nonneg hm hbdd hp0 hp1 T hadd hCp hCinf hHp hLinf
  refine ⟨16 * C₀, ENNReal.mul_lt_top (by norm_num) hC₀_lt, fun {f} hf ↦ ?_⟩
  let μ := haarMeasure m hm
  let u : Fin 4 → Group m → ℝ := ![
    fun x ↦ max (f x).re 0, fun x ↦ max (-(f x).re) 0,
    fun x ↦ max (f x).im 0, fun x ↦ max (-(f x).im) 0]
  let cs : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  let fj : Fin 4 → Group m → ℂ := fun j x ↦ (u j x : ℂ)
  have hu_int : ∀ j, Integrable (u j) μ := fun j ↦ by
    fin_cases j
    · exact hf.re.sup (integrable_const 0)
    · exact hf.re.neg.sup (integrable_const 0)
    · exact hf.im.sup (integrable_const 0)
    · exact hf.im.neg.sup (integrable_const 0)
  have hfj_int : ∀ j, Integrable (fj j) μ := fun j ↦ Complex.ofRealCLM.integrable_comp (hu_int j)
  have hcs_norm : ∀ j, ‖cs j‖ₑ = 1 := fun j ↦ by
    have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
    fin_cases j <;> simp [cs, hI]
  have hf_eq : f = cs 0 • fj 0 + (cs 1 • fj 1 + (cs 2 • fj 2 + cs 3 • fj 3)) := by
    ext x; apply Complex.ext
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cs, fj, u, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, one_mul, neg_mul]
      cases le_total (f x).re 0 with
      | inl h => simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      | inr h => simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cs, fj, u, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, neg_mul,
        zero_add]
      cases le_total (f x).im 0 with
      | inl h => simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      | inr h => simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  have hT_add : ∀ {g₁ g₂ : Group m → ℂ}, Integrable g₁ μ → Integrable g₂ μ → ∀ x,
      T (fun n ↦ partialSum m hm (radix m n) (g₁ + g₂)) x ≤
        T (fun n ↦ partialSum m hm (radix m n) g₁) x +
          T (fun n ↦ partialSum m hm (radix m n) g₂) x := fun {g₁ g₂} h1 h2 x ↦ by
    rw [show (fun n ↦ partialSum m hm (radix m n) (g₁ + g₂)) =
      fun n y ↦ partialSum m hm (radix m n) g₁ y + partialSum m hm (radix m n) g₂ y from
        funext fun n ↦ funext fun y ↦ partialSum_add hm (radix m n) h1 h2 y]
    exact hadd (isMartingale_partialSum_radix hm h1) (isMartingale_partialSum_radix hm h2) x
  have hT_smul : ∀ j x, T (fun n ↦ partialSum m hm (radix m n) (cs j • fj j)) x ≤
      T (fun n ↦ partialSum m hm (radix m n) (fj j)) x := fun j x ↦ by
    rw [show (fun n ↦ partialSum m hm (radix m n) (cs j • fj j)) =
      fun n y ↦ cs j * partialSum m hm (radix m n) (fj j) y from
        funext fun n ↦ funext fun y ↦ partialSum_smul m hm (radix m n) (cs j) (fj j) y]
    simpa [hcs_norm j] using hsmul (cs j) (isMartingale_partialSum_radix hm (hfj_int j)) x
  let A : Fin 4 → Group m → ℝ≥0∞ := fun j ↦ T (fun n ↦ partialSum m hm (radix m n) (fj j))
  have hTf_le : ∀ x, T (fun n ↦ partialSum m hm (radix m n) f) x ≤
      A 0 x + (A 1 x + (A 2 x + A 3 x)) := fun x ↦ by
    have hi : ∀ j, Integrable (cs j • fj j) μ := fun j ↦ (hfj_int j).smul (cs j)
    rw [hf_eq]
    exact ((hT_add (hi 0) ((hi 1).add ((hi 2).add (hi 3))) x).trans
      (add_le_add_right ((hT_add (hi 1) ((hi 2).add (hi 3)) x).trans
        (add_le_add_right (hT_add (hi 2) (hi 3) x) _)) _)).trans
      (add_le_add (hT_smul 0 x)
        (add_le_add (hT_smul 1 x) (add_le_add (hT_smul 2 x) (hT_smul 3 x))))
  rw [Vilenkin.eWeakLpNorm_le_iff]; intro t
  let t4 : ℝ≥0 := t / 4
  have ht4 : (t : ℝ≥0∞) = 4 * (t4 : ℝ≥0∞) := by
    rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by rfl, ← ENNReal.coe_mul]
    congr 1; exact (mul_div_cancel₀ t (by norm_num : (4 : ℝ≥0) ≠ 0)).symm
  have hsub : {x | (t : ℝ≥0∞) < T (fun n ↦ partialSum m hm (radix m n) f) x} ⊆
      ⋃ j : Fin 4, {x | (t4 : ℝ≥0∞) < A j x} := fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact not_le_of_gt hx <| (hTf_le x).trans <|
      (add_le_add (hnot 0) (add_le_add (hnot 1) (add_le_add (hnot 2) (hnot 3)))).trans_eq
        (by rw [ht4]; ring)
  have hint_le : ∀ j : Fin 4,
      (t4 : ℝ≥0∞) * μ {x | (t4 : ℝ≥0∞) < A j x} ≤ C₀ * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := fun j ↦ by
    have hu0 : ∀ x, 0 ≤ u j x := fun x ↦ by fin_cases j <;> exact le_max_right _ _
    have hule : ∀ x, u j x ≤ ‖f x‖ := fun x ↦ by
      fin_cases j
      · exact max_le ((le_abs_self _).trans (Complex.abs_re_le_norm (f x))) (norm_nonneg _)
      · exact max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (f x))) (norm_nonneg _)
      · exact max_le ((le_abs_self _).trans (Complex.abs_im_le_norm (f x))) (norm_nonneg _)
      · exact max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm (f x))) (norm_nonneg _)
    calc (t4 : ℝ≥0∞) * μ {x | (t4 : ℝ≥0∞) < A j x}
        ≤ Vilenkin.eWeakLpNorm m hm 1 (A j) := by
          simpa using Vilenkin.le_eWeakLpNorm m hm 1 (A j) t4
      _ ≤ C₀ * ENNReal.ofReal (∫ x, u j x ∂μ) := hC₀ (hu_int j) hu0
      _ ≤ C₀ * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (integral_mono (hu_int j) hf.norm hule)) C₀
  calc (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < T (fun n ↦ partialSum m hm (radix m n) f) x} ^ (1 / (1 : ℝ))
      ≤ (t : ℝ≥0∞) * ∑ j : Fin 4, μ {x | (t4 : ℝ≥0∞) < A j x} := by
        rw [div_one, ENNReal.rpow_one]
        exact mul_le_mul_right ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)) _
    _ = 4 * ∑ j : Fin 4, (t4 : ℝ≥0∞) * μ {x | (t4 : ℝ≥0∞) < A j x} := by
        rw [ht4, mul_assoc, Finset.mul_sum]
    _ ≤ 4 * ∑ _j : Fin 4, C₀ * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) :=
        mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ hint_le j) 4
    _ = 16 * C₀ * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Section 5: Marcinkiewicz--Zygmund almost-everywhere convergence -/

/-- Marcinkiewicz--Zygmund density principle on `Vilenkin.Group m`: if a sequence of linear
operators `U_n` has a weak-type `(1, 1)` maximal operator and converges pointwise on every radix
partial sum `S_{M_N} g`, then `U_n f → f` almost everywhere for every `f ∈ L^1(G_m)`. -/
theorem ae_tendsto_of_weakTypeOneOne {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (U : ℕ → (Group m → ℂ) → Group m → ℂ)
    (hadd : ∀ n {f g : Group m → ℂ}, Integrable f (haarMeasure m hm) →
      Integrable g (haarMeasure m hm) → ∀ x, U n (fun y ↦ f y + g y) x = U n f x + U n g x)
    (hsmul : ∀ n (c : ℂ) {f : Group m → ℂ}, Integrable f (haarMeasure m hm) →
      ∀ x, U n (fun y ↦ c * f y) x = c * U n f x)
    (hweak : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Group m → ℂ}, Integrable f (haarMeasure m hm) →
      Vilenkin.eWeakLpNorm m hm 1 (fun x ↦ ⨆ n : ℕ, ‖U n f x‖ₑ) ≤
        C * ENNReal.ofReal (∫ x, ‖f x‖ ∂haarMeasure m hm))
    (hdense : ∀ N (g : Group m → ℂ), Integrable g (haarMeasure m hm) → ∀ x,
      Tendsto (fun n ↦ U n (partialSum m hm (radix m N) g) x) atTop
        (𝓝 (partialSum m hm (radix m N) g x)))
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ U n f x) atTop (𝓝 (f x)) := by
  let μ := haarMeasure m hm
  obtain ⟨C, hC_lt, hweak⟩ := hweak
  let E : ℕ → Set (Group m) := fun k ↦
    {x | ∀ n₀ : ℕ, ∃ n ≥ n₀, (1 : ℝ) / ((k : ℝ) + 1) < ‖U n f x - f x‖}
  have hsub_fail : {x | ¬ Tendsto (fun n ↦ U n f x) atTop (𝓝 (f x))} ⊆ ⋃ k : ℕ, E k := by
    intro x hx
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hx; push Not at hx
    obtain ⟨ε, hε, hfreq⟩ := hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.2 ⟨k, fun n₀ ↦ ?_⟩
    obtain ⟨n, hn, hdist⟩ := hfreq n₀
    exact ⟨n, hn, lt_of_lt_of_le hk (by simpa [dist_eq_norm] using hdist)⟩
  rw [ae_iff]
  refine measure_mono_null hsub_fail (measure_iUnion_null fun k ↦ ?_)
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let t : ℝ≥0 := ⟨ε / 3, by positivity⟩
  have ht_pos : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := ENNReal.coe_pos.2 (div_pos hε (by norm_num))
  have hbound : ∀ N : ℕ, (t : ℝ≥0∞) * μ (E k) ≤
      (C + 1) * ENNReal.ofReal (∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂μ) := fun N ↦ by
    let g : Group m → ℂ := partialSum m hm (radix m N) f
    let h : Group m → ℂ := fun y ↦ f y - g y
    have hg_int : Integrable g μ := integrable_partialSum m hm (radix m N) f
    have hh_int : Integrable h μ := hf.sub hg_int
    have hsplit : E k ⊆
        {x | (t : ℝ≥0∞) < ⨆ n : ℕ, ‖U n h x‖ₑ} ∪ {x | (t : ℝ≥0∞) < ‖h x‖ₑ} := fun x hx ↦ by
      obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hdense N f hf x) (ε / 3) (by positivity)
      obtain ⟨n, hn, hfar⟩ := hx n₀
      have hg_close : ‖U n g x - g x‖ < ε / 3 := by simpa [dist_eq_norm] using hn₀ n hn
      have hU_sub : U n h x = U n f x - U n g x := by
        have hh_eq : h = fun y ↦ f y + (-1 : ℂ) * g y := by ext y; simp [h]; ring
        rw [hh_eq, hadd n hf (hg_int.const_mul (-1 : ℂ)) x, hsmul n (-1 : ℂ) hg_int x]; ring
      have htri : ‖U n f x - f x‖ ≤ ‖U n g x - g x‖ + ‖U n h x‖ + ‖h x‖ := by
        rw [show U n f x - f x = (U n g x - g x) + U n h x - h x by rw [hU_sub]; simp [h]]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hof : ∀ {r : ℝ}, ε / 3 < r → (t : ℝ≥0∞) < ENNReal.ofReal r := fun {r} hr ↦ by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hr
      by_cases h1 : ε / 3 < ‖U n h x‖
      · exact Or.inl <|
          (hof h1).trans_le <| (ofReal_norm _).trans_le (le_iSup (fun j ↦ ‖U j h x‖ₑ) n)
      · right; rw [Set.mem_ofPred_eq, ← ofReal_norm]; exact hof (by linarith)
    have hnorm_eq : (∫ x, ‖h x‖ ∂μ) = ∫ x, ‖g x - f x‖ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ norm_sub_rev (f x) (g x))
    have h1 : (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ⨆ n : ℕ, ‖U n h x‖ₑ} ≤
        C * ENNReal.ofReal (∫ x, ‖g x - f x‖ ∂μ) := by
      have hle : (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ⨆ n : ℕ, ‖U n h x‖ₑ} ≤
          Vilenkin.eWeakLpNorm m hm 1 (fun x ↦ ⨆ n : ℕ, ‖U n h x‖ₑ) := by
        simpa using Vilenkin.le_eWeakLpNorm m hm 1 (fun x ↦ ⨆ n : ℕ, ‖U n h x‖ₑ) t
      rw [← hnorm_eq]; exact hle.trans (hweak hh_int)
    have h2 : (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖h x‖ₑ} ≤
        ENNReal.ofReal (∫ x, ‖g x - f x‖ ∂μ) := by
      have hsub_h : {x | (t : ℝ≥0∞) < ‖h x‖ₑ} ⊆ {x | (t : ℝ≥0∞) ≤ ‖h x‖ₑ} := by
        intro x hx; rw [Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx
      rw [← hnorm_eq, ofReal_integral_norm_eq_lintegral_eNorm hh_int]
      exact (mul_le_mul_right (measure_mono hsub_h) _).trans
        (mul_meas_ge_le_lintegral₀ hh_int.aestronglyMeasurable.eNorm _)
    calc (t : ℝ≥0∞) * μ (E k)
        ≤ (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ⨆ n : ℕ, ‖U n h x‖ₑ} +
            (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖h x‖ₑ} := by
          rw [← mul_add]
          exact mul_le_mul_right ((measure_mono hsplit).trans (measure_union_le _ _)) _
      _ ≤ (C + 1) * ENNReal.ofReal (∫ x, ‖g x - f x‖ ∂μ) := by
          rw [add_mul, one_mul]; exact add_le_add h1 h2
  have htend : Tendsto (fun N ↦ (C + 1) *
      ENNReal.ofReal (∫ x, ‖partialSum m hm (radix m N) f x - f x‖ ∂μ)) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_integral_norm_partialSum_radix_sub hm hf)
    rw [ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.add_ne_top.2 ⟨hC_lt.ne, by norm_num⟩))
  exact (mul_eq_zero.1 (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound))
    bot_le)).resolve_left ht_pos.ne'

end Papers.arxiv_2509_19321
