module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.TandemNetwork
public import Papers.arxiv_2511_00873.TightnessLD
public import Papers.arxiv_2511_00873.TightnessMD
public import Papers.arxiv_2511_00873.TightnessND

/-!
# Joint Non-Vacuity Witnesses for `Theorem \ref{the:tight}`

This module exhibits concrete, non-degenerate stationary subcritical generalised Jackson networks
on `prodEqMeasure` satisfying all joint hypotheses of every branch of `Theorem \ref{the:tight}`:

1. **`witness_theorem_tight_part1`**: applies `theorem_tight_part1` to `tandemNet` under
   `tandemMeasure` with $\theta = 1$, establishing simultaneous non-zero queue occupancy at $t = 0$
   (`0 < tandemMeasure {ω | 0 < Q_0(0) ∧ 0 < Q_1(0)}`) and the large-deviation tightness limit
   `\eqref{eq:26}`.
2. **Critical-loading parametric family (`critTandemNet`)**: for any scaling `b : ℕ → ℝ` with
   $b_n \ge 1$ and $a_n := b_n / \sqrt{n + 1} \to 0$, sets deterministic service times
   $d_{n,0} = (1 + a_n)^{-1}$ and $d_{n,1} = (2 + 3 a_n)^{-1}$ with periods $(1, 1)$ and horizon
   $M_n = n + 1$, giving $\lambda_n = (1, 1)$, $\mu_n = (1 + a_n, 2 + 3 a_n) \to (1, 2)$,
   exact drift $(b_n^{-1}\sqrt{n})(\lambda_n - (I - P_0^\top)\mu_n) \to (-1, -2)$, and positive
   joint occupancy probability at $t = 0$ bounded below by $d_{n,0} d_{n,1} \to 1/2$.
3. **Instantiations**:
   - `witness_theorem_tight_part2` ($b_n = 1$) verifies all hypotheses and conclusion of
     `theorem_tight_part2` (`\eqref{eq:27}`).
   - `witness_theorem_tight_part3a` ($b_n = (\ln(n + 3))^{1/4}$, $\varepsilon = 1$) verifies
     `theorem_tight_part3a` (`\eqref{eq:28}`).
   - `witness_theorem_tight_part3b` ($b_n = (n + 1)^{1/4}$, $\alpha = 1$, $\beta = 1$) verifies
     `theorem_tight_part3b` (`\eqref{eq:28}`).
   - `witness_theorem_tight_part3` instantiates `theorem_tight_part3` on `critTandemNet b3b`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section Part1Witness

/-- Joint intended-domain witness for large-deviation exponential tightness: on the non-degenerate
$2$-station stationary subcritical tandem network `tandemNet` under `tandemMeasure`, both stations
are simultaneously nonempty at `t = 0` with strictly positive probability and
`theorem_tight_part1` holds at $\theta = 1$. -/
theorem witness_theorem_tight_part1 (k : Fin 2) :
    0 < tandemMeasure {ω | 0 < tandemNet.Q 0 0 ω ∧ 0 < tandemNet.Q 1 0 ω} ∧
      Tendsto (fun x : ℝ ↦
        limsup (fun n : ℕ ↦
          (tandemMeasure.real {ω | x ≤ (tandemNet.Q k 0 ω : ℝ) / (n : ℝ)}) ^ ((n : ℝ)⁻¹)) atTop)
        atTop (𝓝 0) := by
  have hxi : ∀ j : Fin 2, Integrable (fun ω ↦ Real.exp (1 * (tandemNet.arrGap j 1 ω : ℝ)))
      tandemMeasure := fun j ↦ by
    have hmeas : Measurable fun ω ↦ Real.exp (1 * (tandemNet.arrGap j 1 ω : ℝ)) :=
      ((measurable_coe_nnreal_real.comp
        (isStationarySubcriticalGJN_tandem.arrGap_meas j 1)).const_mul 1).exp
    exact Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp 30) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
      refine Real.exp_le_exp.mpr ?_
      fin_cases j <;> simp [tandemNet_def, genTandemNet_arrGap])
  have heta : ∀ j : Fin 2, Integrable (fun ω ↦ Real.exp (1 * (tandemNet.servGap j 1 ω : ℝ)))
      tandemMeasure := fun j ↦ by
    have hmeas : Measurable fun ω ↦ Real.exp (1 * (tandemNet.servGap j 1 ω : ℝ)) :=
      ((measurable_coe_nnreal_real.comp
        (isStationarySubcriticalGJN_tandem.servGap_meas j 1)).const_mul 1).exp
    exact Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp 1) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
      refine Real.exp_le_exp.mpr ?_
      fin_cases j <;> simp [tandemNet_def, genTandemNet_servGap] <;> norm_num)
  exact ⟨tandem_nondegenerate,
    theorem_tight_part1 isStationarySubcriticalGJN_tandem one_pos hxi heta k⟩

end Part1Witness

section CriticalLoadingTandemFamily

private noncomputable def critTandemD0 (b : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  ((1 + b n / Real.sqrt ((n : ℝ) + 1)).toNNReal)⁻¹

private noncomputable def critTandemD1 (b : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  ((2 + 3 * (b n / Real.sqrt ((n : ℝ) + 1))).toNNReal)⁻¹

/-- Critical-loading sequence of $2$-station tandem generalised Jackson networks parameterized by
`b : ℕ → ℝ`, with unit interarrival periods `(1, 1)` and service times
`d₀(n) = (1 + a n)⁻¹`, `d₁(n) = (2 + 3 * a n)⁻¹` where `a n = b n / Real.sqrt (n + 1)`. -/
def critTandemNet (b : ℕ → ℝ) (n : ℕ) : GeneralizedJacksonNetwork 2 (ℝ × ℝ) :=
  genTandemNet (critTandemD0 b n) (critTandemD1 b n) 1 (n + 1)

private lemma critTandemD0_coe {b : ℕ → ℝ} {n : ℕ} (hb : 0 ≤ b n) :
    (critTandemD0 b n : ℝ) = (1 + b n / Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  have hnn : 0 ≤ 1 + b n / Real.sqrt ((n : ℝ) + 1) :=
    add_nonneg zero_le_one (div_nonneg hb (Real.sqrt_nonneg _))
  simp [critTandemD0, Real.coe_toNNReal _ hnn]

private lemma critTandemD1_coe {b : ℕ → ℝ} {n : ℕ} (hb : 0 ≤ b n) :
    (critTandemD1 b n : ℝ) = (2 + 3 * (b n / Real.sqrt ((n : ℝ) + 1)))⁻¹ := by
  have hnn : 0 ≤ 2 + 3 * (b n / Real.sqrt ((n : ℝ) + 1)) :=
    add_nonneg zero_le_two (mul_nonneg (by norm_num) (div_nonneg hb (Real.sqrt_nonneg _)))
  simp [critTandemD1, Real.coe_toNNReal _ hnn]

private lemma critTandem_a_pos {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    0 < b n / Real.sqrt ((n : ℝ) + 1) :=
  div_pos (zero_lt_one.trans_le (hb n)) (Real.sqrt_pos.mpr (by positivity))

private lemma critTandem_H_le {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    let d₁R := (critTandemD1 b n : ℝ)
    d₁R * (1 + (1 : ℝ)⁻¹) < 1 ∧ 2 * d₁R / (1 - d₁R * (1 + (1 : ℝ)⁻¹)) ≤ ((n + 1 : ℕ) : ℝ) := by
  intro d₁R
  set a : ℝ := b n / Real.sqrt ((n : ℝ) + 1)
  have hb1 : 1 ≤ b n := hb n
  have ha : 0 < a := critTandem_a_pos hb n
  have hd₁_eq : d₁R = (2 + 3 * a)⁻¹ := critTandemD1_coe (by linarith)
  have h23a_pos : 0 < 2 + 3 * a := by linarith
  have hsub : d₁R * (1 + (1 : ℝ)⁻¹) < 1 := by
    rw [hd₁_eq, inv_one, show (1 : ℝ) + 1 = 2 by norm_num, inv_mul_eq_div]
    exact (div_lt_one h23a_pos).mpr (by linarith)
  refine ⟨hsub, ?_⟩
  have hH_eq : 2 * d₁R / (1 - d₁R * (1 + (1 : ℝ)⁻¹)) = 2 / (3 * a) := by
    rw [hd₁_eq, inv_one]
    have h1 : (1 : ℝ) - (2 + 3 * a)⁻¹ * (1 + 1) = (3 * a) * (2 + 3 * a)⁻¹ := by
      field_simp [h23a_pos.ne']; ring
    rw [h1]
    field_simp [h23a_pos.ne', ha.ne']
  rw [hH_eq]
  have ha_eq : 2 / (3 * a) = (2 / (3 * b n)) * Real.sqrt ((n : ℝ) + 1) := by
    dsimp [a]; field_simp [ha.ne', (zero_lt_one.trans_le hb1).ne']
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hcoeff : 2 / (3 * b n) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [ha_eq]
  calc (2 / (3 * b n)) * Real.sqrt ((n : ℝ) + 1)
      ≤ 1 * Real.sqrt ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
    _ = Real.sqrt ((n : ℝ) + 1) := one_mul _
    _ ≤ (n : ℝ) + 1 := hsqrt_le
    _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma critTandem_isStationarySubcriticalGJN {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    IsStationarySubcriticalGJN (critTandemNet b n) (prodEqMeasure 1 1) := by
  have ha : 0 < b n / Real.sqrt ((n : ℝ) + 1) := critTandem_a_pos hb n
  have hb0 : 0 ≤ b n := by linarith [hb n]
  have hd₀0 : 0 < critTandemD0 b n := by
    rw [← NNReal.coe_pos, critTandemD0_coe hb0]; exact inv_pos.mpr (by linarith)
  have hd₀1 : critTandemD0 b n < 1 := by
    rw [← NNReal.coe_lt_coe, critTandemD0_coe hb0, NNReal.coe_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hd₁0 : 0 < critTandemD1 b n := by
    rw [← NNReal.coe_pos, critTandemD1_coe hb0]; exact inv_pos.mpr (by linarith)
  obtain ⟨hsub, hH_le⟩ := critTandem_H_le hb n
  simp only [← NNReal.coe_one] at hsub hH_le
  exact isStationarySubcriticalGJN_genTandem hd₀0 hd₀1 hd₁0 one_pos hsub hH_le
    (by simpa only [NNReal.coe_one, div_one] using hH_le)

private lemma critTandem_nondegenerate {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    (critTandemD0 b n : ℝ) * (critTandemD1 b n : ℝ) ≤
      (prodEqMeasure 1 1).real
        {ω | 0 < (critTandemNet b n).Q 0 0 ω ∧ 0 < (critTandemNet b n).Q 1 0 ω} ∧
      0 < (critTandemD0 b n : ℝ) * (critTandemD1 b n : ℝ) := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos one_pos
  have ha : 0 < b n / Real.sqrt ((n : ℝ) + 1) := critTandem_a_pos hb n
  have hb0 : 0 ≤ b n := by linarith [hb n]
  set d₀R : ℝ := (critTandemD0 b n : ℝ)
  set d₁R : ℝ := (critTandemD1 b n : ℝ)
  have hd₀0 : 0 < d₀R := by
    dsimp [d₀R]; rw [critTandemD0_coe hb0]; exact inv_pos.mpr (by linarith)
  have hd₀1 : d₀R < 1 := by
    dsimp [d₀R]; rw [critTandemD0_coe hb0]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hd₁0 : 0 < d₁R := by
    dsimp [d₁R]; rw [critTandemD1_coe hb0]; exact inv_pos.mpr (by linarith)
  have hd₁1 : d₁R < 1 := by
    dsimp [d₁R]; rw [critTandemD1_coe hb0]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hrect_sub : Set.Ioo (1 - d₀R) 1 ×ˢ Set.Ioo (1 - d₁R) 1 ⊆
      {ω | 0 < (critTandemNet b n).Q 0 0 ω ∧ 0 < (critTandemNet b n).Q 1 0 ω} := by
    rintro ⟨x₁, x₂⟩ ⟨hx1, hx2⟩
    have hx1' : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx1.1], hx1.2⟩
    have hx2' : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx2.1], hx2.2⟩
    have hn1 : normPhase 1 x₁ = x₁ := normPhase_eq_self hx1'
    have hn2 : normPhase 1 x₂ = x₂ := normPhase_eq_self hx2'
    have hfl0 : ⌊-x₁⌋ = -1 := by simpa [div_one] using floor_neg_div_eq_neg_one one_pos hx1'
    have hq0 : 0 < (critTandemNet b n).Q 0 0 (x₁, x₂) := by
      rw [critTandemNet, genTandemNet_Q_eq, genTandemQ_def, genTandemQReal_zero]
      simp only [NNReal.coe_zero, zero_sub, hn1, Int.fract, hfl0]
      split_ifs with hlt
      · exact Nat.zero_lt_one
      · exfalso; exact hlt (by push_cast; linarith [hx1.1])
    have hfl2 : ⌊(0 : ℝ) - x₂⌋ = -1 := by
      simpa [div_one] using floor_neg_div_eq_neg_one one_pos hx2'
    have hcl2 : closedCount x₂ 1 (x₂ - 1) 0 = 1 := by
      rw [closedCount_def]; simp only [div_one, hfl2]
      rw [show x₂ - 1 - x₂ = ((-1 : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
      ring
    have hM1_ge : (1 : ℝ) ≤ (M1 d₀R 1 x₁ x₂ (x₂ - 1) 0 : ℝ) := by
      have hcl1 := closedCount_nonneg (c := x₁ + d₀R) (p := 1) (u := x₂ - 1) (t := 0)
        one_pos (by linarith [hx2.2])
      exact_mod_cast (show (1 : ℤ) ≤ M1 d₀R 1 x₁ x₂ (x₂ - 1) 0 by rw [M1_def]; omega)
    have hwk_pos : 0 < workVal d₀R d₁R 1 x₁ x₂ 0 (x₂ - 1) := by
      rw [workVal_def]
      have : d₁R ≤ d₁R * (M1 d₀R 1 x₁ x₂ (x₂ - 1) 0 : ℝ) :=
        le_mul_of_one_le_right hd₁0.le hM1_ge
      linarith [hx2.1]
    obtain ⟨hsub, hH_le⟩ := critTandem_H_le hb n
    have hL_pos : 0 < reichWorkload1 d₀R d₁R 1 (n + 1) x₁ x₂ 0 :=
      hwk_pos.trans_le (workVal_le_reichWorkload1 hd₁0.le one_pos hsub hH_le
        (by simpa only [div_one] using hH_le) x₁ x₂ 0 (x₂ - 1) (by linarith [hx2.2]))
    refine ⟨hq0, ?_⟩
    rw [critTandemNet, genTandemNet_Q_eq, genTandemQ_def, genTandemQReal_one]
    simp only [NNReal.coe_zero, NNReal.coe_one, hn1, hn2, Nat.ceil_pos]
    exact div_pos hL_pos hd₁0
  have hmeas_rect : (prodEqMeasure 1 1).real (Set.Ioo (1 - d₀R) 1 ×ˢ Set.Ioo (1 - d₁R) 1) =
      d₀R * d₁R := by
    rw [measureReal_def, prodEqMeasure_Ioo_prod one_pos one_pos (by linarith) (by simp)
      (by linarith) (by simp)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd₀0.le, ENNReal.toReal_ofReal hd₁0.le]
  exact ⟨hmeas_rect.symm.trans_le (measureReal_mono hrect_sub), mul_pos hd₀0 hd₁0⟩

private lemma critTandem_rates_and_drift {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (ha_lim : Tendsto (fun n : ℕ ↦ b n / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0)) :
    let P₀ := Matrix.of fun l k : Fin 2 ↦ if l = 0 ∧ k = 1 then (1 : ℝ) else 0
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let mu : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
    let r : Fin 2 → ℝ := fun k ↦ if k = 0 then -1 else -2
    (∀ n, (critTandemNet b n).routingMatrix (prodEqMeasure 1 1) = P₀) ∧
      Tendsto (fun n ↦ (critTandemNet b n).arrRate (prodEqMeasure 1 1)) atTop (𝓝 lam) ∧
      Tendsto (fun n ↦ (critTandemNet b n).servRate (prodEqMeasure 1 1)) atTop (𝓝 mu) ∧
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) / b n) •
        ((critTandemNet b n).arrRate (prodEqMeasure 1 1) -
          (1 - P₀ᵀ) *ᵥ (critTandemNet b n).servRate (prodEqMeasure 1 1))) atTop (𝓝 r) := by
  intro P₀ lam mu r
  refine ⟨fun n ↦ by
      unfold critTandemNet; exact genTandem_routingMatrix_eq (p₂ := 1) one_pos (n + 1),
    ?_, ?_, ?_⟩
  · have har : ∀ n, (critTandemNet b n).arrRate (prodEqMeasure 1 1) = lam := fun n ↦ by
      ext k; unfold critTandemNet
      rw [genTandem_arrRate_eq one_pos (n + 1) k]; fin_cases k <;> simp [lam]
    simp only [har, tendsto_const_nhds]
  · rw [tendsto_pi_nhds]
    intro k
    have hsr : (fun n ↦ (critTandemNet b n).servRate (prodEqMeasure 1 1) k) =
        fun n ↦ if k = 0 then 1 + b n / Real.sqrt ((n : ℝ) + 1)
          else 2 + 3 * (b n / Real.sqrt ((n : ℝ) + 1)) := by
      ext n; unfold critTandemNet
      rw [genTandem_servRate_eq one_pos (n + 1) k]
      fin_cases k <;> simp [critTandemD0_coe (hb_pos n).le, critTandemD1_coe (hb_pos n).le]
    rw [hsr]; fin_cases k
    · simpa [mu] using tendsto_const_nhds.add ha_lim
    · simpa [mu] using tendsto_const_nhds.add (ha_lim.const_mul 3)
  · have hsqrt_ratio : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1))
        atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
            (by norm_num : (1 : ℝ) + 0 ≠ 0)
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_pos]
      simpa only [Real.sqrt_one] using
        (hdiv.sqrt.congr (fun n ↦ by rw [← Real.sqrt_div (Nat.cast_nonneg n)]))
    rw [tendsto_pi_nhds]
    intro k
    have hcoord : (fun n : ℕ ↦ (Real.sqrt (n : ℝ) / b n) *
        ((critTandemNet b n).arrRate (prodEqMeasure 1 1) k -
          ((1 - P₀ᵀ) *ᵥ (critTandemNet b n).servRate (prodEqMeasure 1 1)) k)) =
        fun n : ℕ ↦
          (if k = 0 then (-1 : ℝ) else -2) * (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
      ext n; unfold critTandemNet
      have har0 := genTandem_arrRate_eq (d₀ := critTandemD0 b n) (d₁ := critTandemD1 b n)
        one_pos (n + 1) 0
      have har1 := genTandem_arrRate_eq (d₀ := critTandemD0 b n) (d₁ := critTandemD1 b n)
        one_pos (n + 1) 1
      have hsr0 := genTandem_servRate_eq (d₀ := critTandemD0 b n) (d₁ := critTandemD1 b n)
        one_pos (n + 1) 0
      have hsr1 := genTandem_servRate_eq (d₀ := critTandemD0 b n) (d₁ := critTandemD1 b n)
        one_pos (n + 1) 1
      have hb_ne : b n ≠ 0 := (hb_pos n).ne'
      have hsq_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      match k with
      | 0 =>
        rw [har0]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, P₀, hsr0,
          critTandemD0_coe (hb_pos n).le, inv_inv, show (0 : Fin 2) ≠ 1 by decide, and_false,
          ↓reduceIte]
        field_simp [hb_ne, hsq_ne]; ring
      | 1 =>
        rw [har1]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, P₀, hsr0, hsr1,
          critTandemD0_coe (hb_pos n).le, critTandemD1_coe (hb_pos n).le, inv_inv,
          show (1 : Fin 2) ≠ 0 by decide, and_true, ↓reduceIte, NNReal.coe_one, inv_one]
        field_simp [hb_ne, hsq_ne]; ring
    have hfun_eq : (fun n : ℕ ↦ (((Real.sqrt (n : ℝ) / b n) •
        ((critTandemNet b n).arrRate (prodEqMeasure 1 1) -
          (1 - P₀ᵀ) *ᵥ (critTandemNet b n).servRate (prodEqMeasure 1 1)) : Fin 2 → ℝ) k)) =
        fun n : ℕ ↦
          (if k = 0 then (-1 : ℝ) else -2) * (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
      simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using hcoord
    rw [hfun_eq]
    match k with
    | 0 => simpa only [r, ↓reduceIte, mul_one] using hsqrt_ratio.const_mul (-1 : ℝ)
    | 1 =>
      simpa only [r, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_one] using
        hsqrt_ratio.const_mul (-2 : ℝ)

private lemma critTandem_gaps_le_one {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) (l : Fin 2)
    (ω : ℝ × ℝ) :
    ((critTandemNet b n).arrGap l 1 ω : ℝ) ≤ 1 ∧ ((critTandemNet b n).servGap l 1 ω : ℝ) ≤ 1 := by
  have ha : 0 < b n / Real.sqrt ((n : ℝ) + 1) := critTandem_a_pos hb n
  have hb0 : 0 ≤ b n := by linarith [hb n]
  refine ⟨by fin_cases l <;> simp [critTandemNet, genTandemNet_arrGap], ?_⟩
  match l with
  | 0 =>
    rw [show ((critTandemNet b n).servGap 0 1 ω : ℝ) = (critTandemD0 b n : ℝ) from rfl,
      critTandemD0_coe hb0]
    exact (inv_lt_one_of_one_lt₀ (by linarith)).le
  | 1 =>
    rw [show ((critTandemNet b n).servGap 1 1 ω : ℝ) = (critTandemD1 b n : ℝ) from rfl,
      critTandemD1_coe hb0]
    exact (inv_lt_one_of_one_lt₀ (by linarith)).le

private lemma tendsto_add_rpow_inv_sqrt_zero {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop)).const_mul ((2 : ℝ) ^ (1 / 4 : ℝ))
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n ↦
      div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil c))] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_left 1 (Nat.ceil c)) hn)
    have hnc : c ≤ (n : ℝ) := (Nat.le_ceil c).trans (by
      exact_mod_cast (le_trans (le_max_right 1 (Nat.ceil c)) hn))
    have hnum : ((n : ℝ) + c) ^ (1 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hden : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
    rw [Real.mul_rpow zero_le_two (by linarith)] at hnum
    calc ((n : ℝ) + c) ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ)
        ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) /
            ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hden]; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
          have hne : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
          field_simp [hne]

private lemma tendsto_add_rpow_inv_sqrt_succ_zero {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) ^ (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_add_rpow_inv_sqrt_zero hc)
  · exact Eventually.of_forall fun n ↦
      div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hn_pos
      (Real.sqrt_le_sqrt (by linarith))

end CriticalLoadingTandemFamily

section Part2And3Witnesses

private lemma part2_b_one_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun n ↦
      (Real.sqrt_eq_rpow ((n : ℝ) + 1)).symm)

/-- Joint intended-domain witness for normal-deviation tightness: the sequence
`critTandemNet (fun _ ↦ 1)` under `prodEqMeasure 1 1` is a sequence of stationary subcritical
$2$-station GJNs with strictly positive joint occupancy probability at $t = 0$ (approaching $1/2$)
satisfying critical loading $\sqrt{n}(\lambda_n - (I - P_0^\top)\mu_n) \to (-1, -2)$, uniform
second moments, and `theorem_tight_part2`. -/
theorem witness_theorem_tight_part2 (k : Fin 2) :
    (∀ n, IsStationarySubcriticalGJN (critTandemNet (fun _ ↦ 1) n) (prodEqMeasure 1 1)) ∧
    (∀ n, 0 < (prodEqMeasure 1 1).real
      {ω | 0 < (critTandemNet (fun _ ↦ 1) n).Q 0 0 ω ∧
        0 < (critTandemNet (fun _ ↦ 1) n).Q 1 0 ω}) ∧
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        (prodEqMeasure 1 1).real
          {ω | x ≤ ((critTandemNet (fun _ ↦ 1) n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)}) atTop)
      atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos one_pos
  have hnet : ∀ n, IsStationarySubcriticalGJN (critTandemNet (fun _ ↦ 1) n) (prodEqMeasure 1 1) :=
    critTandem_isStationarySubcriticalGJN fun _ ↦ le_rfl
  have hnondeg : ∀ n, 0 < (prodEqMeasure 1 1).real
      {ω | 0 < (critTandemNet (fun _ ↦ 1) n).Q 0 0 ω ∧
        0 < (critTandemNet (fun _ ↦ 1) n).Q 1 0 ω} := fun n ↦ by
    have h := critTandem_nondegenerate (b := fun _ ↦ 1) (fun _ ↦ le_rfl) n
    exact h.2.trans_le h.1
  obtain ⟨hP, hlam, hmu, hdrift⟩ := critTandem_rates_and_drift (b := fun _ ↦ 1)
    (fun _ ↦ one_pos) part2_b_one_tendsto_zero
  have hdrift' : Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) • ((critTandemNet (fun _ ↦ 1) n).arrRate (prodEqMeasure 1 1) -
        (1 - (Matrix.of fun l k : Fin 2 ↦ if l = 0 ∧ k = 1 then (1 : ℝ) else 0)ᵀ) *ᵥ
          (critTandemNet (fun _ ↦ 1) n).servRate (prodEqMeasure 1 1)))
      atTop (𝓝 fun j : Fin 2 ↦ if j = 0 then (-1 : ℝ) else -2) := by
    simpa only [div_one] using hdrift
  have hxi_int : ∀ n j, Integrable (fun ω ↦
      ((critTandemNet (fun _ ↦ 1) n).arrGap j 1 ω : ℝ) ^ 2) (prodEqMeasure 1 1) := fun n j ↦
    Integrable.of_bound (((measurable_coe_nnreal_real.comp
      ((hnet n).arrGap_meas j 1)).pow_const 2).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        have h := (critTandem_gaps_le_one (b := fun _ ↦ 1) (fun _ ↦ le_rfl) n j ω).1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [((critTandemNet (fun _ ↦ 1) n).arrGap j 1 ω).coe_nonneg])
  have heta_int : ∀ n j, Integrable (fun ω ↦
      ((critTandemNet (fun _ ↦ 1) n).servGap j 1 ω : ℝ) ^ 2) (prodEqMeasure 1 1) := fun n j ↦
    Integrable.of_bound (((measurable_coe_nnreal_real.comp
      ((hnet n).servGap_meas j 1)).pow_const 2).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        have h := (critTandem_gaps_le_one (b := fun _ ↦ 1) (fun _ ↦ le_rfl) n j ω).2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [((critTandemNet (fun _ ↦ 1) n).servGap j 1 ω).coe_nonneg])
  have hxi_sup : ∀ j, ∃ M : ℝ, ∀ n,
      ∫ ω, ((critTandemNet (fun _ ↦ 1) n).arrGap j 1 ω : ℝ) ^ 2 ∂(prodEqMeasure 1 1) ≤ M :=
    fun j ↦ ⟨1, fun n ↦ (integral_mono (hxi_int n j) (integrable_const 1) fun ω ↦ by
      have h := (critTandem_gaps_le_one (b := fun _ ↦ 1) (fun _ ↦ le_rfl) n j ω).1
      nlinarith [((critTandemNet (fun _ ↦ 1) n).arrGap j 1 ω).coe_nonneg]).trans_eq (by simp)⟩
  have heta_sup : ∀ j, ∃ M : ℝ, ∀ n,
      ∫ ω, ((critTandemNet (fun _ ↦ 1) n).servGap j 1 ω : ℝ) ^ 2 ∂(prodEqMeasure 1 1) ≤ M :=
    fun j ↦ ⟨1, fun n ↦ (integral_mono (heta_int n j) (integrable_const 1) fun ω ↦ by
      have h := (critTandem_gaps_le_one (b := fun _ ↦ 1) (fun _ ↦ le_rfl) n j ω).2
      nlinarith [((critTandemNet (fun _ ↦ 1) n).servGap j 1 ω).coe_nonneg]).trans_eq (by simp)⟩
  exact ⟨hnet, hnondeg, theorem_tight_part2 hnet hP (fun _ ↦ one_pos)
    (fun j ↦ by fin_cases j <;> norm_num) hlam hmu
    (fun j ↦ by fin_cases j <;> norm_num) hdrift' hxi_int hxi_sup heta_int heta_sup k⟩

/-- Moderate-deviation polynomial-moment scaling sequence $b_n = (\ln(n + 3))^{1/4}$. -/
def b3a (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 3)) ^ (1 / 4 : ℝ)

private lemma one_le_b3a (n : ℕ) : 1 ≤ b3a n := by
  have hexp : Real.exp 1 ≤ (n : ℝ) + 3 :=
    (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans (by linarith)
  have hlog : 1 ≤ Real.log ((n : ℝ) + 3) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  exact Real.one_le_rpow hlog (by norm_num)

private lemma b3a_tendsto_atTop : Tendsto b3a atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma b3a_div_sqrt_zero :
    Tendsto (fun n : ℕ ↦ b3a n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_add_rpow_inv_sqrt_zero (c := 3) (by norm_num))
  · exact Eventually.of_forall fun n ↦
      div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.sqrt_nonneg _)
  · exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by norm_num))
      (Real.sqrt_nonneg _)

private lemma b3a_div_sqrt_succ_zero :
    Tendsto (fun n : ℕ ↦ b3a n / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_add_rpow_inv_sqrt_succ_zero (c := 3) (by norm_num))
  · exact Eventually.of_forall fun n ↦
      div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.sqrt_nonneg _)
  · exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by norm_num))
      (Real.sqrt_nonneg _)

private lemma sqrt_log_div_b3a_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / b3a n) atTop atTop := by
  have hlim : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop
      (Real.rpow_pos_of_pos zero_lt_two _)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsq : (n : ℝ) + 3 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_le : Real.log ((n : ℝ) + 3) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log ((n : ℝ) + 3) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hb_le : b3a n ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
    calc b3a n ≤ (2 * Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_le (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow zero_le_two hlog_pos.le
  have hnum_eq : Real.sqrt (Real.log (n : ℝ)) =
      (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog_pos]; norm_num
  have hden_pos : 0 < b3a n := zero_lt_one.trans_le (one_le_b3a n)
  calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)
      = ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) := by
        rw [Real.rpow_neg zero_le_two]
        have h1 : (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) ≠ 0 :=
          (Real.rpow_pos_of_pos hlog_pos _).ne'
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        field_simp [h1, h2]
    _ ≤ Real.sqrt (Real.log (n : ℝ)) / b3a n := by
        rw [hnum_eq]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hb_le

/-- Joint intended-domain witness for moderate-deviation exponential tightness (polynomial-moment
branch): with $b_n = (\ln(n + 3))^{1/4}$ and $\varepsilon = 1$, `critTandemNet b3a` under
`prodEqMeasure 1 1` is a sequence of stationary subcritical $2$-station GJNs with positive joint
occupancy probability at $t = 0$ satisfying every hypothesis and the conclusion of
`theorem_tight_part3a`. -/
theorem witness_theorem_tight_part3a (k : Fin 2) :
    (∀ n, IsStationarySubcriticalGJN (critTandemNet b3a n) (prodEqMeasure 1 1)) ∧
    (∀ n, 0 < (prodEqMeasure 1 1).real
      {ω | 0 < (critTandemNet b3a n).Q 0 0 ω ∧ 0 < (critTandemNet b3a n).Q 1 0 ω}) ∧
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        ((prodEqMeasure 1 1).real
          {ω | x ≤ ((critTandemNet b3a n).Q k 0 ω : ℝ) / (b3a n * Real.sqrt (n : ℝ))}) ^
          ((b3a n) ^ 2)⁻¹) atTop)
      atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos one_pos
  have hnet : ∀ n, IsStationarySubcriticalGJN (critTandemNet b3a n) (prodEqMeasure 1 1) :=
    critTandem_isStationarySubcriticalGJN one_le_b3a
  have hnondeg : ∀ n, 0 < (prodEqMeasure 1 1).real
      {ω | 0 < (critTandemNet b3a n).Q 0 0 ω ∧ 0 < (critTandemNet b3a n).Q 1 0 ω} := fun n ↦ by
    have h := critTandem_nondegenerate one_le_b3a n
    exact h.2.trans_le h.1
  obtain ⟨hP, hlam, hmu, hdrift⟩ := critTandem_rates_and_drift
    (fun n ↦ zero_lt_one.trans_le (one_le_b3a n)) b3a_div_sqrt_succ_zero
  have hxi_int : ∀ n j, Integrable (fun ω ↦
      ((critTandemNet b3a n).arrGap j 1 ω : ℝ) ^ (2 + (1 : ℝ))) (prodEqMeasure 1 1) := fun n j ↦
    Integrable.of_bound (((measurable_coe_nnreal_real.comp
      ((hnet n).arrGap_meas j 1)).pow_const _).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        have h := (critTandem_gaps_le_one one_le_b3a n j ω).1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
          ((critTandemNet b3a n).arrGap j 1 ω).coe_nonneg _)]
        exact Real.rpow_le_one ((critTandemNet b3a n).arrGap j 1 ω).coe_nonneg h (by norm_num))
  have heta_int : ∀ n j, Integrable (fun ω ↦
      ((critTandemNet b3a n).servGap j 1 ω : ℝ) ^ (2 + (1 : ℝ))) (prodEqMeasure 1 1) := fun n j ↦
    Integrable.of_bound (((measurable_coe_nnreal_real.comp
      ((hnet n).servGap_meas j 1)).pow_const _).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        have h := (critTandem_gaps_le_one one_le_b3a n j ω).2
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
          ((critTandemNet b3a n).servGap j 1 ω).coe_nonneg _)]
        exact Real.rpow_le_one ((critTandemNet b3a n).servGap j 1 ω).coe_nonneg h (by norm_num))
  have hxi_sup : ∀ j, ∃ M : ℝ, ∀ n,
      ∫ ω, ((critTandemNet b3a n).arrGap j 1 ω : ℝ) ^ (2 + (1 : ℝ)) ∂(prodEqMeasure 1 1) ≤ M :=
    fun j ↦ ⟨1, fun n ↦ (integral_mono (hxi_int n j) (integrable_const 1) fun ω ↦
      Real.rpow_le_one ((critTandemNet b3a n).arrGap j 1 ω).coe_nonneg
        (critTandem_gaps_le_one one_le_b3a n j ω).1 (by norm_num)).trans_eq (by simp)⟩
  have heta_sup : ∀ j, ∃ M : ℝ, ∀ n,
      ∫ ω, ((critTandemNet b3a n).servGap j 1 ω : ℝ) ^ (2 + (1 : ℝ)) ∂(prodEqMeasure 1 1) ≤ M :=
    fun j ↦ ⟨1, fun n ↦ (integral_mono (heta_int n j) (integrable_const 1) fun ω ↦
      Real.rpow_le_one ((critTandemNet b3a n).servGap j 1 ω).coe_nonneg
        (critTandem_gaps_le_one one_le_b3a n j ω).2 (by norm_num)).trans_eq (by simp)⟩
  exact ⟨hnet, hnondeg, theorem_tight_part3a hnet hP (fun _ ↦ one_pos)
    (fun j ↦ by fin_cases j <;> norm_num) hlam hmu b3a_tendsto_atTop b3a_div_sqrt_zero
    (fun j ↦ by fin_cases j <;> norm_num) hdrift one_pos hxi_int hxi_sup heta_int heta_sup
    sqrt_log_div_b3a_atTop k⟩

/-- Moderate-deviation stretched-exponential scaling sequence $b_n = (n + 1)^{1/4}$. -/
def b3b (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 / 4 : ℝ)

private lemma one_le_b3b (n : ℕ) : 1 ≤ b3b n :=
  Real.one_le_rpow (by linarith) (by norm_num)

private lemma b3b_tendsto_atTop : Tendsto b3b atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma b3b_scale_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2) / (b3b n) ^ ((2 : ℝ) - 1)) atTop atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two _)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_le : (b3b n) ^ ((2 : ℝ) - 1) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    calc ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow zero_le_two (by linarith)
  have hnum_eq : (n : ℝ) ^ ((1 : ℝ) / 2) =
      (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hden_pos : 0 < (b3b n) ^ ((2 : ℝ) - 1) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact zero_lt_one.trans_le (one_le_b3b n)
  calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
      = ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Real.rpow_neg zero_le_two]
        have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        field_simp [h1, h2]
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (b3b n) ^ ((2 : ℝ) - 1) := by
        rw [hnum_eq]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hb_le

private lemma b3b_exp_moments :
    (∀ n j, Integrable (fun ω ↦
      Real.exp (1 * ((critTandemNet b3b n).arrGap j 1 ω : ℝ) ^ (1 : ℝ))) (prodEqMeasure 1 1)) ∧
    (∀ j, ∃ M : ℝ, ∀ n, ∫ ω,
      Real.exp (1 * ((critTandemNet b3b n).arrGap j 1 ω : ℝ) ^ (1 : ℝ)) ∂(prodEqMeasure 1 1) ≤
        M) ∧
    (∀ n j, Integrable (fun ω ↦
      Real.exp (1 * ((critTandemNet b3b n).servGap j 1 ω : ℝ) ^ (1 : ℝ))) (prodEqMeasure 1 1)) ∧
    (∀ j, ∃ M : ℝ, ∀ n, ∫ ω,
      Real.exp (1 * ((critTandemNet b3b n).servGap j 1 ω : ℝ) ^ (1 : ℝ)) ∂(prodEqMeasure 1 1) ≤
        M) := by
  have hnet := critTandem_isStationarySubcriticalGJN one_le_b3b
  have _ := isProbabilityMeasure_prodEqMeasure one_pos one_pos
  have hxi_int : ∀ n j, Integrable (fun ω ↦
      Real.exp (1 * ((critTandemNet b3b n).arrGap j 1 ω : ℝ) ^ (1 : ℝ))) (prodEqMeasure 1 1) :=
    fun n j ↦ Integrable.of_bound (((((measurable_coe_nnreal_real.comp
      ((hnet n).arrGap_meas j 1)).pow_const 1).const_mul 1).exp).aestronglyMeasurable)
      (Real.exp 1) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one, one_mul]
        exact Real.exp_le_exp.mpr (critTandem_gaps_le_one one_le_b3b n j ω).1)
  have heta_int : ∀ n j, Integrable (fun ω ↦
      Real.exp (1 * ((critTandemNet b3b n).servGap j 1 ω : ℝ) ^ (1 : ℝ))) (prodEqMeasure 1 1) :=
    fun n j ↦ Integrable.of_bound (((((measurable_coe_nnreal_real.comp
      ((hnet n).servGap_meas j 1)).pow_const 1).const_mul 1).exp).aestronglyMeasurable)
      (Real.exp 1) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one, one_mul]
        exact Real.exp_le_exp.mpr (critTandem_gaps_le_one one_le_b3b n j ω).2)
  have hxi_sup : ∀ j, ∃ M : ℝ, ∀ n, ∫ ω,
      Real.exp (1 * ((critTandemNet b3b n).arrGap j 1 ω : ℝ) ^ (1 : ℝ)) ∂(prodEqMeasure 1 1) ≤
        M := fun j ↦ ⟨Real.exp 1, fun n ↦ (integral_mono (hxi_int n j)
      (integrable_const (Real.exp 1)) fun ω ↦ by
        rw [Real.rpow_one, one_mul]
        exact Real.exp_le_exp.mpr (critTandem_gaps_le_one one_le_b3b n j ω).1).trans_eq
      (by simp)⟩
  have heta_sup : ∀ j, ∃ M : ℝ, ∀ n, ∫ ω,
      Real.exp (1 * ((critTandemNet b3b n).servGap j 1 ω : ℝ) ^ (1 : ℝ)) ∂(prodEqMeasure 1 1) ≤
        M := fun j ↦ ⟨Real.exp 1, fun n ↦ (integral_mono (heta_int n j)
      (integrable_const (Real.exp 1)) fun ω ↦ by
        rw [Real.rpow_one, one_mul]
        exact Real.exp_le_exp.mpr (critTandem_gaps_le_one one_le_b3b n j ω).2).trans_eq
      (by simp)⟩
  exact ⟨hxi_int, hxi_sup, heta_int, heta_sup⟩

/-- Joint intended-domain witness for moderate-deviation exponential tightness
(stretched-exponential branch): with $b_n = (n + 1)^{1/4}$, $\alpha = 1$, and $\beta = 1$,
`critTandemNet b3b` under `prodEqMeasure 1 1` is a sequence of stationary subcritical $2$-station
GJNs with positive joint occupancy probability at $t = 0$ satisfying every hypothesis and the
conclusion of `theorem_tight_part3b`. -/
theorem witness_theorem_tight_part3b (k : Fin 2) :
    (∀ n, IsStationarySubcriticalGJN (critTandemNet b3b n) (prodEqMeasure 1 1)) ∧
    (∀ n, 0 < (prodEqMeasure 1 1).real
      {ω | 0 < (critTandemNet b3b n).Q 0 0 ω ∧ 0 < (critTandemNet b3b n).Q 1 0 ω}) ∧
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        ((prodEqMeasure 1 1).real
          {ω | x ≤ ((critTandemNet b3b n).Q k 0 ω : ℝ) / (b3b n * Real.sqrt (n : ℝ))}) ^
          ((b3b n) ^ 2)⁻¹) atTop)
      atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos one_pos
  have hnet : ∀ n, IsStationarySubcriticalGJN (critTandemNet b3b n) (prodEqMeasure 1 1) :=
    critTandem_isStationarySubcriticalGJN one_le_b3b
  have hnondeg : ∀ n, 0 < (prodEqMeasure 1 1).real
      {ω | 0 < (critTandemNet b3b n).Q 0 0 ω ∧ 0 < (critTandemNet b3b n).Q 1 0 ω} := fun n ↦ by
    have h := critTandem_nondegenerate one_le_b3b n
    exact h.2.trans_le h.1
  obtain ⟨hP, hlam, hmu, hdrift⟩ := critTandem_rates_and_drift
    (fun n ↦ zero_lt_one.trans_le (one_le_b3b n)) (tendsto_add_rpow_inv_sqrt_succ_zero zero_le_one)
  obtain ⟨hxi_int, hxi_sup, heta_int, heta_sup⟩ := b3b_exp_moments
  exact ⟨hnet, hnondeg, theorem_tight_part3b hnet hP (fun _ ↦ one_pos)
    (fun j ↦ by fin_cases j <;> norm_num) hlam hmu b3b_tendsto_atTop
    (tendsto_add_rpow_inv_sqrt_zero zero_le_one) (fun j ↦ by fin_cases j <;> norm_num)
    hdrift one_pos one_pos le_rfl hxi_int hxi_sup heta_int heta_sup b3b_scale_atTop k⟩

/-- Combined joint intended-domain witness for moderate-deviation exponential tightness, directly
instantiating `theorem_tight_part3` on `critTandemNet b3b` under `prodEqMeasure 1 1`. -/
theorem witness_theorem_tight_part3 (k : Fin 2) :
    (∀ n, IsStationarySubcriticalGJN (critTandemNet b3b n) (prodEqMeasure 1 1)) ∧
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        ((prodEqMeasure 1 1).real
          {ω | x ≤ ((critTandemNet b3b n).Q k 0 ω : ℝ) / (b3b n * Real.sqrt (n : ℝ))}) ^
          ((b3b n) ^ 2)⁻¹) atTop)
      atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_prodEqMeasure one_pos one_pos
  have hnet := critTandem_isStationarySubcriticalGJN one_le_b3b
  obtain ⟨hP, hlam, hmu, hdrift⟩ := critTandem_rates_and_drift
    (fun n ↦ zero_lt_one.trans_le (one_le_b3b n)) (tendsto_add_rpow_inv_sqrt_succ_zero zero_le_one)
  obtain ⟨hxi_int, hxi_sup, heta_int, heta_sup⟩ := b3b_exp_moments
  exact ⟨hnet, theorem_tight_part3 hnet hP (fun _ ↦ one_pos)
    (fun j ↦ by fin_cases j <;> norm_num) hlam hmu b3b_tendsto_atTop
    (tendsto_add_rpow_inv_sqrt_zero zero_le_one) (fun j ↦ by fin_cases j <;> norm_num)
    hdrift (Or.inr ⟨1, one_pos, 1, ⟨one_pos, le_rfl⟩,
      hxi_int, hxi_sup, heta_int, heta_sup, b3b_scale_atTop⟩) k⟩

end Part2And3Witnesses

end Papers.arxiv_2511_00873
