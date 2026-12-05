module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "The Bohr's Phenomenon involving multiple Schwarz functions", arXiv:2504.19133,
   https://arxiv.org/abs/2504.19133, DOI: https://doi.org/10.1016/j.jmaa.2025.129965. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient

/-!
# Preliminaries and Auxiliary Lemmas for Multiple-Schwarz Bohr Inequalities

Formalization of the Section 1 preliminary results (`\label{e2}` and lines 95–109) and the
Section 2 lemmas (`\label{lem1}`, `\label{lem2}`, `\label{lem5}`) of `arXiv:2504.19133`
(*The Bohr's Phenomenon involving multiple Schwarz functions*, V. Allu, R. Biswas, R. Mandal)
on the canonical `PaperLib` unit-disk carriers (`Complex.IsBoundedHolomorphicOn`,
`Complex.BoundedHolomorphicAlg.supNorm`, `Complex.IsDiskSchur`, `Complex.taylorCoeffZero`,
`Complex.bohrMajorantSum`, `Complex.taylorPartialSum`, `Complex.bohrRogosinskiSum`, and
`Complex.diskDirichletArea`).

## Main declarations

- **Section 1 preliminaries**:
  - `Papers.arxiv_2504_19133.summable_classical_bohr`,
    `Papers.arxiv_2504_19133.classical_bohr_inequality`,
    `Papers.arxiv_2504_19133.classical_bohr_sharp`: classical Bohr inequality (`\label{e2}`)
    and sharpness of the Bohr radius `1 / 3`.
  - `Papers.arxiv_2504_19133.strict_maximum_principle_unit_disk`: strict maximum modulus
    reduction to a unimodular constant on `Metric.ball (0 : ℂ) 1`.
  - `Papers.arxiv_2504_19133.classical_rogosinski_inequality`,
    `Papers.arxiv_2504_19133.classical_rogosinski_sharp`: classical Rogosinski partial-sum
    inequality on `Metric.ball (0 : ℂ) (1 / 2)` and sharpness of `1 / 2`.
  - `Papers.arxiv_2504_19133.summable_bohrRogosinskiSum_tail`,
    `Papers.arxiv_2504_19133.norm_partialSum_le_bohrRogosinskiSum`: domination of Taylor
    partial sums by the Kayumov–Ponnusamy Bohr–Rogosinski sum.
  - `Papers.arxiv_2504_19133.summable_planar_dirichlet_area_series`,
    `Papers.arxiv_2504_19133.planar_dirichlet_area_parseval_and_univalent`: Parseval series
    identity `S_r / π = ∑_{n=1}^∞ n |a_n|^2 r^{2n}` and univalent image-area identity for the
    planar Dirichlet integral.
- **Section 2 lemmas**:
  - `Papers.arxiv_2504_19133.pick_schwarz_lemma` (`\label{lem1}`): Pick's invariant Schwarz
    lemma on `Metric.ball (0 : ℂ) 1`.
  - `Papers.arxiv_2504_19133.dai_pan_and_wiener_lemma` (`\label{lem2}`): Dai–Pan higher-order
    Schwarz–Pick derivative bound and Wiener's Taylor coefficient bound.
  - `Papers.arxiv_2504_19133.summable_liu_liu_ponnusamy_tail`,
    `Papers.arxiv_2504_19133.liu_liu_ponnusamy_tail_lemma` (`\label{lem5}`): Liu–Liu–Ponnusamy
    refined Bohr tail inequality with explicit `Real.sign` weight.

## Source correspondence

Corresponds to `P10_Allu-Biswas-Mandal.tex`:
- Section 1, `\label{e2}` (lines 90–94):
  `Papers.arxiv_2504_19133.summable_classical_bohr`,
  `Papers.arxiv_2504_19133.classical_bohr_inequality`,
  `Papers.arxiv_2504_19133.classical_bohr_sharp`.
- Section 1, strict maximum principle (lines 95–96):
  `Papers.arxiv_2504_19133.strict_maximum_principle_unit_disk`.
- Section 1, classical Rogosinski radius (lines 97–99):
  `Papers.arxiv_2504_19133.classical_rogosinski_inequality`,
  `Papers.arxiv_2504_19133.classical_rogosinski_sharp`.
- Section 1, Bohr–Rogosinski sum bound (lines 99–101):
  `Papers.arxiv_2504_19133.summable_bohrRogosinskiSum_tail`,
  `Papers.arxiv_2504_19133.norm_partialSum_le_bohrRogosinskiSum`.
- Section 1, planar Dirichlet integral `S_r` (lines 107–109):
  `Papers.arxiv_2504_19133.summable_planar_dirichlet_area_series`,
  `Papers.arxiv_2504_19133.planar_dirichlet_area_parseval_and_univalent`.
- Section 2, Lemma 2.1 (`\label{lem1}`, lines 133–134):
  `Papers.arxiv_2504_19133.pick_schwarz_lemma`.
- Section 2, Lemma 2.2 (`\label{lem2}`, lines 135–136):
  `Papers.arxiv_2504_19133.dai_pan_and_wiener_lemma`.
- Section 2, Lemma 2.3 (`\label{lem5}`, lines 137–140):
  `Papers.arxiv_2504_19133.summable_liu_liu_ponnusamy_tail`,
  `Papers.arxiv_2504_19133.liu_liu_ponnusamy_tail_lemma`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2504_19133

/-! ### 1. Section 1 preliminaries -/

/-- Absolute convergence of the classical Bohr majorant series on `Metric.ball (0 : ℂ) 1` for
every bounded holomorphic function `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_classical_bohr {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Metric.ball 0 1) f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖z‖ ^ n) :=
  summable_norm_taylorCoeffZero_mul_pow hf.differentiableOn
    ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩

/-- **Classical Bohr inequality**: for every bounded holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` and every `z : ℂ` with `‖z‖ ≤ 1 / 3`,
`∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖z‖ ^ n ≤ BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f`. -/
theorem classical_bohr_inequality {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Metric.ball 0 1) f) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖z‖ ^ n ≤
      BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f := by
  rw [← bohrMajorantSum_def]
  exact hf.bohrMajorantSum_le_supNorm ⟨norm_nonneg z, hz⟩

/-- **Sharpness of the classical Bohr radius `1 / 3`**: for every radius `r ∈ (1 / 3, 1)`, there
exist a bounded holomorphic function `f` on `Metric.ball (0 : ℂ) 1` (in fact `f ∈ IsDiskSchur`
mapping `Metric.ball (0 : ℂ) 1` strictly into itself) and `z : ℂ` with `‖z‖ = r` for which the
Bohr majorant series is summable and strictly exceeds
`BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f`. -/
theorem classical_bohr_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ),
      IsBoundedHolomorphicOn (Metric.ball 0 1) f ∧
        IsDiskSchur f ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        ‖z‖ = r ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖z‖ ^ n) ∧
        BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f <
          ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖z‖ ^ n := by
  obtain ⟨f, hf, hlt, hgt⟩ := exists_isDiskSchur_one_lt_bohrMajorantSum hr
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hz_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hz_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr.2
  refine ⟨f, (r : ℂ), hf.isBoundedHolomorphicOn, hf, hlt, hz_norm,
    summable_classical_bohr hf.isBoundedHolomorphicOn hz_ball, ?_⟩
  rw [hz_norm, ← bohrMajorantSum_def]
  exact hf.supNorm_le_one.trans_lt hgt

/-- **Strict maximum modulus principle on the open unit disk**: if `f ∈ IsDiskSchur` attains
`‖f z₀‖ = 1` at some interior point `z₀ ∈ Metric.ball (0 : ℂ) 1`, then `f` coincides on
`Metric.ball (0 : ℂ) 1` with a unimodular constant `c` (`‖c‖ = 1`). -/
theorem strict_maximum_principle_unit_disk {f : ℂ → ℂ} (hf : IsDiskSchur f) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hmax : ‖f z₀‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (Metric.ball 0 1) :=
  ⟨f z₀, hmax, hf.eqOn_const_of_norm_eq_one hz₀ hmax⟩

/-- **Classical Rogosinski inequality**: if `f` is holomorphic on `Metric.ball (0 : ℂ) 1` with
`‖f z‖ < 1` throughout `Metric.ball (0 : ℂ) 1`, then for every `1 ≤ N` and every
`z ∈ Metric.ball (0 : ℂ) (1 / 2)`,
`‖∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n‖ < 1`. -/
theorem classical_rogosinski_inequality {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1) {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    ‖∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n‖ < 1 := by
  rw [← taylorPartialSum_apply]
  exact norm_taylorPartialSum_lt_one hf hlt hN hz

/-- **Sharpness of the classical Rogosinski radius `1 / 2`**: for every `r ∈ (1 / 2, 1)`, there
exist `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` on
`Metric.ball (0 : ℂ) 1`, an order `N ≥ 1`, and `z : ℂ` with `‖z‖ = r` such that
`1 < ‖∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n‖`. -/
theorem classical_rogosinski_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ (f : ℂ → ℂ) (N : ℕ) (z : ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        1 ≤ N ∧
        ‖z‖ = r ∧
        1 < ‖∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n‖ := by
  obtain ⟨f, z, hf, hlt, hz, hgt⟩ := exists_norm_lt_one_and_one_lt_norm_taylorPartialSum hr
  rw [taylorPartialSum_apply] at hgt
  exact ⟨f, 2, z, hf, hlt, by omega, hz, hgt⟩

/-- Summability of the infinite majorant tail inside `Complex.bohrRogosinskiSum f N z` for every
`f` holomorphic on `Metric.ball (0 : ℂ) 1` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem summable_bohrRogosinskiSum_tail {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N)) :=
  summable_norm_taylorCoeffZero_add_mul_norm_pow hf N hz

/-- **Bohr–Rogosinski domination of Taylor partial sums**: for every `f` holomorphic on
`Metric.ball (0 : ℂ) 1`, every `N : ℕ`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n‖ ≤ bohrRogosinskiSum f N z`. -/
theorem norm_partialSum_le_bohrRogosinskiSum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n‖ ≤ bohrRogosinskiSum f N z := by
  rw [← taylorPartialSum_apply]
  exact norm_taylorPartialSum_le_bohrRogosinskiSum hf N hz

/-- Subdisk square-integrability, Parseval series summability, and image-measure finiteness for
the planar Dirichlet integral `Complex.diskDirichletArea f r` on `r ∈ (0, 1)`. -/
theorem summable_planar_dirichlet_area_series {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (Metric.ball 0 r) MeasureTheory.volume ∧
      Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ∧
      MeasureTheory.volume (f '' Metric.ball (0 : ℂ) r) < ⊤ :=
  ⟨integrableOn_norm_deriv_sq_ball hf hr.2,
    summable_succ_mul_norm_taylorCoeffZero_sq_pow hf ⟨hr.1.le, hr.2⟩,
    volume_image_ball_lt_top hf hr.2⟩

/-- **Planar Dirichlet area Parseval series and univalent image-area identity**: for every `f`
holomorphic on `Metric.ball (0 : ℂ) 1` and every `r ∈ (0, 1)`,
`diskDirichletArea f r / Real.pi =`
`∑' n, (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))`,
and if `f` is injective on `Metric.ball (0 : ℂ) r`, then `diskDirichletArea f r` equals the
planar Lebesgue area `(volume (f '' Metric.ball (0 : ℂ) r)).toReal`. -/
theorem planar_dirichlet_area_parseval_and_univalent {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diskDirichletArea f r / Real.pi =
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ∧
      (Set.InjOn f (Metric.ball 0 r) →
        diskDirichletArea f r = (MeasureTheory.volume (f '' Metric.ball (0 : ℂ) r)).toReal) :=
  ⟨diskDirichletArea_div_pi_eq_tsum_succ hf ⟨hr.1.le, hr.2⟩,
    diskDirichletArea_eq_volume_image hf hr⟩

/-! ### 2. Section 2 lemmas (`\label{lem1}`, `\label{lem2}`, `\label{lem5}`) -/

/-- **Pick's invariant Schwarz lemma**: for every `f ∈ IsDiskSchur`
and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)`. -/
theorem pick_schwarz_lemma {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) :=
  hf.norm_le_add_div_one_add_mul hz

/-- **Dai–Pan higher-order Schwarz–Pick and Wiener coefficient inequalities**: for every
`f ∈ IsDiskSchur`, every `1 ≤ n`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv n f z‖ / n! ≤ (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2))` and
`‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2`. -/
theorem dai_pan_and_wiener_lemma {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
        (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) ∧
      ‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2 :=
  ⟨hf.norm_iteratedDeriv_div_factorial_le hn hz, hf.norm_taylorCoeffZero_le hn⟩

/-- Summability of both infinite Taylor series in the Liu–Liu–Ponnusamy refined Bohr tail
inequality for every `f ∈ IsDiskSchur`, `N : ℕ`, and `r ∈ [0, 1)`. -/
theorem summable_liu_liu_ponnusamy_tail {f : ℂ → ℂ} (hf : IsDiskSchur f) (N : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)) ∧
      Summable (fun n : ℕ ↦
        ‖taylorCoeffZero f (n + (N - 1) / 2 + 1)‖ ^ 2 *
          r ^ (2 * (n + (N - 1) / 2 + 1))) :=
  ⟨hf.summable_norm_taylorCoeffZero_add_mul_pow hr N, by
    simpa only [add_assoc] using
      hf.summable_norm_taylorCoeffZero_add_sq_mul_pow hr ((N - 1) / 2 + 1)⟩

/-- **Liu–Liu–Ponnusamy refined Bohr tail inequality**: for every `f ∈ IsDiskSchur`, every
`1 ≤ N`, and every `r ∈ [0, 1)`, with `t = (N - 1) / 2`,
`(∑' n, ‖a_{n+N}‖ r^{n+N}) + sgn(t) ∑_{n=1}^t ‖a_n‖^2 (r^N / (1 - r)) +
  (1 / (1 + ‖a_0‖) + r / (1 - r)) ∑' n, ‖a_{n+t+1}‖^2 r^{2(n+t+1)} ≤
  (1 - ‖a_0‖^2) r^N / (1 - r)`. -/
theorem liu_liu_ponnusamy_tail_lemma {f : ℂ → ℂ} (hf : IsDiskSchur f) {N : ℕ}
    (hN : 1 ≤ N) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)) +
      Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
        (∑ n ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f n‖ ^ 2 * (r ^ N / (1 - r))) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + (N - 1) / 2 + 1)‖ ^ 2 *
          r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ N / (1 - r) :=
  hf.refined_bohr_tail_sign_le hN hr

end Papers.arxiv_2504_19133
