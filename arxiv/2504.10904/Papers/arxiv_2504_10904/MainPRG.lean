module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.Discretization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Explicit Gaussian PRG and Main Theorems (`thm:main_formal`, `thm:main`)

Formalizes the explicit bit-level PRG construction and main theorems of Section 4
(`discrete.tex:234-308`) and Section 1 (`intro.tex:142-146`) of `arXiv:2504.10904`
unconditionally under standard Lean axioms:

* `explicitGaussianPRG`: fully explicit bit-level PRG built from `L` independent
  `Cslib.Probability.trinomialPolyHash` Box–Muller blocks.
* `seed_length_omitted_polylog_disproof`: witness proving that `L · d · R · M` retains a
  `(log(kd/ε))^{16}` factor omitted at `discrete.tex:284-285` (logged in `## Formalization Notes`).
* **Repaired Theorem 4.2** (`thm_main_formal`, `discrete.tex:234-239`): explicit PRG
  `ε`-fooling `funcOfPTFsFamily n k d` with seed length
  `O((k⁴ d¹¹ / ε²) (log(kd/ε))¹⁶ log(kdn/ε))`.
* **Theorem 1.1** (`thm_main`, `intro.tex:142-146`): explicit PRG with seed length
  `poly(k, d, 1/ε) · log n`.
* `main_theorems_nonvacuous`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Explicit Bit-Level Gaussian PRG -/

/-- Total seed bit-length `L · blockSeedBits n m M` of the explicit Box–Muller trinomial PRG. -/
@[expose] def fullSeedBits (n m M L : ℕ) : ℕ :=
  L * blockSeedBits n m M

/-- Explicit bijection between `Fin (fullSeedBits n m M L) → Bool` and
`Fin L → BlockSeed n m M`. -/
@[expose] noncomputable def fullSeedEquiv (n m M L : ℕ) :
    (Fin (fullSeedBits n m M L) → Bool) ≃ (Fin L → BlockSeed n m M) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ ↦ blockSeedEquiv n m M))

/-- **Explicit Gaussian PRG** (`discrete.tex:256-286`): maps a uniformly random seed
`s : Fin (fullSeedBits n m M L) → Bool` to `L⁻¹/² ∑_{i=1}^L discBlock n m M (cs i)`. -/
@[expose] noncomputable def explicitGaussianPRG (n m M L : ℕ)
    (s : Fin (fullSeedBits n m M L) → Bool) : Fin n → ℝ :=
  normSumMap L n fun i ↦ discBlock n m M (fullSeedEquiv n m M L s i)

/-- Uniform product of `unifFinMeasure α` over `Fin L` equals `unifFinMeasure (Fin L → α)`. -/
private theorem pi_unifFinMeasure_eq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (L : ℕ) :
    (Measure.pi fun _ : Fin L ↦ unifFinMeasure α) = unifFinMeasure (Fin L → α) := by
  classical
  have hsing : ∀ cs : Fin L → α,
      (Measure.pi fun _ : Fin L ↦ unifFinMeasure α) {cs} = unifFinMeasure (Fin L → α) {cs} := by
    intro cs
    have hpi_eq : ({cs} : Set (Fin L → α)) = Set.univ.pi fun i : Fin L ↦ {cs i} := by
      ext z; simp [funext_iff]
    conv_lhs => rw [hpi_eq]
    rw [Measure.pi_pi]
    have h1 : ∀ i : Fin L, unifFinMeasure α {cs i} = (Fintype.card α : ℝ≥0∞)⁻¹ := fun i ↦ by
      rw [unifFinMeasure_eq_smul, smul_apply, smul_eq_mul,
        Measure.count_singleton' (measurableSet_singleton _), mul_one]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
      unifFinMeasure_eq_smul, smul_apply, smul_eq_mul,
      Measure.count_singleton' (measurableSet_singleton _), mul_one,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine Measure.ext fun s _ ↦ ?_
  have hfin : s = ⋃ cs ∈ (Finset.univ.filter (· ∈ s)), ({cs} : Set (Fin L → α)) := by
    ext cs; simp
  rw [hfin, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun cs _ ↦ hsing cs

/-- Expectation of any real observable over the explicit bit-level PRG equals the integral
over the product of `L` independent `blockJointMeasure` copies. -/
private theorem bitExpect_explicitGaussianPRG_eq {n m M L : ℕ}
    (h : (Fin n → ℝ) → ℝ) :
    bitExpect (fun s ↦ h (explicitGaussianPRG n m M L s)) =
      ∫ ω : Fin L → BlockSeed n m M × (Fin (2 * n) → ℝ),
        h (normSumMap L n fun i ↦ discBlock n m M (ω i).1)
        ∂(Measure.pi fun _ : Fin L ↦ blockJointMeasure n m M) := by
  let μJointL : Measure (Fin L → BlockSeed n m M × (Fin (2 * n) → ℝ)) :=
    Measure.pi fun _ : Fin L ↦ blockJointMeasure n m M
  let fstL : (Fin L → BlockSeed n m M × (Fin (2 * n) → ℝ)) → (Fin L → BlockSeed n m M) :=
    fun ω i ↦ (ω i).1
  have hfstL_m : Measurable fstL :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hfstL_map : μJointL.map fstL =
      Measure.pi fun _ : Fin L ↦ unifFinMeasure (BlockSeed n m M) := by
    have : ∀ _ : Fin L, IsProbabilityMeasure ((blockJointMeasure n m M).map Prod.fst) := fun _ ↦
      ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin L ↦ blockJointMeasure n m M)
      (f := fun _ : Fin L ↦ Prod.fst) (fun _ ↦ measurable_fst.aemeasurable)
    rw [show fstL = fun ω i ↦ (ω i).1 from rfl, hpi]
    congr 1; funext _
    rw [blockJointMeasure_eq_prod]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  let g : (Fin L → BlockSeed n m M) → ℝ :=
    fun cs ↦ h (normSumMap L n fun i ↦ discBlock n m M (cs i))
  have hg_m : Measurable g := measurable_of_finite _
  have hint_eq : ∫ ω, g (fstL ω) ∂μJointL =
      ∫ cs, g cs ∂unifFinMeasure (Fin L → BlockSeed n m M) := by
    rw [← pi_unifFinMeasure_eq L, ← hfstL_map,
      integral_map hfstL_m.aemeasurable hg_m.aestronglyMeasurable]
  change bitExpect (fun s ↦ g (fullSeedEquiv n m M L s)) = ∫ ω, g (fstL ω) ∂μJointL
  rw [hint_eq, unifFinMeasure_eq_smul, integral_smul_measure, smul_eq_mul,
    integral_fintype Integrable.of_finite, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [bitExpect_eq_div]
  have hcard : Fintype.card (Fin L → BlockSeed n m M) = 2 ^ fullSeedBits n m M L := by
    rw [← Fintype.card_congr (fullSeedEquiv n m M L), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]
  congr 1
  exact Fintype.sum_equiv (fullSeedEquiv n m M L) _ g (fun _ ↦ rfl)

/-! ### 2. Polylogarithmic Seed-Length Disproof and Main Theorems -/

/-- Formalization-Notes disproof for `discrete.tex:284-285`:
in the proof of Theorem 4.2, `L = Θ((k⁴ d⁹ / ε²) (log(kd/ε))^{15})`, `R = Θ(log(kd/ε))`, and
`M = Θ(k d log(kdn/ε))` yield `L d R M = Θ((k⁵ d¹¹ / ε²) (log(kd/ε))^{16} log(kdn/ε))`,
which cannot be bounded by `C · (k⁵ d¹¹ / ε²) log(kdn/ε)` uniformly as `k, d, 1/ε` vary
(at `n = 1`), because the dropped `(log(kd/ε))^{16}` factor is unbounded. -/
theorem seed_length_omitted_polylog_disproof :
    ∀ C : ℝ, ∃ (k d : ℕ) (ε : ℝ),
      1 ≤ k ∧ 1 ≤ d ∧ 0 < ε ∧ ε < 1 ∧
      C * ((k : ℝ) ^ 5 * (d : ℝ) ^ 11 / ε ^ 2 * Real.log ((k : ℝ) * (d : ℝ) / ε)) <
        (k : ℝ) ^ 5 * (d : ℝ) ^ 11 / ε ^ 2 * (Real.log ((k : ℝ) * (d : ℝ) / ε)) ^ 16 *
          Real.log ((k : ℝ) * (d : ℝ) / ε) := by
  intro C
  set T : ℝ := max C 2 + 2
  have hT_gt_C : C < T := lt_of_le_of_lt (le_max_left C 2) (by dsimp only [T]; linarith)
  have hT_ge4 : 4 ≤ T := by dsimp only [T]; linarith [le_max_right C 2]
  set ε : ℝ := 2 * Real.exp (-T)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have h24 : (2 : ℝ) < Real.exp T := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h16 : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
        calc (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h4T : Real.exp 4 ≤ Real.exp T := Real.exp_le_exp.mpr hT_ge4
      linarith
    dsimp only [ε]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos T)]
    exact h24
  refine ⟨2, 1, ε, by norm_num, le_rfl, hε0, hε1, ?_⟩
  have hlog : Real.log ((2 : ℝ) * (1 : ℝ) / ε) = T := by
    dsimp only [ε]
    rw [mul_one, show (2 : ℝ) / (2 * Real.exp (-T)) = Real.exp T by
      rw [Real.exp_neg]; field_simp, Real.log_exp]
  rw [Nat.cast_ofNat, Nat.cast_one, hlog]
  have hpos : 0 < (2 : ℝ) ^ 5 * (1 : ℝ) ^ 11 / ε ^ 2 * T := by positivity
  have hT16 : C < T ^ 16 := by
    have h1 : T ≤ T ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hrew : (2 : ℝ) ^ 5 * 1 ^ 11 / ε ^ 2 * T ^ 16 * T =
      T ^ 16 * ((2 : ℝ) ^ 5 * 1 ^ 11 / ε ^ 2 * T) := by ring
  rw [hrew]
  exact mul_lt_mul_of_pos_right hT16 hpos

/-- Seed-length arithmetic bound for `thm_main_formal`. -/
private theorem thm_main_formal_seed {n k d R L M : ℕ} {ε T W : ℝ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hW_eq : W = 4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε)
    (hR_le : (R : ℝ) ≤ 200 * Real.log T + 1761)
    (hL_le : (L : ℝ) ≤ (10 : ℝ) ^ 55 * ((2 * k : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ 9 / (ε / 2) ^ 2 *
      (Real.log T + 9) ^ 15)
    (hlogW_ge1 : 1 ≤ Real.log W) (hlogT_ge1 : 1 ≤ Real.log T)
    (hM24 : 24 ≤ M) (hM_ge : 400 * (d : ℝ) * (Real.log W + 12) + 24 ≤ (M : ℝ))
    (hM_le : (M : ℝ) ≤ 402 * (d : ℝ) * (Real.log W + 12)) :
    (fullSeedBits n (2 * d * R) M L : ℝ) ≤
      (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
        (Real.log T + 9) ^ 16 * (Real.log W + 12) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hclog_le : (Nat.clog 2 (max (2 * n) 2) : ℝ) ≤ (M : ℝ) := by
    have hclog_log : (Nat.clog 2 (max (2 * n) 2) : ℝ) ≤ 2 * Real.log W + 4 := by
      by_cases h2n : max (2 * n) 2 ≤ 2
      · have h1 : Nat.clog 2 (max (2 * n) 2) ≤ 1 := Nat.clog_le_of_le_pow (by omega)
        have h2 : (Nat.clog 2 (max (2 * n) 2) : ℝ) ≤ 1 := by exact_mod_cast h1
        linarith only [h2, hlogW_ge1]
      · have hpos_c : 0 < Nat.clog 2 (max (2 * n) 2) := Nat.clog_pos one_lt_two (by omega)
        have hpow_lt : 2 ^ (Nat.clog 2 (max (2 * n) 2) - 1) < max (2 * n) 2 :=
          Nat.pow_pred_clog_lt_self 2 (by omega : 1 < max (2 * n) 2)
        have hmax_le_W : ((max (2 * n) 2 : ℕ) : ℝ) ≤ W := by
          have h2n_eq : max (2 * n) 2 = 2 * n := max_eq_left (by omega)
          rw [h2n_eq, hW_eq]; push_cast
          rw [le_div_iff₀ hε0]
          have hkd : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
          have h2n_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have h1 : 2 * (n : ℝ) ≤ 4 * (k : ℝ) * (d : ℝ) * (n : ℝ) := by
            nlinarith only [hkd, h2n_nn]
          nlinarith only [h1, h2n_nn, hε0, hε1]
        have hpow_r : (2 : ℝ) ^ (Nat.clog 2 (max (2 * n) 2) - 1) ≤ W := by
          have hcast : ((2 ^ (Nat.clog 2 (max (2 * n) 2) - 1) : ℕ) : ℝ) <
              ((max (2 * n) 2 : ℕ) : ℝ) := by exact_mod_cast hpow_lt
          rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
          linarith only [hcast, hmax_le_W]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
              rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
              exact Real.exp_one_lt_d9.le.trans (by norm_num)
            nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.log_le_log (Real.exp_pos _) hexp).trans_eq' (Real.log_exp _)
        have hlog_pow := Real.log_le_log (by positivity) hpow_r
        rw [Real.log_pow] at hlog_pow
        have hsub_cast : ((Nat.clog 2 (max (2 * n) 2) - 1 : ℕ) : ℝ) =
            (Nat.clog 2 (max (2 * n) 2) : ℝ) - 1 := by
          rw [Nat.cast_sub hpos_c, Nat.cast_one]
        rw [hsub_cast] at hlog_pow
        have hc1 : (1 : ℝ) ≤ (Nat.clog 2 (max (2 * n) 2) : ℝ) := by exact_mod_cast hpos_c
        nlinarith only [hlog2, hlog_pow, hc1]
    nlinarith only [hclog_log, hM_ge, hd1, hlogW_ge1]
  have hdeg_le : (Cslib.Probability.trinomialDeg (2 * n) M : ℝ) ≤ 3 * (M : ℝ) := by
    have h1 : Cslib.Probability.trinomialDeg (2 * n) M ≤
        3 * max (Nat.clog 2 (max (2 * n) 2)) (max M 1) :=
      Cslib.Probability.trinomialDeg_le_three_mul (2 * n) M
    have hM1 : max M 1 = M := max_eq_left (by omega)
    rw [hM1] at h1
    have hmax : max (Nat.clog 2 (max (2 * n) 2)) M = M :=
      max_eq_right (by exact_mod_cast hclog_le)
    rw [hmax] at h1
    exact_mod_cast h1
  have hseed_le : (fullSeedBits n (2 * d * R) M L : ℝ) ≤
      12 * (L : ℝ) * (d : ℝ) * ((R : ℝ) + 1) * (M : ℝ) := by
    unfold fullSeedBits
    rw [blockSeedBits_eq_mul]
    have hmax2 : max (2 * ((2 * d * R : ℕ) : ℝ)) 2 ≤ 4 * (d : ℝ) * ((R : ℝ) + 1) := by
      have hnat : max (2 * (2 * d * R)) 2 ≤ 4 * d * (R + 1) := by
        rcases le_total (2 * (2 * d * R)) 2 with h | h
        · rw [max_eq_right h]; nlinarith only [hd]
        · rw [max_eq_left h]; nlinarith only [hd]
      have hcast : ((max (2 * (2 * d * R)) 2 : ℕ) : ℝ) ≤ ((4 * d * (R + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    push_cast
    calc (L : ℝ) * (max (2 * (2 * (d : ℝ) * (R : ℝ))) 2 *
            (Cslib.Probability.trinomialDeg (2 * n) M : ℝ))
        ≤ (L : ℝ) * ((4 * (d : ℝ) * ((R : ℝ) + 1)) * (3 * (M : ℝ))) := by
            have hmax2' : max (2 * (2 * (d : ℝ) * (R : ℝ))) 2 ≤ 4 * (d : ℝ) * ((R : ℝ) + 1) := by
              simpa using hmax2
            gcongr
      _ = 12 * (L : ℝ) * (d : ℝ) * ((R : ℝ) + 1) * (M : ℝ) := by ring
  have hR1_le : (R : ℝ) + 1 ≤ 202 * (Real.log T + 9) := by linarith only [hR_le, hlogT_ge1]
  have hL_simpl : (L : ℝ) ≤ (64 * (10 : ℝ) ^ 55) * ((k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2) *
      (Real.log T + 9) ^ 15 := by
    refine hL_le.trans_eq ?_
    push_cast; ring
  have hconst : 12 * (64 * (10 : ℝ) ^ 55) * 202 * 402 ≤ (10 : ℝ) ^ 63 := by norm_num
  have hlogT9 : 0 ≤ Real.log T + 9 := by linarith only [hlogT_ge1]
  have hlogW12 : 0 ≤ Real.log W + 12 := by linarith only [hlogW_ge1]
  calc (fullSeedBits n (2 * d * R) M L : ℝ)
      ≤ 12 * (L : ℝ) * (d : ℝ) * ((R : ℝ) + 1) * (M : ℝ) := hseed_le
    _ ≤ 12 * ((64 * (10 : ℝ) ^ 55) * ((k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2) *
          (Real.log T + 9) ^ 15) * (d : ℝ) * (202 * (Real.log T + 9)) *
          (402 * (d : ℝ) * (Real.log W + 12)) := by gcongr
    _ = (12 * (64 * (10 : ℝ) ^ 55) * 202 * 402) *
          (((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
            (Real.log T + 9) ^ 16 * (Real.log W + 12)) := by ring
    _ ≤ (10 : ℝ) ^ 63 * (((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
          (Real.log T + 9) ^ 16 * (Real.log W + 12)) := by gcongr
    _ = (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
          (Real.log T + 9) ^ 16 * (Real.log W + 12) := by ring

/-- Discretization error-tail arithmetic bound for `thm_main_formal`. -/
private theorem thm_main_formal_err {n k d L M : ℕ} {ε T W : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) (hL1 : 1 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hW_eq : W = 4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε)
    (hL_le : (L : ℝ) ≤ (10 : ℝ) ^ 55 * ((2 * k : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ 9 / (ε / 2) ^ 2 *
      (Real.log T + 9) ^ 15)
    (hW_ge4 : 4 ≤ W) (hW_pos : 0 < W) (hlogW_ge1 : 1 ≤ Real.log W)
    (hT_le_4W : T ≤ 4 * W) (hT_ge16 : 16 ≤ T)
    (hM24 : 24 ≤ M) (hM_ge : 400 * (d : ℝ) * (Real.log W + 12) + 24 ≤ (M : ℝ))
    (hM_le : (M : ℝ) ≤ 402 * (d : ℝ) * (Real.log W + 12)) :
    let δ : ℝ := ((2 : ℝ) ^ (M / 4))⁻¹
    ε / 2 + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
      2 * (n : ℝ) * (L : ℝ) * δ ≤ ε := by
  intro δ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hM_le_W : (M : ℝ) ≤ 2000 * W ^ 2 := by
    have hlogW_le_W : Real.log W ≤ W := (Real.log_le_sub_one_of_pos hW_pos).trans (by linarith)
    have hd_le_W : (d : ℝ) ≤ W := by
      rw [hW_eq, le_div_iff₀ hε0]
      have hkn : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith only [hk1, hn1]
      have hdkn : (d : ℝ) ≤ (k : ℝ) * (d : ℝ) * (n : ℝ) := by nlinarith only [hkn, hd1]
      nlinarith only [hdkn, hd1, hε0, hε1]
    have h1 : (M : ℝ) ≤ 402 * W * (W + 12) := by
      refine hM_le.trans ?_
      have : Real.log W + 12 ≤ W + 12 := by linarith only [hlogW_le_W]
      gcongr
    nlinarith only [h1, hW_ge4]
  have hL_polyW : (L : ℝ) ≤ 64 * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15 * W ^ 24 := by
    have hL_simpl : (L : ℝ) ≤ (64 * (10 : ℝ) ^ 55) * ((k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2) *
        (Real.log T + 9) ^ 15 := by
      refine hL_le.trans_eq ?_; push_cast; ring
    have hlogT_le : Real.log T + 9 ≤ 7 * W := by
      have h1 : Real.log T ≤ T :=
        (Real.log_le_sub_one_of_pos (by linarith only [hT_ge16])).trans
          (by linarith only [hT_ge16])
      linarith only [h1, hT_le_4W, hW_ge4]
    have hkd_le_W9 : (k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2 ≤ W ^ 9 := by
      have hk_le : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
      have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
      have hε_le : (ε⁻¹) ^ 2 ≤ (ε⁻¹) ^ 9 := pow_le_pow_right₀ hεinv1 (by norm_num)
      have h4n1 : (1 : ℝ) ≤ (4 : ℝ) ^ 9 * (n : ℝ) ^ 9 := by
        have hn9 : (1 : ℝ) ≤ (n : ℝ) ^ 9 := one_le_pow₀ hn1
        nlinarith only [hn9, show (1 : ℝ) ≤ (4 : ℝ) ^ 9 by norm_num]
      have hW9 : W ^ 9 = (4 : ℝ) ^ 9 * (k : ℝ) ^ 9 * (d : ℝ) ^ 9 * (n : ℝ) ^ 9 * (ε⁻¹) ^ 9 := by
        rw [hW_eq, div_eq_mul_inv, mul_pow, mul_pow, mul_pow, mul_pow]
      rw [hW9, div_eq_mul_inv, ← inv_pow]
      calc (k : ℝ) ^ 4 * (d : ℝ) ^ 9 * (ε⁻¹) ^ 2
          ≤ (k : ℝ) ^ 9 * (d : ℝ) ^ 9 * (ε⁻¹) ^ 9 := by gcongr
        _ = 1 * ((k : ℝ) ^ 9 * (d : ℝ) ^ 9 * (ε⁻¹) ^ 9) := (one_mul _).symm
        _ ≤ ((4 : ℝ) ^ 9 * (n : ℝ) ^ 9) * ((k : ℝ) ^ 9 * (d : ℝ) ^ 9 * (ε⁻¹) ^ 9) := by gcongr
        _ = (4 : ℝ) ^ 9 * (k : ℝ) ^ 9 * (d : ℝ) ^ 9 * (n : ℝ) ^ 9 * (ε⁻¹) ^ 9 := by ring
    have hlogT9_nn : 0 ≤ Real.log T + 9 := by
      have : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT_ge16])
      linarith only [this]
    calc (L : ℝ) ≤ (64 * (10 : ℝ) ^ 55) * ((k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2) *
          (Real.log T + 9) ^ 15 := hL_simpl
      _ ≤ (64 * (10 : ℝ) ^ 55) * W ^ 9 * (7 * W) ^ 15 := by gcongr
      _ = 64 * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15 * W ^ 24 := by rw [mul_pow]; ring
  have hlogδ_le_M : Real.log (1 / δ) + 2 ≤ (M : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_log zero_lt_two this).trans_eq (Real.log_exp 1)
    dsimp only [δ]
    rw [one_div, inv_inv, Real.log_pow]
    have hM4 : ((M / 4 : ℕ) : ℝ) ≤ (M : ℝ) / 4 := by
      have : (M / 4) * 4 ≤ M := Nat.div_mul_le_self M 4
      have hcast : ((M / 4 : ℕ) : ℝ) * 4 ≤ (M : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    have hM24r : (24 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM24
    nlinarith only [hlog2, hM4, hM24r, Nat.cast_nonneg (α := ℝ) (M / 4)]
  have hbase_le : 24000000 * (k : ℝ) * (d : ℝ) * (n : ℝ) * (L : ℝ) * (M : ℝ) / ε ≤
      Real.exp 300 * W ^ 27 := by
    have hkdne : (k : ℝ) * (d : ℝ) * (n : ℝ) / ε ≤ W := by
      rw [hW_eq, show 4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε =
        4 * ((k : ℝ) * (d : ℝ) * (n : ℝ) / ε) by ring]
      linarith [show (0 : ℝ) ≤ (k : ℝ) * (d : ℝ) * (n : ℝ) / ε by positivity]
    have h2_300 : 24000000 * (64 * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15) * 2000 ≤ (2 : ℝ) ^ 300 := by
      have h10 : (10 : ℝ) ^ 55 ≤ (2 : ℝ) ^ 190 := by
        have h1 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
        calc (10 : ℝ) ^ 55 ≤ (10 : ℝ) ^ 57 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ = ((10 : ℝ) ^ 3) ^ 19 := by ring
          _ ≤ ((2 : ℝ) ^ 10) ^ 19 := pow_le_pow_left₀ (by norm_num) h1 19
          _ = (2 : ℝ) ^ 190 := by ring
      have h7 : (7 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 45 := by
        have h1 : (7 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        calc (7 : ℝ) ^ 15 ≤ ((2 : ℝ) ^ 3) ^ 15 := pow_le_pow_left₀ (by norm_num) h1 15
          _ = (2 : ℝ) ^ 45 := by ring
      have hc : (24000000 : ℝ) * 64 * 2000 ≤ (2 : ℝ) ^ 42 := by norm_num
      calc 24000000 * (64 * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15) * 2000
          = (24000000 * 64 * 2000) * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15 := by ring
        _ ≤ (2 : ℝ) ^ 42 * (2 : ℝ) ^ 190 * (2 : ℝ) ^ 45 := by gcongr
        _ = (2 : ℝ) ^ 277 := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ 300 := pow_le_pow_right₀ one_le_two (by norm_num)
    have h2_exp : (2 : ℝ) ^ 300 ≤ Real.exp 300 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ 300 ≤ (Real.exp 1) ^ 300 := pow_le_pow_left₀ (by norm_num) h2e 300
        _ = Real.exp 300 := by rw [← Real.exp_nat_mul]; norm_num
    calc 24000000 * (k : ℝ) * (d : ℝ) * (n : ℝ) * (L : ℝ) * (M : ℝ) / ε
        = 24000000 * ((k : ℝ) * (d : ℝ) * (n : ℝ) / ε) * (L : ℝ) * (M : ℝ) := by ring
      _ ≤ 24000000 * W * (64 * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15 * W ^ 24) * (2000 * W ^ 2) := by
          gcongr
      _ = (24000000 * (64 * (10 : ℝ) ^ 55 * (7 : ℝ) ^ 15) * 2000) * W ^ 27 := by ring
      _ ≤ (2 : ℝ) ^ 300 * W ^ 27 := by gcongr
      _ ≤ Real.exp 300 * W ^ 27 := by gcongr
  have h2M4_ge : (Real.exp 300 * W ^ 27) ^ d ≤ (2 : ℝ) ^ (M / 4) := by
    have hM4_ge : 100 * (d : ℝ) * (Real.log W + 12) ≤ ((M / 4 : ℕ) : ℝ) := by
      have h1 : (M : ℝ) - 4 ≤ 4 * ((M / 4 : ℕ) : ℝ) := by
        have : M < 4 * (M / 4 + 1) := by omega
        have hcast : (M : ℝ) < 4 * (((M / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith only [hcast]
      linarith only [h1, hM_ge]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hbase_exp : Real.exp 300 * W ^ 27 ≤ Real.exp (50 * (Real.log W + 12)) := by
      have hW27 : W ^ 27 = Real.exp (27 * Real.log W) := by
        rw [show (27 : ℝ) * Real.log W = ((27 : ℕ) : ℝ) * Real.log W by norm_num,
          Real.exp_nat_mul, Real.exp_log hW_pos]
      rw [hW27, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hlogW_ge1])
    calc (Real.exp 300 * W ^ 27) ^ d
        ≤ (Real.exp (50 * (Real.log W + 12))) ^ d :=
          pow_le_pow_left₀ (by positivity) hbase_exp d
      _ = Real.exp ((d : ℝ) * (50 * (Real.log W + 12))) := (Real.exp_nat_mul _ d).symm
      _ ≤ Real.exp ((1 / 2 : ℝ) * ((M / 4 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith only [hM4_ge])
      _ = (Real.exp (1 / 2 : ℝ)) ^ (M / 4) := by rw [mul_comm, Real.exp_nat_mul]
      _ ≤ (2 : ℝ) ^ (M / 4) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half (M / 4)
  have hδ_rpow_le : δ ^ (1 / (d : ℝ)) ≤ (Real.exp 300 * W ^ 27)⁻¹ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 : (Real.exp 300 * W ^ 27) ≤ ((2 : ℝ) ^ (M / 4)) ^ (1 / (d : ℝ)) := by
      have hpow := Real.rpow_le_rpow (by positivity) h2M4_ge
        (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hpow
    dsimp only [δ]
    rw [Real.inv_rpow (by positivity)]
    exact inv_anti₀ (by positivity) h1
  have htermB : 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
      Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) ≤ ε / 4 := by
    have hsqrt_le : Real.sqrt ((n * L : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
        have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        nlinarith only [hn1, hL1r]
      push_cast
      exact Real.sqrt_le_iff.mpr ⟨by linarith only [hge1], by nlinarith only [hge1]⟩
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) + 2 := by
      have hδ1 : δ ≤ 1 := by
        dsimp only [δ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have h1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div (by positivity)).mpr hδ1)
      linarith only [h1]
    have h1 : 4 * (6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) *
        (Real.log (1 / δ) + 2)) / ε ≤ Real.exp 300 * W ^ 27 := by
      calc 4 * (6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) *
            (Real.log (1 / δ) + 2)) / ε
          ≤ 4 * (6000000 * (k : ℝ) * (d : ℝ) * ((n : ℝ) * (L : ℝ)) * (M : ℝ)) / ε := by gcongr
        _ = 24000000 * (k : ℝ) * (d : ℝ) * (n : ℝ) * (L : ℝ) * (M : ℝ) / ε := by ring
        _ ≤ Real.exp 300 * W ^ 27 := hbase_le
    calc 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
          Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2)
        ≤ 6000000 * (k : ℝ) * (d : ℝ) * (Real.exp 300 * W ^ 27)⁻¹ *
          Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) := by gcongr
      _ = (4 * (6000000 * (k : ℝ) * (d : ℝ) * Real.sqrt ((n * L : ℕ) : ℝ) *
            (Real.log (1 / δ) + 2)) / ε) * (Real.exp 300 * W ^ 27)⁻¹ * (ε / 4) := by
          field_simp [hε0.ne']
      _ ≤ (Real.exp 300 * W ^ 27) * (Real.exp 300 * W ^ 27)⁻¹ * (ε / 4) := by gcongr
      _ = ε / 4 := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  have htermA : 2 * (n : ℝ) * (L : ℝ) * δ ≤ ε / 4 := by
    have hge1 : 1 ≤ Real.exp 300 * W ^ 27 := by
      have he1 : (1 : ℝ) ≤ Real.exp 300 := Real.one_le_exp (by norm_num)
      have hW1 : (1 : ℝ) ≤ W ^ 27 := one_le_pow₀ (by linarith only [hW_ge4])
      nlinarith only [he1, hW1]
    have hpow_ge : Real.exp 300 * W ^ 27 ≤ (2 : ℝ) ^ (M / 4) :=
      (le_self_pow₀ hge1 (by omega : d ≠ 0)).trans h2M4_ge
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have h8nL : 8 * (n : ℝ) * (L : ℝ) / ε ≤ Real.exp 300 * W ^ 27 := by
      have h1 : 8 * (n : ℝ) * (L : ℝ) / ε ≤
          24000000 * (k : ℝ) * (d : ℝ) * (n : ℝ) * (L : ℝ) * (M : ℝ) / ε := by
        have hkdm : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * (M : ℝ) := by
          have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
          nlinarith only [hkd1, hM1]
        have hmul : 8 * (n : ℝ) * (L : ℝ) ≤
            24000000 * (k : ℝ) * (d : ℝ) * (n : ℝ) * (L : ℝ) * (M : ℝ) := by
          have hnl : (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) := by positivity
          nlinarith only [hkdm, hnl]
        exact div_le_div_of_nonneg_right hmul hε0.le
      exact h1.trans hbase_le
    dsimp only [δ]
    calc 2 * (n : ℝ) * (L : ℝ) * ((2 : ℝ) ^ (M / 4))⁻¹
        = (8 * (n : ℝ) * (L : ℝ) / ε) * ((2 : ℝ) ^ (M / 4))⁻¹ * (ε / 4) := by
          field_simp [hε0.ne']; norm_num
      _ ≤ (2 : ℝ) ^ (M / 4) * ((2 : ℝ) ^ (M / 4))⁻¹ * (ε / 4) := by
          gcongr; exact h8nL.trans hpow_ge
      _ = ε / 4 := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  linarith only [htermA, htermB]

/-- Coupling step for `thm_main_formal`, keeping `m` and `M` opaque `ℕ` parameters to avoid
unnecessary definitional unfolding during measure-space synthesis. -/
private theorem thm_main_formal_coupling {n k d m M L : ℕ} (hd : 1 ≤ d) (hL1 : 1 ≤ L)
    (hM24 : 24 ≤ M) {ε : ℝ} (hε0 : 0 < ε)
    (hcont : ∀ (μs : Fin L → Measure (Fin n → ℝ)),
      (∀ j, IsMomentMatchingGaussian n m (μs j)) →
      ∀ G ∈ funcOfPTFsFamily n (2 * k) d,
        |∫ x, boolToReal (G x) ∂normalizedSumMeasure L μs -
          ∫ x, boolToReal (G x) ∂stdGaussPi n| ≤ ε / 2)
    (F : (Fin n → ℝ) → Bool) (hF : F ∈ funcOfPTFsFamily n k d) :
    let δ : ℝ := ((2 : ℝ) ^ (M / 4))⁻¹
    |bitExpect (fun s ↦ boolToReal (F (explicitGaussianPRG n m M L s))) -
      ∫ y, boolToReal (F y) ∂stdGaussPi n| ≤
      ε / 2 + 6000000 * (k : ℝ) * (d : ℝ) * δ ^ (1 / (d : ℝ)) *
        Real.sqrt ((n * L : ℕ) : ℝ) * (Real.log (1 / δ) + 2) +
      2 * (n : ℝ) * (L : ℝ) * δ := by
  intro δ
  let μBlk : Measure (Fin n → ℝ) := (blockJointMeasure n m M).map (fun p ↦ contBlock n m M p.1 p.2)
  have hμBlk : IsMomentMatchingGaussian n m μBlk := isMomentMatchingGaussian_contBlock n m M
  let μJointL : Measure (Fin L → BlockSeed n m M × (Fin (2 * n) → ℝ)) :=
    Measure.pi fun _ : Fin L ↦ blockJointMeasure n m M
  let X_blk : (Fin L → BlockSeed n m M × (Fin (2 * n) → ℝ)) → Fin L → Fin n → ℝ :=
    fun ω i ↦ discBlock n m M (ω i).1
  let Y_blk : (Fin L → BlockSeed n m M × (Fin (2 * n) → ℝ)) → Fin L → Fin n → ℝ :=
    fun ω i ↦ contBlock n m M (ω i).1 (ω i).2
  have hXm : Measurable X_blk :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_discBlock n m M).comp (measurable_fst.comp (measurable_pi_apply i))
  have hYm : Measurable Y_blk :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_contBlock n m M).comp (measurable_pi_apply i)
  have hY_law : μJointL.map (normSumMap L n ∘ Y_blk) = normalizedSumMeasure L (fun _ ↦ μBlk) := by
    rw [normalizedSumMeasure_eq_map]
    rw [← Measure.map_map (measurable_normSumMap L n) hYm]
    congr 1
    have : ∀ _ : Fin L, IsProbabilityMeasure μBlk := fun _ ↦ hμBlk.isProb
    exact Measure.pi_map_pi (μ := fun _ : Fin L ↦ blockJointMeasure n m M)
      (f := fun _ : Fin L ↦ fun p ↦ contBlock n m M p.1 p.2)
      (fun _ ↦ (measurable_contBlock n m M).aemeasurable)
  have hY_std : ∀ i j, μJointL.map (fun ω ↦ Y_blk ω i j) = gaussianReal 0 1 := fun i j ↦ by
    have hev := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin L ↦ blockJointMeasure n m M) i).map_eq
    rw [show (fun ω ↦ Y_blk ω i j) = (fun x : Fin n → ℝ ↦ x j) ∘
          (fun p ↦ contBlock n m M p.1 p.2) ∘ (fun ω ↦ ω i) from rfl,
      ← Measure.map_map (measurable_pi_apply j)
        ((measurable_contBlock n m M).comp (measurable_pi_apply i)),
      ← Measure.map_map (measurable_contBlock n m M) (measurable_pi_apply i), hev]
    exact hμBlk.marginal_std j
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]; rw [inv_lt_one_iff₀]; right
    exact one_lt_pow₀ one_lt_two (by omega)
  have hclose : ∀ i j, μJointL.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} ≤ δ := fun i j ↦ by
    have hev := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin L ↦ blockJointMeasure n m M) i).map_eq
    have hset_m : MeasurableSet {p : BlockSeed n m M × (Fin (2 * n) → ℝ) |
        δ < |discBlock n m M p.1 j - contBlock n m M p.1 p.2 j|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          (((measurable_pi_apply j).comp ((measurable_discBlock n m M).comp measurable_fst)).sub
            ((measurable_pi_apply j).comp (measurable_contBlock n m M))))
    have heq : μJointL.real {ω | δ < |X_blk ω i j - Y_blk ω i j|} =
        (blockJointMeasure n m M).real
          {p | δ < |discBlock n m M p.1 j - contBlock n m M p.1 p.2 j|} := by
      rw [measureReal_def, measureReal_def, ← hev,
        Measure.map_apply (measurable_pi_apply i) hset_m]
      rfl
    rw [heq]; exact contBlock_discBlock_close hM24 j
  have hYfools : ∀ G ∈ funcOfPTFsFamily n (2 * k) d,
      |∫ ω, boolToReal (G (normSumMap L n (Y_blk ω))) ∂μJointL -
        ∫ y, boolToReal (G y) ∂stdGaussPi n| ≤ ε / 2 := by
    intro G hG
    have hG_m : Measurable (fun z ↦ boolToReal (G z)) := by
      rcases hG with ⟨pG, fG, _, rfl⟩
      exact measurable_funcOfPTFsReal fG pG
    have hint_eq := integral_map (μ := μJointL)
      ((measurable_normSumMap L n).comp hYm).aemeasurable hG_m.aestronglyMeasurable
    rw [hY_law] at hint_eq
    dsimp only [Function.comp_apply] at hint_eq
    rw [← hint_eq]
    exact hcont (fun _ ↦ μBlk) (fun _ ↦ hμBlk) G hG
  have hdisc := lem_discrete_two_k hd hL1 (by positivity : 0 < ε / 2) hδ0 hδ1
    X_blk Y_blk hXm hYm hY_std hclose hYfools F hF
  rw [bitExpect_explicitGaussianPRG_eq (fun z ↦ boolToReal (F z))]
  exact hdisc

/-- **Repaired Theorem 4.2** (`thm:main_formal`, `discrete.tex:234-239`):
for all `n ≥ 1`, `k ≥ 1`, `d ≥ 1`, and `0 < ε < 1`, there exists an explicit PRG
`G : (Fin r → Bool) → (Fin n → ℝ)` that `ε`-fools every function of `k` degree-`≤ d` PTFs
over `𝒩(0, 1)^n` with seed length
`r ≤ 10⁶³ · (k⁴ d¹¹ / ε²) · (log(16 k d / ε) + 9)¹⁶ · (log(4 k d n / ε) + 12)`. -/
theorem thm_main_formal {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (r : ℕ) (G : (Fin r → Bool) → (Fin n → ℝ)),
      (r : ℝ) ≤ (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
        (Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 16 *
        (Real.log (4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) + 12) ∧
      IsGaussianPRG (funcOfPTFsFamily n k d) ε G := by
  obtain ⟨R, L, hL1, hR_le, hL_le, hcont⟩ :=
    thm_cont_informal (n := n) (k := 2 * k) (d := d) (by omega) hd
      (by positivity : 0 < ε / 2) (by linarith : ε / 2 < 1)
  have h16eq : 4 * ((2 * k : ℕ) : ℝ) * (d : ℝ) / (ε / 2) = 16 * (k : ℝ) * (d : ℝ) / ε := by
    push_cast; ring
  rw [h16eq] at hR_le hL_le
  set T : ℝ := 16 * (k : ℝ) * (d : ℝ) / ε
  set W : ℝ := 4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hW_ge4 : 4 ≤ W := by
    dsimp only [W]
    rw [le_div_iff₀ hε0]
    have hkd : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
    have hkdn : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * (n : ℝ) := by nlinarith only [hkd, hn1]
    nlinarith only [hkdn, hε0, hε1]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have hlogW_ge1 : 1 ≤ Real.log W := by
    have he4 : Real.exp 1 ≤ W := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hW_ge4
    exact (Real.log_le_log (Real.exp_pos 1) he4).trans_eq' (Real.log_exp 1)
  have hT_le_4W : T ≤ 4 * W := by
    dsimp only [T, W]
    rw [show 4 * (4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) =
      (16 * (k : ℝ) * (d : ℝ) / ε) * (n : ℝ) by ring]
    exact le_mul_of_one_le_right (by positivity) hn1
  have hT_ge16 : 16 ≤ T := by
    dsimp only [T]; rw [le_div_iff₀ hε0]
    have hkd : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
    nlinarith only [hkd, hε0, hε1]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he16 : Real.exp 1 ≤ T := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT_ge16
    exact (Real.log_le_log (Real.exp_pos 1) he16).trans_eq' (Real.log_exp 1)
  set M : ℕ := Nat.ceil (400 * (d : ℝ) * (Real.log W + 12)) + 24
  have hM24 : 24 ≤ M := Nat.le_add_left 24 _
  have hM_ge : 400 * (d : ℝ) * (Real.log W + 12) + 24 ≤ (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Nat.le_ceil (400 * (d : ℝ) * (Real.log W + 12))]
  have hM_le : (M : ℝ) ≤ 402 * (d : ℝ) * (Real.log W + 12) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 400 * (d : ℝ) * (Real.log W + 12))
    have h2 : (25 : ℝ) ≤ 2 * (d : ℝ) * (Real.log W + 12) := by nlinarith only [hd1, hlogW_ge1]
    dsimp only [M]; push_cast; linarith only [h1, h2]
  set m : ℕ := 2 * d * R
  refine ⟨fullSeedBits n m M L, explicitGaussianPRG n m M L,
    thm_main_formal_seed hk hd hε0 hε1 rfl hR_le hL_le hlogW_ge1 hlogT_ge1 hM24 hM_ge hM_le,
    fun F hF ↦ (thm_main_formal_coupling hd hL1 hM24 hε0 hcont F hF).trans
      (thm_main_formal_err hn hk hd hL1 hε0 hε1 rfl hL_le hW_ge4 hW_pos hlogW_ge1 hT_le_4W hT_ge16
        hM24 hM_ge hM_le)⟩

/-- **Theorem 1.1** (`thm:main`, `intro.tex:142-146`):
for every `n ≥ 2`, `k ≥ 1`, `d ≥ 1`, and `0 < ε < 1`, there exists an explicit PRG
`G : (Fin r → Bool) → (Fin n → ℝ)` that `ε`-fools every function of `k` degree-`≤ d` PTFs
over Gaussian space `𝒩(0, 1)^n` with seed length `poly(k, d, 1/ε) · log n`. -/
theorem thm_main {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (r : ℕ) (G : (Fin r → Bool) → (Fin n → ℝ)),
      (r : ℝ) ≤ (3 * (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
        (Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 16 *
        (Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 12)) * Real.log (n : ℝ) ∧
      IsGaussianPRG (funcOfPTFsFamily n k d) ε G := by
  obtain ⟨r, G, hr_le, hprg⟩ := thm_main_formal (by omega : 1 ≤ n) hk hd hε0 hε1
  refine ⟨r, G, hr_le.trans ?_, hprg⟩
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ (n : ℝ) := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.log_le_log (Real.exp_pos _) hexp).trans_eq' (Real.log_exp _)
  have hsplit : Real.log (4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) + 12 =
      (Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 12) + Real.log (n : ℝ) := by
    have hkd : 0 < 4 * (k : ℝ) * (d : ℝ) / ε := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [show 4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε = (4 * (k : ℝ) * (d : ℝ) / ε) * (n : ℝ) by ring,
      Real.log_mul hkd.ne' hnpos.ne']
    ring
  have hlogkd_ge1 : 1 ≤ Real.log (4 * (k : ℝ) * (d : ℝ) / ε) := by
    have hge4 : 4 ≤ 4 * (k : ℝ) * (d : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have he4 : Real.exp 1 ≤ 4 * (k : ℝ) * (d : ℝ) / ε :=
      (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hge4
    exact (Real.log_le_log (Real.exp_pos 1) he4).trans_eq' (Real.log_exp 1)
  have hfac : Real.log (4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) + 12 ≤
      3 * (Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 12) * Real.log (n : ℝ) := by
    rw [hsplit]
    nlinarith
  have hlogT_nn : 0 ≤ Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9 := by
    have hge16 : 16 ≤ 16 * (k : ℝ) * (d : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have h1 : 0 ≤ Real.log (16 * (k : ℝ) * (d : ℝ) / ε) := Real.log_nonneg (by linarith)
    linarith
  have hpref_nn : 0 ≤ (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
      (Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 16 := by positivity
  calc (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
        (Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 16 *
        (Real.log (4 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) + 12)
      ≤ (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
        (Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 16 *
        (3 * (Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 12) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac hpref_nn
    _ = (3 * (10 : ℝ) ^ 63 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 11 / ε ^ 2) *
        (Real.log (16 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 16 *
        (Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 12)) * Real.log (n : ℝ) := by ring

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness showing that the main theorems (`thm_main`,
`thm_main_formal`, `thm_cont`, `lem_discrete`, `lem_anti`, `thm_hc`) are jointly inhabited on
concrete non-constant quadratic PTFs in `ℝ²` (`n = 2, k = 2, d = 2, ε = 1/2`):
`p₀(x) = x₀² - 1`, `p₁(x) = x₀ x₁`, `F(x) = (x₀² - 1 ≥ 0) ∧ (x₀ x₁ ≥ 0)`, which takes both
`true` and `false` values, together with an explicit PRG fooling `funcOfPTFsFamily 2 2 2`. -/
theorem main_theorems_nonvacuous :
    ∃ (F : (Fin 2 → ℝ) → Bool) (r : ℕ) (G : (Fin r → Bool) → (Fin 2 → ℝ)),
      F ∈ funcOfPTFsFamily 2 2 2 ∧
      F (fun _ ↦ 2) = true ∧
      F (fun _ ↦ 0) = false ∧
      IsGaussianPRG (funcOfPTFsFamily 2 2 2) (1 / 2) G := by
  let p : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.X 0 ^ 2 - 1, MvPolynomial.X 0 * MvPolynomial.X 1]
  let f : (Fin 2 → Bool) → Bool := fun b ↦ b 0 && b 1
  have hp : ∀ i : Fin 2, (p i).totalDegree ≤ 2 := fun i ↦ by
    fin_cases i
    · dsimp [p]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
      rw [MvPolynomial.totalDegree_X]
    · dsimp [p]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  obtain ⟨r, G, _, hprg⟩ := thm_main (n := 2) (k := 2) (d := 2)
    le_rfl (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨funcOfPTFs f p, r, G, ⟨p, f, hp, rfl⟩, ?_, ?_, hprg⟩
  · rw [funcOfPTFs_apply]
    dsimp [f, p]
    simp only [map_sub, map_pow, map_mul, map_one, MvPolynomial.eval_X]
    rw [(sign01_eq_true_iff _).mpr (by norm_num), (sign01_eq_true_iff _).mpr (by norm_num)]
    rfl
  · rw [funcOfPTFs_apply]
    dsimp [f, p]
    simp only [map_sub, map_pow, map_mul, map_one, MvPolynomial.eval_X]
    rw [(sign01_eq_false_iff ((0 : ℝ) ^ 2 - 1)).mpr (by norm_num)]
    rfl

end Papers.arxiv_2504_10904
