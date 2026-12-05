module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20932.CubeThinning
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Online Vector Balancing via Parallel Cube-Walk Thinning

Formalizes Section 4 of Smirnov and Vershynin, *Thinning to improve two-sample discrepancy*
(`arXiv:2506.20932`), under standard Lean axioms: Lemma 5 (`integral_sup_nat_le_of_geom_tail`),
causal online `±1` sign-selection rules (`evalOnlineSign`, `IsOnlineSignRule`, `maxPrefixLinfNorm`,
`maxL1Norm`), Proposition 6 (`exists_online_vector_balancing_of_le`,
`exists_online_vector_balancing`, `vector_balancing_bound_le_log_card`), and
`exists_nontrivial_vectorBalancing_witness`.

## Source correspondence
* `main.tex` (`arXiv:2506.20932`), Section 4 (`\label{balancing}`,
  `\label{max-geometric-like}`, `\label{balancing_l1}`, `\label{balancing_bound}`).
-/

public section
namespace Papers.arxiv_2506_20932
open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Expected maximum of `ℕ`-valued random variables with geometric tails -/

private lemma tsum_min_one_half_pow_mul_le {S₁ : ℝ} (hS₁ : 0 ≤ S₁) :
    ∑' s : ℕ, min (1 : ℝ) ((1 / 2 : ℝ) ^ s * S₁) ≤ 2 + Real.logb 2 (1 + S₁) := by
  let f : ℕ → ℝ := fun s ↦ min 1 ((1 / 2 : ℝ) ^ s * S₁)
  have hf_le (s : ℕ) : f s ≤ (1 / 2 : ℝ) ^ s * S₁ := min_le_right _ _
  have hg_sum : Summable (fun s : ℕ ↦ (1 / 2 : ℝ) ^ s * S₁) := summable_geometric_two.mul_right S₁
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ le_min zero_le_one (by positivity)) hf_le hg_sum
  have h2 : (1 : ℝ) < 2 := by norm_num
  rcases le_or_gt S₁ 1 with hle | hgt
  · have htsum := hasSum_le hf_le hf_sum.hasSum hg_sum.hasSum
    rw [tsum_mul_right, tsum_geometric_two] at htsum
    linarith [Real.logb_nonneg h2 (by linarith : 1 ≤ 1 + S₁)]
  · have hS₁_pos : 0 < S₁ := by linarith
    let k : ℕ := ⌊Real.logb 2 S₁⌋₊
    have hpow_le : (2 : ℝ) ^ k ≤ S₁ := by
      simpa [Real.rpow_natCast] using
        (Real.le_logb_iff_rpow_le h2 hS₁_pos).mp (Nat.floor_le (Real.logb_pos h2 hgt).le)
    have hpow_gt : S₁ < (2 : ℝ) ^ (k + 1) := by
      have h := (Real.logb_lt_iff_lt_rpow h2 hS₁_pos).mp (Nat.lt_floor_add_one (Real.logb 2 S₁))
      rwa [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
    have h2k_pos : 0 < (2 : ℝ) ^ k := by positivity
    let r : ℝ := S₁ / (2 : ℝ) ^ k
    have hr_ge : 1 ≤ r := (one_le_div h2k_pos).mpr hpow_le
    have hr_lt : r < 2 := (div_lt_iff₀ h2k_pos).mpr (by simpa [pow_succ, mul_comm] using hpow_gt)
    have hshift : Summable (fun j : ℕ ↦ f (j + (k + 1))) :=
      hf_sum.comp_injective (add_left_injective (k + 1))
    have hsplit : ∑' s : ℕ, f s =
        (∑ s ∈ Finset.range (k + 1), f s) + ∑' j : ℕ, f (j + (k + 1)) :=
      hshift.hasSum.sum_range_add.tsum_eq
    have hpref : ∑ s ∈ Finset.range (k + 1), f s ≤ (k : ℝ) + 1 :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ min_le_left _ _).trans_eq
        (by simp [Nat.cast_add])
    have htail_le (j : ℕ) : f (j + (k + 1)) ≤ (1 / 2 : ℝ) ^ j * (r / 2) := (hf_le _).trans_eq (by
      dsimp only [r]; rw [pow_add, pow_succ, one_div_pow, one_div_pow]; field_simp [h2k_pos.ne'])
    have htail : ∑' j : ℕ, f (j + (k + 1)) ≤ r := by
      have h := hasSum_le htail_le hshift.hasSum (summable_geometric_two.mul_right (r / 2)).hasSum
      rwa [tsum_mul_right, tsum_geometric_two, show 2 * (r / 2) = r by ring] at h
    have hamgm : (2 : ℝ) ^ (r - 1) ≤ r := by
      have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - r) (w₂ := r - 1)
        (p₁ := 1) (p₂ := 2) (by linarith) (by linarith) zero_le_one (by norm_num) (by ring)
      rwa [Real.one_rpow, one_mul, show (2 - r) * 1 + (r - 1) * 2 = r by ring] at h
    have hr_log : r - 1 ≤ Real.logb 2 r := (Real.le_logb_iff_rpow_le h2 (by linarith)).mpr hamgm
    have hS₁_log : (k : ℝ) + Real.logb 2 r = Real.logb 2 S₁ := by
      rw [show S₁ = (2 : ℝ) ^ (k : ℝ) * r by
        dsimp only [r]; rw [Real.rpow_natCast, mul_div_cancel₀ _ h2k_pos.ne'],
        Real.logb_mul (by positivity) (by linarith), Real.logb_rpow (by norm_num) (by norm_num)]
    linarith [Real.logb_le_logb_of_le h2 hS₁_pos (by linarith : S₁ ≤ 1 + S₁)]
private lemma lintegral_natCast_eq_tsum_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℕ} (hZ : Measurable Z) : ∫⁻ ω, (Z ω : ℝ≥0∞) ∂P = ∑' t : ℕ, P {ω | t < Z ω} := by
  have hm (t : ℕ) : MeasurableSet {ω : Ω | t < Z ω} := (measurableSet_Ioi (a := t)).preimage hZ
  have hpt (ω : Ω) :
      (∑' t : ℕ, ({ω' : Ω | t < Z ω'}).indicator (1 : Ω → ℝ≥0∞) ω) = (Z ω : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range (Z ω)) fun t ht ↦
      Set.indicator_of_notMem (by simpa [Finset.mem_range] using ht) _,
      Finset.sum_congr rfl fun t ht ↦ Set.indicator_of_mem (Finset.mem_range.mp ht) _]; simp
  simp_rw [← hpt]; rw [lintegral_tsum fun t ↦ (measurable_one.indicator (hm t)).aemeasurable]
  exact tsum_congr fun t ↦ lintegral_indicator_one (hm t)

/-- **Expected maximum of `ℕ`-valued random variables with geometric tails.** If `Y : Fin m → Ω → ℕ`
are `AEMeasurable` on a probability space `(Ω, P)` and satisfy `P.real {ω | t < Y i ω} ≤ (p i) ^ t`
for all `i : Fin m` and `t ≥ 1` with `p i ∈ [0, 1 / 2]`, then `τ ω = sup_i Y_i(ω)` is `P`-integrable
and `∫ ω, (τ ω : ℝ) ∂P ≤ 3 + Real.logb 2 (1 + ∑ i, p i)`. -/
theorem integral_sup_nat_le_of_geom_tail {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Fin m → Ω → ℕ}
    (hY_meas : ∀ i, AEMeasurable (Y i) P) {p : Fin m → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2))
    (htail : ∀ (i : Fin m) (t : ℕ), 1 ≤ t → P.real {ω | t < Y i ω} ≤ (p i) ^ t) :
    Integrable (fun ω ↦ ((Finset.univ.sup fun i ↦ Y i ω : ℕ) : ℝ)) P ∧
      ∫ ω, ((Finset.univ.sup fun i ↦ Y i ω : ℕ) : ℝ) ∂P ≤
        3 + Real.logb 2 (1 + ∑ i : Fin m, p i) := by
  let Y' : Fin m → Ω → ℕ := fun i ↦ (hY_meas i).mk (Y i)
  let Z : Ω → ℕ := fun ω ↦ Finset.univ.sup fun i ↦ Y' i ω
  have hZ_meas : Measurable Z := by
    change Measurable fun ω ↦ Finset.univ.sup fun i ↦ Y' i ω
    exact Finset.univ.induction_on measurable_const fun a _ _ ih ↦ by
      simpa [Finset.sup_insert] using ((hY_meas a).measurable_mk).max ih
  have hZ_ae : (fun ω ↦ ((Finset.univ.sup fun i ↦ Y i ω : ℕ) : ℝ)) =ᵐ[P] fun ω ↦ (Z ω : ℝ) := by
    filter_upwards [eventually_all.mpr fun i ↦ (hY_meas i).ae_eq_mk] with ω hω; simp [Z, Y', hω]
  let S₁ : ℝ := ∑ i : Fin m, p i
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ (hp i).1
  let b : ℕ → ℝ := Nat.rec 1 fun s _ ↦ min 1 ((1 / 2 : ℝ) ^ s * S₁)
  have hb_nonneg (t : ℕ) : 0 ≤ b t := by
    cases t with | zero => exact zero_le_one | succ s => exact le_min zero_le_one (by positivity)
  have hshift_sum : Summable (fun s : ℕ ↦ min (1 : ℝ) ((1 / 2 : ℝ) ^ s * S₁)) :=
    Summable.of_nonneg_of_le (fun s ↦ hb_nonneg (s + 1))
      (fun _ ↦ min_le_right _ _) (summable_geometric_two.mul_right S₁)
  have hb_sum : Summable b := hshift_sum.hasSum.zero_add.summable
  have hZ_tail (t : ℕ) : P.real {ω | t < Z ω} ≤ b t := by
    cases t with
    | zero => exact measureReal_le_one
    | succ s =>
      refine le_min measureReal_le_one ?_
      have hle_sum : P.real (⋃ i : Fin m, {ω : Ω | s + 1 < Y' i ω}) ≤
          ∑ i : Fin m, P.real {ω : Ω | s + 1 < Y' i ω} := by
        simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top P _]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _)
          (measure_iUnion_fintype_le P _)
      rw [show {ω : Ω | s + 1 < Z ω} = ⋃ i : Fin m, {ω : Ω | s + 1 < Y' i ω} by
        ext ω; simp [Z, Finset.lt_sup_iff]]
      refine hle_sum.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
      have hcongr : P {ω | s + 1 < Y' i ω} = P {ω | s + 1 < Y i ω} :=
        measure_congr (by
          filter_upwards [(hY_meas i).ae_eq_mk] with ω hω
          simp [Y', ← hω])
      rw [measureReal_def, hcongr, ← measureReal_def]
      exact ((htail i (s + 1) (Nat.succ_pos s)).trans_eq (pow_succ _ _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i).1 (hp i).2 s) (hp i).1)
  have hlint_le : ∫⁻ ω, (Z ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (∑' t : ℕ, b t) := by
    rw [lintegral_natCast_eq_tsum_tail P hZ_meas]
    refine (tsum_le_tsum (g := fun t ↦ ENNReal.ofReal (b t)) fun t ↦ ?_).trans ?_
    · rw [← ofReal_measureReal (μ := P)]; exact ENNReal.ofReal_le_ofReal (hZ_tail t)
    · rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun n ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hb_nonneg t]
      exact ENNReal.ofReal_le_ofReal
        (sum_le_hasSum (Finset.range n) (fun t _ ↦ hb_nonneg t) hb_sum.hasSum)
  have hZ_int : Integrable (fun ω ↦ (Z ω : ℝ)) P := ⟨((Measurable.of_discrete
      (f := (Nat.cast : ℕ → ℝ))).comp hZ_meas).aestronglyMeasurable, by
    change ∫⁻ ω, ‖(Z ω : ℝ)‖ₑ ∂P < ⊤; simp_rw [Real.eNorm_natCast]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hZ_exp : ∫ ω, (Z ω : ℝ) ∂P ≤ 3 + Real.logb 2 (1 + S₁) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hZ_int.aestronglyMeasurable]; simp_rw [ENNReal.ofReal_natCast]
    have hle_b : (∫⁻ ω, (Z ω : ℝ≥0∞) ∂P).toReal ≤ ∑' t : ℕ, b t :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
        (ENNReal.toReal_ofReal (tsum_nonneg hb_nonneg))
    have hb_eq : ∑' t : ℕ, b t = 1 + ∑' s : ℕ, min 1 ((1 / 2 : ℝ) ^ s * S₁) :=
      hshift_sum.hasSum.zero_add.tsum_eq
    linarith [tsum_min_one_half_pow_mul_le hS₁_nonneg]
  exact ⟨hZ_int.congr hZ_ae.symm, (integral_congr_ae hZ_ae).trans_le hZ_exp⟩

/-! ### Causal online `±1` sign-selection rules and prefix `ℓ^∞` discrepancy -/

/-- Evaluates a causal online sign rule `signRule` on seed `ξ` and stream `v` at step `i`. -/
def evalOnlineSign {m N : ℕ} {Ξ : Type*}
    (signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ)
    (ξ : Ξ) (v : Fin m → Fin N → ℝ) (i : Fin m) : ℝ := signRule i ξ (streamPrefix v i)
theorem evalOnlineSign_def {m N : ℕ} {Ξ : Type*}
    (signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ)
    (ξ : Ξ) (v : Fin m → Fin N → ℝ) (i : Fin m) :
    evalOnlineSign signRule ξ v i = signRule i ξ (streamPrefix v i) := by rfl
@[simp, grind =] theorem evalOnlineSign_apply {m N : ℕ} {Ξ : Type*}
    (signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ)
    (ξ : Ξ) (v : Fin m → Fin N → ℝ) (i : Fin m) :
    evalOnlineSign signRule ξ v i = signRule i ξ (streamPrefix v i) := by rfl

/-- Predicate characterizing a randomized causal online `±1` sign-selection rule: each step map
`signRule i` is jointly measurable in `(ξ, pref)` and deterministically outputs `1` or `-1`. -/
def IsOnlineSignRule {m N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ) : Prop :=
  (∀ i : Fin m, Measurable (Function.uncurry (signRule i))) ∧
    ∀ (i : Fin m) (ξ : Ξ) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ),
      signRule i ξ pref = 1 ∨ signRule i ξ pref = -1
theorem isOnlineSignRule_def {m N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ) :
    IsOnlineSignRule signRule ↔ (∀ i : Fin m, Measurable (Function.uncurry (signRule i))) ∧
      ∀ (i : Fin m) (ξ : Ξ) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ),
        signRule i ξ pref = 1 ∨ signRule i ξ pref = -1 := by rfl
@[simp, grind =] theorem isOnlineSignRule_iff {m N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ} :
    IsOnlineSignRule signRule ↔ (∀ i : Fin m, Measurable (Function.uncurry (signRule i))) ∧
      ∀ (i : Fin m) (ξ : Ξ) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ),
        signRule i ξ pref = 1 ∨ signRule i ξ pref = -1 := by rfl
/-- For any `IsOnlineSignRule`, `(ξ, v) ↦ evalOnlineSign signRule ξ v` is jointly measurable. -/
theorem measurable_evalOnlineSign {m N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ}
    (h : IsOnlineSignRule signRule) :
    Measurable (fun p : Ξ × (Fin m → Fin N → ℝ) ↦ evalOnlineSign signRule p.1 p.2) :=
  Measurable.of_eval fun i ↦
    (h.1 i).comp (measurable_fst.prodMk ((measurable_streamPrefix i).comp measurable_snd))
/-- Every sign emitted by an `IsOnlineSignRule` has unit absolute value `|ε_i| = 1`. -/
theorem abs_evalOnlineSign_eq_one {m N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ}
    (h : IsOnlineSignRule signRule) (ξ : Ξ) (v : Fin m → Fin N → ℝ) (i : Fin m) :
    |evalOnlineSign signRule ξ v i| = 1 := by
  rcases h.2 i ξ (streamPrefix v i) with h1 | hm1 <;> simp [evalOnlineSign_apply, *]

/-- Maximum prefix `ℓ^∞` running-sum discrepancy `sup_{0 ≤ k ≤ m} ‖∑_{i < k} ε_i • v_i‖_∞`. -/
noncomputable def maxPrefixLinfNorm {m N : ℕ} (v : Fin m → Fin N → ℝ) (ε : Fin m → ℝ) : ℝ :=
  (((Finset.range (m + 1)).sup fun k ↦
    ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), ε i • v i)‖₊) : ℝ≥0)
theorem maxPrefixLinfNorm_def {m N : ℕ} (v : Fin m → Fin N → ℝ) (ε : Fin m → ℝ) :
    maxPrefixLinfNorm v ε = (((Finset.range (m + 1)).sup fun k ↦
      ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
        ε i • v i)‖₊) : ℝ≥0) := by rfl
/-- `maxPrefixLinfNorm v ε` is always nonnegative. -/
theorem maxPrefixLinfNorm_nonneg {m N : ℕ} (v : Fin m → Fin N → ℝ) (ε : Fin m → ℝ) :
    0 ≤ maxPrefixLinfNorm v ε := NNReal.coe_nonneg _
/-- `maxPrefixLinfNorm v ε` equals `sup_{1 ≤ k ≤ m} ‖∑_{i < k} ε_i • v_i‖_∞`. -/
theorem maxPrefixLinfNorm_eq_sup_Icc {m N : ℕ} (v : Fin m → Fin N → ℝ) (ε : Fin m → ℝ) :
    maxPrefixLinfNorm v ε = (((Finset.Icc 1 m).sup fun k ↦
      ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
        ε i • v i)‖₊) : ℝ≥0) := by
  rw [maxPrefixLinfNorm_def]; congr 1
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sup_insert, show (‖WithLp.toLp ⊤
    (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < 0), ε i • v i)‖₊ : ℝ≥0) = ⊥ by simp,
    bot_sup_eq]
/-- Characterization of upper bounds `maxPrefixLinfNorm v ε ≤ B` (`0 ≤ B`). -/
theorem maxPrefixLinfNorm_le_iff {m N : ℕ} (v : Fin m → Fin N → ℝ) (ε : Fin m → ℝ)
    {B : ℝ} (hB : 0 ≤ B) : maxPrefixLinfNorm v ε ≤ B ↔ ∀ k ≤ m,
      ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), ε i • v i)‖ ≤ B := by
  rw [maxPrefixLinfNorm_def]; nth_rw 1 [← Real.coe_toNNReal B hB]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal B hB]

private lemma measurable_nnnorm_toLp_top {N : ℕ} :
    Measurable (fun x : Fin N → ℝ ↦ ‖WithLp.toLp ⊤ x‖₊) :=
  (continuous_nnNorm.comp (PiLp.continuous_toLp ⊤ (fun _ : Fin N ↦ ℝ))).measurable
private lemma toLp_top_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → Fin N → ℝ) :
    WithLp.toLp ⊤ (∑ i ∈ s, f i) = ∑ i ∈ s, WithLp.toLp ⊤ (f i) := by
  classical
  exact s.induction_on rfl fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
/-- `maxPrefixLinfNorm` is jointly Borel measurable in `(v, ε)`. -/
@[fun_prop] theorem measurable_maxPrefixLinfNorm {m N : ℕ} :
    Measurable (Function.uncurry (maxPrefixLinfNorm (m := m) (N := N))) := by
  refine NNReal.continuous_coe.measurable.comp
    ((Finset.range (m + 1)).induction_on measurable_const fun k _ _ ih ↦ ?_)
  have hk : Measurable (fun p : (Fin m → Fin N → ℝ) × (Fin m → ℝ) ↦
      ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
        p.2 i • p.1 i)‖₊) := measurable_nnnorm_toLp_top.comp
    (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).smul
        ((measurable_pi_apply i).comp measurable_fst))
  simpa [Finset.sup_insert] using hk.max ih

/-- For any probability measure `Q` and `IsOnlineSignRule signRule`, the prefix `ℓ^∞` discrepancy
`ξ ↦ maxPrefixLinfNorm v (evalOnlineSign signRule ξ v)` is `Q`-integrable. -/
theorem integrable_maxPrefixLinfNorm_of_isOnlineSignRule {m N : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    {signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ}
    (hrule : IsOnlineSignRule signRule) (v : Fin m → Fin N → ℝ) :
    Integrable (fun ξ ↦ maxPrefixLinfNorm v (evalOnlineSign signRule ξ v)) Q := by
  have hm : Measurable (Function.uncurry maxPrefixLinfNorm ∘
      fun ξ : Ξ ↦ (v, evalOnlineSign signRule ξ v)) := measurable_maxPrefixLinfNorm.comp
    (measurable_const.prodMk
      ((measurable_evalOnlineSign hrule).comp (measurable_id.prodMk measurable_const)))
  let C : ℝ := ∑ i : Fin m, ‖WithLp.toLp ⊤ (v i)‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine Integrable.of_mem_Icc 0 C hm.aemeasurable (ae_of_all _ fun ξ ↦
    ⟨maxPrefixLinfNorm_nonneg _ _, (maxPrefixLinfNorm_le_iff _ _ hC).mpr fun k _ ↦ ?_⟩)
  rw [toLp_top_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg (WithLp.toLp ⊤ (v i))))
  change ‖evalOnlineSign signRule ξ v i • WithLp.toLp ⊤ (v i)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_evalOnlineSign_eq_one hrule ξ v i, one_mul]

/-- Maximum `ℓ¹` norm `sup_i ‖v_i‖₁` across a stream `v : Fin m → Fin N → ℝ`. -/
noncomputable def maxL1Norm {m N : ℕ} (v : Fin m → Fin N → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin m ↦ ‖WithLp.toLp 1 (v i)‖₊) : ℝ≥0)
theorem maxL1Norm_def {m N : ℕ} (v : Fin m → Fin N → ℝ) :
    maxL1Norm v = ((Finset.univ.sup fun i : Fin m ↦ ‖WithLp.toLp 1 (v i)‖₊) : ℝ≥0) := by rfl
/-- `maxL1Norm v` is always nonnegative. -/
theorem maxL1Norm_nonneg {m N : ℕ} (v : Fin m → Fin N → ℝ) : 0 ≤ maxL1Norm v := NNReal.coe_nonneg _
/-- Every vector `v i` in the stream satisfies `‖WithLp.toLp 1 (v i)‖ ≤ maxL1Norm v`. -/
theorem norm_toLp_le_maxL1Norm {m N : ℕ} (v : Fin m → Fin N → ℝ) (i : Fin m) :
    ‖WithLp.toLp 1 (v i)‖ ≤ maxL1Norm v := NNReal.coe_le_coe.mpr
  (Finset.le_sup (f := fun j : Fin m ↦ ‖WithLp.toLp 1 (v j)‖₊) (Finset.mem_univ i))
/-- `maxL1Norm v = 0` holds if and only if every vector `v i` is `0`. -/
@[simp] theorem maxL1Norm_eq_zero_iff {m N : ℕ} (v : Fin m → Fin N → ℝ) :
    maxL1Norm v = 0 ↔ ∀ i : Fin m, v i = 0 := by
  rw [maxL1Norm_def, NNReal.coe_eq_zero, ← bot_eq_zero, Finset.sup_eq_bot_iff]
  exact ⟨fun h i ↦ WithLp.toLp_injective 1 (nnNorm_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h i]⟩

/-! ### Parallel countable-round online cube-walk sign selection -/

private abbrev RoundSeed (N m : ℕ) : Type := (Fin N → ℝ) × (Fin m → ℝ)
private noncomputable def roundSeedMeasure (N m : ℕ) (T : ℝ) : Measure (RoundSeed N m) :=
  (cubeUniformMeasure N T).prod (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
private noncomputable def parallelMeasure (N m : ℕ) (T : ℝ) : Measure (ℕ → RoundSeed N m) :=
  Measure.infinitePi fun _ : ℕ ↦ roundSeedMeasure N m T
private lemma isProbabilityMeasure_roundSeedMeasure {N m : ℕ} {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (roundSeedMeasure N m T) := by
  let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  unfold roundSeedMeasure; infer_instance
private lemma isProbabilityMeasure_parallelMeasure {N m : ℕ} {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (parallelMeasure N m T) := by
  let _ := isProbabilityMeasure_roundSeedMeasure (N := N) (m := m) hT
  unfold parallelMeasure; infer_instance
private noncomputable def rademacherSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
private lemma rademacherSign_eq_one_or_neg_one (x : ℝ) :
    rademacherSign x = 1 ∨ rademacherSign x = -1 := by
  unfold rademacherSign; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
private lemma measurable_rademacherSign : Measurable rademacherSign :=
  Measurable.ite (measurableSet_Ici.preimage measurable_id) measurable_const measurable_const
private lemma hasLaw_rademacherSign : HasLaw rademacherSign
    TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure := by
  refine HasLaw.id.congr ?_
  rw [EventuallyEq, ae_iff, TauCeti.Probability.rademacherMeasure_eq]; dsimp only [id]
  have hm : MeasurableSet {x : ℝ | ¬ rademacherSign x = x} :=
    (measurableSet_eq_fun measurable_rademacherSign measurable_id).compl
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  have hn1 : (-1 : ℝ) ∉ {x : ℝ | ¬ rademacherSign x = x} := by norm_num [rademacherSign]
  have hp1 : (1 : ℝ) ∉ {x : ℝ | ¬ rademacherSign x = x} := by norm_num [rademacherSign]
  simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hp1]
private def subStreamPrefix {α : Type*} {k : ℕ} (pref : Fin k → α) (j : Fin k) :
    Fin ((j : ℕ) + 1) → α :=
  fun q ↦ pref ⟨q.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.2) j.isLt⟩
private lemma subStreamPrefix_streamPrefix {α : Type*} {m : ℕ} (s : Fin m → α) (i : Fin m)
    (j : Fin ((i : ℕ) + 1)) : subStreamPrefix (streamPrefix s i) j =
      streamPrefix s ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩ := by
  ext q; simp [subStreamPrefix, streamPrefix_apply]
private noncomputable def roundCubeKeep (m N : ℕ) (T : ℝ)
    (rem : (ℕ → RoundSeed N m) → ∀ (i : Fin m), (Fin ((i : ℕ) + 1) → Fin N → ℝ) → Bool)
    (r : ℕ) (ξ : ℕ → RoundSeed N m) (i : Fin m) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ) : Bool :=
  cubeThinningKeep N T i (ξ r).1 fun j ↦
    (if rem ξ ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩ (subStreamPrefix pref j)
      then pref j else 0,
      rademacherSign ((ξ r).2 ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩))
private noncomputable def itemRemaining (m N : ℕ) (T : ℝ) :
    ℕ → (ℕ → RoundSeed N m) → ∀ (i : Fin m), (Fin ((i : ℕ) + 1) → Fin N → ℝ) → Bool
  | 0, _, _, _ => true
  | r + 1, ξ, i, pref =>
    itemRemaining m N T r ξ i pref && !(roundCubeKeep m N T (itemRemaining m N T r) r ξ i pref)
private noncomputable def roundAccepts (m N : ℕ) (T : ℝ) (r : ℕ) (ξ : ℕ → RoundSeed N m)
    (i : Fin m) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ) : Bool :=
  itemRemaining m N T r ξ i pref && roundCubeKeep m N T (itemRemaining m N T r) r ξ i pref
private noncomputable def remStream {m N : ℕ} (T : ℝ) (r : ℕ) (ξ : ℕ → RoundSeed N m)
    (v : Fin m → Fin N → ℝ) (j : Fin m) : Fin N → ℝ :=
  if itemRemaining m N T r ξ j (streamPrefix v j) then v j else 0
private lemma roundCubeKeep_streamPrefix_eq {m N : ℕ} (T : ℝ) (r : ℕ)
    (ξ : ℕ → RoundSeed N m) (v : Fin m → Fin N → ℝ) (i : Fin m) :
    roundCubeKeep m N T (itemRemaining m N T r) r ξ i (streamPrefix v i) =
      evalOnlineKeep (cubeThinningKeep N T) (ξ r).1
        (fun j ↦ (remStream T r ξ v j, rademacherSign ((ξ r).2 j))) i := by
  rw [roundCubeKeep, evalOnlineKeep_apply]
  congr 1; ext j <;> simp [subStreamPrefix_streamPrefix, streamPrefix_apply, remStream]
private lemma itemRemaining_eq_true_iff {m N : ℕ} (T : ℝ) (t : ℕ)
    (ξ : ℕ → RoundSeed N m) (i : Fin m) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ) :
    itemRemaining m N T t ξ i pref = true ↔ ∀ r < t, roundAccepts m N T r ξ i pref = false := by
  induction t with
  | zero => simp [itemRemaining]
  | succ t ih =>
    simp only [itemRemaining, roundAccepts, Bool.and_eq_true, Bool.not_eq_true', ih,
      Nat.lt_succ_iff_lt_or_eq]
    refine ⟨fun ⟨hprev, hcur⟩ r hr ↦ hr.elim (hprev r) fun hrt ↦ ?_,
      fun h ↦ ⟨fun r hr ↦ h r (Or.inl hr), ?_⟩⟩
    · subst hrt; cases itemRemaining m N T r ξ i pref <;> simp [hcur]
    · have hrem : itemRemaining m N T t ξ i pref = true := ih.mpr fun r hr ↦ h r (Or.inl hr)
      simpa [hrem] using h t (Or.inr rfl)
private lemma roundAccepts_unique {m N : ℕ} {T : ℝ} {r₁ r₂ : ℕ} {ξ : ℕ → RoundSeed N m}
    {i : Fin m} {pref : Fin ((i : ℕ) + 1) → Fin N → ℝ}
    (h₁ : roundAccepts m N T r₁ ξ i pref = true) (h₂ : roundAccepts m N T r₂ ξ i pref = true) :
    r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact Bool.noConfusion (h₁.symm.trans ((itemRemaining_eq_true_iff T r₂ ξ i pref).mp
      (((Bool.and_eq_true _ _).mp h₂).1) r₁ hlt))
  · rfl
  · exact Bool.noConfusion (h₂.symm.trans ((itemRemaining_eq_true_iff T r₁ ξ i pref).mp
      (((Bool.and_eq_true _ _).mp h₁).1) r₂ hgt))
private lemma measurable_roundCubeKeep (m N : ℕ) (T : ℝ)
    {rem : (ℕ → RoundSeed N m) → ∀ (i : Fin m), (Fin ((i : ℕ) + 1) → Fin N → ℝ) → Bool}
    (hrem : ∀ i : Fin m, Measurable (Function.uncurry (fun ξ ↦ rem ξ i))) (r : ℕ) (i : Fin m) :
    Measurable (Function.uncurry (fun ξ ↦ roundCubeKeep m N T rem r ξ i)) := by
  refine ((isRetainedOnlineStreamRule_iff.mp
    (isRetainedOnlineStreamRule_cubeThinningKeep N T)).1 i).comp
    ((measurable_fst.comp ((measurable_pi_apply r).comp measurable_fst)).prodMk ?_)
  refine Measurable.of_eval fun j ↦ ?_
  let j' : Fin m := ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.isLt⟩
  have hsub : Measurable (fun p : (ℕ → RoundSeed N m) × (Fin ((i : ℕ) + 1) → Fin N → ℝ) ↦
      subStreamPrefix p.2 j) := Measurable.of_eval fun q ↦ (measurable_pi_apply
    (⟨q.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.2) j.isLt⟩ : Fin ((i : ℕ) + 1))).comp
    measurable_snd
  have hcond : MeasurableSet {p : (ℕ → RoundSeed N m) × (Fin ((i : ℕ) + 1) → Fin N → ℝ) |
      rem p.1 j' (subStreamPrefix p.2 j) = true} :=
    (measurableSet_singleton true).preimage ((hrem j').comp (measurable_fst.prodMk hsub))
  exact (Measurable.ite hcond ((measurable_pi_apply j).comp measurable_snd)
    measurable_const).prodMk (measurable_rademacherSign.comp ((measurable_pi_apply j').comp
      (measurable_snd.comp ((measurable_pi_apply r).comp measurable_fst))))
private lemma measurable_itemRemaining (m N : ℕ) (T : ℝ) (r : ℕ) :
    ∀ i : Fin m, Measurable (Function.uncurry (fun ξ ↦ itemRemaining m N T r ξ i)) := by
  induction r with
  | zero => intro _; exact measurable_const
  | succ r ih =>
    intro i; exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 && !b.2)).comp
      ((ih i).prodMk (measurable_roundCubeKeep m N T ih r i))
private lemma measurable_roundAccepts (m N : ℕ) (T : ℝ) (r : ℕ) (i : Fin m) :
    Measurable (Function.uncurry (fun ξ ↦ roundAccepts m N T r ξ i)) := by
  have hm := measurable_itemRemaining m N T r
  exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 && b.2)).comp
    ((hm i).prodMk (measurable_roundCubeKeep m N T hm r i))
private noncomputable def parallelSignRule {m N : ℕ} (T : ℝ) (i : Fin m)
    (ξ : ℕ → RoundSeed N m) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ) : ℝ := by
  classical
  exact if hd : ∃ r : ℕ, roundAccepts m N T r ξ i pref = true
    then rademacherSign ((ξ (Nat.find hd)).2 i) else 1
private lemma isOnlineSignRule_parallelSignRule {m N : ℕ} (T : ℝ) :
    IsOnlineSignRule (parallelSignRule (m := m) (N := N) T) := by
  rw [isOnlineSignRule_iff]; refine ⟨fun i ↦ ?_, fun i ξ pref ↦ ?_⟩
  · let P₀ : (ℕ → RoundSeed N m) × (Fin ((i : ℕ) + 1) → Fin N → ℝ) → Prop :=
      fun p ↦ (∀ r : ℕ, roundAccepts m N T r p.1 i p.2 = false) ∨
        ∃ r : ℕ, roundAccepts m N T r p.1 i p.2 = true ∧ rademacherSign ((p.1 r).2 i) = 1
    have hP₀_meas : MeasurableSet {p | P₀ p} := by
      rw [show {p | P₀ p} = (⋂ r : ℕ, {p | roundAccepts m N T r p.1 i p.2 = false}) ∪
          ⋃ r : ℕ, ({p | roundAccepts m N T r p.1 i p.2 = true} ∩
            {p | rademacherSign ((p.1 r).2 i) = 1}) by ext p; simp [P₀]]
      refine (MeasurableSet.iInter fun r ↦
          (measurableSet_singleton false).preimage (measurable_roundAccepts m N T r i)).union
        (MeasurableSet.iUnion fun r ↦
          ((measurableSet_singleton true).preimage (measurable_roundAccepts m N T r i)).inter ?_)
      exact (measurableSet_singleton (1 : ℝ)).preimage (measurable_rademacherSign.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp
          ((measurable_pi_apply r).comp measurable_fst))))
    classical
    have hfun : Function.uncurry (parallelSignRule T i) = fun p ↦ if P₀ p then (1 : ℝ) else -1 := by
      ext ⟨ξ, pref⟩; dsimp only [Function.uncurry, parallelSignRule, P₀]
      split_ifs with hd hp₀ hp₀
      · rcases hp₀ with hall | ⟨r, hr, hs⟩
        · exact False.elim (Bool.noConfusion ((Nat.find_spec hd).symm.trans (hall (Nat.find hd))))
        · exact roundAccepts_unique (Nat.find_spec hd) hr ▸ hs
      · rcases rademacherSign_eq_one_or_neg_one ((ξ (Nat.find hd)).2 i) with h1 | hm1
        · exact False.elim (hp₀ (Or.inr ⟨Nat.find hd, Nat.find_spec hd, h1⟩))
        · exact hm1
      · rfl
      · exact False.elim (hp₀ (Or.inl fun r ↦ Bool.eq_false_iff.mpr fun h ↦ hd ⟨r, h⟩))
    exact hfun ▸ Measurable.ite hP₀_meas measurable_const measurable_const
  · classical
    unfold parallelSignRule; split_ifs; exacts [rademacherSign_eq_one_or_neg_one _, Or.inl rfl]
private lemma itemRemaining_congr_seed_prefix (m N : ℕ) (T : ℝ) :
    ∀ {t : ℕ} {ξ₁ ξ₂ : ℕ → RoundSeed N m},
      (∀ r < t, ξ₁ r = ξ₂ r) → ∀ (i : Fin m) (pref : Fin ((i : ℕ) + 1) → Fin N → ℝ),
      itemRemaining m N T t ξ₁ i pref = itemRemaining m N T t ξ₂ i pref
  | 0, _, _, _, _, _ => rfl
  | t + 1, ξ₁, ξ₂, h, i, pref => by
    have ih (j : Fin m) (p : Fin ((j : ℕ) + 1) → Fin N → ℝ) :
        itemRemaining m N T t ξ₁ j p = itemRemaining m N T t ξ₂ j p :=
      itemRemaining_congr_seed_prefix m N T (fun r hr ↦ h r (Nat.lt_succ_of_lt hr)) j p
    simp only [itemRemaining, roundCubeKeep, ih, h t (Nat.lt_succ_self t)]
private noncomputable def extendSeedPrefix {m N t : ℕ} (z : Fin t → RoundSeed N m) :
    ℕ → RoundSeed N m := fun r ↦ if hr : r < t then z ⟨r, hr⟩ else 0
private lemma measurable_extendSeedPrefix {m N t : ℕ} :
    Measurable (extendSeedPrefix (m := m) (N := N) (t := t)) :=
  Measurable.of_eval fun r ↦ by
    unfold extendSeedPrefix; split_ifs with hr
    · exact measurable_pi_apply (⟨r, hr⟩ : Fin t)
    · exact measurable_const

private lemma prob_itemRemaining_le_pow {m N : ℕ} {T : ℝ} (hT : 0 < T)
    (v : Fin m → Fin N → ℝ) (i : Fin m) (t : ℕ) :
    (parallelMeasure N m T).real {ξ | itemRemaining m N T t ξ i (streamPrefix v i) = true} ≤
      (‖WithLp.toLp 1 (v i)‖ / T) ^ t := by
  let _ := isProbabilityMeasure_roundSeedMeasure (N := N) (m := m) hT
  let _ := isProbabilityMeasure_parallelMeasure (N := N) (m := m) hT
  let μE : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  let μ₀ := roundSeedMeasure N m T
  let Q := parallelMeasure N m T
  induction t with
  | zero => simp [pow_zero]
  | succ t ih =>
    let π_pref : (ℕ → RoundSeed N m) → (Fin t → RoundSeed N m) := fun ξ q ↦ ξ q.1
    have hπ_meas : Measurable π_pref := Measurable.of_eval fun q ↦ measurable_pi_apply q.1
    have hind_step : IndepFun π_pref (fun ξ ↦ ξ t) Q :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ y ↦ y) fun _ ↦ measurable_id
        ).indepFun_prefix (fun r ↦ measurable_pi_apply r) t
    let μP := Q.map π_pref
    let _ : IsProbabilityMeasure μP :=
      (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr inferInstance
    have hpair_law : HasLaw (fun ξ ↦ (π_pref ξ, ξ t)) (μP.prod μ₀) Q :=
      hind_step.hasLaw_prod (hasLaw_map hπ_meas.aemeasurable)
        ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) t⟩
    have hcongr (ξ : ℕ → RoundSeed N m) (j : Fin m) :
        itemRemaining m N T t ξ j (streamPrefix v j) =
          itemRemaining m N T t (extendSeedPrefix (π_pref ξ)) j (streamPrefix v j) :=
      itemRemaining_congr_seed_prefix m N T (fun r hr ↦ by
        dsimp only [extendSeedPrefix, π_pref]; rw [dite_eq_left_of_eq_true (eq_true hr)]) j _
    let A : Set (Fin t → RoundSeed N m) :=
      {z | itemRemaining m N T t (extendSeedPrefix z) i (streamPrefix v i) = true}
    have hA_meas : MeasurableSet A := (measurableSet_singleton true).preimage
      ((measurable_itemRemaining m N T t i).comp
        (measurable_extendSeedPrefix.prodMk measurable_const))
    let E : Set ((Fin t → RoundSeed N m) × RoundSeed N m) :=
      {q | q.1 ∈ A ∧ evalOnlineKeep (cubeThinningKeep N T) q.2.1
        (fun j ↦ (remStream T t (extendSeedPrefix q.1) v j, rademacherSign (q.2.2 j))) i = false}
    have hE_meas : MeasurableSet E := by
      refine (hA_meas.preimage measurable_fst).inter ((measurableSet_singleton false).preimage ?_)
      refine ((measurable_pi_apply i).comp
        (measurable_evalOnlineKeep (isRetainedOnlineStreamRule_cubeThinningKeep N T))).comp
        ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun j ↦ ?_))
      have hj_meas : MeasurableSet {z : Fin t → RoundSeed N m |
          itemRemaining m N T t (extendSeedPrefix z) j (streamPrefix v j) = true} :=
        (measurableSet_singleton true).preimage ((measurable_itemRemaining m N T t j).comp
          (measurable_extendSeedPrefix.prodMk measurable_const))
      exact (Measurable.ite (hj_meas.preimage measurable_fst) measurable_const
        measurable_const).prodMk (measurable_rademacherSign.comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
    have hpre : {ξ | itemRemaining m N T (t + 1) ξ i (streamPrefix v i) = true} =
        {ξ | (π_pref ξ, ξ t) ∈ E} := by
      ext ξ
      have hrem_eq : remStream T t ξ v = remStream T t (extendSeedPrefix (π_pref ξ)) v := by
        ext j r; simp [remStream, hcongr ξ j]
      simp only [Set.mem_ofPred_eq, itemRemaining, Bool.and_eq_true, Bool.not_eq_true',
        roundCubeKeep_streamPrefix_eq, E, A, hcongr ξ i, hrem_eq]
    have hε_law (j : Fin m) : HasLaw (fun e : Fin m → ℝ ↦ rademacherSign (e j))
        TauCeti.Probability.rademacherMeasure μE := hasLaw_rademacherSign.fun_comp
      (measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) j).hasLaw
    have hε_indep : iIndepFun (fun j (e : Fin m → ℝ) ↦ rademacherSign (e j)) μE :=
      (iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ rademacherSign) (fun _ ↦ measurable_rademacherSign)
    let c : ℝ≥0∞ := ENNReal.ofReal (‖WithLp.toLp 1 (v i)‖ / T)
    have hslice (z : Fin t → RoundSeed N m) :
        μ₀ (Prod.mk z ⁻¹' E) ≤ A.indicator (fun _ ↦ c) z := by
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz, ← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal ?_
        have hSe : Prod.mk z ⁻¹' E = {w | evalOnlineKeep (cubeThinningKeep N T) w.1
            (fun j ↦ (remStream T t (extendSeedPrefix z) v j, rademacherSign (w.2 j))) i = false} :=
          by ext w; simp [E, hz]
        have hdisc := prob_cubeThinningKeep_false_le hT μE
          (remStream T t (extendSeedPrefix z) v) hε_law hε_indep i
        have hrem_i : remStream T t (extendSeedPrefix z) v i = v i := by
          have hz' : itemRemaining m N T t (extendSeedPrefix z) i (streamPrefix v i) = true := hz
          dsimp only [remStream]; rw [hz']; simp
        rwa [hSe, show μ₀ = (cubeUniformMeasure N T).prod μE from rfl, ← hrem_i]
      · simp [show Prod.mk z ⁻¹' E = ∅ by ext w; simp [E, hz], Set.indicator_of_notMem hz]
    have hprod_le : (μP.prod μ₀) E ≤ c * μP A := (Measure.prod_apply hE_meas).trans_le
      ((lintegral_mono hslice).trans_eq (lintegral_indicator_const hA_meas c))
    have hA_prob : μP.real A =
        Q.real {ξ | itemRemaining m N T t ξ i (streamPrefix v i) = true} := by
      change (Q.map π_pref).real {x | x ∈ A} = _
      rw [← (hasLaw_map (P := Q) hπ_meas.aemeasurable).measureReal_eq (p := (· ∈ A)) hA_meas]
      congr 1; ext ξ; simp [A, hcongr ξ i]
    change Q.real {ξ | itemRemaining m N T (t + 1) ξ i (streamPrefix v i) = true} ≤ _
    rw [hpre, hpair_law.measureReal_eq (p := (· ∈ E)) hE_meas]
    have hreal : (μP.prod μ₀).real E ≤ (‖WithLp.toLp 1 (v i)‖ / T) * μP.real A :=
      (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μP A))
        hprod_le).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          measureReal_def])
    rw [hA_prob, mul_comm] at hreal
    exact hreal.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans_eq (pow_succ _ t).symm)
private noncomputable def acceptRound {m N : ℕ} (T : ℝ) (v : Fin m → Fin N → ℝ) (i : Fin m)
    (ξ : ℕ → RoundSeed N m) : ℕ := by
  classical
  exact if hd : ∃ r : ℕ, roundAccepts m N T r ξ i (streamPrefix v i) = true
    then Nat.find hd + 1 else 0
private lemma measurable_acceptRound {m N : ℕ} (T : ℝ) (v : Fin m → Fin N → ℝ) (i : Fin m) :
    Measurable (acceptRound T v i) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  cases n with
  | zero =>
    rw [show acceptRound T v i ⁻¹' {0} =
        ⋂ r : ℕ, {ξ | roundAccepts m N T r ξ i (streamPrefix v i) = false} by
      ext ξ; classical
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        acceptRound]
      split_ifs with hd
      · simp only [false_iff, not_forall]; obtain ⟨r, hr⟩ := hd; exact ⟨r, by simp [hr]⟩
      · exact ⟨fun _ r ↦ Bool.eq_false_iff.mpr fun h ↦ hd ⟨r, h⟩, fun _ ↦ rfl⟩]
    exact MeasurableSet.iInter fun r ↦ (measurableSet_singleton false).preimage
      ((measurable_roundAccepts m N T r i).comp (measurable_id.prodMk measurable_const))
  | succ r =>
    rw [show acceptRound T v i ⁻¹' {r + 1} =
        {ξ | roundAccepts m N T r ξ i (streamPrefix v i) = true} by
      ext ξ; classical
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, acceptRound]
      refine ⟨fun h ↦ by split_ifs at h with hd; exact (Nat.succ.inj h) ▸ Nat.find_spec hd,
        fun hr ↦ ?_⟩
      have hd : ∃ r', roundAccepts m N T r' ξ i (streamPrefix v i) = true := ⟨r, hr⟩
      rw [dite_eq_left_of_eq_true (eq_true hd), roundAccepts_unique (Nat.find_spec hd) hr]]
    exact (measurableSet_singleton true).preimage
      ((measurable_roundAccepts m N T r i).comp (measurable_id.prodMk measurable_const))

/-- **Uniform scale-`M` online `±1` vector balancing.** For any `m, N : ℕ` and scale `0 < M`,
there exists a probability space `(Ξ, Q)` and a single causal online `±1` sign rule `signRule` such
that for every stream `v : Fin m → Fin N → ℝ` satisfying `∀ i, ‖v_i‖₁ ≤ M`, the prefix `ℓ^∞`
discrepancy satisfies `∫ ξ, maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) ∂Q ≤
2 * M * (3 + Real.logb 2 (1 + (∑ i, ‖v_i‖₁) / (2 * M)))`. -/
theorem exists_online_vector_balancing_of_le {m N : ℕ} {M : ℝ} (hM : 0 < M) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ,
        IsOnlineSignRule signRule ∧
        ∀ v : Fin m → Fin N → ℝ, (∀ i : Fin m, ‖WithLp.toLp 1 (v i)‖ ≤ M) →
          Integrable (fun ξ ↦ maxPrefixLinfNorm v (evalOnlineSign signRule ξ v)) Q ∧
          ∫ ξ, maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) ∂Q ≤
            2 * M * (3 + Real.logb 2 (1 + (∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) / (2 * M))) := by
  let T : ℝ := 2 * M; have hT : 0 < T := by positivity
  let Q := parallelMeasure N m T
  let _ := isProbabilityMeasure_parallelMeasure (N := N) (m := m) hT
  refine ⟨ℕ → RoundSeed N m, inferInstance, Q, inferInstance,
    parallelSignRule T, isOnlineSignRule_parallelSignRule T, fun v hv ↦ ?_⟩
  have hint := integrable_maxPrefixLinfNorm_of_isOnlineSignRule Q
    (isOnlineSignRule_parallelSignRule T) v
  refine ⟨hint, ?_⟩
  let p : Fin m → ℝ := fun i ↦ ‖WithLp.toLp 1 (v i)‖ / T
  have hp_mem (i : Fin m) : p i ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (norm_nonneg _) hT.le, (div_le_iff₀ hT).mpr (by dsimp only [T]; linarith [hv i])⟩
  have hae_acc : ∀ᵐ ξ ∂Q, ∀ i : Fin m,
      ∃ r : ℕ, roundAccepts m N T r ξ i (streamPrefix v i) = true := by
    refine eventually_all.mpr fun i ↦ ?_; rw [ae_iff]
    let B : Set (ℕ → RoundSeed N m) :=
      {ξ | ¬ ∃ r : ℕ, roundAccepts m N T r ξ i (streamPrefix v i) = true}
    have hB_le (t : ℕ) : Q.real B ≤ (1 / 2 : ℝ) ^ t :=
      (measureReal_mono (fun ξ (hξ : ξ ∈ B) ↦ (itemRemaining_eq_true_iff T t ξ i _).mpr fun r _ ↦
        Bool.eq_false_iff.mpr fun h ↦ hξ ⟨r, h⟩) (measure_ne_top Q _)).trans
        ((prob_itemRemaining_le_pow hT v i t).trans (pow_le_pow_left₀ (hp_mem i).1 (hp_mem i).2 t))
    have hB_real_zero : Q.real B = 0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hB_le) measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff (Q B)).mp hB_real_zero).resolve_right (measure_ne_top Q B)
  let Y : Fin m → (ℕ → RoundSeed N m) → ℕ := fun i ↦ acceptRound T v i
  have hY_tail (i : Fin m) (t : ℕ) (_ : 1 ≤ t) : Q.real {ξ | t < Y i ξ} ≤ (p i) ^ t := by
    refine (measureReal_mono (fun ξ hξ ↦ ?_) (measure_ne_top Q _)).trans
      (prob_itemRemaining_le_pow hT v i t)
    classical
    simp only [Set.mem_ofPred_eq, Y, acceptRound] at hξ; split_ifs at hξ with hd
    · exact (itemRemaining_eq_true_iff T t ξ i _).mpr fun r hr ↦
        Bool.eq_false_iff.mpr (Nat.find_min hd (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hξ)))
    · exact False.elim (Nat.not_lt_zero _ hξ)
  obtain ⟨hτ_int, hτ_exp⟩ := integral_sup_nat_le_of_geom_tail Q
    (fun i ↦ (measurable_acceptRound T v i).aemeasurable) hp_mem hY_tail
  have hae_bound : ∀ᵐ ξ ∂Q, maxPrefixLinfNorm v (evalOnlineSign (parallelSignRule T) ξ v) ≤
      T * ((Finset.univ.sup fun i ↦ Y i ξ : ℕ) : ℝ) := by
    filter_upwards [hae_acc] with ξ hξ
    let τ : ℕ := Finset.univ.sup fun i ↦ Y i ξ
    refine (maxPrefixLinfNorm_le_iff _ _ (by positivity)).mpr fun k _ ↦ ?_
    let term : ℕ → Fin m → Fin N → ℝ := fun r j ↦
      if evalOnlineKeep (cubeThinningKeep N T) (ξ r).1
        (fun q ↦ (remStream T r ξ v q, rademacherSign ((ξ r).2 q))) j
      then rademacherSign ((ξ r).2 j) • remStream T r ξ v j else 0
    have hpoint (j : Fin m) : evalOnlineSign (parallelSignRule T) ξ v j • v j =
        ∑ r ∈ Finset.range τ, term r j := by
      classical
      let r_j := Nat.find (hξ j)
      have hr_spec : roundAccepts m N T r_j ξ j (streamPrefix v j) = true := Nat.find_spec (hξ j)
      have hYj : Y j ξ = r_j + 1 := by
        dsimp only [Y, acceptRound]; rw [dite_eq_left_of_eq_true (eq_true (hξ j))]
      have hr_mem : r_j ∈ Finset.range τ := Finset.mem_range.mpr
        (by have := Finset.le_sup (f := fun i ↦ Y i ξ) (Finset.mem_univ j); omega)
      rw [Finset.sum_eq_single r_j]
      · obtain ⟨hrem_j, hkeep_j⟩ := (Bool.and_eq_true _ _).mp hr_spec
        rw [roundCubeKeep_streamPrefix_eq] at hkeep_j
        rw [evalOnlineSign_apply, show parallelSignRule T j ξ (streamPrefix v j) =
          rademacherSign ((ξ r_j).2 j) by dsimp only [parallelSignRule]; rw [
            dite_eq_left_of_eq_true (eq_true (hξ j))]]
        dsimp only [term]; rw [hkeep_j]; dsimp only [remStream]; rw [hrem_j]; simp
      · intro r _ hr_ne
        have hf : roundAccepts m N T r ξ j (streamPrefix v j) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hr_ne (roundAccepts_unique h hr_spec)
        rw [roundAccepts, roundCubeKeep_streamPrefix_eq] at hf
        cases hrem : itemRemaining m N T r ξ j (streamPrefix v j)
        · dsimp only [term, remStream]; rw [hrem]; simp
        · rw [hrem, Bool.true_and] at hf; dsimp only [term]; rw [hf]; simp
      · intro hnot; exact False.elim (hnot hr_mem)
    simp_rw [hpoint]; rw [Finset.sum_comm, toLp_top_sum]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ norm_toLp_runningSum_cubeThinningKeep_le hT.le (ξ r).1
        (remStream T r ξ v) (fun q ↦ rademacherSign ((ξ r).2 q)) k).trans_eq
        (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, τ]))
  have hS₁_eq : (∑ i : Fin m, p i) = (∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) / (2 * M) := by
    dsimp only [p, T]; rw [Finset.sum_div]
  refine (integral_mono_ae hint (hτ_int.const_mul T) hae_bound).trans ?_
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hS₁_eq ▸ hτ_exp) hT.le

/-- **Online `±1` vector balancing.** For any `v : Fin m → Fin N → ℝ`, there exists a probability
space `(Ξ, Q)` and a causal online `±1` sign rule `signRule` such that
`∫ ξ, maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) ∂Q ≤
  2 * maxL1Norm v * (3 + Real.logb 2 (1 + (∑ i, ‖v_i‖₁) / (2 * maxL1Norm v)))`. -/
theorem exists_online_vector_balancing {m N : ℕ} (v : Fin m → Fin N → ℝ) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ signRule : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ,
        IsOnlineSignRule signRule ∧
        Integrable (fun ξ ↦ maxPrefixLinfNorm v (evalOnlineSign signRule ξ v)) Q ∧
        ∫ ξ, maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) ∂Q ≤
          2 * maxL1Norm v *
            (3 + Real.logb 2 (1 + (∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) / (2 * maxL1Norm v))) := by
  rcases eq_or_lt_of_le (maxL1Norm_nonneg v) with hzero | hpos
  · have hv0 : ∀ i : Fin m, v i = 0 := (maxL1Norm_eq_zero_iff v).mp hzero.symm
    let signRule : (i : Fin m) → Unit → (Fin ((i : ℕ) + 1) → Fin N → ℝ) → ℝ := fun _ _ _ ↦ 1
    have hrule : IsOnlineSignRule signRule := ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ Or.inl rfl⟩
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, signRule, hrule,
      integrable_maxPrefixLinfNorm_of_isOnlineSignRule _ hrule v, ?_⟩
    have hval (ξ : Unit) : maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) = 0 :=
      le_antisymm ((maxPrefixLinfNorm_le_iff _ _ le_rfl).mpr fun _ _ ↦ by simp [hv0])
        (maxPrefixLinfNorm_nonneg _ _)
    simp [hval, ← hzero]
  · obtain ⟨Ξ, mΞ, Q, hQ, signRule, hrule, hbal⟩ := exists_online_vector_balancing_of_le hpos
    obtain ⟨hint, hexp⟩ := hbal v (norm_toLp_le_maxL1Norm v)
    exact ⟨Ξ, mΞ, Q, hQ, signRule, hrule, hint, hexp⟩

/-- **Cardinality form of the online vector-balancing bound (`O(sup_i ‖v_i‖₁ log m)`).** For any
`v : Fin m → Fin N → ℝ`, the bound in `exists_online_vector_balancing` is at most
`2 * maxL1Norm v * (3 + Real.logb 2 (1 + (m : ℝ) / 2))`, and for `2 ≤ m` at most
`8 * maxL1Norm v * Real.logb 2 m`. -/
theorem vector_balancing_bound_le_log_card {m N : ℕ} (v : Fin m → Fin N → ℝ) :
    2 * maxL1Norm v *
        (3 + Real.logb 2 (1 + (∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) / (2 * maxL1Norm v))) ≤
      2 * maxL1Norm v * (3 + Real.logb 2 (1 + (m : ℝ) / 2)) ∧
    (2 ≤ m → 2 * maxL1Norm v * (3 + Real.logb 2 (1 + (m : ℝ) / 2)) ≤
      8 * maxL1Norm v * Real.logb 2 m) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hM_nn : 0 ≤ 2 * maxL1Norm v := mul_nonneg zero_le_two (maxL1Norm_nonneg v)
  refine ⟨?_, fun hm ↦ ?_⟩
  · rcases eq_or_lt_of_le (maxL1Norm_nonneg v) with hzero | hpos
    · simp [← hzero]
    · have hsum_le : ∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖ ≤ (m : ℝ) * maxL1Norm v :=
        (Finset.sum_le_sum fun i _ ↦ norm_toLp_le_maxL1Norm v i).trans_eq (by simp)
      have hdiv_le : (∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) / (2 * maxL1Norm v) ≤ (m : ℝ) / 2 :=
        ((div_le_div_iff_of_pos_right (by positivity)).mpr hsum_le).trans_eq
          (by field_simp [hpos.ne'])
      have hsum_nn : 0 ≤ (∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) / (2 * maxL1Norm v) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hM_nn
      have hlog := Real.logb_le_logb_of_le h2 (by linarith) (by linarith : 1 + _ ≤ 1 + (m : ℝ) / 2)
      exact mul_le_mul_of_nonneg_left (by linarith) hM_nn
  · have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_le : Real.logb 2 (1 + (m : ℝ) / 2) ≤ Real.logb 2 m :=
      Real.logb_le_logb_of_le h2 (by positivity) (by linarith)
    have hlog_ge_one : 1 ≤ Real.logb 2 m :=
      (Real.le_logb_iff_rpow_le h2 (by linarith)).mpr (by simpa using hm_real)
    exact (mul_le_mul_of_nonneg_left (by linarith :
      3 + Real.logb 2 (1 + (m : ℝ) / 2) ≤ 4 * Real.logb 2 m) hM_nn).trans_eq (by ring)

/-! ### Joint intended-domain non-vacuity witness (`N = 2, m = 3`) -/

/-- **Joint intended-domain non-vacuity witness (`N = 2, m = 3`).** Exhibits three nonzero,
pairwise non-collinear vectors in `ℝ^2` with `maxL1Norm v = 3 / 2 > 0` and instantiates online
`±1` vector balancing with explicit finite expected prefix `ℓ^∞` discrepancy `< 15`. -/
theorem exists_nontrivial_vectorBalancing_witness :
    ∃ v : Fin 3 → Fin 2 → ℝ, (∀ i : Fin 3, v i ≠ 0) ∧
      (∀ (i j : Fin 3), i ≠ j → ∀ c : ℝ, v i ≠ c • v j) ∧ maxL1Norm v = 3 / 2 ∧
      ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
        ∃ signRule : (i : Fin 3) → Ξ → (Fin ((i : ℕ) + 1) → Fin 2 → ℝ) → ℝ,
          IsOnlineSignRule signRule ∧
          Integrable (fun ξ ↦ maxPrefixLinfNorm v (evalOnlineSign signRule ξ v)) Q ∧
          ∫ ξ, maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) ∂Q ≤
            3 * (3 + Real.logb 2 (13 / 6)) ∧
          ∫ ξ, maxPrefixLinfNorm v (evalOnlineSign signRule ξ v) ∂Q < 15 := by
  let v : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1 / 2, 1], ![-1 / 2, 1 / 2]]
  have hv₀ : ‖WithLp.toLp 1 (v 0)‖ = 1 := by simp [PiLp.norm_eq_of_L1, Fin.sum_univ_two, v]
  have hv₁ : ‖WithLp.toLp 1 (v 1)‖ = 3 / 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [v, Real.norm_eq_abs]
  have hv₂ : ‖WithLp.toLp 1 (v 2)‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [v, Real.norm_eq_abs]
  have hmax : maxL1Norm v = 3 / 2 := by
    refine le_antisymm ?_ (hv₁ ▸ norm_toLp_le_maxL1Norm v 1)
    rw [maxL1Norm_def, ← Real.coe_toNNReal (3 / 2) (by norm_num), NNReal.coe_le_coe,
      Finset.sup_le_iff]
    intro i _; rw [Real.le_toNNReal_iff_coe_le (by norm_num), coe_nnNorm]; fin_cases i
    · change ‖WithLp.toLp 1 (v 0)‖ ≤ 3 / 2; linarith [hv₀]
    · change ‖WithLp.toLp 1 (v 1)‖ ≤ 3 / 2; linarith [hv₁]
    · change ‖WithLp.toLp 1 (v 2)‖ ≤ 3 / 2; linarith [hv₂]
  have hsum : (∑ i : Fin 3, ‖WithLp.toLp 1 (v i)‖) = 7 / 2 := by
    rw [Fin.sum_univ_three, hv₀, hv₁, hv₂]; norm_num
  have hnz : ∀ i : Fin 3, v i ≠ 0 := fun i h ↦ by
    fin_cases i <;> (have h0 := congrFun h 0; norm_num [v] at h0)
  have hnoncol : ∀ (i j : Fin 3), i ≠ j → ∀ c : ℝ, v i ≠ c • v j := fun i j hij c h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (norm_num [v, Pi.smul_apply] at h0 h1; first | done | linarith)
  obtain ⟨Ξ, mΞ, Q, hQ, signRule, hrule, hint, hexp⟩ := exists_online_vector_balancing v
  rw [hmax, hsum, show 2 * (3 / 2 : ℝ) = 3 by norm_num,
    show 1 + (7 / 2 : ℝ) / 3 = 13 / 6 by norm_num] at hexp
  have hlog_lt : Real.logb 2 (13 / 6) < 2 :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨v, hnz, hnoncol, hmax, Ξ, mΞ, Q, hQ, signRule, hrule, hint, hexp,
    hexp.trans_lt (by linarith)⟩
end Papers.arxiv_2506_20932
