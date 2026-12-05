module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.StarModels
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coupon Collector Concentration and Star-Centre Visit Times

Formalization of the coupon-collector lemma and star-centre visit-time concentration in Section 5.2
of Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning
Tree Models* (`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `uncollectedCount`, `measurable_uncollectedCount`, `coupon_uncollected_pos_prob_le`,
  `coupon_uncollected_pos_prob_floor_le`, `coupon_uncollected_mean_and_concentration`: uncollected
  coupon count $U(t)$, upper tail bound, expectation bounds, and McDiarmid concentration
  (`lem:coupon`).
- `visitTime_centres_concentration_explicit`, `visitTime_centres_concentration`: high-probability
  two-sided bounds on the time $T_{\mathcal{G}}(K)$ to visit all $k$ star centres
  (`clm:coveringleaves`).

## Source correspondence

- Section 5.2 (`arXiv:2508.03361v1`, `main.tex` L1624–1735): `lem:coupon`, `clm:coveringleaves`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal BigOperators Papers.arxiv_2508_03361

/-! ### Analytic helpers and coupon collector (`lem:coupon`) -/

private theorem log_one_sub_le_neg_sub_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun z ↦ (-z - z ^ 2 / 2) - Real.log (1 - z)
  have hderiv : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (z ^ 2 / (1 - z)) z := fun z hz ↦ by
    have hz1 : 1 - z ≠ 0 := by linarith [hz.2]
    have d1 : HasDerivAt (fun w : ℝ ↦ -w - w ^ 2 / 2) (-1 - z) z :=
      ((hasDerivAt_id z).neg.sub ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)
    have d2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) (-1 / (1 - z)) z :=
      (((hasDerivAt_id z).const_sub 1).log hz1).congr_deriv (by simp [neg_div])
    exact (d1.sub d2).congr_deriv (by field_simp; ring)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hderiv z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz ↦ div_nonneg (sq_nonneg z) (by linarith [(interior_subset hz).2]))
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  dsimp only [g] at hle; norm_num at hle; linarith

private theorem neg_log_one_sub_le_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + x ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ z + z ^ 2 + Real.log (1 - z)
  have hderiv : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (z * (1 - 2 * z) / (1 - z)) z := fun z hz ↦ by
    have hz1 : 1 - z ≠ 0 := by linarith [hz.2]
    have d1 : HasDerivAt (fun w : ℝ ↦ w + w ^ 2) (1 + 2 * z) z :=
      ((hasDerivAt_id z).add (hasDerivAt_pow 2 z)).congr_deriv (by ring)
    have d2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) (-1 / (1 - z)) z :=
      (((hasDerivAt_id z).const_sub 1).log hz1).congr_deriv (by simp [neg_div])
    exact (d1.add d2).congr_deriv (by field_simp; ring)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
    (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hderiv z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz ↦ div_nonneg
      (mul_nonneg (interior_subset hz).1
        (by linarith [(interior_subset hz).2]))
      (by linarith [(interior_subset hz).2]))
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  dsimp only [g] at hle; norm_num at hle; linarith

private theorem log_le_rpow_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  rw [le_div_iff₀ ha, mul_comm, ← Real.log_rpow hx]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)]

private theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos x) hx]; linarith [Real.add_one_le_exp x]

private theorem log_three_bounds : 1 < Real.log 3 ∧ Real.log 3 < 4 / 3 := by
  refine ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9]), ?_⟩
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

private theorem log_four_bounds : (5 / 4 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 3 / 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private theorem log_le_sqrt_sub_half {x : ℝ} (hx : 4 ≤ x) :
    Real.log x ≤ Real.sqrt x - 1 / 2 := by
  have hx0 : 0 < x := by linarith
  let u : ℝ := Real.sqrt x / 2
  have hx_eq : x = 4 * u ^ 2 := by dsimp only [u]; rw [div_pow, Real.sq_sqrt hx0.le]; ring
  have hlog_eq : Real.log x = Real.log 4 + 2 * Real.log u := by
    rw [hx_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
  linarith [log_four_bounds.2, Real.log_le_sub_one_of_pos (show 0 < u by positivity),
    show 2 * (u - 1) = Real.sqrt x - 2 by dsimp only [u]; ring]

/-- Number $U(t) = |[k] \setminus \{X_0, \dots, X_{t-1}\}|$ of elements of `Fin k` that do not
occur among the first `t` samples of `X : ℕ → Fin k` (`arXiv:2508.03361v1`, Lemma `lem:coupon`). -/
def uncollectedCount (k : ℕ) (X : ℕ → Fin k) (t : ℕ) : ℕ :=
  (Finset.univ \ (Finset.range t).image X).card

theorem uncollectedCount_def (k : ℕ) (X : ℕ → Fin k) (t : ℕ) :
    uncollectedCount k X t = (Finset.univ \ (Finset.range t).image X).card := by
  rw [uncollectedCount]

private theorem uncollectedCount_eq_finPrefix (k t : ℕ) (X : ℕ → Fin k) :
    uncollectedCount k X t =
      (Finset.univ \ Finset.univ.image (fun r : Fin t ↦ X r.1)).card := by
  rw [uncollectedCount_def]; congr 2; ext i
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs, hEq⟩ ↦ ⟨⟨s, hs⟩, hEq⟩, fun ⟨r, hEq⟩ ↦ ⟨r.1, r.2, hEq⟩⟩

/-- Measurability of `uncollectedCount k · t` on `ℕ → Fin k`. -/
theorem measurable_uncollectedCount (k t : ℕ) :
    Measurable (fun X : ℕ → Fin k ↦ uncollectedCount k X t) := by
  rw [show (fun X : ℕ → Fin k ↦ uncollectedCount k X t) =
      (fun y : Fin t → Fin k ↦ (Finset.univ \ Finset.univ.image y).card) ∘
        (fun X (r : Fin t) ↦ X r.1) from funext (uncollectedCount_eq_finPrefix k t)]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun r : Fin t ↦ measurable_pi_apply r.1)

private theorem map_finPrefix_unifSeqMeasure {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (unifSeqMeasure k).map (fun (X : ℕ → Fin k) (r : Fin t) ↦ X r.1) =
      Measure.pi (fun _ : Fin t ↦ uniformOnFinset (Finset.univ : Finset (Fin k))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  rw [unifSeqMeasure_def, unifBoxMeasure_def, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))
    (f := Fin.val) Fin.val_injective

private theorem measureReal_notMem_image_range {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    (unifSeqMeasure k).real {X : ℕ → Fin k | i ∉ (Finset.range t).image X} =
      (1 - 1 / (k : ℝ)) ^ t := by
  let μ₀ : Measure (Fin k) := uniformOnFinset Finset.univ
  have : Nonempty (Fin k) := ⟨i⟩
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk
  let proj : (ℕ → Fin k) → (Fin t → Fin k) := fun X r ↦ X r.1
  have hpm : Measurable proj := Measurable.of_eval fun r ↦ measurable_pi_apply r.1
  have hpre : {X : ℕ → Fin k | i ∉ (Finset.range t).image X} =
      proj ⁻¹' Set.univ.pi (fun _ : Fin t ↦ ({i}ᶜ : Set (Fin k))) := by
    ext X; simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_range, not_exists, not_and,
      Set.mem_preimage, Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_singleton_iff, proj]
    exact ⟨fun h r hEq ↦ h r.1 r.2 hEq, fun h s hs hEq ↦ h ⟨s, hs⟩ hEq⟩
  have hμ₀_compl : μ₀.real ({i}ᶜ : Set (Fin k)) = 1 - 1 / (k : ℝ) := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton i), Measure.real,
      uniformOnFinset_singleton (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  rw [hpre, Measure.real, ← Measure.map_apply hpm MeasurableSet.of_discrete,
    map_finPrefix_unifSeqMeasure hk t, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1

private theorem measureReal_uncollectedCount_pos_le {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (unifSeqMeasure k).real {X : ℕ → Fin k | 0 < uncollectedCount k X t} ≤
      (k : ℝ) * (1 - 1 / (k : ℝ)) ^ t := by
  have hev : {X : ℕ → Fin k | 0 < uncollectedCount k X t} =
      ⋃ i ∈ (Finset.univ : Finset (Fin k)), {X : ℕ → Fin k | i ∉ (Finset.range t).image X} := by
    ext X; simp only [Set.mem_ofPred_eq, uncollectedCount_def, Finset.card_pos, Finset.Nonempty,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
  rw [hev]; refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun i _ ↦ measureReal_notMem_image_range hk t i]
  simp [Finset.sum_const, nsmul_eq_mul]

private theorem one_sub_inv_pow_ceil_le {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (1 - 1 / (k : ℝ)) ^ ⌈x * (k : ℝ) * Real.log k⌉₊ ≤ (k : ℝ) ^ (-x) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
  let t : ℕ := ⌈x * (k : ℝ) * Real.log k⌉₊
  calc (1 - 1 / (k : ℝ)) ^ t
      ≤ (Real.exp (-(1 / (k : ℝ)))) ^ t :=
        pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]) t
    _ = Real.exp (-(t : ℝ) / (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (Real.log k * (-x)) := Real.exp_le_exp.mpr <| by
        have hdiv : x * Real.log k ≤ (t : ℝ) / (k : ℝ) :=
          (le_div_iff₀ hk_pos).mpr (by linarith [Nat.le_ceil (x * (k : ℝ) * Real.log k)])
        linarith [show -(t : ℝ) / (k : ℝ) = -((t : ℝ) / (k : ℝ)) by ring]
    _ = (k : ℝ) ^ (-x) := (Real.rpow_def_of_pos hk_pos (-x)).symm

/-- **Lemma `lem:coupon`, Item 1 (ceiling formulation)** (`arXiv:2508.03361v1`, Section 5.2): for
$k \ge 2$ and $a \ge 2$, the probability that at least one coupon in `Fin k` remains uncollected
after $\lceil a k \ln k \rceil$ uniform draws is at most $k^{-a/2}$. -/
theorem coupon_uncollected_pos_prob_le {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 2 ≤ a) :
    (unifSeqMeasure k).real
      {X : ℕ → Fin k | 0 < uncollectedCount k X ⌈a * (k : ℝ) * Real.log k⌉₊} ≤
      (k : ℝ) ^ (-a / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (measureReal_uncollectedCount_pos_le (by omega) _).trans ?_
  calc (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ⌈a * (k : ℝ) * Real.log k⌉₊
      ≤ (k : ℝ) * (k : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_left (one_sub_inv_pow_ceil_le hk a) hk_pos.le
    _ = (k : ℝ) ^ (1 - a) := by
        rw [show (1 - a : ℝ) = 1 + (-a) by ring, Real.rpow_add hk_pos, Real.rpow_one]
    _ ≤ (k : ℝ) ^ (-a / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (by linarith)

/-- **Lemma `lem:coupon`, Item 1 (floor formulation)**: for $k \ge 4$ and $a \ge 2$, the
probability that at least one coupon in `Fin k` remains uncollected after
$\lfloor a k \ln k \rfloor$ uniform draws is at most $k^{-a/2}$. -/
theorem coupon_uncollected_pos_prob_floor_le {k : ℕ} (hk : 4 ≤ k) {a : ℝ} (ha : 2 ≤ a) :
    (unifSeqMeasure k).real
      {X : ℕ → Fin k | 0 < uncollectedCount k X ⌊a * (k : ℝ) * Real.log k⌋₊} ≤
      (k : ℝ) ^ (-a / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : (5 / 4 : ℝ) ≤ Real.log k :=
    log_four_bounds.1.trans (Real.log_le_log (by norm_num) hk4)
  let t : ℕ := ⌊a * (k : ℝ) * Real.log k⌋₊
  refine (measureReal_uncollectedCount_pos_le (by omega) t).trans ?_
  have hx1 : 1 / (k : ℝ) < 1 := by rw [div_lt_one hk_pos]; linarith
  have h1mr_pos : 0 < 1 - 1 / (k : ℝ) := by linarith
  have hlog1m : Real.log (1 - 1 / (k : ℝ)) ≤ -1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2) := by
    linarith [log_one_sub_le_neg_sub_half_sq (show 0 ≤ 1 / (k : ℝ) by positivity) hx1,
      show -1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2) = -(1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 by ring]
  have ht_gt : a * (k : ℝ) * Real.log k - 1 ≤ (t : ℝ) :=
    (Nat.sub_one_lt_floor (a * (k : ℝ) * Real.log k)).le
  have hpow : (1 - 1 / (k : ℝ)) ^ t ≤ (k : ℝ) ^ (-a) := by
    rw [← Real.exp_log h1mr_pos, ← Real.exp_nat_mul, Real.rpow_def_of_pos hk_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul1 := mul_le_mul_of_nonneg_left hlog1m (Nat.cast_nonneg t)
    have hneg_fac : -1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2) =
        -((2 * (k : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) := by field_simp; ring
    have hmul2 := mul_le_mul_of_nonneg_right ht_gt
      (show 0 ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) ^ 2) by positivity)
    have hrem : a * Real.log k ≤
        (a * (k : ℝ) * Real.log k - 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_right ha hk_pos.le]
    rw [hneg_fac, mul_neg] at hmul1; linarith
  calc (k : ℝ) * (1 - 1 / (k : ℝ)) ^ t
      ≤ (k : ℝ) * (k : ℝ) ^ (-a) := mul_le_mul_of_nonneg_left hpow hk_pos.le
    _ = (k : ℝ) ^ (1 - a) := by
        rw [show (1 - a : ℝ) = 1 + (-a) by ring, Real.rpow_add hk_pos, Real.rpow_one]
    _ ≤ (k : ℝ) ^ (-a / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private theorem hasBoundedDifferences_uncollectedFin (k ϑ : ℕ) :
    HasBoundedDifferences
      (fun y : Fin ϑ → Fin k ↦ ((Finset.univ \ Finset.univ.image y).card : ℝ))
      (fun _ : Fin ϑ ↦ (1 : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro i y y' hyy'
  let A : Finset (Fin k) := (Finset.univ.erase i).image y
  have hA_eq : (Finset.univ.erase i).image y' = A :=
    Finset.image_congr fun j hj ↦ (hyy' j (Finset.ne_of_mem_erase hj)).symm
  have himg_y : Finset.univ.image y = insert (y i) A := by
    rw [← Finset.insert_erase (Finset.mem_univ i), Finset.image_insert]
  have himg_y' : Finset.univ.image y' = insert (y' i) A := by
    rw [← Finset.insert_erase (Finset.mem_univ i), Finset.image_insert, hA_eq]
  let C : Finset (Fin k) := Finset.univ \ A
  have hsdiff : ∀ z : Fin k, Finset.univ \ insert z A = C.erase z := fun z ↦ by
    ext w; simp [C, not_or]
  have hcard_erase : ∀ z : Fin k, C.card - 1 ≤ (C.erase z).card ∧ (C.erase z).card ≤ C.card :=
    fun z ↦ by by_cases hz : z ∈ C <;> simp [hz]
  rw [himg_y, himg_y', hsdiff (y i), hsdiff (y' i)]
  have hy_bd := hcard_erase (y i); have hy'_bd := hcard_erase (y' i)
  have hr1 : ((C.erase (y i)).card : ℝ) ≤ ((C.erase (y' i)).card : ℝ) + 1 := by
    exact_mod_cast (show (C.erase (y i)).card ≤ (C.erase (y' i)).card + 1 by omega)
  have hr2 : ((C.erase (y' i)).card : ℝ) ≤ ((C.erase (y i)).card : ℝ) + 1 := by
    exact_mod_cast (show (C.erase (y' i)).card ≤ (C.erase (y i)).card + 1 by omega)
  rw [abs_le]; constructor <;> linarith

private theorem coupon_mean_bounds {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb0 : 0 < b) (hb2 : b < 1 / 2)
    (hbk : 1 ≤ b * (k : ℝ) * Real.log k) :
    let ϑ := ⌈b * (k : ℝ) * Real.log k⌉₊
    (k : ℝ) ^ (1 - b) / 2 ≤ (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ ∧
      (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ ≤ (k : ℝ) ^ (1 - b) := by
  intro ϑ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_not : k ≠ 2 := fun hk2_eq ↦ by
    subst hk2_eq; push_cast at hbk; nlinarith [Real.log_two_lt_d9]
  have h1mr_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (show 1 < k by omega)
  have hupper : (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ ≤ (k : ℝ) ^ (1 - b) :=
    (mul_le_mul_of_nonneg_left (one_sub_inv_pow_ceil_le hk b) hk_pos.le).trans_eq <| by
      rw [show (1 - b : ℝ) = 1 + (-b) by ring, Real.rpow_add hk_pos, Real.rpow_one]
  refine ⟨?_, hupper⟩
  by_cases hk3_eq : k = 3
  · subst hk3_eq
    have hϑ_le2 : ϑ ≤ 2 := Nat.ceil_le.mpr (by push_cast; nlinarith [log_three_bounds.2])
    have hϑ_ge1 : 1 ≤ ϑ := Nat.ceil_pos.mpr (by linarith)
    interval_cases ϑ
    · have h3b : (3 : ℝ) ^ (1 - b) ≤ 3 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 3)
      push_cast; linarith
    · have hb_log : 1 / 3 ≤ b * Real.log 3 := by push_cast at hbk; linarith
      have h3b_ge : (4 / 3 : ℝ) ≤ (3 : ℝ) ^ b := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        exact (show (4 / 3 : ℝ) ≤ Real.exp (1 / 3) by
          linarith [Real.add_one_le_exp (1 / 3 : ℝ)]).trans (Real.exp_le_exp.mpr (by linarith))
      have hprod : (3 : ℝ) ^ (1 - b) * (3 : ℝ) ^ b = 3 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      push_cast; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 - b)]
  · have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hlog_k_ub : Real.log k ≤ (k : ℝ) / 4 + 1 / 2 := by
      have hdiv : Real.log k = Real.log 4 + Real.log ((k : ℝ) / 4) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      linarith [log_four_bounds.2,
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 4 by positivity)]
    have hneg_log : -Real.log (1 - 1 / (k : ℝ)) ≤ 1 / ((k : ℝ) - 1) := by
      rw [show -Real.log (1 - 1 / (k : ℝ)) = Real.log ((k : ℝ) / ((k : ℝ) - 1)) by
        rw [← Real.log_inv]; congr 1; field_simp]
      exact (Real.log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)).trans_eq (by field_simp; ring)
    have hϑ_lt : (ϑ : ℝ) ≤ b * (k : ℝ) * Real.log k + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hexp_diff : (ϑ : ℝ) * (-Real.log (1 - 1 / (k : ℝ))) - b * Real.log k ≤ Real.log 2 := by
      have h1 := mul_le_mul hϑ_lt hneg_log (neg_nonneg.mpr (Real.log_nonpos h1mr_pos.le
        (by linarith [show 0 < 1 / (k : ℝ) by positivity]))) (by linarith)
      have h2 : (b * (k : ℝ) * Real.log k + 1) * (1 / ((k : ℝ) - 1)) - b * Real.log k =
          (b * Real.log k + 1) / ((k : ℝ) - 1) := by field_simp [ne_of_gt hkm1_pos]; ring
      have h3 : (b * Real.log k + 1) / ((k : ℝ) - 1) ≤ 5 / 8 := by
        rw [div_le_iff₀ hkm1_pos]
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) by linarith)]
      linarith [Real.log_two_gt_d9]
    have hpow_ge : (k : ℝ) ^ (-b) / 2 ≤ (1 - 1 / (k : ℝ)) ^ ϑ := by
      rw [Real.rpow_def_of_pos hk_pos (-b), ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_sub, ← Real.exp_log h1mr_pos, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (k : ℝ) ^ (1 - b) / 2
        = (k : ℝ) * ((k : ℝ) ^ (-b) / 2) := by
          rw [show (1 - b : ℝ) = 1 + (-b) by ring, Real.rpow_add hk_pos, Real.rpow_one]; ring
      _ ≤ (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ := mul_le_mul_of_nonneg_left hpow_ge hk_pos.le

private theorem coupon_concentration_corner_three {b ε : ℝ} (hε0 : 0 < ε)
    (hϑ : ⌈b * 3 * Real.log 3⌉₊ = 2) :
    (unifSeqMeasure 3).real
        {X : ℕ → Fin 3 | ε * (3 * (1 - 1 / 3) ^ 2) < |(uncollectedCount 3 X 2 : ℝ) -
          3 * (1 - 1 / 3) ^ 2|} ≤
      2 * Real.exp (-ε ^ 2 * (3 : ℝ) ^ (1 - 2 * b) / Real.log 3) := by
  have : IsProbabilityMeasure (unifSeqMeasure 3) :=
    isProbabilityMeasure_unifSeqMeasure (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hE_val : (3 : ℝ) * (1 - 1 / 3) ^ 2 = 4 / 3 := by norm_num
  by_cases hε_half : 1 / 2 ≤ ε
  · have hemp : {X : ℕ → Fin 3 |
        ε * (3 * (1 - 1 / 3) ^ 2) < |(uncollectedCount 3 X 2 : ℝ) - 3 * (1 - 1 / 3) ^ 2|} = ∅ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; rw [hE_val]
      let S : Finset (Fin 3) := (Finset.range 2).image X
      have hS_le : S.card ≤ 2 := Finset.card_image_le.trans (by simp)
      have hS_ge : 1 ≤ S.card :=
        Finset.card_pos.mpr ⟨X 0, Finset.mem_image.mpr ⟨0, by decide, rfl⟩⟩
      have hU_eq : uncollectedCount 3 X 2 = 3 - S.card := by
        rw [uncollectedCount_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin]
      have hr1 : (1 : ℝ) ≤ (uncollectedCount 3 X 2 : ℝ) := by exact_mod_cast (by omega)
      have hr2 : (uncollectedCount 3 X 2 : ℝ) ≤ 2 := by exact_mod_cast (by omega)
      rw [abs_le]; constructor <;> linarith
    rw [hemp, measureReal_empty]; positivity
  · push Not at hε_half
    have hb_gt : 1 < b * 3 * Real.log 3 := by
      by_contra hle; push Not at hle
      have hceil1 : ⌈b * 3 * Real.log 3⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have h3_1m2b : (3 : ℝ) ^ (1 - 2 * b) ≤ 9 / 5 := by
      rw [show (1 - 2 * b : ℝ) = 1 + (-2 * b) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      have hinv : (3 : ℝ) ^ (-2 * b) ≤ 3 / 5 := by
        rw [Real.rpow_def_of_pos (by norm_num), show Real.log 3 * (-2 * b) =
          -(2 * b * Real.log 3) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (2 * b * Real.log 3)]
      linarith
    have harg_le : ε ^ 2 * (3 : ℝ) ^ (1 - 2 * b) / Real.log 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ hlog3]
      linarith [log_three_bounds.1,
        mul_le_mul (show ε ^ 2 ≤ 1 / 4 by nlinarith) h3_1m2b (by positivity) (by norm_num)]
    have hexp_le2 : Real.exp (ε ^ 2 * (3 : ℝ) ^ (1 - 2 * b) / Real.log 3) ≤ 2 := by
      refine (Real.exp_le_exp.mpr harg_le).trans ?_
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2) * (1 / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (1 / 2))).trans_eq
          (by rw [← Real.exp_add]; simp)
      linarith
    refine measureReal_le_one.trans ?_
    rw [show -ε ^ 2 * (3 : ℝ) ^ (1 - 2 * b) / Real.log 3 =
      -(ε ^ 2 * (3 : ℝ) ^ (1 - 2 * b) / Real.log 3) by ring,
      Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact hexp_le2

/-- **Lemma `lem:coupon`, Item 2** (`arXiv:2508.03361v1`, Section 5.2): for $k \ge 2$,
$b \in (0, 1/2)$ with $b k \ln k \ge 1$, $\varepsilon > 0$ (generalizing $\varepsilon \in (0, 1)$
in the paper), and $\vartheta = \lceil b k \ln k \rceil$, the uncollected count $U(\vartheta)$ has
expectation $\mathbb{E}[U(\vartheta)] = k (1 - 1/k)^\vartheta \in [k^{1-b}/2, k^{1-b}]$ and
satisfies $\mathbb{P}[|U(\vartheta) - \mathbb{E}[U(\vartheta)]| >
\varepsilon \mathbb{E}[U(\vartheta)]] \le 2 \exp(-\varepsilon^2 k^{1 - 2b} / \ln k)$. -/
theorem coupon_uncollected_mean_and_concentration {k : ℕ} (hk : 2 ≤ k)
    {b : ℝ} (hb0 : 0 < b) (hb2 : b < 1 / 2) (hbk : 1 ≤ b * (k : ℝ) * Real.log k)
    {ε : ℝ} (hε0 : 0 < ε) :
    let ϑ := ⌈b * (k : ℝ) * Real.log k⌉₊
    let E := (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ
    (∫ X : ℕ → Fin k, (uncollectedCount k X ϑ : ℝ) ∂(unifSeqMeasure k) = E) ∧
      ((k : ℝ) ^ (1 - b) / 2 ≤ E ∧ E ≤ (k : ℝ) ^ (1 - b)) ∧
      ((unifSeqMeasure k).real
          {X : ℕ → Fin k | ε * E < |(uncollectedCount k X ϑ : ℝ) - E|} ≤
        2 * Real.exp (-ε ^ 2 * (k : ℝ) ^ (1 - 2 * b) / Real.log k)) := by
  intro ϑ E
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩; let μ₀ : Measure (Fin k) := uniformOnFinset Finset.univ
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk0
  have hmean : ∫ X : ℕ → Fin k, (uncollectedCount k X ϑ : ℝ) ∂(unifSeqMeasure k) = E := by
    let ind : Fin k → (ℕ → Fin k) → ℝ := fun i ↦
      {X' : ℕ → Fin k | i ∉ (Finset.range ϑ).image X'}.indicator (1 : (ℕ → Fin k) → ℝ)
    have hpoint : ∀ X : ℕ → Fin k, (uncollectedCount k X ϑ : ℝ) =
        ∑ i ∈ (Finset.univ : Finset (Fin k)), ind i X := fun X ↦ by
      rw [uncollectedCount_def, show ((Finset.univ \ (Finset.range ϑ).image X).card : ℝ) =
        ∑ i ∈ (Finset.univ : Finset (Fin k)),
          if i ∉ (Finset.range ϑ).image X then (1 : ℝ) else 0 by
            rw [Finset.sum_boole]; congr 2; ext i; simp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ind]; by_cases hi : i ∈ (Finset.range ϑ).image X
      · rw [Set.indicator_of_notMem (show X ∉ {X' | i ∉ (Finset.range ϑ).image X'} from
          fun h ↦ h hi)]; simp [hi]
      · rw [Set.indicator_of_mem (show X ∈ {X' | i ∉ (Finset.range ϑ).image X'} from hi),
          Pi.one_apply]; simp [hi]
    have hmeas_ev : ∀ i : Fin k, MeasurableSet {X' : ℕ → Fin k | i ∉ (Finset.range ϑ).image X'} :=
      fun i ↦ by
        have heq : {X' : ℕ → Fin k | i ∉ (Finset.range ϑ).image X'} =
            ⋂ s ∈ Finset.range ϑ, (fun X' : ℕ → Fin k ↦ X' s) ⁻¹' ({i}ᶜ : Set (Fin k)) := by
          ext X'; simp [eq_comm]
        rw [heq]; exact Finset.measurableSet_biInter _ fun s _ ↦ (measurable_pi_apply s) trivial
    have hint_ind : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        Integrable (ind i) (unifSeqMeasure k) := fun i _ ↦
      (integrable_const (1 : ℝ)).indicator (hmeas_ev i)
    simp_rw [hpoint]; rw [integral_finsetSum Finset.univ hint_ind,
      Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (hmeas_ev i),
      Finset.sum_congr rfl fun i _ ↦ measureReal_notMem_image_range hk0 ϑ i]
    simp [E, Finset.sum_const, nsmul_eq_mul]
  have hbds := coupon_mean_bounds hk hb0 hb2 hbk
  refine ⟨hmean, hbds, ?_⟩
  have hk2_not : k ≠ 2 := fun hk2_eq ↦ by
    subst hk2_eq; push_cast at hbk; nlinarith [Real.log_two_lt_d9]
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hϑ_pos : 1 ≤ ϑ := Nat.ceil_pos.mpr (by linarith)
  have hϑ_rpos : (0 : ℝ) < (ϑ : ℝ) := by exact_mod_cast hϑ_pos
  have hE_nonneg : 0 ≤ E := by linarith [hbds.1, Real.rpow_pos_of_pos hk_pos (1 - b)]
  by_cases hcorner : k = 3 ∧ ϑ = 2
  · rcases hcorner with ⟨hk3_eq, hϑ2⟩
    have hϑ2' : ⌈b * 3 * Real.log 3⌉₊ = 2 := by simpa [ϑ, hk3_eq] using hϑ2
    subst hk3_eq
    simpa [E, ϑ, hϑ2'] using coupon_concentration_corner_three hε0 hϑ2'
  let proj : (ℕ → Fin k) → (Fin ϑ → Fin k) := fun X r ↦ X r.1
  have hpm : Measurable proj := Measurable.of_eval fun r ↦ measurable_pi_apply r.1
  let f : (Fin ϑ → Fin k) → ℝ := fun y ↦ ((Finset.univ \ Finset.univ.image y).card : ℝ)
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_comp : ∀ X : ℕ → Fin k, f (proj X) = (uncollectedCount k X ϑ : ℝ) := fun X ↦ by
    simp [f, proj, uncollectedCount_eq_finPrefix]
  have hint_pi : ∫ y, f y ∂Measure.pi (fun _ : Fin ϑ ↦ μ₀) = E := by
    rw [← map_finPrefix_unifSeqMeasure hk0 ϑ,
      integral_map hpm.aemeasurable hf_meas.aestronglyMeasurable]
    simp_rw [hf_comp]; exact hmean
  have hmcd := (hasBoundedDifferences_uncollectedFin k ϑ).measureReal_abs_sub_integral_ge_le
    (fun _ : Fin ϑ ↦ μ₀) hf_meas (ε := ε * E) (by positivity)
  have hpull : (unifSeqMeasure k).real
      {X : ℕ → Fin k | ε * E < |(uncollectedCount k X ϑ : ℝ) - E|} ≤
      (Measure.pi (fun _ : Fin ϑ ↦ μ₀)).real
        {y : Fin ϑ → Fin k | ε * E ≤ |f y - ∫ y', f y' ∂Measure.pi (fun _ : Fin ϑ ↦ μ₀)|} := by
    refine (measureReal_mono (s₂ := proj ⁻¹' {y | ε * E ≤ |f y - E|})
      (fun X hX ↦ ?_) (measure_ne_top (unifSeqMeasure k) _)).trans_eq ?_
    · change ε * E ≤ |f (proj X) - E|; rw [hf_comp X]; exact hX.le
    · rw [Measure.real, ← Measure.map_apply hpm MeasurableSet.of_discrete,
        map_finPrefix_unifSeqMeasure hk0 ϑ, ← Measure.real, hint_pi]
  refine (hpull.trans hmcd).trans ?_
  rw [show (∑ _ : Fin ϑ, (1 : ℝ) ^ 2) = (ϑ : ℝ) by simp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  suffices hexp_cmp : (k : ℝ) ^ (1 - 2 * b) / Real.log k ≤ 2 * E ^ 2 / (ϑ : ℝ) by
    have hmul := mul_le_mul_of_nonneg_left hexp_cmp (sq_nonneg ε)
    rw [show -ε ^ 2 * (k : ℝ) ^ (1 - 2 * b) / Real.log k =
        -(ε ^ 2 * ((k : ℝ) ^ (1 - 2 * b) / Real.log k)) by ring,
      show -2 * (ε * E) ^ 2 / (ϑ : ℝ) = -(ε ^ 2 * (2 * E ^ 2 / (ϑ : ℝ))) by ring]
    exact neg_le_neg hmul
  by_cases h2ϑ : 2 * (ϑ : ℝ) ≤ (k : ℝ) * Real.log k
  · have hE_sq : (k : ℝ) ^ (2 - 2 * b) / 4 ≤ E ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hbds.1 2
      have hrpow_sq : ((k : ℝ) ^ (1 - b)) ^ 2 = (k : ℝ) ^ (2 - 2 * b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; congr 1; push_cast; ring
      linarith [show ((k : ℝ) ^ (1 - b) / 2) ^ 2 = ((k : ℝ) ^ (1 - b)) ^ 2 / 4 by ring]
    calc (k : ℝ) ^ (1 - 2 * b) / Real.log k
        = (k : ℝ) ^ (2 - 2 * b) / ((k : ℝ) * Real.log k) := by
          rw [show (2 - 2 * b : ℝ) = 1 + (1 - 2 * b) by ring, Real.rpow_add hk_pos, Real.rpow_one]
          field_simp
      _ ≤ (k : ℝ) ^ (2 - 2 * b) / (2 * (ϑ : ℝ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hk_pos.le _) (by positivity) h2ϑ
      _ ≤ 2 * E ^ 2 / (ϑ : ℝ) := by
          rw [show (k : ℝ) ^ (2 - 2 * b) / (2 * (ϑ : ℝ)) =
            2 * ((k : ℝ) ^ (2 - 2 * b) / 4) / (ϑ : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hϑ_rpos.le
  · push Not at h2ϑ
    have hk4 : 4 ≤ k := by
      by_contra hlt4; have hk3_eq : k = 3 := by omega
      have hϑ_le2 : ϑ ≤ 2 := by
        dsimp only [ϑ]; rw [hk3_eq]
        exact Nat.ceil_le.mpr (by push_cast; nlinarith [log_three_bounds.2])
      have hϑ_ne1 : ϑ ≠ 1 := fun h1 ↦ by
        rw [hk3_eq, h1] at h2ϑ; push_cast at h2ϑ; linarith [log_three_bounds.1]
      exact hcorner ⟨hk3_eq, by omega⟩
    have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hlogk_ge : (5 / 4 : ℝ) ≤ Real.log k :=
      log_four_bounds.1.trans (Real.log_le_log (by norm_num) hk4_real)
    have hϑ_lt : (ϑ : ℝ) < b * (k : ℝ) * Real.log k + 1 := Nat.ceil_lt_add_one (by linarith)
    have hϑ_gt : (ϑ : ℝ) - 1 < b * (k : ℝ) * Real.log k := by
      have h := Nat.lt_ceil.mp (show ϑ - 1 < ϑ by omega)
      rwa [Nat.cast_sub hϑ_pos, Nat.cast_one] at h
    have h2ϑ_sqrt : 2 * (ϑ : ℝ) ≤ (k : ℝ) * Real.sqrt k := by
      have h1 : 2 * b * ((k : ℝ) * Real.log k) ≤ (k : ℝ) * Real.log k :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have h2 : (k : ℝ) * Real.log k ≤ (k : ℝ) * (Real.sqrt k - 1 / 2) :=
        mul_le_mul_of_nonneg_left (log_le_sqrt_sub_half hk4_real) hk_pos.le
      linarith
    have h1mr_pos : 0 < 1 - 1 / (k : ℝ) := by rw [sub_pos, div_lt_one hk_pos]; linarith
    have hneg_log : -Real.log (1 - 1 / (k : ℝ)) ≤ 1 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
      simpa [one_div] using neg_log_one_sub_le_add_sq (show 0 ≤ 1 / (k : ℝ) by positivity)
        (by rw [div_le_div_iff₀ hk_pos zero_lt_two]; linarith)
    have hexp_bound : 2 * (ϑ : ℝ) * (-Real.log (1 - 1 / (k : ℝ))) - 2 * b * Real.log k ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hneg_log (show 0 ≤ 2 * (ϑ : ℝ) by positivity)
      have h2 : (2 * (ϑ : ℝ) - 2) / (k : ℝ) < 2 * b * Real.log k := by
        rw [div_lt_iff₀ hk_pos]; linarith
      have h3 : 2 * (ϑ : ℝ) * (1 / (k : ℝ) + 1 / (k : ℝ) ^ 2) -
          (2 * (ϑ : ℝ) - 2) / (k : ℝ) = 2 * (ϑ : ℝ) / (k : ℝ) ^ 2 + 2 / (k : ℝ) := by
        field_simp; ring
      have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
      have ha : 2 * (ϑ : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        have hsq : Real.sqrt k * ((k : ℝ) * Real.sqrt k) = (k : ℝ) ^ 2 := by
          calc Real.sqrt k * ((k : ℝ) * Real.sqrt k)
              = (k : ℝ) * (Real.sqrt k * Real.sqrt k) := by ring
            _ = (k : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hk_pos.le, sq]
        nlinarith [mul_le_mul_of_nonneg_left hsqrt_ge2 (show 0 ≤ 2 * (ϑ : ℝ) by positivity),
          mul_le_mul_of_nonneg_left h2ϑ_sqrt (Real.sqrt_nonneg k)]
      have hb' : 2 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hk_pos zero_lt_two]; linarith
      linarith
    have hprod_ge : (7 / 20 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ (2 * ϑ) * (k : ℝ) ^ (2 * b) := by
      have hexp1 : (7 / 20 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      refine hexp1.trans ?_
      rw [← Real.exp_log h1mr_pos, ← Real.exp_nat_mul, Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have hkey : (ϑ : ℝ) / (2 * (k : ℝ) * Real.log k) ≤
        (1 - 1 / (k : ℝ)) ^ (2 * ϑ) * (k : ℝ) ^ (2 * b) :=
      (show (ϑ : ℝ) / (2 * (k : ℝ) * Real.log k) ≤ 7 / 20 by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith).trans hprod_ge
    rw [div_le_div_iff₀ hlogk_pos hϑ_rpos]
    have hmul_k := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hkey)
      (Real.rpow_nonneg hk_pos.le (1 - 2 * b))
    have hrp : (k : ℝ) ^ (2 * b) * (k : ℝ) ^ (1 - 2 * b) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, show 2 * b + (1 - 2 * b) = (1 : ℝ) by ring, Real.rpow_one]
    have hpw : (1 - 1 / (k : ℝ)) ^ (2 * ϑ) = ((1 - 1 / (k : ℝ)) ^ ϑ) ^ 2 := by rw [pow_mul']
    have hident :
        ((1 - 1 / (k : ℝ)) ^ (2 * ϑ) * (k : ℝ) ^ (2 * b)) * (2 * (k : ℝ) * Real.log k) *
          (k : ℝ) ^ (1 - 2 * b) = 2 * E ^ 2 * Real.log k := by
      dsimp only [E]
      calc ((1 - 1 / (k : ℝ)) ^ (2 * ϑ) * (k : ℝ) ^ (2 * b)) * (2 * (k : ℝ) * Real.log k) *
            (k : ℝ) ^ (1 - 2 * b)
          = 2 * (k : ℝ) * Real.log k * (1 - 1 / (k : ℝ)) ^ (2 * ϑ) *
              ((k : ℝ) ^ (2 * b) * (k : ℝ) ^ (1 - 2 * b)) := by ring
        _ = 2 * ((k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ) ^ 2 * Real.log k := by rw [hrp, hpw]; ring
    linarith

/-! ### Concentration of centre visit time (`clm:coveringleaves`) -/

/-- Lower bound $\sqrt{k} \le \mathbb{E}[\tau_1]$ for $k \ge 10^{10}$. -/
theorem sqrt_k_le_integral_birthdayGap {k : ℕ} (hk : 10 ^ 10 ≤ k) :
    Real.sqrt k ≤ ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k) := by
  have hk0 : 0 < k := by omega
  have hb := (integral_birthdayGap_bounds hk0).1
  have hpi : (11 / 10 : ℝ) * Real.sqrt k ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [Real.pi_gt_three]
  have hsq_ge : (10 ^ 5 : ℝ) ≤ Real.sqrt k := by
    refine Real.le_sqrt_of_sq_le ?_
    have hk_real : ((10 ^ 10 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at hk_real; linarith
  linarith

private theorem collisionTime_le_congr' {α : Type*} [Fintype α] {X₁ X₂ : ℕ → α} (i t : ℕ)
    (h : ∀ s < t, X₁ s = X₂ s) :
    collisionTime X₁ i ≤ t ↔ collisionTime X₂ i ≤ t := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have hstep : ∀ (Y Z : ℕ → α), (∀ s < t, Y s = Z s) →
        (∀ r ≤ t, collisionTime Y i ≤ r ↔ collisionTime Z i ≤ r) →
        collisionTime Y (i + 1) ≤ t → collisionTime Z (i + 1) ≤ t := by
      intro Y Z hYZ hih hle
      have hrepY := (collisionTime_succ_le_iff Y i t).mp hle
      have ha_le : collisionTime Y i ≤ t := by
        rcases (hasRepeatIn_iff Y (collisionTime Y i) t).mp hrepY with ⟨p, q, _, _, _, _⟩; omega
      have hZY := (hih (collisionTime Y i) ha_le).mp le_rfl
      have hYZ_i := (hih (collisionTime Z i) (hZY.trans ha_le)).mpr le_rfl
      rw [collisionTime_succ_le_iff, ← le_antisymm hYZ_i hZY]
      exact (hasRepeatIn_congr hYZ).mp hrepY
    have hih : ∀ r ≤ t, collisionTime X₁ i ≤ r ↔ collisionTime X₂ i ≤ r := fun r hr ↦
      ih r (fun s hs ↦ h s (lt_of_lt_of_le hs hr))
    exact ⟨hstep X₁ X₂ h hih,
      hstep X₂ X₁ (fun s hs ↦ (h s hs).symm) (fun r hr ↦ (hih r hr).symm)⟩

private theorem exploresIn_congr_prefix {V : Type*} {G₁ G₂ : TemporalGraph V}
    {R : Set V} {v : V} {T : ℕ} (hG : ∀ s < T, G₁ s = G₂ s) :
    ExploresIn G₁ R v T → ExploresIn G₂ R v T := by
  rintro ⟨u, w, hw⟩
  exact ⟨u, ⟨w.length, w.verts, w.times, w.start_eq, w.end_eq, w.times_lt, w.times_strictMono,
    fun i ↦ by rw [← hG (w.times i) (w.times_lt i)]; exact w.adj i⟩, hw⟩

private theorem measurableSet_visitTime_le {n : ℕ} (R : Set (Fin n)) (T : ℕ) :
    MeasurableSet {G : TemporalGraph (Fin n) | visitTime G R ≤ (T : ℕ∞)} := by
  let proj : TemporalGraph (Fin n) → (Fin T → SimpleGraph (Fin n)) := fun G i ↦ G i.1
  have hpm : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hpre : {G : TemporalGraph (Fin n) | visitTime G R ≤ (T : ℕ∞)} =
      proj ⁻¹' {H : Fin T → SimpleGraph (Fin n) |
        visitTime (fun s ↦ if hs : s < T then H ⟨s, hs⟩ else ⊥) R ≤ (T : ℕ∞)} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_preimage, visitTime_le_natCast_iff]
    refine forall_congr' fun v ↦ ?_
    have hEq : ∀ s < T, G s = (if hs : s < T then proj G ⟨s, hs⟩ else ⊥) := fun s hs ↦ by
      simp [proj, hs]
    exact ⟨exploresIn_congr_prefix hEq, exploresIn_congr_prefix fun s hs ↦ (hEq s hs).symm⟩
  rw [hpre]; exact hpm MeasurableSet.of_discrete

private theorem toENNReal_le_ofReal_iff {x : ℝ} (hx : 0 ≤ x) (e : ℕ∞) :
    ENat.toENNReal e ≤ ENNReal.ofReal x ↔ e ≤ (⌊x⌋₊ : ℕ∞) := by
  cases e with
  | top => simp [ENNReal.ofReal_ne_top]
  | coe m =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast m, ENNReal.ofReal_le_ofReal_iff hx,
      Nat.cast_le, Nat.le_floor_iff hx]

private theorem ofReal_le_toENNReal_iff_not_le_ceil {x : ℝ} (hx : 0 < x) (e : ℕ∞) :
    ENNReal.ofReal x ≤ ENat.toENNReal e ↔ ¬ (e ≤ ((⌈x⌉₊ - 1 : ℕ) : ℕ∞)) := by
  cases e with
  | top => simp
  | coe m =>
    have hpos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast m,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg m), Nat.cast_le, not_le, ← Nat.ceil_le]
    omega

/-- Measurability of the two-sided `visitTime` interval event. -/
theorem measurableSet_visitTime_interval {n : ℕ} (R : Set (Fin n)) (lo : ℝ)
    {hi : ℝ} (hhi : 0 ≤ hi) :
    MeasurableSet
      {G : TemporalGraph (Fin n) |
        ENNReal.ofReal lo ≤ ENat.toENNReal (visitTime G R) ∧
          ENat.toENNReal (visitTime G R) ≤ ENNReal.ofReal hi} := by
  by_cases hlo : 0 < lo
  · have heq :
        {G : TemporalGraph (Fin n) |
          ENNReal.ofReal lo ≤ ENat.toENNReal (visitTime G R) ∧
            ENat.toENNReal (visitTime G R) ≤ ENNReal.ofReal hi} =
        {G | visitTime G R ≤ ((⌈lo⌉₊ - 1 : ℕ) : ℕ∞)}ᶜ ∩
          {G | visitTime G R ≤ (⌊hi⌋₊ : ℕ∞)} := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      rw [ofReal_le_toENNReal_iff_not_le_ceil hlo, toENNReal_le_ofReal_iff hhi]
    rw [heq]; exact (measurableSet_visitTime_le R _).compl.inter (measurableSet_visitTime_le R _)
  · push Not at hlo
    have heq :
        {G : TemporalGraph (Fin n) |
          ENNReal.ofReal lo ≤ ENat.toENNReal (visitTime G R) ∧
            ENat.toENNReal (visitTime G R) ≤ ENNReal.ofReal hi} =
        {G | visitTime G R ≤ (⌊hi⌋₊ : ℕ∞)} := by
      ext G; simp only [Set.mem_ofPred_eq, ENNReal.ofReal_of_nonpos hlo, zero_le, true_and]
      exact toENNReal_le_ofReal_iff hhi (visitTime G R)
    rw [heq]; exact measurableSet_visitTime_le R _

private theorem measurableSet_texp_le {n : ℕ} (T : ℕ) :
    MeasurableSet {G : TemporalGraph (Fin n) | texp G ≤ (T : ℕ∞)} := by
  let proj : TemporalGraph (Fin n) → (Fin T → SimpleGraph (Fin n)) := fun G i ↦ G i.1
  have hpm : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hpre : {G : TemporalGraph (Fin n) | texp G ≤ (T : ℕ∞)} =
      proj ⁻¹' {H : Fin T → SimpleGraph (Fin n) |
        texp (fun s ↦ if hs : s < T then H ⟨s, hs⟩ else ⊥) ≤ (T : ℕ∞)} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_preimage, texp_le_natCast_iff]
    refine forall_congr' fun v ↦ ?_
    have hEq : ∀ s < T, G s = (if hs : s < T then proj G ⟨s, hs⟩ else ⊥) := fun s hs ↦ by
      simp [proj, hs]
    exact ⟨exploresIn_congr_prefix hEq, exploresIn_congr_prefix fun s hs ↦ (hEq s hs).symm⟩
  rw [hpre]; exact hpm MeasurableSet.of_discrete

/-- Measurability of the two-sided `texp` interval event. -/
theorem measurableSet_texp_interval {n : ℕ} (lo : ℝ) {hi : ℝ} (hhi : 0 ≤ hi) :
    MeasurableSet
      {G : TemporalGraph (Fin n) |
        ENNReal.ofReal lo ≤ ENat.toENNReal (texp G) ∧
          ENat.toENNReal (texp G) ≤ ENNReal.ofReal hi} := by
  by_cases hlo : 0 < lo
  · have heq :
        {G : TemporalGraph (Fin n) |
          ENNReal.ofReal lo ≤ ENat.toENNReal (texp G) ∧
            ENat.toENNReal (texp G) ≤ ENNReal.ofReal hi} =
        {G | texp G ≤ ((⌈lo⌉₊ - 1 : ℕ) : ℕ∞)}ᶜ ∩
          {G | texp G ≤ (⌊hi⌋₊ : ℕ∞)} := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      rw [ofReal_le_toENNReal_iff_not_le_ceil hlo, toENNReal_le_ofReal_iff hhi]
    rw [heq]; exact (measurableSet_texp_le _).compl.inter (measurableSet_texp_le _)
  · push Not at hlo
    have heq :
        {G : TemporalGraph (Fin n) |
          ENNReal.ofReal lo ≤ ENat.toENNReal (texp G) ∧
            ENat.toENNReal (texp G) ≤ ENNReal.ofReal hi} =
        {G | texp G ≤ (⌊hi⌋₊ : ℕ∞)} := by
      ext G; simp only [Set.mem_ofPred_eq, ENNReal.ofReal_of_nonpos hlo, zero_le, true_and]
      exact toENNReal_le_ofReal_iff hhi (texp G)
    rw [heq]; exact measurableSet_texp_le _

private theorem map_starTG_eq_rstMeasure {n k : ℕ} (hk : 0 < k) (hn3 : 3 ≤ Fintype.card (Fin n))
    {S : Finset (SimpleGraph (Fin n))} (hS_card : S.card = k)
    (hS_stars : ∀ F ∈ S, ∃ c : Fin n, F = starAt c)
    (eK : Fin k ≃ starCentres S) :
    (unifSeqMeasure k).map (fun (X : ℕ → Fin k) (s : ℕ) ↦ starAt (eK (X s)).1) =
      rstMeasure (uniformOnFinset S) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  have hstar_inj : Function.Injective (fun i : Fin k ↦ starAt (eK i).1) := fun i j hEq ↦
    eK.injective (Subtype.ext (starAt_injective hn3 hEq))
  have himg_S : (Finset.univ.image fun i : Fin k ↦ starAt (eK i).1) = S := by
    refine Eq.trans ?_ (image_starAt_starCentres hS_stars)
    ext F; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hEq⟩ ↦ ⟨(eK i).1, (eK i).2, hEq⟩,
      fun ⟨c, hc, hEq⟩ ↦ ⟨eK.symm ⟨c, hc⟩, by simpa using hEq⟩⟩
  have hunif_map : (uniformOnFinset (Finset.univ : Finset (Fin k))).map
      (fun i : Fin k ↦ starAt (eK i).1) = uniformOnFinset S := by
    ext B _
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      uniformOnFinset_apply, uniformOnFinset_apply, Finset.card_univ, Fintype.card_fin, hS_card]
    congr 1
    conv_rhs => rw [← himg_S, Finset.sum_image (fun _ _ _ _ h ↦ hstar_inj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hi : starAt (eK i).1 ∈ B <;> simp [Set.indicator, hi]
  rw [unifSeqMeasure_def, unifBoxMeasure_def, rstMeasure_def, ← hunif_map]
  simpa using Measure.infinitePi_map_pi
    (μ := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))
    (f := fun _ (i : Fin k) ↦ starAt (eK i).1) (fun _ ↦ measurable_of_countable _)

private theorem visitTime_centres_le_of_uncollectedCount_eq_zero {n k : ℕ}
    {S : Finset (SimpleGraph (Fin n))} (eK : Fin k ≃ starCentres S)
    (X : ℕ → Fin k) {t : ℕ} (h0 : uncollectedCount k X t = 0) :
    visitTime (fun s ↦ starAt (eK (X s)).1) (starCentres S : Set (Fin n)) ≤ (t : ℕ∞) := by
  let G : TemporalGraph (Fin n) := fun s ↦ starAt (eK (X s)).1
  rw [visitTime_le_natCast_iff]; intro v₀
  have hwalk : ∀ m : ℕ, ∃ (u : Fin n) (w : TemporalWalk G m v₀ u),
      ∀ s < m, (eK (X s)).1 ∈ w.visited := fun m ↦ by
    induction m with
    | zero => exact ⟨v₀, TemporalWalk.nil G 0 v₀, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
    | succ m ih =>
      rcases ih with ⟨u, w, hw⟩
      let c : Fin n := (eK (X m)).1
      by_cases huc : u = c
      · refine ⟨u, w.mono (Nat.le_succ m), fun r hr ↦ ?_⟩
        rw [TemporalWalk.visited_mono]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hw r hlt
        · change c ∈ w.visited; rw [← huc]; exact w.end_mem_visited
      · let w' := w.snoc ((starAt_adj c u c).mpr ⟨huc, Or.inr rfl⟩)
        refine ⟨c, w', fun r hr ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · dsimp only [w']; rw [TemporalWalk.visited_snoc]; exact Or.inl (hw r hlt)
        · exact w'.end_mem_visited
  rcases hwalk t with ⟨u, w, hw⟩
  refine ⟨u, w, fun z hz ↦ ?_⟩
  let i : Fin k := eK.symm ⟨z, Finset.mem_coe.mp hz⟩
  have hi_mem : i ∈ (Finset.range t).image X := by
    by_contra hnot
    have hpos : 0 < uncollectedCount k X t := by
      rw [uncollectedCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩⟩
    omega
  rcases Finset.mem_image.mp hi_mem with ⟨s, hs, hXs⟩
  have hz_eq : (eK (X s)).1 = z := by
    rw [hXs]; exact congrArg Subtype.val (eK.apply_symm_apply ⟨z, Finset.mem_coe.mp hz⟩)
  rw [← hz_eq]; exact hw s (Finset.mem_range.mp hs)

private theorem collisionTime_lt_of_uncollected_and_visitTime_le {n k : ℕ}
    {S : Finset (SimpleGraph (Fin n))} (eK : Fin k ≃ starCentres S)
    (X : ℕ → Fin k) {ϑ ℓ₀ : ℕ} (hϑ : 1 ≤ ϑ)
    (hU : ℓ₀ ≤ uncollectedCount k X ϑ)
    (hvt : visitTime (fun s ↦ starAt (eK (X s)).1) (starCentres S : Set (Fin n)) ≤
      ((ϑ - 1 : ℕ) : ℕ∞)) :
    collisionTime X (ℓ₀ - 1) < ϑ := by
  let G : TemporalGraph (Fin n) := fun s ↦ starAt (eK (X s)).1
  let U_idx : Finset (Fin k) := Finset.univ \ (Finset.range ϑ).image X
  have hf_inj : Function.Injective (fun i : Fin k ↦ (eK i).1) :=
    Subtype.val_injective.comp eK.injective
  let L' : Finset (Fin n) := U_idx.image (fun i : Fin k ↦ (eK i).1)
  have hL'_card : ℓ₀ ≤ L'.card := by
    rw [Finset.card_image_of_injective _ hf_inj, ← uncollectedCount_def]; exact hU
  have hL'_sub_K : (L' : Set (Fin n)) ⊆ (starCentres S : Set (Fin n)) := fun v hv ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨i, _, rfl⟩
    exact Finset.mem_coe.mpr (eK i).2
  let v₀ : Fin n := (eK (X 0)).1
  have hexp : ExploresIn G (L' : Set (Fin n)) v₀ (ϑ - 1) :=
    (visitTime_le_natCast_iff G (L' : Set (Fin n)) (ϑ - 1)).mp
      ((visitTime_mono_set G hL'_sub_K).trans hvt) v₀
  let X' : ℕ → Fin k := fun s ↦ if s < ϑ then X s else X 0
  let G' : TemporalGraph (Fin n) := fun s ↦ starAt (eK (X' s)).1
  have hX'_eq : ∀ s < ϑ - 1, X' s = X s := fun s hs ↦ by simp [X', show s < ϑ by omega]
  have hvt_from : visitTimeFrom G' (L' : Set (Fin n)) v₀ ≤ ((ϑ - 1 : ℕ) : ℕ∞) :=
    (visitTimeFrom_le_natCast_iff G' (L' : Set (Fin n)) v₀ (ϑ - 1)).mpr
      (exploresIn_congr_prefix (fun s hs ↦ by dsimp only [G, G']; rw [hX'_eq s hs]) hexp)
  let K_eff : Set (Fin n) := {v | v ∈ (starCentres S : Set (Fin n)) ∧ v ∉ (L' : Set (Fin n))}
  have hX'_in_range : ∀ s : ℕ, X' s ∈ (Finset.range ϑ).image X := fun s ↦ by
    by_cases hs : s < ϑ <;> simp only [X', hs, ↓reduceIte]
    · exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hgen : ∀ s : ℕ, (eK (X' s)).1 ∈ K_eff ∧ IsGenStarAt (eK (X' s)).1 (G' s) := fun s ↦ by
    refine ⟨⟨Finset.mem_coe.mpr (eK (X' s)).2, fun hvL ↦ ?_⟩, isGenStarAt_starAt _⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hvL) with ⟨i, hiU, hiEq⟩
    exact (Finset.mem_sdiff.mp (hf_inj hiEq ▸ hiU)).2 (hX'_in_range s)
  have hcol_le_nat : collisionTime (fun s ↦ (eK (X' s)).1) (L'.card - 1) ≤ ϑ - 1 :=
    Nat.cast_le.mp
      ((visitTimeFrom_noncentres_ge hgen L' (fun _ hv hvK ↦ hvK.2 hv) v₀).trans hvt_from)
  rw [show (fun s ↦ (eK (X' s)).1) = (fun i : Fin k ↦ (eK i).1) ∘ X' from rfl,
    collisionTime_comp_injective hf_inj] at hcol_le_nat
  have hX_le : collisionTime X (ℓ₀ - 1) ≤ ϑ - 1 :=
    (collisionTime_le_congr' (ℓ₀ - 1) (ϑ - 1) hX'_eq).mp
      (((collisionTime_strictMono X').monotone (by omega)).trans hcol_le_nat)
  omega

/-- Explicit-constant form of **Lemma `clm:coveringleaves`** (`K₀ = 10 ^ 10`, `c' = 1 / 18000`). -/
theorem visitTime_centres_concentration_explicit {n k : ℕ}
    (hk : 10 ^ 10 ≤ k) (hkn : k ≤ n) {C : ℝ} (hC : 2 ≤ C)
    (S : Finset (SimpleGraph (Fin n))) (hS_card : S.card = k)
    (hS_stars : ∀ F ∈ S, ∃ c : Fin n, F = starAt c) :
    1 - (k : ℝ) ^ (-C / 2) -
        4 * Real.exp (-(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
      (rstMeasure (uniformOnFinset S)).real
        {G : TemporalGraph (Fin n) |
          ENNReal.ofReal ((1 / 10 : ℝ) * (k : ℝ) * Real.log k) ≤
            ENat.toENNReal (visitTime G (starCentres S : Set (Fin n))) ∧
          ENat.toENNReal (visitTime G (starCentres S : Set (Fin n))) ≤
            ENNReal.ofReal (C * (k : ℝ) * Real.log k)} := by
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hn3 : 3 ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin]; omega
  have : IsProbabilityMeasure (uniformOnFinset S) :=
    isProbabilityMeasure_uniformOnFinset (Finset.card_pos.mp (hS_card ▸ hk0))
  have : IsProbabilityMeasure (unifSeqMeasure k) := isProbabilityMeasure_unifSeqMeasure hk0
  let K : Finset (Fin n) := starCentres S
  have hK_card : K.card = k := (card_starCentres hn3 hS_stars).trans hS_card
  let eK : Fin k ≃ K := (K.equivFinOfCardEq hK_card).symm
  let starTG : (ℕ → Fin k) → TemporalGraph (Fin n) := fun X s ↦ starAt (eK (X s)).1
  have hstarTG_meas : Measurable starTG := Measurable.of_eval fun s ↦
    (measurable_of_countable (fun i : Fin k ↦ starAt (eK i).1)).comp (measurable_pi_apply s)
  let r : ℝ := (k : ℝ) ^ ((1 : ℝ) / 10); have hr_pos : 0 < r := Real.rpow_pos_of_pos hk_pos _
  have hr10_eq : r ^ (10 : ℕ) = (k : ℝ) := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
  have hr_ge10 : 10 ≤ r := by
    by_contra hlt; have hp := pow_lt_pow_left₀ (not_le.mp hlt) hr_pos.le (by decide : 10 ≠ 0)
    rw [hr10_eq] at hp; exact not_le_of_gt hp (by exact_mod_cast hk)
  have hr9_eq : (k : ℝ) ^ ((9 : ℝ) / 10) = r ^ (9 : ℕ) := by
    rw [← hr10_eq, ← Real.rpow_natCast r 10, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast]
    norm_num
  have hr8_eq : (k : ℝ) ^ ((4 : ℝ) / 5) = r ^ (8 : ℕ) := by
    rw [← hr10_eq, ← Real.rpow_natCast r 10, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast]
    norm_num
  have hsqrt_k : Real.sqrt k = r ^ (5 : ℕ) := by
    rw [← hr10_eq, show r ^ (10 : ℕ) = (r ^ (5 : ℕ)) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hr_pos.le 5)]
  have hlogr_gt1 : 1 < Real.log r :=
    (Real.lt_log_iff_exp_lt hr_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogk_eq : Real.log k = 10 * Real.log r := by rw [← hr10_eq, Real.log_pow]; ring
  have hlogk_gt10 : 10 < Real.log k := by linarith
  have hlogk_le : Real.log k ≤ 10 * r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
  let lo : ℝ := (1 / 10 : ℝ) * (k : ℝ) * Real.log k; let hi : ℝ := C * (k : ℝ) * Real.log k
  have hlo_ge1 : 1 ≤ lo := by
    dsimp only [lo]; nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk0]
  have hhi_nonneg : 0 ≤ hi := by dsimp only [hi]; positivity
  let Target : Set (TemporalGraph (Fin n)) :=
    {G | ENNReal.ofReal lo ≤ ENat.toENNReal (visitTime G (K : Set (Fin n))) ∧
      ENat.toENNReal (visitTime G (K : Set (Fin n))) ≤ ENNReal.ofReal hi}
  have hTarget_meas : MeasurableSet Target := measurableSet_visitTime_interval _ lo hhi_nonneg
  rw [show (rstMeasure (uniformOnFinset S)).real Target =
    1 - (rstMeasure (uniformOnFinset S)).real Targetᶜ by
      rw [probReal_compl_eq_one_sub hTarget_meas]; ring]
  rw [show (rstMeasure (uniformOnFinset S)).real Targetᶜ =
    (unifSeqMeasure k).real (starTG ⁻¹' Targetᶜ) by
      rw [Measure.real, Measure.real, ← map_starTG_eq_rstMeasure hk0 hn3 hS_card hS_stars eK,
        Measure.map_apply hstarTG_meas hTarget_meas.compl]]
  let T_up : ℕ := ⌊hi⌋₊; let ϑ : ℕ := ⌈lo⌉₊
  let ℓ₀ : ℕ := ⌈(9 / 20 : ℝ) * (k : ℝ) ^ ((9 : ℝ) / 10)⌉₊; let m : ℕ := ℓ₀ - 1
  let B₁ : Set (ℕ → Fin k) := {X | 0 < uncollectedCount k X T_up}
  let B₂ : Set (ℕ → Fin k) := {X | uncollectedCount k X ϑ < ℓ₀}
  let B₃ : Set (ℕ → Fin k) := {X | collisionTime X m < ϑ}
  have hsub : starTG ⁻¹' Targetᶜ ⊆ B₁ ∪ (B₂ ∪ B₃) := fun X hX ↦ by
    simp only [Set.mem_preimage, Set.mem_compl_iff, Target, Set.mem_ofPred_eq, not_and_or,
      not_le] at hX
    rcases hX with hlt_lo | hgt_hi
    · by_cases hB₂ : uncollectedCount k X ϑ < ℓ₀
      · exact Or.inr (Or.inl hB₂)
      · push Not at hB₂
        have hvt_le : visitTime (starTG X) (K : Set (Fin n)) ≤ ((ϑ - 1 : ℕ) : ℕ∞) := by
          by_contra hnot_le
          exact not_le_of_gt hlt_lo
            ((ofReal_le_toENNReal_iff_not_le_ceil (by linarith) _).mpr hnot_le)
        exact Or.inr (Or.inr
          (collisionTime_lt_of_uncollected_and_visitTime_le eK X
            (Nat.ceil_pos.mpr (by linarith)) hB₂ hvt_le))
    · left; by_contra h0
      have hvt := visitTime_centres_le_of_uncollectedCount_eq_zero eK X (Nat.eq_zero_of_not_pos h0)
      exact not_le_of_gt hgt_hi ((toENNReal_le_ofReal_iff hhi_nonneg _).mpr hvt)
  have hB₁_prob : (unifSeqMeasure k).real B₁ ≤ (k : ℝ) ^ (-C / 2) :=
    coupon_uncollected_pos_prob_floor_le (by omega) hC
  have hB₂_prob : (unifSeqMeasure k).real B₂ ≤
      2 * Real.exp (-(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) := by
    have hconc := coupon_uncollected_mean_and_concentration (by omega)
      (b := 1 / 10) (by norm_num) (by norm_num) hlo_ge1 (ε := 1 / 10) (by norm_num)
    let E := (k : ℝ) * (1 - 1 / (k : ℝ)) ^ ϑ
    have hE_lo : (k : ℝ) ^ ((9 : ℝ) / 10) / 2 ≤ E := by
      have h1 := hconc.2.1.1; rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h1
    have hB₂_sub : B₂ ⊆ {X | (1 / 10 : ℝ) * E < |(uncollectedCount k X ϑ : ℝ) - E|} := fun X hX ↦
      (show (1 / 10 : ℝ) * E < E - (uncollectedCount k X ϑ : ℝ) by
        linarith [Nat.lt_ceil.mp hX]).trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    refine (measureReal_mono hB₂_sub (measure_ne_top (unifSeqMeasure k) _)).trans
      (hconc.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
    rw [show (1 : ℝ) - 2 * (1 / 10 : ℝ) = (4 : ℝ) / 5 by norm_num,
      show -(1 / 10 : ℝ) ^ 2 * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
        -(1 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring,
      show -(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
        -(18000 : ℝ)⁻¹ * ((k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring]
    nlinarith [show 0 ≤ (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k by positivity]
  have hB₃_prob : (unifSeqMeasure k).real B₃ ≤
      2 * Real.exp (-(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) := by
    let Eτ := ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)
    have hEτ_lo : r ^ (5 : ℕ) ≤ Eτ := by rw [← hsqrt_k]; exact sqrt_k_le_integral_birthdayGap hk
    have hm_cast : (m : ℝ) = (ℓ₀ : ℝ) - 1 := by
      dsimp only [m]; rw [Nat.cast_sub (Nat.ceil_pos.mpr (by positivity)), Nat.cast_one]
    have hm_lo : (2 / 5 : ℝ) * r ^ (9 : ℕ) ≤ (m : ℝ) := by
      have hceil : (9 / 20 : ℝ) * r ^ (9 : ℕ) ≤ (ℓ₀ : ℝ) := by rw [← hr9_eq]; exact Nat.le_ceil _
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hr_ge10 9]
    have hm_hi : (m : ℝ) ≤ (1 / 2 : ℝ) * r ^ (9 : ℕ) := by
      have hceil : (ℓ₀ : ℝ) < (9 / 20 : ℝ) * r ^ (9 : ℕ) + 1 := by
        rw [← hr9_eq]; exact Nat.ceil_lt_add_one (by positivity)
      linarith [pow_nonneg hr_pos.le 9]
    have hϑ_ub : (ϑ : ℝ) ≤ (1 / 5 : ℝ) * r ^ (14 : ℕ) := by
      have h1 : (ϑ : ℝ) < lo + 1 := Nat.ceil_lt_add_one (by positivity)
      have hlo_ub : lo ≤ r ^ (11 : ℕ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogk_le
          (show 0 ≤ (1 / 10 : ℝ) * (k : ℝ) by positivity)
        dsimp only [lo]; rw [← hr10_eq] at hmul ⊢
        linarith [show (1 / 10 : ℝ) * r ^ (10 : ℕ) * (10 * r) = r ^ (11 : ℕ) by ring]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hr_ge10 3,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hr_ge10 11,
        show r ^ (14 : ℕ) = r ^ (3 : ℕ) * r ^ (11 : ℕ) by ring]
    let t : ℝ := (1 / 5 : ℝ) * r ^ (14 : ℕ)
    have hB₃_sub : B₃ ⊆ {X | t ≤ |(collisionTime X m : ℝ) - (m : ℝ) * Eτ|} := fun X hX ↦ by
      have hcol_lt : (collisionTime X m : ℝ) < (ϑ : ℝ) := by exact_mod_cast hX
      have hmE_ge : (2 / 5 : ℝ) * r ^ (14 : ℕ) ≤ (m : ℝ) * Eτ := by
        linarith [mul_le_mul hm_lo hEτ_lo (pow_nonneg hr_pos.le 5) (by positivity),
          show (2 / 5 : ℝ) * r ^ (9 : ℕ) * r ^ (5 : ℕ) = (2 / 5 : ℝ) * r ^ (14 : ℕ) by ring]
      exact (show t ≤ (m : ℝ) * Eτ - (collisionTime X m : ℝ) by dsimp only [t]; linarith).trans
        ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    refine (measureReal_mono hB₃_sub (measure_ne_top (unifSeqMeasure k) _)).trans
      ((birthday_sum_concentration_explicit hk0 m (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
    have hm_pos : 0 < (m : ℝ) := by linarith [pow_pos hr_pos 9]
    have hcmp : (18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k ≤
        t ^ 2 / (1440 * (m : ℝ) * (k : ℝ)) := by
      calc (18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k
          ≤ (18000 : ℝ)⁻¹ * r ^ (8 : ℕ) / 1 := by
            rw [hr8_eq]; exact div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
        _ ≤ (18000 : ℝ)⁻¹ * r ^ (9 : ℕ) := by
            linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ r by linarith)
              (show 0 ≤ (18000 : ℝ)⁻¹ * r ^ (8 : ℕ) by positivity),
              show (18000 : ℝ)⁻¹ * r ^ (8 : ℕ) * r = (18000 : ℝ)⁻¹ * r ^ (9 : ℕ) by ring]
        _ = t ^ 2 / (720 * r ^ (19 : ℕ)) := by
            dsimp only [t]; field_simp [ne_of_gt (pow_pos hr_pos 19)]; ring
        _ ≤ t ^ 2 / (1440 * (m : ℝ) * (k : ℝ)) := by
            refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
            rw [← hr10_eq]
            linarith [mul_le_mul_of_nonneg_right hm_hi (show 0 ≤ 1440 * r ^ (10 : ℕ) by positivity),
              show (1 / 2 : ℝ) * r ^ (9 : ℕ) * (1440 * r ^ (10 : ℕ)) = 720 * r ^ (19 : ℕ) by ring]
    linarith [show -t ^ 2 / (1440 * (m : ℝ) * (k : ℝ)) =
        -(t ^ 2 / (1440 * (m : ℝ) * (k : ℝ))) by ring,
      show -(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
        -((18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring]
  have hunion : (unifSeqMeasure k).real (starTG ⁻¹' Targetᶜ) ≤
      (unifSeqMeasure k).real B₁ + ((unifSeqMeasure k).real B₂ + (unifSeqMeasure k).real B₃) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le B₁ _).trans (add_le_add le_rfl (measureReal_union_le B₂ B₃)))
  linarith

/-- **Lemma `clm:coveringleaves`** (`arXiv:2508.03361v1`, Section 5.2): there exist a universal
constant $c' > 0$ and threshold $K_0$ such that for all $k \ge K_0$, $n \ge k$, $C \ge 2$, and
any family $S$ of $k$ distinct $n$-vertex stars on `Fin n` with centre set $K =
\mathrm{starCentres}(S)$,
$\mathbb{P}[\frac{1}{10} k \ln k \le T_{\mathcal{G}}(K) \le C k \ln k] \ge
1 - k^{-C/2} - 4 \exp(-c' k^{4/5} / \ln k)$. -/
theorem visitTime_centres_concentration :
    ∃ (c' : ℝ) (K₀ : ℕ), 0 < c' ∧
      ∀ {n k : ℕ}, K₀ ≤ k → k ≤ n →
        ∀ {C : ℝ}, 2 ≤ C →
          ∀ (S : Finset (SimpleGraph (Fin n))), S.card = k →
            (∀ F ∈ S, ∃ c : Fin n, F = starAt c) →
            1 - (k : ℝ) ^ (-C / 2) -
                4 * Real.exp (-c' * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
              (rstMeasure (uniformOnFinset S)).real
                {G : TemporalGraph (Fin n) |
                  ENNReal.ofReal ((1 / 10 : ℝ) * (k : ℝ) * Real.log k) ≤
                    ENat.toENNReal (visitTime G (starCentres S : Set (Fin n))) ∧
                  ENat.toENNReal (visitTime G (starCentres S : Set (Fin n))) ≤
                    ENNReal.ofReal (C * (k : ℝ) * Real.log k)} :=
  ⟨(18000 : ℝ)⁻¹, 10 ^ 10, by norm_num, fun {_ _} hk hkn {_} hC S hS_card hS_stars ↦
    visitTime_centres_concentration_explicit hk hkn hC S hS_card hS_stars⟩


end Papers.arxiv_2508_03361
