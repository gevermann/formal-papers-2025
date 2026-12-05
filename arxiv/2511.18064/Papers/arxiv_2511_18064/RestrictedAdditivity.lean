module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Defs

/-!
# General Restricted Additivity and the Positivity Counterexample

This module formalizes the remaining results of Section 2 ("Upper and lower means") of
Sz. Gy. Révész and I. Z. Ruzsa, *Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 181–269):

* `Papers.arxiv_2511_18064.IsUpperMean.general_restricted_additivity_finset` and
  `Papers.arxiv_2511_18064.IsUpperMean.general_restricted_additivity`: **Theorem 2.6**
  (`\label{genrest}`, general restricted additivity for finite and `ℓ¹` combinations of translates).
* `Papers.arxiv_2511_18064.positivityCounterexampleMean`,
  `Papers.arxiv_2511_18064.positivityCounterexampleFun`,
  `Papers.arxiv_2511_18064.one_half_le_positivityCounterexampleSeq_pow`: **Remark 2.3** and
  **Example 2.4** (a functional on `ℓ^∞(ℤ, ℝ)` satisfying norming, homogeneity, restricted
  additivity, subadditivity, and positivity `(f ≥ 0 → M f ≥ 0)`, yet assigning a positive value
  `≥ 1/2` to a nonpositive function).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Theorem 2.6: General restricted additivity -/

/-- Finite version of **Theorem 2.6** (`banach-ruzsa-v4.tex` lines 229–258):
If `∑ i ∈ s, c i ≥ 0`, then
`Mbar (∑ i ∈ s, c i • translate (t i) f) = (∑ i ∈ s, c i) * Mbar f`. -/
theorem IsUpperMean.general_restricted_additivity_finset
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (t : ι → G) (f : ℓ^∞(G, ℝ))
    (hsum : 0 ≤ ∑ i ∈ s, c i) :
    Mbar (∑ i ∈ s, c i • translate (t i) f) = (∑ i ∈ s, c i) * Mbar f := by
  classical
  have hzero : ∀ k : Finset ι,
      Mbar (∑ i ∈ k, c i • (translate (t i) f - f)) = 0 ∧
      Mbar (-(∑ i ∈ k, c i • (translate (t i) f - f))) = 0 := by
    intro k
    induction k using Finset.induction_on with
    | empty => simp [hM.map_zero]
    | insert a k ha ih =>
      rw [Finset.sum_insert ha, neg_add]
      have hterm : Mbar (c a • (translate (t a) f - f)) = 0 ∧
          Mbar (-(c a • (translate (t a) f - f))) = 0 := by
        rcases le_total 0 (c a) with hca | hca
        · refine ⟨?_, ?_⟩
          · rw [hM.homog (c a) _ hca, hM.map_translate_sub, mul_zero]
          · have heq : -(c a • (translate (t a) f - f)) = c a • (f - translate (t a) f) := by
              rw [← smul_neg, neg_sub]
            rw [heq, hM.homog (c a) _ hca, hM.map_sub_translate, mul_zero]
        · refine ⟨?_, ?_⟩
          · have heq : c a • (translate (t a) f - f) = (-c a) • (f - translate (t a) f) := by
              rw [neg_smul, ← smul_neg, neg_sub]
            rw [heq, hM.homog (-c a) _ (neg_nonneg.mpr hca), hM.map_sub_translate, mul_zero]
          · have heq : -(c a • (translate (t a) f - f)) = (-c a) • (translate (t a) f - f) :=
              (neg_smul (c a) _).symm
            rw [heq, hM.homog (-c a) _ (neg_nonneg.mpr hca), hM.map_translate_sub, mul_zero]
      rw [hM.map_add_of_map_eq_zero _ ih.1 ih.2,
        hM.map_add_of_map_eq_zero _ ih.2 (by simpa using ih.1)]
      exact hterm
  have hdecomp :
      (∑ i ∈ s, c i • translate (t i) f) =
        (∑ i ∈ s, c i) • f + ∑ i ∈ s, c i • (translate (t i) f - f) := by
    rw [Finset.sum_smul]
    ext x
    simp [smul_sub]
  rw [hdecomp, hM.map_add_of_map_eq_zero _ (hzero s).1 (hzero s).2,
    hM.homog (∑ i ∈ s, c i) f hsum]

/-- Series of translates `g(x) = ∑' i, c_i f(x + t_i)` as an element of `ℓ^∞(G, ℝ)` when
`∑' i, |c_i| < ∞` (`banach-ruzsa-v4.tex` lines 230–232). -/
def translateSeries {ι : Type*} (c : ι → ℝ) (t : ι → G) (f : ℓ^∞(G, ℝ))
    (hc : Summable fun i ↦ |c i|) : ℓ^∞(G, ℝ) :=
  ⟨fun x ↦ ∑' i, c i * f (x + t i), memℓp_infty ⟨(∑' i, |c i|) * ‖f‖, by
    rintro _ ⟨x, rfl⟩
    have hsum : Summable (fun i ↦ |c i * f (x + t i)|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) (hc.mul_right ‖f‖)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t i)) (abs_nonneg (c i))
    calc
      ‖∑' i, c i * f (x + t i)‖ ≤ ∑' i, ‖c i * f (x + t i)‖ :=
        norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' i, |c i| * ‖f‖ := by
        refine hsum.tsum_le_tsum (fun i ↦ ?_) (hc.mul_right ‖f‖)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t i)) (abs_nonneg (c i))
      _ = (∑' i, |c i|) * ‖f‖ := tsum_mul_right⟩⟩

@[simp]
theorem translateSeries_apply {ι : Type*} (c : ι → ℝ) (t : ι → G) (f : ℓ^∞(G, ℝ))
    (hc : Summable fun i ↦ |c i|) (x : G) :
    translateSeries c t f hc x = ∑' i, c i * f (x + t i) := by
  rfl

/-- **Theorem 2.6** (`\label{genrest}`, General restricted additivity, `banach-ruzsa-v4.tex`
lines 229–269):
Let `Mbar` be an upper mean, `f : ℓ^∞(G, ℝ)`, `c : ℕ → ℝ` with `∑ |c_i| < ∞` and `∑' i, c_i ≥ 0`,
and `t : ℕ → G`. For `g(x) = ∑' i, c_i f(x + t_i)`, we have `Mbar g = (∑' i, c_i) * Mbar f`. -/
theorem IsUpperMean.general_restricted_additivity
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (c : ℕ → ℝ) (t : ℕ → G) (f : ℓ^∞(G, ℝ))
    (hc : Summable fun i ↦ |c i|) (hsum : 0 ≤ ∑' i, c i) :
    Mbar (translateSeries c t f hc) = (∑' i, c i) * Mbar f := by
  have hc_sum : Summable c := hc.of_abs
  let g := translateSeries c t f hc
  by_contra hne
  have hdiff_pos : 0 < |Mbar g - (∑' i, c i) * Mbar f| := abs_pos.mpr (sub_ne_zero.mpr hne)
  -- Follow lines 260-268: for any ε > 0, choose k so that the tail ∑_{i ≥ k} |c_i| < ε.
  have h_eps : ∀ ε : ℝ, 0 < ε →
      |Mbar g - (∑' i, c i) * Mbar f| ≤ ε * (3 * ‖f‖ + 3 * |Mbar f|) := by
    intro ε hε
    have htail_tendsto :
        Tendsto (fun k : ℕ ↦ ∑' i, |c i| - ∑ i ∈ Finset.range k, |c i|) atTop (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := ∑' i, |c i|).sub hc.hasSum.tendsto_sum_nat
      simpa [sub_self] using h1
    obtain ⟨k, hk⟩ := (htail_tendsto.eventually (gt_mem_nhds hε)).exists
    have htail_abs : ∑' i, |c (i + k)| < ε := by
      have h1 := hc.sum_add_tsum_nat_add k
      linarith
    have h_c_tail : |∑' i, c i - ∑ i ∈ Finset.range k, c i| ≤ ε := by
      have h1 : ∑' i, c i - ∑ i ∈ Finset.range k, c i = ∑' i, c (i + k) := by
        linarith [hc_sum.sum_add_tsum_nat_add k]
      rw [h1]
      have hs : Summable (fun i ↦ ‖c (i + k)‖) := by
        simp only [Real.norm_eq_abs]
        exact (summable_nat_add_iff k).mpr hc
      calc
        |∑' i, c (i + k)| ≤ ∑' i, ‖c (i + k)‖ := norm_tsum_le_tsum_norm hs
        _ = ∑' i, |c (i + k)| := by simp [Real.norm_eq_abs]
        _ ≤ ε := htail_abs.le
    -- Define g' as in line 263: g'(x) = 2ε f(x) + ∑_{i < k} c_i f(x + t_i)
    let g' : ℓ^∞(G, ℝ) := (2 * ε) • f + ∑ i ∈ Finset.range k, c i • translate (t i) f
    have hcoeff_pos : 0 ≤ 2 * ε + ∑ i ∈ Finset.range k, c i := by
      have hlt := abs_le.mp h_c_tail
      linarith
    have hMg' : Mbar g' = (2 * ε + ∑ i ∈ Finset.range k, c i) * Mbar f := by
      have heq : g' = ∑ i ∈ Finset.range (k + 1),
          (if i = k then 2 * ε else c i) • translate (if i = k then 0 else t i) f := by
        dsimp [g']
        rw [Finset.sum_range_succ, add_comm]
        simp only [↓reduceIte, translate_zero]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := ne_of_lt (Finset.mem_range.mp hi)
        simp [hik]
      have hsum_eq : (∑ i ∈ Finset.range (k + 1), (if i = k then 2 * ε else c i)) =
          2 * ε + ∑ i ∈ Finset.range k, c i := by
        rw [Finset.sum_range_succ, add_comm]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := ne_of_lt (Finset.mem_range.mp hi)
        simp [hik]
      rw [heq, hM.general_restricted_additivity_finset _ _ _ f (by linarith), hsum_eq]
    have hnorm_gg' : ‖g' - g‖ ≤ 3 * ε * ‖f‖ := by
      refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
      change |g' x - g x| ≤ 3 * ε * ‖f‖
      have hfx_sum : Summable (fun i ↦ c i * f (x + t i)) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (hc.mul_right ‖f‖)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t i)) (abs_nonneg (c i))
      have hgx : g x = (∑ i ∈ Finset.range k, c i * f (x + t i)) +
          ∑' i, c (i + k) * f (x + t (i + k)) :=
        (hfx_sum.sum_add_tsum_nat_add k).symm
      have hg'x : g' x = 2 * ε * f x + ∑ i ∈ Finset.range k, c i * f (x + t i) := by
        dsimp [g']
        change (2 * ε) * f x + (∑ i ∈ Finset.range k, c i • translate (t i) f) x = _
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp
      have hsub : g' x - g x = 2 * ε * f x - ∑' i, c (i + k) * f (x + t (i + k)) := by
        rw [hg'x, hgx]; ring
      rw [hsub]
      have htail_fx : |∑' i, c (i + k) * f (x + t (i + k))| ≤ ε * ‖f‖ := by
        have hc_shift : Summable (fun i ↦ |c (i + k)|) :=
          (summable_nat_add_iff k).mpr hc
        have hs2 : Summable (fun i ↦ ‖c (i + k) * f (x + t (i + k))‖) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
            (hc_shift.mul_right ‖f‖)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t (i + k)))
            (abs_nonneg (c (i + k)))
        calc
          |∑' i, c (i + k) * f (x + t (i + k))|
              ≤ ∑' i, ‖c (i + k) * f (x + t (i + k))‖ := norm_tsum_le_tsum_norm hs2
          _ ≤ ∑' i, |c (i + k)| * ‖f‖ := by
            refine hs2.tsum_le_tsum (fun i ↦ ?_) (hc_shift.mul_right ‖f‖)
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t (i + k)))
              (abs_nonneg (c (i + k)))
          _ = (∑' i, |c (i + k)|) * ‖f‖ := tsum_mul_right
          _ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_right htail_abs.le (norm_nonneg f)
      calc
        |2 * ε * f x - ∑' i, c (i + k) * f (x + t (i + k))|
            ≤ |2 * ε * f x| + |∑' i, c (i + k) * f (x + t (i + k))| := abs_sub _ _
        _ ≤ 2 * ε * ‖f‖ + ε * ‖f‖ := by
          gcongr
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f x) (by positivity)
        _ = 3 * ε * ‖f‖ := by ring
    have hMdiff : |Mbar g' - Mbar g| ≤ 3 * ε * ‖f‖ :=
      (hM.abs_sub_le_norm g' g).trans hnorm_gg'
    calc
      |Mbar g - (∑' i, c i) * Mbar f|
          = |(Mbar g - Mbar g') + (Mbar g' - (∑' i, c i) * Mbar f)| := by ring_nf
      _ ≤ |Mbar g - Mbar g'| + |Mbar g' - (∑' i, c i) * Mbar f| := abs_add_le _ _
      _ ≤ 3 * ε * ‖f‖ + 3 * ε * |Mbar f| := by
        gcongr
        · rw [abs_sub_comm]; exact hMdiff
        · rw [hMg']
          have h1 : (2 * ε + ∑ i ∈ Finset.range k, c i) * Mbar f - (∑' i, c i) * Mbar f =
              (2 * ε - (∑' i, c i - ∑ i ∈ Finset.range k, c i)) * Mbar f := by ring
          rw [h1, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc
            |2 * ε - (∑' i, c i - ∑ i ∈ Finset.range k, c i)|
                ≤ |2 * ε| + |∑' i, c i - ∑ i ∈ Finset.range k, c i| := abs_sub _ _
            _ ≤ 2 * ε + ε := by rw [abs_of_pos (by positivity)]; linarith
            _ = 3 * ε := by ring
      _ = ε * (3 * ‖f‖ + 3 * |Mbar f|) := by ring
  have hC : 0 ≤ 3 * ‖f‖ + 3 * |Mbar f| := by positivity
  by_cases hC0 : 3 * ‖f‖ + 3 * |Mbar f| = 0
  · have h := h_eps 1 one_pos
    rw [hC0, mul_zero] at h
    linarith
  · have hCpos : 0 < 3 * ‖f‖ + 3 * |Mbar f| := lt_of_le_of_ne hC (Ne.symm hC0)
    have h := h_eps (|Mbar g - (∑' i, c i) * Mbar f| / (2 * (3 * ‖f‖ + 3 * |Mbar f|)))
      (div_pos hdiff_pos (by positivity))
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hCpos)] at h
    linarith

/-! ### Remark 2.3 and Example 2.4: Positivity does not suffice for monotonicity -/

/-- Partial average `A_n(f) = (1 / n) * (2 * ∑_{i=1}^{2n} f(i) - 3 * ∑_{i=1}^n f(i))` from
**Example 2.4** (`banach-ruzsa-v4.tex` line 189). -/
def positivityCounterexampleSeq (f : ℓ^∞(ℤ, ℝ)) (n : ℕ) : ℝ :=
  if n = 0 then f 0
  else ((n : ℝ)⁻¹) * (2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
    3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i))

theorem bddAbove_range_positivityCounterexampleSeq (f : ℓ^∞(ℤ, ℝ)) :
    BddAbove (range (positivityCounterexampleSeq f)) := by
  refine ⟨7 * ‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  unfold positivityCounterexampleSeq
  split_ifs with hn
  · calc
      f 0 ≤ ‖f‖ := apply_le_norm f 0
      _ ≤ 7 * ‖f‖ := by linarith [norm_nonneg f]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : |∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i| ≤ (2 * (n : ℝ)) * ‖f‖ := by
      calc
        |∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i|
            ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), ‖f‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_apply_le_norm f i
        _ = (2 * (n : ℝ)) * ‖f‖ := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have hsub : 2 * (n : ℤ) + 1 - 1 = ((2 * n : ℕ) : ℤ) := by push_cast; ring
          rw [hsub, Int.toNat_natCast]
          push_cast
          ring
    have h2 : |∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i| ≤ (n : ℝ) * ‖f‖ := by
      calc
        |∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i|
            ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖f‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_apply_le_norm f i
        _ = (n : ℝ) * ‖f‖ := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
          rw [hsub, Int.toNat_natCast]
    have h3 : 2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
        3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i) ≤ (7 * (n : ℝ)) * ‖f‖ := by
      have h1' := (le_abs_self _).trans h1
      have h2' := (neg_le_abs _).trans h2
      linarith
    calc
      (n : ℝ)⁻¹ * (2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
          3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i))
          ≤ (n : ℝ)⁻¹ * ((7 * (n : ℝ)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 7 * ‖f‖ := by field_simp

/-- The functional `M(f) = limsup_{n → ∞} (1/n) (2 ∑_{i=1}^{2n} f(i) - 3 ∑_{i=1}^n f(i))` on
`ℓ^∞(ℤ, ℝ)` from **Example 2.4** (`banach-ruzsa-v4.tex` lines 187–210). -/
def positivityCounterexampleMean (f : ℓ^∞(ℤ, ℝ)) : ℝ :=
  Filter.limsup (positivityCounterexampleSeq f) atTop

/-- The negative test function `f(n) = -1` if `2^{2i-1} < n ≤ 2^{2i}` for some `i ≥ 1`, and `0`
otherwise (`banach-ruzsa-v4.tex` lines 203–206). -/
def positivityCounterexampleFun : ℓ^∞(ℤ, ℝ) :=
  -indicator {n : ℤ | ∃ i : ℕ, 1 ≤ i ∧
    ((2 ^ (2 * i - 1) : ℕ) : ℤ) < n ∧ n ≤ ((2 ^ (2 * i) : ℕ) : ℤ)}

theorem positivityCounterexampleFun_eq_neg_one {n : ℤ}
    (h : ∃ i : ℕ, 1 ≤ i ∧ ((2 ^ (2 * i - 1) : ℕ) : ℤ) < n ∧ n ≤ ((2 ^ (2 * i) : ℕ) : ℤ)) :
    positivityCounterexampleFun n = -1 := by
  change -indicator _ n = -1
  rw [indicator_apply_of_mem h]

theorem positivityCounterexampleFun_eq_zero {n : ℤ}
    (h : ¬ ∃ i : ℕ, 1 ≤ i ∧ ((2 ^ (2 * i - 1) : ℕ) : ℤ) < n ∧ n ≤ ((2 ^ (2 * i) : ℕ) : ℤ)) :
    positivityCounterexampleFun n = 0 := by
  change -indicator _ n = 0
  rw [indicator_apply_of_notMem h, neg_zero]

theorem positivityCounterexampleFun_nonpos (n : ℤ) :
    positivityCounterexampleFun n ≤ 0 := by
  change -indicator _ n ≤ 0
  linarith [indicator_nonneg (A := {n : ℤ | ∃ i : ℕ, 1 ≤ i ∧
    ((2 ^ (2 * i - 1) : ℕ) : ℤ) < n ∧ n ≤ ((2 ^ (2 * i) : ℕ) : ℤ)}) n]

/-- **Example 2.4** (`banach-ruzsa-v4.tex` lines 201–209):
The nonpositive function `positivityCounterexampleFun` satisfies
`positivityCounterexampleSeq positivityCounterexampleFun (2 ^ (2 * i)) ≥ 1 / 2` for every `i ≥ 1`,
demonstrating that `positivityCounterexampleMean` assigns a positive value (`≥ 1 / 2`) to a
nonpositive function. -/
theorem one_half_le_positivityCounterexampleSeq_pow {i : ℕ} (hi : 1 ≤ i) :
    (1 / 2 : ℝ) ≤ positivityCounterexampleSeq positivityCounterexampleFun (2 ^ (2 * i)) := by
  classical
  set n : ℕ := 2 ^ (2 * i)
  have hn0 : n ≠ 0 := by positivity
  unfold positivityCounterexampleSeq
  rw [ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim]
  -- On (n, 2n] = (2^{2i}, 2^{2i+1}], positivityCounterexampleFun vanishes!
  have hvanish : ∀ m ∈ Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)),
      positivityCounterexampleFun m = 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    refine positivityCounterexampleFun_eq_zero ?_
    rintro ⟨j, hj1, hj_lt, hj_le⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · have h2j : 2 * j ≤ 2 * i := by omega
      have hpow : ((2 ^ (2 * j) : ℕ) : ℤ) ≤ (n : ℤ) := by
        dsimp [n]
        exact_mod_cast Nat.pow_le_pow_right (by omega) h2j
      omega
    · change m ≤ (n : ℤ) at hj_le
      omega
    · have h2j : 2 * i + 1 ≤ 2 * j - 1 := by omega
      have hpow : 2 * (n : ℤ) ≤ ((2 ^ (2 * j - 1) : ℕ) : ℤ) := by
        have h2n : 2 * n = 2 ^ (2 * i + 1) := by
          dsimp [n]; rw [pow_succ']
        exact_mod_cast (h2n.symm ▸ Nat.pow_le_pow_right (by omega) h2j)
      omega
  have hsplit :
      (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), positivityCounterexampleFun m) =
        (∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m) +
        (∑ m ∈ Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)), positivityCounterexampleFun m) := by
    have hdisj :
        Disjoint (Finset.Icc (1 : ℤ) (n : ℤ)) (Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc (1 : ℤ) (n : ℤ) ∪ Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)) =
        Finset.Icc (1 : ℤ) (2 * (n : ℤ)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
        exact_mod_cast Nat.one_le_pow (2 * i) 2 (by omega)
      omega
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit, Finset.sum_eq_zero hvanish, add_zero]
  have hring : 2 * (∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m) -
      3 * (∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m) =
      -(∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m) := by ring
  rw [hring]
  -- On (2^{2i-1}, 2^{2i}], positivityCounterexampleFun is -1, and elsewhere it is ≤ 0.
  let S := Finset.Icc (((2 ^ (2 * i - 1) : ℕ) : ℤ) + 1) (n : ℤ)
  have hS_sub : S ⊆ Finset.Icc (1 : ℤ) (n : ℤ) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    have hpow : (1 : ℤ) ≤ ((2 ^ (2 * i - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.one_le_pow (2 * i - 1) 2 (by omega)
    omega
  have hS_val : ∀ x ∈ S, positivityCounterexampleFun x = -1 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    exact positivityCounterexampleFun_eq_neg_one ⟨i, hi, by omega, hx.2⟩
  have hsum_le :
      ∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m ≤
        ∑ m ∈ S, positivityCounterexampleFun m :=
    Finset.sum_le_sum_of_subset_of_nonpos hS_sub fun x _ _ ↦ positivityCounterexampleFun_nonpos x
  have hS_sum : (∑ m ∈ S, positivityCounterexampleFun m) = -((n : ℝ) / 2) := by
    rw [Finset.sum_congr rfl hS_val, Finset.sum_const, nsmul_eq_mul]
    simp only [S, Int.card_Icc]
    have hhalf : (2 : ℕ) * 2 ^ (2 * i - 1) = n := by
      dsimp [n]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsub :
        (n : ℤ) + 1 - (((2 ^ (2 * i - 1) : ℕ) : ℤ) + 1) = ((2 ^ (2 * i - 1) : ℕ) : ℤ) := by
      have : (n : ℤ) = 2 * ((2 ^ (2 * i - 1) : ℕ) : ℤ) := by exact_mod_cast hhalf.symm
      omega
    rw [hsub, Int.toNat_natCast]
    have hreal : ((2 ^ (2 * i - 1) : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((2 ^ (2 * i - 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hhalf
      linarith
    rw [hreal]
    ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hneg_ge :
      (n : ℝ) / 2 ≤ -(∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m) := by
    linarith
  calc
    (1 / 2 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) / 2) := by field_simp
    _ ≤ (n : ℝ)⁻¹ * -(∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), positivityCounterexampleFun m) :=
      mul_le_mul_of_nonneg_left hneg_ge (by positivity)

private theorem abs_positivityCounterexampleSeq_le (f : ℓ^∞(ℤ, ℝ)) (n : ℕ) :
    |positivityCounterexampleSeq f n| ≤ 7 * ‖f‖ := by
  unfold positivityCounterexampleSeq
  split_ifs with hn
  · calc
      |f 0| ≤ ‖f‖ := abs_apply_le_norm f 0
      _ ≤ 7 * ‖f‖ := by linarith [norm_nonneg f]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : |∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i| ≤ (2 * (n : ℝ)) * ‖f‖ := by
      calc
        |∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i|
            ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), ‖f‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_apply_le_norm f i
        _ = (2 * (n : ℝ)) * ‖f‖ := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have hsub : 2 * (n : ℤ) + 1 - 1 = ((2 * n : ℕ) : ℤ) := by push_cast; ring
          rw [hsub, Int.toNat_natCast]
          push_cast; ring
    have h2 : |∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i| ≤ (n : ℝ) * ‖f‖ := by
      calc
        |∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i|
            ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖f‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_apply_le_norm f i
        _ = (n : ℝ) * ‖f‖ := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
          rw [hsub, Int.toNat_natCast]
    have h3 : |2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
        3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i)| ≤ (7 * (n : ℝ)) * ‖f‖ := by
      calc
        |2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
            3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i)|
            ≤ |2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i)| +
              |3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i)| := abs_sub _ _
        _ = 2 * |∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i| +
              3 * |∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        _ ≤ 2 * ((2 * (n : ℝ)) * ‖f‖) + 3 * ((n : ℝ) * ‖f‖) := by linarith
        _ = (7 * (n : ℝ)) * ‖f‖ := by ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    calc
      (n : ℝ)⁻¹ * |2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
          3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i)|
          ≤ (n : ℝ)⁻¹ * ((7 * (n : ℝ)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 7 * ‖f‖ := by field_simp

private theorem isBoundedUnder_positivityCounterexampleSeq (f : ℓ^∞(ℤ, ℝ)) :
    IsBoundedUnder (· ≤ ·) atTop (positivityCounterexampleSeq f) :=
  ⟨7 * ‖f‖, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
    (le_abs_self _).trans (abs_positivityCounterexampleSeq_le f n))⟩

private theorem isCoboundedUnder_positivityCounterexampleSeq (f : ℓ^∞(ℤ, ℝ)) :
    IsCoboundedUnder (· ≤ ·) atTop (positivityCounterexampleSeq f) :=
  isCoboundedUnder_le_of_le atTop fun n ↦ by
    have h := (abs_le.mp (abs_positivityCounterexampleSeq_le f n)).1
    exact h

private theorem positivityCounterexampleSeq_add (f g : ℓ^∞(ℤ, ℝ)) (n : ℕ) :
    positivityCounterexampleSeq (f + g) n =
      positivityCounterexampleSeq f n + positivityCounterexampleSeq g n := by
  unfold positivityCounterexampleSeq
  split_ifs with hn
  · simp
  · simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
    ring

private theorem positivityCounterexampleSeq_smul (c : ℝ) (f : ℓ^∞(ℤ, ℝ)) (n : ℕ) :
    positivityCounterexampleSeq (c • f) n = c * positivityCounterexampleSeq f n := by
  unfold positivityCounterexampleSeq
  split_ifs with hn
  · simp [lp.coeFn_smul]
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

private theorem limsup_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u)
    (hv_bdd : IsBoundedUnder (· ≤ ·) atTop v)
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    Filter.limsup u atTop ≤ Filter.limsup v atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h1 : ∀ᶠ n in atTop, u n - v n < ε / 2 := by
    have hmem : Set.Iio (ε / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by linarith)
    exact hdiff.eventually hmem
  have h2 : ∀ᶠ n in atTop, v n < Filter.limsup v atTop + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hv_bdd
  refine Filter.limsup_le_of_le hu_cobdd ?_
  filter_upwards [h1, h2] with n hn1 hn2
  linarith

/-- **Example 2.4 (a)** (`banach-ruzsa-v4.tex` lines 187–190):
Norming of `positivityCounterexampleMean` on constant functions. -/
theorem positivityCounterexampleMean_const (c : ℝ) :
    positivityCounterexampleMean (const ℤ c) = c := by
  have h_ev : ∀ᶠ n : ℕ in atTop, positivityCounterexampleSeq (const ℤ c) n = c := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    unfold positivityCounterexampleSeq
    simp only [hn0, ↓reduceIte, const_apply, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hsub1 : 2 * (n : ℤ) + 1 - 1 = ((2 * n : ℕ) : ℤ) := by push_cast; ring
    have hsub2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    rw [hsub1, hsub2, Int.toNat_natCast, Int.toNat_natCast]
    push_cast
    field_simp
    ring
  have htend : Tendsto (positivityCounterexampleSeq (const ℤ c)) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  exact htend.limsup_eq

/-- **Example 2.4 (c)** (`banach-ruzsa-v4.tex` lines 187–190):
Nonnegative homogeneity of `positivityCounterexampleMean`. -/
theorem positivityCounterexampleMean_smul {c : ℝ} (hc : 0 ≤ c) (f : ℓ^∞(ℤ, ℝ)) :
    positivityCounterexampleMean (c • f) = c * positivityCounterexampleMean f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, zero_mul]
    have h0 : (0 : ℓ^∞(ℤ, ℝ)) = const ℤ 0 := by ext x; simp
    rw [h0, positivityCounterexampleMean_const]
  · have h_le : ∀ {a : ℝ} (_ : 0 < a) (g : ℓ^∞(ℤ, ℝ)),
        positivityCounterexampleMean (a • g) ≤ a * positivityCounterexampleMean g := by
      intro a ha g
      apply le_of_forall_pos_le_add
      intro ε hε
      have h_ev : ∀ᶠ n in atTop,
          positivityCounterexampleSeq g n < positivityCounterexampleMean g + ε / a :=
        Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (div_pos hε ha))
          (isBoundedUnder_positivityCounterexampleSeq g)
      refine Filter.limsup_le_of_le (isCoboundedUnder_positivityCounterexampleSeq (a • g)) ?_
      filter_upwards [h_ev] with n hn
      rw [positivityCounterexampleSeq_smul]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hn) (le_of_lt ha)
      have hring : a * (positivityCounterexampleMean g + ε / a) =
          a * positivityCounterexampleMean g + ε := by field_simp
      linarith
    apply le_antisymm (h_le hc_pos f)
    have hinv := h_le (inv_pos.mpr hc_pos) (c • f)
    rw [inv_smul_smul₀ (ne_of_gt hc_pos)] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hc_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul] at hmul

/-- **Example 2.4 (e)** (`banach-ruzsa-v4.tex` lines 187–190):
Subadditivity of `positivityCounterexampleMean`. -/
theorem positivityCounterexampleMean_add_le (f g : ℓ^∞(ℤ, ℝ)) :
    positivityCounterexampleMean (f + g) ≤
      positivityCounterexampleMean f + positivityCounterexampleMean g := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hf : ∀ᶠ n in atTop,
      positivityCounterexampleSeq f n < positivityCounterexampleMean f + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by linarith))
      (isBoundedUnder_positivityCounterexampleSeq f)
  have hg : ∀ᶠ n in atTop,
      positivityCounterexampleSeq g n < positivityCounterexampleMean g + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by linarith))
      (isBoundedUnder_positivityCounterexampleSeq g)
  refine Filter.limsup_le_of_le (isCoboundedUnder_positivityCounterexampleSeq (f + g)) ?_
  filter_upwards [hf, hg] with n hfn hgn
  rw [positivityCounterexampleSeq_add]
  linarith

private theorem abs_sum_Icc_translate_sub_le (f : ℓ^∞(ℤ, ℝ)) (t : ℤ) (m : ℕ) :
    |(∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ), translate t f i) -
      (∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ), f i)| ≤ 2 * (t.natAbs : ℝ) * ‖f‖ := by
  let B : Finset ℤ := Finset.Icc (1 : ℤ) (m : ℤ)
  let A : Finset ℤ := B.image (· + t)
  have hsumA : ∑ i ∈ B, translate t f i = ∑ j ∈ A, f j := by
    rw [Finset.sum_image (fun x _ y _ h ↦ add_right_cancel h)]
    simp only [translate_apply]
  have hdiff : (∑ j ∈ A, f j) - (∑ j ∈ B, f j) =
      (∑ j ∈ A \ B, f j) - (∑ j ∈ B \ A, f j) := by
    have h1 : ∑ j ∈ A \ B, f j + ∑ j ∈ A ∩ B, f j = ∑ j ∈ A, f j := by
      have hs := Finset.sum_sdiff (f := fun j ↦ f j) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      rwa [Finset.sdiff_inter_self_left] at hs
    have h2 : ∑ j ∈ B \ A, f j + ∑ j ∈ B ∩ A, f j = ∑ j ∈ B, f j := by
      have hs := Finset.sum_sdiff (f := fun j ↦ f j) (Finset.inter_subset_left (s₁ := B) (s₂ := A))
      rwa [Finset.sdiff_inter_self_left] at hs
    rw [Finset.inter_comm] at h2
    linarith
  have hcard_AB : (A \ B).card ≤ t.natAbs := by
    by_cases ht : 0 ≤ t
    · have hsub : A \ B ⊆ Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + t) := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_image] at hx
        rcases hx with ⟨⟨i, hi, rfl⟩, hxB⟩
        simp only [B, Finset.mem_Icc] at hi hxB ⊢
        omega
      calc
        (A \ B).card ≤ (Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + t)).card := Finset.card_le_card hsub
        _ = t.natAbs := by
          rw [Int.card_Icc]
          have : (m : ℤ) + t + 1 - ((m : ℤ) + 1) = t := by ring
          rw [this]
          omega
    · have hsub : A \ B ⊆ Finset.Icc (1 + t) 0 := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_image] at hx
        rcases hx with ⟨⟨i, hi, rfl⟩, hxB⟩
        simp only [B, Finset.mem_Icc] at hi hxB ⊢
        omega
      calc
        (A \ B).card ≤ (Finset.Icc (1 + t) 0).card := Finset.card_le_card hsub
        _ = t.natAbs := by
          rw [Int.card_Icc]
          have : (0 : ℤ) + 1 - (1 + t) = -t := by ring
          rw [this]
          omega
  have hcard_BA : (B \ A).card ≤ t.natAbs := by
    by_cases ht : 0 ≤ t
    · have hsub : B \ A ⊆ Finset.Icc 1 t := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases hx with ⟨hxB, hxA⟩
        simp only [B, Finset.mem_Icc] at hxB ⊢
        refine ⟨hxB.1, ?_⟩
        by_contra hgt
        apply hxA
        rw [Finset.mem_image]
        refine ⟨x - t, ?_, sub_add_cancel x t⟩
        simp only [B, Finset.mem_Icc]
        omega
      calc
        (B \ A).card ≤ (Finset.Icc 1 t).card := Finset.card_le_card hsub
        _ = t.natAbs := by
          rw [Int.card_Icc]
          have : t + 1 - 1 = t := by ring
          rw [this]
          omega
    · have hsub : B \ A ⊆ Finset.Icc ((m : ℤ) + t + 1) (m : ℤ) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases hx with ⟨hxB, hxA⟩
        simp only [B, Finset.mem_Icc] at hxB ⊢
        refine ⟨?_, hxB.2⟩
        by_contra hlt
        apply hxA
        rw [Finset.mem_image]
        refine ⟨x - t, ?_, sub_add_cancel x t⟩
        simp only [B, Finset.mem_Icc]
        omega
      calc
        (B \ A).card ≤ (Finset.Icc ((m : ℤ) + t + 1) (m : ℤ)).card := Finset.card_le_card hsub
        _ = t.natAbs := by
          rw [Int.card_Icc]
          have : (m : ℤ) + 1 - ((m : ℤ) + t + 1) = -t := by ring
          rw [this]
          omega
  have hbound : ∀ S : Finset ℤ, S.card ≤ t.natAbs → |∑ j ∈ S, f j| ≤ (t.natAbs : ℝ) * ‖f‖ := by
    intro S hS
    calc
      |∑ j ∈ S, f j| ≤ ∑ j ∈ S, |f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, ‖f‖ := Finset.sum_le_sum fun j _ ↦ abs_apply_le_norm f j
      _ = (S.card : ℝ) * ‖f‖ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t.natAbs : ℝ) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (norm_nonneg f)
  rw [hsumA, hdiff]
  calc
    |(∑ j ∈ A \ B, f j) - (∑ j ∈ B \ A, f j)|
        ≤ |∑ j ∈ A \ B, f j| + |∑ j ∈ B \ A, f j| := abs_sub _ _
    _ ≤ (t.natAbs : ℝ) * ‖f‖ + (t.natAbs : ℝ) * ‖f‖ :=
      add_le_add (hbound _ hcard_AB) (hbound _ hcard_BA)
    _ = 2 * (t.natAbs : ℝ) * ‖f‖ := by ring

/-- **Example 2.4 (d)** (`banach-ruzsa-v4.tex` lines 187–190):
Restricted additivity of `positivityCounterexampleMean`. -/
theorem positivityCounterexampleMean_add_translate (f : ℓ^∞(ℤ, ℝ)) (t : ℤ) :
    positivityCounterexampleMean (f + translate t f) = 2 * positivityCounterexampleMean f := by
  have hdiff_zero :
      Tendsto (fun n ↦ positivityCounterexampleSeq (f + translate t f) n -
        positivityCounterexampleSeq ((2 : ℝ) • f) n) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        |positivityCounterexampleSeq (f + translate t f) n -
          positivityCounterexampleSeq ((2 : ℝ) • f) n| ≤
            (10 * (t.natAbs : ℝ) * ‖f‖) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have hrew : positivityCounterexampleSeq (f + translate t f) n -
          positivityCounterexampleSeq ((2 : ℝ) • f) n =
          positivityCounterexampleSeq (translate t f) n - positivityCounterexampleSeq f n := by
        rw [positivityCounterexampleSeq_add, positivityCounterexampleSeq_smul]; ring
      rw [hrew]
      unfold positivityCounterexampleSeq
      simp only [hn0, ↓reduceIte]
      have hfactor :
          (n : ℝ)⁻¹ * (2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), translate t f i) -
              3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), translate t f i)) -
          (n : ℝ)⁻¹ * (2 * (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i) -
              3 * (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i)) =
          (n : ℝ)⁻¹ * (2 * ((∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), translate t f i) -
              (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i)) -
            3 * ((∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), translate t f i) -
              (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i))) := by ring
      rw [hfactor, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
      have h2n :
          |(∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), translate t f i) -
            (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i)| ≤ 2 * (t.natAbs : ℝ) * ‖f‖ := by
        have h := abs_sum_Icc_translate_sub_le f t (2 * n)
        simpa [Nat.cast_mul] using h
      have hn1 := abs_sum_Icc_translate_sub_le f t n
      have hcomb :
          |2 * ((∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), translate t f i) -
              (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i)) -
            3 * ((∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), translate t f i) -
              (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i))| ≤ 10 * (t.natAbs : ℝ) * ‖f‖ := by
        calc
          _ ≤ |2 * ((∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), translate t f i) -
                (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i))| +
              |3 * ((∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), translate t f i) -
                (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i))| := abs_sub _ _
          _ = 2 * |(∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), translate t f i) -
                (∑ i ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ)), f i)| +
              3 * |(∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), translate t f i) -
                (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          _ ≤ 2 * (2 * (t.natAbs : ℝ) * ‖f‖) + 3 * (2 * (t.natAbs : ℝ) * ‖f‖) := by linarith
          _ = 10 * (t.natAbs : ℝ) * ‖f‖ := by ring
      calc
        (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (10 * (t.natAbs : ℝ) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (10 * (t.natAbs : ℝ) * ‖f‖) / (n : ℝ) := by ring
    have hupper : Tendsto (fun n : ℕ ↦ (10 * (t.natAbs : ℝ) * ‖f‖) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact squeeze_zero_norm' hbound hupper
  have hdiff_zero' :
      Tendsto (fun n ↦ positivityCounterexampleSeq ((2 : ℝ) • f) n -
        positivityCounterexampleSeq (f + translate t f) n) atTop (𝓝 0) := by
    have hneg := hdiff_zero.neg
    simpa [neg_sub] using hneg
  have heq : positivityCounterexampleMean (f + translate t f) =
      positivityCounterexampleMean ((2 : ℝ) • f) :=
    le_antisymm
      (limsup_le_of_tendsto_sub_zero
        (isCoboundedUnder_positivityCounterexampleSeq (f + translate t f))
        (isBoundedUnder_positivityCounterexampleSeq ((2 : ℝ) • f)) hdiff_zero)
      (limsup_le_of_tendsto_sub_zero
        (isCoboundedUnder_positivityCounterexampleSeq ((2 : ℝ) • f))
        (isBoundedUnder_positivityCounterexampleSeq (f + translate t f)) hdiff_zero')
  rw [heq, positivityCounterexampleMean_smul (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Example 2.4 (b'')** (`banach-ruzsa-v4.tex` lines 191–199):
Positivity of `positivityCounterexampleMean`: if `f ≥ 0`, then
`0 ≤ positivityCounterexampleMean f`. -/
theorem positivityCounterexampleMean_nonneg {f : ℓ^∞(ℤ, ℝ)} (hf : ∀ x : ℤ, 0 ≤ f x) :
    0 ≤ positivityCounterexampleMean f := by
  let S : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else ((n : ℝ)⁻¹) * ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i
  have hS_nonneg : ∀ n : ℕ, 0 ≤ S n := by
    intro n
    dsimp [S]
    split_ifs with hn
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hf i)
  have hS_le : ∀ n : ℕ, S n ≤ ‖f‖ := by
    intro n
    dsimp [S]
    split_ifs with hn
    · exact norm_nonneg f
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i ≤ (n : ℝ) * ‖f‖ := by
        calc
          ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i
              ≤ ∑ _i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖f‖ :=
            Finset.sum_le_sum fun i _ ↦ apply_le_norm f i
          _ = (n : ℝ) * ‖f‖ := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
            rw [hsub, Int.toNat_natCast]
      calc
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ‖f‖ := by field_simp
  have hS_bdd : IsBoundedUnder (· ≤ ·) atTop S :=
    ⟨‖f‖, Filter.eventually_map.mpr (Eventually.of_forall hS_le)⟩
  have hS_cobdd : IsCoboundedUnder (· ≤ ·) atTop S :=
    isCoboundedUnder_le_of_le atTop hS_nonneg
  set α : ℝ := Filter.limsup S atTop
  have hα_nonneg : 0 ≤ α :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall hS_nonneg) hS_bdd
  have h_even_freq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, α - ε < S (2 * n) := by
    intro ε hε
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hnot' : ∀ᶠ n in atTop, S (2 * n) ≤ α - ε := hnot.mono fun _ h ↦ not_lt.mp h
    rw [Filter.eventually_atTop] at hnot'
    obtain ⟨N₀, hN₀⟩ := hnot'
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ m : ℕ, N₁ ≤ m → ‖f‖ / (m : ℝ) ≤ ε / 2 := by
      have htend : Tendsto (fun m : ℕ ↦ ‖f‖ / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hev := htend.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
      rwa [Filter.eventually_atTop] at hev
    have h_all : ∀ᶠ m in atTop, S m ≤ α - ε / 2 := by
      rw [Filter.eventually_atTop]
      refine ⟨max (2 * N₀ + 1) (max N₁ 1), fun m hm ↦ ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hmN1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hmN0 : 2 * N₀ + 1 ≤ m := le_trans (le_max_left _ _) hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : N₀ ≤ k := by omega
        have hSk : S (2 * k) ≤ α - ε := hN₀ k hk
        rw [show k + k = 2 * k by omega]
        linarith
      · have hk : N₀ ≤ k := by omega
        have hSk : S (2 * k) ≤ α - ε := hN₀ k hk
        have hodd : S (2 * k + 1) ≤ S (2 * k) + ‖f‖ / ((2 * k + 1 : ℕ) : ℝ) := by
          have h2k1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
          have hsplit : ∑ i ∈ Finset.Icc (1 : ℤ) ((2 * k + 1 : ℕ) : ℤ), f i =
              (∑ i ∈ Finset.Icc (1 : ℤ) ((2 * k : ℕ) : ℤ), f i) + f ((2 * k + 1 : ℕ) : ℤ) := by
            have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((2 * k : ℕ) : ℤ))
                {((2 * k + 1 : ℕ) : ℤ)} := by
              rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
            have hunion : Finset.Icc (1 : ℤ) ((2 * k : ℕ) : ℤ) ∪ {((2 * k + 1 : ℕ) : ℤ)} =
                Finset.Icc (1 : ℤ) ((2 * k + 1 : ℕ) : ℤ) := by
              ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
            rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          have hsum_2k : ∑ i ∈ Finset.Icc (1 : ℤ) ((2 * k : ℕ) : ℤ), f i =
              ((2 * k : ℕ) : ℝ) * S (2 * k) := by
            by_cases hk0 : k = 0
            · subst hk0; simp [S]
            · have h2k0 : 2 * k ≠ 0 := by omega
              dsimp only [S]
              simp only [h2k0, ↓reduceIte]
              rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h2k0), one_mul]
          have hleft : S (2 * k + 1) =
              ((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * S (2 * k) +
              f ((2 * k + 1 : ℕ) : ℤ) / ((2 * k + 1 : ℕ) : ℝ) := by
            have hne : 2 * k + 1 ≠ 0 := Nat.succ_ne_zero _
            have hSdef : S (2 * k + 1) =
                (((2 * k + 1 : ℕ) : ℝ)⁻¹) *
                  ∑ i ∈ Finset.Icc (1 : ℤ) ((2 * k + 1 : ℕ) : ℤ), f i := by
              dsimp only [S]
              simp only [hne, ↓reduceIte]
            rw [hSdef, hsplit, hsum_2k]
            ring
          have hfrac : ((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one h2k1_pos]
            exact_mod_cast Nat.le_succ (2 * k)
          have hterm1 :
              ((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * S (2 * k) ≤ S (2 * k) := by
            calc
              _ ≤ 1 * S (2 * k) := mul_le_mul_of_nonneg_right hfrac (hS_nonneg (2 * k))
              _ = S (2 * k) := one_mul _
          have hterm2 :
              f ((2 * k + 1 : ℕ) : ℤ) / ((2 * k + 1 : ℕ) : ℝ) ≤
                ‖f‖ / ((2 * k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (apply_le_norm f _) (le_of_lt h2k1_pos)
          linarith
        have herr : ‖f‖ / ((2 * k + 1 : ℕ) : ℝ) ≤ ε / 2 := hN₁ (2 * k + 1) hmN1
        linarith
    have hα_le : α ≤ α - ε / 2 := Filter.limsup_le_of_le hS_cobdd h_all
    linarith
  have hα_le_M : α ≤ positivityCounterexampleMean f := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε7 : 0 < ε / 7 := by linarith
    have h_ev1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    have h_ev2 : ∀ᶠ n : ℕ in atTop, S n < α + ε / 7 :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hS_bdd
    have h_freq := (h_even_freq (ε / 7) hε7).and_eventually (h_ev1.and h_ev2)
    have h_freq_le :
        ∃ᶠ n in atTop, α - ε ≤ positivityCounterexampleSeq f n := by
      refine h_freq.mono fun n hn ↦ ?_
      rcases hn with ⟨h2n, hn1, hSn⟩
      have hn0 : n ≠ 0 := by omega
      have h2n0 : 2 * n ≠ 0 := by omega
      have hseq : positivityCounterexampleSeq f n = 4 * S (2 * n) - 3 * S n := by
        unfold positivityCounterexampleSeq
        dsimp only [S]
        simp only [hn0, h2n0, ↓reduceIte]
        have hcast : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
        rw [hcast]
        push_cast
        field_simp
        ring
      rw [hseq]
      linarith
    have hle : α - ε ≤ positivityCounterexampleMean f :=
      Filter.le_limsup_of_frequently_le h_freq_le
        (isBoundedUnder_positivityCounterexampleSeq f)
    linarith
  exact hα_nonneg.trans hα_le_M

/-- **Example 2.4** (`banach-ruzsa-v4.tex` lines 201–210):
The nonpositive test function `positivityCounterexampleFun` satisfies
`1 / 2 ≤ positivityCounterexampleMean positivityCounterexampleFun`. -/
theorem one_half_le_positivityCounterexampleMean_fun :
    (1 / 2 : ℝ) ≤ positivityCounterexampleMean positivityCounterexampleFun := by
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ positivityCounterexampleSeq positivityCounterexampleFun n := by
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 ^ (2 * max 1 N), ?_, one_half_le_positivityCounterexampleSeq_pow (le_max_left 1 N)⟩
    have h1 : N ≤ 2 * max 1 N := by omega
    exact le_trans h1 (le_of_lt (Nat.lt_two_pow_self))
  exact Filter.le_limsup_of_frequently_le hfreq
    (isBoundedUnder_positivityCounterexampleSeq positivityCounterexampleFun)

/-- **Remark 2.3 & Example 2.4** (`banach-ruzsa-v4.tex` lines 181–210):
`positivityCounterexampleMean` satisfies norming (a), positivity (b''), homogeneity (c), restricted
additivity (d), and subadditivity (e), yet fails monotonicity and is not an upper mean. -/
theorem not_isUpperMean_positivityCounterexampleMean :
    ¬ IsUpperMean positivityCounterexampleMean := by
  intro hM
  have hle : positivityCounterexampleMean positivityCounterexampleFun ≤
      positivityCounterexampleMean (const ℤ 0) :=
    hM.mono fun x ↦ by simpa using positivityCounterexampleFun_nonpos x
  rw [hM.norming 0] at hle
  linarith [one_half_le_positivityCounterexampleMean_fun]

end Papers.arxiv_2511_18064
