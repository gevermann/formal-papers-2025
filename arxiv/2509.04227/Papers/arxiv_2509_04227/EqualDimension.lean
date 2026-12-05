module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.DimensionFormula
public import Papers.arxiv_2509_04227.PeriodicCrossOverlap

/-!
# Equal Dimension and Entropy for Periodic Hole Subshifts

This module proves equality of Hausdorff dimension and topological entropy for periodic hole
subshifts and their single-period concatenated extensions, along with the uncountability-entropy
dichotomy on periodic pairs and general strictly sandwiched sequences.

## Main declarations

* `holeDim_periodicWord_append_eq`,
  `holeEntropy_periodicWord_append_eq`.
* `holeDim_periodicWord_eq_prependWord_of_no_conj_split`,
  `holeDim_periodicWord_eq_prependWord`,
  `holeEntropy_periodicWord_eq_prependWord`,
  `holeEntropy_eq_of_periodic_rectangle`.
* `holeDim_periodicWord_left_eq_prependWord`,
  `holeDim_periodicWord_right_eq_prependWord`,
  `holeEntropy_periodicWord_left_eq_prependWord`,
  `holeEntropy_periodicWord_right_eq_prependWord`.
* `holeEntropy_periodicWord_0_1_eq_zero`,
  `holeEntropy_periodicWord_01_10_eq_zero`,
  `holeEntropy_prependWord_01_10_eq`.
* `uncountable_holeShift_periodicWord_iff_holeEntropy_pos`,
  `toLex_periodicWord_between_of_lt_lt`,
  `holeEntropy_pos_of_uncountable_of_lt_lt`.

## Source correspondence

* `uniquehd.tex`:
  - Line 256 (sharpness witnesses for positive-entropy hypothesis):
    `holeEntropy_periodicWord_0_1_eq_zero`, `holeEntropy_periodicWord_01_10_eq_zero`,
    `holeEntropy_prependWord_01_10_eq`.
  - ,  (lines 258--270, 1070--1077):
    `holeDim_periodicWord_eq_prependWord`, `holeEntropy_periodicWord_eq_prependWord`,
    `holeDim_periodicWord_left_eq_prependWord`, `holeDim_periodicWord_right_eq_prependWord`,
    `holeEntropy_periodicWord_left_eq_prependWord`,
    `holeEntropy_periodicWord_right_eq_prependWord`, `holeEntropy_eq_of_periodic_rectangle`.
  - ,  (lines 1003--1016):
    `holeDim_periodicWord_append_eq`, `holeEntropy_periodicWord_append_eq`.
  -  (lines 1018--1068):
    `holeDim_periodicWord_eq_prependWord_of_no_conj_split`.
  -  `(ii)` auxiliary uncountability-entropy bridge:
    `uncountable_holeShift_periodicWord_iff_holeEntropy_pos`,
    `toLex_periodicWord_between_of_lt_lt`, `holeEntropy_pos_of_uncountable_of_lt_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Basic Entropy-Dimension Bridges and Word-Power / Primitive Helpers -/

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fin2_le_one (i : Fin 2) : i ≤ 1 := by
  fin_cases i <;> decide

private theorem not_toLex_lt_iff {x y : ℕ → Fin 2} : ¬ toLex x < toLex y ↔ toLex y ≤ toLex x :=
  not_lt

private theorem periodicWord_head_eq {w : List (Fin 2)} {d : Fin 2} (hw : ∃ t, w = d :: t) :
    periodicWord w 0 = d := by
  obtain ⟨t, rfl⟩ := hw
  exact periodicWord_apply_of_lt (by simp : 0 < (d :: t : List (Fin 2)).length)

private theorem prependWord_apply_zero {d : Fin 2} {w : List (Fin 2)} {x : ℕ → Fin 2} :
    prependWord (d :: w) x 0 = d := by
  rw [prependWord_apply_of_lt (by simp)]; rfl

private theorem prependWord_apply_one {d e : Fin 2} {w : List (Fin 2)} {x : ℕ → Fin 2} :
    prependWord (d :: e :: w) x 1 = e := by
  rw [prependWord_apply_of_lt (by simp)]; rfl

/-- For `a 0 = 0` and `b 0 = 1`, `holeEntropy a b = holeDim (Real.exp 1) (Real.exp 1) a b`. -/
theorem holeEntropy_eq_holeDim_exp_one {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    holeEntropy a b = holeDim (Real.exp 1) (Real.exp 1) a b := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hent_lt1 : holeEntropy a b < 1 := by
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]
      have h1 : (2 : ℝ) < 1 + 1 + (1 : ℝ) ^ 2 / 2 := by norm_num
      have h2 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    exact (holeEntropy_le_log_two a b).trans_lt hlog2_lt
  have hbase_e : baseInv (Real.exp 1) (Real.exp 1) = fun _ : Fin 2 ↦ (Real.exp 1)⁻¹ := by
    ext i; fin_cases i <;> simp
  have hs_eq : weightedSubshiftDim (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a b) =
      holeEntropy a b := by
    symm
    refine (tendsto_log_weightedPrefixSum_holeShift_eq_zero_iff he1 he1 a b).mp ?_
    have hZ : ∀ n : ℕ, weightedPrefixSum (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a b)
        (holeEntropy a b) n =
        (Real.exp (-holeEntropy a b)) ^ n *
          weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n := fun n ↦ by
      classical
      rw [hbase_e, weightedPrefixSum_def, weightedPrefixSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [wordWeight_const, List.length_ofFn, Real.rpow_zero, mul_one,
        ← Real.exp_neg 1, ← Real.rpow_natCast (Real.exp (-1)) n,
        ← Real.rpow_mul (Real.exp_pos (-1)).le, mul_comm (n : ℝ),
        Real.rpow_mul (Real.exp_pos (-1)).le, Real.rpow_natCast,
        ← Real.exp_mul, neg_one_mul]
    have ht0 : Tendsto (fun n : ℕ ↦
        Real.log (weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n) / (n : ℝ))
        atTop (𝓝 (holeEntropy a b)) :=
      tendsto_log_weightedPrefixSum_div (fun _ ↦ by norm_num) (holeShift_nonempty a b)
        (mapsTo_shift_holeShift a b 1) 0
    have hshift := (tendsto_const_nhds (x := -holeEntropy a b)).add ht0
    rw [neg_add_cancel] at hshift
    refine hshift.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpos1 : 0 < (Real.exp (-holeEntropy a b)) ^ n := pow_pos (Real.exp_pos _) n
    have hpos2 : 0 < weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n :=
      weightedPrefixSum_pos (fun _ ↦ by norm_num) (holeShift_nonempty a b) 0 n
    dsimp only
    rw [hZ n, Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow, Real.log_exp, add_div,
      mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn_ne]
  rw [holeDim_eq_min_one_weightedSubshiftDim he1 he1 ha0 hb0, hs_eq, min_eq_right hent_lt1.le]

private theorem replicate_flatten_mul (m k : ℕ) (p : List (Fin 2)) :
    (List.replicate (m * k) p).flatten =
      (List.replicate m (List.replicate k p).flatten).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, List.replicate_add, List.flatten_append, ih,
      List.replicate_succ, List.flatten_cons]

private theorem exists_primitive_replicate_flatten :
    ∀ n : ℕ, ∀ w : List (Fin 2), w.length ≤ n → w ≠ [] →
      ∃ (k : ℕ) (p : List (Fin 2)), 1 ≤ k ∧ p ≠ [] ∧
        w = (List.replicate k p).flatten ∧
        ∀ m ≥ 2, ∀ z : List (Fin 2), p ≠ (List.replicate m z).flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw_ne
    by_cases hprim : ∀ m ≥ 2, ∀ z : List (Fin 2), w ≠ (List.replicate m z).flatten
    · exact ⟨1, w, le_rfl, hw_ne, by simp, hprim⟩
    · push Not at hprim
      obtain ⟨m, hm2, z, hwmz⟩ := hprim
      have hz_ne : z ≠ [] := fun hz ↦ by
        have hnil : (List.replicate m ([] : List (Fin 2))).flatten = [] := by
          clear hwmz; induction m <;> simp [*]
        rw [hz, hnil] at hwmz
        exact hw_ne hwmz
      have hlen_w : w.length = m * z.length := by
        rw [hwmz, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      have hz_lt : z.length < w.length := by
        have : 0 < z.length := List.length_pos_of_ne_nil hz_ne
        nlinarith
      obtain ⟨k', p, hk'1, hp_ne, hz_eq, hp_prim⟩ :=
        ih z.length (hz_lt.trans_le hlen) z le_rfl hz_ne
      refine ⟨m * k', p, Nat.mul_pos (by omega) hk'1, hp_ne, ?_, hp_prim⟩
      rw [hwmz, hz_eq, replicate_flatten_mul]

/-- Any nonempty list `w` factors as `(List.replicate k p).flatten` with `1 ≤ k`, `p ≠ []`,
and `p` primitive. -/
theorem exists_primitive_power {w : List (Fin 2)} (hw : w ≠ []) :
    ∃ (k : ℕ) (p : List (Fin 2)), 1 ≤ k ∧ p ≠ [] ∧
      w = (List.replicate k p).flatten ∧
      ∀ m ≥ 2, ∀ z : List (Fin 2), p ≠ (List.replicate m z).flatten :=
  exists_primitive_replicate_flatten w.length w le_rfl hw

private theorem holeDim_eval_of_power_left {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u u_prim v : List (Fin 2)} (hu_prim : ∃ t, u_prim = 0 :: t) (hv : ∃ t, v = 1 :: t)
    {k : ℕ} (hk2 : 2 ≤ k) (hu_eq : u = (List.replicate k u_prim).flatten) :
    holeDim q₀ q₁ (periodicWord u) (periodicWord v) =
      holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) := by
  let φ : BinSubst := ⟨u_prim, v, hu_prim, hv⟩
  have ha_pow : φ.evalSeq (prependWord (List.replicate k 0) oneSeq) =
      prependWord u (periodicWord v) := by
    have hrep : φ.evalWord (List.replicate k 0) = (List.replicate k u_prim).flatten := by
      clear hu_eq hk2
      induction k with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ, φ.evalWord_cons, BinSubst.word_zero, ih]
        rfl
    rw [φ.evalSeq_prependWord, φ.evalSeq_oneSeq, hrep, ← hu_eq]
  have hb_pow : φ.evalSeq (prependWord [1] zeroSeq) = prependWord v (periodicWord u) := by
    rw [φ.evalSeq_prependWord, φ.evalSeq_zeroSeq, φ.evalWord_singleton]
    change prependWord φ.w1 (periodicWord φ.w0) = prependWord v (periodicWord u)
    change prependWord v (periodicWord u_prim) = prependWord v (periodicWord u)
    rw [← periodicWord_replicate_flatten (u := u_prim) (k := k) (by omega), ← hu_eq]
  have ha0 : prependWord (List.replicate k (0 : Fin 2)) oneSeq 0 = 0 := by
    rw [prependWord_apply_of_lt (by simp; omega), List.getElem_replicate]
  have ha1 : prependWord (List.replicate k (0 : Fin 2)) oneSeq 1 = 0 := by
    rw [prependWord_apply_of_lt (by simp; omega), List.getElem_replicate]
  have hb0 : prependWord [(1 : Fin 2)] zeroSeq 0 = 1 := by
    rw [prependWord_apply_of_lt (by simp)]; rfl
  have hc : (holeShift (prependWord (List.replicate k 0) oneSeq)
      (prependWord [1] zeroSeq)).Countable := by
    rw [holeShift_eq_zeroSeq_of_zero_zero ha0 ha1 hb0]
    exact countable_holeShift_zeroSeq hb0
  have hent0 := holeEntropy_eq_zero_of_countable_of_zero_one ha0 hb0 hc
  have h1 := holeDim_evalSeq_eq_of_holeEntropy_eq_zero hq₀ hq₁ φ ha0 hb0 hent0
  rw [ha_pow, hb_pow, φ.evalSeq_zeroSeq, φ.evalSeq_oneSeq] at h1
  change holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) =
    holeDim q₀ q₁ (periodicWord u_prim) (periodicWord v) at h1
  rw [← periodicWord_replicate_flatten (u := u_prim) (k := k) (by omega), ← hu_eq] at h1
  exact h1.symm

/-! ### 2. Lemma  and Proposition  -/

/-- For $u_0 \in 0\{0,1\}^*$ and $v_0 \in 1\{0,1\}^*$,
$d_{q_0, q_1}((u_0 v_0)^\infty, (v_0 u_0)^\infty) = d_{q_0, q_1}(u_0^\infty, v_0^\infty)$. -/
theorem holeDim_periodicWord_append_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u₀ v₀ : List (Fin 2)} (hu₀ : ∃ t, u₀ = 0 :: t) (hv₀ : ∃ t, v₀ = 1 :: t) :
    holeDim q₀ q₁ (periodicWord (u₀ ++ v₀)) (periodicWord (v₀ ++ u₀)) =
      holeDim q₀ q₁ (periodicWord u₀) (periodicWord v₀) := by
  let φ : BinSubst := ⟨u₀, v₀, hu₀, hv₀⟩
  have h01 : φ.evalSeq (periodicWord [0, 1]) = periodicWord (u₀ ++ v₀) := by
    rw [φ.evalSeq_periodicWord (by simp), φ.evalWord_cons, φ.evalWord_singleton, φ.word_zero,
      φ.word_one]
  have h10 : φ.evalSeq (periodicWord [1, 0]) = periodicWord (v₀ ++ u₀) := by
    rw [φ.evalSeq_periodicWord (by simp), φ.evalWord_cons, φ.evalWord_singleton, φ.word_zero,
      φ.word_one]
  have hent0 : holeEntropy (periodicWord [0, 1]) (periodicWord [1, 0]) = 0 :=
    holeEntropy_eq_zero_of_countable_of_zero_one rfl rfl countable_holeShift_periodicWord_01_10
  have h := holeDim_evalSeq_eq_of_holeEntropy_eq_zero hq₀ hq₁ φ rfl rfl hent0
  simpa [φ, h01, h10, φ.evalSeq_zeroSeq, φ.evalSeq_oneSeq, φ.word_zero, φ.word_one] using h

/-- For $u_0 \in 0\{0,1\}^*$ and $v_0 \in 1\{0,1\}^*$,
$h(\Omega_{(u_0 v_0)^\infty, (v_0 u_0)^\infty}) = h(\Omega_{u_0^\infty, v_0^\infty})$. -/
theorem holeEntropy_periodicWord_append_eq {u₀ v₀ : List (Fin 2)} (hu₀ : ∃ t, u₀ = 0 :: t)
    (hv₀ : ∃ t, v₀ = 1 :: t) :
    holeEntropy (periodicWord (u₀ ++ v₀)) (periodicWord (v₀ ++ u₀)) =
      holeEntropy (periodicWord u₀) (periodicWord v₀) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hu0 : ∃ t, u₀ ++ v₀ = 0 :: t := by obtain ⟨tu, rfl⟩ := hu₀; exact ⟨tu ++ v₀, rfl⟩
  have hv0 : ∃ t, v₀ ++ u₀ = 1 :: t := by obtain ⟨tv, rfl⟩ := hv₀; exact ⟨tv ++ u₀, rfl⟩
  rw [holeEntropy_eq_holeDim_exp_one (periodicWord_head_eq hu0) (periodicWord_head_eq hv0),
    holeEntropy_eq_holeDim_exp_one (periodicWord_head_eq hu₀) (periodicWord_head_eq hv₀)]
  exact holeDim_periodicWord_append_eq he1 he1 hu₀ hv₀

private theorem doubleBaseSubstBase_subword_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {w v : List (Fin 2)} (hv : v ≠ []) {n k : ℕ} (hn_le : n ≤ v.length)
    (hw : w = prefixList (shift k (periodicWord v)) n) :
    doubleBaseSubstBase q₀ q₁ w ≤ doubleBaseSubstBase q₀ q₁ v := by
  have hinv_pos : ∀ d : Fin 2, 0 < baseInv q₀ q₁ d := baseInv_pos hq₀ hq₁
  have hinv_le1 : ∀ d : Fin 2, baseInv q₀ q₁ d ≤ 1 := fun d ↦ (baseInv_lt_one hq₀ hq₁ d).le
  have hww_pos : 0 < wordWeight (baseInv q₀ q₁) w := wordWeight_pos hinv_pos w
  rw [doubleBaseSubstBase_def, doubleBaseSubstBase_def,
    inv_le_inv₀ hww_pos (wordWeight_pos hinv_pos v)]
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
  let f : Fin n → Fin v.length := fun i ↦ ⟨(k + i.1) % v.length, Nat.mod_lt _ hv_pos⟩
  have hmod_inv : ∀ x : ℕ, x < v.length →
      ((k + x) % v.length + (v.length - k % v.length)) % v.length = x := fun x hx ↦ by
    have hk_eq : k + x + (v.length - k % v.length) =
        (k / v.length + 1) * v.length + x := by
      have h1 := Nat.div_add_mod k v.length
      have h2 : k % v.length < v.length := Nat.mod_lt k hv_pos
      have h3 : k / v.length * v.length + k % v.length = k := by linarith
      linarith [Nat.add_mul (k / v.length) 1 v.length, Nat.sub_add_cancel h2.le]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hk_eq,
      Nat.add_comm ((k / v.length + 1) * v.length), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hx]
  have hf_inj : Injective f := fun i j hij ↦ by
    have hij' : (k + i.1) % v.length = (k + j.1) % v.length := Fin.ext_iff.mp hij
    have hi_inv := hmod_inv i.1 (lt_of_lt_of_le i.2 hn_le)
    have hj_inv := hmod_inv j.1 (lt_of_lt_of_le j.2 hn_le)
    ext; rw [← hi_inv, ← hj_inv, hij']
  have hw_len : w.length = n := by rw [hw, length_prefixList]
  have hww_eq : wordWeight (baseInv q₀ q₁) w = ∏ i : Fin n, baseInv q₀ q₁ (v[(f i).1]) := by
    rw [wordWeight_def, ← List.ofFn_getElem (xs := w.map (baseInv q₀ q₁)), List.prod_ofFn,
      ← Equiv.prod_comp (finCongr (by rw [List.length_map, hw_len] :
        (w.map (baseInv q₀ q₁)).length = n)).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [hw, getElem_prefixList, shift_apply, periodicWord_apply_of_ne_nil hv, f]
  have hwv_eq : wordWeight (baseInv q₀ q₁) v = ∏ j : Fin v.length, baseInv q₀ q₁ (v[j.1]) := by
    rw [wordWeight_def, ← List.ofFn_getElem (xs := v.map (baseInv q₀ q₁)), List.prod_ofFn,
      ← Equiv.prod_comp (finCongr (List.length_map _ :
        (v.map (baseInv q₀ q₁)).length = v.length)).symm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hww_eq, hwv_eq]
  have himg := Finset.prod_image (f := fun j : Fin v.length ↦ baseInv q₀ q₁ v[j.1])
    (g := f) (s := (Finset.univ : Finset (Fin n))) (fun x _ y _ h ↦ hf_inj h)
  rw [← himg]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
    (fun j _ ↦ (hinv_pos _).le) fun j _ _ ↦ hinv_le1 _

private theorem holeDim_prependWord_01_10_anti_bases {Q₀ Q₁ Q'₀ Q'₁ : ℝ}
    (hQ₀ : 1 < Q₀) (hQ₁ : 1 < Q₁) (hQ'₀ : 1 < Q'₀) (hQ'₁ : 1 < Q'₁)
    (hle₀ : Q'₀ ≤ Q₀) (hle₁ : Q'₁ ≤ Q₁) :
    holeDim Q₀ Q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) ≤
      holeDim Q'₀ Q'₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) := by
  rcases le_or_gt Q'₁ (Q'₀ / (Q'₀ - 1)) with hle' | hgt'
  · rw [(holeDim_prependWord_0_oneSeq_1_zeroSeq_of_le hQ'₀ hQ'₁ hle').1]
    exact holeDim_le_one Q₀ Q₁ _ _
  · obtain ⟨hs'_pos, hs'_lt1, hs'_eq, _⟩ :=
      holeDim_prependWord_0_oneSeq_1_zeroSeq_of_gt hQ'₀ hQ'₁ hgt'
    set s' := holeDim Q'₀ Q'₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq)
    have hgt : Q₀ / (Q₀ - 1) < Q₁ := by
      have hsum' : Q'₀⁻¹ + Q'₁⁻¹ < 1 := by
        have h1 : Q'₀ + Q'₁ < Q'₀ * Q'₁ := by
          by_contra! h; exact hgt'.not_ge ((base_overlap_iff hQ'₀).mpr h)
        rw [show Q'₀⁻¹ + Q'₁⁻¹ = (Q'₀ + Q'₁) / (Q'₀ * Q'₁) by
          field_simp [(zero_lt_one.trans hQ'₀).ne', (zero_lt_one.trans hQ'₁).ne']; ring]
        exact (div_lt_one (mul_pos (zero_lt_one.trans hQ'₀) (zero_lt_one.trans hQ'₁))).mpr h1
      have hle_inv : Q₀⁻¹ + Q₁⁻¹ ≤ Q'₀⁻¹ + Q'₁⁻¹ :=
        add_le_add (inv_anti₀ (zero_lt_one.trans hQ'₀) hle₀)
          (inv_anti₀ (zero_lt_one.trans hQ'₁) hle₁)
      by_contra! hle
      have hsum : 1 ≤ Q₀⁻¹ + Q₁⁻¹ := by
        have hov := (base_overlap_iff hQ₀).mp hle
        rw [show Q₀⁻¹ + Q₁⁻¹ = (Q₀ + Q₁) / (Q₀ * Q₁) by
          field_simp [(zero_lt_one.trans hQ₀).ne', (zero_lt_one.trans hQ₁).ne']; ring,
          one_le_div (mul_pos (zero_lt_one.trans hQ₀) (zero_lt_one.trans hQ₁))]
        linarith
      linarith
    obtain ⟨hs_pos, _, hs_eq, _⟩ := holeDim_prependWord_0_oneSeq_1_zeroSeq_of_gt hQ₀ hQ₁ hgt
    set s := holeDim Q₀ Q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq)
    by_contra! hlt
    have hlt_pow0 : Q₀ ^ (-s) < Q'₀ ^ (-s') := by
      have h1 : Q₀ ^ (-s) ≤ Q'₀ ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hQ'₀) hle₀ (neg_nonpos.mpr hs_pos.le)
      have h2 : Q'₀ ^ (-s) < Q'₀ ^ (-s') := Real.rpow_lt_rpow_of_exponent_lt hQ'₀ (by linarith)
      exact h1.trans_lt h2
    have hlt_pow1 : Q₁ ^ (-s) < Q'₁ ^ (-s') := by
      have h1 : Q₁ ^ (-s) ≤ Q'₁ ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hQ'₁) hle₁ (neg_nonpos.mpr hs_pos.le)
      have h2 : Q'₁ ^ (-s) < Q'₁ ^ (-s') := Real.rpow_lt_rpow_of_exponent_lt hQ'₁ (by linarith)
      exact h1.trans_lt h2
    linarith

private theorem holeDim_prependWord_01_10_comm {Q₀ Q₁ : ℝ} (hQ₀ : 1 < Q₀) (hQ₁ : 1 < Q₁) :
    holeDim Q₀ Q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) =
      holeDim Q₁ Q₀ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) := by
  have h := holeDim_flipSeq hQ₀ hQ₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq)
  rw [show flipSeq (prependWord [1] zeroSeq) = prependWord [0] oneSeq from by
      rw [flipSeq_prependWord, flipSeq_zeroSeq]; rfl,
    show flipSeq (prependWord [0] oneSeq) = prependWord [1] zeroSeq from by
      rw [flipSeq_prependWord, flipSeq_oneSeq]; rfl] at h
  exact h.symm

/-- For primitive-compatible periodic words $u \in 01\{0,1\}^*$ and $v \in 10\{0,1\}^*$ with
$(u^\infty, v^\infty) \in W$ and no conjugate split $u = u_1 u_2, v = u_2 u_1$,
$d_{q_0, q_1}(u^\infty, v^\infty) = d_{q_0, q_1}(u v^\infty, v u^\infty)$. -/
theorem holeDim_periodicWord_eq_prependWord_of_no_conj_split {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {u v : List (Fin 2)} (hu01 : ∃ t, u = 0 :: 1 :: t)
    (hv10 : ∃ t, v = 1 :: 0 :: t) (hW : (periodicWord u, periodicWord v) ∈ admissiblePairs)
    (hno_conj : ∀ u₁ u₂ : List (Fin 2), u = u₁ ++ u₂ → v ≠ u₂ ++ u₁) :
    holeDim q₀ q₁ (periodicWord u) (periodicWord v) =
      holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) := by
  have hu_ne : u ≠ [] := by obtain ⟨t, rfl⟩ := hu01; simp
  have hv_ne : v ≠ [] := by obtain ⟨t, rfl⟩ := hv10; simp
  have hu0 : ∃ t, u = 0 :: t := by obtain ⟨t, rfl⟩ := hu01; exact ⟨1 :: t, rfl⟩
  have hv1 : ∃ t, v = 1 :: t := by obtain ⟨t, rfl⟩ := hv10; exact ⟨0 :: t, rfl⟩
  obtain ⟨ku, u_prim, hku1, hu_prim_ne, hu_rep, hu_prim⟩ := exists_primitive_power hu_ne
  obtain ⟨kv, v_prim, hkv1, hv_prim_ne, hv_rep, hv_prim⟩ := exists_primitive_power hv_ne
  by_cases hku2 : 2 ≤ ku
  · have hu_prim0 : ∃ t, u_prim = 0 :: t := by
      obtain ⟨tu, htu⟩ := hu0
      cases u_prim with
      | nil => exact absurd rfl hu_prim_ne
      | cons d t =>
        have hhd : (List.replicate ku (d :: t)).flatten.head? = some d := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ku ≠ 0)
          simp [List.replicate_succ]
        rw [← hu_rep, htu] at hhd
        injection hhd with hd0
        exact ⟨t, by simp [hd0]⟩
    exact holeDim_eval_of_power_left hq₀ hq₁ hu_prim0 hv1 hku2 hu_rep
  · by_cases hkv2 : 2 ≤ kv
    · have hv_prim1 : ∃ t, v_prim = 1 :: t := by
        obtain ⟨tv, htv⟩ := hv1
        cases v_prim with
        | nil => exact absurd rfl hv_prim_ne
        | cons d t =>
          have hhd : (List.replicate kv (d :: t)).flatten.head? = some d := by
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kv ≠ 0)
            simp [List.replicate_succ]
          rw [← hv_rep, htv] at hhd
          injection hhd with hd1
          exact ⟨t, by simp [hd1]⟩
      have hfv_prim0 : ∃ t, v_prim.map flipBit = 0 :: t := by
        obtain ⟨t, rfl⟩ := hv_prim1; exact ⟨t.map flipBit, rfl⟩
      have hfu1 : ∃ t, u.map flipBit = 1 :: t := by
        obtain ⟨t, rfl⟩ := hu0; exact ⟨t.map flipBit, rfl⟩
      have hfv_rep : v.map flipBit = (List.replicate kv (v_prim.map flipBit)).flatten := by
        rw [hv_rep]; clear hv_rep hkv1 hkv2
        induction kv with
        | zero => simp
        | succ m ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, ih]; rfl
      have hflip := holeDim_eval_of_power_left hq₁ hq₀ hfv_prim0 hfu1 hkv2 hfv_rep
      rw [← flipSeq_periodicWord hv_ne, ← flipSeq_periodicWord hu_ne,
        holeDim_flipSeq hq₀ hq₁] at hflip
      have hflip_r : holeDim q₁ q₀ (prependWord (v.map flipBit) (periodicWord (u.map flipBit)))
          (prependWord (u.map flipBit) (periodicWord (v.map flipBit))) =
          holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) := by
        rw [← flipSeq_periodicWord hu_ne, ← flipSeq_periodicWord hv_ne, ← flipSeq_prependWord,
          ← flipSeq_prependWord, holeDim_flipSeq hq₀ hq₁]
      rw [← flipSeq_periodicWord hu_ne, ← flipSeq_periodicWord hv_ne] at hflip_r
      exact hflip.trans hflip_r
    · have hku_eq1 : ku = 1 := by omega
      have hkv_eq1 : kv = 1 := by omega
      rw [hku_eq1, List.replicate_one, List.flatten_singleton] at hu_rep
      rw [hkv_eq1, List.replicate_one, List.flatten_singleton] at hv_rep
      subst hu_rep hv_rep
      have ha0 : periodicWord u 0 = 0 := periodicWord_head_eq hu0
      have hb0 : periodicWord v 0 = 1 := periodicWord_head_eq hv1
      have hle_side : holeDim q₀ q₁ (periodicWord u) (periodicWord v) ≤
          holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) := by
        refine holeDim_mono (holeShift_mono ?_ ?_)
        · conv_lhs => rw [← prependWord_periodicWord u]
          exact (toLex_prependWord_le_iff u).mpr (toLex_lt_of_zero_one ha0 hb0).le
        · conv_rhs => rw [← prependWord_periodicWord v]
          exact (toLex_prependWord_le_iff v).mpr (toLex_lt_of_zero_one ha0 hb0).le
      refine le_antisymm hle_side ?_
      let φ : BinSubst := ⟨u, v, hu0, hv1⟩
      have hφ_uv : φ.evalSeq (prependWord [0] oneSeq) = prependWord u (periodicWord v) := by
        rw [φ.evalSeq_prependWord, φ.evalWord_singleton, φ.word_def, φ.evalSeq_oneSeq]; rfl
      have hφ_vu : φ.evalSeq (prependWord [1] zeroSeq) = prependWord v (periodicWord u) := by
        rw [φ.evalSeq_prependWord, φ.evalWord_singleton, φ.word_def, φ.evalSeq_zeroSeq]; rfl
      have ha0_ext : prependWord [0] oneSeq 0 = 0 := prependWord_apply_zero
      have hb0_ext : prependWord [1] zeroSeq 0 = 1 := prependWord_apply_zero
      let S₀ := holeShift (periodicWord u) (periodicWord v)
      let S := holeShift (prependWord [0] oneSeq) (prependWord [1] zeroSeq)
      have hcov : holeShift (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) ⊆
          S₀ ∪ ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' S) := fun x hx ↦ by
        by_cases hx₀ : x ∈ S₀
        · exact .inl hx₀
        · refine .inr ?_
          have hx' : x ∈ holeShift (φ.evalSeq (prependWord [0] oneSeq))
              (φ.evalSeq (prependWord [1] zeroSeq)) \
              holeShift (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) := by
            rw [hφ_uv, hφ_vu, φ.evalSeq_zeroSeq, φ.evalSeq_oneSeq]
            exact ⟨hx, hx₀⟩
          exact holeShift_evalSeq_sdiff_subset φ ha0_ext hb0_ext hx'
      have hprep_dim : ∀ w : List (Fin 2),
          dimH (doubleBaseEval q₀ q₁ '' (prependWord w '' (φ.evalSeq '' S))) ≤
            dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S)) := fun w ↦ by
        let g : ℝ → ℝ := fun y ↦
          doubleBaseWordEval q₀ q₁ w + wordWeight (baseInv q₀ q₁) w * y
        have hg : Differentiable ℝ g := by fun_prop
        have himg : doubleBaseEval q₀ q₁ '' (prependWord w '' (φ.evalSeq '' S)) =
            g '' (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S)) := by
          rw [← image_comp, ← image_comp (f := g)]
          exact image_congr fun x _ ↦ doubleBaseEval_prependWord hq₀ hq₁ w x
        rw [himg]
        exact hg.differentiableOn.dimH_image_le
      have hdim_max : dimH (doubleBaseEval q₀ q₁ ''
          holeShift (prependWord u (periodicWord v)) (prependWord v (periodicWord u))) ≤
          max (dimH (doubleBaseEval q₀ q₁ '' S₀))
            (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S))) := by
        calc dimH (doubleBaseEval q₀ q₁ ''
              holeShift (prependWord u (periodicWord v)) (prependWord v (periodicWord u)))
            ≤ dimH (doubleBaseEval q₀ q₁ ''
                (S₀ ∪ ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' S))) :=
              dimH_mono (image_mono hcov)
          _ = max (dimH (doubleBaseEval q₀ q₁ '' S₀))
                (dimH (doubleBaseEval q₀ q₁ ''
                  ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' S))) := by
              rw [image_union, dimH_union]
          _ = max (dimH (doubleBaseEval q₀ q₁ '' S₀))
                (⨆ w : List (Fin 2),
                  dimH (doubleBaseEval q₀ q₁ '' (prependWord w '' (φ.evalSeq '' S)))) := by
              rw [image_iUnion, dimH_iUnion]
          _ ≤ max (dimH (doubleBaseEval q₀ q₁ '' S₀))
                (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S))) :=
              max_le_max le_rfl (iSup_le hprep_dim)
      have hreal_max : holeDim q₀ q₁ (prependWord u (periodicWord v))
          (prependWord v (periodicWord u)) ≤
          max (holeDim q₀ q₁ (periodicWord u) (periodicWord v))
            (holeDim (doubleBaseSubstBase q₀ q₁ u) (doubleBaseSubstBase q₀ q₁ v)
              (prependWord [0] oneSeq) (prependWord [1] zeroSeq)) := by
        have h1 := ENNReal.toReal_mono (max_ne_top (dimH_real_ne_top _) (dimH_real_ne_top _))
          hdim_max
        rw [ENNReal.toReal_max (dimH_real_ne_top _) (dimH_real_ne_top _), ← holeDim_def,
          ← holeDim_def] at h1
        exact h1.trans (max_le_max le_rfl (toReal_dimH_image_evalSeq_le_holeDim hq₀ hq₁ φ _ _))
      refine hreal_max.trans (max_le le_rfl ?_)
      rcases le_or_gt (sInf (doubleBaseEval q₀ q₁ '' holeCyl (periodicWord u) (periodicWord v) [1]))
          (sSup (doubleBaseEval q₀ q₁ '' holeCyl (periodicWord u) (periodicWord v) [0])) with
          hgap_le | hgap_lt
      · have hdim1 : holeDim q₀ q₁ (periodicWord u) (periodicWord v) = 1 := by
          rw [holeDim_def, image_doubleBaseEval_holeShift_eq_Icc hq₀ hq₁ ha0 hb0 hgap_le,
            dimH_Icc_zero_inv_sub_one hq₁, ENNReal.toReal_one]
        rw [hdim1]
        exact holeDim_le_one _ _ _ _
      · obtain ⟨n, m, ψ, hn1, hn_le_v, hm1, hm_le_u, hw0, hw1, ⟨kv₀, hkv₀⟩, ⟨ku₀, hku₀⟩,
          hrange_sub⟩ := exists_cross_overlap_subst_of_no_conj_split hu01 hv10 hW hu_prim hv_prim
            hno_conj
        have hψ_w0 : ψ.w0 ≠ [] := by simpa [ψ.word_def] using ψ.word_ne_nil 0
        have hψ_w1 : ψ.w1 ≠ [] := by simpa [ψ.word_def] using ψ.word_ne_nil 1
        have hslope_ne0 : doubleBaseSubstSlope q₀ q₁ ψ.w0 ψ.w1 ≠ 0 := by
          have hz_mem : ψ.evalSeq zeroSeq ∈ holeCyl (periodicWord u) (periodicWord v) [0] :=
            mem_holeCyl_singleton_iff.mpr ⟨hrange_sub ⟨zeroSeq, rfl⟩, by
              rw [ψ.evalSeq_zeroSeq, hw0, periodicWord_apply_of_lt (by simp; omega),
                getElem_prefixList]; exact ha0⟩
          have ho_mem : ψ.evalSeq oneSeq ∈ holeCyl (periodicWord u) (periodicWord v) [1] :=
            mem_holeCyl_singleton_iff.mpr ⟨hrange_sub ⟨oneSeq, rfl⟩, by
              rw [ψ.evalSeq_oneSeq, hw1, periodicWord_apply_of_lt (by simp; omega),
                getElem_prefixList]; exact hb0⟩
          have hz_le : doubleBaseEval q₀ q₁ (ψ.evalSeq zeroSeq) ≤
              sSup (doubleBaseEval q₀ q₁ '' holeCyl (periodicWord u) (periodicWord v) [0]) :=
            (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ _ _).2 ⟨_, hz_mem, rfl⟩
          have ho_ge :
              sInf (doubleBaseEval q₀ q₁ '' holeCyl (periodicWord u) (periodicWord v) [1]) ≤
              doubleBaseEval q₀ q₁ (ψ.evalSeq oneSeq) :=
            (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ _ _).2 ⟨_, ho_mem, rfl⟩
          have hlt_eval : doubleBaseEval q₀ q₁ (ψ.evalSeq zeroSeq) <
              doubleBaseEval q₀ q₁ (ψ.evalSeq oneSeq) := hz_le.trans_lt (hgap_lt.trans_le ho_ge)
          have hψ_step : ∀ x : ℕ → Fin 2,
              ψ.evalSeq x = prependWord (if x 0 = 0 then ψ.w0 else ψ.w1) (ψ.evalSeq (shift 1 x)) :=
            fun x ↦ by
              conv_lhs => rw [← prependWord_prefixList_shift x 1, ψ.evalSeq_prependWord]
              rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
              · simp [hx0, prefixList_succ, BinSubst.word_zero]
              · simp [hx0, prefixList_succ, BinSubst.word_one]
          have hz_eq := doubleBaseEval_subst_eq hq₀ hq₁ hψ_w0 hψ_w1 hψ_step zeroSeq
          have ho_eq := doubleBaseEval_subst_eq hq₀ hq₁ hψ_w0 hψ_w1 hψ_step oneSeq
          intro hslope0
          rw [hz_eq, ho_eq, hslope0, zero_mul, zero_mul] at hlt_eval
          exact lt_irrefl _ hlt_eval
        have himg_dim :
            holeDim (doubleBaseSubstBase q₀ q₁ ψ.w0) (doubleBaseSubstBase q₀ q₁ ψ.w1)
              (prependWord [0] oneSeq) (prependWord [1] zeroSeq) ≤
              holeDim q₀ q₁ (periodicWord u) (periodicWord v) := by
          have hψ_step : ∀ x : ℕ → Fin 2,
              ψ.evalSeq x = prependWord (if x 0 = 0 then ψ.w0 else ψ.w1) (ψ.evalSeq (shift 1 x)) :=
            fun x ↦ by
              conv_lhs => rw [← prependWord_prefixList_shift x 1, ψ.evalSeq_prependWord]
              rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
              · simp [hx0, prefixList_succ, BinSubst.word_zero]
              · simp [hx0, prefixList_succ, BinSubst.word_one]
          have hdim_eq := dimH_image_doubleBaseEval_subst_eq hq₀ hq₁ hψ_w0 hψ_w1 hslope_ne0
            hψ_step univ
          rw [image_univ, ← holeShift_prependWord_0_oneSeq_1_zeroSeq] at hdim_eq
          have hsub_dim : dimH (doubleBaseEval q₀ q₁ '' range ψ.evalSeq) ≤
              dimH (doubleBaseEval q₀ q₁ '' holeShift (periodicWord u) (periodicWord v)) :=
            dimH_mono (image_mono hrange_sub)
          rw [holeDim_def, holeDim_def]
          exact ENNReal.toReal_mono (dimH_real_ne_top _) (hdim_eq.symm.trans_le hsub_dim)
        have hQ'_le : doubleBaseSubstBase q₀ q₁ ψ.w0 ≤ doubleBaseSubstBase q₀ q₁ v ∧
            doubleBaseSubstBase q₀ q₁ ψ.w1 ≤ doubleBaseSubstBase q₀ q₁ u :=
          ⟨doubleBaseSubstBase_subword_le hq₀ hq₁ hv_ne hn_le_v hkv₀,
           doubleBaseSubstBase_subword_le hq₀ hq₁ hu_ne hm_le_u hku₀⟩
        have hQ0 : 1 < doubleBaseSubstBase q₀ q₁ u := one_lt_doubleBaseSubstBase hq₀ hq₁ hu_ne
        have hQ1 : 1 < doubleBaseSubstBase q₀ q₁ v := one_lt_doubleBaseSubstBase hq₀ hq₁ hv_ne
        have hQ'0 : 1 < doubleBaseSubstBase q₀ q₁ ψ.w0 := one_lt_doubleBaseSubstBase hq₀ hq₁ hψ_w0
        have hQ'1 : 1 < doubleBaseSubstBase q₀ q₁ ψ.w1 := one_lt_doubleBaseSubstBase hq₀ hq₁ hψ_w1
        calc holeDim (doubleBaseSubstBase q₀ q₁ u) (doubleBaseSubstBase q₀ q₁ v)
              (prependWord [0] oneSeq) (prependWord [1] zeroSeq)
            = holeDim (doubleBaseSubstBase q₀ q₁ v) (doubleBaseSubstBase q₀ q₁ u)
                (prependWord [0] oneSeq) (prependWord [1] zeroSeq) :=
              holeDim_prependWord_01_10_comm hQ0 hQ1
          _ ≤ holeDim (doubleBaseSubstBase q₀ q₁ ψ.w0) (doubleBaseSubstBase q₀ q₁ ψ.w1)
                (prependWord [0] oneSeq) (prependWord [1] zeroSeq) :=
              holeDim_prependWord_01_10_anti_bases hQ1 hQ0 hQ'0 hQ'1 hQ'_le.1 hQ'_le.2
          _ ≤ holeDim q₀ q₁ (periodicWord u) (periodicWord v) := himg_dim

/-! ### 3. Main Equal-Dimension Theorem, One-Sided Formulas, and Sharpness Witnesses -/

private theorem eq_01_of_pos_holeEntropy_periodic {u v : List (Fin 2)}
    (hu0 : ∃ t, u = 0 :: t) (hv1 : ∃ t, v = 1 :: t)
    (hent : 0 < holeEntropy (periodicWord u) (periodicWord v)) :
    (∃ t, u = 0 :: 1 :: t) ∧ (∃ t, v = 1 :: 0 :: t) := by
  have ha0 : periodicWord u 0 = 0 := periodicWord_head_eq hu0
  have hb0 : periodicWord v 0 = 1 := periodicWord_head_eq hv1
  constructor
  · obtain ⟨t, rfl⟩ := hu0
    cases t with
    | nil =>
      exfalso
      rw [periodicWord_singleton_zero, holeEntropy_eq_zero_of_countable_of_zero_one rfl hb0
        (countable_holeShift_zeroSeq hb0)] at hent
      exact lt_irrefl _ hent
    | cons d t' =>
      rcases fin2_eq_zero_or_one d with rfl | rfl
      · exfalso
        have ha1 : periodicWord (0 :: 0 :: t') 1 = 0 :=
          periodicWord_apply_of_lt (by simp : 1 < (0 :: 0 :: t' : List (Fin 2)).length)
        have hc : (holeShift (periodicWord (0 :: 0 :: t')) (periodicWord v)).Countable := by
          rw [holeShift_eq_zeroSeq_of_zero_zero ha0 ha1 hb0]; exact countable_holeShift_zeroSeq hb0
        rw [holeEntropy_eq_zero_of_countable_of_zero_one ha0 hb0 hc] at hent
        exact lt_irrefl _ hent
      · exact ⟨t', rfl⟩
  · obtain ⟨t, rfl⟩ := hv1
    cases t with
    | nil =>
      exfalso
      rw [periodicWord_singleton_one, holeEntropy_eq_zero_of_countable_of_zero_one ha0 rfl
        (countable_holeShift_oneSeq ha0)] at hent
      exact lt_irrefl _ hent
    | cons d t' =>
      rcases fin2_eq_zero_or_one d with rfl | rfl
      · exact ⟨t', rfl⟩
      · exfalso
        have hb1 : periodicWord (1 :: 1 :: t') 1 = 1 :=
          periodicWord_apply_of_lt (by simp : 1 < (1 :: 1 :: t' : List (Fin 2)).length)
        have hc : (holeShift (periodicWord u) (periodicWord (1 :: 1 :: t'))).Countable := by
          rw [holeShift_eq_oneSeq_of_one_one ha0 hb0 hb1]; exact countable_holeShift_oneSeq ha0
        rw [holeEntropy_eq_zero_of_countable_of_zero_one ha0 hb0 hc] at hent
        exact lt_irrefl _ hent

private theorem holeDim_periodicWord_eq_prependWord_aux :
    ∀ n : ℕ, ∀ {q₀ q₁ : ℝ}, 1 < q₀ → 1 < q₁ →
      ∀ {u v : List (Fin 2)}, u.length + v.length ≤ n →
        (∃ t, u = 0 :: t) → (∃ t, v = 1 :: t) →
        0 < holeEntropy (periodicWord u) (periodicWord v) →
        holeDim q₀ q₁ (periodicWord u) (periodicWord v) =
          holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q₀ q₁ hq₀ hq₁ u v hlen hu0 hv1 hent
    obtain ⟨u', v', hu'_pref, hv'_pref, hu'0, hv'1, hW', hchain_eq, hsub1, hsub2⟩ :=
      exists_prefix_holeShift_chain hu0 hv1
    have hu'_le : u'.length ≤ u.length := hu'_pref.length_le
    have hv'_le : v'.length ≤ v.length := hv'_pref.length_le
    have hent' : 0 < holeEntropy (periodicWord u') (periodicWord v') := by
      rwa [holeEntropy_def, hchain_eq, ← holeEntropy_def]
    by_cases hlt_len : u'.length + v'.length < u.length + v.length
    · have ih_uv := ih (u'.length + v'.length) (hlt_len.trans_le hlen) hq₀ hq₁ le_rfl hu'0 hv'1
        hent'
      have hdim_eq' : holeDim q₀ q₁ (periodicWord u') (periodicWord v') =
          holeDim q₀ q₁ (periodicWord u) (periodicWord v) := by
        rw [holeDim_def, holeDim_def, hchain_eq]
      have hle1 : holeDim q₀ q₁ (periodicWord u) (periodicWord v) ≤
          holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) :=
        holeDim_mono hsub1
      have hle2 : holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) ≤
          holeDim q₀ q₁ (prependWord u' (periodicWord v')) (prependWord v' (periodicWord u')) :=
        holeDim_mono hsub2
      linarith
    · have hu'_eq : u' = u := hu'_pref.eq_of_length_le (by omega)
      have hv'_eq : v' = v := hv'_pref.eq_of_length_le (by omega)
      have hW : (periodicWord u, periodicWord v) ∈ admissiblePairs := by
        rwa [← hu'_eq, ← hv'_eq]
      by_cases hconj : ∃ u₁ u₂ : List (Fin 2), u = u₁ ++ u₂ ∧ v = u₂ ++ u₁
      · obtain ⟨u₁, u₂, rfl, rfl⟩ := hconj
        have hu₁_ne : u₁ ≠ [] := by
          rintro rfl
          obtain ⟨tu, htu⟩ := hu0
          obtain ⟨tv, htv⟩ := hv1
          have h0 : u₂.head? = some 0 := by rw [List.nil_append] at htu; simp [htu]
          have h1 : u₂.head? = some 1 := by rw [List.append_nil] at htv; simp [htv]
          cases h0.symm.trans h1
        have hu₂_ne : u₂ ≠ [] := by
          rintro rfl
          obtain ⟨tu, htu⟩ := hu0
          obtain ⟨tv, htv⟩ := hv1
          have h0 : u₁.head? = some 0 := by rw [List.append_nil] at htu; simp [htu]
          have h1 : u₁.head? = some 1 := by rw [List.nil_append] at htv; simp [htv]
          cases h0.symm.trans h1
        have hu₁_0 : ∃ t, u₁ = 0 :: t := by
          cases u₁ with
          | nil => exact absurd rfl hu₁_ne
          | cons d t =>
            obtain ⟨tu, htu⟩ := hu0
            rw [List.cons_append] at htu
            injection htu with hd _; exact ⟨t, by simp [hd]⟩
        have hu₂_1 : ∃ t, u₂ = 1 :: t := by
          cases u₂ with
          | nil => exact absurd rfl hu₂_ne
          | cons d t =>
            obtain ⟨tv, htv⟩ := hv1
            rw [List.cons_append] at htv
            injection htv with hd _; exact ⟨t, by simp [hd]⟩
        have hlt_sub : u₁.length + u₂.length < (u₁ ++ u₂).length + (u₂ ++ u₁).length := by
          simp; have := List.length_pos_of_ne_nil hu₁_ne; omega
        have hent_sub : 0 < holeEntropy (periodicWord u₁) (periodicWord u₂) := by
          rwa [← holeEntropy_periodicWord_append_eq hu₁_0 hu₂_1]
        have ih_sub := ih (u₁.length + u₂.length) (hlt_sub.trans_le hlen) hq₀ hq₁ le_rfl hu₁_0 hu₂_1
          hent_sub
        obtain ⟨hc1, hc2, hc3⟩ := holeShift_append_chain hu₁_0 hu₂_1
        have hdim_eq1 : holeDim q₀ q₁ (periodicWord u₁) (periodicWord u₂) =
            holeDim q₀ q₁ (periodicWord (u₁ ++ u₂)) (periodicWord (u₂ ++ u₁)) :=
          (holeDim_periodicWord_append_eq hq₀ hq₁ hu₁_0 hu₂_1).symm
        have hle2 := holeDim_mono (q₀ := q₀) (q₁ := q₁) hc2
        have hle3 := holeDim_mono (q₀ := q₀) (q₁ := q₁) hc3
        linarith
      · push Not at hconj
        obtain ⟨hu01, hv10⟩ := eq_01_of_pos_holeEntropy_periodic hu0 hv1 hent
        exact holeDim_periodicWord_eq_prependWord_of_no_conj_split hq₀ hq₁ hu01 hv10 hW hconj

/-- **Equal-dimension formula for positive-entropy periodic hole subshifts**:
for $u \in 0\{0,1\}^*$, $v \in 1\{0,1\}^*$, $h(\Omega_{u^\infty, v^\infty}) > 0$, and
$1 < q_0, q_1$,
$d_{q_0, q_1}(u^\infty, v^\infty) = d_{q_0, q_1}(u v^\infty, v u^\infty)$. -/
theorem holeDim_periodicWord_eq_prependWord {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u v : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t) (hv1 : ∃ t, v = 1 :: t)
    (hent : 0 < holeEntropy (periodicWord u) (periodicWord v)) :
    holeDim q₀ q₁ (periodicWord u) (periodicWord v) =
      holeDim q₀ q₁ (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) :=
  holeDim_periodicWord_eq_prependWord_aux (u.length + v.length) hq₀ hq₁ le_rfl hu0 hv1 hent

/-- **Equal-entropy formula for positive-entropy periodic hole subshifts**:
for $u \in 0\{0,1\}^*$, $v \in 1\{0,1\}^*$, and $h(\Omega_{u^\infty, v^\infty}) > 0$,
$h(\Omega_{u^\infty, v^\infty}) = h(\Omega_{u v^\infty, v u^\infty})$. -/
theorem holeEntropy_periodicWord_eq_prependWord {u v : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t)
    (hv1 : ∃ t, v = 1 :: t) (hent : 0 < holeEntropy (periodicWord u) (periodicWord v)) :
    holeEntropy (periodicWord u) (periodicWord v) =
      holeEntropy (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have huv0 : prependWord u (periodicWord v) 0 = 0 := by
    obtain ⟨t, rfl⟩ := hu0; exact prependWord_apply_zero
  have hvu0 : prependWord v (periodicWord u) 0 = 1 := by
    obtain ⟨t, rfl⟩ := hv1; exact prependWord_apply_zero
  rw [holeEntropy_eq_holeDim_exp_one (periodicWord_head_eq hu0) (periodicWord_head_eq hv1),
    holeEntropy_eq_holeDim_exp_one huv0 hvu0]
  exact holeDim_periodicWord_eq_prependWord he1 he1 hu0 hv1 hent

/-- **Rectangle constancy of dimension and entropy** between $(u^\infty, v^\infty)$ and
$(u v^\infty, v u^\infty)$ when $h(\Omega_{u^\infty, v^\infty}) > 0$. -/
theorem holeEntropy_eq_of_periodic_rectangle {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u v : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t) (hv1 : ∃ t, v = 1 :: t)
    (hent : 0 < holeEntropy (periodicWord u) (periodicWord v))
    {a b : ℕ → Fin 2} (ha_lo : toLex (periodicWord u) ≤ toLex a)
    (ha_hi : toLex a ≤ toLex (prependWord u (periodicWord v)))
    (hb_lo : toLex (prependWord v (periodicWord u)) ≤ toLex b)
    (hb_hi : toLex b ≤ toLex (periodicWord v)) :
    holeDim q₀ q₁ a b = holeDim q₀ q₁ (periodicWord u) (periodicWord v) ∧
      holeEntropy a b = holeEntropy (periodicWord u) (periodicWord v) := by
  have hdim_eq := holeDim_periodicWord_eq_prependWord hq₀ hq₁ hu0 hv1 hent
  have hent_eq := holeEntropy_periodicWord_eq_prependWord hu0 hv1 hent
  have hsub1 : holeShift (periodicWord u) (periodicWord v) ⊆ holeShift a b :=
    holeShift_mono ha_lo hb_hi
  have hsub2 : holeShift a b ⊆
      holeShift (prependWord u (periodicWord v)) (prependWord v (periodicWord u)) :=
    holeShift_mono ha_hi hb_lo
  exact ⟨le_antisymm ((holeDim_mono hsub2).trans_eq hdim_eq.symm) (holeDim_mono hsub1),
    le_antisymm ((holeEntropy_mono hsub2).trans_eq hent_eq.symm) (holeEntropy_mono hsub1)⟩

/-- **One-sided equal-dimension formula (left)**: for $u \in 0\{0,1\}^*$,
$\mathbf{b} \in 1\{0,1\}^\infty$, and $1 < q_0, q_1$,
$d_{q_0, q_1}(u^\infty, \mathbf{b}) = d_{q_0, q_1}(u\mathbf{b}, \mathbf{b})$. -/
theorem holeDim_periodicWord_left_eq_prependWord {q₀ q₁ : ℝ} (_hq₀ : 1 < q₀) (_hq₁ : 1 < q₁)
    {u : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t) {b : ℕ → Fin 2} (hb0 : b 0 = 1) :
    holeDim q₀ q₁ (periodicWord u) b = holeDim q₀ q₁ (prependWord u b) b := by
  have hsub1 : holeShift (periodicWord u) b ⊆ holeShift (prependWord u b) b :=
    holeShift_periodicWord_subset_prependWord_left hu0 hb0
  have hsdiff_cnt : (holeShift (prependWord u b) b \ holeShift (periodicWord u) b).Countable := by
    refine Countable.mono (holeShift_prependWord_sdiff_periodicWord_subset_left hu0 hb0) ?_
    exact countable_iUnion fun _ ↦ countable_singleton _
  have hdim_le : dimH (doubleBaseEval q₀ q₁ '' holeShift (prependWord u b) b) ≤
      dimH (doubleBaseEval q₀ q₁ '' holeShift (periodicWord u) b) := by
    have hcov : holeShift (prependWord u b) b ⊆
        holeShift (periodicWord u) b ∪
          (holeShift (prependWord u b) b \ holeShift (periodicWord u) b) :=
      fun x hx ↦ by
        by_cases hx0 : x ∈ holeShift (periodicWord u) b
        · exact .inl hx0
        · exact .inr ⟨hx, hx0⟩
    calc dimH (doubleBaseEval q₀ q₁ '' holeShift (prependWord u b) b)
        ≤ dimH (doubleBaseEval q₀ q₁ '' (holeShift (periodicWord u) b ∪
            (holeShift (prependWord u b) b \ holeShift (periodicWord u) b))) :=
          dimH_mono (image_mono hcov)
      _ = max (dimH (doubleBaseEval q₀ q₁ '' holeShift (periodicWord u) b))
            (dimH (doubleBaseEval q₀ q₁ ''
              (holeShift (prependWord u b) b \ holeShift (periodicWord u) b))) := by
          rw [image_union, dimH_union]
      _ = dimH (doubleBaseEval q₀ q₁ '' holeShift (periodicWord u) b) := by
          rw [(hsdiff_cnt.image _).dimH_zero]; exact max_eq_left zero_le
  exact le_antisymm (holeDim_mono hsub1)
    (by rw [holeDim_def, holeDim_def]; exact ENNReal.toReal_mono (dimH_real_ne_top _) hdim_le)

/-- **One-sided equal-dimension formula (right)**: for $\mathbf{a} \in 0\{0,1\}^\infty$,
$v \in 1\{0,1\}^*$, and $1 < q_0, q_1$,
$d_{q_0, q_1}(\mathbf{a}, v^\infty) = d_{q_0, q_1}(\mathbf{a}, v\mathbf{a})$. -/
theorem holeDim_periodicWord_right_eq_prependWord {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a : ℕ → Fin 2} (ha0 : a 0 = 0) {v : List (Fin 2)} (hv1 : ∃ t, v = 1 :: t) :
    holeDim q₀ q₁ a (periodicWord v) = holeDim q₀ q₁ a (prependWord v a) := by
  have hv_ne : v ≠ [] := by obtain ⟨t, rfl⟩ := hv1; simp
  have hfv0 : ∃ t, v.map flipBit = 0 :: t := by
    obtain ⟨t, rfl⟩ := hv1; exact ⟨t.map flipBit, rfl⟩
  have hfa1 : flipSeq a 0 = 1 := by simp [ha0]
  rw [← holeDim_flipSeq hq₀ hq₁, flipSeq_periodicWord hv_ne,
    holeDim_periodicWord_left_eq_prependWord hq₁ hq₀ hfv0 hfa1, ← flipSeq_prependWord,
    holeDim_flipSeq hq₀ hq₁]

/-- **One-sided equal-entropy formula (left)**: for $u \in 0\{0,1\}^*$ and
$\mathbf{b} \in 1\{0,1\}^\infty$, $h(\Omega_{u^\infty, \mathbf{b}}) =
h(\Omega_{u\mathbf{b}, \mathbf{b}})$. -/
theorem holeEntropy_periodicWord_left_eq_prependWord {u : List (Fin 2)} (hu0 : ∃ t, u = 0 :: t)
    {b : ℕ → Fin 2} (hb0 : b 0 = 1) :
    holeEntropy (periodicWord u) b = holeEntropy (prependWord u b) b := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hub0 : prependWord u b 0 = 0 := by obtain ⟨t, rfl⟩ := hu0; exact prependWord_apply_zero
  rw [holeEntropy_eq_holeDim_exp_one (periodicWord_head_eq hu0) hb0,
    holeEntropy_eq_holeDim_exp_one hub0 hb0]
  exact holeDim_periodicWord_left_eq_prependWord he1 he1 hu0 hb0

/-- **One-sided equal-entropy formula (right)**: for $\mathbf{a} \in 0\{0,1\}^\infty$ and
$v \in 1\{0,1\}^*$, $h(\Omega_{\mathbf{a}, v^\infty}) = h(\Omega_{\mathbf{a}, v\mathbf{a}})$. -/
theorem holeEntropy_periodicWord_right_eq_prependWord {a : ℕ → Fin 2} (ha0 : a 0 = 0)
    {v : List (Fin 2)} (hv1 : ∃ t, v = 1 :: t) :
    holeEntropy a (periodicWord v) = holeEntropy a (prependWord v a) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hva0 : prependWord v a 0 = 1 := by obtain ⟨t, rfl⟩ := hv1; exact prependWord_apply_zero
  rw [holeEntropy_eq_holeDim_exp_one ha0 (periodicWord_head_eq hv1),
    holeEntropy_eq_holeDim_exp_one ha0 hva0]
  exact holeDim_periodicWord_right_eq_prependWord he1 he1 ha0 hv1

/-- Sharpness witness 1: $h(\Omega_{0^\infty, 1^\infty}) = 0$, whereas
$h(\Omega_{01^\infty, 10^\infty}) = \log 2 > 0$. -/
theorem holeEntropy_periodicWord_0_1_eq_zero :
    holeEntropy (periodicWord [0]) (periodicWord [1]) = 0 := by
  rw [periodicWord_singleton_zero, periodicWord_singleton_one, holeEntropy_zeroSeq_oneSeq]

/-- Sharpness witness 2a: $h(\Omega_{(01)^\infty, (10)^\infty}) = 0$. -/
theorem holeEntropy_periodicWord_01_10_eq_zero :
    holeEntropy (periodicWord [0, 1]) (periodicWord [1, 0]) = 0 :=
  holeEntropy_eq_zero_of_countable_of_zero_one rfl rfl countable_holeShift_periodicWord_01_10

/-- Sharpness witness 2b: $h(\Omega_{01(10)^\infty, 10(01)^\infty}) = \frac{1}{2} \log 2 > 0$. -/
theorem holeEntropy_prependWord_01_10_eq :
    holeEntropy (prependWord [0, 1] (periodicWord [1, 0]))
      (prependWord [1, 0] (periodicWord [0, 1])) = Real.log 2 / 2 := by
  set a := prependWord [0, 1] (periodicWord [1, 0])
  set b := prependWord [1, 0] (periodicWord [0, 1])
  have ha0 : a 0 = 0 := prependWord_apply_zero
  have hb0 : b 0 = 1 := prependWord_apply_zero
  have ha1 : a 1 = 1 := prependWord_apply_one
  have hb1 : b 1 = 0 := prependWord_apply_one
  have ha2 : a 2 = 1 := by
    dsimp [a]; rw [prependWord_apply_of_le (by simp)]; exact periodicWord_head_eq ⟨[0], rfl⟩
  have hb2 : b 2 = 0 := by
    dsimp [b]; rw [prependWord_apply_of_le (by simp)]; exact periodicWord_head_eq ⟨[1], rfl⟩
  have hsh2_a : shift 2 a = periodicWord [1, 0] := shift_length_prependWord [0, 1] _
  have hsh2_b : shift 2 b = periodicWord [0, 1] := shift_length_prependWord [1, 0] _
  have h01_lt_a : toLex (periodicWord [0, 1]) < toLex a :=
    toLex_lt_of_prefix_eq (k := 2)
      (fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [ha0]; rfl
        · rw [ha1]; rfl)
      (by
        have h01_2 : periodicWord [0, 1] 2 = 0 := by
          rw [periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ [])]; rfl
        rw [h01_2, ha2]; decide)
  have hb_eq_flip : b = flipSeq a := by
    have h1 := (flipSeq_prependWord [0, 1] (periodicWord [1, 0])).symm
    rw [show ([0, 1] : List (Fin 2)).map flipBit = [1, 0] by decide,
      flipSeq_periodicWord (by simp : ([1, 0] : List (Fin 2)) ≠ []),
      show ([1, 0] : List (Fin 2)).map flipBit = [0, 1] by decide] at h1
    exact h1
  have ha_mem : a ∈ holeShift a b := by
    rw [mem_holeShift_iff_le_or_le]
    intro n
    rcases n with _ | _ | k
    · left; rw [shift_zero]
    · right
      refine (toLex_lt_of_prefix_eq (k := 1)
        (fun j hj ↦ by
          obtain rfl : j = 0 := by omega
          rw [shift_apply, add_zero, ha1, hb0])
        (by
          rw [shift_apply, ha2, hb1]; decide)).le
    · have hsh_k : shift (k + 2) a = shift k (periodicWord [1, 0]) := by
        rw [add_comm k 2, shift_add, hsh2_a]
      rw [hsh_k]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have heq_k : shift k (periodicWord [1, 0]) = periodicWord [1, 0] := by
          conv_lhs => rw [← Nat.div_add_mod' k 2, hk, add_zero]
          exact shift_mul_length_periodicWord [1, 0] (k / 2)
        right; rw [heq_k]
        exact (toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · rw [hb0]; rfl
          · rw [hb1]; rfl) (by
            have h10_2 : periodicWord [1, 0] 2 = 1 := by
              rw [periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ [])]; rfl
            rw [hb2, h10_2]; decide)).le
      · have heq_k : shift k (periodicWord [1, 0]) = periodicWord [0, 1] := by
          ext m
          rw [shift_apply, periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ []),
            periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ [])]
          have hmod : (k + m) % 2 = (1 + m) % 2 := by
            rw [Nat.add_mod, hk]; simp
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm
          · have h1m : (1 + m) % 2 = 1 := by omega
            have hkm : (k + m) % 2 = 1 := by omega
            simp [hm, hkm]
          · have h1m : (1 + m) % 2 = 0 := by omega
            have hkm : (k + m) % 2 = 0 := by omega
            simp [hm, hkm]
        left; rw [heq_k]; exact h01_lt_a.le
  have hb_mem : b ∈ holeShift a b := by
    have ha_mem' : a ∈ holeShift (flipSeq b) (flipSeq a) := by
      simpa only [hb_eq_flip, flipSeq_flipSeq] using ha_mem
    simpa only [hb_eq_flip, flipSeq_flipSeq] using mem_holeShift_flipSeq_iff.mpr ha_mem'
  have hW : (a, b) ∈ admissiblePairs := ⟨ha0, hb0, ha_mem, hb_mem⟩
  have heval_formula : ∀ {r : ℝ}, 1 < r →
      doubleBaseEval r r a = (r ^ 2 + r - 1) / (r ^ 2 * (r ^ 2 - 1)) ∧
      doubleBaseEval r r b = (r ^ 3 - r + 1) / (r ^ 2 * (r ^ 2 - 1)) := by
    intro r hr1
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hr2_ne : r ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hr1 two_ne_zero)).ne'
    have h01 : doubleBaseEval r r (periodicWord [0, 1]) = 1 / (r ^ 2 - 1) := by
      have hstep := doubleBaseEval_prependWord hr1 hr1 [0, 1] (periodicWord [0, 1])
      rw [prependWord_periodicWord] at hstep
      simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
        Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one, wordWeight_cons,
        wordWeight_nil, mul_one, baseInv_zero, baseInv_one] at hstep
      field_simp at hstep ⊢; linarith
    have h10 : doubleBaseEval r r (periodicWord [1, 0]) = r / (r ^ 2 - 1) := by
      have hstep := doubleBaseEval_prependWord hr1 hr1 [1, 0] (periodicWord [1, 0])
      rw [prependWord_periodicWord] at hstep
      simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
        Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one, wordWeight_cons,
        wordWeight_nil, mul_one, baseInv_zero, baseInv_one] at hstep
      field_simp at hstep ⊢; linarith
    refine ⟨?_, ?_⟩
    · rw [show a = prependWord [0, 1] (periodicWord [1, 0]) from rfl,
        doubleBaseEval_prependWord hr1 hr1, h10]
      simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
        Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one, wordWeight_cons,
        wordWeight_nil, mul_one, baseInv_zero, baseInv_one]
      field_simp; ring
    · rw [show b = prependWord [1, 0] (periodicWord [0, 1]) from rfl,
        doubleBaseEval_prependWord hr1 hr1, h01]
      simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
        Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one, wordWeight_cons,
        wordWeight_nil, mul_one, baseInv_zero, baseInv_one]
      field_simp; ring
  set β := Real.sqrt 2
  have hβ1 : 1 < β := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hβ_sq : β ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have heval_β : doubleBaseEval β β a = doubleBaseEval β β b := by
    obtain ⟨ha_ev, hb_ev⟩ := heval_formula hβ1
    rw [ha_ev, hb_ev]
    have hnum : β ^ 2 + β - 1 = β ^ 3 - β + 1 := by
      calc β ^ 2 + β - 1 = 2 + β - 1 := by rw [hβ_sq]
        _ = 2 * β - β + 1 := by ring
        _ = β ^ 2 * β - β + 1 := by rw [hβ_sq]
        _ = β ^ 3 - β + 1 := by ring
    rw [hnum]
  have hroot_le : kneadingEqualBaseMaxRoot a b ≤ β := by
    have hgr := (holeEntropy_and_holeDim_of_exists_eq hβ1 hβ1 hW ⟨β, hβ1, heval_β⟩).2.2.1
    by_contra! hgt
    set β' := kneadingEqualBaseMaxRoot a b
    have hβ'1 : 1 < β' := hβ1.trans hgt
    have hβ'_sq : 2 < β' ^ 2 := by
      have : β ^ 2 < β' ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg 2) (by norm_num)
      linarith
    obtain ⟨ha_ev', hb_ev'⟩ := heval_formula hβ'1
    have hpos_den : 0 < β' ^ 2 * (β' ^ 2 - 1) :=
      mul_pos (by positivity) (by linarith)
    have hlt_ev' : doubleBaseEval β' β' a < doubleBaseEval β' β' b := by
      rw [ha_ev', hb_ev', div_lt_div_iff_of_pos_right hpos_den]
      have hfac : (β' ^ 3 - β' + 1) - (β' ^ 2 + β' - 1) = (β' - 1) * (β' ^ 2 - 2) := by ring
      have hpos : 0 < (β' - 1) * (β' ^ 2 - 2) :=
        mul_pos (sub_pos.mpr hβ'1) (by linarith)
      linarith
    exact hlt_ev'.ne hgr.1.2
  have hmax_eq : kneadingEqualBaseMaxRoot a b = β :=
    le_antisymm hroot_le
      ((holeEntropy_and_holeDim_of_exists_eq hβ1 hβ1 hW ⟨β, hβ1, heval_β⟩).2.2.1.2 ⟨hβ1, heval_β⟩)
  rw [holeEntropy_eq_log_maxRoot hW, hmax_eq, Real.log_sqrt zero_le_two]

/-! ### 4. Uncountability-to-Entropy Dichotomy for Periodic and Sandwiched Pairs -/

private theorem uncountable_holeShift_periodicWord_imp_holeEntropy_pos_aux :
    ∀ n : ℕ, ∀ {u v : List (Fin 2)}, u.length + v.length ≤ n →
      (∃ t, u = 0 :: t) → (∃ t, v = 1 :: t) →
      ¬ (holeShift (periodicWord u) (periodicWord v)).Countable →
      0 < holeEntropy (periodicWord u) (periodicWord v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen hu0 hv1 hunc
    have ha0 : periodicWord u 0 = 0 := periodicWord_head_eq hu0
    have hb0 : periodicWord v 0 = 1 := periodicWord_head_eq hv1
    obtain ⟨u', v', hu'_pref, hv'_pref, hu'0, hv'1, hW', hchain_eq, _, _⟩ :=
      exists_prefix_holeShift_chain hu0 hv1
    have hu'_le : u'.length ≤ u.length := hu'_pref.length_le
    have hv'_le : v'.length ≤ v.length := hv'_pref.length_le
    by_cases hlt_len : u'.length + v'.length < u.length + v.length
    · have hunc' : ¬ (holeShift (periodicWord u') (periodicWord v')).Countable := by
        rwa [hchain_eq]
      have hent' := ih (u'.length + v'.length) (hlt_len.trans_le hlen) le_rfl hu'0 hv'1 hunc'
      rwa [holeEntropy_def, ← hchain_eq, ← holeEntropy_def]
    · have hu'_eq : u' = u := hu'_pref.eq_of_length_le (by omega)
      have hv'_eq : v' = v := hv'_pref.eq_of_length_le (by omega)
      have hW : (periodicWord u, periodicWord v) ∈ admissiblePairs := by
        rwa [← hu'_eq, ← hv'_eq]
      have hu01 : ∃ t, u = 0 :: 1 :: t := by
        obtain ⟨t, rfl⟩ := hu0
        cases t with
        | nil =>
          exfalso; apply hunc
          rw [periodicWord_singleton_zero]; exact countable_holeShift_zeroSeq hb0
        | cons d t' =>
          rcases fin2_eq_zero_or_one d with rfl | rfl
          · exfalso; apply hunc
            have ha1 : periodicWord (0 :: 0 :: t') 1 = 0 :=
              periodicWord_apply_of_lt (by simp : 1 < (0 :: 0 :: t' : List (Fin 2)).length)
            rw [holeShift_eq_zeroSeq_of_zero_zero ha0 ha1 hb0]
            exact countable_holeShift_zeroSeq hb0
          · exact ⟨t', rfl⟩
      have hv10 : ∃ t, v = 1 :: 0 :: t := by
        obtain ⟨t, rfl⟩ := hv1
        cases t with
        | nil =>
          exfalso; apply hunc
          rw [periodicWord_singleton_one]; exact countable_holeShift_oneSeq ha0
        | cons d t' =>
          rcases fin2_eq_zero_or_one d with rfl | rfl
          · exact ⟨t', rfl⟩
          · exfalso; apply hunc
            have hb1 : periodicWord (1 :: 1 :: t') 1 = 1 :=
              periodicWord_apply_of_lt (by simp : 1 < (1 :: 1 :: t' : List (Fin 2)).length)
            rw [holeShift_eq_oneSeq_of_one_one ha0 hb0 hb1]
            exact countable_holeShift_oneSeq ha0
      have hu_ne : u ≠ [] := by obtain ⟨t, rfl⟩ := hu0; simp
      have hv_ne : v ≠ [] := by obtain ⟨t, rfl⟩ := hv1; simp
      obtain ⟨ku, u_prim, hku1, hu_prim_ne, hu_rep, hu_prim⟩ := exists_primitive_power hu_ne
      obtain ⟨kv, v_prim, hkv1, hv_prim_ne, hv_rep, hv_prim⟩ := exists_primitive_power hv_ne
      by_cases hku2 : 2 ≤ ku
      · have hu_prim0 : ∃ t, u_prim = 0 :: t := by
          obtain ⟨tu, htu⟩ := hu0
          cases u_prim with
          | nil => exact absurd rfl hu_prim_ne
          | cons d t =>
            have hhd : (List.replicate ku (d :: t)).flatten.head? = some d := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ku ≠ 0)
              simp [List.replicate_succ]
            rw [← hu_rep, htu] at hhd; injection hhd with hd0; exact ⟨t, by simp [hd0]⟩
        have hlen_lt : u_prim.length + v.length < u.length + v.length := by
          have : u.length = ku * u_prim.length := by
            rw [hu_rep, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
          have : 0 < u_prim.length := List.length_pos_of_ne_nil hu_prim_ne
          nlinarith
        have hper_eq : periodicWord u = periodicWord u_prim := by
          rw [hu_rep, periodicWord_replicate_flatten (by omega)]
        rw [hper_eq] at hunc ⊢
        exact ih (u_prim.length + v.length) (hlen_lt.trans_le hlen) le_rfl hu_prim0 hv1 hunc
      · by_cases hkv2 : 2 ≤ kv
        · have hv_prim1 : ∃ t, v_prim = 1 :: t := by
            obtain ⟨tv, htv⟩ := hv1
            cases v_prim with
            | nil => exact absurd rfl hv_prim_ne
            | cons d t =>
              have hhd : (List.replicate kv (d :: t)).flatten.head? = some d := by
                obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kv ≠ 0)
                simp [List.replicate_succ]
              rw [← hv_rep, htv] at hhd; injection hhd with hd1; exact ⟨t, by simp [hd1]⟩
          have hlen_lt : u.length + v_prim.length < u.length + v.length := by
            have : v.length = kv * v_prim.length := by
              rw [hv_rep, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
            have : 0 < v_prim.length := List.length_pos_of_ne_nil hv_prim_ne
            nlinarith
          have hper_eq : periodicWord v = periodicWord v_prim := by
            rw [hv_rep, periodicWord_replicate_flatten (by omega)]
          rw [hper_eq] at hunc ⊢
          exact ih (u.length + v_prim.length) (hlen_lt.trans_le hlen) le_rfl hu0 hv_prim1 hunc
        · have hku_eq1 : ku = 1 := by omega
          have hkv_eq1 : kv = 1 := by omega
          rw [hku_eq1, List.replicate_one, List.flatten_singleton] at hu_rep
          rw [hkv_eq1, List.replicate_one, List.flatten_singleton] at hv_rep
          subst hu_rep hv_rep
          by_cases hconj : ∃ u₁ u₂ : List (Fin 2), u = u₁ ++ u₂ ∧ v = u₂ ++ u₁
          · obtain ⟨u₁, u₂, rfl, rfl⟩ := hconj
            have hu₁_ne : u₁ ≠ [] := by
              rintro rfl
              obtain ⟨tu, htu⟩ := hu0
              obtain ⟨tv, htv⟩ := hv1
              have h0 : u₂.head? = some 0 := by rw [List.nil_append] at htu; simp [htu]
              have h1 : u₂.head? = some 1 := by rw [List.append_nil] at htv; simp [htv]
              cases h0.symm.trans h1
            have hu₂_ne : u₂ ≠ [] := by
              rintro rfl
              obtain ⟨tu, htu⟩ := hu0
              obtain ⟨tv, htv⟩ := hv1
              have h0 : u₁.head? = some 0 := by rw [List.append_nil] at htu; simp [htu]
              have h1 : u₁.head? = some 1 := by rw [List.nil_append] at htv; simp [htv]
              cases h0.symm.trans h1
            have hu₁_0 : ∃ t, u₁ = 0 :: t := by
              cases u₁ with
              | nil => exact absurd rfl hu₁_ne
              | cons d t =>
                obtain ⟨tu, htu⟩ := hu0; rw [List.cons_append] at htu
                injection htu with hd _; exact ⟨t, by simp [hd]⟩
            have hu₂_1 : ∃ t, u₂ = 1 :: t := by
              cases u₂ with
              | nil => exact absurd rfl hu₂_ne
              | cons d t =>
                obtain ⟨tv, htv⟩ := hv1; rw [List.cons_append] at htv
                injection htv with hd _; exact ⟨t, by simp [hd]⟩
            have hlt_sub : u₁.length + u₂.length < (u₁ ++ u₂).length + (u₂ ++ u₁).length := by
              simp; have := List.length_pos_of_ne_nil hu₁_ne; omega
            let φ : BinSubst := ⟨u₁, u₂, hu₁_0, hu₂_1⟩
            have h01 : φ.evalSeq (periodicWord [0, 1]) = periodicWord (u₁ ++ u₂) := by
              rw [φ.evalSeq_periodicWord (by simp), φ.evalWord_cons, φ.evalWord_singleton,
                φ.word_zero, φ.word_one]
            have h10 : φ.evalSeq (periodicWord [1, 0]) = periodicWord (u₂ ++ u₁) := by
              rw [φ.evalSeq_periodicWord (by simp), φ.evalWord_cons, φ.evalWord_singleton,
                φ.word_zero, φ.word_one]
            have hdiff_cnt : (holeShift (periodicWord (u₁ ++ u₂)) (periodicWord (u₂ ++ u₁)) \
                holeShift (periodicWord u₁) (periodicWord u₂)).Countable := by
              have hcov : holeShift (periodicWord (u₁ ++ u₂)) (periodicWord (u₂ ++ u₁)) \
                  holeShift (periodicWord u₁) (periodicWord u₂) ⊆
                  ⋃ w : List (Fin 2), prependWord w ''
                    (φ.evalSeq '' holeShift (periodicWord [0, 1]) (periodicWord [1, 0])) := by
                have hs := holeShift_evalSeq_sdiff_subset φ
                  (a := periodicWord [0, 1]) (b := periodicWord [1, 0]) rfl rfl
                simpa [h01, h10, φ.evalSeq_zeroSeq, φ.evalSeq_oneSeq, φ.word_zero, φ.word_one]
                  using hs
              refine Countable.mono hcov (countable_iUnion fun w ↦ ?_)
              exact ((countable_holeShift_periodicWord_01_10.image _).image _)
            have hunc_sub : ¬ (holeShift (periodicWord u₁) (periodicWord u₂)).Countable := by
              intro hc_sub
              apply hunc
              refine Countable.mono (fun x hx ↦ ?_) (hc_sub.union hdiff_cnt)
              by_cases hx_sub : x ∈ holeShift (periodicWord u₁) (periodicWord u₂)
              · exact .inl hx_sub
              · exact .inr ⟨hx, hx_sub⟩
            have hent_sub := ih (u₁.length + u₂.length) (hlt_sub.trans_le hlen) le_rfl hu₁_0 hu₂_1
              hunc_sub
            exact hent_sub.trans_le
              (holeEntropy_mono (holeShift_append_chain hu₁_0 hu₂_1).1)
          · push Not at hconj
            obtain ⟨n', m', ψ, hn1, _, hm1, _, hw0, hw1, _, _, hrange_sub⟩ :=
              exists_cross_overlap_subst_of_no_conj_split hu01 hv10 hW hu_prim hv_prim hconj
            have hψ_w0 : ψ.w0 ≠ [] := by simpa [ψ.word_def] using ψ.word_ne_nil 0
            have hψ_w1 : ψ.w1 ≠ [] := by simpa [ψ.word_def] using ψ.word_ne_nil 1
            have h3 : (1 : ℝ) < 3 := by norm_num
            have hq'₀ : 1 < doubleBaseSubstBase 3 3 ψ.w0 := one_lt_doubleBaseSubstBase h3 h3 hψ_w0
            have hq'₁ : 1 < doubleBaseSubstBase 3 3 ψ.w1 := one_lt_doubleBaseSubstBase h3 h3 hψ_w1
            have hslope_ne0 : doubleBaseSubstSlope 3 3 ψ.w0 ψ.w1 ≠ 0 := by
              have hψ0 : ψ.evalSeq zeroSeq 0 = 0 := by
                rw [ψ.evalSeq_zeroSeq, hw0, periodicWord_apply_of_lt (by simp; omega),
                  getElem_prefixList]; exact ha0
              have hψ1 : ψ.evalSeq oneSeq 0 = 1 := by
                rw [ψ.evalSeq_oneSeq, hw1, periodicWord_apply_of_lt (by simp; omega),
                  getElem_prefixList]; exact hb0
              have h0_le : doubleBaseEval 3 3 (ψ.evalSeq zeroSeq) ≤ 1 / 6 := by
                rw [doubleBaseEval_eq_step h3 h3, hψ0]
                simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
                have hle_b := doubleBaseEval_le h3 h3 (shift 1 (ψ.evalSeq zeroSeq))
                nlinarith
              have h1_ge : 1 / 3 ≤ doubleBaseEval 3 3 (ψ.evalSeq oneSeq) := by
                rw [doubleBaseEval_eq_step h3 h3, hψ1]
                simp only [Fin.val_one, Nat.cast_one, baseVal_one]
                have hnn := doubleBaseEval_nonneg h3 h3 (shift 1 (ψ.evalSeq oneSeq))
                nlinarith
              have hψ_step : ∀ x : ℕ → Fin 2,
                  ψ.evalSeq x =
                    prependWord (if x 0 = 0 then ψ.w0 else ψ.w1) (ψ.evalSeq (shift 1 x)) :=
                fun x ↦ by
                  conv_lhs => rw [← prependWord_prefixList_shift x 1, ψ.evalSeq_prependWord]
                  rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
                  · simp [hx0, prefixList_succ, BinSubst.word_zero]
                  · simp [hx0, prefixList_succ, BinSubst.word_one]
              have hz_eq := doubleBaseEval_subst_eq h3 h3 hψ_w0 hψ_w1 hψ_step zeroSeq
              have ho_eq := doubleBaseEval_subst_eq h3 h3 hψ_w0 hψ_w1 hψ_step oneSeq
              intro hslope0
              rw [hz_eq, hslope0, zero_mul, add_zero] at h0_le
              rw [ho_eq, hslope0, zero_mul, add_zero] at h1_ge
              linarith
            have hdim_pos_sub : 0 < holeDim (doubleBaseSubstBase 3 3 ψ.w0)
                (doubleBaseSubstBase 3 3 ψ.w1) (prependWord [0] oneSeq) (prependWord [1] zeroSeq) :=
              holeDim_prependWord_0_oneSeq_1_zeroSeq_pos hq'₀ hq'₁
            have hψ_step : ∀ x : ℕ → Fin 2,
                ψ.evalSeq x =
                  prependWord (if x 0 = 0 then ψ.w0 else ψ.w1) (ψ.evalSeq (shift 1 x)) :=
              fun x ↦ by
                conv_lhs => rw [← prependWord_prefixList_shift x 1, ψ.evalSeq_prependWord]
                rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
                · simp [hx0, prefixList_succ, BinSubst.word_zero]
                · simp [hx0, prefixList_succ, BinSubst.word_one]
            have hdim_eq := dimH_image_doubleBaseEval_subst_eq h3 h3 hψ_w0 hψ_w1 hslope_ne0
              hψ_step univ
            rw [image_univ, ← holeShift_prependWord_0_oneSeq_1_zeroSeq] at hdim_eq
            have hdim_le : holeDim (doubleBaseSubstBase 3 3 ψ.w0) (doubleBaseSubstBase 3 3 ψ.w1)
                (prependWord [0] oneSeq) (prependWord [1] zeroSeq) ≤
                holeDim 3 3 (periodicWord u) (periodicWord v) := by
              rw [holeDim_def, holeDim_def]
              exact ENNReal.toReal_mono (dimH_real_ne_top _)
                (hdim_eq.symm.trans_le (dimH_mono (image_mono hrange_sub)))
            have hdim_pos : 0 < holeDim 3 3 (periodicWord u) (periodicWord v) :=
              hdim_pos_sub.trans_le hdim_le
            by_contra! hent0
            have hent_eq0 : holeEntropy (periodicWord u) (periodicWord v) = 0 :=
              le_antisymm hent0 (holeEntropy_nonneg _ _)
            exact hdim_pos.ne'
              ((holeDim_eq_zero_iff_holeEntropy_eq_zero h3 h3 hW).mpr hent_eq0)

/-- **Uncountability-entropy dichotomy on periodic hole subshifts**: for $u \in 0\{0,1\}^*$ and
$v \in 1\{0,1\}^*$, $\Omega_{u^\infty, v^\infty}$ is uncountable if and only if
$h(\Omega_{u^\infty, v^\infty}) > 0$. -/
theorem uncountable_holeShift_periodicWord_iff_holeEntropy_pos {u v : List (Fin 2)}
    (hu0 : ∃ t, u = 0 :: t) (hv1 : ∃ t, v = 1 :: t) :
    ¬ (holeShift (periodicWord u) (periodicWord v)).Countable ↔
      0 < holeEntropy (periodicWord u) (periodicWord v) := by
  refine ⟨fun hunc ↦
    uncountable_holeShift_periodicWord_imp_holeEntropy_pos_aux (u.length + v.length)
    le_rfl hu0 hv1 hunc, fun hent hc ↦ ?_⟩
  have hent0 := holeEntropy_eq_zero_of_countable_of_zero_one
    (periodicWord_head_eq hu0) (periodicWord_head_eq hv1) hc
  linarith

/-- For any strictly sandwiched sequence `toLex x < toLex y < toLex z`, there exists a prefix
length `M ≥ 1` such that `periodicWord (prefixList y M)` also strictly lies between `x` and `z`. -/
theorem toLex_periodicWord_between_of_lt_lt {x y z : ℕ → Fin 2} (hxy : toLex x < toLex y)
    (hyz : toLex y < toLex z) :
    ∃ M ≥ 1, toLex x < toLex (periodicWord (prefixList y M)) ∧
      toLex (periodicWord (prefixList y M)) < toLex z := by
  obtain ⟨k, hk_pre, hk_lt⟩ : ∃ k : ℕ, (∀ j < k, x j = y j) ∧ x k < y k := hxy
  obtain ⟨r, hr_pre, hr_lt⟩ : ∃ r : ℕ, (∀ j < r, y j = z j) ∧ y r < z r := hyz
  let M := max k r + 1
  have hM1 : 1 ≤ M := by omega
  have hpre_eq : ∀ j < M, periodicWord (prefixList y M) j = y j := fun j hj ↦ by
    rw [periodicWord_apply_of_lt (by simpa [M] using hj), getElem_prefixList]
  refine ⟨M, hM1, ?_, ?_⟩
  · exact toLex_lt_of_prefix_eq (k := k)
      (fun j hj ↦ (hk_pre j hj).trans (hpre_eq j (by omega)).symm)
      (by rwa [hpre_eq k (by omega)])
  · exact toLex_lt_of_prefix_eq (k := r)
      (fun j hj ↦ (hpre_eq j (by omega)).trans (hr_pre j hj))
      (by rwa [hpre_eq r (by omega)])

private theorem holeEntropy_pos_of_lt_zero_oneSeq (a : ℕ → Fin 2) {b : ℕ → Fin 2}
    (hb : toLex b < toLex (prependWord [0] oneSeq)) :
    0 < holeEntropy a b := by
  have hb0 : b 0 = 0 := by
    have hle : b 0 ≤ prependWord [(0 : Fin 2)] oneSeq 0 :=
      Pi.apply_le_of_toLex hb.le fun _ hj ↦ (Nat.not_lt_zero _ hj).elim
    rw [prependWord_apply_zero] at hle
    exact le_antisymm hle (Fin.zero_le _)
  have hex0 : ∃ k ≥ 1, b k = 0 := by
    by_contra! hall
    have hge : toLex (prependWord [0] oneSeq) ≤ toLex b := by
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨k, hk_pre, hk_lt⟩ : ∃ k : ℕ, (∀ j < k, b j = prependWord [0] oneSeq j) ∧
          b k < prependWord [0] oneSeq k := hlt
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [hb0, prependWord_apply_zero] at hk_lt; exact absurd hk_lt (by decide)
      · have h1 := hall k (Nat.pos_of_ne_zero hk0)
        rw [prependWord_apply_of_le (by simp; omega), oneSeq_apply] at hk_lt
        omega
    exact hb.not_ge hge
  classical
  let m := Nat.find hex0
  have hm_spec := Nat.find_spec hex0
  have hm1 : 1 ≤ m := hm_spec.1
  have hbm0 : b m = 0 := hm_spec.2
  have hbm_ones : ∀ j, 1 ≤ j → j < m → b j = 1 := fun j hj1 hjm ↦ by
    by_contra hne
    have hj0 : b j = 0 := by omega
    exact Nat.find_min hex0 hjm ⟨hj1, hj0⟩
  let φ : BinSubst :=
    { w0 := 0 :: List.replicate m 1
      w1 := [1]
      hw0 := ⟨List.replicate m 1, rfl⟩
      hw1 := ⟨[], rfl⟩ }
  have hrange : range φ.evalSeq ⊆ holeShift a b := by
    have hshift_decomp : ∀ r : ℕ, ∀ c : ℕ → Fin 2,
        (shift r (φ.evalSeq c) 0 = 1) ∨
        (∀ j < m + 1, shift r (φ.evalSeq c) j = if j = 0 then 0 else 1) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro c
        rcases fin2_eq_zero_or_one (c 0) with hc0 | hc1
        · have hev :
              φ.evalSeq c = prependWord (0 :: List.replicate m 1) (φ.evalSeq (shift 1 c)) := by
            conv_lhs => rw [← prependWord_prefixList_shift c 1, φ.evalSeq_prependWord]
            rw [show prefixList c 1 = [0] by simp [prefixList_succ, hc0],
              BinSubst.evalWord_singleton, BinSubst.word_zero]
          rcases eq_or_ne r 0 with rfl | hr0
          · right; intro j hj
            rw [shift_zero, hev]
            rcases eq_or_ne j 0 with rfl | hj0
            · rw [prependWord_apply_zero]; rfl
            · rw [prependWord_apply_of_lt (by simp; omega)]
              rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨j', rfl⟩
              simp [List.getElem_replicate]
          · rcases lt_or_ge r (m + 1) with hr_lt | hr_ge
            · left
              rw [shift_apply, add_zero, hev, prependWord_apply_of_lt (by simp; omega)]
              rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', rfl⟩
              simp [List.getElem_replicate]
            · have heq : shift r (φ.evalSeq c) =
                  shift (r - (m + 1)) (φ.evalSeq (shift 1 c)) := by
                rw [hev, shift_prependWord_of_le (by simp; omega)]
                simp
              rw [heq]; exact ih (r - (m + 1)) (by omega) (shift 1 c)
        · have hev : φ.evalSeq c = prependWord [1] (φ.evalSeq (shift 1 c)) := by
            conv_lhs => rw [← prependWord_prefixList_shift c 1, φ.evalSeq_prependWord]
            rw [show prefixList c 1 = [1] by simp [prefixList_succ, hc1],
              BinSubst.evalWord_singleton, BinSubst.word_one]
          rcases eq_or_ne r 0 with rfl | hr0
          · left; rw [shift_zero, hev, prependWord_apply_zero]
          · have heq : shift r (φ.evalSeq c) = shift (r - 1) (φ.evalSeq (shift 1 c)) := by
              rw [hev, shift_prependWord_of_le (by simp; omega)]
              simp
            rw [heq]; exact ih (r - 1) (by omega) (shift 1 c)
    rintro _ ⟨c, rfl⟩
    rw [mem_holeShift_iff_le_or_le]
    intro r
    right
    rcases hshift_decomp r c with h1 | hpat
    · exact (toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
        (by rw [hb0, h1]; decide)).le
    · refine (toLex_lt_of_prefix_eq (k := m) (fun j hj ↦ ?_) ?_).le
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [hb0, hpat 0 (by omega)]; rfl
        · rw [hbm_ones j (Nat.pos_of_ne_zero hj0) hj, hpat j (by omega)]; simp [hj0]
      · rw [hbm0, hpat m (by omega)]; simp [show m ≠ 0 by omega]
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hw0_ne : φ.w0 ≠ [] := by simp [φ]
  have hw1_ne : φ.w1 ≠ [] := by simp [φ]
  have hq'₀ : 1 < doubleBaseSubstBase 2 2 φ.w0 := one_lt_doubleBaseSubstBase h2 h2 hw0_ne
  have hq'₁ : 1 < doubleBaseSubstBase 2 2 φ.w1 := one_lt_doubleBaseSubstBase h2 h2 hw1_ne
  have hslope_ne0 : doubleBaseSubstSlope 2 2 φ.w0 φ.w1 ≠ 0 := by
    have h0_le : doubleBaseEval 2 2 (φ.evalSeq zeroSeq) ≤ 1 / 2 := by
      have h00 : φ.evalSeq zeroSeq 0 = 0 := by
        rw [φ.evalSeq_zeroSeq, periodicWord_apply_of_lt (by simp [φ])]
        rfl
      rw [doubleBaseEval_eq_step h2 h2, h00]
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
      have hle_b := doubleBaseEval_le h2 h2 (shift 1 (φ.evalSeq zeroSeq))
      nlinarith
    have h1_eq : doubleBaseEval 2 2 (φ.evalSeq oneSeq) = 1 := by
      have h1_seq : φ.evalSeq oneSeq = oneSeq := by
        rw [φ.evalSeq_oneSeq, show φ.w1 = [1] from rfl, periodicWord_singleton_one]
      have h1_val : doubleBaseEval 2 2 oneSeq = 1 := by
        have hstep := doubleBaseEval_eq_step h2 h2 oneSeq
        rw [shift_oneSeq, oneSeq_apply, Fin.val_one, Nat.cast_one, baseVal_one] at hstep
        linarith
      rw [h1_seq, h1_val]
    have hφ_step : ∀ x : ℕ → Fin 2,
        φ.evalSeq x = prependWord (if x 0 = 0 then φ.w0 else φ.w1) (φ.evalSeq (shift 1 x)) :=
      fun x ↦ by
        conv_lhs => rw [← prependWord_prefixList_shift x 1, φ.evalSeq_prependWord]
        rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
        · simp [hx0, prefixList_succ, BinSubst.word_zero]
        · simp [hx0, prefixList_succ, BinSubst.word_one]
    have hz_eq := doubleBaseEval_subst_eq h2 h2 hw0_ne hw1_ne hφ_step zeroSeq
    have ho_eq := doubleBaseEval_subst_eq h2 h2 hw0_ne hw1_ne hφ_step oneSeq
    intro hslope0
    rw [hz_eq, hslope0, zero_mul, add_zero] at h0_le
    rw [ho_eq, hslope0, zero_mul, add_zero] at h1_eq
    linarith
  have hdim_pos_sub : 0 < holeDim (doubleBaseSubstBase 2 2 φ.w0)
      (doubleBaseSubstBase 2 2 φ.w1) (prependWord [0] oneSeq) (prependWord [1] zeroSeq) :=
    holeDim_prependWord_0_oneSeq_1_zeroSeq_pos hq'₀ hq'₁
  have hφ_step : ∀ x : ℕ → Fin 2,
      φ.evalSeq x = prependWord (if x 0 = 0 then φ.w0 else φ.w1) (φ.evalSeq (shift 1 x)) :=
    fun x ↦ by
      conv_lhs => rw [← prependWord_prefixList_shift x 1, φ.evalSeq_prependWord]
      rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
      · simp [hx0, prefixList_succ, BinSubst.word_zero]
      · simp [hx0, prefixList_succ, BinSubst.word_one]
  have hdim_eq := dimH_image_doubleBaseEval_subst_eq h2 h2 hw0_ne hw1_ne hslope_ne0
    hφ_step univ
  rw [image_univ, ← holeShift_prependWord_0_oneSeq_1_zeroSeq] at hdim_eq
  have hdim_le : holeDim (doubleBaseSubstBase 2 2 φ.w0) (doubleBaseSubstBase 2 2 φ.w1)
      (prependWord [0] oneSeq) (prependWord [1] zeroSeq) ≤ holeDim 2 2 a b := by
    rw [holeDim_def, holeDim_def]
    exact ENNReal.toReal_mono (dimH_real_ne_top _)
      (hdim_eq.symm.trans_le (dimH_mono (image_mono hrange)))
  have hdim_pos : 0 < holeDim 2 2 a b := hdim_pos_sub.trans_le hdim_le
  have hws_pos : 0 < weightedSubshiftDim (baseInv 2 2) (holeShift a b) :=
    hdim_pos.trans_le (holeDim_le_weightedSubshiftDim h2 h2 a b)
  by_contra! hent0
  have hent_eq0 : holeEntropy a b = 0 := le_antisymm hent0 (holeEntropy_nonneg _ _)
  exact hws_pos.ne'
    ((weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero h2 h2 a b).mpr hent_eq0)

/-- **Sandwiched uncountability implies positive entropy**: if `a' 0 = 0`, `b' 0 = 1`,
`toLex a' < toLex a'' < toLex a`, `toLex b < toLex b'' < toLex b'`, and `holeShift a' b'` is
uncountable, then `0 < holeEntropy a b`. -/
theorem holeEntropy_pos_of_uncountable_of_lt_lt {a' a'' a b b'' b' : ℕ → Fin 2}
    (_ha'0 : a' 0 = 0) (_hb'0 : b' 0 = 1)
    (ha1 : toLex a' < toLex a'') (ha2 : toLex a'' < toLex a)
    (hb1 : toLex b < toLex b'') (hb2 : toLex b'' < toLex b')
    (hunc : ¬ (holeShift a' b').Countable) :
    0 < holeEntropy a b := by
  have ha_ge_a''0 : a'' 0 ≤ a 0 :=
    Pi.apply_le_of_toLex ha2.le (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
  have hb_le_b''0 : b 0 ≤ b'' 0 :=
    Pi.apply_le_of_toLex hb1.le (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
  rcases fin2_eq_zero_or_one (a'' 0) with ha''0 | ha''1
  · rcases fin2_eq_zero_or_one (b'' 0) with hb''0 | hb''1
    · have hle_01 : toLex b'' ≤ toLex (prependWord [0] oneSeq) := by
        conv_lhs => rw [← prependWord_prefixList_shift b'' 1]
        rw [show prefixList b'' 1 = [0] by simp [prefixList_succ, hb''0], toLex_prependWord_le_iff]
        exact le_toLex_oneSeq _
      exact holeEntropy_pos_of_lt_zero_oneSeq a (hb1.trans_le hle_01)
    · obtain ⟨Ma, hMa1, ha'_lt, hper_a_lt⟩ := toLex_periodicWord_between_of_lt_lt ha1 ha2
      obtain ⟨Mb, hMb1, hb_lt_per, hper_b_lt⟩ := toLex_periodicWord_between_of_lt_lt hb1 hb2
      let u := prefixList a'' Ma
      let v := prefixList b'' Mb
      have hu0 : ∃ t, u = 0 :: t := by
        obtain ⟨t, ht⟩ := prefixList_exists_cons (x := a'') hMa1
        exact ⟨t, by simpa [u, ha''0] using ht⟩
      have hv1 : ∃ t, v = 1 :: t := by
        obtain ⟨t, ht⟩ := prefixList_exists_cons (x := b'') hMb1
        exact ⟨t, by simpa [v, hb''1] using ht⟩
      have hsub1 : holeShift a' b' ⊆ holeShift (periodicWord u) (periodicWord v) :=
        holeShift_mono ha'_lt.le hper_b_lt.le
      have hsub2 : holeShift (periodicWord u) (periodicWord v) ⊆ holeShift a b :=
        holeShift_mono hper_a_lt.le hb_lt_per.le
      have hunc_uv : ¬ (holeShift (periodicWord u) (periodicWord v)).Countable :=
        fun hc ↦ hunc (hc.mono hsub1)
      have hent_uv := (uncountable_holeShift_periodicWord_iff_holeEntropy_pos hu0 hv1).mp hunc_uv
      exact hent_uv.trans_le (holeEntropy_mono hsub2)
  · have hge_10 : toLex (prependWord [1] zeroSeq) ≤ toLex a'' := by
      conv_rhs => rw [← prependWord_prefixList_shift a'' 1]
      rw [show prefixList a'' 1 = [1] by simp [prefixList_succ, ha''1], toLex_prependWord_le_iff]
      exact toLex_zeroSeq_le _
    have hflip_lt : toLex (flipSeq a) < toLex (prependWord [0] oneSeq) := by
      rw [show prependWord [(0 : Fin 2)] oneSeq = flipSeq (prependWord [1] zeroSeq) from by
          rw [flipSeq_prependWord, flipSeq_zeroSeq]; rfl,
        toLex_flipSeq_lt_iff]
      exact hge_10.trans_lt ha2
    rw [← holeEntropy_flipSeq a b]
    exact holeEntropy_pos_of_lt_zero_oneSeq (flipSeq b) hflip_lt

end Papers.arxiv_2509_04227

