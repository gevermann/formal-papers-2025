module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.MKZSobolev
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Properties of the MKZ-GS and Modified MKZ-GS Operators (`arXiv:2506.14392`, Section 3)

Proves Proposition 3.1 (a)–(f), the concavity property `M_n f ≤ f`, Proposition 3.2 (a)–(e),
continuous linear map realizations `mkzGSCLM` and `modMKZGSCLM` on `C[0, 1)`, and higher-order
`W^2_0(\varphi)[0, 1)` regularity of iterates `M_n f` and `\widetilde{M}_n f`.
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ### 1. Summability and Congruence Helpers -/

private theorem tsum_shift_succ_zero (f : ℕ → ℝ) (hf : Summable f) :
    ∑' k : ℕ, (if k = 0 then (0 : ℝ) else f (k - 1)) = ∑' k : ℕ, f k := by
  have hs : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else f (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using hf
  rw [hs.tsum_eq_zero_add]
  simp

private theorem summable_tridiag_mkzBasis {n d : ℕ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable (fun k : ℕ => 2 * (k : ℝ) * ((n : ℝ) + k) * a k * mkzBasis n k x) ∧
    Summable (fun m : ℕ => (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * mkzBasis n m x) ∧
    Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else
      (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * mkzBasis n m x) := by
  have hC_nn : 0 ≤ C := by
    have h0 := ha 0; simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  refine ⟨?_, ?_, ?_⟩
  · refine summable_mul_mkzBasis (d := d + 2) (C := 2 * C * ((n : ℝ) + 1)) (fun k => ?_) hx_abs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) * ((n : ℝ) + k))]
    have hk1 : (k : ℝ) * ((n : ℝ) + k) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    calc 2 * (k : ℝ) * ((n : ℝ) + k) * |a k|
        ≤ 2 * (((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) * (C * ((k : ℝ) + 1) ^ d) :=
          mul_le_mul (by linarith) (ha k) (abs_nonneg _) (by positivity)
      _ = 2 * C * ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ (d + 2) := by rw [pow_add]; ring
  · refine summable_mul_mkzBasis (d := d + 2) (C := C * ((n : ℝ) + 2) * 2 ^ d) (fun m => ?_) hx_abs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((n : ℝ) + m + 1))]
    have hm1 : (m : ℝ) * ((n : ℝ) + m + 1) ≤ ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have h2 : (((m + 1 : ℕ) : ℝ) + 1) ^ d ≤ 2 ^ d * ((m : ℝ) + 1) ^ d := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d; push_cast; linarith
    calc (m : ℝ) * ((n : ℝ) + m + 1) * |a (m + 1)|
        ≤ (((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2) * (C * (2 ^ d * ((m : ℝ) + 1) ^ d)) :=
          mul_le_mul hm1 ((ha (m + 1)).trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = C * ((n : ℝ) + 2) * 2 ^ d * ((m : ℝ) + 1) ^ (d + 2) := by rw [pow_add]; ring
  · refine (summable_mul_mkzBasis (n := n) (d := d + 2) (C := C * ((n : ℝ) + 1))
        (a := fun m => if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1))
        (fun m => ?_) hx_abs).congr (fun m => by cases m <;> simp)
    cases m with
    | zero =>
      simp only [↓reduceIte, abs_zero, Nat.cast_zero, zero_add, one_pow, mul_one]; positivity
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) := by
        push_cast; have : (n : ℝ) + ((j : ℝ) + 1) - 1 = (n : ℝ) + j := by ring
        rw [this]; positivity
      rw [abs_mul, abs_of_nonneg hnn]
      have hj1 : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) ≤
          ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
      have hp : ((j : ℝ) + 1) ^ d ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d; push_cast; linarith
      calc ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) * |a j|
          ≤ (((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2) *
              (C * (((j + 1 : ℕ) : ℝ) + 1) ^ d) :=
            mul_le_mul hj1 ((ha j).trans (by gcongr)) (abs_nonneg _) (by positivity)
        _ = C * ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ (d + 2) := by rw [pow_add]; ring

private theorem summable_mul_wD_mkzBasis {n d : ℕ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable (fun k : ℕ => a k * wD (mkzBasis n k) x) := by
  obtain ⟨hmid, hup, hdn⟩ := summable_tridiag_mkzBasis (n := n) ha hx
  have hk_dn : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * mkzBasis n (k - 1) x) := by
    rw [← summable_nat_add_iff 1]
    refine hup.congr fun m => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hk_up : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * mkzBasis n (k + 1) x) := by
    refine ((summable_nat_add_iff 1).mpr hdn).congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  exact ((hk_dn.sub hmid).add hk_up).congr fun k => by
    rw [wD_mkzBasis_eq]; cases k <;> simp <;> ring

private theorem wD_congr_Ico {u v : ℝ → ℝ} (huv : ∀ t ∈ Set.Ico (0 : ℝ) 1, u t = v t) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : wD u x = wD v x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [wD_apply, phiWeight_apply]
  · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
    have hev : deriv u =ᶠ[𝓝 x] deriv v := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact huv z (Set.Ioo_subset_Ico_self hz))
    rw [wD_apply, wD_apply, hev.deriv_eq]

private theorem locallyAC_of_continuousOn_deriv {u : ℝ → ℝ}
    (hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x)
    (hcont : ContinuousOn (deriv u) (Set.Ioo (0 : ℝ) 1)) :
    LocallyAbsolutelyContinuousOn u (Set.Ioo (0 : ℝ) 1) := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro a b hab hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
  let K : NNReal := ⟨max M 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K u (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u) (f' := deriv u) (s := Set.Icc a b) (C := (K : ℝ))
      (fun z hz => (hdiff z (hsub hz)).hasDerivAt.hasDerivWithinAt)
      (fun z hz => (hM z hz).trans (le_max_left _ _))
      (convex_Icc a b) hy hx
    simpa [Real.norm_eq_abs] using hle
  exact hlip.absolutelyContinuousOnInterval

/-- `InW2PhiZero` is preserved under functions agreeing on `[0, 1)`. -/
theorem inW2PhiZero_congr_Ico {f g : ℝ → ℝ} (hfg : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x = g x)
    (hf : InW2PhiZero f) : InW2PhiZero g := by
  have hf' := (inW2PhiZero_iff f).mp hf
  have hfp := (inW2Phi_iff f).mp hf'.1
  have hev_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hfg y (Set.Ioo_subset_Ico_self hy)
  have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = deriv g x := fun x hx =>
    (hev_Ioo x hx).deriv_eq
  have hwD_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, wD f x = wD g x := fun x hx => wD_congr_Ico hfg hx
  refine (inW2PhiZero_iff g).mpr ⟨(inW2Phi_iff g).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hfp.1.congr fun x hx => (hfg x hx).symm
  · rw [locallyAbsolutelyContinuousOn_iff]
    intro a b hab hsub
    exact (locallyAbsolutelyContinuousOn_iff.mp hfp.2.1 hab hsub).congr fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      exact hfg x (Set.Ioo_subset_Ico_self (hsub hx))
  · rw [locallyAbsolutelyContinuousOn_iff]
    intro a b hab hsub
    exact (locallyAbsolutelyContinuousOn_iff.mp hfp.2.2.1 hab hsub).congr fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      exact hderiv_eq x (hsub hx)
  · refine hfp.2.2.2.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using hwD_eq x hx
  · refine hf'.2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx using
      hwD_eq x (Set.Ioo_subset_Ico_self hx)

/-! ### 2. Proposition 3.1 (a)–(f), `mkzGSCLM`, and Concavity -/

/-- Proposition 3.1(a) (general integrable version):
`M_n(f, x) - M_{n+1}(f, x) = (1 / (n (n + 1))) \widetilde{D} M_n(f, x)` for `n ≥ 1`,
`IntervalIntegrable f volume 0 1`, and `x ∈ [0, 1)`. -/
theorem mkzGSOp_sub_succ_of_integrable {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n f x - mkzGSOp (n + 1) f x =
      (1 / ((n : ℝ) * ((n : ℝ) + 1))) * wD (mkzGSOp n f) x := by
  obtain ⟨C, hC⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf
  have hC_nn : 0 ≤ C := by
    have h0 := hC 0; simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hx_abs : |x| < 1 := abs_lt.mpr hx_Ioo
  have hsum_n : Summable (fun k : ℕ => mkzDurrmeyerCoeff n k f * mkzBasis n k x) :=
    summable_mul_mkzBasis hC hx_abs
  have hsum_a : Summable (fun k : ℕ =>
      (((n : ℝ) + k) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) k x) := by
    refine summable_mul_mkzBasis (d := n + 1) (C := C * ((n : ℝ) + 1)) (fun k => ?_) hx_abs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + k) / n)]
    have hnk : ((n : ℝ) + k) / n ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      have : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (k : ℝ) := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc (((n : ℝ) + k) / n) * |mkzDurrmeyerCoeff n k f|
        ≤ (((n : ℝ) + 1) * ((k : ℝ) + 1)) * (C * ((k : ℝ) + 1) ^ n) :=
          mul_le_mul hnk (hC k) (abs_nonneg _) (by positivity)
      _ = C * ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ (n + 1) := by rw [pow_succ]; ring
  have hsum_b : Summable (fun k : ℕ =>
      ((k : ℝ) / n) * mkzDurrmeyerCoeff n (k + 1) f * mkzBasis (n + 1) k x) := by
    refine summable_mul_mkzBasis (d := n + 1) (C := C * 2 ^ n) (fun k => ?_) hx_abs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / n)]
    have hkn : (k : ℝ) / n ≤ (k : ℝ) + 1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (((k + 1 : ℕ) : ℝ) + 1) ^ n ≤ 2 ^ n * ((k : ℝ) + 1) ^ n := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ n; push_cast; linarith
    calc ((k : ℝ) / n) * |mkzDurrmeyerCoeff n (k + 1) f|
        ≤ ((k : ℝ) + 1) * (C * (((k + 1 : ℕ) : ℝ) + 1) ^ n) :=
          mul_le_mul hkn (hC (k + 1)) (abs_nonneg _) (by positivity)
      _ ≤ ((k : ℝ) + 1) * (C * (2 ^ n * ((k : ℝ) + 1) ^ n)) := by gcongr
      _ = C * 2 ^ n * ((k : ℝ) + 1) ^ (n + 1) := by rw [pow_succ]; ring
  have hsum_b_shift : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else
        (((k : ℝ) - 1) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) (k - 1) x) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hsum_b
  have hshift_eq : ∑' k : ℕ, ((k : ℝ) / n) * mkzDurrmeyerCoeff n (k + 1) f * mkzBasis (n + 1) k x =
      ∑' k : ℕ, (if k = 0 then (0 : ℝ) else
        (((k : ℝ) - 1) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) (k - 1) x) := by
    symm
    have h := tsum_shift_succ_zero
      (fun k => ((k : ℝ) / n) * mkzDurrmeyerCoeff n (k + 1) f * mkzBasis (n + 1) k x) hsum_b
    rw [← h]
    refine tsum_congr fun k => ?_
    cases k with
    | zero => simp
    | succ j => simp [Nat.cast_add, Nat.cast_one]
  have hsucc : mkzGSOp (n + 1) f x =
      (∑' k : ℕ, (((n : ℝ) + k) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) k x) -
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        (((k : ℝ) - 1) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) (k - 1) x) := by
    rw [mkzGSOp_def, ← hshift_eq, ← hsum_a.tsum_sub hsum_b]
    refine tsum_congr fun k => ?_
    rw [mkzDurrmeyerCoeff_succ_n hn hf]; ring
  have hcomb : mkzGSOp n f x - mkzGSOp (n + 1) f x =
      ∑' k : ℕ, mkzDurrmeyerCoeff n k f *
        (mkzBasis n k x - (((n : ℝ) + k) / n) * mkzBasis (n + 1) k x +
          if k = 0 then 0 else (((k : ℝ) - 1) / n) * mkzBasis (n + 1) (k - 1) x) := by
    rw [hsucc, mkzGSOp_def]
    have h1 := (hsum_n.sub hsum_a).tsum_add hsum_b_shift
    rw [hsum_n.tsum_sub hsum_a] at h1
    have h2 : (∑' k : ℕ, mkzDurrmeyerCoeff n k f * mkzBasis n k x) -
        ((∑' k : ℕ, (((n : ℝ) + k) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) k x) -
         (∑' k : ℕ, if k = 0 then (0 : ℝ) else
           (((k : ℝ) - 1) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) (k - 1) x)) =
        ((∑' k : ℕ, mkzDurrmeyerCoeff n k f * mkzBasis n k x) -
          (∑' k : ℕ, (((n : ℝ) + k) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) k x)) +
        (∑' k : ℕ, if k = 0 then (0 : ℝ) else
          (((k : ℝ) - 1) / n) * mkzDurrmeyerCoeff n k f * mkzBasis (n + 1) (k - 1) x) := by ring
    rw [h2, ← h1]
    refine tsum_congr fun k => ?_
    cases k <;> simp <;> ring
  rw [hcomb]
  have hwD : wD (mkzGSOp n f) x = ∑' k : ℕ, mkzDurrmeyerCoeff n k f * wD (mkzBasis n k) x := by
    have hfun : mkzGSOp n f = fun z => ∑' k, mkzDurrmeyerCoeff n k f * mkzBasis n k z := by
      ext z; exact mkzGSOp_def n f z
    rw [hfun]; exact wD_tsum_mul_mkzBasis hC hx_Ioo
  rw [hwD, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mkzBasis_sub_recurrence hn x]; ring

/-- Proposition 3.1(a): For `f ∈ C[0, 1)` and `n ≥ 1`,
`M_n(f, x) - M_{n+1}(f, x) = (1 / (n (n + 1))) \widetilde{D} M_n(f, x)` for all `x ∈ [0, 1)`. -/
theorem mkzGSOp_sub_succ {n : ℕ} (hn : 1 ≤ n) (f : CB01) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (extendIco f) x - mkzGSOp (n + 1) (extendIco f) x =
      (1 / ((n : ℝ) * ((n : ℝ) + 1))) * wD (mkzGSOp n (extendIco f)) x :=
  mkzGSOp_sub_succ_of_integrable hn (intervalIntegrable_extendIco f) hx

/-- General commutation `\widetilde{D} M_n(g, x) = M_n(\widetilde{D} g, x)` on
`W^2(\varphi)[0, 1)`. -/
theorem wD_mkzGSOp_eq_of_inW2Phi {g : ℝ → ℝ} (hg : InW2Phi g) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wD (mkzGSOp n g) x = mkzGSOp n (wD g) x := by
  have hg_int := w2Phi_intervalIntegrable hg
  obtain ⟨C, hC⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hg_int
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨hsum_mid, hsum_up, hsum_dn⟩ := summable_tridiag_mkzBasis (n := n) hC hx_Ioo
  have hsum_k_dn : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else
        ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzDurrmeyerCoeff n k g * mkzBasis n (k - 1) x) := by
    rw [← summable_nat_add_iff 1]
    refine hsum_up.congr fun m => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hsum_k_up : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * ((n : ℝ) + k) * mkzDurrmeyerCoeff n k g * mkzBasis n (k + 1) x) := by
    refine ((summable_nat_add_iff 1).mpr hsum_dn).congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hshift1 : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzDurrmeyerCoeff n k g * mkzBasis n (k - 1) x) =
      ∑' m : ℕ, (m : ℝ) * ((n : ℝ) + m + 1) * mkzDurrmeyerCoeff n (m + 1) g * mkzBasis n m x := by
    rw [hsum_k_dn.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    refine tsum_congr fun m => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hshift2 : (∑' k : ℕ,
        ((k : ℝ) + 1) * ((n : ℝ) + k) * mkzDurrmeyerCoeff n k g * mkzBasis n (k + 1) x) =
      ∑' m : ℕ, if m = 0 then (0 : ℝ) else
        (m : ℝ) * ((n : ℝ) + m - 1) * mkzDurrmeyerCoeff n (m - 1) g * mkzBasis n m x := by
    symm
    rw [hsum_dn.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    refine tsum_congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hwD : wD (mkzGSOp n g) x = ∑' k : ℕ, mkzDurrmeyerCoeff n k g * wD (mkzBasis n k) x := by
    have hfun : mkzGSOp n g = fun z => ∑' k, mkzDurrmeyerCoeff n k g * mkzBasis n k z := by
      ext z; exact mkzGSOp_def n g z
    rw [hfun]; exact wD_tsum_mul_mkzBasis hC hx_Ioo
  rw [hwD]
  have hexp : ∑' k : ℕ, mkzDurrmeyerCoeff n k g * wD (mkzBasis n k) x =
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzDurrmeyerCoeff n k g * mkzBasis n (k - 1) x) -
      (∑' k : ℕ, 2 * (k : ℝ) * ((n : ℝ) + k) * mkzDurrmeyerCoeff n k g * mkzBasis n k x) +
      (∑' k : ℕ, ((k : ℝ) + 1) * ((n : ℝ) + k) *
        mkzDurrmeyerCoeff n k g * mkzBasis n (k + 1) x) := by
    rw [← hsum_k_dn.tsum_sub hsum_mid, ← (hsum_k_dn.sub hsum_mid).tsum_add hsum_k_up]
    refine tsum_congr fun k => ?_
    rw [wD_mkzBasis_eq]; cases k <;> simp <;> ring
  rw [hexp, hshift1, hshift2, ← hsum_up.tsum_sub hsum_mid,
    ← (hsum_up.sub hsum_mid).tsum_add hsum_dn, mkzGSOp_def]
  refine tsum_congr fun m => ?_
  cases m with
  | zero => simp [mkzDurrmeyerCoeff_zero, wD_apply, phiWeight_apply]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [mkzDurrmeyerCoeff_wD_eq hg hn (Nat.succ_pos j)]; ring

/-- Proposition 3.1(b): For every `g ∈ W^2_0(\varphi)[0, 1)` and `n ≥ 1`,
`\widetilde{D} M_n(g, x) = M_n(\widetilde{D} g, x)` for all `x ∈ [0, 1)`. -/
theorem wD_mkzGSOp_eq {g : ℝ → ℝ} (hg : InW2PhiZero g) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wD (mkzGSOp n g) x = mkzGSOp n (wD g) x :=
  wD_mkzGSOp_eq_of_inW2Phi ((inW2PhiZero_iff g).mp hg).1 hn hx

/-- Pointwise bound `|M_n(f, x)| ≤ ‖f‖` for `f ∈ C[0, 1)`, `n ≥ 1`, `x ∈ [0, 1)`. -/
theorem abs_mkzGSOp_le {n : ℕ} (hn : 1 ≤ n) (f : CB01) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |mkzGSOp n (extendIco f) x| ≤ ‖f‖ := by
  have hint := intervalIntegrable_extendIco f
  have hbdd : ∀ k : ℕ, |mkzDurrmeyerCoeff n k (extendIco f)| ≤ ‖f‖ := fun k =>
    abs_mkzDurrmeyerCoeff_le_of_bdd hn hint (fun t _ => abs_extendIco_le f t)
  have hsum : Summable (fun k : ℕ => ‖f‖ * mkzBasis n k x) :=
    (hasSum_mkzBasis hx).summable.mul_left ‖f‖
  have hsum_abs :
      Summable (fun k : ℕ => |mkzDurrmeyerCoeff n k (extendIco f) * mkzBasis n k x|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsum
    rw [abs_mul, abs_of_nonneg (mkzBasis_nonneg hx)]
    exact mul_le_mul_of_nonneg_right (hbdd k) (mkzBasis_nonneg hx)
  have hsum_norm :
      Summable (fun k : ℕ => ‖mkzDurrmeyerCoeff n k (extendIco f) * mkzBasis n k x‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  rw [mkzGSOp_def]
  calc |∑' k : ℕ, mkzDurrmeyerCoeff n k (extendIco f) * mkzBasis n k x|
      ≤ ∑' k : ℕ, |mkzDurrmeyerCoeff n k (extendIco f) * mkzBasis n k x| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ‖f‖ * mkzBasis n k x :=
        hsum_abs.tsum_le_tsum (fun k => by
          rw [abs_mul, abs_of_nonneg (mkzBasis_nonneg hx)]
          exact mul_le_mul_of_nonneg_right (hbdd k) (mkzBasis_nonneg hx)) hsum
    _ = ‖f‖ := by rw [tsum_mul_left, tsum_mkzBasis hx, mul_one]

/-- Linearity and monotonicity of `mkzGSOp n` on `IntervalIntegrable` functions. -/
theorem mkzGSOp_add {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (fun t => f t + g t) x = mkzGSOp n f x + mkzGSOp n g x := by
  obtain ⟨Cf, hCf⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf
  obtain ⟨Cg, hCg⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hg
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [mkzGSOp_def, mkzGSOp_def, mkzGSOp_def,
    ← (summable_mul_mkzBasis hCf hx_abs).tsum_add (summable_mul_mkzBasis hCg hx_abs)]
  refine tsum_congr fun k => ?_
  rw [mkzDurrmeyerCoeff_add hf hg]; ring

theorem mkzGSOp_smul {n : ℕ} (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mkzGSOp n (fun t => c * f t) x = c * mkzGSOp n f x := by
  rw [mkzGSOp_def, mkzGSOp_def, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mkzDurrmeyerCoeff_smul]; ring

theorem mkzGSOp_sub {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (fun t => f t - g t) x = mkzGSOp n f x - mkzGSOp n g x := by
  have h := mkzGSOp_add hn hf (hg.const_mul (-1)) hx
  have hfun : (fun t => f t - g t) = fun t => f t + (-1) * g t := funext fun t => by ring
  rw [hfun, h, mkzGSOp_smul]
  ring

theorem mkzGSOp_congr_Ico {n : ℕ} {f g : ℝ → ℝ} (hfg : ∀ t ∈ Set.Ico (0 : ℝ) 1, f t = g t)
    (x : ℝ) : mkzGSOp n f x = mkzGSOp n g x := by
  rw [mkzGSOp_def, mkzGSOp_def]
  exact tsum_congr fun k => by rw [mkzDurrmeyerCoeff_congr_Ico hfg]

theorem mkzGSOp_mono {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hfg : ∀ t ∈ Set.Ico (0 : ℝ) 1, f t ≤ g t)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n f x ≤ mkzGSOp n g x := by
  obtain ⟨Cf, hCf⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf
  obtain ⟨Cg, hCg⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hg
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [mkzGSOp_def, mkzGSOp_def]
  exact (summable_mul_mkzBasis hCf hx_abs).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (mkzDurrmeyerCoeff_mono hf hg hfg) (mkzBasis_nonneg hx))
    (summable_mul_mkzBasis hCg hx_abs)

/-- Continuous linear map `M_n : C[0, 1) →L[ℝ] C[0, 1)` for `n ≥ 1`. -/
noncomputable def mkzGSCLM (n : ℕ) (hn : 1 ≤ n) : CB01 →L[ℝ] CB01 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        BoundedContinuousFunction.mkOfBound
          ⟨fun x : Set.Ico (0 : ℝ) 1 => mkzGSOp n (extendIco f) x.1, by
            have hC : ∀ k, |mkzDurrmeyerCoeff n k (extendIco f)| ≤ ‖f‖ * ((k : ℝ) + 1) ^ 0 :=
              fun k => by
                simpa using abs_mkzDurrmeyerCoeff_le_of_bdd hn (intervalIntegrable_extendIco f)
                  (fun t _ => abs_extendIco_le f t)
            have hcont : ContinuousOn (mkzGSOp n (extendIco f)) (Set.Ico (0 : ℝ) 1) := by
              have hfun : mkzGSOp n (extendIco f) =
                  fun z => ∑' k, mkzDurrmeyerCoeff n k (extendIco f) * mkzBasis n k z := by
                ext z; exact mkzGSOp_def n (extendIco f) z
              rw [hfun]
              exact (continuousOn_tsum_mul_mkzBasis hC).mono
                (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
            exact continuousOn_iff_continuous_domRestrict.mp hcont⟩
          (2 * ‖f‖)
          (fun x y => by
            rw [Real.dist_eq]
            calc |mkzGSOp n (extendIco f) x.1 - mkzGSOp n (extendIco f) y.1|
                ≤ |mkzGSOp n (extendIco f) x.1| + |mkzGSOp n (extendIco f) y.1| := abs_sub _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (abs_mkzGSOp_le hn f x.2) (abs_mkzGSOp_le hn f y.2)
              _ = 2 * ‖f‖ := by ring)
      map_add' := fun f g => by
        ext x
        change mkzGSOp n (extendIco (f + g)) x.1 =
          mkzGSOp n (extendIco f) x.1 + mkzGSOp n (extendIco g) x.1
        rw [mkzGSOp_congr_Ico (fun t _ => extendIco_add f g t)]
        exact mkzGSOp_add hn (intervalIntegrable_extendIco f) (intervalIntegrable_extendIco g) x.2
      map_smul' := fun c f => by
        ext x
        change mkzGSOp n (extendIco (c • f)) x.1 = c * mkzGSOp n (extendIco f) x.1
        rw [mkzGSOp_congr_Ico (fun t _ => extendIco_smul c f t)]
        exact mkzGSOp_smul c (extendIco f) x.1 }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => ?_
      change ‖mkzGSOp n (extendIco f) x.1‖ ≤ ‖f‖
      rw [Real.norm_eq_abs]
      exact abs_mkzGSOp_le hn f x.2)

@[simp]
theorem mkzGSCLM_apply (n : ℕ) (hn : 1 ≤ n) (f : CB01) (x : Set.Ico (0 : ℝ) 1) :
    mkzGSCLM n hn f x = mkzGSOp n (extendIco f) x.1 := by
  unfold mkzGSCLM; rfl

theorem extendIco_mkzGSCLM (n : ℕ) (hn : 1 ≤ n) (f : CB01) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extendIco (mkzGSCLM n hn f) x = mkzGSOp n (extendIco f) x := by
  rw [extendIco_of_mem _ hx, mkzGSCLM_apply]

/-- Proposition 3.1(d) (pointwise norm bound): `‖M_n f‖ ≤ ‖f‖` for `f ∈ C[0, 1)` and `n ≥ 1`. -/
theorem norm_mkzGSCLM_apply_le {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    ‖mkzGSCLM n hn f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => by
    simpa [Real.norm_eq_abs, mkzGSCLM_apply] using abs_mkzGSOp_le hn f x.2

/-- Proposition 3.1(d) (operator norm): `‖M_n‖ = 1` for `n ≥ 1`. -/
theorem norm_mkzGSCLM_eq_one {n : ℕ} (hn : 1 ≤ n) : ‖mkzGSCLM n hn‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      simpa using norm_mkzGSCLM_apply_le hn f) ?_
  let e0 : CB01 := BoundedContinuousFunction.const (Set.Ico (0 : ℝ) 1) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    refine le_antisymm
      ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ => by simp [e0]) ?_
    simp [e0]
  have hM_e0 : mkzGSCLM n hn e0 = e0 := by
    ext x
    rw [mkzGSCLM_apply, mkzGSOp_congr_Ico (g := fun _ => (1 : ℝ)) (fun t ht => by
      rw [extendIco_of_mem _ ht]; rfl), mkzGSOp_one hn x.2]
    rfl
  have hle := (mkzGSCLM n hn).le_opNorm e0
  rw [hM_e0, he0_norm, mul_one] at hle
  exact hle

/-- Proposition 3.1(e) (pointwise): For `g ∈ W^2(\varphi)[0, 1)` and `n ≥ 1`,
`|\widetilde{D} M_n(g, x)| ≤ ‖\widetilde{D} g‖_{L_∞[0, 1)}` for all `x ∈ [0, 1)`. -/
theorem abs_wD_mkzGSOp_le {g : ℝ → ℝ} (hg : InW2Phi g) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |wD (mkzGSOp n g) x| ≤ essSupIco (wD g) := by
  rw [wD_mkzGSOp_eq_of_inW2Phi hg hn hx, mkzGSOp_def]
  have hmem := ((inW2Phi_iff g).mp hg).2.2.2
  have hcoeff : ∀ k : ℕ, |mkzDurrmeyerCoeff n k (wD g)| ≤ essSupIco (wD g) := fun k => by
    cases k with
    | zero =>
      rw [mkzDurrmeyerCoeff_zero, wD_apply, phiWeight_apply]; simp [essSupIco_nonneg]
    | succ j => exact abs_mkzDurrmeyerCoeff_le_essSupIco hn (Nat.succ_pos j) hmem
  have hsum : Summable (fun k : ℕ => essSupIco (wD g) * mkzBasis n k x) :=
    (hasSum_mkzBasis hx).summable.mul_left _
  have hsum_abs : Summable (fun k : ℕ => |mkzDurrmeyerCoeff n k (wD g) * mkzBasis n k x|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsum
    rw [abs_mul, abs_of_nonneg (mkzBasis_nonneg hx)]
    exact mul_le_mul_of_nonneg_right (hcoeff k) (mkzBasis_nonneg hx)
  have hsum_norm : Summable (fun k : ℕ => ‖mkzDurrmeyerCoeff n k (wD g) * mkzBasis n k x‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  calc |∑' k : ℕ, mkzDurrmeyerCoeff n k (wD g) * mkzBasis n k x|
      ≤ ∑' k : ℕ, |mkzDurrmeyerCoeff n k (wD g) * mkzBasis n k x| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, essSupIco (wD g) * mkzBasis n k x :=
        hsum_abs.tsum_le_tsum (fun k => by
          rw [abs_mul, abs_of_nonneg (mkzBasis_nonneg hx)]
          exact mul_le_mul_of_nonneg_right (hcoeff k) (mkzBasis_nonneg hx)) hsum
    _ = essSupIco (wD g) := by rw [tsum_mul_left, tsum_mkzBasis hx, mul_one]

/-- Proposition 3.1(e) (uniform norm): `‖\widetilde{D} M_n g‖_{[0, 1)} ≤ ‖\widetilde{D} g‖`
for `g ∈ W^2(\varphi)[0, 1)` and `n ≥ 1`. -/
theorem supNormIco_wD_mkzGSOp_le {g : ℝ → ℝ} (hg : InW2Phi g) {n : ℕ} (hn : 1 ≤ n) :
    supNormIco (wD (mkzGSOp n g)) ≤ essSupIco (wD g) := by
  rw [supNormIco_def]
  exact ciSup_le fun x => abs_wD_mkzGSOp_le hg hn x.2

/-- Proposition 3.1(f) (Jackson-type inequality for `M_n`, pointwise):
For `g ∈ W^2(\varphi)[0, 1)`, `n ≥ 1`, and `x ∈ [0, 1)`,
`|M_n(g, x) - g(x)| ≤ (1 / n) ‖\widetilde{D} g‖_{L_∞[0, 1)}`. -/
theorem abs_mkzGSOp_sub_le {g : ℝ → ℝ} (hg : InW2Phi g) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |mkzGSOp n g x - g x| ≤ (1 / (n : ℝ)) * essSupIco (wD g) := by
  have hg_int := w2Phi_intervalIntegrable hg
  have hstep : ∀ s : ℕ, n ≤ s →
      |mkzGSOp n g x - mkzGSOp s g x| ≤ (1 / (n : ℝ)) * essSupIco (wD g) := by
    intro s hns
    have htele : mkzGSOp n g x - mkzGSOp s g x =
        ∑ k ∈ Finset.Ico n s, (mkzGSOp k g x - mkzGSOp (k + 1) g x) := by
      calc mkzGSOp n g x - mkzGSOp s g x = -(mkzGSOp s g x - mkzGSOp n g x) := by ring
        _ = -(∑ k ∈ Finset.Ico n s, (mkzGSOp (k + 1) g x - mkzGSOp k g x)) := by
            rw [Finset.sum_Ico_sub (f := fun k => mkzGSOp k g x) hns]
        _ = ∑ k ∈ Finset.Ico n s, (mkzGSOp k g x - mkzGSOp (k + 1) g x) := by
            rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring
    have hsum_inv : ∑ k ∈ Finset.Ico n s, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / (n : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico n s,
          (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        intro k hk
        have hk1 : 1 ≤ k := le_trans hn (Finset.mem_Ico.mp hk).1
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hk0, hkp1]; ring
      rw [Finset.sum_congr rfl hterm]
      have hEq : ∑ k ∈ Finset.Ico n s, ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          1 / (n : ℝ) - 1 / (s : ℝ) := by
        have h' := Finset.sum_Ico_sub (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hns
        have : ∑ k ∈ Finset.Ico n s, ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
            -(∑ k ∈ Finset.Ico n s, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) := by
          rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring
        rw [this, h']; ring
      rw [hEq]
      have hs_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
      linarith
    rw [htele]
    calc |∑ k ∈ Finset.Ico n s, (mkzGSOp k g x - mkzGSOp (k + 1) g x)|
        ≤ ∑ k ∈ Finset.Ico n s, |mkzGSOp k g x - mkzGSOp (k + 1) g x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico n s, (1 / ((k : ℝ) * ((k : ℝ) + 1))) * essSupIco (wD g) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := le_trans hn (Finset.mem_Ico.mp hk).1
          rw [mkzGSOp_sub_succ_of_integrable hk1 hg_int hx, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)))]
          exact mul_le_mul_of_nonneg_left (abs_wD_mkzGSOp_le hg hk1 hx) (by positivity)
      _ = (∑ k ∈ Finset.Ico n s, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) * essSupIco (wD g) := by
          rw [Finset.sum_mul]
      _ ≤ (1 / (n : ℝ)) * essSupIco (wD g) :=
          mul_le_mul_of_nonneg_right hsum_inv (essSupIco_nonneg _)
  have htend : Tendsto (fun s : ℕ => |mkzGSOp n g x - mkzGSOp s g x|) atTop
      (𝓝 |mkzGSOp n g x - g x|) :=
    (tendsto_const_nhds.sub (tendsto_mkzGSOp_of_inW2Phi hg hx)).abs
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨n, hstep⟩)

/-- Proposition 3.1(f) (uniform norm): `‖M_n g - g‖_{[0, 1)} ≤ (1 / n) ‖\widetilde{D} g‖`
for `g ∈ W^2(\varphi)[0, 1)` and `n ≥ 1`. -/
theorem supNormIco_mkzGSOp_sub_le {g : ℝ → ℝ} (hg : InW2Phi g) {n : ℕ} (hn : 1 ≤ n) :
    supNormIco (fun x => mkzGSOp n g x - g x) ≤ (1 / (n : ℝ)) * essSupIco (wD g) := by
  rw [supNormIco_def]
  exact ciSup_le fun x => abs_mkzGSOp_sub_le hg hn x.2

/-- For any `IntervalIntegrable f` whose `\widetilde{D} M_n f` is uniformly bounded on `[0, 1)`,
`M_n f` lies in `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_mkzGSOp_of_bdd_wD {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {B : ℝ}
    (hbdd : ∀ x ∈ Set.Ico (0 : ℝ) 1, |wD (mkzGSOp n f) x| ≤ B) :
    InW2PhiZero (mkzGSOp n f) := by
  obtain ⟨C, hC⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf
  obtain ⟨C1, hC1⟩ := exists_poly_bound_mkzDurrmeyerCoeff (by omega : 1 ≤ n + 1) hf
  have hfun : mkzGSOp n f = fun z => ∑' k, mkzDurrmeyerCoeff n k f * mkzBasis n k z := by
    ext z; exact mkzGSOp_def n f z
  have hfun1 : mkzGSOp (n + 1) f =
      fun z => ∑' k, mkzDurrmeyerCoeff (n + 1) k f * mkzBasis (n + 1) k z := by
    ext z; exact mkzGSOp_def (n + 1) f z
  have hcont_f : ContinuousOn (mkzGSOp n f) (Set.Ico (0 : ℝ) 1) := by
    rw [hfun]
    exact (continuousOn_tsum_mul_mkzBasis hC).mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
  have hcont_f1 : ContinuousOn (mkzGSOp (n + 1) f) (Set.Ico (0 : ℝ) 1) := by
    rw [hfun1]
    exact (continuousOn_tsum_mul_mkzBasis hC1).mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
  have hdiff1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (mkzGSOp n f) x := fun x hx => by
    rw [hfun]; exact (hasDerivAt_tsum_mul_mkzBasis hC ⟨by linarith [hx.1], hx.2⟩).differentiableAt
  have hdiff2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (mkzGSOp n f)) x := fun x hx => by
    rw [hfun]
    exact (hasDerivAt_deriv_tsum_mul_mkzBasis hC ⟨by linarith [hx.1], hx.2⟩).differentiableAt
  have hwD_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      wD (mkzGSOp n f) x = ((n : ℝ) * ((n : ℝ) + 1)) * (mkzGSOp n f x - mkzGSOp (n + 1) f x) := by
    intro x hx
    have hsub := mkzGSOp_sub_succ_of_integrable hn hf hx
    have hnn : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hnn] at hsub; linarith
  have hcont_wD : ContinuousOn (wD (mkzGSOp n f)) (Set.Ico (0 : ℝ) 1) :=
    (continuousOn_const.mul (hcont_f.sub hcont_f1)).congr fun x hx => hwD_eq x hx
  have hcont_d1 : ContinuousOn (deriv (mkzGSOp n f)) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => (hdiff2 x hx).continuousAt.continuousWithinAt
  have hcont_d2 : ContinuousOn (deriv (deriv (mkzGSOp n f))) (Set.Ioo (0 : ℝ) 1) := by
    have hphi_cont : ContinuousOn phiWeight (Set.Ioo (0 : ℝ) 1) := by
      have : phiWeight = fun x : ℝ => x * (1 - x) ^ 2 := funext phiWeight_apply
      rw [this]; fun_prop
    have hdiv_cont : ContinuousOn (fun x => wD (mkzGSOp n f) x / phiWeight x) (Set.Ioo (0 : ℝ) 1) :=
      (hcont_wD.mono Set.Ioo_subset_Ico_self).div hphi_cont fun x hx => by
        rw [phiWeight_apply]
        exact (mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))).ne'
    refine hdiv_cont.congr fun x hx => ?_
    dsimp only
    rw [wD_apply]
    have hphi_ne : phiWeight x ≠ 0 := by
      rw [phiWeight_apply]; exact (mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))).ne'
    field_simp [hphi_ne]
  have hmem : MemLp (wD (mkzGSOp n f)) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    memLp_top_of_bound (hcont_wD.aestronglyMeasurable measurableSet_Ico) B
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => by
        rw [Real.norm_eq_abs]; exact hbdd x hx)
  have htend0 : Tendsto (wD (mkzGSOp n f)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico (0 : ℝ) 1] 0 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact ⟨ht.1.le, ht.2⟩
    have h0 : wD (mkzGSOp n f) 0 = 0 := by simp [wD_apply, phiWeight_apply]
    simpa [h0] using (hcont_wD 0 ⟨le_rfl, zero_lt_one⟩).mono_left hnhds
  exact (inW2PhiZero_iff _).mpr ⟨(inW2Phi_iff _).mpr
    ⟨hcont_f, locallyAC_of_continuousOn_deriv hdiff1 hcont_d1,
     locallyAC_of_continuousOn_deriv hdiff2 hcont_d2, hmem⟩, htend0⟩

/-- Every `M_n f` (for `f ∈ C[0, 1)` and `n ≥ 1`) belongs to `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_mkzGSOp {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    InW2PhiZero (mkzGSOp n (extendIco f)) := by
  refine inW2PhiZero_mkzGSOp_of_bdd_wD hn (intervalIntegrable_extendIco f)
    (B := 2 * ((n : ℝ) * ((n : ℝ) + 1)) * ‖f‖) fun x hx => ?_
  have hsub := mkzGSOp_sub_succ hn f hx
  have hnn : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hwD : wD (mkzGSOp n (extendIco f)) x =
      ((n : ℝ) * ((n : ℝ) + 1)) *
        (mkzGSOp n (extendIco f) x - mkzGSOp (n + 1) (extendIco f) x) := by
    field_simp [hnn] at hsub; linarith
  rw [hwD, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * ((n : ℝ) + 1))]
  have htri : |mkzGSOp n (extendIco f) x - mkzGSOp (n + 1) (extendIco f) x| ≤ 2 * ‖f‖ :=
    (abs_sub _ _).trans (by
      linarith [abs_mkzGSOp_le hn f hx, abs_mkzGSOp_le (by omega : 1 ≤ n + 1) f hx])
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) by positivity]

/-- Every `M_n g` for `g ∈ W^2(\varphi)[0, 1)` and `n ≥ 1` belongs to `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_mkzGSOp_of_inW2Phi {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : InW2Phi g) :
    InW2PhiZero (mkzGSOp n g) :=
  inW2PhiZero_mkzGSOp_of_bdd_wD hn (w2Phi_intervalIntegrable hg)
    (fun _ hx => abs_wD_mkzGSOp_le hg hn hx)

/-- Proposition 3.1(e) (`L_∞` norm): `‖\widetilde{D} M_n g‖_{L_∞[0, 1)} ≤ ‖\widetilde{D} g‖`
for `g ∈ W^2(\varphi)[0, 1)` and `n ≥ 1`. -/
theorem essSupIco_wD_mkzGSOp_le {g : ℝ → ℝ} (hg : InW2Phi g) {n : ℕ} (hn : 1 ≤ n) :
    essSupIco (wD (mkzGSOp n g)) ≤ essSupIco (wD g) := by
  have hmem := ((inW2Phi_iff _).mp
    ((inW2PhiZero_iff _).mp (inW2PhiZero_mkzGSOp_of_inW2Phi hn hg)).1).2.2.2
  have hle : eLpNorm (wD (mkzGSOp n g)) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
      ENNReal.ofReal (essSupIco (wD g)) := by
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_wD_mkzGSOp_le hg hn hx)
  rw [essSupIco_def]
  calc (eLpNorm (wD (mkzGSOp n g)) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal
      ≤ (ENNReal.ofReal (essSupIco (wD g))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = essSupIco (wD g) := ENNReal.toReal_ofReal (essSupIco_nonneg _)

private theorem mkzGSOp_comm_of_bdd_wD {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume 0 1)
    (hf_w2 : ∀ k : ℕ, 1 ≤ k → InW2PhiZero (mkzGSOp k f))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (mkzGSOp m f) x = mkzGSOp m (mkzGSOp n f) x := by
  suffices hstep : ∀ d : ℕ, ∀ a : ℕ, 1 ≤ a → ∀ x ∈ Set.Ico (0 : ℝ) 1,
      mkzGSOp a (mkzGSOp (a + d) f) x = mkzGSOp (a + d) (mkzGSOp a f) x by
    by_cases hmn : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact (hstep d m hm x hx).symm
    · push Not at hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      exact hstep d n hn x hx
  intro d
  induction d with
  | zero => intro a _ x _; simp
  | succ d ih =>
    intro a ha x hx
    have had : 1 ≤ a + d := by omega
    have hw2_ad := hf_w2 (a + d) had
    have hw2_a := hf_w2 a ha
    have hint1 : IntervalIntegrable (mkzGSOp (a + d) f) volume 0 1 :=
      w2Phi_intervalIntegrable ((inW2PhiZero_iff _).mp hw2_ad).1
    have hint2 : IntervalIntegrable (wD (mkzGSOp (a + d) f)) volume 0 1 :=
      intervalIntegrable_of_memLp_top_Ico
        ((inW2Phi_iff _).mp ((inW2PhiZero_iff _).mp hw2_ad).1).2.2.2
    have hstep_f : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        mkzGSOp (a + d + 1) f t =
          mkzGSOp (a + d) f t -
            (1 / (((a + d : ℕ) : ℝ) * (((a + d : ℕ) : ℝ) + 1))) * wD (mkzGSOp (a + d) f) t := by
      intro t ht
      have h := mkzGSOp_sub_succ_of_integrable had hf_int ht
      linarith
    have hstep_Ma :
        mkzGSOp (a + d + 1) (mkzGSOp a f) x =
          mkzGSOp (a + d) (mkzGSOp a f) x -
            (1 / (((a + d : ℕ) : ℝ) * (((a + d : ℕ) : ℝ) + 1))) *
              wD (mkzGSOp (a + d) (mkzGSOp a f)) x := by
      have hint_a : IntervalIntegrable (mkzGSOp a f) volume 0 1 :=
        w2Phi_intervalIntegrable ((inW2PhiZero_iff _).mp hw2_a).1
      have h := mkzGSOp_sub_succ_of_integrable had hint_a hx
      linarith
    have hwD_comm : wD (mkzGSOp a (mkzGSOp (a + d) f)) x =
        wD (mkzGSOp (a + d) (mkzGSOp a f)) x :=
      wD_congr_Ico (fun t ht => ih a ha t ht) hx
    rw [← add_assoc, mkzGSOp_congr_Ico hstep_f,
      mkzGSOp_sub ha hint1 (hint2.const_mul _) hx,
      mkzGSOp_smul, ← wD_mkzGSOp_eq hw2_ad ha hx,
      ih a ha x hx, hwD_comm, ← hstep_Ma]

/-- Proposition 3.1(c) (pointwise, for `f ∈ C[0, 1)`): `M_n M_m f = M_m M_n f`. -/
theorem mkzGSOp_comm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : CB01) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (mkzGSOp m (extendIco f)) x = mkzGSOp m (mkzGSOp n (extendIco f)) x :=
  mkzGSOp_comm_of_bdd_wD (intervalIntegrable_extendIco f) (fun _ hk => inW2PhiZero_mkzGSOp hk f)
    hm hn hx

/-- Proposition 3.1(c) (CLM version): `M_n ∘ M_m = M_m ∘ M_n` on `C[0, 1)`. -/
theorem mkzGSCLM_comm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : CB01) :
    mkzGSCLM n hn (mkzGSCLM m hm f) = mkzGSCLM m hm (mkzGSCLM n hn f) := by
  ext x
  rw [mkzGSCLM_apply, mkzGSCLM_apply,
    mkzGSOp_congr_Ico (fun t ht => extendIco_mkzGSCLM m hm f ht),
    mkzGSOp_congr_Ico (fun t ht => extendIco_mkzGSCLM n hn f ht)]
  exact mkzGSOp_comm hm hn f x.2

/-- Commutativity `M_n M_m g = M_m M_n g` also holds for all `g ∈ W^2(\varphi)[0, 1)`. -/
theorem mkzGSOp_comm_of_inW2Phi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : InW2Phi g)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (mkzGSOp m g) x = mkzGSOp m (mkzGSOp n g) x :=
  mkzGSOp_comm_of_bdd_wD (w2Phi_intervalIntegrable hg)
    (fun _ hk => inW2PhiZero_mkzGSOp_of_inW2Phi hk hg) hm hn hx

/-- Section 3 concavity property: for every concave continuous function `f ∈ C[0, 1)` and `n ≥ 1`,
`M_n(f, x) ≤ f(x)` for all `x ∈ [0, 1)`. -/
theorem mkzGSOp_le_of_concaveOn {n : ℕ} (hn : 1 ≤ n) (f : CB01)
    (hconc : ConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (extendIco f)) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (extendIco f) x ≤ extendIco f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [mkzGSOp_def, tsum_eq_single 0]
    · simp [mkzBasis_apply]
    · intro k hk; simp [mkzBasis_apply, zero_pow hk]
  · let g : ℝ → ℝ := fun t => -extendIco f t
    have hconv : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) g := hconc.neg
    have hsec : ∀ u ∈ Set.Ico (0 : ℝ) 1, u < x → ∀ v ∈ Set.Ico (0 : ℝ) 1, x < v →
        (g x - g u) / (x - u) ≤ (g v - g x) / (v - x) := by
      intro u hu hux v hv hxv
      have hvu : 0 < v - u := by linarith
      have hxu : 0 < x - u := by linarith
      have hvx : 0 < v - x := by linarith
      have ha : 0 ≤ (v - x) / (v - u) := by positivity
      have hb : 0 ≤ (x - u) / (v - u) := by positivity
      have hab : (v - x) / (v - u) + (x - u) / (v - u) = 1 := by
        field_simp [hvu.ne']; ring
      have hpt : ((v - x) / (v - u)) • u + ((x - u) / (v - u)) • v = x := by
        simp only [smul_eq_mul]; field_simp [hvu.ne']; ring
      have hineq := hconv.2 hu hv ha hb hab
      rw [hpt] at hineq
      simp only [smul_eq_mul] at hineq
      have hmul : (v - u) * g x ≤ (v - x) * g u + (x - u) * g v := by
        have h := mul_le_mul_of_nonneg_left hineq hvu.le
        have hrhs : (v - u) * ((v - x) / (v - u) * g u + (x - u) / (v - u) * g v) =
            (v - x) * g u + (x - u) * g v := by
          field_simp [hvu.ne']
        linarith
      rw [div_le_div_iff₀ hxu hvx]
      nlinarith
    let S : Set ℝ := { r : ℝ | ∃ u ∈ Set.Ico (0 : ℝ) 1, u < x ∧ r = (g x - g u) / (x - u) }
    have hSne : S.Nonempty := ⟨(g x - g 0) / (x - 0), 0, ⟨le_rfl, zero_lt_one⟩, hxpos, rfl⟩
    let v0 : ℝ := (x + 1) / 2
    have hv0_mem : v0 ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp [v0]; linarith, by dsimp [v0]; linarith [hx.2]⟩
    have hv0_gt : x < v0 := by dsimp [v0]; linarith [hx.2]
    have hSbdd : BddAbove S := ⟨(g v0 - g x) / (v0 - x), by
      rintro r ⟨u, hu, hux, rfl⟩
      exact hsec u hu hux v0 hv0_mem hv0_gt⟩
    let m : ℝ := sSup S
    have hm : ∀ t ∈ Set.Ico (0 : ℝ) 1, g x + m * (t - x) ≤ g t := by
      intro t ht
      rcases lt_trichotomy t x with htx | rfl | hxt
      · have hle : (g x - g t) / (x - t) ≤ m := le_csSup hSbdd ⟨t, ht, htx, rfl⟩
        have hxt_pos : 0 < x - t := by linarith
        have := (div_le_iff₀ hxt_pos).mp hle
        linarith
      · simp
      · have hle : m ≤ (g t - g x) / (t - x) := by
          refine csSup_le hSne ?_
          rintro r ⟨u, hu, hux, rfl⟩
          exact hsec u hu hux t ht hxt
        have htx_pos : 0 < t - x := by linarith
        have := (le_div_iff₀ htx_pos).mp hle
        linarith
    let L : ℝ → ℝ := fun t => extendIco f x - m * (t - x)
    have hle : ∀ t ∈ Set.Ico (0 : ℝ) 1, extendIco f t ≤ L t := fun t ht => by
      have := hm t ht; dsimp only [L, g] at *; linarith
    have hL_int : IntervalIntegrable L volume 0 1 :=
      Continuous.intervalIntegrable (by dsimp only [L]; fun_prop) 0 1
    have hML : mkzGSOp n L x = extendIco f x := by
      have hL_eq : L = fun t => (extendIco f x + m * x) * (1 : ℝ) + (-m) * id t := by
        ext t; dsimp only [L, id]; ring
      rw [hL_eq, mkzGSOp_add hn intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1) hx,
        mkzGSOp_smul, mkzGSOp_smul, mkzGSOp_one hn hx, mkzGSOp_id hn hx]
      simp
    calc mkzGSOp n (extendIco f) x ≤ mkzGSOp n L x :=
          mkzGSOp_mono hn (intervalIntegrable_extendIco f) hL_int hle hx
      _ = extendIco f x := hML

/-! ### 3. Proposition 3.2 (a)–(e), `modMKZGSCLM`, and Iterated Regularity -/

/-- Fundamental relation `\widetilde{M}_n(f, x) = M_n(f, x) - (1/n) \widetilde{D} M_n(f, x)`
for `n ≥ 1`, `IntervalIntegrable f volume 0 1`, and `x ∈ [0, 1)`. -/
theorem modMKZGSOp_eq_mkzGSOp_sub_wD {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp n f x = mkzGSOp n f x - (n : ℝ)⁻¹ * wD (mkzGSOp n f) x := by
  obtain ⟨C, hC⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hx_abs : |x| < 1 := abs_lt.mpr hx_Ioo
  have hsum1 : Summable (fun k : ℕ => mkzDurrmeyerCoeff n k f * mkzBasis n k x) :=
    summable_mul_mkzBasis hC hx_abs
  have hsum2 : Summable (fun k : ℕ =>
      (n : ℝ)⁻¹ * (mkzDurrmeyerCoeff n k f * wD (mkzBasis n k) x)) :=
    (summable_mul_wD_mkzBasis hC hx_Ioo).mul_left _
  have hwD : wD (mkzGSOp n f) x = ∑' k : ℕ, mkzDurrmeyerCoeff n k f * wD (mkzBasis n k) x := by
    have hfun : mkzGSOp n f = fun z => ∑' k, mkzDurrmeyerCoeff n k f * mkzBasis n k z := by
      ext z; exact mkzGSOp_def n f z
    rw [hfun]; exact wD_tsum_mul_mkzBasis hC hx_Ioo
  rw [modMKZGSOp_def, mkzGSOp_def, hwD, ← tsum_mul_left, ← hsum1.tsum_sub hsum2]
  refine tsum_congr fun k => ?_
  rw [modMKZBasis_apply]; ring

/-- Exact linear-combination formula
`\widetilde{M}_n(f, x) = (n + 1) M_{n+1}(f, x) - n M_n(f, x)`. -/
theorem modMKZGSOp_eq_linear_comb {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp n f x = ((n : ℝ) + 1) * mkzGSOp (n + 1) f x - (n : ℝ) * mkzGSOp n f x := by
  rw [modMKZGSOp_eq_mkzGSOp_sub_wD hn hf hx]
  have hsub := mkzGSOp_sub_succ_of_integrable hn hf hx
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hwD : wD (mkzGSOp n f) x =
      ((n : ℝ) * ((n : ℝ) + 1)) * (mkzGSOp n f x - mkzGSOp (n + 1) f x) := by
    field_simp [hn0, hn1] at hsub; linarith
  rw [hwD]; field_simp [hn0]; ring

/-- Proposition 3.2(a): `\widetilde{M}_n f = M_n(f - (1/n) \widetilde{D} f)` for
`f ∈ W^2_0(\varphi)[0, 1)` and `n ≥ 1`. -/
theorem modMKZGSOp_eq_mkzGSOp_sub {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp n f x = mkzGSOp n (fun t => f t - (n : ℝ)⁻¹ * wD f t) x := by
  have hfp := ((inW2PhiZero_iff f).mp hf).1
  have hf_int := w2Phi_intervalIntegrable hfp
  have hwD_int := intervalIntegrable_of_memLp_top_Ico ((inW2Phi_iff f).mp hfp).2.2.2
  rw [modMKZGSOp_eq_mkzGSOp_sub_wD hn hf_int hx, wD_mkzGSOp_eq hf hn hx,
    mkzGSOp_sub hn hf_int (hwD_int.const_mul _) hx, mkzGSOp_smul]

/-- Proposition 3.2(b): `\widetilde{D} \widetilde{M}_n f = \widetilde{M}_n \widetilde{D} f`
for `f ∈ W^2_0(\varphi)[0, 1)` and `n ≥ 1`. -/
theorem wD_modMKZGSOp_eq {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wD (modMKZGSOp n f) x = modMKZGSOp n (wD f) x := by
  have hfp := ((inW2PhiZero_iff f).mp hf).1
  have hf_int := w2Phi_intervalIntegrable hfp
  have hwD_int := intervalIntegrable_of_memLp_top_Ico ((inW2Phi_iff f).mp hfp).2.2.2
  have heq : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      modMKZGSOp n f t = ((n : ℝ) + 1) * mkzGSOp (n + 1) f t - (n : ℝ) * mkzGSOp n f t :=
    fun t ht => modMKZGSOp_eq_linear_comb hn hf_int ht
  rw [wD_congr_Ico heq hx, modMKZGSOp_eq_linear_comb hn hwD_int hx]
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · have hM0 : ∀ m : ℕ, mkzGSOp m (wD f) 0 = 0 := fun m => by
      rw [mkzGSOp_def, tsum_eq_single 0]
      · simp [mkzDurrmeyerCoeff_zero, wD_apply, phiWeight_apply]
      · intro k hk; simp [mkzBasis_apply, zero_pow hk]
    simp [wD_apply, phiWeight_apply, hM0]
  · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
    obtain ⟨Cn, hCn⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hf_int
    obtain ⟨Cn1, hCn1⟩ := exists_poly_bound_mkzDurrmeyerCoeff (by omega : 1 ≤ n + 1) hf_int
    have hfun : ∀ m, mkzGSOp m f = fun z => ∑' k, mkzDurrmeyerCoeff m k f * mkzBasis m k z :=
      fun m => funext (mkzGSOp_def m f)
    have hd1_n : ∀ z ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (mkzGSOp n f) z := fun z hz => by
      rw [hfun]
      exact (hasDerivAt_tsum_mul_mkzBasis hCn ⟨by linarith [hz.1], hz.2⟩).differentiableAt
    have hd1_n1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (mkzGSOp (n + 1) f) z := fun z hz => by
      rw [hfun]
      exact (hasDerivAt_tsum_mul_mkzBasis hCn1 ⟨by linarith [hz.1], hz.2⟩).differentiableAt
    have hd2_n : DifferentiableAt ℝ (deriv (mkzGSOp n f)) x := by
      rw [hfun]
      exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn
        ⟨by linarith [hxIoo.1], hxIoo.2⟩).differentiableAt
    have hd2_n1 : DifferentiableAt ℝ (deriv (mkzGSOp (n + 1) f)) x := by
      rw [hfun]
      exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn1
        ⟨by linarith [hxIoo.1], hxIoo.2⟩).differentiableAt
    have hlin_d1 : deriv (fun t => ((n : ℝ) + 1) * mkzGSOp (n + 1) f t - (n : ℝ) * mkzGSOp n f t)
        =ᶠ[𝓝 x] fun t =>
          ((n : ℝ) + 1) * deriv (mkzGSOp (n + 1) f) t - (n : ℝ) * deriv (mkzGSOp n f) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
      have h1 := ((hd1_n1 t ht).hasDerivAt.const_mul ((n : ℝ) + 1)).sub
        ((hd1_n t ht).hasDerivAt.const_mul (n : ℝ))
      exact h1.deriv
    have hlin_d2 : deriv (deriv (fun t =>
        ((n : ℝ) + 1) * mkzGSOp (n + 1) f t - (n : ℝ) * mkzGSOp n f t)) x =
        ((n : ℝ) + 1) * deriv (deriv (mkzGSOp (n + 1) f)) x -
        (n : ℝ) * deriv (deriv (mkzGSOp n f)) x := by
      rw [hlin_d1.deriv_eq]
      exact ((hd2_n1.hasDerivAt.const_mul ((n : ℝ) + 1)).sub
        (hd2_n.hasDerivAt.const_mul (n : ℝ))).deriv
    rw [wD_apply, hlin_d2, ← wD_mkzGSOp_eq hf (by omega : 1 ≤ n + 1) hx, ← wD_mkzGSOp_eq hf hn hx,
      wD_apply, wD_apply]
    ring

/-- Proposition 3.2(c): `M_n \widetilde{M}_n f = \widetilde{M}_n M_n f` for
`f ∈ W^2_0(\varphi)[0, 1)` and `n ≥ 1`. -/
theorem mkzGSOp_modMKZGSOp_comm {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (modMKZGSOp n f) x = modMKZGSOp n (mkzGSOp n f) x := by
  have hfp := ((inW2PhiZero_iff f).mp hf).1
  have hf_int := w2Phi_intervalIntegrable hfp
  have hi_n := w2Phi_intervalIntegrable
    ((inW2PhiZero_iff _).mp (inW2PhiZero_mkzGSOp_of_inW2Phi hn hfp)).1
  have hi_n1 := w2Phi_intervalIntegrable
    ((inW2PhiZero_iff _).mp (inW2PhiZero_mkzGSOp_of_inW2Phi (by omega : 1 ≤ n + 1) hfp)).1
  rw [mkzGSOp_congr_Ico (fun t ht => modMKZGSOp_eq_linear_comb hn hf_int ht),
    mkzGSOp_sub hn (hi_n1.const_mul _) (hi_n.const_mul _) hx, mkzGSOp_smul, mkzGSOp_smul,
    modMKZGSOp_eq_linear_comb hn hi_n hx,
    mkzGSOp_comm_of_inW2Phi (by omega : 1 ≤ n + 1) hn hfp hx]

/-- Proposition 3.2(d): `\widetilde{M}_m \widetilde{M}_n f = \widetilde{M}_n \widetilde{M}_m f`
for `f ∈ W^2_0(\varphi)[0, 1)` and `m, n ≥ 1`. -/
theorem modMKZGSOp_comm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    modMKZGSOp m (modMKZGSOp n f) x = modMKZGSOp n (modMKZGSOp m f) x := by
  have hfp := ((inW2PhiZero_iff f).mp hf).1
  have hf_int := w2Phi_intervalIntegrable hfp
  have hi : ∀ k, 1 ≤ k → IntervalIntegrable (mkzGSOp k f) volume 0 1 := fun k hk =>
    w2Phi_intervalIntegrable ((inW2PhiZero_iff _).mp (inW2PhiZero_mkzGSOp_of_inW2Phi hk hfp)).1
  have hexp : ∀ a b, 1 ≤ a → 1 ≤ b →
      modMKZGSOp a (modMKZGSOp b f) x =
        ((a : ℝ) + 1) * (((b : ℝ) + 1) * mkzGSOp (a + 1) (mkzGSOp (b + 1) f) x -
          (b : ℝ) * mkzGSOp (a + 1) (mkzGSOp b f) x) -
        (a : ℝ) * (((b : ℝ) + 1) * mkzGSOp a (mkzGSOp (b + 1) f) x -
          (b : ℝ) * mkzGSOp a (mkzGSOp b f) x) := by
    intro a b ha hb
    have hlin : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        modMKZGSOp b f t = ((b : ℝ) + 1) * mkzGSOp (b + 1) f t - (b : ℝ) * mkzGSOp b f t :=
      fun t ht => modMKZGSOp_eq_linear_comb hb hf_int ht
    have hmod_int : IntervalIntegrable (modMKZGSOp b f) volume 0 1 := by
      have h1 := ((hi (b + 1) (by omega)).const_mul ((b : ℝ) + 1)).sub
        ((hi b hb).const_mul (b : ℝ))
      refine h1.congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ((b : ℝ) + 1) * mkzGSOp (b + 1) f t - (b : ℝ) * mkzGSOp b f t = modMKZGSOp b f t
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with t ht using (hlin t (Set.Ioo_subset_Ico_self ht)).symm
    rw [modMKZGSOp_eq_linear_comb ha hmod_int hx,
      mkzGSOp_congr_Ico hlin, mkzGSOp_congr_Ico hlin,
      mkzGSOp_sub (by omega : 1 ≤ a + 1) ((hi (b + 1) (by omega)).const_mul _)
        ((hi b hb).const_mul _) hx,
      mkzGSOp_sub ha ((hi (b + 1) (by omega)).const_mul _) ((hi b hb).const_mul _) hx,
      mkzGSOp_smul, mkzGSOp_smul, mkzGSOp_smul, mkzGSOp_smul]
  rw [hexp m n hm hn, hexp n m hn hm,
    mkzGSOp_comm_of_inW2Phi (by omega : 1 ≤ n + 1) (by omega : 1 ≤ m + 1) hfp hx,
    mkzGSOp_comm_of_inW2Phi hn (by omega : 1 ≤ m + 1) hfp hx,
    mkzGSOp_comm_of_inW2Phi (by omega : 1 ≤ n + 1) hm hfp hx,
    mkzGSOp_comm_of_inW2Phi hn hm hfp hx]
  ring

/-- Quantitative error bound for Proposition 3.2(e): for `f ∈ W^2(\varphi)[0, 1)` and `n ≥ 1`,
`|\widetilde{M}_n(f, x) - f(x)| ≤ (2 / n) ‖\widetilde{D} f‖_{L_∞[0, 1)}`. -/
theorem abs_modMKZGSOp_sub_le {f : ℝ → ℝ} (hf : InW2Phi f) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |modMKZGSOp n f x - f x| ≤ (2 / (n : ℝ)) * essSupIco (wD f) := by
  rw [modMKZGSOp_eq_mkzGSOp_sub_wD hn (w2Phi_intervalIntegrable hf) hx]
  have h1 := abs_mkzGSOp_sub_le hf hn hx
  have h2 := abs_wD_mkzGSOp_le hf hn hx
  have htri : |mkzGSOp n f x - (n : ℝ)⁻¹ * wD (mkzGSOp n f) x - f x| ≤
      |mkzGSOp n f x - f x| + (n : ℝ)⁻¹ * |wD (mkzGSOp n f) x| := by
    have heq : mkzGSOp n f x - (n : ℝ)⁻¹ * wD (mkzGSOp n f) x - f x =
        (mkzGSOp n f x - f x) - (n : ℝ)⁻¹ * wD (mkzGSOp n f) x := by ring
    rw [heq]
    calc |(mkzGSOp n f x - f x) - (n : ℝ)⁻¹ * wD (mkzGSOp n f) x|
        ≤ |mkzGSOp n f x - f x| + |(n : ℝ)⁻¹ * wD (mkzGSOp n f) x| := abs_sub _ _
      _ = |mkzGSOp n f x - f x| + (n : ℝ)⁻¹ * |wD (mkzGSOp n f) x| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  have h2' : (n : ℝ)⁻¹ * |wD (mkzGSOp n f) x| ≤ (n : ℝ)⁻¹ * essSupIco (wD f) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsum : (1 / (n : ℝ)) * essSupIco (wD f) + (n : ℝ)⁻¹ * essSupIco (wD f) =
      (2 / (n : ℝ)) * essSupIco (wD f) := by rw [one_div]; ring
  linarith

/-- Proposition 3.2(e): `\lim_{n → ∞} ‖\widetilde{M}_n f - f‖_{[0, 1)} = 0` for
`f ∈ W^2(\varphi)[0, 1)`. -/
theorem tendsto_modMKZGSOp_sub_zero {f : ℝ → ℝ} (hf : InW2Phi f) :
    Tendsto (fun n : ℕ => supNormIco (fun x => modMKZGSOp n f x - f x)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => (2 / (n : ℝ)) * essSupIco (wD f)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hbdd : BddAbove (Set.range fun x : Set.Ico (0 : ℝ) 1 => |modMKZGSOp n f x.1 - f x.1|) :=
      ⟨(2 / (n : ℝ)) * essSupIco (wD f),
        by rintro _ ⟨x, rfl⟩; exact abs_modMKZGSOp_sub_le hf hn x.2⟩
    have hnn : 0 ≤ supNormIco (fun x => modMKZGSOp n f x - f x) := by
      rw [supNormIco_def]
      exact le_trans (abs_nonneg _) (le_ciSup hbdd ⟨0, by norm_num⟩)
    rw [Real.norm_of_nonneg hnn, supNormIco_def]
    exact ciSup_le fun x => abs_modMKZGSOp_sub_le hf hn x.2
  · have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using h.mul_const (essSupIco (wD f))

/-- Continuous linear map `\widetilde{M}_n : C[0, 1) →L[ℝ] C[0, 1)` for `n ≥ 1`, realized via
`\widetilde{M}_n = (n + 1) M_{n+1} - n M_n`. -/
noncomputable def modMKZGSCLM (n : ℕ) (hn : 1 ≤ n) : CB01 →L[ℝ] CB01 :=
  ((n : ℝ) + 1) • mkzGSCLM (n + 1) (by omega) - (n : ℝ) • mkzGSCLM n hn

@[simp]
theorem modMKZGSCLM_apply (n : ℕ) (hn : 1 ≤ n) (f : CB01) (x : Set.Ico (0 : ℝ) 1) :
    modMKZGSCLM n hn f x = modMKZGSOp n (extendIco f) x.1 := by
  change ((n : ℝ) + 1) * mkzGSOp (n + 1) (extendIco f) x.1 -
      (n : ℝ) * mkzGSOp n (extendIco f) x.1 = modMKZGSOp n (extendIco f) x.1
  exact (modMKZGSOp_eq_linear_comb hn (intervalIntegrable_extendIco f) x.2).symm

theorem extendIco_modMKZGSCLM (n : ℕ) (hn : 1 ≤ n) (f : CB01) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extendIco (modMKZGSCLM n hn f) x = modMKZGSOp n (extendIco f) x := by
  rw [extendIco_of_mem _ hx, modMKZGSCLM_apply]

/-- Commutativity `\widetilde{M}_m \widetilde{M}_n = \widetilde{M}_n \widetilde{M}_m` on
`C[0, 1)`. -/
theorem modMKZGSCLM_comm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : CB01) :
    modMKZGSCLM m hm (modMKZGSCLM n hn f) = modMKZGSCLM n hn (modMKZGSCLM m hm f) := by
  ext x
  simp only [modMKZGSCLM, sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul, mkzGSCLM_comm]
  ring

/-- For `f ∈ C[0, 1)` and `n ≥ 1`, `\widetilde{D} (M_n f)` agrees on `[0, 1)` with the `CB01`
function `n (n + 1) (M_n f - M_{n+1} f)`. -/
noncomputable def wDMkzGSCLM (n : ℕ) (hn : 1 ≤ n) : CB01 →L[ℝ] CB01 :=
  ((n : ℝ) * ((n : ℝ) + 1)) • (mkzGSCLM n hn - mkzGSCLM (n + 1) (by omega))

theorem wD_extendIco_mkzGSCLM {n : ℕ} (hn : 1 ≤ n) (f : CB01) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wD (extendIco (mkzGSCLM n hn f)) x = extendIco (wDMkzGSCLM n hn f) x := by
  rw [wD_congr_Ico (fun t ht => extendIco_mkzGSCLM n hn f ht) hx, extendIco_of_mem _ hx]
  have hsub := mkzGSOp_sub_succ hn f hx
  have hnn : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  change wD (mkzGSOp n (extendIco f)) x =
    ((n : ℝ) * ((n : ℝ) + 1)) * (mkzGSOp n (extendIco f) x - mkzGSOp (n + 1) (extendIco f) x)
  field_simp [hnn] at hsub; linarith

/-- Explicit `CB01` linear operator realizing `\widetilde{D} \widetilde{M}_n` on `C[0, 1)`. -/
noncomputable def wDModMKZGSCLM (n : ℕ) (hn : 1 ≤ n) : CB01 →L[ℝ] CB01 :=
  ((n : ℝ) + 1) • wDMkzGSCLM (n + 1) (by omega) - (n : ℝ) • wDMkzGSCLM n hn

theorem wD_extendIco_modMKZGSCLM {n : ℕ} (hn : 1 ≤ n) (f : CB01) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wD (extendIco (modMKZGSCLM n hn f)) x = extendIco (wDModMKZGSCLM n hn f) x := by
  have heq : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      extendIco (modMKZGSCLM n hn f) t =
        ((n : ℝ) + 1) * mkzGSOp (n + 1) (extendIco f) t - (n : ℝ) * mkzGSOp n (extendIco f) t := by
    intro t ht
    rw [extendIco_modMKZGSCLM n hn f ht]
    exact modMKZGSOp_eq_linear_comb hn (intervalIntegrable_extendIco f) ht
  rw [wD_congr_Ico heq hx, extendIco_of_mem _ hx]
  have hsub1 : ∀ m, (hm : 1 ≤ m) → wD (mkzGSOp m (extendIco f)) x = wDMkzGSCLM m hm f ⟨x, hx⟩ := by
    intro m hm
    rw [← extendIco_of_mem (wDMkzGSCLM m hm f) hx, ← wD_extendIco_mkzGSCLM hm f hx]
    exact wD_congr_Ico (fun t ht => (extendIco_mkzGSCLM m hm f ht).symm) hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · have hM0 : ∀ m : ℕ, mkzGSOp m (extendIco f) 0 = f ⟨0, by norm_num⟩ := fun m => by
      rw [mkzGSOp_def, tsum_eq_single 0]
      · simp [mkzDurrmeyerCoeff_zero, extendIco_of_mem, mkzBasis_apply]
      · intro k hk; simp [mkzBasis_apply, zero_pow hk]
    change wD _ 0 =
      ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) *
        (mkzGSOp (n + 1) (extendIco f) 0 - mkzGSOp (n + 2) (extendIco f) 0)) -
      (n : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) *
        (mkzGSOp n (extendIco f) 0 - mkzGSOp (n + 1) (extendIco f) 0))
    simp [wD_apply, phiWeight_apply, hM0]
  · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
    have hhint := intervalIntegrable_extendIco f
    obtain ⟨Cn, hCn⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hhint
    obtain ⟨Cn1, hCn1⟩ := exists_poly_bound_mkzDurrmeyerCoeff (by omega : 1 ≤ n + 1) hhint
    have hfun : ∀ m, mkzGSOp m (extendIco f) =
        fun z => ∑' k, mkzDurrmeyerCoeff m k (extendIco f) * mkzBasis m k z :=
      fun m => funext (mkzGSOp_def m (extendIco f))
    have hd1_n : ∀ z ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (mkzGSOp n (extendIco f)) z := by
      intro z hz; rw [hfun]
      exact (hasDerivAt_tsum_mul_mkzBasis hCn ⟨by linarith [hz.1], hz.2⟩).differentiableAt
    have hd1_n1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (mkzGSOp (n + 1) (extendIco f)) z := by
      intro z hz; rw [hfun]
      exact (hasDerivAt_tsum_mul_mkzBasis hCn1 ⟨by linarith [hz.1], hz.2⟩).differentiableAt
    have hd2_n : DifferentiableAt ℝ (deriv (mkzGSOp n (extendIco f))) x := by
      rw [hfun]
      exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn
        ⟨by linarith [hxIoo.1], hxIoo.2⟩).differentiableAt
    have hd2_n1 : DifferentiableAt ℝ (deriv (mkzGSOp (n + 1) (extendIco f))) x := by
      rw [hfun]
      exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn1
        ⟨by linarith [hxIoo.1], hxIoo.2⟩).differentiableAt
    have hlin_d1 : deriv (fun t =>
        ((n : ℝ) + 1) * mkzGSOp (n + 1) (extendIco f) t - (n : ℝ) * mkzGSOp n (extendIco f) t)
        =ᶠ[𝓝 x] fun t => ((n : ℝ) + 1) * deriv (mkzGSOp (n + 1) (extendIco f)) t -
          (n : ℝ) * deriv (mkzGSOp n (extendIco f)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
      exact (((hd1_n1 t ht).hasDerivAt.const_mul ((n : ℝ) + 1)).sub
        ((hd1_n t ht).hasDerivAt.const_mul (n : ℝ))).deriv
    have hlin_d2 : deriv (deriv (fun t =>
        ((n : ℝ) + 1) * mkzGSOp (n + 1) (extendIco f) t - (n : ℝ) * mkzGSOp n (extendIco f) t)) x =
        ((n : ℝ) + 1) * deriv (deriv (mkzGSOp (n + 1) (extendIco f))) x -
        (n : ℝ) * deriv (deriv (mkzGSOp n (extendIco f))) x := by
      rw [hlin_d1.deriv_eq]
      exact ((hd2_n1.hasDerivAt.const_mul ((n : ℝ) + 1)).sub
        (hd2_n.hasDerivAt.const_mul (n : ℝ))).deriv
    change wD (fun t => ((n : ℝ) + 1) * mkzGSOp (n + 1) (extendIco f) t -
        (n : ℝ) * mkzGSOp n (extendIco f) t) x =
      ((n : ℝ) + 1) * wDMkzGSCLM (n + 1) (by omega) f ⟨x, hx⟩ -
      (n : ℝ) * wDMkzGSCLM n hn f ⟨x, hx⟩
    rw [wD_apply, hlin_d2, ← hsub1 (n + 1) (by omega), ← hsub1 n hn, wD_apply, wD_apply]
    ring

/-- Every `CB01` linear combination of `M_m f` (`m ≥ 1`) lies in `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_extendIco_mkzGSCLM {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    InW2PhiZero (extendIco (mkzGSCLM n hn f)) :=
  inW2PhiZero_congr_Ico (fun _ ht => (extendIco_mkzGSCLM n hn f ht).symm)
    (inW2PhiZero_mkzGSOp hn f)

/-- Every `\widetilde{M}_n f` (for `f ∈ C[0, 1)` and `n ≥ 1`) belongs to `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_extendIco_modMKZGSCLM {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    InW2PhiZero (extendIco (modMKZGSCLM n hn f)) := by
  have hint := intervalIntegrable_extendIco f
  obtain ⟨Cn, hCn⟩ := exists_poly_bound_mkzDurrmeyerCoeff hn hint
  obtain ⟨Cn1, hCn1⟩ := exists_poly_bound_mkzDurrmeyerCoeff (by omega : 1 ≤ n + 1) hint
  let g : ℝ → ℝ := fun t =>
    ((n : ℝ) + 1) * mkzGSOp (n + 1) (extendIco f) t - (n : ℝ) * mkzGSOp n (extendIco f) t
  have hcongr : ∀ t ∈ Set.Ico (0 : ℝ) 1, g t = extendIco (modMKZGSCLM n hn f) t := fun t ht => by
    rw [extendIco_modMKZGSCLM n hn f ht]
    exact (modMKZGSOp_eq_linear_comb hn hint ht).symm
  refine inW2PhiZero_congr_Ico hcongr ?_
  have hfun : ∀ m, mkzGSOp m (extendIco f) =
      fun z => ∑' k, mkzDurrmeyerCoeff m k (extendIco f) * mkzBasis m k z :=
    fun m => funext (mkzGSOp_def m (extendIco f))
  have hcont_g : ContinuousOn g (Set.Ico (0 : ℝ) 1) :=
    (extendIco_continuousOn (modMKZGSCLM n hn f)).congr fun t ht => hcongr t ht
  have hdiff1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g x := fun x hx => by
    have h1 : DifferentiableAt ℝ (mkzGSOp (n + 1) (extendIco f)) x := by
      rw [hfun]
      exact (hasDerivAt_tsum_mul_mkzBasis hCn1 ⟨by linarith [hx.1], hx.2⟩).differentiableAt
    have h2 : DifferentiableAt ℝ (mkzGSOp n (extendIco f)) x := by
      rw [hfun]
      exact (hasDerivAt_tsum_mul_mkzBasis hCn ⟨by linarith [hx.1], hx.2⟩).differentiableAt
    exact (h1.const_mul _).sub (h2.const_mul _)
  have hdiff2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) x := fun x hx => by
    have h1 : DifferentiableAt ℝ (deriv (mkzGSOp (n + 1) (extendIco f))) x := by
      rw [hfun]
      exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn1 ⟨by linarith [hx.1], hx.2⟩).differentiableAt
    have h2 : DifferentiableAt ℝ (deriv (mkzGSOp n (extendIco f))) x := by
      rw [hfun]
      exact (hasDerivAt_deriv_tsum_mul_mkzBasis hCn ⟨by linarith [hx.1], hx.2⟩).differentiableAt
    have hev : deriv g =ᶠ[𝓝 x] fun t =>
        ((n : ℝ) + 1) * deriv (mkzGSOp (n + 1) (extendIco f)) t -
        (n : ℝ) * deriv (mkzGSOp n (extendIco f)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have ht1 : DifferentiableAt ℝ (mkzGSOp (n + 1) (extendIco f)) t := by
        rw [hfun]
        exact (hasDerivAt_tsum_mul_mkzBasis hCn1 ⟨by linarith [ht.1], ht.2⟩).differentiableAt
      have ht2 : DifferentiableAt ℝ (mkzGSOp n (extendIco f)) t := by
        rw [hfun]
        exact (hasDerivAt_tsum_mul_mkzBasis hCn ⟨by linarith [ht.1], ht.2⟩).differentiableAt
      exact ((ht1.hasDerivAt.const_mul _).sub (ht2.hasDerivAt.const_mul _)).deriv
    exact ((h1.const_mul _).sub (h2.const_mul _)).congr_of_eventuallyEq hev
  have hwD_g : ∀ x ∈ Set.Ico (0 : ℝ) 1, wD g x = extendIco (wDModMKZGSCLM n hn f) x := by
    intro x hx
    rw [wD_congr_Ico hcongr hx, wD_extendIco_modMKZGSCLM hn f hx]
  have hcont_wD : ContinuousOn (wD g) (Set.Ico (0 : ℝ) 1) :=
    (extendIco_continuousOn (wDModMKZGSCLM n hn f)).congr fun x hx => hwD_g x hx
  have hcont_d1 : ContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => (hdiff2 x hx).continuousAt.continuousWithinAt
  have hcont_d2 : ContinuousOn (deriv (deriv g)) (Set.Ioo (0 : ℝ) 1) := by
    have hphi_cont : ContinuousOn phiWeight (Set.Ioo (0 : ℝ) 1) := by
      have : phiWeight = fun x : ℝ => x * (1 - x) ^ 2 := funext phiWeight_apply
      rw [this]; fun_prop
    refine ((hcont_wD.mono Set.Ioo_subset_Ico_self).div hphi_cont fun x hx => by
      rw [phiWeight_apply]
      exact (mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))).ne').congr fun x hx => ?_
    rw [Pi.div_apply, wD_apply]
    have hphi_ne : phiWeight x ≠ 0 := by
      rw [phiWeight_apply]; exact (mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))).ne'
    field_simp [hphi_ne]
  have hmem : MemLp (wD g) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    memLp_top_of_bound (hcont_wD.aestronglyMeasurable measurableSet_Ico) ‖wDModMKZGSCLM n hn f‖
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => by
        rw [Real.norm_eq_abs, hwD_g x hx]; exact abs_extendIco_le _ x)
  have htend0 : Tendsto (wD g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico (0 : ℝ) 1] 0 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact ⟨ht.1.le, ht.2⟩
    have h0 : wD g 0 = 0 := by simp [wD_apply, phiWeight_apply]
    simpa [h0] using (hcont_wD 0 ⟨le_rfl, zero_lt_one⟩).mono_left hnhds
  exact (inW2PhiZero_iff _).mpr ⟨(inW2Phi_iff _).mpr
    ⟨hcont_g, locallyAC_of_continuousOn_deriv hdiff1 hcont_d1,
     locallyAC_of_continuousOn_deriv hdiff2 hcont_d2, hmem⟩, htend0⟩

/-- Commutation `\widetilde{D} (\widetilde{M}_n (\widetilde{M}_n f)) =
\widetilde{M}_n (\widetilde{D} \widetilde{M}_n f)` in `CB01` form. -/
theorem wDModMKZGSCLM_comm_modMKZGSCLM {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    wDModMKZGSCLM n hn (modMKZGSCLM n hn f) = modMKZGSCLM n hn (wDModMKZGSCLM n hn f) := by
  ext x
  rw [← extendIco_of_mem _ x.2, ← wD_extendIco_modMKZGSCLM hn (modMKZGSCLM n hn f) x.2,
    wD_congr_Ico (fun t ht => extendIco_modMKZGSCLM n hn (modMKZGSCLM n hn f) ht) x.2,
    wD_modMKZGSOp_eq hn (inW2PhiZero_extendIco_modMKZGSCLM hn f) x.2,
    modMKZGSCLM_apply]
  rw [modMKZGSOp_def, modMKZGSOp_def]
  exact tsum_congr fun k => by
    rw [mkzDurrmeyerCoeff_congr_Ico (fun t ht => wD_extendIco_modMKZGSCLM hn f ht)]

/-- Higher-order regularity: for `f ∈ C[0, 1)` and `n ≥ 1`, `\widetilde{D} (\widetilde{M}_n^2 f)`
belongs to `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_wD_modMKZGSCLM_sq {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    InW2PhiZero (wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn f)))) := by
  have heq : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      extendIco (modMKZGSCLM n hn (wDModMKZGSCLM n hn f)) x =
        wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn f))) x := fun x hx => by
    rw [wD_extendIco_modMKZGSCLM hn (modMKZGSCLM n hn f) hx, wDModMKZGSCLM_comm_modMKZGSCLM hn f]
  exact inW2PhiZero_congr_Ico heq (inW2PhiZero_extendIco_modMKZGSCLM hn (wDModMKZGSCLM n hn f))

/-- Third-order regularity for `\widetilde{M}_n^3 f` (used in Lemma 6.1 / Theorem 1.2):
`\widetilde{D}^2 (\widetilde{M}_n^3 f)` belongs to `W^2_0(\varphi)[0, 1)`. -/
theorem inW2PhiZero_wD_sq_modMKZGSCLM_cube {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    InW2PhiZero
      (wD (wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f)))))) := by
  have heq1 : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f)))) x =
        extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (wDModMKZGSCLM n hn f))) x := fun x hx => by
    rw [wD_extendIco_modMKZGSCLM hn _ hx, wDModMKZGSCLM_comm_modMKZGSCLM hn _,
      wDModMKZGSCLM_comm_modMKZGSCLM hn _]
  have heq2 : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      extendIco (modMKZGSCLM n hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f))) x =
        wD (wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f))))) x := by
    intro x hx
    rw [wD_congr_Ico heq1 hx, wD_extendIco_modMKZGSCLM hn _ hx,
      wDModMKZGSCLM_comm_modMKZGSCLM hn _]
  exact inW2PhiZero_congr_Ico heq2
    (inW2PhiZero_extendIco_modMKZGSCLM hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f)))

end

end Papers.arxiv_2506_14392
