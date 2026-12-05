module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_13695.ConesAndAmann

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Variable Characterizations and Concrete Examples (Section 1)

Formalization of Lemma 1, Theorem 1,
Proposition 1, Remark 1, Theorem 2, and the one-variable examples (and erratum counterexamples)
of Section 1 of Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive
Functions* (`arXiv:2501.13695`).

## Source notes

- In Section 1 (p. 4), `x ↦ x^2 / 2 + cos x` is listed among functions superadditive on `[0, ∞)`.
  At `x = 0`, its value is `1 > 0`, so `f(0 + 0) = 1 < 2 = f(0) + f(0)` fails superadditivity
  (`not_isSuperadditiveOn_half_sq_add_cos`), whereas `x ↦ x^2 / 2 - cos x` is strongly
  superadditive (`half_sq_sub_cos_isStronglySuperadditiveOn`).
- In Remark 1, `x ↦ x^2 / 2 ± log (1 + x)` are referred to as strongly
  subadditive, which is a slip for strong superadditivity
  (`half_sq_add_log_one_add_isStronglySuperadditiveOn`,
  `half_sq_sub_log_one_add_isStronglySuperadditiveOn`, and
  `not_isStronglySubadditiveOn_half_sq_add_log_one_add`).
- The functions `e - (1 + x)^(1/x)` and `x * Γ(x) - 1` from Section 1 (p. 4) are formalized via
  their continuous extensions to `[0, ∞)` (`oneAddRpowInv` and `x ↦ Real.Gamma (x + 1) - 1`, with
  `mul_gamma_sub_one_eq_on_pos` recording the identity on `(0, ∞)`).
-/

@[expose] public section

namespace Papers.arxiv_2501_13695

open Filter Set Topology

section OneVariable

/-- **Lemma 1**: a continuous function `f : [0, ∞) → ℝ` is convex on `[0, ∞)`
if and only if `secondDiffOp x y f z ≥ 0` for all `x, y, z ≥ 0`. -/
theorem convexOn_Ici_zero_iff_secondDiffOp_nonneg {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) :
    ConvexOn ℝ (Ici 0) f ↔ ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ secondDiffOp x y f z := by
  constructor
  · intro hf x y z hx hy hz
    rw [secondDiffOp_eq]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · have hxy_pos : 0 < x + y := by linarith
        have hxyz_mem : x + y + z ∈ Ici (0 : ℝ) := by change 0 ≤ x + y + z; linarith
        have h1 := hf.2 hz hxyz_mem
          (by positivity : 0 ≤ y / (x + y)) (by positivity : 0 ≤ x / (x + y)) (by field_simp; ring)
        have h2 := hf.2 hz hxyz_mem
          (by positivity : 0 ≤ x / (x + y)) (by positivity : 0 ≤ y / (x + y)) (by field_simp)
        simp only [smul_eq_mul] at h1 h2
        have harg1 : y / (x + y) * z + x / (x + y) * (x + y + z) = x + z := by
          field_simp; ring
        have harg2 : x / (x + y) * z + y / (x + y) * (x + y + z) = y + z := by
          field_simp; ring
        rw [harg1] at h1
        rw [harg2] at h2
        have hsum : y / (x + y) * f z + x / (x + y) * f (x + y + z) +
            (x / (x + y) * f z + y / (x + y) * f (x + y + z)) = f z + f (x + y + z) := by
          field_simp; ring
        linarith
  · intro hdiff
    have hmid : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ),
        f ((a + b) / 2) ≤ (f a + f b) / 2 := by
      intro a ha b hb
      rcases le_total a b with hab | hba
      · have h := hdiff (x := (b - a) / 2) (y := (b - a) / 2) (z := a)
          (by linarith) (by linarith) ha
        rw [secondDiffOp_eq] at h
        have h1 : (b - a) / 2 + (b - a) / 2 + a = b := by ring
        have h2 : (b - a) / 2 + a = (a + b) / 2 := by ring
        rw [h1, h2] at h
        linarith
      · have h := hdiff (x := (a - b) / 2) (y := (a - b) / 2) (z := b)
          (by linarith) (by linarith) hb
        rw [secondDiffOp_eq] at h
        have h1 : (a - b) / 2 + (a - b) / 2 + b = a := by ring
        have h2 : (a - b) / 2 + b = (a + b) / 2 := by ring
        rw [h1, h2] at h
        linarith
    have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ),
        let t : ℝ := (k : ℝ) / (2 : ℝ) ^ n
        f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b := by
      intro n
      induction n with
      | zero =>
        intro k hk a _ b _
        interval_cases k
        · simp
        · simp
      | succ n ih =>
        intro k hk a ha b hb
        dsimp only
        have hmid_ab : (a + b) / 2 ∈ Ici (0 : ℝ) := by
          have : 0 ≤ a := ha
          have : 0 ≤ b := hb
          change 0 ≤ (a + b) / 2
          linarith
        rcases le_or_gt k (2 ^ n) with hle | hgt
        · have hk' : k ≤ 2 ^ n := hle
          have h1 := ih k hk' a ha _ hmid_ab
          dsimp only at h1
          have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          have harg : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * a +
              ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * b =
              (1 - (k : ℝ) / (2 : ℝ) ^ n) * a + ((k : ℝ) / (2 : ℝ) ^ n) * ((a + b) / 2) := by
            rw [hpow]; ring
          rw [harg]
          refine h1.trans ?_
          have htnonneg : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
          have hm := hmid a ha b hb
          rw [hpow]
          have halg : (1 - (k : ℝ) / (2 : ℝ) ^ n) * f a +
              ((k : ℝ) / (2 : ℝ) ^ n) * ((f a + f b) / 2) =
              (1 - (k : ℝ) / (2 * (2 : ℝ) ^ n)) * f a +
                ((k : ℝ) / (2 * (2 : ℝ) ^ n)) * f b := by ring
          nlinarith
        · set m := k - 2 ^ n
          have hm_le : m ≤ 2 ^ n := by omega
          have hk_eq : (k : ℝ) = (2 : ℝ) ^ n + (m : ℝ) := by
            have : k = 2 ^ n + m := by omega
            exact_mod_cast this
          have h1 := ih m hm_le _ hmid_ab b hb
          dsimp only at h1
          have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          have harg : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * a +
              ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * b =
              (1 - (m : ℝ) / (2 : ℝ) ^ n) * ((a + b) / 2) + ((m : ℝ) / (2 : ℝ) ^ n) * b := by
            rw [hk_eq, hpow]
            field_simp [h2ne]
            ring
          rw [harg]
          refine h1.trans ?_
          have hmt1 : (m : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast hm_le
          have hm := hmid a ha b hb
          rw [hk_eq, hpow]
          have halg : (1 - ((2 : ℝ) ^ n + (m : ℝ)) / (2 * (2 : ℝ) ^ n)) * f a +
              (((2 : ℝ) ^ n + (m : ℝ)) / (2 * (2 : ℝ) ^ n)) * f b -
              ((1 - (m : ℝ) / (2 : ℝ) ^ n) * ((f a + f b) / 2) +
                ((m : ℝ) / (2 : ℝ) ^ n) * f b) = 0 := by
            field_simp [h2ne]
            ring
          nlinarith
    refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have hu_eq : u = 1 - v := by linarith
    rw [hu_eq]
    have hv1 : v ≤ 1 := by linarith
    let k : ℕ → ℕ := fun n ↦ Nat.floor (v * (2 : ℝ) ^ n)
    let t : ℕ → ℝ := fun n ↦ (k n : ℝ) / (2 : ℝ) ^ n
    have hk_le : ∀ n : ℕ, k n ≤ 2 ^ n := fun n ↦ by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
      refine (Nat.floor_le (by positivity)).trans ?_
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have ht_tendsto : Tendsto t atTop (𝓝 v) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlow : (k n : ℝ) ≤ v * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have hhigh : v * (2 : ℝ) ^ n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h2n).mpr hlow))]
      have hdiv : (v * (2 : ℝ) ^ n) / (2 : ℝ) ^ n ≤ ((k n : ℝ) + 1) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hhigh.le h2n.le
      rw [mul_div_cancel_right₀ _ h2n.ne', add_div, ← one_div_pow] at hdiv
      linarith
    have harg_mem : ∀ n : ℕ, (1 - t n) * a + t n * b ∈ Ici (0 : ℝ) := fun n ↦ by
      have ht0 : 0 ≤ t n := by positivity
      have ht1 : t n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hk_le n
      exact convex_Ici 0 ha hb (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 (t n))
    have hlim_mem : (1 - v) * a + v * b ∈ Ici (0 : ℝ) :=
      convex_Ici 0 ha hb (sub_nonneg.mpr hv1) hv (sub_add_cancel 1 v)
    have harg_tendsto : Tendsto (fun n ↦ (1 - t n) * a + t n * b) atTop
        (𝓝 ((1 - v) * a + v * b)) :=
      ((tendsto_const_nhds.sub ht_tendsto).mul tendsto_const_nhds).add
        (ht_tendsto.mul tendsto_const_nhds)
    have hlhs : Tendsto (fun n ↦ f ((1 - t n) * a + t n * b)) atTop
        (𝓝 (f ((1 - v) * a + v * b))) :=
      (hf_cont.continuousWithinAt hlim_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨harg_tendsto, Eventually.of_forall harg_mem⟩)
    have hrhs : Tendsto (fun n ↦ (1 - t n) * f a + t n * f b) atTop
        (𝓝 ((1 - v) * f a + v * f b)) :=
      ((tendsto_const_nhds.sub ht_tendsto).mul tendsto_const_nhds).add
        (ht_tendsto.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun n ↦ hdyadic n (k n) (hk_le n) a ha b hb)

/-- **Theorem 1 (strong superadditivity on `[0, ∞)`)**:
a continuous function `Φ : [0, ∞) → ℝ` is strongly superadditive on `[0, ∞)` if and only if
`Φ` is convex on `[0, ∞)` and `Φ 0 ≤ 0`. -/
theorem isStronglySuperadditiveOn_Ici_zero_iff {Φ : ℝ → ℝ}
    (hf_cont : ContinuousOn Φ (Ici 0)) :
    IsStronglySuperadditiveOn nonnegConeReal Φ ↔ ConvexOn ℝ (Ici 0) Φ ∧ Φ 0 ≤ 0 := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (show (0 : ℝ) ∈ nonnegConeReal by simp),
    convexOn_Ici_zero_iff_secondDiffOp_nonneg hf_cont, and_comm]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · intro x y z hx hy hz
    rw [secondDiffOp_eq]
    linarith [h hx hy hz]
  · intro x y z hx hy hz
    have hxyz := h hx hy hz
    rw [secondDiffOp_eq] at hxyz
    linarith

/-- **Theorem 1 (strong subadditivity on `[0, ∞)`)**:
a continuous function `Φ : [0, ∞) → ℝ` is strongly subadditive on `[0, ∞)` if and only if
`Φ` is concave on `[0, ∞)` and `0 ≤ Φ 0`. -/
theorem isStronglySubadditiveOn_Ici_zero_iff {Φ : ℝ → ℝ}
    (hf_cont : ContinuousOn Φ (Ici 0)) :
    IsStronglySubadditiveOn nonnegConeReal Φ ↔ ConcaveOn ℝ (Ici 0) Φ ∧ 0 ≤ Φ 0 := by
  rw [← neg_neg Φ, ← isStronglySuperadditiveOn_iff_neg,
    isStronglySuperadditiveOn_Ici_zero_iff hf_cont.neg]
  simp only [Pi.neg_apply, neg_nonpos, neg_convexOn_iff, neg_neg]

/-- **Proposition 1 (second-difference lower bound)**: if `f : ℝ → ℝ` is
`α`-strongly convex on `[0, ∞)`, then `f (x + z) + f (y + z) + α * x * y ≤ f (x + y + z) + f z`
for all `x, y, z ≥ 0`. -/
theorem strongConvexOn_Ici_zero_secondDiffOp {α : ℝ} {f : ℝ → ℝ}
    (hf : StrongConvexOn (Ici 0) α f)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    f (x + z) + f (y + z) + α * x * y ≤ f (x + y + z) + f z := by
  let g : ℝ → ℝ := fun t ↦ f t - α / 2 * ‖t‖ ^ 2
  have hg_conv : ConvexOn ℝ (Ici 0) g :=
    (strongConvexOn_iff_convex.mp hf).congr fun t _ ↦ by simp [g]
  have hg_diff : 0 ≤ secondDiffOp x y g z := by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [secondDiffOp_eq]
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [secondDiffOp_eq]
      · have hxy_pos : 0 < x + y := by linarith
        have hxyz_mem : x + y + z ∈ Ici (0 : ℝ) := by change 0 ≤ x + y + z; linarith
        have h1 := hg_conv.2 hz hxyz_mem
          (by positivity : 0 ≤ y / (x + y)) (by positivity : 0 ≤ x / (x + y)) (by field_simp; ring)
        have h2 := hg_conv.2 hz hxyz_mem
          (by positivity : 0 ≤ x / (x + y)) (by positivity : 0 ≤ y / (x + y)) (by field_simp)
        simp only [smul_eq_mul] at h1 h2
        have harg1 : y / (x + y) * z + x / (x + y) * (x + y + z) = x + z := by
          field_simp; ring
        have harg2 : x / (x + y) * z + y / (x + y) * (x + y + z) = y + z := by
          field_simp; ring
        rw [harg1] at h1
        rw [harg2] at h2
        have hsum : y / (x + y) * g z + x / (x + y) * g (x + y + z) +
            (x / (x + y) * g z + y / (x + y) * g (x + y + z)) = g z + g (x + y + z) := by
          field_simp; ring
        rw [secondDiffOp_eq]
        linarith
  rw [secondDiffOp_eq] at hg_diff
  simp only [g, Real.norm_eq_abs, sq_abs] at hg_diff
  linarith

/-- **Proposition 1 (strong superadditivity consequence)**: if
`0 ≤ α`, `f` is `α`-strongly convex on `[0, ∞)`, and `f 0 ≤ 0`, then `f` is strongly
superadditive on `[0, ∞)`. -/
theorem strongConvexOn_Ici_zero_isStronglySuperadditiveOn {α : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hf : StrongConvexOn (Ici 0) α f) (hf0 : f 0 ≤ 0) :
    IsStronglySuperadditiveOn nonnegConeReal f := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (show (0 : ℝ) ∈ nonnegConeReal by simp)]
  refine ⟨hf0, fun x y z hx hy hz ↦ ?_⟩
  have h := strongConvexOn_Ici_zero_secondDiffOp hf hx hy hz
  have hαxy : 0 ≤ α * x * y := mul_nonneg (mul_nonneg hα hx) hy
  linarith

/-- Dual of Proposition 1 (second-difference upper bound) for `α`-strongly concave functions on
`[0, ∞)`. -/
theorem strongConcaveOn_Ici_zero_secondDiffOp {α : ℝ} {f : ℝ → ℝ}
    (hf : StrongConcaveOn (Ici 0) α f)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    f (x + y + z) + f z + α * x * y ≤ f (x + z) + f (y + z) := by
  have h := strongConvexOn_Ici_zero_secondDiffOp hf.neg hx hy hz
  simp only [Pi.neg_apply] at h
  linarith

/-- Dual of Proposition 1 (strong subadditivity consequence) for `α`-strongly concave functions on
`[0, ∞)`. -/
theorem strongConcaveOn_Ici_zero_isStronglySubadditiveOn {α : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hf : StrongConcaveOn (Ici 0) α f) (hf0 : 0 ≤ f 0) :
    IsStronglySubadditiveOn nonnegConeReal f := by
  rw [← neg_neg f, ← isStronglySuperadditiveOn_iff_neg]
  exact strongConvexOn_Ici_zero_isStronglySuperadditiveOn hα hf.neg (by simp [hf0])

private theorem monotoneOn_deriv_of_convexOn_Ioi {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) f) (hdiff : DifferentiableOn ℝ f (Ioi 0)) :
    MonotoneOn (deriv f) (Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  have ha' : 0 < a := mem_Ioi.mp ha
  have hb' : 0 < b := mem_Ioi.mp hb
  have hda : HasDerivAt f (deriv f a) a :=
    ((hdiff a ha).differentiableAt (isOpen_Ioi.mem_nhds ha)).hasDerivAt
  have hdb : HasDerivAt f (deriv f b) b :=
    ((hdiff b hb).differentiableAt (isOpen_Ioi.mem_nhds hb)).hasDerivAt
  have hlim_a : Tendsto (fun t : ℝ ↦ (f t - f a) / (t - a)) (𝓝[>] a) (𝓝 (deriv f a)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hda).mono_left
      (nhdsWithin_mono a (fun _ (ht : _ ∈ Ioi a) ↦ ne_of_gt (mem_Ioi.mp ht)))
    have h1_eq : slope f a = fun t : ℝ ↦ (f t - f a) / (t - a) := by
      ext t; dsimp [slope]; simp [div_eq_inv_mul]
    rwa [h1_eq] at h1
  have hlim_b : Tendsto (fun t : ℝ ↦ (f t - f b) / (t - b)) (𝓝[<] b) (𝓝 (deriv f b)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hdb).mono_left
      (nhdsWithin_mono b (fun _ (ht : _ ∈ Iio b) ↦ ne_of_lt (mem_Iio.mp ht)))
    have h1_eq : slope f b = fun t : ℝ ↦ (f t - f b) / (t - b) := by
      ext t; dsimp [slope]; simp [div_eq_inv_mul]
    rwa [h1_eq] at h1
  have hsec_a : deriv f a ≤ (f b - f a) / (b - a) := by
    refine le_of_tendsto hlim_a ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
    have hslope := ConvexOn.slope_mono_adjacent hconv
      (Ioi_subset_Ici_self ha) (Ioi_subset_Ici_self hb) ht.1 ht.2
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)] at hslope
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr hlt)]
    nlinarith [ht.1, ht.2, hlt]
  have hsec_b : (f b - f a) / (b - a) ≤ deriv f b := by
    refine ge_of_tendsto hlim_b ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    have hslope := ConvexOn.slope_mono_adjacent hconv
      (Ioi_subset_Ici_self ha) (Ioi_subset_Ici_self hb) ht.1 ht.2
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)] at hslope
    have hneg : (f b - f t) / (b - t) = (f t - f b) / (t - b) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [← hneg, div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr ht.2)]
    nlinarith [ht.1, ht.2, hlt]
  exact hsec_a.trans hsec_b

/-- **Theorem 2 (differentiable strong subadditivity on `[0, ∞)`)**: a function `Φ` continuous
on `[0, ∞)` and differentiable
on `(0, ∞)` is strongly subadditive on `[0, ∞)` if and only if `0 ≤ Φ 0` and `deriv Φ` is
antitone on `(0, ∞)`. -/
theorem isStronglySubadditiveOn_Ici_zero_iff_antitoneOn_deriv {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Ici 0)) (hdiff : DifferentiableOn ℝ Φ (Ioi 0)) :
    IsStronglySubadditiveOn nonnegConeReal Φ ↔ 0 ≤ Φ 0 ∧ AntitoneOn (deriv Φ) (Ioi 0) := by
  rw [isStronglySubadditiveOn_Ici_zero_iff hcont, and_comm]
  refine and_congr_right' ⟨fun hconc ↦ ?_, fun hanti ↦ ?_⟩
  · have hmono := monotoneOn_deriv_of_convexOn_Ioi hconc.neg hdiff.neg
    intro a ha b hb hab
    have h1 := hmono ha hb hab
    have hd_neg : ∀ x ∈ Ioi (0 : ℝ), deriv (-Φ) x = -deriv Φ x := fun x hx ↦
      ((hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.neg.deriv
    rw [hd_neg a ha, hd_neg b hb] at h1
    linarith
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont ?_ (by rwa [interior_Ici])
    rwa [interior_Ici]

/-- **Theorem 2 (differentiable strong superadditivity on `[0, ∞)`)**: a function `Φ` continuous
on `[0, ∞)` and differentiable
on `(0, ∞)` is strongly superadditive on `[0, ∞)` if and only if `Φ 0 ≤ 0` and `deriv Φ` is
monotone on `(0, ∞)`. -/
theorem isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Ici 0)) (hdiff : DifferentiableOn ℝ Φ (Ioi 0)) :
    IsStronglySuperadditiveOn nonnegConeReal Φ ↔ Φ 0 ≤ 0 ∧ MonotoneOn (deriv Φ) (Ioi 0) := by
  rw [isStronglySuperadditiveOn_Ici_zero_iff hcont, and_comm]
  refine and_congr_right' ⟨fun hconv ↦ monotoneOn_deriv_of_convexOn_Ioi hconv hdiff, fun hmono ↦ ?_⟩
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont ?_ (by rwa [interior_Ici])
  rwa [interior_Ici]

/-- **Remark 1 (first inequality)**: for all `x, y, z ≥ 0`,
`exp (-x * y) ≤ ((1 + z) * (1 + x + y + z)) / ((1 + x + z) * (1 + y + z)) ≤ exp (x * y)`. -/
theorem exp_mul_bounds_log_one_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.exp (-x * y) ≤ ((1 + z) * (1 + x + y + z)) / ((1 + x + z) * (1 + y + z)) ∧
      ((1 + z) * (1 + x + y + z)) / ((1 + x + z) * (1 + y + z)) ≤ Real.exp (x * y) := by
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) := fun t ht ↦
    (Real.continuousAt_log (by linarith [mem_Ici.mp ht])).comp_continuousWithinAt
      ((continuous_const.add continuous_id).continuousWithinAt)
  have hplus_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) (Ici 0) :=
    ((continuous_pow 2 |>.div_const 2).continuousOn).add hlog_cont
  have hminus_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) (Ici 0) :=
    ((continuous_pow 2 |>.div_const 2).continuousOn).sub hlog_cont
  have hplus_conv : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hplus_cont ?_ ?_
    · rw [interior_Ici]
      intro t ht
      have hpos : (1 : ℝ) + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      exact (((differentiableAt_id.pow 2).div_const 2).add
        ((differentiableAt_id.const_add 1).log hpos)).differentiableWithinAt
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : 0 < a := mem_Ioi.mp ha
      have hb' : 0 < b := mem_Ioi.mp hb
      have hposa : (1 : ℝ) + a ≠ 0 := by linarith
      have hposb : (1 : ℝ) + b ≠ 0 := by linarith
      have hda : deriv (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) a = a + (1 + a)⁻¹ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) (a + (1 + a)⁻¹) a := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) a a := by
            convert (hasDerivAt_pow 2 a).div_const 2 using 1
            simp
          have hl : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + a)⁻¹ a := by
            have h0 := ((hasDerivAt_id a).const_add 1).log hposa
            simpa [id_eq, one_div] using h0
          exact hp.add hl
        exact h1.deriv
      have hdb : deriv (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) b = b + (1 + b)⁻¹ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) (b + (1 + b)⁻¹) b := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) b b := by
            convert (hasDerivAt_pow 2 b).div_const 2 using 1
            simp
          have hl : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + b)⁻¹ b := by
            have h0 := ((hasDerivAt_id b).const_add 1).log hposb
            simpa [id_eq, one_div] using h0
          exact hp.add hl
        exact h1.deriv
      rw [hda, hdb]
      have hdiff_inv : (1 + a)⁻¹ - (1 + b)⁻¹ = (b - a) / ((1 + a) * (1 + b)) := by
        rw [inv_sub_inv hposa hposb]
        ring
      have hbound : (b - a) / ((1 + a) * (1 + b)) ≤ b - a := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_pos ha' hb']
      linarith
  have hminus_conv : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hminus_cont ?_ ?_
    · rw [interior_Ici]
      intro t ht
      have hpos : (1 : ℝ) + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      exact (((differentiableAt_id.pow 2).div_const 2).sub
        ((differentiableAt_id.const_add 1).log hpos)).differentiableWithinAt
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : 0 < a := mem_Ioi.mp ha
      have hb' : 0 < b := mem_Ioi.mp hb
      have hposa : (1 : ℝ) + a ≠ 0 := by linarith
      have hposb : (1 : ℝ) + b ≠ 0 := by linarith
      have hda : deriv (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) a = a - (1 + a)⁻¹ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) (a - (1 + a)⁻¹) a := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) a a := by
            convert (hasDerivAt_pow 2 a).div_const 2 using 1
            simp
          have hl : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + a)⁻¹ a := by
            have h0 := ((hasDerivAt_id a).const_add 1).log hposa
            simpa [id_eq, one_div] using h0
          exact hp.sub hl
        exact h1.deriv
      have hdb : deriv (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) b = b - (1 + b)⁻¹ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) (b - (1 + b)⁻¹) b := by
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) b b := by
            convert (hasDerivAt_pow 2 b).div_const 2 using 1
            simp
          have hl : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + b)⁻¹ b := by
            have h0 := ((hasDerivAt_id b).const_add 1).log hposb
            simpa [id_eq, one_div] using h0
          exact hp.sub hl
        exact h1.deriv
      rw [hda, hdb]
      have hinv : (1 + b)⁻¹ ≤ (1 + a)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith
  have h1 := ((convexOn_Ici_zero_iff_secondDiffOp_nonneg hplus_cont).mp hplus_conv) hx hy hz
  have h2 := ((convexOn_Ici_zero_iff_secondDiffOp_nonneg hminus_cont).mp hminus_conv) hx hy hz
  rw [secondDiffOp_eq] at h1 h2
  have hquad_id : (x + y + z) ^ 2 / 2 - (x + z) ^ 2 / 2 - (y + z) ^ 2 / 2 + z ^ 2 / 2 = x * y := by
    ring
  simp only [add_assoc] at h1 h2
  have hlog1 : -x * y ≤
      Real.log (((1 + z) * (1 + x + y + z)) / ((1 + x + z) * (1 + y + z))) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [add_assoc] at h1 ⊢
    linarith
  have hlog2 : Real.log (((1 + z) * (1 + x + y + z)) / ((1 + x + z) * (1 + y + z))) ≤
      x * y := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [add_assoc] at h2 ⊢
    linarith
  refine ⟨?_, ?_⟩
  · have h3 := Real.exp_le_exp.mpr hlog1
    rwa [Real.exp_log (by positivity)] at h3
  · have h3 := Real.exp_le_exp.mpr hlog2
    rwa [Real.exp_log (by positivity)] at h3

/-- **Remark 1 (second inequality)**: if `Φ : ℝ → ℝ` is continuous on `[0, ∞)`
and differentiable on `(0, ∞)` with `L`-Lipschitz derivative `Φ'`, then
`|secondDiffOp x y Φ z| ≤ L * x * y` for all `x, y, z ≥ 0`. -/
theorem abs_secondDiffOp_le_of_lipschitz_deriv {Φ Φ' : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn Φ (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt Φ (Φ' t) (Ici 0) t)
    (hlip : ∀ a ∈ Ioi (0 : ℝ), ∀ b ∈ Ioi (0 : ℝ), |Φ' a - Φ' b| ≤ L * |a - b|)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |secondDiffOp x y Φ z| ≤ L * x * y := by
  have hcont_quad : ∀ s : ℝ, ContinuousOn (fun t : ℝ ↦ L / 2 * t ^ 2 + s * Φ t) (Ici 0) :=
    fun s ↦ ((continuous_pow 2 |>.const_mul (L / 2)).continuousOn).add (hcont.const_smul s)
  have hmono_quad : ∀ s : ℝ, |s| = 1 →
      ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ L / 2 * t ^ 2 + s * Φ t) := by
    intro s hs_abs
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (hcont_quad s) ?_ ?_
    · rw [interior_Ici]
      intro t ht
      have hdt := (hderiv t ht).hasDerivAt (Ici_mem_nhds ht)
      exact (((differentiableAt_id.pow 2).const_mul (L / 2)).add
        (hdt.differentiableAt.const_mul s)).differentiableWithinAt
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : 0 < a := mem_Ioi.mp ha
      have hb' : 0 < b := mem_Ioi.mp hb
      have hda_has : HasDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2 + s * Φ t) (L * a + s * Φ' a) a := by
        have hdt := (hderiv a ha).hasDerivAt (Ici_mem_nhds ha)
        convert ((hasDerivAt_pow 2 a).const_mul (L / 2)).add (hdt.const_mul s) using 1
        ring
      have hdb_has : HasDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2 + s * Φ t) (L * b + s * Φ' b) b := by
        have hdt := (hderiv b hb).hasDerivAt (Ici_mem_nhds hb)
        convert ((hasDerivAt_pow 2 b).const_mul (L / 2)).add (hdt.const_mul s) using 1
        ring
      rw [hda_has.deriv, hdb_has.deriv]
      have hlip_ab : |Φ' a - Φ' b| ≤ L * (b - a) := by
        have h1 := hlip a ha b hb
        rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
        exact h1
      have hs_bound : -(L * (b - a)) ≤ s * (Φ' b - Φ' a) := by
        have h2 : |s * (Φ' b - Φ' a)| ≤ L * (b - a) := by
          rw [abs_mul, hs_abs, one_mul, abs_sub_comm]
          exact hlip_ab
        exact (abs_le.mp h2).1
      linarith
  have hplus := hmono_quad 1 (by simp)
  have hminus := hmono_quad (-1) (by simp)
  have h1 := ((convexOn_Ici_zero_iff_secondDiffOp_nonneg (hcont_quad 1)).mp hplus) hx hy hz
  have h2 := ((convexOn_Ici_zero_iff_secondDiffOp_nonneg (hcont_quad (-1))).mp hminus) hx hy hz
  rw [secondDiffOp_eq] at h1 h2
  have hquad_id : L / 2 * (x + y + z) ^ 2 - L / 2 * (x + z) ^ 2 - L / 2 * (y + z) ^ 2 +
      L / 2 * z ^ 2 = L * x * y := by ring
  have halg1 : -(L * x * y) ≤ secondDiffOp x y Φ z := by
    rw [secondDiffOp_eq]; linarith
  have halg2 : secondDiffOp x y Φ z ≤ L * x * y := by
    rw [secondDiffOp_eq]; linarith
  exact abs_le.mpr ⟨halg1, halg2⟩

/-! ### Concrete One-Variable Examples (Section 1) -/

/-- `x ↦ m * x + n + p * x ^ α` is strongly subadditive on `[0, ∞)` for `α ∈ [0, 1]`, `m ∈ ℝ`,
and `n, p ≥ 0`. -/
theorem affine_add_rpow_isStronglySubadditiveOn {α m n p : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hn : 0 ≤ n) (hp : 0 ≤ p) :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ m * x + n + p * x ^ α) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ m * x + n + p * x ^ α) (Ici 0) := by
    rcases eq_or_lt_of_le hα.1 with hα0 | hα_pos
    · have heq : (fun x : ℝ ↦ m * x + n + p * x ^ α) = fun x : ℝ ↦ m * x + n + p := by
        ext x; rw [← hα0, Real.rpow_zero, mul_one]
      rw [heq]; fun_prop
    · refine ((continuous_const.mul continuous_id).add continuous_const).continuousOn.add ?_
      exact continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun _ _ ↦ Or.inr hα_pos)
  rw [isStronglySubadditiveOn_Ici_zero_iff hcont]
  refine ⟨?_, ?_⟩
  · have hconc_rpow : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ α) :=
      Real.concaveOn_rpow hα.1 hα.2
    have haff : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ m * x + n) :=
      ((LinearMap.mulLeft ℝ m).concaveOn (convex_Ici 0)).add (concaveOn_const n (convex_Ici 0))
    exact haff.add (hconc_rpow.smul hp)
  · by_cases hα0 : α = 0
    · subst hα0; simp; linarith
    · rw [Real.zero_rpow hα0]; simp only [mul_zero, zero_add, add_zero]; exact hn

/-- `x ↦ 1 - Real.sqrt (1 + α * x ^ 2)` is strongly subadditive on `[0, ∞)` for `α > 0`. -/
theorem one_sub_sqrt_one_add_mul_sq_isStronglySubadditiveOn {α : ℝ} (hα : 0 < α) :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ 1 - Real.sqrt (1 + α * x ^ 2)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 - Real.sqrt (1 + α * x ^ 2)) (Ici 0) := by
    fun_prop
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ 1 - Real.sqrt (1 + α * x ^ 2)) (Ioi 0) := by
    intro x _
    have hpos : 0 < 1 + α * x ^ 2 := by positivity
    exact ((differentiableAt_const 1).sub
      (((differentiableAt_const 1).add
        ((differentiableAt_id.pow 2).const_mul α)).sqrt hpos.ne')).differentiableWithinAt
  rw [isStronglySubadditiveOn_Ici_zero_iff_antitoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, ?_⟩
  intro a ha b hb hab
  have ha' : 0 < a := mem_Ioi.mp ha
  have hb' : 0 < b := mem_Ioi.mp hb
  have hd : ∀ x : ℝ, deriv (fun t : ℝ ↦ 1 - Real.sqrt (1 + α * t ^ 2)) x =
      -(α * x) / Real.sqrt (1 + α * x ^ 2) := fun x ↦ by
    have hpos : 0 < 1 + α * x ^ 2 := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + α * t ^ 2) (2 * α * x) x := by
      convert (hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).const_mul α) using 1
      ring
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.sqrt (1 + α * t ^ 2))
        (0 - (2 * α * x) / (2 * Real.sqrt (1 + α * x ^ 2))) x :=
      (hasDerivAt_const x 1).sub (hinner.sqrt hpos.ne')
    rw [h1.deriv]
    ring
  rw [hd a, hd b, neg_div, neg_div, neg_le_neg_iff]
  have hsqa : 0 < Real.sqrt (1 + α * a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqb : 0 < Real.sqrt (1 + α * b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hsqa hsqb]
  have hsq_le : a * Real.sqrt (1 + α * b ^ 2) ≤ b * Real.sqrt (1 + α * a ^ 2) := by
    rw [← Real.sqrt_sq ha'.le, ← Real.sqrt_sq hb'.le, ← Real.sqrt_mul (sq_nonneg a),
      ← Real.sqrt_mul (sq_nonneg b)]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.sq_sqrt (sq_nonneg a), Real.sq_sqrt (sq_nonneg b)]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hmul := mul_le_mul_of_nonneg_left hsq_le hα.le
  linarith

/-- `x ↦ -(x + α) * Real.log (x + α)` is strongly subadditive on `[0, ∞)` for `α ∈ [0, 1]`. -/
theorem neg_shift_mul_log_isStronglySubadditiveOn {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ -(x + α) * Real.log (x + α)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -(x + α) * Real.log (x + α)) (Ici 0) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ Real.negMulLog (x + α)) (Ici 0) :=
      (Real.continuous_negMulLog.comp (continuous_id.add continuous_const)).continuousOn
    refine h1.congr fun x _ ↦ ?_
    simp [Real.negMulLog]
  rw [isStronglySubadditiveOn_Ici_zero_iff hcont]
  refine ⟨?_, ?_⟩
  · have hconc : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ Real.negMulLog (x + α)) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx' : 0 ≤ x + α := by linarith [mem_Ici.mp hx, hα.1]
      have hy' : 0 ≤ y + α := by linarith [mem_Ici.mp hy, hα.1]
      have harg : (a * x + b * y) + α = a * (x + α) + b * (y + α) := by
        calc (a * x + b * y) + α = (a * x + b * y) + (a + b) * α := by rw [hab, one_mul]
          _ = a * (x + α) + b * (y + α) := by ring
      simpa only [smul_eq_mul, harg] using Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
    exact hconc.congr fun x _ ↦ by simp [Real.negMulLog]
  · simp only [zero_add]
    have h1 : 0 ≤ Real.negMulLog α := Real.negMulLog_nonneg hα.1 hα.2
    simp only [Real.negMulLog] at h1
    linarith

/-- `x ↦ Real.log (1 + x)` is strongly subadditive on `[0, ∞)`. -/
theorem log_one_add_isStronglySubadditiveOn :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ Real.log (1 + x)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Ici 0) := fun x hx ↦
    (Real.continuousAt_log (by linarith [mem_Ici.mp hx])).comp_continuousWithinAt
      ((continuous_const.add continuous_id).continuousWithinAt)
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ Real.log (1 + x)) (Ioi 0) := fun x hx ↦
    ((differentiableAt_id.const_add 1).log
      (by simp only [id_eq]; linarith [mem_Ioi.mp hx])).differentiableWithinAt
  rw [isStronglySubadditiveOn_Ici_zero_iff_antitoneOn_deriv hcont hdiff]
  refine ⟨by simp, fun a ha b hb hab ↦ ?_⟩
  have ha' : 0 < a := mem_Ioi.mp ha
  have hb' : 0 < b := mem_Ioi.mp hb
  have hda : deriv (fun x : ℝ ↦ Real.log (1 + x)) a = (1 + a)⁻¹ := by
    simpa using (((hasDerivAt_id a).const_add 1).log (by simp; linarith)).deriv
  have hdb : deriv (fun x : ℝ ↦ Real.log (1 + x)) b = (1 + b)⁻¹ := by
    simpa using (((hasDerivAt_id b).const_add 1).log (by simp; linarith)).deriv
  rw [hda, hdb]
  exact inv_anti₀ (by linarith) (by linarith)

/-- `x ↦ -Real.log (Real.cosh x)` is strongly subadditive on `[0, ∞)`. -/
theorem neg_log_cosh_isStronglySubadditiveOn :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ -Real.log (Real.cosh x)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -Real.log (Real.cosh x)) (Ici 0) :=
    (Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne').neg.continuousOn
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ -Real.log (Real.cosh x)) (Ioi 0) := fun x _ ↦
    ((Real.differentiable_cosh x).log (Real.cosh_pos x).ne').neg.differentiableWithinAt
  rw [isStronglySubadditiveOn_Ici_zero_iff_antitoneOn_deriv hcont hdiff]
  refine ⟨by simp, fun a _ b _ hab ↦ ?_⟩
  have hda : deriv (fun x : ℝ ↦ -Real.log (Real.cosh x)) a = -Real.tanh a := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log (Real.cosh x))
        (-(Real.sinh a / Real.cosh a)) a :=
      ((Real.hasDerivAt_cosh a).log (Real.cosh_pos a).ne').neg
    rw [h1.deriv, Real.tanh_eq_sinh_div_cosh]
  have hdb : deriv (fun x : ℝ ↦ -Real.log (Real.cosh x)) b = -Real.tanh b := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log (Real.cosh x))
        (-(Real.sinh b / Real.cosh b)) b :=
      ((Real.hasDerivAt_cosh b).log (Real.cosh_pos b).ne').neg
    rw [h1.deriv, Real.tanh_eq_sinh_div_cosh]
  rw [hda, hdb, neg_le_neg_iff]
  have htanh_eq : ∀ x : ℝ, Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := fun x ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hden : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
    field_simp [hpos.ne', hden]
    ring
  rw [htanh_eq a, htanh_eq b, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_left (Real.exp_le_exp.mpr (by linarith)) 1)

/-- `x ↦ 1 - Real.exp (-x)` is strongly subadditive on `[0, ∞)`. -/
theorem one_sub_exp_neg_isStronglySubadditiveOn :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ 1 - Real.exp (-x)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 - Real.exp (-x)) (Ici 0) := by fun_prop
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ 1 - Real.exp (-x)) (Ioi 0) := by fun_prop
  rw [isStronglySubadditiveOn_Ici_zero_iff_antitoneOn_deriv hcont hdiff]
  refine ⟨by simp, fun a _ b _ hab ↦ ?_⟩
  have hda : deriv (fun x : ℝ ↦ 1 - Real.exp (-x)) a = Real.exp (-a) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (0 - Real.exp (-a) * (-1)) a :=
      (hasDerivAt_const a 1).sub ((hasDerivAt_neg a).exp)
    rw [h1.deriv]; ring
  have hdb : deriv (fun x : ℝ ↦ 1 - Real.exp (-x)) b = Real.exp (-b) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (0 - Real.exp (-b) * (-1)) b :=
      (hasDerivAt_const b 1).sub ((hasDerivAt_neg b).exp)
    rw [h1.deriv]; ring
  rw [hda, hdb]
  exact Real.exp_le_exp.mpr (by linarith)

/-- `x ↦ (1 + Real.exp (-x))⁻¹` is strongly subadditive on `[0, ∞)`. -/
theorem logistic_isStronglySubadditiveOn :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) := by
  have hpos : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x ↦ by positivity
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) (Ici 0) :=
    ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      fun x ↦ (hpos x).ne').continuousOn
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) (Ioi 0) := fun x _ ↦
    (((differentiableAt_id.neg.exp).const_add 1).inv (hpos x).ne').differentiableWithinAt
  rw [isStronglySubadditiveOn_Ici_zero_iff_antitoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a ha b hb hab ↦ ?_⟩
  have ha' : 0 < a := mem_Ioi.mp ha
  have hb' : 0 < b := mem_Ioi.mp hb
  have hderiv_eq : ∀ x : ℝ, deriv (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) x =
      Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
        (-(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2) x :=
      ((hasDerivAt_neg x).exp.const_add 1).inv (hpos x).ne'
    rw [h1.deriv]; ring
  rw [hderiv_eq a, hderiv_eq b]
  rw [div_le_div_iff₀ (sq_pos_of_pos (hpos b)) (sq_pos_of_pos (hpos a))]
  have hea1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heb_le : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hdiff_exp : 0 ≤ Real.exp (-a) - Real.exp (-b) := sub_nonneg.mpr heb_le
  have hprod_le : Real.exp (-a) * Real.exp (-b) ≤ 1 := by
    nlinarith [Real.exp_pos (-a), Real.exp_pos (-b)]
  have halg : Real.exp (-a) * (1 + Real.exp (-b)) ^ 2 - Real.exp (-b) * (1 + Real.exp (-a)) ^ 2 =
      (Real.exp (-a) - Real.exp (-b)) * (1 - Real.exp (-a) * Real.exp (-b)) := by ring
  nlinarith

/-- `x ↦ x^2 / 2 - Real.cos x` is strongly superadditive on `[0, ∞)`, whereas
`x ↦ x^2 / 2 + Real.cos x` fails superadditivity on `[0, ∞)` because its value at `0` is `1 > 0`
(Section 1, p. 4). -/
theorem half_sq_sub_cos_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) (Ici 0) := by fun_prop
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) (Ioi 0) := fun x _ ↦
    (((differentiableAt_id.pow 2).div_const 2).sub
      (Real.differentiable_cos x)).differentiableWithinAt
  rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a _ b _ hab ↦ ?_⟩
  have hda : deriv (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) a = a + Real.sin a := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) a a := by
      convert (hasDerivAt_pow 2 a).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) (a - -Real.sin a) a :=
      hp.sub (Real.hasDerivAt_cos a)
    rw [h1.deriv]; ring
  have hdb : deriv (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) b = b + Real.sin b := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) b b := by
      convert (hasDerivAt_pow 2 b).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x) (b - -Real.sin b) b :=
      hp.sub (Real.hasDerivAt_cos b)
    rw [h1.deriv]; ring
  rw [hda, hdb]
  have hsin_mono : MonotoneOn (fun x : ℝ ↦ x + Real.sin x) univ := by
    refine monotoneOn_of_deriv_nonneg convex_univ (by fun_prop)
      (fun x _ ↦ ((differentiableAt_id).add (Real.differentiable_sin x)).differentiableWithinAt)
      fun x _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t + Real.sin t) (1 + Real.cos x) x :=
      (hasDerivAt_id x).add (Real.hasDerivAt_sin x)
    rw [h1.deriv]
    linarith [Real.neg_one_le_cos x]
  exact hsin_mono (mem_univ a) (mem_univ b) hab

/-- Counterexample to Section 1 (p. 4): `x ↦ x^2 / 2 + Real.cos x` is not superadditive on
`[0, ∞)` because at `x = y = 0`, `(0^2 / 2 + cos 0) = 1 < 2 = 2 * (0^2 / 2 + cos 0)`. -/
theorem not_isSuperadditiveOn_half_sq_add_cos :
    ¬ IsSuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 + Real.cos x) := by
  intro h
  have h00 := h (x := 0) (y := 0) (by simp) (by simp)
  norm_num at h00

/-- The zero-normalized function `x ↦ x^2 / 2 + Real.cos x - 1` is strongly superadditive on
`[0, ∞)`. -/
theorem half_sq_add_cos_sub_one_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 + Real.cos x - 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 / 2 + Real.cos x - 1) (Ici 0) := by fun_prop
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ 2 / 2 + Real.cos x - 1) (Ioi 0) := fun x _ ↦
    ((((differentiableAt_id.pow 2).div_const 2).add
      (Real.differentiable_cos x)).sub (differentiableAt_const 1)).differentiableWithinAt
  rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a _ b _ hab ↦ ?_⟩
  have hderiv : ∀ t : ℝ, deriv (fun x : ℝ ↦ x ^ 2 / 2 + Real.cos x - 1) t = t - Real.sin t := by
    intro t
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + Real.cos x - 1) (t + -Real.sin t - 0) t :=
      (hp.add (Real.hasDerivAt_cos t)).sub (hasDerivAt_const t 1)
    rw [h1.deriv]; ring
  rw [hderiv a, hderiv b]
  have hmono : MonotoneOn (fun x : ℝ ↦ x - Real.sin x) univ := by
    refine monotoneOn_of_deriv_nonneg convex_univ (by fun_prop)
      (fun x _ ↦ ((differentiableAt_id).sub (Real.differentiable_sin x)).differentiableWithinAt)
      fun x _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t - Real.sin t) (1 - Real.cos x) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    rw [h1.deriv]
    linarith [Real.cos_le_one x]
  exact hmono (mem_univ a) (mem_univ b) hab

/-- Although `x ↦ x^2 / 2 + Real.cos x` fails superadditivity at `0`, its second-order forward
difference `secondDiffOp x y` is nonnegative for all `x, y, z ≥ 0`. -/
theorem half_sq_add_cos_secondDiffOp_nonneg :
    ∀ ⦃x y z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      0 ≤ secondDiffOp x y (fun t : ℝ ↦ t ^ 2 / 2 + Real.cos t) z := by
  intro x y z hx hy hz
  have h := half_sq_add_cos_sub_one_isStronglySuperadditiveOn.2 hx hy hz
  rw [secondDiffOp_eq]
  linarith

/-- `x ↦ x^2 / 2 + Real.sin x` is strongly superadditive on `[0, ∞)` (Section 1, p. 4). -/
theorem half_sq_add_sin_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) (Ici 0) := by fun_prop
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) (Ioi 0) := fun x _ ↦
    (((differentiableAt_id.pow 2).div_const 2).add
      (Real.differentiable_sin x)).differentiableWithinAt
  rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a _ b _ hab ↦ ?_⟩
  have hda : deriv (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) a = a + Real.cos a := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) a a := by
      convert (hasDerivAt_pow 2 a).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) (a + Real.cos a) a :=
      hp.add (Real.hasDerivAt_sin a)
    exact h1.deriv
  have hdb : deriv (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) b = b + Real.cos b := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) b b := by
      convert (hasDerivAt_pow 2 b).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + Real.sin x) (b + Real.cos b) b :=
      hp.add (Real.hasDerivAt_sin b)
    exact h1.deriv
  rw [hda, hdb]
  have hcos_mono : MonotoneOn (fun x : ℝ ↦ x + Real.cos x) univ := by
    refine monotoneOn_of_deriv_nonneg convex_univ (by fun_prop)
      (fun x _ ↦ ((differentiableAt_id).add (Real.differentiable_cos x)).differentiableWithinAt)
      fun x _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t + Real.cos t) (1 + -Real.sin x) x :=
      (hasDerivAt_id x).add (Real.hasDerivAt_cos x)
    rw [h1.deriv]
    linarith [Real.sin_le_one x]
  exact hcos_mono (mem_univ a) (mem_univ b) hab

/-- `x ↦ x^2 / 2 - Real.sin x` is strongly superadditive on `[0, ∞)` (Section 1, p. 4). -/
theorem half_sq_sub_sin_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) (Ici 0) := by fun_prop
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) (Ioi 0) := fun x _ ↦
    (((differentiableAt_id.pow 2).div_const 2).sub
      (Real.differentiable_sin x)).differentiableWithinAt
  rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a _ b _ hab ↦ ?_⟩
  have hda : deriv (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) a = a - Real.cos a := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) a a := by
      convert (hasDerivAt_pow 2 a).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) (a - Real.cos a) a :=
      hp.sub (Real.hasDerivAt_sin a)
    exact h1.deriv
  have hdb : deriv (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) b = b - Real.cos b := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) b b := by
      convert (hasDerivAt_pow 2 b).div_const 2 using 1
      simp
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - Real.sin x) (b - Real.cos b) b :=
      hp.sub (Real.hasDerivAt_sin b)
    exact h1.deriv
  rw [hda, hdb]
  have hcos_mono : MonotoneOn (fun x : ℝ ↦ x - Real.cos x) univ := by
    refine monotoneOn_of_deriv_nonneg convex_univ (by fun_prop)
      (fun x _ ↦ ((differentiableAt_id).sub (Real.differentiable_cos x)).differentiableWithinAt)
      fun x _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t - Real.cos t) (1 - -Real.sin x) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_cos x)
    rw [h1.deriv]
    linarith [Real.neg_one_le_sin x]
  exact hcos_mono (mem_univ a) (mem_univ b) hab

/-- Continuous extension of `x ↦ (1 + x) ^ (1 / x)` to `[0, ∞)`, taking the value `Real.exp 1`
at `x = 0`. -/
noncomputable def oneAddRpowInv (x : ℝ) : ℝ :=
  if x = 0 then Real.exp 1 else (1 + x) ^ (1 / x)

/-- Value of `oneAddRpowInv` at `0`. -/
@[simp]
theorem oneAddRpowInv_zero : oneAddRpowInv 0 = Real.exp 1 := by
  simp [oneAddRpowInv]

/-- Value of `oneAddRpowInv` at nonzero `x`. -/
@[simp]
theorem oneAddRpowInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    oneAddRpowInv x = (1 + x) ^ (1 / x) := by
  simp [oneAddRpowInv, hx]

/-- `x ↦ Real.exp 1 - oneAddRpowInv x` is strongly subadditive on `[0, ∞)` (Section 1, p. 4). -/
theorem e_sub_oneAddRpowInv_isStronglySubadditiveOn :
    IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ Real.exp 1 - oneAddRpowInv x) := by
  let k : ℝ → ℝ → ℝ := fun x t ↦ (1 + max 0 t * max 0 x)⁻¹
  let g : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, k x t
  have hk_pos : ∀ x t : ℝ, 0 < 1 + max 0 t * max 0 x := fun x t ↦ by
    have : 0 ≤ max 0 t * max 0 x := mul_nonneg (le_max_left 0 t) (le_max_left 0 x)
    linarith
  have hk_cont : Continuous (Function.uncurry k) := by
    refine Continuous.inv₀ ?_ fun p ↦ (hk_pos p.1 p.2).ne'
    exact continuous_const.add
      ((continuous_const.max continuous_snd).mul (continuous_const.max continuous_fst))
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hk_cont 0 1
  have hk_int : ∀ x : ℝ, IntervalIntegrable (k x) MeasureTheory.volume 0 1 := fun x ↦
    (hk_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hg_eq : ∀ x ∈ Ici (0 : ℝ), oneAddRpowInv x = Real.exp (g x) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · have hg0 : g 0 = 1 := by
        simp [g, k]
      rw [oneAddRpowInv_zero, hg0]
    · have hcongr : g x = ∫ t in (0 : ℝ)..1, (1 + t * x)⁻¹ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        simp only [k, max_eq_right ht.1, max_eq_right hx_pos.le]
      have hftc : (∫ t in (0 : ℝ)..1, (1 + t * x)⁻¹) = Real.log (1 + x) / x := by
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ ↦ x⁻¹ * Real.log (1 + u * x)) (1 + t * x)⁻¹ t := by
          intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          have hpos : 0 < 1 + t * x := by nlinarith [ht.1]
          have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u * x) x t := by
            simpa using ((hasDerivAt_id t).mul_const x).const_add 1
          have hlog := (hlin.log hpos.ne').const_mul x⁻¹
          convert hlog using 1
          field_simp [hx_pos.ne', hpos.ne']
        have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + t * x)⁻¹) MeasureTheory.volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          have hpos : 0 < 1 + t * x := by nlinarith [ht.1]
          exact ((continuous_const.add
            (continuous_id.mul continuous_const)).continuousAt.inv₀ hpos.ne').continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        simp [div_eq_inv_mul]
      rw [oneAddRpowInv_of_ne_zero hx_pos.ne', hcongr, hftc,
        Real.rpow_def_of_pos (by linarith : 0 < 1 + x)]
      congr 1
      ring
  have hg_conv : ConvexOn ℝ (Ici 0) g := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    have hy0 : 0 ≤ y := mem_Ici.mp hy
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        k (a * x + b * y) t ≤ a * k x t + b * k y t := by
      intro t ht
      have hA : 0 < 1 + t * x := by nlinarith [ht.1]
      have hB : 0 < 1 + t * y := by nlinarith [ht.1]
      have hcomb : 1 + t * (a * x + b * y) = a * (1 + t * x) + b * (1 + t * y) := by
        calc 1 + t * (a * x + b * y) = (a + b) + t * (a * x + b * y) := by rw [hab]
          _ = a * (1 + t * x) + b * (1 + t * y) := by ring
      have hAB : 0 < a * (1 + t * x) + b * (1 + t * y) := by
        rw [← hcomb]; nlinarith [ht.1, mul_nonneg ha hx0, mul_nonneg hb hy0]
      simp only [k, max_eq_right ht.1, max_eq_right hx0, max_eq_right hy0,
        max_eq_right (add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)), hcomb]
      have hdiff : a * (1 + t * x)⁻¹ + b * (1 + t * y)⁻¹ -
          (a * (1 + t * x) + b * (1 + t * y))⁻¹ =
          a * b * ((1 + t * x) - (1 + t * y)) ^ 2 /
            ((1 + t * x) * (1 + t * y) * (a * (1 + t * x) + b * (1 + t * y))) := by
        field_simp [hA.ne', hB.ne', hAB.ne']
        have h1 : a = 1 - b := by linarith
        rw [h1]
        ring
      have hnonneg : 0 ≤ a * b * ((1 + t * x) - (1 + t * y)) ^ 2 /
          ((1 + t * x) * (1 + t * y) * (a * (1 + t * x) + b * (1 + t * y))) := by
        positivity
      linarith
    have hint_rhs : IntervalIntegrable (fun t ↦ a * k x t + b * k y t)
        MeasureTheory.volume 0 1 := ((hk_int x).const_mul a).add ((hk_int y).const_mul b)
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hk_int (a * x + b * y)) hint_rhs hpt
    rw [intervalIntegral.integral_add ((hk_int x).const_mul a) ((hk_int y).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    simpa only [g, smul_eq_mul] using hmono
  have hexp_g_conv : ConvexOn ℝ (Ici 0) (fun x ↦ Real.exp (g x)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    exact (Real.exp_le_exp.mpr (hg_conv.2 hx hy ha hb hab)).trans
      (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp 1 - oneAddRpowInv x) (Ici 0) :=
    continuousOn_const.sub ((Real.continuous_exp.comp hg_cont).continuousOn.congr hg_eq)
  have hconv : ConvexOn ℝ (Ici 0) oneAddRpowInv :=
    hexp_g_conv.congr fun x hx ↦ (hg_eq x hx).symm
  rw [isStronglySubadditiveOn_Ici_zero_iff hcont]
  refine ⟨?_, by simp⟩
  have hconc : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ Real.exp 1 + (-oneAddRpowInv x)) :=
    (concaveOn_const (Real.exp 1) (convex_Ici 0)).add hconv.neg
  exact hconc.congr fun _ _ ↦ by ring

/-- `x ↦ x^2 / 2 + Real.log (1 + x)` is strongly superadditive on `[0, ∞)` (Section 1, p. 4). -/
theorem half_sq_add_log_one_add_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 + Real.log (1 + x)) := by
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) := fun t ht ↦
    (Real.continuousAt_log (by linarith [mem_Ici.mp ht])).comp_continuousWithinAt
      ((continuous_const.add continuous_id).continuousWithinAt)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) (Ici 0) :=
    ((continuous_pow 2 |>.div_const 2).continuousOn).add hlog_cont
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ 2 / 2 + Real.log (1 + t)) (Ioi 0) := by
    intro t ht
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    exact (((differentiableAt_id.pow 2).div_const 2).add
      ((differentiableAt_id.const_add 1).log hpos)).differentiableWithinAt
  rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a ha b hb hab ↦ ?_⟩
  have ha' : 0 < a := mem_Ioi.mp ha
  have hb' : 0 < b := mem_Ioi.mp hb
  have hd : ∀ t : ℝ, 0 < t →
      deriv (fun u : ℝ ↦ u ^ 2 / 2 + Real.log (1 + u)) t = t + (1 + t)⁻¹ := fun t ht ↦ by
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      simp
    have hl : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + t)⁻¹ t := by
      simpa [id_eq, one_div] using ((hasDerivAt_id t).const_add 1).log hpos
    exact (hp.add hl).deriv
  rw [hd a ha', hd b hb']
  have hdiff_inv : (1 + a)⁻¹ - (1 + b)⁻¹ = (b - a) / ((1 + a) * (1 + b)) := by
    rw [inv_sub_inv (by linarith) (by linarith)]
    ring
  have hbound : (b - a) / ((1 + a) * (1 + b)) ≤ b - a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos ha' hb']
  linarith

/-- `x ↦ x^2 / 2 - Real.log (1 + x)` is strongly superadditive on `[0, ∞)` (Section 1, p. 4). -/
theorem half_sq_sub_log_one_add_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 - Real.log (1 + x)) := by
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) := fun t ht ↦
    (Real.continuousAt_log (by linarith [mem_Ici.mp ht])).comp_continuousWithinAt
      ((continuous_const.add continuous_id).continuousWithinAt)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) (Ici 0) :=
    ((continuous_pow 2 |>.div_const 2).continuousOn).sub hlog_cont
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ 2 / 2 - Real.log (1 + t)) (Ioi 0) := by
    intro t ht
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    exact (((differentiableAt_id.pow 2).div_const 2).sub
      ((differentiableAt_id.const_add 1).log hpos)).differentiableWithinAt
  rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont hdiff]
  refine ⟨by norm_num, fun a ha b hb hab ↦ ?_⟩
  have ha' : 0 < a := mem_Ioi.mp ha
  have hb' : 0 < b := mem_Ioi.mp hb
  have hd : ∀ t : ℝ, 0 < t →
      deriv (fun u : ℝ ↦ u ^ 2 / 2 - Real.log (1 + u)) t = t - (1 + t)⁻¹ := fun t ht ↦ by
    have hpos : (1 : ℝ) + t ≠ 0 := by linarith
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      simp
    have hl : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + t)⁻¹ t := by
      simpa [id_eq, one_div] using ((hasDerivAt_id t).const_add 1).log hpos
    exact (hp.sub hl).deriv
  rw [hd a ha', hd b hb']
  have hinv : (1 + b)⁻¹ ≤ (1 + a)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  linarith

/-- Counterexample to the "strong subadditivity" phrasing in Remark 1:
`x ↦ x^2 / 2 + Real.log (1 + x)` is strongly superadditive rather than strongly subadditive on
`[0, ∞)`, failing subadditivity at `x = y = 1`. -/
theorem not_isStronglySubadditiveOn_half_sq_add_log_one_add :
    ¬ IsStronglySubadditiveOn nonnegConeReal (fun x : ℝ ↦ x ^ 2 / 2 + Real.log (1 + x)) := by
  intro h
  have h11 := h.1 (x := 1) (y := 1) (by simp) (by simp)
  have hlog : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlog_eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  norm_num at h11
  linarith

/-- For `x > 0`, `x * Real.Gamma x - 1 = Real.Gamma (x + 1) - 1`. -/
theorem mul_gamma_sub_one_eq_on_pos {x : ℝ} (hx : 0 < x) :
    x * Real.Gamma x - 1 = Real.Gamma (x + 1) - 1 := by
  rw [Real.Gamma_add_one hx.ne']

/-- `x ↦ Real.Gamma (x + 1) - 1` (the continuous extension of `x ↦ x * Real.Gamma x - 1` to
`[0, ∞)`) is strongly superadditive on `[0, ∞)` (Section 1, p. 4). -/
theorem gamma_add_one_sub_one_isStronglySuperadditiveOn :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ Real.Gamma (x + 1) - 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 1) - 1) (Ici 0) := by
    intro x hx
    have hne : ∀ m : ℕ, x + 1 ≠ -(m : ℝ) := fun m ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [mem_Ici.mp hx]
    have hg : ContinuousAt Real.Gamma (x + 1) := (Real.differentiableAt_Gamma hne).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ ↦ u + 1) hg
      (continuousAt_id.add continuousAt_const)).continuousWithinAt.sub continuousWithinAt_const
  rw [isStronglySuperadditiveOn_Ici_zero_iff hcont]
  refine ⟨?_, by simp [Real.Gamma_one]⟩
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := by change 0 < x + 1; linarith [mem_Ici.mp hx]
  have hy1 : y + 1 ∈ Ioi (0 : ℝ) := by change 0 < y + 1; linarith [mem_Ici.mp hy]
  have harg : (a * x + b * y) + 1 = a * (x + 1) + b * (y + 1) := by
    calc (a * x + b * y) + 1 = (a * x + b * y) + (a + b) := by rw [hab]
      _ = a * (x + 1) + b * (y + 1) := by ring
  have hconv := Real.convexOn_Gamma.2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [harg]
  linarith

private theorem continuousOn_primitive_Ici_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hsub : Icc (0 : ℝ) (x + 1) ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hint : MeasureTheory.IntegrableOn f (uIcc 0 (x + 1)) MeasureTheory.volume := by
    rw [uIcc_of_le (by linarith)]
    exact (hf.mono hsub).integrableOn_Icc
  have hcont_Icc : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) (Icc 0 (x + 1)) := by
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ x + 1 by linarith)] using
      intervalIntegral.continuousOn_primitive_interval hint
  have hmem : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici 0] x := by
    refine mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, by simp, ?_⟩
    intro t ht
    exact ⟨ht.2, le_of_lt ht.1⟩
  exact (hcont_Icc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- If `φ : ℝ → ℝ` is continuous on `[0, ∞)` and satisfies `α ≤ φ t` for all `t ≥ 0`, then the
double integral `Φ(x) = ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, φ t` is `α`-strongly convex on
`[0, ∞)` (Section 1, p. 4). -/
theorem doubleIntegral_strongConvexOn {φ : ℝ → ℝ} {α : ℝ}
    (hcont : ContinuousOn φ (Ici 0)) (hα : ∀ t ∈ Ici (0 : ℝ), α ≤ φ t) :
    StrongConvexOn (Ici 0) α (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, φ t) := by
  let ψ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, φ t
  let Φ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, ψ s
  let g : ℝ → ℝ := fun x ↦ Φ x - α / 2 * x ^ 2
  have hψ_cont : ContinuousOn ψ (Ici 0) := continuousOn_primitive_Ici_zero hcont
  have hΦ_cont : ContinuousOn Φ (Ici 0) := continuousOn_primitive_Ici_zero hψ_cont
  have hg_cont : ContinuousOn g (Ici 0) :=
    hΦ_cont.sub ((continuous_pow 2 |>.const_mul (α / 2)).continuousOn)
  have hΦ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Φ (ψ x) x := by
    intro x hx
    have hx' : 0 < x := mem_Ioi.mp hx
    have hint : IntervalIntegrable ψ MeasureTheory.volume 0 x := by
      refine (hψ_cont.mono ?_).intervalIntegrable
      rw [uIcc_of_le hx'.le]
      exact fun t ht ↦ ht.1
    have hmeas : StronglyMeasurableAtFilter ψ (𝓝 x) MeasureTheory.volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((hψ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (isOpen_Ioi.mem_nhds hx)
    have hca : ContinuousAt ψ x := hψ_cont.continuousAt (Ici_mem_nhds hx')
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (ψ x - α * x) x := by
    intro x hx
    have hp : HasDerivAt (fun u : ℝ ↦ α / 2 * u ^ 2) (α * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (α / 2) using 1
      ring
    exact (hΦ_deriv x hx).sub hp
  have hg_conv : ConvexOn ℝ (Ici 0) g := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hg_cont ?_ ?_
    · rw [interior_Ici]
      exact fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro a ha b hb hab
      rw [(hg_deriv a ha).deriv, (hg_deriv b hb).deriv]
      have ha' : 0 ≤ a := (mem_Ioi.mp ha).le
      have hb' : 0 ≤ b := (mem_Ioi.mp hb).le
      have hint_0a : IntervalIntegrable φ MeasureTheory.volume 0 a :=
        (hcont.mono (by rw [uIcc_of_le ha']; exact fun t ht ↦ ht.1)).intervalIntegrable
      have hint_ab : IntervalIntegrable φ MeasureTheory.volume a b :=
        (hcont.mono (by rw [uIcc_of_le hab]; exact fun t ht ↦ ha'.trans ht.1)).intervalIntegrable
      have hsplit : ψ b - ψ a = ∫ t in a..b, φ t := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
        change (∫ t in (0 : ℝ)..b, φ t) - (∫ t in (0 : ℝ)..a, φ t) = ∫ t in a..b, φ t
        linarith
      have hmono : ∫ t in a..b, α ≤ ∫ t in a..b, φ t :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_ab
          fun t ht ↦ hα t (ha'.trans ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
  rw [strongConvexOn_iff_convex]
  exact hg_conv.congr fun x _ ↦ by simp [g, Φ, ψ, Real.norm_eq_abs, sq_abs]

/-- If `φ : ℝ → ℝ` is continuous on `[0, ∞)` and bounded below by `α ≥ 0` on `[0, ∞)`, then the
double integral `Φ(x) = ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, φ t` is strongly superadditive on
`[0, ∞)`. -/
theorem doubleIntegral_isStronglySuperadditiveOn {φ : ℝ → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hcont : ContinuousOn φ (Ici 0)) (hα : ∀ t ∈ Ici (0 : ℝ), α ≤ φ t) :
    IsStronglySuperadditiveOn nonnegConeReal
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, φ t) := by
  refine strongConvexOn_Ici_zero_isStronglySuperadditiveOn hα0
    (doubleIntegral_strongConvexOn hcont hα) ?_
  simp

/-- Counterexample showing that positivity, continuity, and boundedness of `φ` on `[0, ∞)` do not
imply strong convexity of its double integral `x ↦ ∫ s in 0..x, ∫ t in 0..s, φ t` for any
positive modulus `α > 0`: for `φ(t) = exp (-t)`, the double integral equals `x + exp (-x) - 1`,
whose second difference at `x₀ = max 0 (log (2 / α))` violates `α`-strong convexity. -/
theorem not_doubleIntegral_strongConvexOn_exp_neg :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), 0 < Real.exp (-t)) ∧
    (∀ t ∈ Ici (0 : ℝ), |Real.exp (-t)| ≤ 1) ∧
    ∀ α : ℝ, 0 < α →
      ¬ StrongConvexOn (Ici 0) α
        (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, Real.exp (-t)) := by
  refine ⟨by fun_prop, fun t _ ↦ Real.exp_pos (-t), fun t ht ↦ ?_, fun α hα hsc ↦ ?_⟩
  · rw [abs_of_pos (Real.exp_pos (-t))]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  · have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..s, Real.exp (-t) = 1 - Real.exp (-s) := by
      intro s
      have hd : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (-(Real.exp (-t) * (-1))) t :=
          ((hasDerivAt_id t).neg.exp).neg
        convert h1 using 1
        ring
      have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) MeasureTheory.volume 0 s :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [neg_zero, Real.exp_zero]
      ring
    have houter : ∀ x : ℝ,
        (∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s, Real.exp (-t)) = x + Real.exp (-x) - 1 := by
      intro x
      simp_rw [hinner]
      have hd : ∀ s ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun u : ℝ ↦ u + Real.exp (-u)) (1 - Real.exp (-s)) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ u + Real.exp (-u)) (1 + Real.exp (-s) * (-1)) s :=
          (hasDerivAt_id s).add ((hasDerivAt_id s).neg.exp)
        convert h1 using 1
        ring
      have hint : IntervalIntegrable (fun s : ℝ ↦ 1 - Real.exp (-s)) MeasureTheory.volume 0 x :=
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [neg_zero, Real.exp_zero, zero_add]
    let g : ℝ → ℝ := fun x ↦ x + Real.exp (-x) - 1 - α / 2 * x ^ 2
    have hg_conv : ConvexOn ℝ (Ici 0) g := by
      have hconv := strongConvexOn_iff_convex.mp hsc
      exact hconv.congr fun x _ ↦ by
        simp only [g, houter, Real.norm_eq_abs, sq_abs]
    have hg_cont : ContinuousOn g (Ici 0) := by fun_prop
    have hdiff := (convexOn_Ici_zero_iff_secondDiffOp_nonneg hg_cont).mp hg_conv
    let x₀ : ℝ := max 0 (Real.log (2 / α))
    have hx₀ : 0 ≤ x₀ := le_max_left 0 _
    have hsd : 0 ≤ secondDiffOp 1 1 g x₀ := hdiff zero_le_one zero_le_one hx₀
    have hsd_eq : secondDiffOp 1 1 g x₀ = Real.exp (-x₀) * (Real.exp (-1) - 1) ^ 2 - α := by
      rw [secondDiffOp_eq]
      simp only [g]
      have he1 : Real.exp (-(1 + x₀)) = Real.exp (-x₀) * Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(1 + 1 + x₀)) = Real.exp (-x₀) * Real.exp (-1) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he1, he2]
      ring
    have hexp_le : Real.exp (-x₀) ≤ α / 2 := by
      have hlog : Real.log (2 / α) ≤ x₀ := le_max_right 0 _
      have hpos : 0 < 2 / α := div_pos two_pos hα
      calc Real.exp (-x₀)
          ≤ Real.exp (-Real.log (2 / α)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
        _ = (Real.exp (Real.log (2 / α)))⁻¹ := Real.exp_neg _
        _ = (2 / α)⁻¹ := by rw [Real.exp_log hpos]
        _ = α / 2 := by field_simp
    have hsq_le : (Real.exp (-1) - 1) ^ 2 ≤ 1 := by
      have h0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith
    have hprod_le : Real.exp (-x₀) * (Real.exp (-1) - 1) ^ 2 ≤ α / 2 := by
      calc Real.exp (-x₀) * (Real.exp (-1) - 1) ^ 2
          ≤ (α / 2) * 1 := mul_le_mul hexp_le hsq_le (sq_nonneg _) (by linarith)
        _ = α / 2 := mul_one _
    linarith

end OneVariable

end Papers.arxiv_2501_13695
