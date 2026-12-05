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

public import Papers.arxiv_2501_13695.CompleteMonotonicity

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2501_13695.LorentzExtension
import Papers.arxiv_2501_13695.LorentzSufficiency
import Papers.arxiv_2501_13695.SimplicialBernstein

/-!
# Example 2: Complete Monotonicity of `e₂(x) ^ (-β)` on `(0, ∞)⁴` (Section 4)

Formalization of the full complete monotonicity characterization in Example 2 (Scott–Sokal,
Cor. 1.6, p. 329) of Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive
Functions* (`arXiv:2501.13695`), under standard Lean axioms:

- `elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_iff`: `x ↦ elemSymmTwo4 x ^ (-β)` is
  completely monotone on `piPosCone 4 = (0, ∞)⁴` if and only if `β = 0 ∨ 1 ≤ β`.
- `elemSymmTwo4_rpow_neg_shifted_isCompletelyMonotoneOnClosureCone`: for `β = 0 ∨ 1 ≤ β`,
  `x ↦ elemSymmTwo4 (x + 1) ^ (-β)` is completely monotone on `closure (piPosCone 4) = [0, ∞)⁴`.

Sufficiency via the Riesz Laplace integral on the forward Lorentz cone is proved in
`LorentzSufficiency.lean`; real-analytic continuation of the representing Laplace transform across
the Lorentz cone is proved in `LorentzExtension.lean`; this module proves dual-cone support
concentration, applies the 4D wave operator `□` at `2 • 1`, and assembles the main theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology MeasureTheory
open scoped ContDiff NNReal ENNReal MeasureTheory

/-! ### Necessity via Dual Lorentz Cone Support and 4D Wave Operator -/

section Necessity

private def hadamardU0 (x : Fin 4 → ℝ) : ℝ := (x 0 + x 1 + x 2 + x 3) / 2

private def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

private def vec4 (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def dualP0 (ξ : Fin 4 → ℝ) : ℝ := (ξ 0 + ξ 1 + ξ 2 + ξ 3) / (2 * Real.sqrt 3)

private def dualP (ξ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  vec3 ((ξ 0 + ξ 1 - ξ 2 - ξ 3) / 2) ((ξ 0 - ξ 1 + ξ 2 - ξ 3) / 2) ((ξ 0 - ξ 1 - ξ 2 + ξ 3) / 2)

private def dualLorentz : Set (Fin 4 → ℝ) :=
  {ξ | ∀ y ∈ lorentzOpenX, 0 ≤ ∑ i : Fin 4, y i * ξ i}

private lemma dualP_sq_le_dualP0_sq_of_mem {ξ : Fin 4 → ℝ}
    (hξ_nn : ξ ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ))) (hξ : ξ ∈ dualLorentz) :
    ∑ j : Fin 3, (dualP ξ j) ^ 2 ≤ (dualP0 ξ) ^ 2 := by
  by_contra hlt; push Not at hlt
  set r := Real.sqrt (∑ j : Fin 3, (dualP ξ j) ^ 2)
  have hr_sq : r ^ 2 = ∑ j : Fin 3, (dualP ξ j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hp0_nn : 0 ≤ dualP0 ξ := div_nonneg
    (by linarith [hξ_nn 0, hξ_nn 1, hξ_nn 2, hξ_nn 3]) (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hlt)
  have hp0_lt : dualP0 ξ < r := by nlinarith [hr_sq, hp0_nn, hr_pos]
  let c : ℝ := (r + dualP0 ξ) / (2 * r)
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let u0 : ℝ := 1 / Real.sqrt 3
  let u1 : ℝ := -(c / r) * dualP ξ 0
  let u2 : ℝ := -(c / r) * dualP ξ 1
  let u3 : ℝ := -(c / r) * dualP ξ 2
  let y : Fin 4 → ℝ := vec4 ((u0 + u1 + u2 + u3) / 2) ((u0 + u1 - u2 - u3) / 2)
    ((u0 - u1 + u2 - u3) / 2) ((u0 - u1 - u2 + u3) / 2)
  have hy_u0 : hadamardU0 y = u0 := by simp only [hadamardU0, y, vec4]; ring
  have hrsq3 : dualP ξ 0 ^ 2 + dualP ξ 1 ^ 2 + dualP ξ 2 ^ 2 = r ^ 2 := by
    simpa [Fin.sum_univ_three] using hr_sq.symm
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hy_e2 : 2 * elemSymmTwo4 y = 1 - c ^ 2 := by
    have hT : lorentzT y = 1 := by
      rw [lorentzT_def]
      change Real.sqrt 3 * hadamardU0 y = 1
      rw [hy_u0]; dsimp [u0]; field_simp [hs3]
    have hV : ∑ j : Fin 3, (lorentzV y j) ^ 2 = c ^ 2 := by
      rw [Fin.sum_univ_three,
        show lorentzV y 0 = u1 by simp only [lorentzV_zero, y, vec4]; ring,
        show lorentzV y 1 = u2 by simp only [lorentzV_one, y, vec4]; ring,
        show lorentzV y 2 = u3 by simp only [lorentzV_two, y, vec4]; ring]
      dsimp [u1, u2, u3]
      calc (-(c / r) * dualP ξ 0) ^ 2 + (-(c / r) * dualP ξ 1) ^ 2 + (-(c / r) * dualP ξ 2) ^ 2
          = (c / r) ^ 2 * (dualP ξ 0 ^ 2 + dualP ξ 1 ^ 2 + dualP ξ 2 ^ 2) := by ring
        _ = c ^ 2 := by rw [hrsq3]; field_simp [hr_pos.ne']
    have hid := lorentzT_sq_sub_lorentzV_sq_eq y
    rw [hT, hV, one_pow] at hid; linarith
  have hy_mem : y ∈ lorentzOpenX := mem_lorentzOpenX.mpr
    ⟨by change 0 < hadamardU0 y; rw [hy_u0]
        exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num)),
     by nlinarith⟩
  have hdot_eq : ∑ i : Fin 4, y i * ξ i =
      dualP0 ξ - (c / r) * (dualP ξ 0 ^ 2 + dualP ξ 1 ^ 2 + dualP ξ 2 ^ 2) := by
    simp only [Fin.sum_univ_four, y, vec4, dualP0, dualP, vec3, u0, u1, u2, u3]
    field_simp [hs3]; ring
  rw [hrsq3, show (c / r) * r ^ 2 = (r + dualP0 ξ) / 2 by dsimp [c]; field_simp [hr_pos.ne']]
    at hdot_eq
  linarith [hξ y hy_mem]

private lemma measure_null_outside_dualLorentz {β : ℝ} (hβ : 0 < β)
    {μ : Measure (Fin 4 → ℝ)}
    (hext : ∀ y ∈ lorentzOpenX,
      ∫⁻ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          ENNReal.ofReal (Real.exp (-(∑ i : Fin 4, (y i - 1) * ξ i))) ∂μ =
        ENNReal.ofReal (elemSymmTwo4 y ^ (-β))) :
    μ ((piNonnegCone 4 : Set (Fin 4 → ℝ)) \ dualLorentz) = 0 := by
  have hUy_null : ∀ y ∈ lorentzOpenX,
      μ ({ξ : Fin 4 → ℝ | ∑ i : Fin 4, y i * ξ i < 0} ∩
        (piNonnegCone 4 : Set (Fin 4 → ℝ))) = 0 := by
    intro y hy
    have hunion : {ξ : Fin 4 → ℝ | ∑ i : Fin 4, y i * ξ i < 0} ∩
        (piNonnegCone 4 : Set (Fin 4 → ℝ)) =
        ⋃ n : ℕ, {ξ : Fin 4 → ℝ | ∑ i : Fin 4, y i * ξ i < -((n + 1 : ℝ)⁻¹)} ∩
          (piNonnegCone 4 : Set (Fin 4 → ℝ)) := by
      ext ξ; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hneg, hnn⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hneg)
        exact ⟨n, by linarith [one_div (n + 1 : ℝ)], hnn⟩
      · rintro ⟨n, hlt, hnn⟩
        have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        exact ⟨by linarith, hnn⟩
    rw [hunion]; refine measure_iUnion_null fun n ↦ ?_
    set δ : ℝ := (n + 1 : ℝ)⁻¹
    have hδ : 0 < δ := by positivity
    let A : Set (Fin 4 → ℝ) :=
      {ξ : Fin 4 → ℝ | ∑ i : Fin 4, y i * ξ i < -δ} ∩ (piNonnegCone 4 : Set (Fin 4 → ℝ))
    have hA_meas : MeasurableSet A :=
      (isOpen_lt (continuous_dot4 y) continuous_const).measurableSet.inter
        isClosed_piNonnegCone_local.measurableSet
    have hle_R : ∀ R : ℝ, 1 ≤ R →
        μ A ≤ ENNReal.ofReal (Real.exp (-(R * δ)) * elemSymmTwo4 y ^ (-β)) := by
      intro R hR
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hy' := mem_lorentzOpenX.mp hy
      have hRy : R • y ∈ lorentzOpenX := mem_lorentzOpenX.mpr
        ⟨by change 0 < hadamardU0 (R • y)
            rw [show hadamardU0 (R • y) = R * hadamardU0 y by
              simp only [hadamardU0, Pi.smul_apply, smul_eq_mul]; ring]
            exact mul_pos hRpos hy'.1,
         by rw [show elemSymmTwo4 (R • y) = R ^ 2 * elemSymmTwo4 y by
              simp only [elemSymmTwo4_def, Pi.smul_apply, smul_eq_mul]; ring]
            exact mul_pos (sq_pos_of_pos hRpos) hy'.2⟩
      have hbound : ENNReal.ofReal (Real.exp (R * δ)) * μ A ≤
          ENNReal.ofReal (elemSymmTwo4 (R • y) ^ (-β)) := by
        rw [← hext (R • y) hRy, ← setLIntegral_const]
        refine le_trans (setLIntegral_mono' hA_meas fun ξ hξ ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr ?_)) (lintegral_mono_set inter_subset_right)
        rw [show -(∑ i : Fin 4, ((R • y) i - 1) * ξ i) =
            -(R * ∑ i : Fin 4, y i * ξ i) + ∑ i : Fin 4, ξ i by
          simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring]
        have hlt : ∑ i : Fin 4, y i * ξ i < -δ := hξ.1
        have hnn : 0 ≤ ∑ i : Fin 4, ξ i := Finset.sum_nonneg fun i _ ↦ hξ.2 i
        nlinarith
      have he2_le : elemSymmTwo4 (R • y) ^ (-β) ≤ elemSymmTwo4 y ^ (-β) := by
        rw [show elemSymmTwo4 (R • y) = R ^ 2 * elemSymmTwo4 y by
          simp only [elemSymmTwo4_def, Pi.smul_apply, smul_eq_mul]; ring,
          Real.mul_rpow (sq_nonneg R) hy'.2.le]
        have hrp : (R ^ 2) ^ (-β) ≤ 1 := by
          rw [Real.rpow_neg (sq_nonneg R)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith) hβ.le)
        nlinarith [Real.rpow_nonneg hy'.2.le (-β)]
      have hmul : ENNReal.ofReal (Real.exp (-(R * δ))) *
            (ENNReal.ofReal (Real.exp (R * δ)) * μ A) ≤
          ENNReal.ofReal (Real.exp (-(R * δ))) * ENNReal.ofReal (elemSymmTwo4 y ^ (-β)) := by
        gcongr; exact le_trans hbound (ENNReal.ofReal_le_ofReal he2_le)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
    have htend : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (Real.exp (-(R * δ)) * elemSymmTwo4 y ^ (-β)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-(R * δ)) * elemSymmTwo4 y ^ (-β)) atTop (𝓝 0) := by
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_mul_const hδ))).mul_const (elemSymmTwo4 y ^ (-β))
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    exact le_antisymm
      (ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun R hR ↦ hle_R R hR⟩)) bot_le
  let U : lorentzOpenX → Set (Fin 4 → ℝ) := fun y ↦ {ξ | ∑ i : Fin 4, y.1 i * ξ i < 0}
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U
    fun y ↦ isOpen_lt (continuous_dot4 y.1) continuous_const
  refine measure_mono_null (fun ξ hξ ↦ ?_)
    ((measure_biUnion_null_iff hT_cnt).mpr fun z _ ↦ hUy_null z.1 z.2)
  have hex : ∃ y ∈ lorentzOpenX, ∑ i : Fin 4, y i * ξ i < 0 := by
    by_contra hall; push Not at hall; exact hξ.2 hall
  obtain ⟨y, hy, hlt⟩ := hex
  have hmem : ξ ∈ ⋃ z ∈ T, U z := hT_eq ▸ mem_iUnion.mpr ⟨⟨y, hy⟩, hlt⟩
  obtain ⟨z, hzT, hzu⟩ := mem_iUnion₂.mp hmem
  exact mem_iUnion₂.mpr ⟨z, hzT, hzu, hξ.1⟩

private lemma iteratedDeriv_two_elemSymmTwo4_et (β : ℝ) :
    let et : Fin 4 → ℝ := fun _ ↦ 1 / (2 * Real.sqrt 3)
    iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • 1 - s • et) ^ (-β)) 0 =
      β * (2 * β + 1) * (24 : ℝ) ^ (-β - 1) := by
  intro et
  have heq : (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • et) ^ (-β)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ (2 : ℝ) ^ β * (4 * Real.sqrt 3 - s) ^ (-2 * β) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 4 * Real.sqrt 3)]
      with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hlin : 0 < 4 * Real.sqrt 3 - s := by linarith [le_abs_self s]
    have he2 : elemSymmTwo4 ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • et) =
        (4 * Real.sqrt 3 - s) ^ 2 / 2 := by
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hid := lorentzT_sq_sub_lorentzV_sq_eq ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • et)
      have hT : lorentzT ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • et) = 4 * Real.sqrt 3 - s := by
        simp only [lorentzT_def, et, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        field_simp [hs3]; ring
      have hV : ∑ j : Fin 3, (lorentzV ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • et) j) ^ 2 = 0 := by
        simp only [Fin.sum_univ_three, lorentzV_zero, lorentzV_one, lorentzV_two, et,
          Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
      rw [hT, hV, sub_zero] at hid; linarith
    have h2pow : (2 : ℝ) ^ (-β) = ((2 : ℝ) ^ β)⁻¹ := Real.rpow_neg (by norm_num) β
    rw [he2, Real.div_rpow (sq_nonneg _) (by norm_num), h2pow, div_inv_eq_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hlin.le, mul_comm,
      show ((2 : ℕ) : ℝ) * -β = -2 * β by push_cast; ring]
  have h1 := congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (eventuallyEq_iteratedFDeriv_local 2 heq)
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
    one_smul] at h1
  rw [h1, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1_eq : deriv (fun u : ℝ ↦ (2 : ℝ) ^ β * (4 * Real.sqrt 3 - u) ^ (-2 * β)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ (2 : ℝ) ^ β * (2 * β) * (4 * Real.sqrt 3 - s) ^ (-2 * β - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 4 * Real.sqrt 3)]
      with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hlin : 0 < 4 * Real.sqrt 3 - s := by linarith [le_abs_self s]
    refine HasDerivAt.deriv ?_
    convert (((hasDerivAt_id' s).const_sub (4 * Real.sqrt 3)).rpow_const (p := -2 * β)
      (Or.inl hlin.ne')).const_mul ((2 : ℝ) ^ β) using 1; ring
  rw [hd1_eq.deriv_eq]
  have h4s : 4 * Real.sqrt 3 - 0 ≠ 0 := by rw [sub_zero]; positivity
  have hhd2 : HasDerivAt
      (fun s : ℝ ↦ (2 : ℝ) ^ β * (2 * β) * (4 * Real.sqrt 3 - s) ^ (-2 * β - 1))
      ((2 : ℝ) ^ β * (2 * β) * (2 * β + 1) * (4 * Real.sqrt 3) ^ (-2 * β - 2)) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_sub (4 * Real.sqrt 3)).rpow_const (p := -2 * β - 1)
      (Or.inl h4s)).const_mul ((2 : ℝ) ^ β * (2 * β)) using 1
    rw [sub_zero, show (-2 * β - 1 - 1 : ℝ) = -2 * β - 2 by ring]; ring
  rw [hhd2.deriv, show (4 * Real.sqrt 3) ^ (-2 * β - 2) = (48 : ℝ) ^ (-β - 1) by
      rw [← show (4 * Real.sqrt 3) ^ (2 : ℕ) = 48 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring,
    show (48 : ℝ) = 2 * 24 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    show (-β - 1 : ℝ) = -β + (-1) by ring, Real.rpow_add (by norm_num),
    Real.rpow_neg (by norm_num), Real.rpow_neg_one]
  field_simp [(by positivity : (2 : ℝ) ^ β ≠ 0)]

private lemma iteratedDeriv_two_elemSymmTwo4_space {β : ℝ} {w : Fin 4 → ℝ}
    (hw : ∀ s : ℝ, elemSymmTwo4 ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • w) = 24 - s ^ 2 / 2) :
    iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • 1 - s • w) ^ (-β)) 0 =
      β * (24 : ℝ) ^ (-β - 1) := by
  simp_rw [hw]; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1_eq : deriv (fun u : ℝ ↦ (24 - u ^ 2 / 2) ^ (-β)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ β * s * (24 - s ^ 2 / 2) ^ (-β - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hpos : 0 < 24 - s ^ 2 / 2 := by nlinarith [sq_abs s, abs_nonneg s]
    have hq : HasDerivAt (fun u : ℝ ↦ 24 - u ^ 2 / 2) (-s) s := by
      convert ((hasDerivAt_pow 2 s).div_const 2).const_sub 24 using 1; ring
    exact HasDerivAt.deriv (by convert hq.rpow_const (p := -β) (Or.inl hpos.ne') using 1; ring)
  rw [hd1_eq.deriv_eq]
  refine HasDerivAt.deriv ?_
  have ha : HasDerivAt (fun s : ℝ ↦ β * s) β 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul β
  have hq : HasDerivAt (fun s : ℝ ↦ 24 - s ^ 2 / 2) (0 : ℝ) 0 := by
    convert ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).const_sub 24 using 1; norm_num
  convert ha.mul (hq.rpow_const (p := -β - 1)
    (Or.inl (by norm_num : (24 : ℝ) - 0 ^ 2 / 2 ≠ 0))) using 1; norm_num

private lemma not_cm_of_Ioo {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcm : IsCompletelyMonotoneOnCone (piPosCone 4)
      (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β))) : False := by
  have hsh := shifted_cm_of_open_cm hcm
  have hcont : ContinuousOn (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 (x + 1) ^ (-β))
      (piNonnegCone 4 : Set (Fin 4 → ℝ)) := by rw [← closure_piPosCone_eq]; exact hsh.1
  obtain ⟨μ, ⟨hμ_fin, _, hrep⟩, _⟩ :=
    simplicial_bernstein_hausdorff_widder hcont hsh.2.1 hsh.2.2.1 hsh.2.2.2
  have : IsFiniteMeasure μ := hμ_fin
  have hnull := measure_null_outside_dualLorentz hβ0 fun y hy ↦
    laplace_extends_to_lorentzCone hrep hy
  let et : Fin 4 → ℝ := fun _ ↦ 1 / (2 * Real.sqrt 3)
  let e1 : Fin 4 → ℝ := vec4 (1 / 2) (1 / 2) (-1 / 2) (-1 / 2)
  let e2 : Fin 4 → ℝ := vec4 (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)
  let e3 : Fin 4 → ℝ := vec4 (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun w ξ ↦
    (∑ i : Fin 4, w i * ξ i) ^ 2 * Real.exp (-(∑ i : Fin 4, ξ i))
  have hderiv2_lap : ∀ w : Fin 4 → ℝ,
      iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • w) ^ (-β)) 0 =
        ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)), f w ξ ∂μ := by
    intro w
    obtain ⟨ε, hε, hder⟩ := iteratedDeriv_laplace_line (μ := μ)
      (b := (1 : Fin 4 → ℝ)) (fun _ ↦ zero_lt_one) w
    have heq_nhds : (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • (1 : Fin 4 → ℝ) - s • w) ^ (-β)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          Real.exp (-(∑ i : Fin 4, ((1 : Fin 4 → ℝ) i - s * w i) * ξ i)) ∂μ := by
      have hopen : IsOpen {s : ℝ | (1 : Fin 4 → ℝ) - s • w ∈ (piPosCone 4 : Set (Fin 4 → ℝ))} :=
        (isOpen_piPosSet 4).preimage (continuous_const.sub (continuous_id.smul continuous_const))
      have h0_mem : (0 : ℝ) ∈ {s : ℝ | (1 : Fin 4 → ℝ) - s • w ∈ (piPosCone 4 : Set (Fin 4 → ℝ))} :=
        by simp only [mem_ofPred_eq, zero_smul, sub_zero, SetLike.mem_coe, mem_piPosCone,
          Pi.one_apply, zero_lt_one, implies_true]
      filter_upwards [hopen.mem_nhds h0_mem] with s hs
      rw [← show ((1 : Fin 4 → ℝ) - s • w) + 1 = (2 : ℝ) • (1 : Fin 4 → ℝ) - s • w by
        ext i; simp; ring, hrep ((1 : Fin 4 → ℝ) - s • w) (fun i ↦ (hs i).le)]; rfl
    have h1 := congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (eventuallyEq_iteratedFDeriv_local 2 heq_nhds)
    simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
      one_smul] at h1
    rw [h1, hder 2 0 (Metric.mem_ball_self hε)]; simp [f]
  have hint_sq : ∀ w : Fin 4 → ℝ, IntegrableOn (f w) (piNonnegCone 4 : Set (Fin 4 → ℝ)) μ :=
    fun w ↦ by
      have : IsFiniteMeasure (μ.restrict (piNonnegCone 4 : Set (Fin 4 → ℝ))) :=
        isFiniteMeasure_restrict.mpr (measure_ne_top _ _)
      have hf_cont : Continuous (f w) := by
        simpa [f, one_mul] using continuous_dot4_pow_exp w (fun _ ↦ 1) 2
      refine Integrable.of_bound hf_cont.aestronglyMeasurable
        (((|w 0| + |w 1| + |w 2| + |w 3| + 1) / 1) ^ 2 * ((2 : ℕ).factorial : ℝ)) ?_
      filter_upwards [ae_restrict_mem isClosed_piNonnegCone_local.measurableSet] with ξ hξ
      simpa [f, one_mul] using norm_dot_pow_mul_exp_le zero_lt_one w 2 hξ
  have hwave_nonneg :
      0 ≤ iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • 1 - s • et) ^ (-β)) 0 -
          iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • 1 - s • e1) ^ (-β)) 0 -
          iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • 1 - s • e2) ^ (-β)) 0 -
          iteratedDeriv 2 (fun s : ℝ ↦ elemSymmTwo4 ((2 : ℝ) • 1 - s • e3) ^ (-β)) 0 := by
    have h12 : IntegrableOn (fun ξ ↦ f et ξ - f e1 ξ) (piNonnegCone 4 : Set (Fin 4 → ℝ)) μ :=
      (hint_sq et).sub (hint_sq e1)
    have h123 : IntegrableOn (fun ξ ↦ f et ξ - f e1 ξ - f e2 ξ)
        (piNonnegCone 4 : Set (Fin 4 → ℝ)) μ := h12.sub (hint_sq e2)
    have hcomb :
        (∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)), f et ξ ∂μ) -
        (∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)), f e1 ξ ∂μ) -
        (∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)), f e2 ξ ∂μ) -
        (∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)), f e3 ξ ∂μ) =
        ∫ ξ in (piNonnegCone 4 : Set (Fin 4 → ℝ)),
          (f et ξ - f e1 ξ - f e2 ξ - f e3 ξ) ∂μ := by
      rw [← integral_sub (hint_sq et) (hint_sq e1), ← integral_sub h12 (hint_sq e2),
        ← integral_sub h123 (hint_sq e3)]
    rw [hderiv2_lap et, hderiv2_lap e1, hderiv2_lap e2, hderiv2_lap e3, hcomb]
    refine integral_nonneg_of_ae ?_
    have h2 : ∀ᵐ ξ ∂(μ.restrict (piNonnegCone 4 : Set (Fin 4 → ℝ))),
        ξ ∉ (piNonnegCone 4 : Set (Fin 4 → ℝ)) \ dualLorentz := by
      rw [ae_iff, show {a | ¬a ∉ (piNonnegCone 4 : Set (Fin 4 → ℝ)) \ dualLorentz} =
          (piNonnegCone 4 : Set (Fin 4 → ℝ)) \ dualLorentz by ext x; simp,
        Measure.restrict_apply' isClosed_piNonnegCone_local.measurableSet]
      exact measure_mono_null inter_subset_left hnull
    filter_upwards [ae_restrict_mem isClosed_piNonnegCone_local.measurableSet, h2] with ξ hξ1 hξ2
    change 0 ≤ f et ξ - f e1 ξ - f e2 ξ - f e3 ξ
    have hge := dualP_sq_le_dualP0_sq_of_mem hξ1 (by by_contra hn; exact hξ2 ⟨hξ1, hn⟩)
    dsimp only [f]
    rw [show ∑ i : Fin 4, et i * ξ i = dualP0 ξ by simp only [et, dualP0, Fin.sum_univ_four]; ring,
      show ∑ i : Fin 4, e1 i * ξ i = dualP ξ 0 by
        simp only [e1, vec4, dualP, vec3, Fin.sum_univ_four]; ring,
      show ∑ i : Fin 4, e2 i * ξ i = dualP ξ 1 by
        simp only [e2, vec4, dualP, vec3, Fin.sum_univ_four]; ring,
      show ∑ i : Fin 4, e3 i * ξ i = dualP ξ 2 by
        simp only [e3, vec4, dualP, vec3, Fin.sum_univ_four]; ring]
    simp only [Fin.sum_univ_three] at hge
    nlinarith [Real.exp_pos (-(∑ i : Fin 4, ξ i))]
  have hdt_val := iteratedDeriv_two_elemSymmTwo4_et β
  have he1_val := iteratedDeriv_two_elemSymmTwo4_space (β := β) (w := e1) fun s ↦ by
    simp only [elemSymmTwo4_def, e1, vec4, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    ring
  have he2_val := iteratedDeriv_two_elemSymmTwo4_space (β := β) (w := e2) fun s ↦ by
    simp only [elemSymmTwo4_def, e2, vec4, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    ring
  have he3_val := iteratedDeriv_two_elemSymmTwo4_space (β := β) (w := e3) fun s ↦ by
    simp only [elemSymmTwo4_def, e3, vec4, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    ring
  rw [hdt_val, he1_val, he2_val, he3_val] at hwave_nonneg
  have hfac : β * (2 * β + 1) * (24 : ℝ) ^ (-β - 1) - β * (24 : ℝ) ^ (-β - 1) -
      β * (24 : ℝ) ^ (-β - 1) - β * (24 : ℝ) ^ (-β - 1) =
      2 * β * (β - 1) * (24 : ℝ) ^ (-β - 1) := by ring
  rw [hfac] at hwave_nonneg
  linarith [mul_neg_of_neg_of_pos (show 2 * β * (β - 1) < 0 by nlinarith)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 24) (-β - 1))]

end Necessity

/-! ### 5. Main Theorems (Example 2 / Scott–Sokal Cor. 1.6) -/

section MainTheorems

/-- **Example 2 (complete monotonicity characterization on `(0, ∞)⁴`)** (Scott–Sokal, Cor. 1.6,
p. 329): the function `x ↦ elemSymmTwo4 x ^ (-β)` is completely monotone on `piPosCone 4` if and
only if `β = 0` or `1 ≤ β`. -/
theorem elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_iff (β : ℝ) :
    IsCompletelyMonotoneOnCone (piPosCone 4)
      (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 x ^ (-β)) ↔ β = 0 ∨ 1 ≤ β := by
  constructor
  · intro hcm
    by_contra h
    push Not at h
    rcases lt_or_gt_of_ne h.1 with hneg | hpos
    · exact not_cm_of_neg hneg hcm
    · exact not_cm_of_Ioo hpos h.2 hcm
  · exact elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_of_zero_or_ge_one

/-- **Example 2 (complete monotonicity of the shifted function on `[0, ∞)⁴`)**: for `β = 0` or
`1 ≤ β`, the function `x ↦ elemSymmTwo4 (x + 1) ^ (-β)` is completely monotone on
`closure (piPosCone 4) = [0, ∞)⁴`. -/
theorem elemSymmTwo4_rpow_neg_shifted_isCompletelyMonotoneOnClosureCone {β : ℝ}
    (hβ : β = 0 ∨ 1 ≤ β) :
    IsCompletelyMonotoneOnClosureCone (piPosCone 4)
      (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 (x + 1) ^ (-β)) :=
  shifted_cm_of_open_cm
    ((elemSymmTwo4_rpow_neg_isCompletelyMonotoneOnCone_iff β).mpr hβ)

end MainTheorems

end Papers.arxiv_2501_13695
