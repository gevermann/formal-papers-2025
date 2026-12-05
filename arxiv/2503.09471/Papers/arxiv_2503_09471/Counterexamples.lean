module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_09471.IntegralGains

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Compiled Source Discrepancies (`arXiv:2503.09471v1`)

Constructs compiling counterexamples on genuine Hilbert and matrix carriers for the first three
compiled-source discrepancies in Atamas, Dashkovskiy, and Slynko (`arXiv:2503.09471v1`,
`main.tex`; see `CounterexamplesExtended.lean` for Counterexamples
4–6 covering uniform asymptotic stability, pointwise `L¹_loc` Wazewski conditions, and
Corollary 1):

1. `backward_deriv_noncommuting_counterexample`: non-commuting operator order in `\eqref{1**}`
   (`main.tex` line 166), exhibiting `HasDerivAt (fun s ↦ Ω(1, s)) (-(Ω(1, 0) ∘L A(0))) 0`
   together with `-(Ω(1, 0) ∘L A(0)) ≠ -(A(0) ∘L Ω(1, 0))`.
2. `adjugate_cofactor_swap_counterexample`: swapped diagonal cofactors `1 - π₁₁(t₀)` vs
   `1 - π₂₂(t₀)` in the componentwise expansion of `(I - Π(t₀))⁻¹` (`main.tex` lines 271–273 and
   410–425).
3. `finite_horizon_g_sup_counterexample`: insufficiency of the finite-horizon supremum
   `‖gᵢ‖_{ωᵢ, t}` on `[t₀, t]` in `hᵢᵢ(t, t₀)` (`main.tex` lines 272–273 and 418–425) when future
   weights `qᵢ(s)` (`s > t`) exceed earlier values, verified for the exact coupled Lyapunov
   solution `(P₁₁, P₂₂, P₁₂)` of `\eqref{7bis}`.

## Main declarations

* `Papers.arxiv_2503_09471.backward_deriv_noncommuting_counterexample`
* `Papers.arxiv_2503_09471.adjugate_cofactor_swap_counterexample`
* `Papers.arxiv_2503_09471.finite_horizon_g_sup_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.09471v1`):
* `\eqref{1**}` (`main.tex` line 166): `backward_deriv_noncommuting_counterexample`.
* Theorem 1 definition of $h_{ii}$ and Step 2 (`main.tex` lines 271–273, 410–425):
  `adjugate_cofactor_swap_counterexample`, `finite_horizon_g_sup_counterexample`.

## Formalization notes

Documents and refutes compiled-source discrepancies in `arXiv:2503.09471v1` (`main.tex` lines
166, 271–273, and 410–425).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_09471

/-! ### 1. Non-commuting backward derivative order (`main.tex` line 166 `\eqref{1**}`) -/

section Counterexample1

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private noncomputable def ce1Op (t : ℝ) : E₂ →L[ℝ] E₂ :=
  Matrix.toLpCLM 2 (mat2x2 (-t ^ 2) 1 (2 * t - t ^ 4) (t ^ 2))

private noncomputable def ce1FundOp (t : ℝ) : E₂ →L[ℝ] E₂ :=
  Matrix.toLpCLM 2 (mat2x2 1 t (t ^ 2) (1 + t ^ 3))

private noncomputable def ce1InvOp (s : ℝ) : E₂ →L[ℝ] E₂ :=
  Matrix.toLpCLM 2 (mat2x2 (1 + s ^ 3) (-s) (-s ^ 2) 1)

private lemma ce1FundOp_mul_inv (s : ℝ) : ce1FundOp s ∘L ce1InvOp s = 1 := by
  have hm : mat2x2 1 s (s ^ 2) (1 + s ^ 3) * mat2x2 (1 + s ^ 3) (-s) (-s ^ 2) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  simp only [ce1FundOp, ce1InvOp, ← Matrix.toLpCLM_mul, hm, Matrix.toLpCLM_one]

private lemma ce1FundOp_apply (t : ℝ) (x : E₂) :
    ce1FundOp t x = WithLp.toLp 2 ![x 0 + t * x 1, t ^ 2 * x 0 + (1 + t ^ 3) * x 1] := by
  ext i; fin_cases i <;>
    simp [ce1FundOp, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ce1Op_apply (t : ℝ) (x : E₂) :
    ce1Op t x = WithLp.toLp 2 ![-t ^ 2 * x 0 + x 1, (2 * t - t ^ 4) * x 0 + t ^ 2 * x 1] := by
  ext i; fin_cases i <;>
    simp [ce1Op, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ce1Op_continuous : Continuous ce1Op :=
  (Matrix.continuous_toLpCLM (p := 2)).comp <| continuous_matrix fun a b ↦ by
    simp only [mat2x2_def, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> dsimp only <;> fun_prop

private lemma ce1_hasDerivAt_fund (t : ℝ) (x : E₂) :
    HasDerivAt (fun r ↦ ce1FundOp r x) (ce1Op t (ce1FundOp t x)) t := by
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  let e₁ : E₂ := WithLp.toLp 2 ![0, 1]
  have hdecomp : (fun r ↦ ce1FundOp r x) =
      fun r ↦ (x 0 + r * x 1) • e₀ + (r ^ 2 * x 0 + (1 + r ^ 3) * x 1) • e₁ := by
    ext r i; fin_cases i <;> simp [ce1FundOp_apply, e₀, e₁]
  have hd0 : HasDerivAt (fun r : ℝ ↦ x 0 + r * x 1) (x 1) t := by
    simpa using ((hasDerivAt_id t).mul_const (x 1)).const_add (x 0)
  have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * x 0 + (1 + r ^ 3) * x 1)
      (2 * t * x 0 + 3 * t ^ 2 * x 1) t :=
    (((hasDerivAt_pow 2 t).mul_const (x 0)).add
      (((hasDerivAt_pow 3 t).const_add 1).mul_const (x 1))).congr_deriv (by simp)
  rw [hdecomp]
  refine ((hd0.smul_const e₀).add (hd1.smul_const e₁)).congr_deriv ?_
  ext i; fin_cases i <;> simp [e₀, e₁, ce1Op_apply, ce1FundOp_apply] <;> ring

private lemma ce1_evolutionOp_eq (t s : ℝ) :
    evolutionOp ce1Op t s = ce1FundOp t ∘L ce1InvOp s := by
  apply ContinuousLinearMap.ext; intro x
  let y : E₂ := ce1InvOp s x
  let z : ℝ → E₂ := fun r ↦ ce1FundOp r y
  have hz_cont_all : Continuous z :=
    continuous_iff_continuousAt.mpr fun r ↦ (ce1_hasDerivAt_fund r y).continuousAt
  have hint : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, ce1Op τ (z τ) := fun r _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ ce1_hasDerivAt_fund τ y)
      ((ce1Op_continuous.clm_apply hz_cont_all).intervalIntegrable s r), add_sub_cancel]
  have hprop := ODE.eq_l1LinearPropagator_apply ce1Op_continuous.aestronglyMeasurable
    ce1Op_continuous.norm.continuousOn.integrableOn_uIcc hz_cont_all.continuousOn hint
  have hzs : z s = x := by change (ce1FundOp s ∘L ce1InvOp s) x = x; simp [ce1FundOp_mul_inv]
  rw [hzs] at hprop; exact hprop.symm

private lemma ce1InvOp_hasDerivAt (s : ℝ) :
    HasDerivAt ce1InvOp (-(ce1InvOp s ∘L ce1Op s)) s := by
  let B₀ : E₂ →L[ℝ] E₂ := Matrix.toLpCLM 2 (mat2x2 1 0 0 1)
  let B₁ : E₂ →L[ℝ] E₂ := Matrix.toLpCLM 2 (mat2x2 0 (-1) 0 0)
  let B₂ : E₂ →L[ℝ] E₂ := Matrix.toLpCLM 2 (mat2x2 0 0 (-1) 0)
  let B₃ : E₂ →L[ℝ] E₂ := Matrix.toLpCLM 2 (mat2x2 1 0 0 0)
  have heq : ce1InvOp = fun r ↦ B₀ + r • B₁ + r ^ 2 • B₂ + r ^ 3 • B₃ := by
    ext r x i; fin_cases i <;>
      simp [ce1InvOp, B₀, B₁, B₂, B₃, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring
  have hd : HasDerivAt ce1InvOp (0 + (1 : ℝ) • B₁ + (2 * s) • B₂ + (3 * s ^ 2) • B₃) s := by
    have hp (n : ℕ) (c : ℝ) (B : E₂ →L[ℝ] E₂) (h : (n : ℝ) * s ^ (n - 1) = c) :
        HasDerivAt (fun r : ℝ ↦ r ^ n • B) (c • B) s := by
      simpa [h] using (hasDerivAt_pow n s).smul_const B
    exact ((((hasDerivAt_const s B₀).add ((hasDerivAt_id s).smul_const B₁)).add
      (hp 2 (2 * s) B₂ (by simp))).add (hp 3 (3 * s ^ 2) B₃ (by norm_num))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ congrFun heq r)
  refine hd.congr_deriv ?_
  apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [B₁, B₂, B₃, ce1InvOp, ce1Op_apply, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

private lemma ce1_evolutionOp_snd_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun r ↦ evolutionOp ce1Op t r) (-(evolutionOp ce1Op t s ∘L ce1Op s)) s := by
  rw [show (fun r ↦ evolutionOp ce1Op t r) = fun r ↦ ce1FundOp t ∘L ce1InvOp r from
    funext fun r ↦ ce1_evolutionOp_eq t r]
  refine ((ContinuousLinearMap.compL ℝ E₂ E₂ E₂ (ce1FundOp t)).hasFDerivAt.comp_hasDerivAt
    s (ce1InvOp_hasDerivAt s)).congr_deriv ?_
  change ce1FundOp t ∘L (-(ce1InvOp s ∘L ce1Op s)) = -(evolutionOp ce1Op t s ∘L ce1Op s)
  rw [ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, ← ce1_evolutionOp_eq]

/-- **Counterexample 1 (`main.tex` line 166 `\eqref{1**}`)**: for the smooth `2 × 2` linear
system `ẋ = A(t)x` on `EuclideanSpace ℝ (Fin 2)` with `A(0) = [[0, 1], [0, 0]]` and
`Ω(1, 0) = [[1, 1], [1, 2]]`, the backward derivative at `s = 0` is `-(Ω(1, 0) ∘L A(0))`, which
differs from the paper's `-(A(0) ∘L Ω(1, 0))` because `A(0)` and `Ω(1, 0)` do not commute. -/
theorem backward_deriv_noncommuting_counterexample :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsLocBochnerIntegrableFrom 0 A ∧
      HasDerivAt (fun s ↦ evolutionOp A 1 s) (-(evolutionOp A 1 0 ∘L A 0)) 0 ∧
      -(evolutionOp A 1 0 ∘L A 0) ≠ -(A 0 ∘L evolutionOp A 1 0) := by
  refine ⟨ce1Op, ContinuousOn.isLocBochnerIntegrableFrom ce1Op_continuous.continuousOn,
    ce1_evolutionOp_snd_hasDerivAt 1 0, ?_⟩
  intro heq
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  have h1 := congrArg (fun L : E₂ →L[ℝ] E₂ ↦ (L e₀) 0) heq
  rw [ce1_evolutionOp_eq] at h1
  have hlhs : (-(ce1FundOp 1 ∘L ce1InvOp 0 ∘L ce1Op 0) e₀) 0 = 0 := by
    simp [e₀, ce1Op_apply, ce1FundOp_apply, ce1InvOp, Matrix.toLpCLM_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hrhs : (-(ce1Op 0 ∘L (ce1FundOp 1 ∘L ce1InvOp 0)) e₀) 0 = -1 := by
    simp [e₀, ce1Op_apply, ce1FundOp_apply, ce1InvOp, Matrix.toLpCLM_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  simp only [neg_apply, ContinuousLinearMap.comp_apply] at h1 hlhs hrhs
  linarith

end Counterexample1

/-! ### 2. Swapped adjugate cofactors in `h_{ii}` (`main.tex` lines 271–273 and 410–425) -/

section Counterexample2

/-- **Counterexample 2 (`main.tex` lines 271–273 and 410–425)**: for the nonnegative gain matrix
`P = [[9/10, 0], [0, 0]]` (`Matrix.perronRoot P = 9/10 < 1`) and `‖g₁‖ = 1, ‖g₂‖ = 0`, the true
first component of `(1 - P)⁻¹ *ᵥ ![1, 0]` is `(1 - 0) * 1 / (1 - 9/10) = 10` (realized as the
unique fixed point `(10, 0)` of a Collatz contraction), whereas the paper's swapped-cofactor
formula gives `(1 - 9/10) * 1 / (1 - 9/10) = 1 < 10`. -/
theorem adjugate_cofactor_swap_counterexample :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ × ℝ → ℝ × ℝ) (u_star : ℝ × ℝ),
      (∀ i j, 0 ≤ P i j) ∧
      Matrix.perronRoot P < 1 ∧
      IsCollatzContraction P T ∧
      T u_star = u_star ∧
      ‖(T 0).1‖ ≤ 1 ∧
      ‖(T 0).2‖ ≤ 0 ∧
      ((1 - P)⁻¹ *ᵥ ![1, 0]) 0 = 10 ∧
      ‖u_star.1‖ = 10 ∧
      ((1 - P 0 0) * 1 + P 0 1 * 0) / (1 - P.trace + P.det) < ((1 - P)⁻¹ *ᵥ ![1, 0]) 0 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := mat2x2 (9 / 10) 0 0 0
  let T : ℝ × ℝ → ℝ × ℝ := fun u ↦ ((9 / 10) * u.1 + 1, 0)
  have hP_nn : ∀ i j, 0 ≤ P i j := by rw [mat2x2_nonneg_iff]; norm_num
  have hρ : Matrix.perronRoot P < 1 := by
    rw [perronRoot_fin_two_lt_one_iff hP_nn]; simp [P]; norm_num
  have hT : IsCollatzContraction P T := by
    refine ⟨hP_nn, hρ, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · simp only [T, Real.norm_eq_abs, P, mat2x2_apply_zero_zero, mat2x2_apply_zero_one]
      have hsub : 9 / 10 * u.1 + 1 - (9 / 10 * v.1 + 1) = 9 / 10 * (u.1 - v.1) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      linarith [abs_nonneg (u.2 - v.2)]
    · simp only [T, sub_self, norm_zero, P, mat2x2_apply_one_zero, mat2x2_apply_one_one,
        zero_mul, add_zero, le_rfl]
  have hinv0 : ((1 - P)⁻¹ *ᵥ ![1, 0]) 0 = 10 := by
    rw [inv_one_sub_fin_two hP_nn hρ]
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨P, T, (10, 0), hP_nn, hρ, hT, ?_, ?_, ?_, hinv0, ?_, ?_⟩
  · exact Prod.ext (by simp [T]; norm_num) (by simp [T])
  · simp [T]
  · simp [T]
  · simp
  · rw [hinv0]; simp [P]; norm_num

end Counterexample2

/-! ### 3. Finite-horizon `‖g_i‖_{ω_i, t}` vs global supremum (`main.tex` lines 272–273, 418–425)
-/

section Counterexample3

private noncomputable def ce3Tent (s : ℝ) : ℝ :=
  max 0 (1 - |2 * s - 7|)

private noncomputable def ce3Weight (s : ℝ) : ℝ :=
  1 / 1000000 + ce3Tent s

private lemma ce3Tent_continuous : Continuous ce3Tent :=
  continuous_const.max
    (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs)

private lemma ce3Weight_continuous : Continuous ce3Weight :=
  continuous_const.add ce3Tent_continuous

private lemma ce3Tent_nonneg (s : ℝ) : 0 ≤ ce3Tent s :=
  le_max_left 0 _

private lemma ce3Tent_eq_zero_of_not_mem_Icc {s : ℝ} (hs : s ∉ Icc (3 : ℝ) 4) : ce3Tent s = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  apply max_eq_left
  rcases hs with h | h
  · have : 1 ≤ |2 * s - 7| := by rw [le_abs]; right; linarith
    linarith
  · have : 1 ≤ |2 * s - 7| := (le_abs_self _).trans' (by linarith)
    linarith

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ s in Ioi a, Real.exp (-c * s) = Real.exp (-c * a) / c := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun s ↦ -Real.exp (-c * s) / c) (g' := fun s ↦ Real.exp (-c * s)) (a := a) (l := 0)
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul (-c)).exp.neg).div_const c).congr_deriv
      (by simp only [id_eq]; field_simp [hc.ne']))
    (fun s _ ↦ (Real.exp_pos _).le)
    (by
      have hlim : Tendsto (fun s ↦ Real.exp (-c * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
      simpa using (hlim.neg).div_const c)
  simpa [zero_sub, neg_div, neg_neg] using h

private lemma integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-c * s)) (Ioi a) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-c * s)) := by fun_prop
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp (-c * a) / c) a
    (fun _ ↦ hcont.integrableOn_Ioc) (tendsto_id : Tendsto (fun b : ℝ ↦ b) atTop atTop)
    (Eventually.of_forall fun b ↦ ?_)
  change ∫ x in a..b, ‖Real.exp (-c * x)‖ ≤ Real.exp (-c * a) / c
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ -Real.exp (-c * s) / c)
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul (-c)).exp.neg).div_const c).congr_deriv
      (by simp only [id_eq]; field_simp [hc.ne']))
    (hcont.intervalIntegrable a b)
  have hpos : 0 ≤ Real.exp (-c * b) / c := div_nonneg (Real.exp_pos _).le hc.le
  linarith [show -Real.exp (-c * b) / c = -(Real.exp (-c * b) / c) by ring,
    show -Real.exp (-c * a) / c = -(Real.exp (-c * a) / c) by ring]

private lemma integrableOn_Ioi_of_compact_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ s, s ∉ Icc (3 : ℝ) 4 → f s = 0) (a : ℝ) :
    IntegrableOn f (Ioi a) := by
  have hnn : ∀ s, 0 ≤ ‖f s‖ := fun _ ↦ norm_nonneg _
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ s in Icc (3 : ℝ) 4, ‖f s‖) a
    (fun _ ↦ hf.integrableOn_Ioc) (tendsto_id : Tendsto (fun b : ℝ ↦ b) atTop atTop)
    (Eventually.of_forall fun b ↦ ?_)
  change ∫ x in a..b, ‖f x‖ ≤ ∫ s in Icc (3 : ℝ) 4, ‖f s‖
  rcases le_or_gt a b with hab | hba
  · have hzero : ∫ s in Ioc a b \ Icc 3 4, ‖f s‖ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [hsupp s hs.2]
    rw [intervalIntegral.integral_of_le hab, ← inter_union_sdiff (Ioc a b) (Icc 3 4),
      setIntegral_union disjoint_inf_sdiff (measurableSet_Ioc.diff measurableSet_Icc)
        (hf.norm.integrableOn_Icc.mono_set inter_subset_right)
        ((integrableOn_zero (μ := volume)).congr_fun
          (fun s hs ↦ by simp [hsupp s hs.2]) (measurableSet_Ioc.diff measurableSet_Icc)),
      hzero, add_zero]
    exact setIntegral_mono_set hf.norm.integrableOn_Icc
      (Eventually.of_forall hnn) inter_subset_right.eventuallySubset
  · rw [intervalIntegral.integral_of_ge hba.le]
    have hnonpos : -∫ s in Ioc b a, ‖f s‖ ≤ 0 :=
      neg_nonpos.mpr (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hnn s)
    have hnonneg : 0 ≤ ∫ s in Icc (3 : ℝ) 4, ‖f s‖ :=
      setIntegral_nonneg measurableSet_Icc fun s _ ↦ hnn s
    linarith

private noncomputable def ce3A11 (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private noncomputable def ce3A12 (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma ce3_evolutionOp_diag (t s : ℝ) :
    evolutionOp ce3A11 t s = Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext; intro x
  let z : ℝ → ℝ := fun r ↦ Real.exp (-(r - s)) * x
  have hzd : ∀ r : ℝ, HasDerivAt z (ce3A11 r (z r)) r := fun r ↦ by
    refine ((((hasDerivAt_id r).sub_const s).neg.exp).mul_const x).congr_deriv ?_
    change Real.exp (-(r - s)) * -1 * x = ce3A11 r (z r)
    simp only [z, ce3A11, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun r ↦ (hzd r).continuousAt
  have hA_cont : Continuous ce3A11 := continuous_const
  have hint : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, ce3A11 τ (z τ) := fun r _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hzd τ) ((hA_cont.clm_apply hz_cont).intervalIntegrable s r)
    rw [hftc, add_sub_cancel]
  have hprop := ODE.eq_l1LinearPropagator_apply hA_cont.aestronglyMeasurable
    hA_cont.norm.continuousOn.integrableOn_uIcc hz_cont.continuousOn hint
  have hzs : z s = x := by simp [z]
  rw [hzs] at hprop
  simpa [z, evolutionOp_def, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
    hprop.symm

private lemma ce3_norm_smul_id (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

private lemma ce3_adjoint_smul_id (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ).adjoint = c • ContinuousLinearMap.id ℝ ℝ := by
  rw [map_smul, ContinuousLinearMap.adjoint_id]

private lemma ce3Weight_nonneg (s : ℝ) : 0 ≤ ce3Weight s := by
  dsimp [ce3Weight]; linarith [ce3Tent_nonneg s]

private lemma ce3Weight_le_two (s : ℝ) : ce3Weight s ≤ 2 := by
  have ht : ce3Tent s ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (2 * s - 7)])
  dsimp [ce3Weight]; linarith

private lemma ce3_integrableOn_exp_mul_weight {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-c * s) * ce3Weight s) (Ioi a) := by
  have h1 : IntegrableOn (fun s ↦ (1 / 1000000 : ℝ) * Real.exp (-c * s)) (Ioi a) :=
    (integrableOn_Ioi_exp_neg_mul hc a).const_mul _
  have h2 : IntegrableOn (fun s ↦ Real.exp (-c * s) * ce3Tent s) (Ioi a) :=
    integrableOn_Ioi_of_compact_Icc
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ce3Tent_continuous)
      (fun s hs ↦ by simp [ce3Tent_eq_zero_of_not_mem_Icc hs]) a
  have hsum : (fun s ↦ Real.exp (-c * s) * ce3Weight s) =
      fun s ↦ (1 / 1000000 : ℝ) * Real.exp (-c * s) + Real.exp (-c * s) * ce3Tent s := by
    ext s; dsimp [ce3Weight]; ring
  rw [hsum]; exact h1.add h2

private lemma ce3_hasDerivAt_integral_Ioi {f : ℝ → ℝ} (hf : Continuous f)
    (hint : IntegrableOn f (Ioi (-1)) volume) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r ↦ ∫ s in Ioi r, f s) (-f t) t := by
  let F : ℝ → ℝ := fun r ↦ (∫ s in Ioi (-1), f s) - ∫ s in (-1)..r, f s
  have hev : (fun r ↦ ∫ s in Ioi r, f s) =ᶠ[𝓝 t] F := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with r (hr : -1 < r)
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi hint hr.le
    dsimp only [F]; linarith
  have hftc : HasDerivAt (fun r ↦ ∫ s in (-1)..r, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (-1) t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact (((hasDerivAt_const t _).sub hftc).congr_of_eventuallyEq hev).congr_deriv (by ring)

private noncomputable def ce3_p11 (t : ℝ) : ℝ :=
  (1 / 2) * ∫ s in Ioi t, (Real.exp (-(s - t)) + Real.exp (-3 * (s - t))) * ce3Weight s

private noncomputable def ce3_p12 (t : ℝ) : ℝ :=
  (1 / 2) * ∫ s in Ioi t, (Real.exp (-(s - t)) - Real.exp (-3 * (s - t))) * ce3Weight s

private lemma ce3_p_linear_eq (σ t : ℝ) :
    (1 / 2) * ∫ s in Ioi t, (Real.exp (-(s - t)) + σ * Real.exp (-3 * (s - t))) * ce3Weight s =
      (1 / 2) * (Real.exp t * (∫ s in Ioi t, Real.exp (-1 * s) * ce3Weight s) +
        σ * (Real.exp (3 * t) * (∫ s in Ioi t, Real.exp (-3 * s) * ce3Weight s))) := by
  have heq : (fun s ↦ (Real.exp (-(s - t)) + σ * Real.exp (-3 * (s - t))) * ce3Weight s) =
      fun s ↦ Real.exp t * (Real.exp (-1 * s) * ce3Weight s) +
        (σ * Real.exp (3 * t)) * (Real.exp (-3 * s) * ce3Weight s) := by
    ext s
    rw [show -(s - t) = t + -1 * s by ring, Real.exp_add,
      show -3 * (s - t) = 3 * t + -3 * s by ring, Real.exp_add]; ring
  rw [heq, integral_add ((ce3_integrableOn_exp_mul_weight zero_lt_one t).const_mul _)
      ((ce3_integrableOn_exp_mul_weight (by norm_num : (0 : ℝ) < 3) t).const_mul _),
    integral_const_mul, integral_const_mul]; ring

private lemma ce3_p11_eq (t : ℝ) :
    ce3_p11 t = (1 / 2) *
      (Real.exp t * (∫ s in Ioi t, Real.exp (-1 * s) * ce3Weight s) +
        Real.exp (3 * t) * (∫ s in Ioi t, Real.exp (-3 * s) * ce3Weight s)) := by
  simpa [ce3_p11] using ce3_p_linear_eq 1 t

private lemma ce3_p12_eq (t : ℝ) :
    ce3_p12 t = (1 / 2) *
      (Real.exp t * (∫ s in Ioi t, Real.exp (-1 * s) * ce3Weight s) -
        Real.exp (3 * t) * (∫ s in Ioi t, Real.exp (-3 * s) * ce3Weight s)) := by
  simpa [ce3_p12, sub_eq_add_neg, neg_mul] using ce3_p_linear_eq (-1) t

private lemma ce3_p_bounds (t : ℝ) :
    0 ≤ ce3_p11 t ∧ ce3_p11 t ≤ 2 ∧ 0 ≤ ce3_p12 t ∧ ce3_p12 t ≤ 2 := by
  have hI_nn (c : ℝ) : 0 ≤ ∫ s in Ioi t, Real.exp (-c * s) * ce3Weight s :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (ce3Weight_nonneg s)
  have hI_le {c : ℝ} (hc : 0 < c) :
      ∫ s in Ioi t, Real.exp (-c * s) * ce3Weight s ≤ 2 * (Real.exp (-c * t) / c) := by
    have hmono := setIntegral_mono_on (ce3_integrableOn_exp_mul_weight hc t)
      ((integrableOn_Ioi_exp_neg_mul hc t).const_mul 2) measurableSet_Ioi
      fun s _ ↦ by nlinarith [Real.exp_pos (-c * s), ce3Weight_le_two s]
    rwa [integral_const_mul, integral_Ioi_exp_neg_mul hc t] at hmono
  have he (c : ℝ) : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1 : Real.exp t * (∫ s in Ioi t, Real.exp (-1 * s) * ce3Weight s) ≤ 2 := by
    have h1' := hI_le zero_lt_one; simp only [neg_one_mul, div_one] at h1'
    calc Real.exp t * (∫ s in Ioi t, Real.exp (-1 * s) * ce3Weight s)
        ≤ Real.exp t * (2 * Real.exp (-t)) := by
          simpa only [neg_one_mul] using mul_le_mul_of_nonneg_left h1' (Real.exp_pos t).le
      _ = 2 := by
        have := he 1; simp only [one_mul, neg_one_mul] at this; linear_combination 2 * this
  have h3 : Real.exp (3 * t) * (∫ s in Ioi t, Real.exp (-3 * s) * ce3Weight s) ≤ 2 / 3 := by
    calc Real.exp (3 * t) * (∫ s in Ioi t, Real.exp (-3 * s) * ce3Weight s)
        ≤ Real.exp (3 * t) * (2 * (Real.exp (-3 * t) / 3)) :=
          mul_le_mul_of_nonneg_left (hI_le (by norm_num)) (Real.exp_pos _).le
      _ = 2 / 3 := by linear_combination (2 / 3) * he 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ce3_p11_eq]; exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (hI_nn 1))
        (mul_nonneg (Real.exp_pos _).le (hI_nn 3)))
  · rw [ce3_p11_eq]; linarith
  · rw [ce3_p12]; refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi
      fun s (hs : t < s) ↦ mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        (ce3Weight_nonneg s))
  · rw [ce3_p12_eq]
    have h3nn : 0 ≤ Real.exp (3 * t) * (∫ s in Ioi t, Real.exp (-3 * s) * ce3Weight s) :=
      mul_nonneg (Real.exp_pos _).le (hI_nn 3)
    linarith

private lemma ce3_p_solves_scalar_7bis {t : ℝ} (ht : 0 ≤ t) :
    ce3_p11 t = ∫ s in Ioi t, Real.exp (-2 * (s - t)) * (ce3Weight s + ce3_p12 s) ∧
      ce3_p12 t = ∫ s in Ioi t, Real.exp (-2 * (s - t)) * ce3_p11 s := by
  let I₁ : ℝ → ℝ := fun r ↦ ∫ s in Ioi r, Real.exp (-1 * s) * ce3Weight s
  let I₃ : ℝ → ℝ := fun r ↦ ∫ s in Ioi r, Real.exp (-3 * s) * ce3Weight s
  have hId {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) :
      HasDerivAt (fun x ↦ ∫ s in Ioi x, Real.exp (-c * s) * ce3Weight s)
        (-(Real.exp (-c * r) * ce3Weight r)) r :=
    ce3_hasDerivAt_integral_Ioi
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ce3Weight_continuous)
      (ce3_integrableOn_exp_mul_weight hc (-1)) hr
  have hexp (r : ℝ) :
      Real.exp (-r) * Real.exp (-1 * r) = Real.exp (-2 * r) ∧
      Real.exp r * Real.exp (-3 * r) = Real.exp (-2 * r) ∧
      Real.exp (-r) = Real.exp (-2 * r) * Real.exp r ∧
      Real.exp r = Real.exp (-2 * r) * Real.exp (3 * r) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [← Real.exp_add]; congr 1; ring)
  let u₁ : ℝ → ℝ := fun r ↦ -(Real.exp (-2 * r) * ce3_p11 r)
  let u₂ : ℝ → ℝ := fun r ↦ -(Real.exp (-2 * r) * ce3_p12 r)
  have hu_eq (r : ℝ) :
      u₁ r = -(1 / 2) * (Real.exp (-r) * I₁ r + Real.exp r * I₃ r) ∧
      u₂ r = -(1 / 2) * (Real.exp (-r) * I₁ r - Real.exp r * I₃ r) := by
    obtain ⟨_, _, e1b, e3b⟩ := hexp r
    dsimp only [u₁, u₂]; rw [ce3_p11_eq, ce3_p12_eq]
    exact ⟨by linear_combination (1 / 2) * I₁ r * e1b + (1 / 2) * I₃ r * e3b,
      by linear_combination (1 / 2) * I₁ r * e1b - (1 / 2) * I₃ r * e3b⟩
  have hu₁_d : ∀ r ∈ Ici t, HasDerivAt u₁ (Real.exp (-2 * r) * (ce3Weight r + ce3_p12 r)) r := by
    intro r (hr : t ≤ r); have hr0 : 0 ≤ r := ht.trans hr
    have hd := ((((hasDerivAt_id r).neg.exp).mul (hId (c := 1) zero_lt_one hr0)).add
      ((hasDerivAt_id r).exp.mul (hId (c := 3) (by norm_num) hr0))).const_mul (-(1 / 2 : ℝ))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
      exact (hu_eq y).1)).congr_deriv ?_
    obtain ⟨e1, e3, e1b, e3b⟩ := hexp r
    rw [ce3_p12_eq]; simp only [Pi.neg_apply, id_eq]
    linear_combination (1 / 2) * ce3Weight r * e1 + (1 / 2) * ce3Weight r * e3 +
      (1 / 2) * I₁ r * e1b - (1 / 2) * I₃ r * e3b
  have hu₂_d : ∀ r ∈ Ici t, HasDerivAt u₂ (Real.exp (-2 * r) * ce3_p11 r) r := by
    intro r (hr : t ≤ r); have hr0 : 0 ≤ r := ht.trans hr
    have hd := ((((hasDerivAt_id r).neg.exp).mul (hId (c := 1) zero_lt_one hr0)).sub
      ((hasDerivAt_id r).exp.mul (hId (c := 3) (by norm_num) hr0))).const_mul (-(1 / 2 : ℝ))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
      exact (hu_eq y).2)).congr_deriv ?_
    obtain ⟨e1, e3, e1b, e3b⟩ := hexp r
    rw [ce3_p11_eq]; simp only [Pi.neg_apply, id_eq]
    linear_combination (1 / 2) * ce3Weight r * e1 - (1 / 2) * ce3Weight r * e3 +
      (1 / 2) * I₁ r * e1b + (1 / 2) * I₃ r * e3b
  have hlim_exp : Tendsto (fun r ↦ 2 * Real.exp (-2 * r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul 2
  have hu_lim (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 2) :
      Tendsto (fun r ↦ -(Real.exp (-2 * r) * f r)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim_exp.neg) hlim_exp
      (fun r ↦ by
        rw [show -(2 * r) = -2 * r by ring]; nlinarith [(hf r).1, (hf r).2, Real.exp_pos (-2 * r)])
      (fun r ↦ by nlinarith [(hf r).1, (hf r).2, Real.exp_pos (-2 * r)])
  have hint1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hu₁_d
    (fun r _ ↦
      mul_nonneg (Real.exp_pos _).le (add_nonneg (ce3Weight_nonneg r) (ce3_p_bounds r).2.2.1))
    (hu_lim ce3_p11 fun r ↦ ⟨(ce3_p_bounds r).1, (ce3_p_bounds r).2.1⟩)
  have hint2 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hu₂_d
    (fun r _ ↦ mul_nonneg (Real.exp_pos _).le (ce3_p_bounds r).1)
    (hu_lim ce3_p12 fun r ↦ ⟨(ce3_p_bounds r).2.2.1, (ce3_p_bounds r).2.2.2⟩)
  have he2t : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hshift (f : ℝ → ℝ) : (fun s ↦ Real.exp (-2 * (s - t)) * f s) =
      fun s ↦ Real.exp (2 * t) * (Real.exp (-2 * s) * f s) := by
    ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ⟨by
      rw [hshift, integral_const_mul, hint1]; dsimp only [u₁]; linear_combination -ce3_p11 t * he2t,
    by
      rw [hshift, integral_const_mul, hint2]; dsimp only [u₂]; linear_combination -ce3_p12 t * he2t⟩

private lemma ce3_conj_diag (f : ℝ → ℝ) (s t : ℝ) :
    (evolutionOp ce3A11 s t).adjoint ∘L (f s • ContinuousLinearMap.id ℝ ℝ) ∘L
        evolutionOp ce3A11 s t =
      (Real.exp (-2 * (s - t)) * f s) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext; intro x
  rw [ce3_evolutionOp_diag, ce3_adjoint_smul_id]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hexp : Real.exp (-(s - t)) * Real.exp (-(s - t)) = Real.exp (-2 * (s - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination f s * x * hexp

/-- **Counterexample 3 (`main.tex` lines 272–273 and 418–425)**: for the symmetric coupled
system on `H₁ = ℝ, H₂ = ℝ` with `A₁₁ = A₂₂ = -1`, `A₁₂ = A₂₁ = 1/2`, `ω₁ = ω₂ = 1`, and
`q(s) = 10⁻⁶ + max(0, 1 - |2s - 7|)` (small on `[0, 1]`, pulse on `[3, 4]`), the gain matrix
`P(0) = [[1/8, 1/8], [1/8, 1/8]]` has `Matrix.perronRoot P(0) = 1/4 < 1`, the operator triple
`(P₁₁, P₂₂, P₁₂)` solves all three coupled Lyapunov integral equations `\eqref{7bis}` on `[0, ∞)`,
yet `‖P₁₁(1)‖` strictly exceeds the paper's finite-horizon bound `h₁₁(1, 0)` built from
`max_{r ∈ [0, 1]} g₁(r)`. -/
theorem finite_horizon_g_sup_counterexample :
    ∃ (q : ℝ → ℝ) (P₁₁ P₂₂ P₁₂ : ℝ → ℝ →L[ℝ] ℝ),
      let A₁₁ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let A₁₂ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let A₂₁ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let A₂₂ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let α : ℝ → ℝ := fun t ↦ Real.exp (-t)
      let β : ℝ → ℝ := fun s ↦ Real.exp s
      let γ : ℝ → ℝ := fun t ↦ Real.exp t
      let δ : ℝ → ℝ := fun s ↦ Real.exp (-s)
      let π_diag : ℝ := 2 * sSup ((fun t ↦ β t ^ 2 * ∫ s in Ioi t,
        α s * ‖A₂₁ s‖ * β s * ∫ p in Ioi s, α p * α p * ‖A₁₂ p‖) '' Ici 0)
      let π_off : ℝ := 2 * sSup ((fun t ↦ β t ^ 2 * ∫ s in Ioi t,
        α s * ‖A₂₁ s‖ * β s * ∫ p in Ioi s, α p * α p * ‖A₂₁ p‖) '' Ici 0)
      let P : Matrix (Fin 2) (Fin 2) ℝ := mat2x2 π_diag π_off π_off π_diag
      IsAdmissibleWeight 0 q ∧
      IsDecoupledEvolutionBound 0 A₁₁ α β γ δ ∧
      IsDecoupledEvolutionBound 0 A₂₂ α β γ δ ∧
      P = mat2x2 (1 / 8) (1 / 8) (1 / 8) (1 / 8) ∧
      Matrix.perronRoot P < 1 ∧
      (∀ t : ℝ, 0 ≤ t →
        P₁₁ t = ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
          (q s • 1 + P₁₂ s ∘L A₂₁ s + (A₂₁ s).adjoint ∘L (P₁₂ s).adjoint) ∘L
            evolutionOp A₁₁ s t ∧
        P₂₂ t = ∫ s in Ioi t, (evolutionOp A₂₂ s t).adjoint ∘L
          (q s • 1 + (A₁₂ s).adjoint ∘L P₁₂ s + (P₁₂ s).adjoint ∘L A₁₂ s) ∘L
            evolutionOp A₂₂ s t ∧
        P₁₂ t = ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
          (P₁₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L P₂₂ s) ∘L
            evolutionOp A₂₂ s t) ∧
      ((1 - P 0 0) * sSup ((fun r ↦ gWeight q α β r) '' Icc 0 1) +
        P 0 1 * sSup ((fun r ↦ gWeight q α β r) '' Icc 0 1)) /
        (1 - P.trace + P.det) < ‖P₁₁ 1‖ := by
  let P₁₁op : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ ce3_p11 t • ContinuousLinearMap.id ℝ ℝ
  let P₁₂op : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ ce3_p12 t • ContinuousLinearMap.id ℝ ℝ
  refine ⟨ce3Weight, P₁₁op, P₁₁op, P₁₂op, ?_⟩
  intro A₁₁ A₁₂ A₂₁ A₂₂ α β γ δ π_diag π_off P
  have hdec : IsDecoupledEvolutionBound 0 A₁₁ α β γ δ := by
    refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
      fun t _ ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩, ?_, ?_⟩
    · intro t s _ _; change ‖evolutionOp ce3A11 t s‖ ≤ α t * β s
      rw [ce3_evolutionOp_diag, ce3_norm_smul_id, abs_of_pos (Real.exp_pos _)]
      dsimp [α, β]; rw [← Real.exp_add]; exact le_of_eq (by congr 1; ring)
    · intro t s _ _; change ‖evolutionOp ce3A11 t s‖ ≤ (γ t)⁻¹ * (δ s)⁻¹
      rw [ce3_evolutionOp_diag, ce3_norm_smul_id, abs_of_pos (Real.exp_pos _)]
      dsimp [γ, δ]; rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
  have hgain_val :
      (2 * sSup ((fun t ↦ β t ^ 2 * ∫ s in Ioi t, α s * ‖ce3A12 s‖ * β s *
        ∫ p in Ioi s, α p * α p * ‖ce3A12 p‖) '' Ici 0)) = 1 / 8 := by
    have hnorm : ∀ r : ℝ, ‖ce3A12 r‖ = 1 / 2 := fun r ↦ by
      dsimp [ce3A12]; rw [ce3_norm_smul_id, abs_of_pos (by norm_num)]
    have h1s (s : ℝ) : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hconst : ∀ t : ℝ, β t ^ 2 * ∫ s in Ioi t, α s * ‖ce3A12 s‖ * β s *
        ∫ p in Ioi s, α p * α p * ‖ce3A12 p‖ = 1 / 16 := fun t ↦ by
      have hin (s : ℝ) :
          (∫ p in Ioi s, α p * α p * ‖ce3A12 p‖) = (1 / 4) * Real.exp (-2 * s) := by
        have heq : (fun p ↦ α p * α p * ‖ce3A12 p‖) = fun p ↦ (1 / 2) * Real.exp (-2 * p) := by
          ext p; rw [hnorm]; dsimp [α]; rw [show -2 * p = -p + -p by ring, Real.exp_add]; ring
        rw [heq, integral_const_mul, integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2) s]; ring
      simp_rw [hin]
      have hout : (∫ s in Ioi t, α s * ‖ce3A12 s‖ * β s *
          ((1 / 4) * Real.exp (-2 * s))) = (1 / 16) * Real.exp (-2 * t) := by
        have heq : (fun s ↦ α s * ‖ce3A12 s‖ * β s * ((1 / 4) * Real.exp (-2 * s))) =
            fun s ↦ (1 / 8) * Real.exp (-2 * s) := by
          ext s; rw [hnorm]; dsimp [α, β]
          calc Real.exp (-s) * (1 / 2) * Real.exp s * ((1 / 4) * Real.exp (-2 * s))
              = (1 / 8) * (Real.exp (-s) * Real.exp s) * Real.exp (-2 * s) := by ring
            _ = (1 / 8) * Real.exp (-2 * s) := by rw [h1s]; ring
        rw [heq, integral_const_mul, integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2) t]; ring
      rw [hout]; dsimp [β]; rw [← Real.exp_nat_mul]
      have hc : Real.exp (↑(2 : ℕ) * t) * Real.exp (-2 * t) = 1 := by
        rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
      linear_combination (1 / 16) * hc
    have himg : ((fun t ↦ β t ^ 2 * ∫ s in Ioi t, α s * ‖ce3A12 s‖ * β s *
        ∫ p in Ioi s, α p * α p * ‖ce3A12 p‖) '' Ici 0) = ({1 / 16} : Set ℝ) := by
      simp_rw [hconst]; exact nonempty_Ici.image_const (1 / 16 : ℝ)
    rw [himg, csSup_singleton]; norm_num
  have hP_eq : P = mat2x2 (1 / 8) (1 / 8) (1 / 8) (1 / 8) := by
    dsimp [P, π_diag, π_off, A₁₂, A₂₁]; exact congrArg (fun x ↦ mat2x2 x x x x) hgain_val
  have hP_nn : ∀ i j, 0 ≤ P i j := by rw [hP_eq, mat2x2_nonneg_iff]; norm_num
  have hρ : Matrix.perronRoot P < 1 := by
    rw [perronRoot_fin_two_lt_one_iff hP_nn, hP_eq]; simp; norm_num
  have h7bis : ∀ t : ℝ, 0 ≤ t →
      P₁₁op t = ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (ce3Weight s • 1 + P₁₂op s ∘L A₂₁ s + (A₂₁ s).adjoint ∘L (P₁₂op s).adjoint) ∘L
          evolutionOp A₁₁ s t ∧
      P₁₁op t = ∫ s in Ioi t, (evolutionOp A₂₂ s t).adjoint ∘L
        (ce3Weight s • 1 + (A₁₂ s).adjoint ∘L P₁₂op s + (P₁₂op s).adjoint ∘L A₁₂ s) ∘L
          evolutionOp A₂₂ s t ∧
      P₁₂op t = ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (P₁₁op s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L P₁₁op s) ∘L
          evolutionOp A₂₂ s t := by
    intro t ht
    obtain ⟨hp11, hp12⟩ := ce3_p_solves_scalar_7bis ht
    have hm1 (s : ℝ) : ce3Weight s • (1 : ℝ →L[ℝ] ℝ) + P₁₂op s ∘L A₂₁ s +
        (A₂₁ s).adjoint ∘L (P₁₂op s).adjoint =
        (ce3Weight s + ce3_p12 s) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro x
      dsimp only [P₁₂op, A₂₁]; rw [ce3_adjoint_smul_id, ce3_adjoint_smul_id]; simp; ring
    have hm2 (s : ℝ) : ce3Weight s • (1 : ℝ →L[ℝ] ℝ) + (A₁₂ s).adjoint ∘L P₁₂op s +
        (P₁₂op s).adjoint ∘L A₁₂ s =
        (ce3Weight s + ce3_p12 s) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro x
      dsimp only [P₁₂op, A₁₂]; rw [ce3_adjoint_smul_id, ce3_adjoint_smul_id]; simp; ring
    have hm3 (s : ℝ) : P₁₁op s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L P₁₁op s =
        ce3_p11 s • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro x
      dsimp only [P₁₁op, A₁₂, A₂₁]; rw [ce3_adjoint_smul_id]; simp; ring
    have hstep (f : ℝ → ℝ) (p : ℝ) (hp : p = ∫ s in Ioi t, Real.exp (-2 * (s - t)) * f s) :
        p • ContinuousLinearMap.id ℝ ℝ = ∫ s in Ioi t,
          (evolutionOp ce3A11 s t).adjoint ∘L (f s • ContinuousLinearMap.id ℝ ℝ) ∘L
            evolutionOp ce3A11 s t := by
      let L : ℝ →ₗᵢ[ℝ] (ℝ →L[ℝ] ℝ) :=
        { toLinearMap :=
            (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ)).toLinearMap
          norm_map' := fun r ↦ by
            simp [ce3_norm_smul_id, Real.norm_eq_abs] }
      calc p • ContinuousLinearMap.id ℝ ℝ
          = L p := rfl
        _ = L (∫ s in Ioi t, Real.exp (-2 * (s - t)) * f s) := congrArg L hp
        _ = ∫ s in Ioi t, L (Real.exp (-2 * (s - t)) * f s) :=
              (L.integral_comp_comm (fun s ↦ Real.exp (-2 * (s - t)) * f s)).symm
        _ = ∫ s in Ioi t, (Real.exp (-2 * (s - t)) * f s) • ContinuousLinearMap.id ℝ ℝ := rfl
        _ = _ := congrArg (∫ s in Ioi t, · s) (funext fun s ↦ (ce3_conj_diag f s t).symm)
    have hA_eq : A₁₁ = ce3A11 ∧ A₂₂ = ce3A11 := ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hA_eq.1]; simpa only [hm1] using hstep _ _ hp11
    · rw [hA_eq.2]; simpa only [hm2] using hstep _ _ hp11
    · rw [hA_eq.1, hA_eq.2]; simpa only [hm3] using hstep _ _ hp12
  refine ⟨⟨ce3Weight_continuous.continuousOn, fun t _ ↦ by
    dsimp [ce3Weight]; linarith [ce3Tent_nonneg t]⟩, hdec, hdec, hP_eq, hρ, h7bis, ?_⟩
  have htent_int_Ioi (a : ℝ) : IntegrableOn (fun s ↦ ce3Tent s * Real.exp (-2 * s)) (Ioi a) :=
    integrableOn_Ioi_of_compact_Icc
      (ce3Tent_continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (fun s hs ↦ by simp [ce3Tent_eq_zero_of_not_mem_Icc hs]) a
  have htent_eq_3 {r : ℝ} (hr : r ≤ 1) :
      ∫ s in Ioi r, ce3Tent s * Real.exp (-2 * s) =
        ∫ s in Ioi 3, ce3Tent s * Real.exp (-2 * s) := by
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi (htent_int_Ioi r) (by linarith : r ≤ 3)
    have hzero : ∫ s in r..3, ce3Tent s * Real.exp (-2 * s) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : r ≤ 3)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hle : ce3Tent s ≤ 0 := max_le le_rfl (by
          have : 1 ≤ |2 * s - 7| := by rw [le_abs]; right; linarith [hs.2]
          linarith)
        simp [le_antisymm hle (ce3Tent_nonneg s)]
    linarith
  set J : ℝ := ∫ s in Ioi 3, ce3Tent s * Real.exp (-2 * s)
  have hg_bound :
      ∀ r ∈ Icc (0 : ℝ) 1, gWeight ce3Weight α β r ≤ 1 / 2000000 + Real.exp 2 * J := by
    intro r hr; rw [gWeight_def]
    have hrew : (fun s ↦ ce3Weight s * α s ^ 2) =
        fun s ↦ (1 / 1000000) * Real.exp (-2 * s) + ce3Tent s * Real.exp (-2 * s) := by
      ext s; dsimp [ce3Weight, α]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hrew, integral_add
        ((integrableOn_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2) r).const_mul _)
        (htent_int_Ioi r), integral_const_mul,
      integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2) r, htent_eq_3 hr.2]
    have hexp_le : β r ^ 2 ≤ Real.exp 2 := by
      dsimp [β]; rw [← Real.exp_nat_mul]; push_cast; exact Real.exp_le_exp.mpr (by linarith [hr.2])
    have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (ce3Tent_nonneg s) (Real.exp_pos _).le
    have hc : β r ^ 2 * Real.exp (-2 * r) = 1 := by
      dsimp [β]; rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc β r ^ 2 * (1 / 1000000 * (Real.exp (-2 * r) / 2) + J)
        = (β r ^ 2 * Real.exp (-2 * r)) / 2000000 + β r ^ 2 * J := by ring
      _ = 1 / 2000000 + β r ^ 2 * J := by rw [hc]
      _ ≤ 1 / 2000000 + Real.exp 2 * J := by gcongr
  have hsup_le : sSup ((fun r ↦ gWeight ce3Weight α β r) '' Icc 0 1) ≤
      1 / 2000000 + Real.exp 2 * J := by
    refine csSup_le ⟨gWeight ce3Weight α β 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; exact hg_bound r hr
  have hP_ge : (Real.exp 3 / 2) * J ≤ ‖P₁₁op 1‖ := by
    have hlow : ∀ s ∈ Ioi (1 : ℝ), Real.exp 3 * (ce3Tent s * Real.exp (-2 * s)) ≤
        (Real.exp (-(s - 1)) + Real.exp (-3 * (s - 1))) * ce3Weight s := fun s _ ↦ by
      by_cases hs : s ∈ Icc (3 : ℝ) 4
      · have hexp : Real.exp 3 * Real.exp (-2 * s) ≤ Real.exp (-(s - 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hs.1])
        have hw : ce3Tent s ≤ ce3Weight s := by dsimp [ce3Weight]; linarith
        calc Real.exp 3 * (ce3Tent s * Real.exp (-2 * s))
            = (Real.exp 3 * Real.exp (-2 * s)) * ce3Tent s := by ring
          _ ≤ Real.exp (-(s - 1)) * ce3Weight s := by gcongr; exact ce3Tent_nonneg s
          _ ≤ (Real.exp (-(s - 1)) + Real.exp (-3 * (s - 1))) * ce3Weight s := by
              nlinarith [Real.exp_pos (-3 * (s - 1)), ce3Tent_nonneg s]
      · rw [ce3Tent_eq_zero_of_not_mem_Icc hs]; simp only [zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (ce3Weight_nonneg s)
    have h3 : (∫ s in Ioi (1 : ℝ), Real.exp 3 * (ce3Tent s * Real.exp (-2 * s))) =
        Real.exp 3 * J := by rw [integral_const_mul]; congr 1; exact htent_eq_3 le_rfl
    have hintR : IntegrableOn
        (fun s ↦ (Real.exp (-(s - 1)) + Real.exp (-3 * (s - 1))) * ce3Weight s) (Ioi 1) := by
      have heq : (fun s ↦ (Real.exp (-(s - 1)) + Real.exp (-3 * (s - 1))) * ce3Weight s) =
          fun s ↦ Real.exp 1 * (Real.exp (-1 * s) * ce3Weight s) +
            Real.exp 3 * (Real.exp (-3 * s) * ce3Weight s) := by
        ext s; rw [show -(s - 1) = 1 + -1 * s by ring, Real.exp_add,
          show -3 * (s - 1) = 3 + -3 * s by ring, Real.exp_add]; ring
      rw [heq]
      exact ((ce3_integrableOn_exp_mul_weight zero_lt_one 1).const_mul _).add
        ((ce3_integrableOn_exp_mul_weight (by norm_num : (0 : ℝ) < 3) 1).const_mul _)
    have hmono := setIntegral_mono_on ((htent_int_Ioi 1).const_mul (Real.exp 3)) hintR
      measurableSet_Ioi hlow
    have hnormP : ‖P₁₁op 1‖ = ce3_p11 1 := by
      dsimp only [P₁₁op]; rw [ce3_norm_smul_id, abs_of_nonneg (ce3_p_bounds 1).1]
    have hP11 : ce3_p11 1 = (1 / 2) * ∫ s in Ioi (1 : ℝ),
        (Real.exp (-(s - 1)) + Real.exp (-3 * (s - 1))) * ce3Weight s := rfl
    linarith
  have he1_fine : (1957 / 720 : ℝ) ≤ Real.exp 1 := by
    have h7 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h7; linarith
  have hJ_pos : 1 / 40000 ≤ J := by
    have hsub : Icc (13 / 4 : ℝ) (15 / 4) ⊆ Ioi 3 := fun _ hs ↦ lt_of_lt_of_le (by norm_num) hs.1
    have hlow : ∀ s ∈ Icc (13 / 4 : ℝ) (15 / 4),
        (1 / 2 : ℝ) * Real.exp (-8) ≤ ce3Tent s * Real.exp (-2 * s) := fun s hs ↦ by
      have habs : |2 * s - 7| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht : 1 / 2 ≤ ce3Tent s := le_max_of_le_right (by linarith)
      have he : Real.exp (-8) ≤ Real.exp (-2 * s) := Real.exp_le_exp.mpr (by linarith [hs.2])
      nlinarith [Real.exp_pos (-8)]
    have h1 := setIntegral_mono_set (htent_int_Ioi 3)
      (Eventually.of_forall fun s ↦ mul_nonneg (ce3Tent_nonneg s) (Real.exp_pos _).le)
      hsub.eventuallySubset
    have h2 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-8)) (Icc (13 / 4) (15 / 4)))
      ((htent_int_Ioi 3).mono_set hsub) measurableSet_Icc hlow
    have hconst : ∫ _ in Icc (13 / 4 : ℝ) (15 / 4), (1 / 2 : ℝ) * Real.exp (-8) =
        (1 / 4 : ℝ) * Real.exp (-8) := by
      rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
    have he8 : (1 / 10000 : ℝ) ≤ Real.exp (-8) := by
      rw [Real.exp_neg 8, show Real.exp 8 = (Real.exp 1) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
      have hup : Real.exp 1 ≤ 3 := by
        have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 4)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith [(abs_le.mp hb).2]
      have hinv := inv_anti₀ (pow_pos (Real.exp_pos 1) 8)
        ((pow_le_pow_left₀ (Real.exp_pos 1).le hup 8).trans (by norm_num : (3 : ℝ) ^ 8 ≤ 10000))
      norm_num at hinv ⊢; exact hinv
    linarith
  have hsimp : ((1 - P 0 0) * sSup ((fun r ↦ gWeight ce3Weight α β r) '' Icc 0 1) +
      P 0 1 * sSup ((fun r ↦ gWeight ce3Weight α β r) '' Icc 0 1)) / (1 - P.trace + P.det) =
      (4 / 3) * sSup ((fun r ↦ gWeight ce3Weight α β r) '' Icc 0 1) := by
    rw [hP_eq]; simp; ring
  rw [hsimp]
  have he3_eq : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h_e2 : (27 / 10 : ℝ) ^ 2 ≤ Real.exp 2 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h_diff : (1 / 40 : ℝ) * Real.exp 2 ≤ (Real.exp 1 / 2 - 4 / 3) * Real.exp 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 2).le
  nlinarith

end Counterexample3

end Papers.arxiv_2503_09471
