module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.ShiftedSech
public import Papers.arxiv_2508_19330.KondoAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Tower Free-Energy Evaluations, Degeneracy Identities, and Impurity Entropy Limits

Constant-`η` asymptotic evaluations across the Kondo, YSR I, YSR II, unscreened local-moment, and
fixed odd-$N$ sectors (`main.tex:198--360, 848--895, 908--1007, 1045--1131`).

## Main results

- **Kondo, YSR I, and split-tower evaluations**: `integral_sech_pair`,
  `integral_shiftedSechKernel_half_bounds`, `kondoImpurityFreeEnergyReal_const`,
  `kondoImpurityFreeEnergyImag_const`, `ysrITower2FreeEnergy_const`, `ysrITower1FreeEnergy_const`,
  `splitTower{1,2,3}FreeEnergy_at_{zero,infty}`, `ysrII_towerEntropies_at_{zero,infty,delta_1p3}`,
  `unscreened_k3_towerEntropies`, `unscreened_towerEntropies_at_delta_1p85`.
- **Fixed odd-$N$ sector evaluations**: `fixedNYsrITower{1,2}_at_zero_and_infty`,
  `fixedNYsrIITowers_at_{zero,infty}`, `fixedNYsrI_gap_pos`, `fixedNYsrII_barrier_pos`.
- **Degeneracy identities and total entropy limits**: `ysrI_exp_entropy_sum_infty`,
  `ysrII_exp_entropy_sum_zero`, `ysrII_exp_entropy_sum_infty`, `unscreened_exp_entropy_sum_zero`,
  `unscreened_exp_entropy_sum_infty`, `ysrI_totalEntropy_tendsto_*`,
  `ysrII_totalEntropy_tendsto_*`, `unscreened_totalEntropy_at_*`,
  `fixedNYsrI_totalEntropy_tendsto_*`, `fixedNYsrII_totalEntropy_tendsto_*`.
- **Large-`δ` (`k → ∞`) fading limits**: `tendsto_unscreened_entropy1_zero_atTop`,
  `tendsto_unscreened_entropy2_zero_atTop`, `tendsto_unscreened_weight3_zero_atTop`,
  `tendsto_unscreened_entropy1_infty_atTop`, `tendsto_unscreened_entropy2_infty_atTop`,
  `tendsto_unscreened_weight3_infty_atTop`, `tendsto_floor_two_mul_atTop`, and
  `tendsto_unscreened_fading_delta_atTop`.
-/

public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### 1. Private Helpers for Entropy Derivatives, Phase Geometry, and Asymptotics -/

private lemma entropy_of_const {F : ℝ → ℝ} (c : ℝ) (h : ∀ t, F t = c) (T : ℝ) :
    impurityEntropy F T = 0 := by
  rw [show F = fun _ ↦ c from funext h, impurityEntropy_def, deriv_const, neg_zero]

private lemma entropy_of_lin {F : ℝ → ℝ} (E S : ℝ) (h : ∀ t, F t = E - t * S) (T : ℝ) :
    impurityEntropy F T = S := by
  have hd : HasDerivAt (fun t : ℝ ↦ E - t * S) (-S) T := by
    simpa using (hasDerivAt_const T E).fun_sub ((hasDerivAt_id T).mul_const S)
  rw [show F = fun t ↦ E - t * S from funext h, impurityEntropy_def, hd.deriv, neg_neg]

private lemma entropy_of_neg_mul {F : ℝ → ℝ} (S : ℝ) (h : ∀ t, F t = -t * S) (T : ℝ) :
    impurityEntropy F T = S := entropy_of_lin 0 S (fun t ↦ by rw [h t]; ring) T

private lemma entropy_of_mul {F : ℝ → ℝ} (S : ℝ) (h : ∀ t, F t = t * S) (T : ℝ) :
    impurityEntropy F T = -S := entropy_of_lin 0 (-S) (fun t ↦ by rw [h t]; ring) T

private lemma multiTower2_fun_eq {a₁ a₂ b₁ b₂ : ℝ → ℝ}
    (h₁ : ∀ t, a₁ t = b₁ t) (h₂ : ∀ t, a₂ t = b₂ t) :
    (fun t ↦ multiTowerFreeEnergy t ![a₁ t, a₂ t]) =
      fun t ↦ multiTowerFreeEnergy t ![b₁ t, b₂ t] := by
  ext t; congr 1; ext i; fin_cases i <;> [exact h₁ t; exact h₂ t]

private lemma multiTower2_swap_eq (t a b : ℝ) :
    multiTowerFreeEnergy t ![a, b] = multiTowerFreeEnergy t ![b, a] := by
  rw [multiTowerFreeEnergy_def, multiTowerFreeEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two,
    add_comm]; rfl

private lemma multiTower3_fun_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ → ℝ}
    (h₁ : ∀ t, a₁ t = b₁ t) (h₂ : ∀ t, a₂ t = b₂ t) (h₃ : ∀ t, a₃ t = b₃ t) :
    (fun t ↦ multiTowerFreeEnergy t ![a₁ t, a₂ t, a₃ t]) =
      fun t ↦ multiTowerFreeEnergy t ![b₁ t, b₂ t, b₃ t] := by
  ext t; congr 1; ext i; fin_cases i <;> [exact h₁ t; exact h₂ t; exact h₃ t]

private lemma cos_pi_mul_pos_of_abs_lt_half {ζ : ℝ} (hζ : |ζ| < 1 / 2) :
    0 < Real.cos (Real.pi * ζ) := by
  rw [abs_lt] at hζ
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma cos_pi_mul_neg_of_ysrI {δ : ℝ} (hδ : IsYSRIPhase δ) :
    Real.cos (Real.pi * δ) < 0 := by
  rw [isYSRIPhase_iff] at hδ
  rw [show Real.pi * δ = Real.pi * (δ - 1 / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))

private lemma abs_ysrEnergy_pos_ysrI {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    0 < |ysrEnergy m δ| := by
  rw [isYSRIPhase_iff] at hδ; rw [ysrEnergy_def, abs_pos]
  have hsin : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  nlinarith

private lemma ysrEnergy_pos_ysrII {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    0 < ysrEnergy m δ := by
  rw [isYSRIIPhase_iff] at hδ
  rw [ysrEnergy_def, show Real.pi * δ = Real.pi * (δ - 1) + Real.pi by ring, Real.sin_add_pi]
  have hpos : 0 < Real.sin (Real.pi * (δ - 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  nlinarith

private lemma ysrEnergy_lt_ysrII {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    ysrEnergy m δ < m := by
  rw [isYSRIIPhase_iff] at hδ
  rw [ysrEnergy_def, show Real.pi * δ = Real.pi * (δ - 1) + Real.pi by ring, Real.sin_add_pi]
  have hlt1 : Real.sin (Real.pi * (δ - 1)) < 1 := by
    refine lt_of_le_of_ne (Real.sin_le_one _) fun h1 ↦ ?_
    have hcos_sq := Real.sin_sq_add_cos_sq (Real.pi * (δ - 1))
    have hcos_pos : 0 < Real.cos (Real.pi * (δ - 1)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    nlinarith [sq_nonneg (Real.cos (Real.pi * (δ - 1)))]
  nlinarith

private lemma split_bounds_of_gt_one {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    2 ≤ k ∧ (k : ℝ) < 2 * δ ∧ 2 * δ < (k : ℝ) + 1 ∧ 0 < (2 * δ - (k : ℝ)) / 2 ∧
      (2 * δ - (k : ℝ)) / 2 < 1 / 2 ∧ 0 < ((k : ℝ) + 1 - 2 * δ) / 2 ∧
      ((k : ℝ) + 1 - 2 * δ) / 2 < 1 / 2 := by
  have hfl : (2 : ℤ) ≤ Int.floor (2 * δ) := by rw [Int.le_floor]; push_cast; linarith
  have hk_cast : (Int.toNat (Int.floor (2 * δ)) : ℝ) = (Int.floor (2 * δ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ Int.floor (2 * δ))
  have hlt1 : (Int.floor (2 * δ) : ℝ) < 2 * δ :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hnot ⟨Int.floor (2 * δ), heq.symm⟩
  have hlt2 : 2 * δ < (Int.floor (2 * δ) : ℝ) + 1 := Int.lt_floor_add_one (2 * δ)
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk_cast] <;> linarith

private lemma toNat_floor_ysrII {δ : ℝ} (hδ : IsYSRIIPhase δ) :
    Int.toNat (Int.floor (2 * δ)) = 2 ∧ ¬ ∃ n : ℤ, 2 * δ = (n : ℝ) := by
  rw [isYSRIIPhase_iff] at hδ
  have hfl : Int.floor (2 * δ) = 2 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
  refine ⟨by rw [hfl]; rfl, fun ⟨n, hn⟩ ↦ ?_⟩
  have : (2 : ℤ) < n := by exact_mod_cast (by linarith : (2 : ℝ) < n)
  have : n < (3 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 3)
  omega

private lemma unscreened_floor_ge_three {δ : ℝ} (hδ : IsUnscreenedPhase δ) :
    3 ≤ Int.toNat (Int.floor (2 * δ)) := by
  rw [isUnscreenedPhase_iff] at hδ
  have hfl : (3 : ℤ) ≤ Int.floor (2 * δ) := by rw [Int.le_floor]; push_cast; linarith
  omega

private lemma nat_cast_sub_one {k : ℕ} (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  linarith

private lemma nat_cast_sub_two {k : ℕ} (hk : 2 ≤ k) : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
  have : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (by omega : k - 2 + 2 = k)
  linarith

private lemma log_one_add_sq_sub_one (n : ℕ) :
    Real.log (1 + ((n : ℝ) ^ 2 - 1)) = 2 * Real.log (n : ℝ) := by
  rw [show 1 + ((n : ℝ) ^ 2 - 1) = (n : ℝ) ^ (2 : ℕ) by ring, Real.log_pow]; norm_num

private lemma log_one_add_succ_sq_sub_one (n : ℕ) :
    Real.log (1 + ((n + 1 : ℝ) ^ 2 - 1)) = 2 * Real.log ((n : ℝ) + 1) := by
  rw [show 1 + ((n + 1 : ℝ) ^ 2 - 1) = ((n : ℝ) + 1) ^ (2 : ℕ) by ring, Real.log_pow]; norm_num

private lemma twoTower_shifted_entropy_eq (E S₁ S₂ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t ![E - t * S₁, -t * S₂]) T =
      Real.log (Real.exp (S₁ - E / T) + Real.exp S₂) +
        (E / T) * Real.exp (S₁ - E / T) / (Real.exp (S₁ - E / T) + Real.exp S₂) := by
  have hfun : (fun t ↦ multiTowerFreeEnergy t ![E - t * S₁, -t * S₂]) =
      fun t ↦ multiTowerFreeEnergy t (fun i : Fin 2 ↦ ![E, 0] i - t * ![S₁, S₂] i) := by
    ext t; congr 1; ext i; fin_cases i <;> simp
  rw [hfun, impurityEntropy_multiTowerFreeEnergy_shiftedLinear ![E, 0] ![S₁, S₂] hT]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, zero_div, zero_mul]
  ring

private lemma tendsto_twoTower_nhdsGT_zero {E a b : ℝ} (hE : 0 < E) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ Real.log (a * Real.exp (-E / T) + b) +
        a * ((E / T) * Real.exp (-E / T) / (a * Real.exp (-E / T) + b)))
      (𝓝[>] 0) (𝓝 (Real.log b)) := by
  simpa using (tendsto_mixing_term_nhdsGT_zero a hE hb).add
    ((tendsto_activation_bump_nhdsGT_zero a hE hb).const_mul a)

private lemma tendsto_twoTower_atTop {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ Real.log (a * Real.exp (-E / T) + b) +
        a * ((E / T) * Real.exp (-E / T) / (a * Real.exp (-E / T) + b)))
      atTop (𝓝 (Real.log (a + b))) := by
  simpa using (tendsto_mixing_term_atTop (E := E) (add_pos_of_nonneg_of_pos ha hb)).add
    ((tendsto_activation_bump_atTop (E := E) ha hb).const_mul a)

private lemma tendsto_ysrI_model_nhdsGT_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (fun T : ℝ ↦
        impurityEntropy (fun t ↦ multiTowerFreeEnergy t ![E - t * Real.log 2, -t * 0]) T)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ Real.log (2 * Real.exp (-E / T) + 1) +
      2 * ((E / T) * Real.exp (-E / T) / (2 * Real.exp (-E / T) + 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one] using
      tendsto_twoTower_nhdsGT_zero (E := E) (a := 2) (b := 1) hE zero_lt_one
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hexp : Real.exp (Real.log 2 - E / T) = 2 * Real.exp (-E / T) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log zero_lt_two, neg_div]
  rw [twoTower_shifted_entropy_eq E (Real.log 2) 0 hT.ne', hexp, Real.exp_zero]; ring

private lemma tendsto_ysrI_model_atTop (E : ℝ) :
    Tendsto (fun T : ℝ ↦
        impurityEntropy
          (fun t ↦ multiTowerFreeEnergy t ![E - t * Real.log (3 / 2), -t * (-Real.log 2)]) T)
      atTop (𝓝 (Real.log 2)) := by
  have hlim := tendsto_twoTower_atTop (E := E) (a := (3 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  have h1 : Real.exp (Real.log (3 / 2) - E / T) = (3 / 2 : ℝ) * Real.exp (-E / T) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), neg_div]
  have h2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  rw [twoTower_shifted_entropy_eq E (Real.log (3 / 2)) (-Real.log 2) hT, h1, h2]; ring

private lemma tendsto_nhdsGT_and_atTop_of_eq {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ {T : ℝ}, T ≠ 0 → f T = c) :
    Tendsto f (𝓝[>] 0) (𝓝 c) ∧ Tendsto f atTop (𝓝 c) :=
  ⟨tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T); exact (h hT.ne').symm),
   tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT; exact (h hT).symm)⟩

private lemma tendsto_log_add_div_add_atTop (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + a) / ((k : ℝ) + b))) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + b) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := b))
  have harg : Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) / ((k : ℝ) + b)) atTop (𝓝 1) := by
    refine (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden) :
      Tendsto (fun k : ℕ ↦ 1 + (a - b) / ((k : ℝ) + b)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil |b|)] with k hk
    have hk_gt : |b| < (k : ℝ) := by exact_mod_cast (Nat.lt_of_ceil_lt hk : |b| < (k : ℝ))
    have hne : (k : ℝ) + b ≠ 0 := by linarith [neg_le_abs b, abs_nonneg b]
    field_simp [hne]; ring
  simpa [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg

private lemma tendsto_one_div_add_mul_add_atTop (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + a) * ((k : ℝ) + b))) atTop (𝓝 0) := by
  have h1 : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using ((h1 a).mul (h1 b)).congr fun k ↦ mul_comm _ _

/-! ### 2. Kernel Integral Helpers and Kondo Constant-`η` Evaluations -/

/-- The integral of `1 / cosh (π * (λ + d)) + 1 / cosh (π * (λ - d))` over `ℝ` equals `2`. -/
theorem integral_sech_pair (d : ℝ) :
    ∫ lam : ℝ,
      (1 / Real.cosh (Real.pi * (lam + d)) + 1 / Real.cosh (Real.pi * (lam - d))) = 2 := by
  have hp : ∀ x : ℝ, 1 / Real.cosh (Real.pi * x) = 2 * takahashiKernel x := fun x ↦ by
    rw [takahashiKernel_def]; field_simp [(Real.cosh_pos _).ne']
  have hf : ∀ s : ℝ, Integrable (fun lam : ℝ ↦ 1 / Real.cosh (Real.pi * (lam + s))) := fun s ↦
    ((integrable_takahashiKernel.comp_add_right s).const_mul 2).congr
      (.of_forall fun lam ↦ (hp (lam + s)).symm)
  have hi : ∀ s : ℝ, ∫ lam : ℝ, 1 / Real.cosh (Real.pi * (lam + s)) = 1 := fun s ↦ by
    rw [show (fun lam : ℝ ↦ 1 / Real.cosh (Real.pi * (lam + s))) =
        fun lam : ℝ ↦ 2 * takahashiKernel (lam + s) from funext fun lam ↦ hp (lam + s),
      integral_const_mul, integral_add_right_eq_self takahashiKernel s, integral_takahashiKernel]
    norm_num
  have hf2 : Integrable (fun lam : ℝ ↦ 1 / Real.cosh (Real.pi * (lam - d))) := by
    simpa [sub_eq_add_neg] using hf (-d)
  have hi2 : ∫ lam : ℝ, 1 / Real.cosh (Real.pi * (lam - d)) = 1 := by
    simpa [sub_eq_add_neg] using hi (-d)
  rw [integral_add (hf d) hf2, hi d, hi2]; norm_num

/-- For `|ζ| < 1 / 2`, the shifted hyperbolic-secant kernel integrates to `2`. -/
theorem integral_shiftedSechKernel_abs_lt_half {ζ : ℝ} (hζ : |ζ| < 1 / 2) :
    ∫ lam : ℝ, shiftedSechKernel ζ lam = 2 := by
  have hcos : 0 < Real.cos (Real.pi * ζ) := cos_pi_mul_pos_of_abs_lt_half hζ
  rw [integral_shiftedSechKernel hcos.ne', ite_eq_left_iff.mpr fun h ↦ absurd hcos h]

/-- For `0 < ζ < 1 / 2`, the shifted hyperbolic-secant kernel integrates to `2`. -/
theorem integral_shiftedSechKernel_half_bounds {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1 / 2) :
    ∫ lam : ℝ, shiftedSechKernel ζ lam = 2 :=
  integral_shiftedSechKernel_abs_lt_half (abs_lt.mpr ⟨by linarith, h1⟩)

/-- For `IsYSRIPhase δ`, the shifted hyperbolic-secant kernel integrates to `-2`. -/
theorem integral_shiftedSechKernel_ysrI {δ : ℝ} (hδ : IsYSRIPhase δ) :
    ∫ lam : ℝ, shiftedSechKernel δ lam = -2 := by
  have hcos : Real.cos (Real.pi * δ) < 0 := cos_pi_mul_neg_of_ysrI hδ
  rw [integral_shiftedSechKernel hcos.ne, ite_eq_right_iff.mpr fun h ↦ absurd hcos h.not_gt]

/-- Constant-`η` evaluation of the real-`d` Kondo impurity free energy:
$F_{\mathrm{imp}}(T) = -\frac{T}{2}\ln(1 + c)$. -/
theorem kondoImpurityFreeEnergyReal_const (T d c : ℝ) :
    kondoImpurityFreeEnergyReal T d (fun _ ↦ c) = -(T / 2) * Real.log (1 + c) := by
  rw [kondoImpurityFreeEnergyReal_def, MeasureTheory.integral_mul_const, integral_sech_pair d]
  ring

/-- Zero-temperature (`c = 0`) and high-temperature (`c = 3`) real-`d` Kondo limits. -/
theorem kondoImpurityReal_limits (T d : ℝ) :
    kondoImpurityFreeEnergyReal T d (fun _ ↦ 0) = 0 ∧
      impurityEntropy (fun t ↦ kondoImpurityFreeEnergyReal t d (fun _ ↦ 0)) T = 0 ∧
      kondoImpurityFreeEnergyReal T d (fun _ ↦ 3) = -T * Real.log 2 ∧
      impurityEntropy (fun t ↦ kondoImpurityFreeEnergyReal t d (fun _ ↦ 3)) T = Real.log 2 := by
  have h0 : ∀ t, kondoImpurityFreeEnergyReal t d (fun _ ↦ 0) = 0 := fun t ↦ by
    simp [kondoImpurityFreeEnergyReal_const]
  have hI : ∀ t, kondoImpurityFreeEnergyReal t d (fun _ ↦ 3) = -t * Real.log 2 := fun t ↦ by
    rw [kondoImpurityFreeEnergyReal_const, show (1 + (3 : ℝ)) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow]; norm_num; ring
  exact ⟨h0 T, entropy_of_const 0 h0 T, hI T, entropy_of_neg_mul (Real.log 2) hI T⟩

/-- Constant-`η` evaluation of the imaginary-`d = iδ` Kondo free energy (`|δ| < 1 / 2`):
$F_{\mathrm{imp}}(T) = -\frac{T}{2}\ln(1 + c)$. -/
theorem kondoImpurityFreeEnergyImag_const {δ : ℝ} (hδ : |δ| < 1 / 2) (T c : ℝ) :
    kondoImpurityFreeEnergyImag T δ (fun _ ↦ c) = -(T / 2) * Real.log (1 + c) := by
  rw [kondoImpurityFreeEnergyImag_def, MeasureTheory.integral_mul_const,
    integral_shiftedSechKernel_abs_lt_half hδ]; ring

/-- Zero-temperature (`c = 0`) and high-temperature (`c = 3`) Kondo imaginary-`d` entropies. -/
theorem kondoImpurityImag_limits {δ : ℝ} (hδ : |δ| < 1 / 2) (T : ℝ) :
    impurityEntropy (fun t ↦ kondoImpurityFreeEnergyImag t δ (fun _ ↦ 0)) T = 0 ∧
      impurityEntropy (fun t ↦ kondoImpurityFreeEnergyImag t δ (fun _ ↦ 3)) T = Real.log 2 :=
  ⟨entropy_of_const 0 (fun t ↦ by simp [kondoImpurityFreeEnergyImag_const hδ]) T,
   entropy_of_neg_mul (Real.log 2) (fun t ↦ by
    rw [kondoImpurityFreeEnergyImag_const hδ, show (1 + (3 : ℝ)) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow]; norm_num; ring) T⟩

/-! ### 3. YSR I Constant-`η` Evaluations -/

/-- Constant-`η` evaluation of YSR I tower-2 free energy:
$F_{\mathrm{imp}}^{(\mathcal{T}_2)}(T) = \frac{T}{2}\ln(1 + c)$. -/
theorem ysrITower2FreeEnergy_const {δ : ℝ} (hδ : IsYSRIPhase δ) (T c : ℝ) :
    ysrITower2FreeEnergy T δ (fun _ ↦ c) = (T / 2) * Real.log (1 + c) := by
  rw [ysrITower2FreeEnergy_def, MeasureTheory.integral_mul_const,
    integral_shiftedSechKernel_ysrI hδ]; ring

/-- Zero- and high-temperature YSR I tower-2 free energies and entropies (`main.tex:225--226`). -/
theorem ysrITower2_at_zero_and_infty {δ : ℝ} (hδ : IsYSRIPhase δ) (T : ℝ) :
    ysrITower2FreeEnergy T δ (fun _ ↦ 0) = 0 ∧
      impurityEntropy (fun t ↦ ysrITower2FreeEnergy t δ (fun _ ↦ 0)) T = 0 ∧
      ysrITower2FreeEnergy T δ (fun _ ↦ 3) = T * Real.log 2 ∧
      impurityEntropy (fun t ↦ ysrITower2FreeEnergy t δ (fun _ ↦ 3)) T = -Real.log 2 := by
  have h0 : ∀ t, ysrITower2FreeEnergy t δ (fun _ ↦ 0) = 0 := fun t ↦ by
    simp [ysrITower2FreeEnergy_const hδ]
  have hI : ∀ t, ysrITower2FreeEnergy t δ (fun _ ↦ 3) = t * Real.log 2 := fun t ↦ by
    rw [ysrITower2FreeEnergy_const hδ, show (1 + (3 : ℝ)) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow]; norm_num; ring
  exact ⟨h0 T, entropy_of_const 0 h0 T, hI T, entropy_of_mul (Real.log 2) hI T⟩

/-- Constant-`η` evaluation of YSR I tower-1 free energy:
$F_{\mathrm{imp}}^{(\mathcal{T}_1)}(T) = |E_\delta| + \frac{T}{2}\ln(1 + c_1) -
\frac{T}{2}\ln(1 + c_2)$. -/
theorem ysrITower1FreeEnergy_const {δ : ℝ} (hδ : IsYSRIPhase δ) (m T c₁ c₂ : ℝ) :
    ysrITower1FreeEnergy m T δ (fun _ ↦ c₁) (fun _ ↦ c₂) =
      |ysrEnergy m δ| + (T / 2) * Real.log (1 + c₁) - (T / 2) * Real.log (1 + c₂) := by
  have hshift : |δ - 1 / 2| < 1 / 2 := by
    rw [isYSRIPhase_iff] at hδ; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [ysrITower1FreeEnergy_def, ysrITower2FreeEnergy_const hδ,
    MeasureTheory.integral_mul_const, integral_shiftedSechKernel_abs_lt_half hshift]; ring

/-- Zero- and high-temperature YSR I tower-1 free energies and entropies (`main.tex:227--228`). -/
theorem ysrITower1_at_zero_and_infty {δ : ℝ} (hδ : IsYSRIPhase δ) (m T : ℝ) :
    ysrITower1FreeEnergy m T δ (fun _ ↦ 0) (fun _ ↦ 3) = |ysrEnergy m δ| - T * Real.log 2 ∧
      impurityEntropy (fun t ↦ ysrITower1FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3)) T =
        Real.log 2 ∧
      ysrITower1FreeEnergy m T δ (fun _ ↦ 3) (fun _ ↦ 8) =
        |ysrEnergy m δ| - T * Real.log (3 / 2) ∧
      impurityEntropy (fun t ↦ ysrITower1FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8)) T =
        Real.log (3 / 2) := by
  have hl4 : Real.log (1 + (3 : ℝ)) = 2 * Real.log 2 := by
    rw [show (1 + (3 : ℝ)) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hl9 : Real.log (1 + (8 : ℝ)) = 2 * Real.log 3 := by
    rw [show (1 + (8 : ℝ)) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h0 : ∀ t, ysrITower1FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3) =
      |ysrEnergy m δ| - t * Real.log 2 := fun t ↦ by
    rw [ysrITower1FreeEnergy_const hδ, add_zero, Real.log_one, hl4]; ring
  have hI : ∀ t, ysrITower1FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8) =
      |ysrEnergy m δ| - t * Real.log (3 / 2) := fun t ↦ by
    rw [ysrITower1FreeEnergy_const hδ, hl4, hl9, Real.log_div (by norm_num) (by norm_num)]; ring
  exact ⟨h0 T, entropy_of_lin _ _ h0 T, hI T, entropy_of_lin _ _ hI T⟩

/-! ### 4. General `δ > 1` (`2δ ∉ ℤ`) Three-Tower Evaluations, YSR II, and Unscreened `k = 3` -/

private lemma split_sech_integrals {δ : ℝ} (hδ : 1 < δ) (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    let ζ₁ : ℝ := (2 * δ - (k : ℝ)) / 2
    let ζ₂ : ℝ := ((k : ℝ) + 1 - 2 * δ) / 2
    Real.cos (Real.pi * ζ₁) ≠ 0 ∧ Real.cos (Real.pi * ζ₂) ≠ 0 ∧
      ∫ lam : ℝ, shiftedSechKernel ζ₁ lam = 2 ∧ ∫ lam : ℝ, shiftedSechKernel ζ₂ lam = 2 := by
  obtain ⟨_, _, _, h1p, h1l, h2p, h2l⟩ := split_bounds_of_gt_one hδ hnot
  exact ⟨(cos_pi_mul_pos_of_abs_lt_half (abs_lt.mpr ⟨by linarith, h1l⟩)).ne',
    (cos_pi_mul_pos_of_abs_lt_half (abs_lt.mpr ⟨by linarith, h2l⟩)).ne',
    integral_shiftedSechKernel_half_bounds h1p h1l,
    integral_shiftedSechKernel_half_bounds h2p h2l⟩

/-- Constant-`η` evaluation of `splitTower1FreeEnergy` for `δ > 1` and `2δ ∉ ℤ`. -/
theorem splitTower1FreeEnergy_const {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (T : ℝ) (c : ℕ → ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower1FreeEnergy T δ (fun n _ ↦ c n) =
      -(T / 2) * (Real.log (1 + c (k + 1)) - Real.log (1 + c k)) := by
  obtain ⟨hc1, hc2, hi1, hi2⟩ := split_sech_integrals hδ hnot
  dsimp only; rw [splitTower1FreeEnergy_def]; dsimp only
  rw [integral_sub ((integrable_shiftedSechKernel hc1).mul_const _)
      ((integrable_shiftedSechKernel hc2).mul_const _),
    integral_mul_const, integral_mul_const, hi1, hi2]; ring

/-- Constant-`η` evaluation of `splitTower2FreeEnergy` for `δ > 1` and `2δ ∉ ℤ`. -/
theorem splitTower2FreeEnergy_const {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m T : ℝ) (c : ℕ → ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower2FreeEnergy m T δ (fun n _ ↦ c n) =
      (if δ < 3 / 2 then ysrEnergy m δ else 0) +
        (T / 2) * (Real.log (1 + c (k - 1)) - Real.log (1 + c (k - 2))) := by
  obtain ⟨hc1, hc2, hi1, hi2⟩ := split_sech_integrals hδ hnot
  dsimp only; rw [splitTower2FreeEnergy_def]; dsimp only
  rw [integral_sub ((integrable_shiftedSechKernel hc1).mul_const _)
      ((integrable_shiftedSechKernel hc2).mul_const _),
    integral_mul_const, integral_mul_const, hi1, hi2]; ring

/-- Constant-`η` evaluation of `splitTower3FreeEnergy` for `δ > 1` and `2δ ∉ ℤ`. -/
theorem splitTower3FreeEnergy_const {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (T : ℝ) (c : ℕ → ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower3FreeEnergy T δ (fun n _ ↦ c n) =
      (T / 2) * (Real.log (1 + c k) + Real.log (1 + c (k - 1))) := by
  obtain ⟨hc1, hc2, hi1, hi2⟩ := split_sech_integrals hδ hnot
  dsimp only; rw [splitTower3FreeEnergy_def]; dsimp only
  rw [integral_add ((integrable_shiftedSechKernel hc2).mul_const _)
      ((integrable_shiftedSechKernel hc1).mul_const _),
    integral_mul_const, integral_mul_const, hi2, hi1]; ring

/-- High-temperature free energy and entropy of $\mathcal{T}_1$ for `δ > 1`, `2δ ∉ ℤ`. -/
theorem splitTower1FreeEnergy_at_infty {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (T : ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower1FreeEnergy T δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
        -T * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      impurityEntropy (fun t ↦ splitTower1FreeEnergy t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1)) T =
        Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  dsimp only; set k : ℕ := Int.toNat (Int.floor (2 * δ))
  have hf : ∀ t, splitTower1FreeEnergy t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      -t * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := fun t ↦ by
    have hc := splitTower1FreeEnergy_const hδ hnot t (fun n ↦ (n + 1 : ℝ) ^ 2 - 1)
    dsimp only at hc; rw [show Int.toNat (Int.floor (2 * δ)) = k from rfl] at hc
    rw [hc, log_one_add_succ_sq_sub_one, log_one_add_succ_sq_sub_one, Nat.cast_add, Nat.cast_one,
      add_assoc, one_add_one_eq_two, Real.log_div (by positivity) (by positivity)]; ring
  exact ⟨hf T, entropy_of_neg_mul _ hf T⟩

/-- Low-temperature free energy and entropy of $\mathcal{T}_1$ for `δ > 1`, `2δ ∉ ℤ`. -/
theorem splitTower1FreeEnergy_at_zero {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (T : ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower1FreeEnergy T δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        -T * Real.log (((k : ℝ) + 1) / (k : ℝ)) ∧
      impurityEntropy
          (fun t ↦ splitTower1FreeEnergy t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1))
          T =
        Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
  obtain ⟨hk2, _⟩ := split_bounds_of_gt_one hδ hnot
  dsimp only at hk2 ⊢; set k : ℕ := Int.toNat (Int.floor (2 * δ))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hf : ∀ t, splitTower1FreeEnergy t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      -t * Real.log (((k : ℝ) + 1) / (k : ℝ)) := fun t ↦ by
    have hc :=
      splitTower1FreeEnergy_const hδ hnot t (fun n ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1)
    dsimp only at hc; rw [show Int.toNat (Int.floor (2 * δ)) = k from rfl] at hc
    rw [hc, ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      log_one_add_sq_sub_one, log_one_add_sq_sub_one, Nat.cast_add, Nat.cast_one,
      Real.log_div (by positivity) hk_pos.ne']; ring
  exact ⟨hf T, entropy_of_neg_mul _ hf T⟩

/-- High-temperature free energy and entropy of $\mathcal{T}_2$ for `δ > 1`, `2δ ∉ ℤ`. -/
theorem splitTower2FreeEnergy_at_infty {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m T : ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower2FreeEnergy m T δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
        (if δ < 3 / 2 then ysrEnergy m δ else 0) - T * Real.log (((k : ℝ) - 1) / (k : ℝ)) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1)) T =
        Real.log (((k : ℝ) - 1) / (k : ℝ)) := by
  obtain ⟨hk2, _⟩ := split_bounds_of_gt_one hδ hnot
  dsimp only at hk2 ⊢; set k : ℕ := Int.toNat (Int.floor (2 * δ))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hf : ∀ t, splitTower2FreeEnergy m t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      (if δ < 3 / 2 then ysrEnergy m δ else 0) - t * Real.log (((k : ℝ) - 1) / (k : ℝ)) :=
    fun t ↦ by
      have hc := splitTower2FreeEnergy_const hδ hnot m t (fun n ↦ (n + 1 : ℝ) ^ 2 - 1)
      dsimp only at hc; rw [show Int.toNat (Int.floor (2 * δ)) = k from rfl] at hc
      rw [hc, log_one_add_succ_sq_sub_one, log_one_add_succ_sq_sub_one,
        nat_cast_sub_one (by omega), nat_cast_sub_two hk2,
        show (k : ℝ) - 1 + 1 = (k : ℝ) by ring, show (k : ℝ) - 2 + 1 = (k : ℝ) - 1 by ring,
        Real.log_div (by linarith) (by linarith)]; ring
  exact ⟨hf T, entropy_of_lin _ _ hf T⟩

/-- Low-temperature free energy and entropy of $\mathcal{T}_2$ in YSR II (`k = 2`): `F = E_δ`,
`S = 0`. -/
theorem splitTower2FreeEnergy_at_zero_ysrII {δ : ℝ} (hδ : IsYSRIIPhase δ) (m T : ℝ) :
    splitTower2FreeEnergy m T δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        ysrEnergy m δ ∧
      impurityEntropy
          (fun t ↦ splitTower2FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1))
          T = 0 := by
  obtain ⟨hk, hnot⟩ := toNat_floor_ysrII hδ; obtain ⟨hδ1, hδ32⟩ := (isYSRIIPhase_iff δ).mp hδ
  have hf : ∀ t, splitTower2FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      ysrEnergy m δ := fun t ↦ by
    rw [splitTower2FreeEnergy_const hδ1 hnot m t (fun n ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1),
      hk]; norm_num [hδ32]
  exact ⟨hf T, entropy_of_const _ hf T⟩

/-- Low-temperature free energy and entropy of $\mathcal{T}_2$ in the unscreened phase (`k ≥ 3`,
`2δ ∉ ℤ`). -/
theorem splitTower2FreeEnergy_at_zero_unscreened {δ : ℝ} (hδ : IsUnscreenedPhase δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m T : ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower2FreeEnergy m T δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        -T * Real.log (((k : ℝ) - 2) / ((k : ℝ) - 1)) ∧
      impurityEntropy
          (fun t ↦ splitTower2FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1))
          T =
        Real.log (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
  have hδ1 : 1 < δ := by linarith [(isUnscreenedPhase_iff δ).mp hδ]
  have hk3 : 3 ≤ Int.toNat (Int.floor (2 * δ)) := unscreened_floor_ge_three hδ
  have hnot_lt : ¬ δ < 3 / 2 := by linarith [(isUnscreenedPhase_iff δ).mp hδ]
  dsimp only at hk3 ⊢; set k : ℕ := Int.toNat (Int.floor (2 * δ))
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hf : ∀ t, splitTower2FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      -t * Real.log (((k : ℝ) - 2) / ((k : ℝ) - 1)) := fun t ↦ by
    have hc :=
      splitTower2FreeEnergy_const hδ1 hnot m t (fun n ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1)
    dsimp only at hc; rw [show Int.toNat (Int.floor (2 * δ)) = k from rfl] at hc
    rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt, zero_add,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      log_one_add_sq_sub_one, log_one_add_sq_sub_one, nat_cast_sub_one (by omega),
      nat_cast_sub_two (by omega), Real.log_div (by linarith) (by linarith)]; ring
  exact ⟨hf T, entropy_of_neg_mul _ hf T⟩

/-- High-temperature free energy and entropy of $\mathcal{T}_3$ for `δ > 1`, `2δ ∉ ℤ`. -/
theorem splitTower3FreeEnergy_at_infty {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (T : ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower3FreeEnergy T δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
        -T * Real.log (1 / ((k : ℝ) * ((k : ℝ) + 1))) ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1)) T =
        Real.log (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
  obtain ⟨hk2, _⟩ := split_bounds_of_gt_one hδ hnot
  dsimp only at hk2 ⊢; set k : ℕ := Int.toNat (Int.floor (2 * δ))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hf : ∀ t, splitTower3FreeEnergy t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      -t * Real.log (1 / ((k : ℝ) * ((k : ℝ) + 1))) := fun t ↦ by
    have hc := splitTower3FreeEnergy_const hδ hnot t (fun n ↦ (n + 1 : ℝ) ^ 2 - 1)
    dsimp only at hc; rw [show Int.toNat (Int.floor (2 * δ)) = k from rfl] at hc
    rw [hc, log_one_add_succ_sq_sub_one, log_one_add_succ_sq_sub_one, nat_cast_sub_one (by omega),
      show (k : ℝ) - 1 + 1 = (k : ℝ) by ring, one_div, Real.log_inv,
      Real.log_mul hk_pos.ne' (by positivity)]; ring
  exact ⟨hf T, entropy_of_neg_mul _ hf T⟩

/-- Low-temperature free energy and entropy of $\mathcal{T}_3$ for `δ > 1`, `2δ ∉ ℤ`. -/
theorem splitTower3FreeEnergy_at_zero {δ : ℝ} (hδ : 1 < δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (T : ℝ) :
    let k : ℕ := Int.toNat (Int.floor (2 * δ))
    splitTower3FreeEnergy T δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        -T * Real.log (1 / (((k : ℝ) - 1) * (k : ℝ))) ∧
      impurityEntropy
          (fun t ↦ splitTower3FreeEnergy t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1))
          T =
        Real.log (1 / (((k : ℝ) - 1) * (k : ℝ))) := by
  obtain ⟨hk2, _⟩ := split_bounds_of_gt_one hδ hnot
  dsimp only at hk2 ⊢; set k : ℕ := Int.toNat (Int.floor (2 * δ))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hf : ∀ t, splitTower3FreeEnergy t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      -t * Real.log (1 / (((k : ℝ) - 1) * (k : ℝ))) := fun t ↦ by
    have hc :=
      splitTower3FreeEnergy_const hδ hnot t (fun n ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1)
    dsimp only at hc; rw [show Int.toNat (Int.floor (2 * δ)) = k from rfl] at hc
    rw [hc, ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      log_one_add_sq_sub_one, log_one_add_sq_sub_one, nat_cast_sub_one (by omega),
      one_div, Real.log_inv, Real.log_mul (by linarith) (by linarith)]; ring
  exact ⟨hf T, entropy_of_neg_mul _ hf T⟩

/-- Explicit YSR II low-temperature tower free energies and entropies (`main.tex:322, 928--930`).
-/
theorem ysrII_towerEntropies_at_zero {δ : ℝ} (hδ : IsYSRIIPhase δ) (m T : ℝ) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    splitTower1FreeEnergy T δ η₀ = -T * Real.log (3 / 2) ∧
      splitTower2FreeEnergy m T δ η₀ = ysrEnergy m δ ∧
      splitTower3FreeEnergy T δ η₀ = -T * (-Real.log 2) ∧
      impurityEntropy (fun t ↦ splitTower1FreeEnergy t δ η₀) T = Real.log (3 / 2) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t δ η₀) T = 0 ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t δ η₀) T = -Real.log 2 := by
  obtain ⟨hk, hnot⟩ := toNat_floor_ysrII hδ; have hδ1 : 1 < δ := (isYSRIIPhase_iff δ).mp hδ |>.1
  have f1 : ∀ t, splitTower1FreeEnergy t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      -t * Real.log (3 / 2) := fun t ↦ by
    have h := (splitTower1FreeEnergy_at_zero hδ1 hnot t).1; rw [hk] at h; rw [h]; norm_num
  have f2 : ∀ t, splitTower2FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      ysrEnergy m δ := fun t ↦ (splitTower2FreeEnergy_at_zero_ysrII hδ m t).1
  have f3 : ∀ t, splitTower3FreeEnergy t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
      -t * (-Real.log 2) := fun t ↦ by
    have h := (splitTower3FreeEnergy_at_zero hδ1 hnot t).1; rw [hk] at h
    rw [h, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      show (1 : ℝ) / ((2 - 1) * 2) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  exact ⟨f1 T, f2 T, f3 T, entropy_of_neg_mul _ f1 T, entropy_of_const _ f2 T,
    entropy_of_neg_mul _ f3 T⟩

/-- Explicit YSR II high-temperature tower free energies and entropies (`main.tex:322, 935--937`).
-/
theorem ysrII_towerEntropies_at_infty {δ : ℝ} (hδ : IsYSRIIPhase δ) (m T : ℝ) :
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    splitTower1FreeEnergy T δ ηInf = -T * Real.log (4 / 3) ∧
      splitTower2FreeEnergy m T δ ηInf = ysrEnergy m δ - T * (-Real.log 2) ∧
      splitTower3FreeEnergy T δ ηInf = -T * (-Real.log 6) ∧
      impurityEntropy (fun t ↦ splitTower1FreeEnergy t δ ηInf) T = Real.log (4 / 3) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t δ ηInf) T = -Real.log 2 ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t δ ηInf) T = -Real.log 6 := by
  obtain ⟨hk, hnot⟩ := toNat_floor_ysrII hδ; obtain ⟨hδ1, hδ32⟩ := (isYSRIIPhase_iff δ).mp hδ
  have f1 : ∀ t, splitTower1FreeEnergy t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      -t * Real.log (4 / 3) := fun t ↦ by
    have h := (splitTower1FreeEnergy_at_infty hδ1 hnot t).1; rw [hk] at h; rw [h]; norm_num
  have f2 : ∀ t, splitTower2FreeEnergy m t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      ysrEnergy m δ - t * (-Real.log 2) := fun t ↦ by
    have h := (splitTower2FreeEnergy_at_infty hδ1 hnot m t).1; rw [hk] at h
    rw [h, ite_eq_left_iff.mpr fun hl ↦ absurd hδ32 hl,
      show (((2 : ℕ) : ℝ) - 1) / (2 : ℕ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have f3 : ∀ t, splitTower3FreeEnergy t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      -t * (-Real.log 6) := fun t ↦ by
    have h := (splitTower3FreeEnergy_at_infty hδ1 hnot t).1; rw [hk] at h
    rw [h, show (1 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) = (6 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
  exact ⟨f1 T, f2 T, f3 T, entropy_of_neg_mul _ f1 T, entropy_of_lin _ _ f2 T,
    entropy_of_neg_mul _ f3 T⟩

/-- Explicit YSR II asymptotic tower entropies at `δ = 1.3` (`main.tex:924--938`). -/
theorem ysrII_towerEntropies_at_delta_1p3 (m T : ℝ) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    impurityEntropy (fun t ↦ splitTower1FreeEnergy t (1.3 : ℝ) η₀) T = Real.log (3 / 2) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t (1.3 : ℝ) η₀) T = 0 ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t (1.3 : ℝ) η₀) T = -Real.log 2 ∧
      impurityEntropy (fun t ↦ splitTower1FreeEnergy t (1.3 : ℝ) ηInf) T = Real.log (4 / 3) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t (1.3 : ℝ) ηInf) T = -Real.log 2 ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t (1.3 : ℝ) ηInf) T = -Real.log 6 := by
  have hδ : IsYSRIIPhase (1.3 : ℝ) := by rw [isYSRIIPhase_iff]; norm_num
  rcases ysrII_towerEntropies_at_zero hδ m T with ⟨_, _, _, z1, z2, z3⟩
  rcases ysrII_towerEntropies_at_infty hδ m T with ⟨_, _, _, i1, i2, i3⟩
  exact ⟨z1, z2, z3, i1, i2, i3⟩

private lemma k3_bounds_of_Ioo {δ : ℝ} (h1 : 3 / 2 < δ) (h2 : δ < 2) :
    Int.toNat (Int.floor (2 * δ)) = 3 ∧ ¬ ∃ n : ℤ, 2 * δ = (n : ℝ) := by
  have hfl : Int.floor (2 * δ) = 3 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
  refine ⟨by rw [hfl]; rfl, fun ⟨n, hn⟩ ↦ ?_⟩
  have : (3 : ℤ) < n := by exact_mod_cast (by linarith : (3 : ℝ) < n)
  have : n < (4 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 4)
  omega

/-- Explicit `k = 3` unscreened (`3 / 2 < δ < 2`) low- and high-temperature tower entropies
(`ln(4/3), ln(1/2), ln(1/6)` at `0` and `ln(5/4), ln(2/3), ln(1/12)` at `∞`, `main.tex:977--986`).
-/
theorem unscreened_k3_towerEntropies {δ : ℝ} (h1 : 3 / 2 < δ) (h2 : δ < 2) (m T : ℝ) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    impurityEntropy (fun t ↦ splitTower1FreeEnergy t δ η₀) T = Real.log (4 / 3) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t δ η₀) T = Real.log (1 / 2) ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t δ η₀) T = Real.log (1 / 6) ∧
      impurityEntropy (fun t ↦ splitTower1FreeEnergy t δ ηInf) T = Real.log (5 / 4) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t δ ηInf) T = Real.log (2 / 3) ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t δ ηInf) T = Real.log (1 / 12) := by
  obtain ⟨hk, hnot⟩ := k3_bounds_of_Ioo h1 h2; have hδ1 : 1 < δ := by linarith
  have hδU : IsUnscreenedPhase δ := (isUnscreenedPhase_iff δ).mpr h1
  have z1 := (splitTower1FreeEnergy_at_zero hδ1 hnot T).2
  have z2 := (splitTower2FreeEnergy_at_zero_unscreened hδU hnot m T).2
  have z3 := (splitTower3FreeEnergy_at_zero hδ1 hnot T).2
  have i1 := (splitTower1FreeEnergy_at_infty hδ1 hnot T).2
  have i2 := (splitTower2FreeEnergy_at_infty hδ1 hnot m T).2
  have i3 := (splitTower3FreeEnergy_at_infty hδ1 hnot T).2
  rw [hk] at z1 z2 z3 i1 i2 i3; norm_num at z1 z2 z3 i1 i2 i3; exact ⟨z1, z2, z3, i1, i2, i3⟩

/-- Explicit unscreened asymptotic tower entropies at `δ = 1.85` (`main.tex:975--986`). -/
theorem unscreened_towerEntropies_at_delta_1p85 (m T : ℝ) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    impurityEntropy (fun t ↦ splitTower1FreeEnergy t (1.85 : ℝ) η₀) T = Real.log (4 / 3) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t (1.85 : ℝ) η₀) T = Real.log (1 / 2) ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t (1.85 : ℝ) η₀) T = Real.log (1 / 6) ∧
      impurityEntropy (fun t ↦ splitTower1FreeEnergy t (1.85 : ℝ) ηInf) T = Real.log (5 / 4) ∧
      impurityEntropy (fun t ↦ splitTower2FreeEnergy m t (1.85 : ℝ) ηInf) T = Real.log (2 / 3) ∧
      impurityEntropy (fun t ↦ splitTower3FreeEnergy t (1.85 : ℝ) ηInf) T = Real.log (1 / 12) :=
  unscreened_k3_towerEntropies (δ := (1.85 : ℝ)) (by norm_num) (by norm_num) m T

/-! ### 5. Fixed Odd-`N` Sector Evaluations and Energy Gaps (`main.tex:1054--1125`) -/

/-- Fixed odd-`N` YSR I tower-1 free energy and entropy at `T → 0` and `T → ∞`. -/
theorem fixedNYsrITower1_at_zero_and_infty {δ : ℝ} (hδ : IsYSRIPhase δ) (T : ℝ) :
    fixedNYsrITower1FreeEnergy T δ (fun _ ↦ 0) = 0 ∧
      impurityEntropy (fun t ↦ fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 0)) T = 0 ∧
      fixedNYsrITower1FreeEnergy T δ (fun _ ↦ 3) = T * Real.log 2 ∧
      impurityEntropy (fun t ↦ fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 3)) T = -Real.log 2 := by
  have h0 : ∀ t, fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 0) = 0 := fun t ↦ by
    rw [fixedNYsrITower1FreeEnergy_def, (ysrITower2_at_zero_and_infty hδ t).1]
  have hI : ∀ t, fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 3) = t * Real.log 2 := fun t ↦ by
    rw [fixedNYsrITower1FreeEnergy_def, (ysrITower2_at_zero_and_infty hδ t).2.2.1]
  exact ⟨h0 T, entropy_of_const 0 h0 T, hI T, entropy_of_mul (Real.log 2) hI T⟩

/-- Fixed odd-`N` YSR I tower-2 free energy and entropy at `T → 0` and `T → ∞`. -/
theorem fixedNYsrITower2_at_zero_and_infty {δ : ℝ} (hδ : IsYSRIPhase δ) (m T : ℝ) :
    fixedNYsrITower2FreeEnergy m T δ (fun _ ↦ 0) (fun _ ↦ 3) =
        (m + |ysrEnergy m δ|) - T * Real.log 2 ∧
      impurityEntropy (fun t ↦ fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3)) T =
        Real.log 2 ∧
      fixedNYsrITower2FreeEnergy m T δ (fun _ ↦ 3) (fun _ ↦ 8) =
        (m + |ysrEnergy m δ|) - T * Real.log (3 / 2) ∧
      impurityEntropy (fun t ↦ fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8)) T =
        Real.log (3 / 2) := by
  have h0 : ∀ t, fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3) =
      (m + |ysrEnergy m δ|) - t * Real.log 2 := fun t ↦ by
    rw [fixedNYsrITower2FreeEnergy_def, (ysrITower1_at_zero_and_infty hδ m t).1]; ring
  have hI : ∀ t, fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8) =
      (m + |ysrEnergy m δ|) - t * Real.log (3 / 2) := fun t ↦ by
    rw [fixedNYsrITower2FreeEnergy_def, (ysrITower1_at_zero_and_infty hδ m t).2.2.1]; ring
  exact ⟨h0 T, entropy_of_lin _ _ h0 T, hI T, entropy_of_lin _ _ hI T⟩

/-- Fixed odd-`N` YSR II tower-1, tower-2, and tower-3 free energies and entropies at `T → 0`. -/
theorem fixedNYsrIITowers_at_zero {δ : ℝ} (hδ : IsYSRIIPhase δ) (m T : ℝ) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    fixedNYsrIITower1FreeEnergy m T δ η₀ = m - T * Real.log (3 / 2) ∧
      fixedNYsrIITower2FreeEnergy m T δ η₀ = ysrEnergy m δ ∧
      fixedNYsrIITower3FreeEnergy m T δ η₀ = m - T * (-Real.log 2) ∧
      impurityEntropy (fun t ↦ fixedNYsrIITower1FreeEnergy m t δ η₀) T = Real.log (3 / 2) ∧
      impurityEntropy (fun t ↦ fixedNYsrIITower2FreeEnergy m t δ η₀) T = 0 ∧
      impurityEntropy (fun t ↦ fixedNYsrIITower3FreeEnergy m t δ η₀) T = -Real.log 2 := by
  have f1 : ∀ t,
      fixedNYsrIITower1FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        m - t * Real.log (3 / 2) := fun t ↦ by
    rw [fixedNYsrIITower1FreeEnergy_def, (ysrII_towerEntropies_at_zero hδ m t).1]; ring
  have f2 : ∀ t,
      fixedNYsrIITower2FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        ysrEnergy m δ := fun t ↦ by
    rw [fixedNYsrIITower2FreeEnergy_def, (ysrII_towerEntropies_at_zero hδ m t).2.1]
  have f3 : ∀ t,
      fixedNYsrIITower3FreeEnergy m t δ (fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1) =
        m - t * (-Real.log 2) := fun t ↦ by
    rw [fixedNYsrIITower3FreeEnergy_def, (ysrII_towerEntropies_at_zero hδ m t).2.2.1]; ring
  exact ⟨f1 T, f2 T, f3 T, entropy_of_lin _ _ f1 T, entropy_of_const _ f2 T,
    entropy_of_lin _ _ f3 T⟩

/-- Fixed odd-`N` YSR II tower-1, tower-2, and tower-3 free energies and entropies at `T → ∞`. -/
theorem fixedNYsrIITowers_at_infty {δ : ℝ} (hδ : IsYSRIIPhase δ) (m T : ℝ) :
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    fixedNYsrIITower1FreeEnergy m T δ ηInf = m - T * Real.log (4 / 3) ∧
      fixedNYsrIITower2FreeEnergy m T δ ηInf = ysrEnergy m δ - T * (-Real.log 2) ∧
      fixedNYsrIITower3FreeEnergy m T δ ηInf = m - T * (-Real.log 6) ∧
      impurityEntropy (fun t ↦ fixedNYsrIITower1FreeEnergy m t δ ηInf) T = Real.log (4 / 3) ∧
      impurityEntropy (fun t ↦ fixedNYsrIITower2FreeEnergy m t δ ηInf) T = -Real.log 2 ∧
      impurityEntropy (fun t ↦ fixedNYsrIITower3FreeEnergy m t δ ηInf) T = -Real.log 6 := by
  have f1 : ∀ t, fixedNYsrIITower1FreeEnergy m t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      m - t * Real.log (4 / 3) := fun t ↦ by
    rw [fixedNYsrIITower1FreeEnergy_def, (ysrII_towerEntropies_at_infty hδ m t).1]; ring
  have f2 : ∀ t, fixedNYsrIITower2FreeEnergy m t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      ysrEnergy m δ - t * (-Real.log 2) := fun t ↦ by
    rw [fixedNYsrIITower2FreeEnergy_def, (ysrII_towerEntropies_at_infty hδ m t).2.1]
  have f3 : ∀ t, fixedNYsrIITower3FreeEnergy m t δ (fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1) =
      m - t * (-Real.log 6) := fun t ↦ by
    rw [fixedNYsrIITower3FreeEnergy_def, (ysrII_towerEntropies_at_infty hδ m t).2.2.1]; ring
  exact ⟨f1 T, f2 T, f3 T, entropy_of_lin _ _ f1 T, entropy_of_lin _ _ f2 T,
    entropy_of_lin _ _ f3 T⟩

/-- Positivity of the fixed odd-`N` YSR I excitation gap `m + |E_δ| > 0` (`main.tex:1055`). -/
theorem fixedNYsrI_gap_pos {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    0 < m + |ysrEnergy m δ| := add_pos hm (abs_ysrEnergy_pos_ysrI hm hδ)

/-- Positivity of the fixed odd-`N` YSR II effective barrier `m - E_δ > 0` (`main.tex:1107`). -/
theorem fixedNYsrII_barrier_pos {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    0 < m - ysrEnergy m δ := sub_pos.mpr (ysrEnergy_lt_ysrII hm hδ)

/-! ### 6. Partition-Sum Degeneracy Identities and Total Impurity Entropy Limits -/

/-- YSR I high-temperature partition-sum degeneracy identity: `e^{ln(3/2)} + e^{-ln 2} = 2`. -/
theorem ysrI_exp_entropy_sum_infty :
    Real.exp (Real.log (3 / 2)) + Real.exp (-Real.log 2) = 2 := by
  rw [Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log zero_lt_two]; norm_num

/-- YSR II low-temperature partition-sum degeneracy identity: `e^{ln(3/2)} + e^{-ln 2} = 2`. -/
theorem ysrII_exp_entropy_sum_zero : Real.exp (Real.log (3 / 2)) + Real.exp (-Real.log 2) = 2 :=
  ysrI_exp_entropy_sum_infty

/-- YSR II high-temperature partition-sum degeneracy identity:
`e^{ln(4/3)} + e^{-ln 2} + e^{-ln 6} = 2`. -/
theorem ysrII_exp_entropy_sum_infty :
    Real.exp (Real.log (4 / 3)) + Real.exp (-Real.log 2) + Real.exp (-Real.log 6) = 2 := by
  rw [Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log zero_lt_two,
    Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- General unscreened (`k ≥ 3`) low-temperature algebraic partition-sum degeneracy identity:
$\frac{k+1}{k} + \frac{k-2}{k-1} + \frac{1}{(k-1)k} = 2$. -/
theorem unscreened_exp_entropy_sum_zero {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) + 1) / (k : ℝ) + ((k : ℝ) - 2) / ((k : ℝ) - 1) +
      1 / (((k : ℝ) - 1) * (k : ℝ)) = 2 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Exponential-logarithm form of `unscreened_exp_entropy_sum_zero`. -/
theorem unscreened_exp_log_entropy_sum_zero {k : ℕ} (hk : 3 ≤ k) :
    Real.exp (Real.log (((k : ℝ) + 1) / (k : ℝ))) +
      Real.exp (Real.log (((k : ℝ) - 2) / ((k : ℝ) - 1))) +
      Real.exp (Real.log (1 / (((k : ℝ) - 1) * (k : ℝ)))) = 2 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Real.exp_log (by positivity), Real.exp_log (div_pos (by linarith) (by linarith)),
    Real.exp_log (div_pos one_pos (mul_pos (by linarith) (by linarith)))]
  exact unscreened_exp_entropy_sum_zero hk

/-- General (`k ≥ 2`) high-temperature algebraic partition-sum degeneracy identity:
$\frac{k+2}{k+1} + \frac{k-1}{k} + \frac{1}{k(k+1)} = 2$. -/
theorem unscreened_exp_entropy_sum_infty {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + 2) / ((k : ℝ) + 1) + ((k : ℝ) - 1) / (k : ℝ) +
      1 / ((k : ℝ) * ((k : ℝ) + 1)) = 2 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) + 1 ≠ 0 by linarith]; ring

/-- Exponential-logarithm form of `unscreened_exp_entropy_sum_infty`. -/
theorem unscreened_exp_log_entropy_sum_infty {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) +
      Real.exp (Real.log (((k : ℝ) - 1) / (k : ℝ))) +
      Real.exp (Real.log (1 / ((k : ℝ) * ((k : ℝ) + 1)))) = 2 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Real.exp_log (by positivity), Real.exp_log (div_pos (by linarith) (by linarith)),
    Real.exp_log (div_pos one_pos (mul_pos (by linarith) (by linarith)))]
  exact unscreened_exp_entropy_sum_infty hk

/-- Full YSR I total impurity entropy limit as `T → 0⁺`: `S_imp(T) → 0`. -/
theorem ysrI_totalEntropy_tendsto_nhdsGT_zero {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![ysrITower1FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3),
        ysrITower2FreeEnergy t δ (fun _ ↦ 0)]) T) (𝓝[>] 0) (𝓝 0) := by
  rw [multiTower2_fun_eq (b₂ := fun t ↦ -t * 0)
    (fun t ↦ (ysrITower1_at_zero_and_infty hδ m t).1)
    (fun t ↦ by rw [(ysrITower2_at_zero_and_infty hδ t).1]; ring)]
  exact tendsto_ysrI_model_nhdsGT_zero (abs_ysrEnergy_pos_ysrI hm hδ)

/-- Full YSR I total impurity entropy limit as `T → +∞`: `S_imp(T) → ln 2`. -/
theorem ysrI_totalEntropy_tendsto_atTop {m δ : ℝ} (hδ : IsYSRIPhase δ) :
    Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![ysrITower1FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8),
        ysrITower2FreeEnergy t δ (fun _ ↦ 3)]) T) atTop (𝓝 (Real.log 2)) := by
  rw [multiTower2_fun_eq (b₂ := fun t ↦ -t * (-Real.log 2))
    (fun t ↦ (ysrITower1_at_zero_and_infty hδ m t).2.2.1)
    (fun t ↦ by rw [(ysrITower2_at_zero_and_infty hδ t).2.2.1]; ring)]
  exact tendsto_ysrI_model_atTop |ysrEnergy m δ|

/-- Full YSR II total impurity entropy limit as `T → 0⁺`: `S_imp(T) → ln 2`. -/
theorem ysrII_totalEntropy_tendsto_nhdsGT_zero {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    Tendsto (fun T : ℝ ↦
        let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
        impurityEntropy (fun t ↦ multiTowerFreeEnergy t
          ![splitTower1FreeEnergy t δ η₀, splitTower2FreeEnergy m t δ η₀,
            splitTower3FreeEnergy t δ η₀]) T) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  let E : ℝ := ysrEnergy m δ; change Tendsto (fun T ↦ impurityEntropy _ T) _ _
  rw [multiTower3_fun_eq (b₂ := fun t ↦ E - t * 0)
    (fun t ↦ (ysrII_towerEntropies_at_zero hδ m t).1)
    (fun t ↦ by rw [(ysrII_towerEntropies_at_zero hδ m t).2.1]; ring)
    (fun t ↦ (ysrII_towerEntropies_at_zero hδ m t).2.2.1)]
  refine (tendsto_twoTower_nhdsGT_zero (E := E) (a := 1) (b := 2)
    (ysrEnergy_pos_ysrII hm hδ) zero_lt_two).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have h0 : Real.exp (0 - E / T) = Real.exp (-E / T) := by rw [zero_sub, neg_div]
  rw [ysrII_impurityEntropy_eq m δ (Real.log (3 / 2)) 0 (-Real.log 2) hT.ne',
    show ysrEnergy m δ = E from rfl, h0, add_assoc, add_comm (Real.exp (-E / T)), ← add_assoc,
    ysrII_exp_entropy_sum_zero, one_mul, add_comm 2 (Real.exp (-E / T))]; ring

/-- Full YSR II total impurity entropy limit as `T → +∞`: `S_imp(T) → ln 2`. -/
theorem ysrII_totalEntropy_tendsto_atTop {m δ : ℝ} (hδ : IsYSRIIPhase δ) :
    Tendsto (fun T : ℝ ↦
        let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
        impurityEntropy (fun t ↦ multiTowerFreeEnergy t
          ![splitTower1FreeEnergy t δ ηInf, splitTower2FreeEnergy m t δ ηInf,
            splitTower3FreeEnergy t δ ηInf]) T) atTop (𝓝 (Real.log 2)) := by
  let E : ℝ := ysrEnergy m δ; change Tendsto (fun T ↦ impurityEntropy _ T) _ _
  rw [multiTower3_fun_eq (fun t ↦ (ysrII_towerEntropies_at_infty hδ m t).1)
    (fun t ↦ (ysrII_towerEntropies_at_infty hδ m t).2.1)
    (fun t ↦ (ysrII_towerEntropies_at_infty hδ m t).2.2.1)]
  have hlim := tendsto_twoTower_atTop (E := E) (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ))
    (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  have h2 : Real.exp (-Real.log 2 - E / T) = (1 / 2 : ℝ) * Real.exp (-E / T) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, neg_div]; norm_num
  have h13 : Real.exp (Real.log (4 / 3)) + ((1 / 2 : ℝ) * Real.exp (-E / T)) +
      Real.exp (-Real.log 6) = (1 / 2 : ℝ) * Real.exp (-E / T) + 3 / 2 := by
    rw [Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]; ring
  rw [ysrII_impurityEntropy_eq m δ (Real.log (4 / 3)) (-Real.log 2) (-Real.log 6) hT,
    show ysrEnergy m δ = E from rfl, h2, h13]; ring

/-- In the unscreened phase (`k ≥ 3`, `2δ ∉ ℤ`), the low-temperature constant-`η` total impurity
entropy equals `ln 2` identically for every `T ≠ 0`. -/
theorem unscreened_totalEntropy_at_zero_eq {δ : ℝ} (hδ : IsUnscreenedPhase δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m : ℝ) {T : ℝ} (hT : T ≠ 0) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![splitTower1FreeEnergy t δ η₀, splitTower2FreeEnergy m t δ η₀,
        splitTower3FreeEnergy t δ η₀]) T = Real.log 2 := by
  have hδ1 : 1 < δ := by linarith [(isUnscreenedPhase_iff δ).mp hδ]
  have hk3 : 3 ≤ Int.toNat (Int.floor (2 * δ)) := unscreened_floor_ge_three hδ
  let k : ℕ := Int.toNat (Int.floor (2 * δ))
  change impurityEntropy _ T = Real.log 2
  rw [multiTower3_fun_eq (fun t ↦ (splitTower1FreeEnergy_at_zero hδ1 hnot t).1)
    (fun t ↦ (splitTower2FreeEnergy_at_zero_unscreened hδ hnot m t).1)
    (fun t ↦ (splitTower3FreeEnergy_at_zero hδ1 hnot t).1),
    unscreened_impurityEntropy_eq _ _ _ hT, unscreened_exp_log_entropy_sum_zero hk3]

/-- Unscreened low-temperature total impurity entropy converges to `ln 2` as `T → 0⁺` and
`T → +∞`. -/
theorem unscreened_totalEntropy_at_zero_limits {δ : ℝ} (hδ : IsUnscreenedPhase δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m : ℝ) :
    let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
    Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
        ![splitTower1FreeEnergy t δ η₀, splitTower2FreeEnergy m t δ η₀,
          splitTower3FreeEnergy t δ η₀]) T) (𝓝[>] 0) (𝓝 (Real.log 2)) ∧
      Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
        ![splitTower1FreeEnergy t δ η₀, splitTower2FreeEnergy m t δ η₀,
          splitTower3FreeEnergy t δ η₀]) T) atTop (𝓝 (Real.log 2)) :=
  tendsto_nhdsGT_and_atTop_of_eq fun hT ↦ unscreened_totalEntropy_at_zero_eq hδ hnot m hT

/-- In the unscreened phase (`k ≥ 3`, `2δ ∉ ℤ`), the high-temperature constant-`η` total impurity
entropy equals `ln 2` identically for every `T ≠ 0`. -/
theorem unscreened_totalEntropy_at_infty_eq {δ : ℝ} (hδ : IsUnscreenedPhase δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m : ℝ) {T : ℝ} (hT : T ≠ 0) :
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![splitTower1FreeEnergy t δ ηInf, splitTower2FreeEnergy m t δ ηInf,
        splitTower3FreeEnergy t δ ηInf]) T = Real.log 2 := by
  have hδ1 : 1 < δ := by linarith [(isUnscreenedPhase_iff δ).mp hδ]
  have hk3 : 3 ≤ Int.toNat (Int.floor (2 * δ)) := unscreened_floor_ge_three hδ
  have hnot_lt : ¬ δ < 3 / 2 := by linarith [(isUnscreenedPhase_iff δ).mp hδ]
  let k : ℕ := Int.toNat (Int.floor (2 * δ))
  let S₂ : ℝ := Real.log (((k : ℝ) - 1) / (k : ℝ))
  change impurityEntropy _ T = Real.log 2
  rw [multiTower3_fun_eq (b₂ := fun t ↦ -t * S₂)
    (fun t ↦ (splitTower1FreeEnergy_at_infty hδ1 hnot t).1)
    (fun t ↦ by
      rw [(splitTower2FreeEnergy_at_infty hδ1 hnot m t).1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt, zero_sub]; ring)
    (fun t ↦ (splitTower3FreeEnergy_at_infty hδ1 hnot t).1),
    unscreened_impurityEntropy_eq _ S₂ _ hT, unscreened_exp_log_entropy_sum_infty (by omega)]

/-- Unscreened high-temperature total impurity entropy converges to `ln 2` as `T → 0⁺` and
`T → +∞`. -/
theorem unscreened_totalEntropy_at_infty_limits {δ : ℝ} (hδ : IsUnscreenedPhase δ)
    (hnot : ¬ ∃ n : ℤ, 2 * δ = (n : ℝ)) (m : ℝ) :
    let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
    Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
        ![splitTower1FreeEnergy t δ ηInf, splitTower2FreeEnergy m t δ ηInf,
          splitTower3FreeEnergy t δ ηInf]) T) (𝓝[>] 0) (𝓝 (Real.log 2)) ∧
      Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
        ![splitTower1FreeEnergy t δ ηInf, splitTower2FreeEnergy m t δ ηInf,
          splitTower3FreeEnergy t δ ηInf]) T) atTop (𝓝 (Real.log 2)) :=
  tendsto_nhdsGT_and_atTop_of_eq fun hT ↦ unscreened_totalEntropy_at_infty_eq hδ hnot m hT

/-- Fixed odd-`N` YSR I total impurity entropy limit as `T → 0⁺`: `S_imp(T) → 0`. -/
theorem fixedNYsrI_totalEntropy_tendsto_nhdsGT_zero {m δ : ℝ} (hm : 0 < m)
    (hδ : IsYSRIPhase δ) :
    Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 0),
        fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3)]) T) (𝓝[>] 0) (𝓝 0) := by
  have hF : (fun t ↦ multiTowerFreeEnergy t ![fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 0),
        fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 0) (fun _ ↦ 3)]) =
      fun t ↦ multiTowerFreeEnergy t ![(m + |ysrEnergy m δ|) - t * Real.log 2, -t * 0] := by
    ext t; rw [multiTower2_swap_eq, (fixedNYsrITower1_at_zero_and_infty hδ t).1,
      (fixedNYsrITower2_at_zero_and_infty hδ m t).1]; simp
  rw [hF]; exact tendsto_ysrI_model_nhdsGT_zero (fixedNYsrI_gap_pos hm hδ)

/-- Fixed odd-`N` YSR I total impurity entropy limit as `T → +∞`: `S_imp(T) → ln 2`. -/
theorem fixedNYsrI_totalEntropy_tendsto_atTop {m δ : ℝ} (hδ : IsYSRIPhase δ) :
    Tendsto (fun T : ℝ ↦ impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 3),
        fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8)]) T)
      atTop (𝓝 (Real.log 2)) := by
  have hF : (fun t ↦ multiTowerFreeEnergy t ![fixedNYsrITower1FreeEnergy t δ (fun _ ↦ 3),
        fixedNYsrITower2FreeEnergy m t δ (fun _ ↦ 3) (fun _ ↦ 8)]) =
      fun t ↦ multiTowerFreeEnergy t
        ![(m + |ysrEnergy m δ|) - t * Real.log (3 / 2), -t * (-Real.log 2)] := by
    ext t; rw [multiTower2_swap_eq, (fixedNYsrITower1_at_zero_and_infty hδ t).2.2.1,
      (fixedNYsrITower2_at_zero_and_infty hδ m t).2.2.1]; ring_nf
  rw [hF]; exact tendsto_ysrI_model_atTop (m + |ysrEnergy m δ|)

/-- Cancellation-free rewriting of the fixed odd-`N` YSR II low-temperature three-tower free
energy for `t ≠ 0`:
$F_{\mathrm{imp}}(t) = E_\delta - t \ln\bigl(1 + 2 e^{-(m - E_\delta)/t}\bigr)$. -/
theorem fixedNYsrII_multiTowerFreeEnergy_at_zero_eq (m δ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    multiTowerFreeEnergy t
        ![m - t * Real.log (3 / 2), ysrEnergy m δ, m - t * (-Real.log 2)] =
      ysrEnergy m δ - t * Real.log (1 + 2 * Real.exp (-(m - ysrEnergy m δ) / t)) := by
  have h1 : Real.exp (-(m - t * Real.log (3 / 2)) / t) = (3 / 2) * Real.exp (-m / t) := by
    rw [show -(m - t * Real.log (3 / 2)) / t = Real.log (3 / 2) + -m / t by
        field_simp [ht]; ring, Real.exp_add, Real.exp_log (by norm_num)]
  have h3 : Real.exp (-(m - t * (-Real.log 2)) / t) = (1 / 2) * Real.exp (-m / t) := by
    rw [show -(m - t * (-Real.log 2)) / t = -Real.log 2 + -m / t by
        field_simp [ht]; ring, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have h2 : Real.exp (-m / t) =
      Real.exp (-ysrEnergy m δ / t) * Real.exp (-(m - ysrEnergy m δ) / t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum : (∑ i : Fin 3, Real.exp
      (-(![m - t * Real.log (3 / 2), ysrEnergy m δ, m - t * (-Real.log 2)] i) / t)) =
      Real.exp (-ysrEnergy m δ / t) * (1 + 2 * Real.exp (-(m - ysrEnergy m δ) / t)) := by
    rw [Fin.sum_univ_three]
    change Real.exp (-(m - t * Real.log (3 / 2)) / t) + Real.exp (-ysrEnergy m δ / t) +
      Real.exp (-(m - t * (-Real.log 2)) / t) = _
    rw [h1, h3, h2]; ring
  rw [multiTowerFreeEnergy_def, hsum, Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp]; field_simp [ht]; ring

/-- Cancellation-free closed form of the fixed odd-`N` YSR II low-temperature impurity entropy on
`T > 0`, expressing `S_imp(T)` without `∞ - ∞` mixing/activation divergence. -/
theorem fixedNYsrII_totalEntropy_at_zero_eq {m δ T : ℝ} (hT : 0 < T) :
    impurityEntropy (fun t ↦ multiTowerFreeEnergy t
      ![m - t * Real.log (3 / 2), ysrEnergy m δ, m - t * (-Real.log 2)]) T =
      impurityEntropy
        (fun t ↦ multiTowerFreeEnergy t ![(m - ysrEnergy m δ) - t * Real.log 2, -t * 0]) T := by
  let Δ : ℝ := m - ysrEnergy m δ
  have heq : (fun t : ℝ ↦ multiTowerFreeEnergy t
      ![m - t * Real.log (3 / 2), ysrEnergy m δ, m - t * (-Real.log 2)]) =ᶠ[𝓝 T]
      fun t : ℝ ↦ ysrEnergy m δ + multiTowerFreeEnergy t ![Δ - t * Real.log 2, -t * 0] := by
    filter_upwards [Ioi_mem_nhds hT] with t (ht : 0 < t)
    have hZ : Real.exp (-(Δ - t * Real.log 2) / t) + Real.exp (-(-t * 0) / t) =
        1 + 2 * Real.exp (-Δ / t) := by
      rw [show -(Δ - t * Real.log 2) / t = Real.log 2 + -Δ / t by field_simp [ht.ne']; ring,
        Real.exp_add, Real.exp_log zero_lt_two, show -(-t * 0) / t = 0 by ring, Real.exp_zero]
      ring
    rw [fixedNYsrII_multiTowerFreeEnergy_at_zero_eq m δ ht.ne', multiTowerFreeEnergy_def,
      Fin.sum_univ_two]
    change ysrEnergy m δ - t * Real.log (1 + 2 * Real.exp (-Δ / t)) =
      ysrEnergy m δ + -t * Real.log (Real.exp (-(Δ - t * Real.log 2) / t) +
        Real.exp (-(-t * 0) / t))
    rw [hZ]; ring
  rw [impurityEntropy_def, heq.deriv_eq, deriv_const_add, ← impurityEntropy_def]

/-- Full fixed odd-`N` YSR II total impurity entropy limit as `T → 0⁺`: `S_imp(T) → 0`. -/
theorem fixedNYsrII_totalEntropy_tendsto_nhdsGT_zero {m δ : ℝ} (hm : 0 < m)
    (hδ : IsYSRIIPhase δ) :
    Tendsto (fun T : ℝ ↦
        let η₀ : ℕ → ℝ → ℝ := fun n _ ↦ if n = 0 then 0 else (n : ℝ) ^ 2 - 1
        impurityEntropy (fun t ↦ multiTowerFreeEnergy t
          ![fixedNYsrIITower1FreeEnergy m t δ η₀, fixedNYsrIITower2FreeEnergy m t δ η₀,
            fixedNYsrIITower3FreeEnergy m t δ η₀]) T) (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun T ↦ impurityEntropy _ T) _ _
  rw [multiTower3_fun_eq (fun t ↦ (fixedNYsrIITowers_at_zero hδ m t).1)
    (fun t ↦ (fixedNYsrIITowers_at_zero hδ m t).2.1)
    (fun t ↦ (fixedNYsrIITowers_at_zero hδ m t).2.2.1)]
  refine (tendsto_ysrI_model_nhdsGT_zero (fixedNYsrII_barrier_pos hm hδ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  exact (fixedNYsrII_totalEntropy_at_zero_eq hT).symm

/-- Full fixed odd-`N` YSR II total impurity entropy limit as `T → +∞`: `S_imp(T) → ln 2`. -/
theorem fixedNYsrII_totalEntropy_tendsto_atTop {m δ : ℝ} (hδ : IsYSRIIPhase δ) :
    Tendsto (fun T : ℝ ↦
        let ηInf : ℕ → ℝ → ℝ := fun n _ ↦ (n + 1 : ℝ) ^ 2 - 1
        impurityEntropy (fun t ↦ multiTowerFreeEnergy t
          ![fixedNYsrIITower1FreeEnergy m t δ ηInf, fixedNYsrIITower2FreeEnergy m t δ ηInf,
            fixedNYsrIITower3FreeEnergy m t δ ηInf]) T) atTop (𝓝 (Real.log 2)) := by
  let Δ : ℝ := ysrEnergy m δ - m; change Tendsto (fun T ↦ impurityEntropy _ T) _ _
  rw [multiTower3_fun_eq (fun t ↦ (fixedNYsrIITowers_at_infty hδ m t).1)
    (fun t ↦ (fixedNYsrIITowers_at_infty hδ m t).2.1)
    (fun t ↦ (fixedNYsrIITowers_at_infty hδ m t).2.2.1)]
  have hmix := fixedNYsrII_mixing_tendsto_atTop Δ (Real.log (4 / 3)) (-Real.log 2) (-Real.log 6)
  rw [ysrII_exp_entropy_sum_infty] at hmix
  have hact :=
    fixedNYsrII_activation_tendsto_atTop Δ (Real.log (4 / 3)) (-Real.log 2) (-Real.log 6)
  refine (by simpa using hmix.add hact : Tendsto (fun T : ℝ ↦
      Real.log (Real.exp (Real.log (4 / 3)) + Real.exp (-Real.log 2 - Δ / T) +
          Real.exp (-Real.log 6)) +
        (Δ / T) * Real.exp (-Real.log 2 - Δ / T) /
          (Real.exp (Real.log (4 / 3)) + Real.exp (-Real.log 2 - Δ / T) +
            Real.exp (-Real.log 6))) atTop (𝓝 (Real.log 2))).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  exact
    (fixedNYsrII_impurityEntropy_eq m δ (Real.log (4 / 3)) (-Real.log 2) (-Real.log 6) hT).symm

/-! ### 7. Large-`δ` (`k → ∞`) Asymptotic Fading Limits (`main.tex:359`) -/

/-- As `k → ∞`, the low-temperature $\mathcal{T}_1$ entropy `ln((k + 1) / k)` vanishes. -/
theorem tendsto_unscreened_entropy1_zero_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + 1) / (k : ℝ))) atTop (𝓝 0) := by
  simpa using tendsto_log_add_div_add_atTop 1 0

/-- As `k → ∞`, the low-temperature $\mathcal{T}_2$ entropy `ln((k - 2) / (k - 1))` vanishes. -/
theorem tendsto_unscreened_entropy2_zero_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) - 2) / ((k : ℝ) - 1))) atTop (𝓝 0) := by
  simpa [sub_eq_add_neg] using tendsto_log_add_div_add_atTop (-2) (-1)

/-- As `k → ∞`, the low-temperature $\mathcal{T}_3$ exponential weight `1 / ((k - 1) * k)`
vanishes. -/
theorem tendsto_unscreened_weight3_zero_atTop :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) - 1) * (k : ℝ))) atTop (𝓝 0) := by
  simpa [sub_eq_add_neg] using tendsto_one_div_add_mul_add_atTop (-1) 0

/-- As `k → ∞`, the high-temperature $\mathcal{T}_1$ entropy `ln((k + 2) / (k + 1))` vanishes. -/
theorem tendsto_unscreened_entropy1_infty_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) atTop (𝓝 0) :=
  tendsto_log_add_div_add_atTop 2 1

/-- As `k → ∞`, the high-temperature $\mathcal{T}_2$ entropy `ln((k - 1) / k)` vanishes. -/
theorem tendsto_unscreened_entropy2_infty_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) - 1) / (k : ℝ))) atTop (𝓝 0) := by
  simpa [sub_eq_add_neg] using tendsto_log_add_div_add_atTop (-1) 0

/-- As `k → ∞`, the high-temperature $\mathcal{T}_3$ exponential weight `1 / (k * (k + 1))`
vanishes. -/
theorem tendsto_unscreened_weight3_infty_atTop :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) atTop (𝓝 0) := by
  simpa using tendsto_one_div_add_mul_add_atTop 0 1

/-- The string-count index `Int.toNat (Int.floor (2 * δ))` diverges as `δ → ∞`. -/
theorem tendsto_floor_two_mul_atTop :
    Tendsto (fun δ : ℝ ↦ Int.toNat (Int.floor (2 * δ))) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun N ↦ ⟨(N : ℝ) / 2, fun δ hδ ↦ ?_⟩
  have hfl : (N : ℤ) ≤ Int.floor (2 * δ) := by rw [Int.le_floor]; push_cast; linarith
  omega

/-- As `δ → ∞`, all unscreened low- and high-temperature $\mathcal{T}_{1,2}$ entropies vanish and
the $\mathcal{T}_3$ exponential weights tend to `0` (`main.tex:359`). -/
theorem tendsto_unscreened_fading_delta_atTop :
    Tendsto (fun δ : ℝ ↦ let k : ℕ := Int.toNat (Int.floor (2 * δ))
        Real.log (((k : ℝ) + 1) / (k : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun δ : ℝ ↦ let k : ℕ := Int.toNat (Int.floor (2 * δ))
        Real.log (((k : ℝ) - 2) / ((k : ℝ) - 1))) atTop (𝓝 0) ∧
      Tendsto (fun δ : ℝ ↦ let k : ℕ := Int.toNat (Int.floor (2 * δ))
        (1 : ℝ) / (((k : ℝ) - 1) * (k : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun δ : ℝ ↦ let k : ℕ := Int.toNat (Int.floor (2 * δ))
        Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) atTop (𝓝 0) ∧
      Tendsto (fun δ : ℝ ↦ let k : ℕ := Int.toNat (Int.floor (2 * δ))
        Real.log (((k : ℝ) - 1) / (k : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun δ : ℝ ↦ let k : ℕ := Int.toNat (Int.floor (2 * δ))
        (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) atTop (𝓝 0) :=
  ⟨tendsto_unscreened_entropy1_zero_atTop.comp tendsto_floor_two_mul_atTop,
    tendsto_unscreened_entropy2_zero_atTop.comp tendsto_floor_two_mul_atTop,
    tendsto_unscreened_weight3_zero_atTop.comp tendsto_floor_two_mul_atTop,
    tendsto_unscreened_entropy1_infty_atTop.comp tendsto_floor_two_mul_atTop,
    tendsto_unscreened_entropy2_infty_atTop.comp tendsto_floor_two_mul_atTop,
    tendsto_unscreened_weight3_infty_atTop.comp tendsto_floor_two_mul_atTop⟩

end Papers.arxiv_2508_19330

end

end
