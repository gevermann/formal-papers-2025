module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Papers.arxiv_2510_03072.QuadRelaxation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Implicit Asymptotic Factor `u(σ)` and Analytic Step-Size Schedule `α'`

Generalized harmonic numbers `genHarmonic`, implicit asymptotic factor `u(σ)` solving
`u(σ)^2 - 1 - 2 log u(σ) = σ^2` (Lambert `W_{-1}`, derivatives, convexity, bounds, asymptotics,
and an erratum witness), and the analytic schedule `α'_k`.

## Main declarations

- `genHarmonic`, `genHarmonic_one_eq_harmonic`, `log_one_add_div_le_genHarmonic`,
  `genHarmonic_le_log_one_add_div`.
- `existsUnique_uImplicit`, `uImplicit`, `uImplicit_spec`, `uImplicit_lambertW_neg_one_iff`.
- `hasDerivAt_uImplicit`, `hasDerivAt_deriv_uImplicit`, `deriv2_uImplicit_pos`,
  `deriv2_uImplicit_ne_paper_formula_counterexample`, `convexOn_uImplicit_Ici`,
  `convexOn_uImplicit_univ`, `uImplicit_sq_sub_one_bounds`, `uImplicit_isBigO_atTop`,
  `uImplicit_isBigO_zero_right`, `uImplicit_le_one_add`.
- `xiFactor`, `xiFactor_bounds`, `alphaAnalytic`, `uLBound_le_uImplicit`,
  `suboptimality_le_uImplicit`, `suboptimality_le_linear_gamma`, `suboptimality_le_eps_of_sq_le`.

## Source correspondence & errata

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`), Section 2.2
and Appendix. In the proof of `\label{lem:lambda}`,
differentiating `2 σ = u' (2 u - 2 / u)` writes `u'' = u / (u^2 - 1)^2 * (u^2 - 1 - σ^2)`, whereas
the true second derivative is `u'' = u * ((u^2 - 1)^2 - σ^2 * (u^2 + 1)) / (u^2 - 1)^3`
(witnessed at `σ = √(1 - log 2)` by `deriv2_uImplicit_ne_paper_formula_counterexample`).
-/

public section

open Set BigOperators Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2510_03072

/-! ### 1. Generalized (shifted) harmonic numbers `H_m(a)` -/

section GenHarmonic

/-- Generalized (shifted) harmonic number `H_m(a) = ∑_{k=0}^{m-1} 1 / (a + k)`. -/
noncomputable def genHarmonic (m : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (1 : ℝ) / (a + (k : ℝ))

/-- Definitional unfolding of `genHarmonic`. -/
theorem genHarmonic_def (m : ℕ) (a : ℝ) :
    genHarmonic m a = ∑ k ∈ Finset.range m, (1 : ℝ) / (a + (k : ℝ)) := by rfl

@[simp] theorem genHarmonic_zero (a : ℝ) : genHarmonic 0 a = 0 := by simp [genHarmonic_def]

@[simp]
theorem genHarmonic_succ (m : ℕ) (a : ℝ) :
    genHarmonic (m + 1) a = genHarmonic m a + 1 / (a + (m : ℝ)) := by
  simp [genHarmonic_def, Finset.sum_range_succ]

/-- At shift `a = 1`, `genHarmonic m 1` equals `(harmonic m : ℝ)`. -/
theorem genHarmonic_one_eq_harmonic (m : ℕ) : genHarmonic m 1 = (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [genHarmonic_succ, ih, harmonic_succ]; push_cast; ring

/-- Generalized harmonic numbers are nonnegative whenever `0 ≤ a`. -/
theorem genHarmonic_nonneg {m : ℕ} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ genHarmonic m a := by
  rw [genHarmonic_def]; exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- Generalized harmonic numbers are strictly positive whenever `1 ≤ m` and `0 < a`. -/
theorem genHarmonic_pos {m : ℕ} {a : ℝ} (hm : 1 ≤ m) (ha : 0 < a) : 0 < genHarmonic m a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [genHarmonic_succ]
  linarith [genHarmonic_nonneg (m := r) ha.le, show (0 : ℝ) < 1 / (a + (r : ℝ)) by positivity]

/-- Lower integral bound `log(1 + m / a) ≤ H_m(a)` for `0 < a`. -/
theorem log_one_add_div_le_genHarmonic {m : ℕ} {a : ℝ} (ha : 0 < a) :
    Real.log (1 + (m : ℝ) / a) ≤ genHarmonic m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [genHarmonic_succ]
    have h1 : 0 < a + (m : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < a + (m : ℝ) + 1) h1)
    have hquot : (a + (m : ℝ) + 1) / (a + (m : ℝ)) =
        (1 + ((m + 1 : ℕ) : ℝ) / a) / (1 + (m : ℝ) / a) := by
      push_cast; field_simp [ha.ne', h1.ne', show 1 + (m : ℝ) / a ≠ 0 by positivity]; ring
    rw [hquot, Real.log_div (by positivity) (by positivity)] at hlog
    have halg : (a + (m : ℝ) + 1) / (a + (m : ℝ)) - 1 = 1 / (a + (m : ℝ)) := by
      field_simp [h1.ne']; ring
    linarith

/-- Upper integral bound `H_m(a) ≤ log(1 + m / (a - 1))` for `1 < a`. -/
theorem genHarmonic_le_log_one_add_div {m : ℕ} {a : ℝ} (ha : 1 < a) :
    genHarmonic m a ≤ Real.log (1 + (m : ℝ) / (a - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [genHarmonic_succ]
    have ha1 : 0 < a - 1 := sub_pos.mpr ha
    have h1 : 0 < a + (m : ℝ) - 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
    have h2 : 0 < a + (m : ℝ) := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    have hquot : (a + (m : ℝ) - 1) / (a + (m : ℝ)) =
        (1 + (m : ℝ) / (a - 1)) / (1 + ((m + 1 : ℕ) : ℝ) / (a - 1)) := by
      push_cast
      field_simp [ha1.ne', h2.ne', show 1 + ((m : ℝ) + 1) / (a - 1) ≠ 0 by positivity]; ring
    rw [hquot, Real.log_div (by positivity) (by positivity)] at hlog
    have halg : (a + (m : ℝ) - 1) / (a + (m : ℝ)) - 1 = -(1 / (a + (m : ℝ))) := by
      field_simp [h2.ne']; ring
    linarith

end GenHarmonic

/-! ### 2. Implicit asymptotic factor `u(σ)` -/

section ImplicitDef

private noncomputable def phiImplicit (u : ℝ) : ℝ := u ^ 2 - 1 - 2 * Real.log u

private lemma phiImplicit_one : phiImplicit 1 = 0 := by simp [phiImplicit]

private lemma phiImplicit_strictMonoOn : StrictMonoOn phiImplicit (Set.Ici 1) := by
  intro u hu v hv huv
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hdiv_ne : v / u ≠ 1 := fun h ↦ by
    have : v = u := by rw [← div_mul_cancel₀ v hu_pos.ne', h, one_mul]
    linarith
  have hlog : Real.log v - Real.log u < v - u := by
    rw [← Real.log_div hv_pos.ne' hu_pos.ne']
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hv_pos hu_pos) hdiv_ne
    have h2 : v / u - 1 ≤ v - u := by
      rw [div_sub_one hu_pos.ne']; exact div_le_self (sub_pos.mpr huv).le hu
    linarith
  have hsq : 2 * (v - u) < v ^ 2 - u ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ u from hu, sub_pos.mpr huv]
  dsimp [phiImplicit]; linarith

private lemma phiImplicit_continuousOn : ContinuousOn phiImplicit (Set.Ici 1) :=
  ((continuousOn_pow 2).sub continuousOn_const).sub (continuousOn_const.mul
    (Real.continuousOn_log.mono fun _ hu ↦ (lt_of_lt_of_le zero_lt_one hu).ne'))

private lemma phiImplicit_tendsto_atTop : Tendsto phiImplicit atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun u : ℝ ↦ (u - 1) ^ 2)
    ((eventually_ge_atTop 1).mono fun u hu ↦ ?_)
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hu)
  dsimp [phiImplicit]; nlinarith

/-- Existence and uniqueness of `u ≥ 1` solving `u^2 - 1 - 2 log u = σ^2`. -/
theorem existsUnique_uImplicit (σ : ℝ) :
    ∃! u : ℝ, 1 ≤ u ∧ u ^ 2 - 1 - 2 * Real.log u = σ ^ 2 := by
  have hiv := isPreconnected_Ici.intermediate_value_Ici (Set.mem_Ici.mpr (le_refl (1 : ℝ)))
    (le_principal_iff.mpr (eventually_ge_atTop 1))
    phiImplicit_continuousOn phiImplicit_tendsto_atTop
  rw [phiImplicit_one] at hiv
  obtain ⟨u, hu, heq⟩ := hiv (sq_nonneg σ)
  exact ⟨u, ⟨hu, heq⟩, fun v ⟨hv, hveq⟩ ↦
    phiImplicit_strictMonoOn.injOn hv hu (hveq.trans heq.symm)⟩

/-- Implicit asymptotic factor `u(σ) ≥ 1`, defined as the unique solution `u ≥ 1` to
`u^2 - 1 - 2 log u = σ^2`. -/
noncomputable def uImplicit (σ : ℝ) : ℝ := Classical.choose (existsUnique_uImplicit σ)

/-- Every value `uImplicit σ` satisfies `1 ≤ uImplicit σ`. -/
theorem one_le_uImplicit (σ : ℝ) : 1 ≤ uImplicit σ :=
  (Classical.choose_spec (existsUnique_uImplicit σ)).1.1

/-- Implicit defining identity `uImplicit σ ^ 2 - 1 - 2 * Real.log (uImplicit σ) = σ ^ 2`. -/
theorem uImplicit_spec (σ : ℝ) :
    uImplicit σ ^ 2 - 1 - 2 * Real.log (uImplicit σ) = σ ^ 2 :=
  (Classical.choose_spec (existsUnique_uImplicit σ)).1.2

/-- Uniqueness characterization of `uImplicit σ`. -/
theorem eq_uImplicit_of_spec {σ u : ℝ} (hu : 1 ≤ u)
    (h : u ^ 2 - 1 - 2 * Real.log u = σ ^ 2) : u = uImplicit σ :=
  (Classical.choose_spec (existsUnique_uImplicit σ)).2 u ⟨hu, h⟩

@[simp]
theorem uImplicit_zero : uImplicit 0 = 1 := (eq_uImplicit_of_spec le_rfl (by norm_num)).symm

/-- Even symmetry `uImplicit (-σ) = uImplicit σ`. -/
theorem uImplicit_neg (σ : ℝ) : uImplicit (-σ) = uImplicit σ :=
  eq_uImplicit_of_spec (σ := σ) (one_le_uImplicit (-σ)) (by rw [uImplicit_spec]; ring)

/-- For nonzero `σ ≠ 0`, `1 < uImplicit σ`. -/
theorem one_lt_uImplicit {σ : ℝ} (hσ : σ ≠ 0) : 1 < uImplicit σ := by
  refine lt_of_le_of_ne (one_le_uImplicit σ) fun h ↦ hσ ?_
  have hspec := uImplicit_spec σ; rw [← h] at hspec; norm_num at hspec
  exact sq_eq_zero_iff.mp hspec.symm

/-- `uImplicit` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_uImplicit : StrictMonoOn uImplicit (Set.Ici 0) := by
  intro a ha b hb hab
  have hlt : phiImplicit (uImplicit a) < phiImplicit (uImplicit b) := by
    rw [mem_Ici] at ha; dsimp [phiImplicit]; rw [uImplicit_spec, uImplicit_spec]; nlinarith
  by_contra hle
  linarith [phiImplicit_strictMonoOn.monotoneOn
    (one_le_uImplicit b) (one_le_uImplicit a) (le_of_not_gt hle)]

/-- `uImplicit` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_uImplicit : MonotoneOn uImplicit (Set.Ici 0) :=
  strictMonoOn_uImplicit.monotoneOn

/-- `uImplicit` is continuous on `[0, ∞)`. -/
theorem continuousOn_uImplicit_Ici : ContinuousOn uImplicit (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]; intro a ha ε hε
  set u₀ : ℝ := uImplicit a; set u₂ : ℝ := u₀ + ε / 2
  have hu₂ : 1 ≤ u₂ := by dsimp [u₂]; linarith [one_le_uImplicit a]
  have hphi₂ : a ^ 2 < phiImplicit u₂ := by
    rw [← uImplicit_spec a]
    exact phiImplicit_strictMonoOn (one_le_uImplicit a) hu₂ (by dsimp [u₂]; linarith)
  set b₂ : ℝ := Real.sqrt (phiImplicit u₂)
  have hb₂_sq : b₂ ^ 2 = phiImplicit u₂ := Real.sq_sqrt (by linarith [sq_nonneg a])
  have hab₂ : a < b₂ := by
    nlinarith [show (0 : ℝ) ≤ a from ha, Real.sqrt_nonneg (phiImplicit u₂), hb₂_sq]
  have hub₂ : uImplicit b₂ = u₂ := (eq_uImplicit_of_spec hu₂ hb₂_sq.symm).symm
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ a from ha) with ha0 | ha_pos
  · have ha_eq : a = 0 := ha0.symm; subst ha_eq
    refine ⟨b₂, hab₂, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have h2 : uImplicit x ≤ u₂ := hub₂ ▸ monotoneOn_uImplicit hx (Real.sqrt_nonneg _) (by linarith)
    have h0 : u₀ = 1 := by simp [u₀]
    dsimp [u₂] at h2; constructor <;> linarith [one_le_uImplicit x]
  · set u₁ : ℝ := max 1 (u₀ - ε / 2); have hu₁ : 1 ≤ u₁ := le_max_left _ _
    have hphi₁_nn : 0 ≤ phiImplicit u₁ :=
      phiImplicit_one ▸ phiImplicit_strictMonoOn.monotoneOn le_rfl hu₁ hu₁
    have hphi₁_lt : phiImplicit u₁ < a ^ 2 := by
      rw [← uImplicit_spec a]
      exact phiImplicit_strictMonoOn hu₁ (one_le_uImplicit a)
        (max_lt (one_lt_uImplicit ha_pos.ne') (by linarith))
    set b₁ : ℝ := Real.sqrt (phiImplicit u₁)
    have hb₁_sq : b₁ ^ 2 = phiImplicit u₁ := Real.sq_sqrt hphi₁_nn
    have hb₁a : b₁ < a := by nlinarith [Real.sqrt_nonneg (phiImplicit u₁)]
    have hub₁ : uImplicit b₁ = u₁ := (eq_uImplicit_of_spec hu₁ hb₁_sq.symm).symm
    refine ⟨min (b₂ - a) (a - b₁), lt_min (by linarith) (by linarith), fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hlo : u₁ ≤ uImplicit x := hub₁ ▸ monotoneOn_uImplicit (Real.sqrt_nonneg _) hx
      (by linarith [min_le_right (b₂ - a) (a - b₁)])
    have hhi : uImplicit x ≤ u₂ := hub₂ ▸ monotoneOn_uImplicit hx (Real.sqrt_nonneg _)
      (by linarith [min_le_left (b₂ - a) (a - b₁)])
    have hlo' : u₀ - ε / 2 ≤ u₁ := le_max_right _ _
    dsimp [u₂] at hhi; constructor <;> linarith

/-- `uImplicit` is continuous everywhere on `ℝ`. -/
theorem continuous_uImplicit : Continuous uImplicit := by
  have heq : uImplicit = fun σ : ℝ ↦ uImplicit |σ| := by
    ext σ; rcases le_total 0 σ with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, uImplicit_neg]
  rw [heq, ← continuousOn_univ]
  exact continuousOn_uImplicit_Ici.comp continuous_abs.continuousOn fun _ _ ↦ abs_nonneg _

/-- Lambert `W_{-1}` characterization: on `w ≤ -1`, `w * exp(w) = -exp(-1 - σ^2)` iff
`w = -uImplicit(σ)^2`. -/
theorem uImplicit_lambertW_neg_one_iff (σ : ℝ) {w : ℝ} (hw : w ≤ -1) :
    w * Real.exp w = -Real.exp (-1 - σ ^ 2) ↔ w = -(uImplicit σ ^ 2) := by
  constructor
  · intro h
    set v : ℝ := Real.sqrt (-w)
    have hv : 1 ≤ v := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hv_sq : v ^ 2 = -w := Real.sq_sqrt (by linarith)
    have heq : v ^ 2 * Real.exp (-(v ^ 2)) = Real.exp (-1 - σ ^ 2) := by
      rw [hv_sq, neg_neg]; linarith [h]
    have hlog := congrArg Real.log heq
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_pow] at hlog; push_cast at hlog
    rw [← eq_uImplicit_of_spec hv (by linarith), hv_sq]; ring
  · rintro rfl
    have hu : 0 < uImplicit σ := lt_of_lt_of_le zero_lt_one (one_le_uImplicit σ)
    have h2 : -1 - σ ^ 2 = -(uImplicit σ ^ 2) + Real.log (uImplicit σ ^ 2) := by
      rw [Real.log_pow]; push_cast; linarith [uImplicit_spec σ]
    rw [h2, Real.exp_add, Real.exp_log (by positivity)]; ring

end ImplicitDef

/-! ### 3. Derivatives, convexity, two-sided bounds, and asymptotics -/

section DerivativesAndBounds

/-- First derivative of `uImplicit` at `σ ≠ 0`: `u'(σ) = u(σ) * σ / (u(σ)^2 - 1)`. -/
theorem hasDerivAt_uImplicit {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt uImplicit (uImplicit σ * σ / (uImplicit σ ^ 2 - 1)) σ := by
  set u : ℝ := uImplicit σ
  have hu_pos : 0 < u := lt_trans zero_lt_one (one_lt_uImplicit hσ)
  have hden : u ^ 2 - 1 ≠ 0 := by nlinarith [one_lt_uImplicit hσ]
  have hphi1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * u) u :=
    ((hasDerivAt_pow 2 u).sub_const 1).congr_deriv (by simp)
  have hphi2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x) (2 / u) u := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu_pos.ne').const_mul 2
  have hphi : HasDerivAt phiImplicit (2 * u - 2 / u) u := hphi1.fun_sub hphi2
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * σ) σ := by simpa using hasDerivAt_pow 2 σ
  have hf' : 2 * u - 2 / u ≠ 0 := by
    rw [show 2 * u - 2 / u = 2 * (u ^ 2 - 1) / u by field_simp [hu_pos.ne']]
    exact div_ne_zero (mul_ne_zero (by norm_num) hden) hu_pos.ne'
  have hderiv := HasDerivAt.of_comp_left continuous_uImplicit.continuousAt hphi hsq hf'
    (Eventually.of_forall fun x ↦ uImplicit_spec x)
  exact (show 2 * σ / (2 * u - 2 / u) = u * σ / (u ^ 2 - 1) by
    field_simp [hu_pos.ne', hden]) ▸ hderiv

/-- Explicit formula for `deriv uImplicit σ` at `σ ≠ 0`. -/
theorem deriv_uImplicit {σ : ℝ} (hσ : σ ≠ 0) :
    deriv uImplicit σ = uImplicit σ * σ / (uImplicit σ ^ 2 - 1) :=
  (hasDerivAt_uImplicit hσ).deriv

/-- Second derivative of `uImplicit` at `σ ≠ 0`:
`u''(σ) = u(σ) * ((u(σ)^2 - 1)^2 - σ^2 * (u(σ)^2 + 1)) / (u(σ)^2 - 1)^3`. -/
theorem hasDerivAt_deriv_uImplicit {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (deriv uImplicit)
      (uImplicit σ * ((uImplicit σ ^ 2 - 1) ^ 2 - σ ^ 2 * (uImplicit σ ^ 2 + 1)) /
        (uImplicit σ ^ 2 - 1) ^ 3) σ := by
  set u : ℝ := uImplicit σ
  have hden : u ^ 2 - 1 ≠ 0 := by nlinarith [one_lt_uImplicit hσ]
  have hu' : HasDerivAt uImplicit (u * σ / (u ^ 2 - 1)) σ := hasDerivAt_uImplicit hσ
  have hnum : HasDerivAt (fun x : ℝ ↦ uImplicit x * x) (u * σ / (u ^ 2 - 1) * σ + u) σ :=
    (hu'.mul (hasDerivAt_id' σ)).congr_deriv (by dsimp [u]; ring)
  have hden_d : HasDerivAt (fun x : ℝ ↦ uImplicit x ^ 2 - 1)
      (2 * u * (u * σ / (u ^ 2 - 1))) σ :=
    ((hu'.pow 2).sub_const 1).congr_deriv (by dsimp [u]; simp only [pow_one])
  refine ((hnum.div hden_d hden).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp [u]; field_simp [show uImplicit σ ^ 2 - 1 ≠ 0 from hden]; ring
  · filter_upwards [eventually_ne_nhds hσ] with x hx using deriv_uImplicit hx

/-- Strict positivity `0 < deriv (deriv uImplicit) σ` for all `σ ≠ 0`. -/
theorem deriv2_uImplicit_pos {σ : ℝ} (hσ : σ ≠ 0) : 0 < deriv (deriv uImplicit) σ := by
  rw [(hasDerivAt_deriv_uImplicit hσ).deriv]
  set u : ℝ := uImplicit σ; have hu : 1 < u := one_lt_uImplicit hσ
  set t : ℝ := u ^ 2; have ht : 1 < t := by nlinarith
  have hlog : 2 * (t - 1) < (t + 1) * Real.log t := by
    have h1 := Real.lt_log_one_add_of_pos (sub_pos.mpr ht)
    rw [show 1 + (t - 1) = t by ring, show t - 1 + 2 = t + 1 by ring] at h1
    linarith [(div_lt_iff₀ (by linarith : 0 < t + 1)).mp h1]
  have hspec : σ ^ 2 = t - 1 - Real.log t := by
    have hs := uImplicit_spec σ; rw [Real.log_pow]; push_cast; linarith
  exact div_pos (mul_pos (lt_trans zero_lt_one hu) (by rw [hspec]; nlinarith))
    (pow_pos (sub_pos.mpr ht) 3)

/-- Erratum witness for the intermediate second-derivative formula at `nonsmooth.tex:1384`: at
`σ = √(1 - log 2)`, `u(σ) = √2`, yet `u''(σ) ≠ u(σ) / (u(σ)^2 - 1)^2 * (u(σ)^2 - 1 - σ^2)`. -/
theorem deriv2_uImplicit_ne_paper_formula_counterexample :
    let σ : ℝ := Real.sqrt (1 - Real.log 2)
    uImplicit σ = Real.sqrt 2 ∧
      deriv (deriv uImplicit) σ ≠
        uImplicit σ / (uImplicit σ ^ 2 - 1) ^ 2 * (uImplicit σ ^ 2 - 1 - σ ^ 2) := by
  dsimp only
  have hlog2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  set σ : ℝ := Real.sqrt (1 - Real.log 2)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlog2)).ne'
  have hσ_sq : σ ^ 2 = 1 - Real.log 2 := Real.sq_sqrt (sub_pos.mpr hlog2).le
  have hu_eq : uImplicit σ = Real.sqrt 2 := by
    refine (eq_uImplicit_of_spec (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      ?_).symm
    rw [Real.sq_sqrt (by norm_num), Real.log_sqrt (by norm_num), hσ_sq]; ring
  refine ⟨hu_eq, ?_⟩
  rw [(hasDerivAt_deriv_uImplicit hσ_ne).deriv, hu_eq, Real.sq_sqrt (by norm_num), hσ_sq]
  intro heq
  have hmul := mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
    (show Real.sqrt 2 * (3 * Real.log 2 - 2) = Real.sqrt 2 * Real.log 2 by linear_combination heq)
  linarith

/-- `uImplicit` is convex on `[0, ∞)`. -/
theorem convexOn_uImplicit_Ici : ConvexOn ℝ (Set.Ici 0) uImplicit := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuousOn_uImplicit_Ici ?_ ?_ ?_ <;>
    rw [interior_Ici]
  · exact fun x hx ↦ (hasDerivAt_uImplicit (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · exact fun x hx ↦
      (hasDerivAt_deriv_uImplicit (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · exact fun x hx ↦ (deriv2_uImplicit_pos (ne_of_gt hx)).le

/-- `uImplicit` is convex on all of `ℝ`. -/
theorem convexOn_uImplicit_univ : ConvexOn ℝ Set.univ uImplicit := by
  have himg : abs '' Set.univ = Set.Ici (0 : ℝ) := by
    ext y; exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ abs_nonneg x,
      fun hy ↦ ⟨y, mem_univ y, abs_of_nonneg hy⟩⟩
  have habs : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have hcomp : ConvexOn ℝ Set.univ (uImplicit ∘ abs) :=
    ConvexOn.comp (himg ▸ convexOn_uImplicit_Ici) habs (himg ▸ monotoneOn_uImplicit)
  refine hcomp.congr fun σ _ ↦ ?_
  rcases le_total 0 σ with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, uImplicit_neg]

private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hdiff : ∀ t : ℝ, 0 < t → HasDerivAt g (1 / (1 + t) - (1 - t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      simpa using (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    exact h1.fun_sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuousOn_log.comp (by fun_prop) fun t ht ↦
        ne_of_gt (by linarith [show (0 : ℝ) ≤ t from ht])).sub (by fun_prop)
    · rw [interior_Ici]; exact fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro t ht
      have h1t : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
      rw [(hdiff t ht).deriv, show 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) by
        field_simp [h1t.ne']; ring]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at h0; simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_self] at h0; linarith

/-- Lower bound `√2 * σ ≤ u(σ)^2 - 1` for `0 ≤ σ`. -/
theorem sqrt_two_mul_le_uImplicit_sq_sub_one {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.sqrt 2 * σ ≤ uImplicit σ ^ 2 - 1 := by
  set x : ℝ := uImplicit σ ^ 2 - 1
  have hx : 0 ≤ x := by nlinarith [one_le_uImplicit σ]
  have hlog := sub_sq_div_two_le_log_one_add hx
  have h2log : Real.log (1 + x) = 2 * Real.log (uImplicit σ) := by
    rw [show 1 + x = uImplicit σ ^ 2 by dsimp [x]; ring, Real.log_pow]; push_cast; rfl
  have hx_sq : 2 * σ ^ 2 ≤ x ^ 2 := by
    have : σ ^ 2 = x - Real.log (1 + x) := by rw [h2log]; dsimp [x]; linarith [uImplicit_spec σ]
    linarith
  rw [← Real.sqrt_sq hσ, ← Real.sqrt_mul (by norm_num)]
  exact (Real.sqrt_le_sqrt hx_sq).trans_eq (Real.sqrt_sq hx)

/-- Lower bound `σ^2 + log(1 + σ^2) ≤ u(σ)^2 - 1` for all `σ : ℝ`. -/
theorem sq_add_log_le_uImplicit_sq_sub_one (σ : ℝ) :
    σ ^ 2 + Real.log (1 + σ ^ 2) ≤ uImplicit σ ^ 2 - 1 := by
  have hle : 1 + σ ^ 2 ≤ uImplicit σ ^ 2 := by
    linarith [uImplicit_spec σ, Real.log_nonneg (one_le_uImplicit σ)]
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith [uImplicit_spec σ]

/-- Upper bound `u(σ)^2 - 1 ≤ √2 * σ + σ^2` for `0 ≤ σ`. -/
theorem uImplicit_sq_sub_one_le {σ : ℝ} (hσ : 0 ≤ σ) :
    uImplicit σ ^ 2 - 1 ≤ Real.sqrt 2 * σ + σ ^ 2 := by
  set t : ℝ := Real.sqrt 2 * σ
  have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hσ) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hexp
  rw [show t ^ 2 / 2 = σ ^ 2 by dsimp [t]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring] at hexp
  set v : ℝ := Real.sqrt (1 + t + σ ^ 2)
  have hv_ge : 1 ≤ v := by
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg σ])
  have hv_sq : v ^ 2 = 1 + t + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hlog_v : 2 * Real.log v ≤ t := by
    have h := Real.log_le_log (by positivity) (hv_sq ▸ hexp : v ^ 2 ≤ Real.exp t)
    rwa [Real.log_pow, Nat.cast_ofNat, Real.log_exp] at h
  have hphi : phiImplicit (uImplicit σ) ≤ phiImplicit v := by
    dsimp [phiImplicit]; rw [uImplicit_spec σ, hv_sq]; linarith
  have huv : uImplicit σ ≤ v := by
    by_contra hlt
    linarith [phiImplicit_strictMonoOn hv_ge (one_le_uImplicit σ) (lt_of_not_ge hlt)]
  nlinarith [one_le_uImplicit σ, hv_sq]

/-- Combined two-sided bounds on `u(σ)^2 - 1` for `0 ≤ σ`. -/
theorem uImplicit_sq_sub_one_bounds {σ : ℝ} (hσ : 0 ≤ σ) :
    max (Real.sqrt 2 * σ) (σ ^ 2 + Real.log (1 + σ ^ 2)) ≤ uImplicit σ ^ 2 - 1 ∧
      uImplicit σ ^ 2 - 1 ≤ Real.sqrt 2 * σ + σ ^ 2 :=
  ⟨max_le (sqrt_two_mul_le_uImplicit_sq_sub_one hσ) (sq_add_log_le_uImplicit_sq_sub_one σ),
    uImplicit_sq_sub_one_le hσ⟩

/-- Large-noise asymptotic `u(σ) - σ = O(log σ / σ)` as `σ → ∞`. -/
theorem uImplicit_isBigO_atTop :
    (fun σ : ℝ ↦ uImplicit σ - σ) =O[atTop] (fun σ : ℝ ↦ Real.log σ / σ) := by
  refine Asymptotics.IsBigO.of_bound (5 / 2) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with σ hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le (Real.exp_pos 1) hσ
  have hlogσ : 1 ≤ Real.log σ := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hσ
  have hu : 1 ≤ uImplicit σ := one_le_uImplicit σ
  have hσ_lt_u : σ < uImplicit σ := by nlinarith [uImplicit_spec σ, Real.log_nonneg hu]
  have hden_pos : 0 < uImplicit σ + σ := by linarith
  have hsub_eq : uImplicit σ - σ = (1 + 2 * Real.log (uImplicit σ)) / (uImplicit σ + σ) := by
    rw [← show uImplicit σ ^ 2 - σ ^ 2 = 1 + 2 * Real.log (uImplicit σ) by
      linarith [uImplicit_spec σ]]
    field_simp [hden_pos.ne']; ring
  have hu_le : uImplicit σ ≤ 2 * σ := by
    have h1 : 1 ≤ σ := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hσ
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [uImplicit_sq_sub_one_le hσ_pos.le]
  have hlog2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have hlog_ub : 1 + 2 * Real.log (uImplicit σ) ≤ 5 * Real.log σ := by
    have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one hu) hu_le
    rw [Real.log_mul (by norm_num) hσ_pos.ne'] at h1; linarith
  have hbd : uImplicit σ - σ ≤ (5 / 2) * (Real.log σ / σ) := by
    rw [hsub_eq]
    exact (div_le_div₀ (by linarith) hlog_ub (by positivity)
      (by linarith : 2 * σ ≤ uImplicit σ + σ)).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ_lt_u.le),
    abs_of_nonneg (div_nonneg (by linarith) hσ_pos.le)]
  exact hbd

/-- Explicit quadratic error bound `|u(σ) - (1 + √(1/2) * σ)| ≤ σ^2 / 4` for `0 ≤ σ`. -/
theorem uImplicit_sub_linear_abs_le {σ : ℝ} (hσ : 0 ≤ σ) :
    |uImplicit σ - (1 + Real.sqrt (1 / 2) * σ)| ≤ σ ^ 2 / 4 := by
  set c : ℝ := Real.sqrt (1 / 2)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h2c : 2 * c = Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hc_nn]
  have hu_nn : 0 ≤ uImplicit σ := le_trans zero_le_one (one_le_uImplicit σ)
  have hub_lin : uImplicit σ ≤ 1 + c * σ + σ ^ 2 / 4 := by
    have hsq : uImplicit σ ^ 2 ≤ (1 + c * σ + σ ^ 2 / 4) ^ 2 := by
      rw [show (1 + c * σ + σ ^ 2 / 4) ^ 2 =
          1 + 2 * c * σ + (c ^ 2 + 1 / 2) * σ ^ 2 + (c / 2) * σ ^ 3 + σ ^ 4 / 16 by ring,
        hc_sq, h2c]
      linarith [uImplicit_sq_sub_one_le hσ, show 0 ≤ (c / 2) * σ ^ 3 + σ ^ 4 / 16 by positivity]
    nlinarith [show 0 ≤ 1 + c * σ + σ ^ 2 / 4 by positivity]
  have hlb_lin : 1 + c * σ - σ ^ 2 / 4 ≤ uImplicit σ := by
    by_cases hpos : 0 ≤ 1 + c * σ - σ ^ 2 / 4
    · have hσ_bd : σ < 8 * c := by
        by_contra hge; have hge' : 8 * c ≤ σ := le_of_not_gt hge
        nlinarith [show c * σ ≤ σ ^ 2 / 8 by nlinarith, show 64 * c ^ 2 ≤ σ ^ 2 by nlinarith]
      have hsq : (1 + c * σ - σ ^ 2 / 4) ^ 2 ≤ uImplicit σ ^ 2 := by
        rw [show (1 + c * σ - σ ^ 2 / 4) ^ 2 =
            1 + 2 * c * σ + (c ^ 2 - 1 / 2) * σ ^ 2 + (σ ^ 3 / 16) * (σ - 8 * c) by ring,
          hc_sq, h2c]
        linarith [sqrt_two_mul_le_uImplicit_sq_sub_one hσ, mul_nonpos_of_nonneg_of_nonpos
          (by positivity : 0 ≤ σ ^ 3 / 16) (by linarith : σ - 8 * c ≤ 0)]
      nlinarith
    · exact le_trans (le_of_not_ge hpos) hu_nn
  rw [abs_le]; constructor <;> linarith

/-- Small-noise asymptotic `u(σ) - (1 + √(1/2) * σ) = O(σ^2)` as `σ → 0⁺`. -/
theorem uImplicit_isBigO_zero_right :
    (fun σ : ℝ ↦ uImplicit σ - (1 + Real.sqrt (1 / 2) * σ)) =O[nhdsWithin 0 (Set.Ici 0)]
      (fun σ : ℝ ↦ σ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 4) ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg σ)]
  linarith [uImplicit_sub_linear_abs_le (show (0 : ℝ) ≤ σ from hσ)]

/-- Linear upper bound `u(σ) ≤ 1 + σ` for `0 ≤ σ` (`nonsmooth.tex:167`). -/
theorem uImplicit_le_one_add {σ : ℝ} (hσ : 0 ≤ σ) : uImplicit σ ≤ 1 + σ := by
  have h1 := uImplicit_sq_sub_one_le hσ
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  nlinarith [one_le_uImplicit σ]

end DerivativesAndBounds

/-! ### 4. Analytic step-size schedule `α'` and performance bound -/

section AnalyticSchedule

/-- Correction factor `ξ_N(σ)` appearing in the analytic step-size schedule `α'_k`. -/
noncomputable def xiFactor (N : ℕ) (σ : ℝ) : ℝ :=
  if σ = 0 then 1
  else Real.sqrt ((σ ^ 2 + 2 * Real.log (uImplicit σ)) /
    (σ ^ 2 + genHarmonic (N + 1) (1 + (N + 1 : ℝ) / (uImplicit σ ^ 2 - 1))))

/-- Definitional unfolding of `xiFactor`. -/
theorem xiFactor_def (N : ℕ) (σ : ℝ) :
    xiFactor N σ = if σ = 0 then 1
      else Real.sqrt ((σ ^ 2 + 2 * Real.log (uImplicit σ)) /
        (σ ^ 2 + genHarmonic (N + 1) (1 + (N + 1 : ℝ) / (uImplicit σ ^ 2 - 1)))) := by rfl

@[simp]
theorem xiFactor_zero (N : ℕ) : xiFactor N 0 = 1 := by
  rw [xiFactor_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Formula for `xiFactor N σ` when `σ ≠ 0`. -/
theorem xiFactor_of_ne_zero (N : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    xiFactor N σ = Real.sqrt ((σ ^ 2 + 2 * Real.log (uImplicit σ)) /
      (σ ^ 2 + genHarmonic (N + 1) (1 + (N + 1 : ℝ) / (uImplicit σ ^ 2 - 1)))) := by
  rw [xiFactor_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hσ

/-- Unconditional lower bound `1 ≤ xiFactor N σ` for all `N : ℕ` and `σ : ℝ`. -/
theorem one_le_xiFactor (N : ℕ) (σ : ℝ) : 1 ≤ xiFactor N σ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · set u : ℝ := uImplicit σ
    have hden_a : 0 < u ^ 2 - 1 := by nlinarith [one_lt_uImplicit hσ]
    set a : ℝ := 1 + (N + 1 : ℝ) / (u ^ 2 - 1)
    have ha_gt : 1 < a := by
      dsimp [a]; linarith [show 0 < (N + 1 : ℝ) / (u ^ 2 - 1) by positivity]
    have hharm_le := genHarmonic_le_log_one_add_div (m := N + 1) ha_gt
    rw [show a - 1 = (N + 1 : ℝ) / (u ^ 2 - 1) by dsimp [a]; ring,
      show 1 + ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℝ) / (u ^ 2 - 1)) = u ^ 2 by
        push_cast; field_simp [hden_a.ne']; ring, Real.log_pow] at hharm_le
    push_cast at hharm_le
    have hden_pos : 0 < σ ^ 2 + genHarmonic (N + 1) a := by
      linarith [sq_pos_iff.mpr hσ, genHarmonic_pos (Nat.succ_pos N) (lt_trans zero_lt_one ha_gt)]
    rw [xiFactor_of_ne_zero N hσ, Real.le_sqrt zero_le_one
        (div_nonneg (by linarith [uImplicit_spec σ]) hden_pos.le),
      one_pow, one_le_div hden_pos]
    linarith

/-- Sharp upper bound `xiFactor N σ ≤ √((N + 1) / N)` for `1 ≤ N` and `σ : ℝ`. -/
theorem xiFactor_le_sqrt {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) :
    xiFactor N σ ≤ Real.sqrt ((N + 1 : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [xiFactor_zero, Real.le_sqrt zero_le_one (by positivity), one_pow, one_le_div hN_pos]
    linarith
  · rw [xiFactor_of_ne_zero N hσ]; refine Real.sqrt_le_sqrt ?_
    set u : ℝ := uImplicit σ
    have hu_pos : 0 < u := lt_trans zero_lt_one (one_lt_uImplicit hσ)
    have hden_a : 0 < u ^ 2 - 1 := by nlinarith [one_lt_uImplicit hσ]
    set a : ℝ := 1 + (N + 1 : ℝ) / (u ^ 2 - 1)
    have hharm_ge := log_one_add_div_le_genHarmonic (m := N + 1) (by positivity : 0 < a)
    have hNu : 0 < (N : ℝ) + u ^ 2 := by positivity
    have harg_ge : u ^ 2 * (N + 1 : ℝ) / (N + u ^ 2) ≤ 1 + ((N + 1 : ℕ) : ℝ) / a := by
      rw [show a = (N + u ^ 2) / (u ^ 2 - 1) by dsimp [a]; field_simp [hden_a.ne']; ring,
        show 1 + ((N + 1 : ℕ) : ℝ) / ((N + u ^ 2) / (u ^ 2 - 1)) =
          (u ^ 2 * ((N : ℝ) + 2) - 1) / (N + u ^ 2) by
          push_cast; field_simp [hNu.ne', hden_a.ne']; ring,
        div_le_div_iff_of_pos_right hNu]
      nlinarith
    have hlog_ge : 2 * Real.log u - (u ^ 2 - 1) / (N + 1 : ℝ) ≤
        Real.log (1 + ((N + 1 : ℕ) : ℝ) / a) := by
      have h1 := Real.log_le_log (by positivity) harg_ge
      rw [Real.log_div (by positivity) hNu.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow] at h1
      have hlog_ub := Real.log_le_sub_one_of_pos
        (show 0 < 1 + (u ^ 2 - 1) / (N + 1 : ℝ) by positivity)
      rw [show 1 + (u ^ 2 - 1) / (N + 1 : ℝ) = (N + u ^ 2) / (N + 1 : ℝ) by
        field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]; ring,
        Real.log_div hNu.ne' (by positivity)] at hlog_ub
      have halg : (N + u ^ 2) / (N + 1 : ℝ) - 1 = (u ^ 2 - 1) / (N + 1 : ℝ) := by
        field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]; ring
      push_cast at h1 ⊢; linarith
    have hspec : σ ^ 2 + 2 * Real.log u = u ^ 2 - 1 := by linarith [uImplicit_spec σ]
    have hden_ge : (u ^ 2 - 1) * (N : ℝ) / (N + 1 : ℝ) ≤ σ ^ 2 + genHarmonic (N + 1) a := by
      rw [show (u ^ 2 - 1) * (N : ℝ) / (N + 1 : ℝ) = (u ^ 2 - 1) - (u ^ 2 - 1) / (N + 1 : ℝ) by
        field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]; ring]; linarith
    calc (σ ^ 2 + 2 * Real.log u) / (σ ^ 2 + genHarmonic (N + 1) a)
        = (u ^ 2 - 1) / (σ ^ 2 + genHarmonic (N + 1) a) := by rw [hspec]
      _ ≤ (u ^ 2 - 1) / ((u ^ 2 - 1) * (N : ℝ) / (N + 1 : ℝ)) :=
          div_le_div_of_nonneg_left hden_a.le (by positivity) hden_ge
      _ = (N + 1 : ℝ) / (N : ℝ) := by
          field_simp [hden_a.ne', hN_pos.ne', show (N + 1 : ℝ) ≠ 0 by positivity]

/-- Bounds `1 ≤ ξ_N(σ) ≤ 1 + 2 / N` for `1 ≤ N` and `σ : ℝ`. -/
theorem xiFactor_bounds {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) :
    1 ≤ xiFactor N σ ∧ xiFactor N σ ≤ 1 + 2 / (N : ℝ) := by
  refine ⟨one_le_xiFactor N σ, (xiFactor_le_sqrt hN σ).trans ?_⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.sqrt_le_left (by positivity)]
  have hdiff : (1 + 2 / (N : ℝ)) ^ 2 - (N + 1 : ℝ) / (N : ℝ) =
      3 / (N : ℝ) + 4 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']; ring
  linarith [show 0 ≤ 3 / (N : ℝ) + 4 / (N : ℝ) ^ 2 by positivity]

/-- Closed-form analytic conic combination profile `α'_k`. -/
noncomputable def alphaAnalytic (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) : ℝ :=
  (R / L) * ((N - k.val : ℝ) / Real.sqrt (N + 1) ^ 3) *
    (uImplicit σ / (uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)))) *
    xiFactor N σ

/-- Definitional unfolding of `alphaAnalytic`. -/
theorem alphaAnalytic_def (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) :
    alphaAnalytic R L N σ k =
      (R / L) * ((N - k.val : ℝ) / Real.sqrt (N + 1) ^ 3) *
        (uImplicit σ / (uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)))) *
        xiFactor N σ := by rfl

@[simp]
theorem alphaAnalytic_apply (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) :
    alphaAnalytic R L N σ k =
      (R / L) * ((N - k.val : ℝ) / Real.sqrt (N + 1) ^ 3) *
        (uImplicit σ / (uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)))) *
        xiFactor N σ := by rfl

/-- At `σ = 0`, `alphaAnalytic R L N 0` coincides with `alphaNoiseless R L N`. -/
theorem alphaAnalytic_zero_eq_alphaNoiseless (R L : ℝ) (N : ℕ) :
    alphaAnalytic R L N 0 = alphaNoiseless R L N := by
  ext k; rw [alphaAnalytic_apply, alphaNoiseless_apply, uImplicit_zero, xiFactor_zero]
  norm_num; ring

private lemma exists_quadRecSubsol_analytic (R L : ℝ) (N : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ y : Fin (N + 1) → ℝ, IsQuadRecSubsol y ∧
      quadRecFactor y σ = uImplicit σ / xiFactor N σ ∧
      quadRecAlpha R L y σ = alphaAnalytic R L N σ := by
  set u : ℝ := uImplicit σ
  have hu_pos : 0 < u := lt_trans zero_lt_one (one_lt_uImplicit hσ)
  have hden_a : 0 < u ^ 2 - 1 := by nlinarith [one_lt_uImplicit hσ]
  have hM : 0 < (N + 1 : ℝ) := by positivity
  set y₀ : ℝ := (u ^ 2 - 1) / ((N + 1 : ℝ) * u ^ 2)
  have hy0_pos : 0 < y₀ := by positivity
  let y : Fin (N + 1) → ℝ := fun k ↦ y₀ / (1 - (k.val : ℝ) * y₀)
  have hden_pos : ∀ k : Fin (N + 1), 0 < 1 - (k.val : ℝ) * y₀ := fun k ↦ by
    have hk : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    rw [show (k.val : ℝ) * y₀ = (k.val : ℝ) / (N + 1 : ℝ) * ((u ^ 2 - 1) / u ^ 2) by
      dsimp [y₀]; field_simp [hM.ne', hu_pos.ne']]
    have h2 : (k.val : ℝ) / (N + 1 : ℝ) < 1 := (div_lt_one hM).mpr (by linarith)
    have h3 : (u ^ 2 - 1) / u ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [div_nonneg (show 0 ≤ (k.val : ℝ) by positivity) hM.le]
  have hy_sub : IsQuadRecSubsol y := by
    refine ⟨by dsimp [y]; simp [hy0_pos], fun k ↦ ?_⟩
    dsimp [y]; set d : ℝ := 1 - (k.val : ℝ) * y₀
    have hd : 0 < d := hden_pos k.castSucc
    have hd1 : 0 < d - y₀ := by
      have h := hden_pos k.succ
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h; linarith
    have hdiff : y₀ / (d - y₀) - (y₀ / d + (y₀ / d) ^ 2) = y₀ ^ 3 / (d ^ 2 * (d - y₀)) := by
      field_simp [hd.ne', hd1.ne']; ring
    change y₀ / d + (y₀ / d) ^ 2 ≤ y₀ / (1 - ((k.succ : Fin (N + 1)).val : ℝ) * y₀)
    rw [show ((k.succ : Fin (N + 1)).val : ℝ) = (k.val : ℝ) + 1 by simp [Fin.val_succ],
      show 1 - ((k.val : ℝ) + 1) * y₀ = d - y₀ by dsimp [d]; ring]
    linarith [show 0 ≤ y₀ ^ 3 / (d ^ 2 * (d - y₀)) by positivity]
  have hy_term : ∀ k : Fin (N + 1),
      y k = 1 / (1 + (N + 1 : ℝ) / (u ^ 2 - 1) + ((N - k.val : ℕ) : ℝ)) := fun k ↦ by
    have hk_le : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
    have hden1 : 1 - (k.val : ℝ) * y₀ =
        ((N + 1 : ℝ) * u ^ 2 - (k.val : ℝ) * (u ^ 2 - 1)) / ((N + 1 : ℝ) * u ^ 2) := by
      dsimp [y₀]; field_simp [hM.ne', hu_pos.ne']
    have hnz : (N + 1 : ℝ) * u ^ 2 - (k.val : ℝ) * (u ^ 2 - 1) ≠ 0 := by
      have h := hden_pos k; rw [hden1] at h
      exact (div_pos_iff.mp h).elim (fun hp ↦ hp.1.ne') (fun hn ↦ hn.1.ne)
    dsimp [y]; rw [hden1]; dsimp [y₀]
    rw [div_div_div_cancel_right₀ (mul_ne_zero hM.ne' (pow_ne_zero 2 hu_pos.ne')),
      div_eq_div_iff hnz (by positivity), one_mul, Nat.cast_sub hk_le]
    field_simp [hden_a.ne']; ring
  have hsum_y : ∑ k : Fin (N + 1), y k =
      genHarmonic (N + 1) (1 + (N + 1 : ℝ) / (u ^ 2 - 1)) := by
    simp_rw [hy_term]; rw [genHarmonic_def]
    refine Finset.sum_bij (fun k _ ↦ N - k.val) (fun k _ ↦ Finset.mem_range.mpr (by omega))
      (fun k₁ _ k₂ _ heq ↦ Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
      (fun j hj ↦ ⟨⟨N - j, by have := Finset.mem_range.mp hj; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_range.mp hj; dsimp; omega⟩) (fun _ _ ↦ rfl)
  have hy0_eq : y 0 = y₀ := by dsimp [y]; simp
  set a : ℝ := 1 + (N + 1 : ℝ) / (u ^ 2 - 1)
  have hxi_pos : 0 < xiFactor N σ := lt_of_lt_of_le zero_lt_one (one_le_xiFactor N σ)
  have hfac : quadRecFactor y σ = u / xiFactor N σ := by
    rw [quadRecFactor_def, hsum_y, hy0_eq, xiFactor_of_ne_zero N hσ]
    have hg_pos : 0 < σ ^ 2 + genHarmonic (N + 1) a := by
      linarith [sq_pos_iff.mpr hσ, genHarmonic_pos (Nat.succ_pos N) (by positivity : 0 < a)]
    have hdiv : (σ ^ 2 + genHarmonic (N + 1) a) / ((N + 1 : ℝ) * y₀) =
        u ^ 2 / ((σ ^ 2 + 2 * Real.log u) / (σ ^ 2 + genHarmonic (N + 1) a)) := by
      rw [show (N + 1 : ℝ) * y₀ = (u ^ 2 - 1) / u ^ 2 by
          dsimp [y₀]; field_simp [hM.ne', hu_pos.ne'],
        show σ ^ 2 + 2 * Real.log u = u ^ 2 - 1 by linarith [uImplicit_spec σ]]
      field_simp [hden_a.ne', hg_pos.ne', hu_pos.ne']
    rw [hdiv, Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu_pos.le]
  refine ⟨y, hy_sub, hfac, ?_⟩
  ext k; rw [quadRecAlpha_apply, alphaAnalytic_apply, hfac, hy0_eq]
  have hden_k_pos : 0 < u ^ 2 - (u ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)) := by
    have hk : (k.val : ℝ) / (N + 1 : ℝ) < 1 :=
      (div_lt_one hM).mpr (by exact_mod_cast Nat.lt_trans k.isLt (Nat.lt_succ_self N))
    nlinarith [show 0 ≤ (k.val : ℝ) / (N + 1 : ℝ) by positivity]
  have hratio : y k.castSucc / y₀ =
      u ^ 2 / (u ^ 2 - (u ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ))) := by
    dsimp [y]
    rw [div_div_cancel_left₀ hy0_pos.ne', show 1 - (k.val : ℝ) * y₀ =
        (u ^ 2 - (u ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ))) / u ^ 2 by
      dsimp [y₀]; field_simp [hM.ne', hu_pos.ne'], inv_div]
  rw [show (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
      (y k.castSucc / (y₀ * (u / xiFactor N σ))) = (R / L) * ((N - k.val : ℝ) /
        Real.sqrt (N + 1) ^ 3) * ((y k.castSucc / y₀) / (u / xiFactor N σ)) by ring, hratio]
  field_simp [hu_pos.ne', hden_k_pos.ne', hxi_pos.ne']; dsimp [u]

/-- Relaxation comparison `u_N^𝕃(σ) ≤ u(σ)` for all `N : ℕ` and `σ : ℝ`. -/
theorem uLBound_le_uImplicit (N : ℕ) (σ : ℝ) : uLBound N σ ≤ uImplicit σ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · obtain ⟨y, hy, hfac, _⟩ := exists_quadRecSubsol_analytic 1 1 N hσ
    exact ((uLBound_le_quadRecFactor hy σ).trans_eq hfac).trans
      (div_le_self (le_trans zero_le_one (one_le_uImplicit σ)) (one_le_xiFactor N σ))

/-- **Analytic Schedule Suboptimality Bound**: for `0 < R`, `0 < L`,
`0 ≤ γ`, any admissible schedule `s ∈ admissibleClass (alphaAnalytic R L N (γ / L))`, and any
adversarial trajectory within budget `γ`,
`f(x_{N+1}) - minVal f ≤ (R * L / √(N + 1)) * u(γ / L)`. -/
theorem suboptimality_le_uImplicit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L) (hγ : 0 ≤ γ) {s : StepSchedule N}
    (hs : s ∈ admissibleClass (alphaAnalytic R L N (γ / L))) {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e)
    (hbudget : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤ (R * L / Real.sqrt (N + 1)) * uImplicit (γ / L) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [zero_div, alphaAnalytic_zero_eq_alphaNoiseless] at hs; rw [zero_div]
    have he0 : e = 0 := by
      ext j; have h0 : ∑ i : Fin N, ‖e i‖ ^ 2 = 0 :=
        le_antisymm (by simpa using hbudget) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h0 j
        (Finset.mem_univ j)
    subst he0; simpa using suboptimality_alphaNoiseless_le hR hL hs hf htraj
  · obtain ⟨y, hy, hfac, halpha⟩ := exists_quadRecSubsol_analytic R L N (div_pos hγ_pos hL).ne'
    have hsub := suboptimality_le_of_quadRecSubsol hR hL hy (halpha ▸ hs) hf htraj hbudget
    exact (hfac ▸ hsub).trans (mul_le_mul_of_nonneg_left (div_le_self
      (le_trans zero_le_one (one_le_uImplicit _)) (one_le_xiFactor N _)) (by positivity))

/-- Linear-in-`γ` upper bound (`nonsmooth.tex:167`): for `0 < R`, `0 < L`, `0 ≤ γ`, any
admissible schedule `s ∈ admissibleClass (alphaAnalytic R L N (γ / L))` achieves
`f(x_{N+1}) - minVal f ≤ R * (L + γ) / √(N + 1)`. -/
theorem suboptimality_le_linear_gamma {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L) (hγ : 0 ≤ γ)
    {s : StepSchedule N} (hs : s ∈ admissibleClass (alphaAnalytic R L N (γ / L))) {x₀ : E}
    {f : E → ℝ} (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e)
    (hbudget : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤ R * (L + γ) / Real.sqrt (N + 1) := by
  have hsub := suboptimality_le_uImplicit hR hL hγ hs hf htraj hbudget
  have hu := uImplicit_le_one_add (div_nonneg hγ hL.le)
  have hmul : (R * L / Real.sqrt (N + 1)) * uImplicit (γ / L) ≤
      (R * L / Real.sqrt (N + 1)) * (1 + γ / L) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have hid : (R * L / Real.sqrt (N + 1)) * (1 + γ / L) = R * (L + γ) / Real.sqrt (N + 1) := by
    have hsM : (Real.sqrt (N + 1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hL.ne', hsM]
  exact hsub.trans (hmul.trans_eq hid)

/-- Iteration-complexity guarantee (`nonsmooth.tex:168-169`): for `0 < R`, `0 < L`, `0 ≤ γ`,
`0 < ε`, and `((γ + L) * R / ε)^2 ≤ N + 1`, any `s ∈ admissibleClass (alphaAnalytic R L N (γ / L))`
guarantees `f(x_{N+1}) - minVal f ≤ ε` along all adversarial trajectories within budget `γ`. -/
theorem suboptimality_le_eps_of_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {R L γ ε : ℝ} (hR : 0 < R) (hL : 0 < L) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hN_sq : ((γ + L) * R / ε) ^ 2 ≤ (N + 1 : ℝ))
    {s : StepSchedule N} (hs : s ∈ admissibleClass (alphaAnalytic R L N (γ / L))) {x₀ : E}
    {f : E → ℝ} (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e)
    (hbudget : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤ ε := by
  have hlin := suboptimality_le_linear_gamma hR hL hγ hs hf htraj hbudget
  have hsqrt : (γ + L) * R / ε ≤ Real.sqrt (N + 1) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hN_sq
  have hsM : 0 < Real.sqrt (N + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hbound : R * (L + γ) / Real.sqrt (N + 1) ≤ ε := by
    rw [div_le_iff₀ hsM]
    have hmul := (div_le_iff₀ hε).mp hsqrt
    linarith
  exact hlin.trans hbound

end AnalyticSchedule

end Papers.arxiv_2510_03072
