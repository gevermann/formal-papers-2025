module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Mathieu, "Visual tests using
   several safe confidence intervals", arXiv:2503.03567, https://arxiv.org/abs/2503.03567.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03567.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.BorelCantelli

/-!
# E-Process Calculus, Convexity, and Confidence Interval Width Bounds

Analytical and martingale properties of the symmetric betting e-variable process $E_n(z; X, W)$
and confidence intervals $C_n(\alpha; X, W)$ from Timothée Mathieu, *Visual tests using several
safe confidence intervals* (`arXiv:2503.03567`):

- **Logarithmic lower bound (Lemma 14)**:
  `log_one_add_ge_of_abs_le`, `log_one_add_ge_of_neg_le`, `log_one_add_ge_sub_sq_div`.
- **Convexity and crossover point (Lemma 12)**:
  `eVarProcess_pos_of_mem_Icc`, `convexOn_eVarProcess`, `not_convexOn_log_eVarProcess`,
  `crossoverPoint`, and compact interval form `eConfInterval_eq_Icc`.
- **Derivative and MVT increment bounds (Lemma 13)**:
  `abs_deriv_log_eVarProcess_bounds`, `log_eVarProcess_sub_ge_of_ge_crossover`,
  `log_eVarProcess_sub_le_of_ge_crossover`, `log_eVarProcess_sub_ge_of_le_crossover`,
  `log_eVarProcess_sub_le_of_le_crossover`.
- **Constant-weight width bound (Lemma 4, Eq. (4))**:
  `ciLength_const_weight_le`, `ciLength_hoeffding_le`.
- **Test martingale and anytime $(1 - \alpha)$ coverage (Section 2.1)**:
  `obsFiltration`, `isTestMartingale_bettingWealthProcess_of_iIndepFun`,
  `measureReal_notMem_eConfInterval_le`.

## Formalization Notes

- `\label{lem:convex}` (`article.tex`): claims $z \mapsto \log E_n(z; X, W)$ is convex on $[a, b]$
  by computing $+\sum_t W_t^2 / (1 \pm W_t(X_t - z))^2 > 0$; the true second derivative of
  $\log(1 \pm W_t(X_t - z))$ is negative, and `not_convexOn_log_eVarProcess` refutes log-convexity
  (`n = 1`, `[a, b] = [0, 1]`, `X_0 = 1/2`, `W_0 = 1/2`), whereas $z \mapsto E_n(z; X, W)$ itself
  is convex (`convexOn_eVarProcess`) and $C_n(\alpha; X, W)$ is a closed interval.
-/

public section
open Filter Finset Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2503_03567

/-! ### Logarithmic lower bound (Lemma 14) -/
section LogInequality

private lemma hasDerivAt_log_sub_rat (c t : ℝ) (ht1 : 1 + t ≠ 0) (ht2 : 2 - c + t ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (1 + s) - s * (2 - c) / (2 - c + s))
      (t * (2 * c + t - c ^ 2) / ((1 + t) * (2 - c + t) ^ 2)) t := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
    simpa [one_div] using ((hasDerivAt_id t).const_add 1).log ht1
  have hnum : HasDerivAt (fun s : ℝ ↦ s * (2 - c)) (2 - c) t := by
    simpa using (hasDerivAt_id t).mul_const (2 - c)
  have hrat := hnum.div ((hasDerivAt_id t).const_add (2 - c)) ht2
  have heq : (fun s ↦ Real.log (1 + s) - s * (2 - c) / (2 - c + s)) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ Real.log (1 + s)) -
        ((fun s : ℝ ↦ s * (2 - c)) / fun x : ℝ ↦ 2 - c + id x) :=
    Filter.Eventually.of_forall fun s ↦ by simp [Pi.sub_apply, Pi.div_apply]
  convert (hlog.sub hrat).congr_of_eventuallyEq heq using 1
  dsimp only [id_eq]; field_simp [ht1, ht2]; ring

/-- Extended logarithmic inequality: for `-c ≤ x` with `0 ≤ c < 1`,
`x * (2 - c) / (2 - c + x) ≤ Real.log (1 + x)`. -/
theorem log_one_add_ge_of_neg_le {x c : ℝ} (hxc : -c ≤ x) (hc0 : 0 ≤ c) (hc : c < 1) :
    x * (2 - c) / (2 - c + x) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s * (2 - c) / (2 - c + s)
  have hf0 : f 0 = 0 := by simp [f]
  have hdiff : ∀ s ∈ Icc (-c) (max x 0),
      HasDerivAt f (s * (2 * c + s - c ^ 2) / ((1 + s) * (2 - c + s) ^ 2)) s := fun s hs ↦
    hasDerivAt_log_sub_rat c s (by linarith [hs.1]) (by linarith [hs.1])
  have hcont : ContinuousOn f (Icc (-c) (max x 0)) := fun s hs ↦
    (hdiff s hs).continuousAt.continuousWithinAt
  suffices 0 ≤ f x by dsimp [f] at this; linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsub : Icc x 0 ⊆ Icc (-c) (max x 0) := Icc_subset_Icc hxc (le_max_right x 0)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hx
      (hcont.mono hsub) (fun s hs ↦ hdiff s (hsub ⟨hs.1.le, hs.2.le⟩))
    have hξ1 : 0 < 1 + ξ := by linarith [hξ.1]
    have hξ2 : 0 < 2 - c + ξ := by linarith [hξ.1]
    have hfac : 0 ≤ 2 * c + ξ - c ^ 2 := by nlinarith [hξ.1]
    have hderiv : ξ * (2 * c + ξ - c ^ 2) / ((1 + ξ) * (2 - c + ξ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hξ.2.le hfac) (by positivity)
    rw [hf0, zero_sub, eq_div_iff (sub_pos.mpr hx).ne'] at hslope
    linarith [mul_nonpos_of_nonpos_of_nonneg hderiv (sub_pos.mpr hx).le]
  · simp [hf0]
  · have hsub : Icc 0 x ⊆ Icc (-c) (max x 0) := Icc_subset_Icc (by linarith) (le_max_left x 0)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hx
      (hcont.mono hsub) (fun s hs ↦ hdiff s (hsub ⟨hs.1.le, hs.2.le⟩))
    have hξ1 : 0 < 1 + ξ := by linarith [hξ.1]
    have hξ2 : 0 < 2 - c + ξ := by linarith [hξ.1]
    have hfac : 0 ≤ 2 * c + ξ - c ^ 2 := by nlinarith [hξ.1]
    have hderiv : 0 ≤ ξ * (2 * c + ξ - c ^ 2) / ((1 + ξ) * (2 - c + ξ) ^ 2) :=
      div_nonneg (mul_nonneg hξ.1.le hfac) (by positivity)
    rw [sub_zero, eq_div_iff hx.ne'] at hslope
    linarith [mul_nonneg hderiv hx.le]

/-- **Lemma 14 (`lem:log_ineq`)**: for `|x| ≤ c < 1`,
`x * (2 - c) / (2 - c + x) ≤ Real.log (1 + x)`. -/
theorem log_one_add_ge_of_abs_le {x c : ℝ} (hxc : |x| ≤ c) (hc : c < 1) :
    x * (2 - c) / (2 - c + x) ≤ Real.log (1 + x) :=
  log_one_add_ge_of_neg_le (abs_le.mp hxc).1 ((abs_nonneg x).trans hxc) hc

private lemma rat_sub_quad_eq {x c : ℝ} (hd1 : 2 - c + x ≠ 0) (hd2 : 2 * (1 - c) ≠ 0) :
    x * (2 - c) / (2 - c + x) - (x - x ^ 2 / (2 * (1 - c))) =
      x ^ 2 * (x + c) / ((2 - c + x) * (2 * (1 - c))) := by
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  have h1 : x * (2 - c) / (2 - c + x) * ((2 - c + x) * (2 * (1 - c))) =
      x * (2 - c) * (2 * (1 - c)) := by rw [← mul_assoc, div_mul_cancel₀ _ hd1]
  have h2 : x ^ 2 / (2 * (1 - c)) * ((2 - c + x) * (2 * (1 - c))) =
      x ^ 2 * (2 - c + x) := by rw [mul_comm (2 - c + x), ← mul_assoc, div_mul_cancel₀ _ hd2]
  linear_combination h1 + h2

/-- Quadratic corollary of Lemma 14: for `-c ≤ x` with `0 ≤ c < 1`,
`x - x ^ 2 / (2 * (1 - c)) ≤ Real.log (1 + x)`. -/
theorem log_one_add_ge_sub_sq_div {x c : ℝ} (hxc : -c ≤ x) (hc0 : 0 ≤ c) (hc : c < 1) :
    x - x ^ 2 / (2 * (1 - c)) ≤ Real.log (1 + x) := by
  have hd1 : 0 < 2 - c + x := by linarith
  have hd2 : 0 < 2 * (1 - c) := by linarith
  have hdiff := rat_sub_quad_eq hd1.ne' hd2.ne'
  have hnn : 0 ≤ x ^ 2 * (x + c) / ((2 - c + x) * (2 * (1 - c))) :=
    div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (mul_nonneg hd1.le hd2.le)
  exact (show x - x ^ 2 / (2 * (1 - c)) ≤ x * (2 - c) / (2 - c + x) by linarith).trans
    (log_one_add_ge_of_neg_le hxc hc0 hc)

private lemma log_one_add_gt_sub_sq_div {x c : ℝ} (hx : 0 < x) (hc0 : 0 ≤ c) (hc : c < 1) :
    x - x ^ 2 / (2 * (1 - c)) < Real.log (1 + x) := by
  have hd1 : 0 < 2 - c + x := by linarith
  have hd2 : 0 < 2 * (1 - c) := by linarith
  have hdiff := rat_sub_quad_eq hd1.ne' hd2.ne'
  have hpos : 0 < x ^ 2 * (x + c) / ((2 - c + x) * (2 * (1 - c))) :=
    div_pos (mul_pos (sq_pos_of_pos hx) (by linarith)) (mul_pos hd1 hd2)
  exact (show x - x ^ 2 / (2 * (1 - c)) < x * (2 - c) / (2 - c + x) by linarith).trans_le
    (log_one_add_ge_of_neg_le (by linarith) hc0 hc)

end LogInequality

/-! ### Positivity, crossover point, and log-convexity (Lemma 12) -/

section ConvexityAndCrossover

variable {Ω : Type*}

private noncomputable def posProd (X W : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ range n, (1 + W k ω * (X k ω - z))

private noncomputable def negProd (X W : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ range n, (1 - W k ω * (X k ω - z))

private lemma eVarProcess_eq_half_max_prods (X W : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) :
    eVarProcess X W z n ω = (1 / 2 : ℝ) * max (posProd X W z n ω) (negProd X W z n ω) := rfl

private lemma mul_sub_le_mul_sub_of_le {w x a b z : ℝ} (hx : x ∈ Icc a b) (hw0 : 0 ≤ w)
    (hz : z ≤ b) : w * (z - x) ≤ w * (b - a) :=
  mul_le_mul_of_nonneg_left (by linarith [hx.1]) hw0

private lemma mul_sub_le_mul_sub_of_ge {w x a b z : ℝ} (hx : x ∈ Icc a b) (hw0 : 0 ≤ w)
    (hz : a ≤ z) : w * (x - z) ≤ w * (b - a) :=
  mul_le_mul_of_nonneg_left (by linarith [hx.2]) hw0

private lemma one_add_mul_sub_pos {w x a b z : ℝ} (hx : x ∈ Icc a b) (hw0 : 0 ≤ w)
    (hw1 : w * (b - a) < 1) (hz : z ≤ b) : 0 < 1 + w * (x - z) := by
  linarith [mul_sub_le_mul_sub_of_le hx hw0 hz]

private lemma one_sub_mul_sub_pos {w x a b z : ℝ} (hx : x ∈ Icc a b) (hw0 : 0 ≤ w)
    (hw1 : w * (b - a) < 1) (hz : a ≤ z) : 0 < 1 - w * (x - z) := by
  linarith [mul_sub_le_mul_sub_of_ge hx hw0 hz]

private lemma posProd_pos_of_le {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ≤ b) : 0 < posProd X W z n ω :=
  prod_pos fun k hk ↦ one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz

private lemma negProd_pos_of_ge {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : a ≤ z) : 0 < negProd X W z n ω :=
  prod_pos fun k hk ↦ one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz

/-- Strict positivity of both betting products and `eVarProcess` on `[a, b]`. -/
theorem eVarProcess_pos_of_mem_Icc {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ∈ Icc a b) :
    0 < ∏ k ∈ range n, (1 + W k ω * (X k ω - z)) ∧
      0 < ∏ k ∈ range n, (1 - W k ω * (X k ω - z)) ∧
      0 < eVarProcess X W z n ω := by
  have hp := posProd_pos_of_le hX hW_nn hW_lt hz.2
  refine ⟨hp, negProd_pos_of_ge hX hW_nn hW_lt hz.1, ?_⟩
  rw [eVarProcess_eq_half_max_prods]; positivity

private lemma convexOn_mul_of_same_monotone {s : Set ℝ} (hs : Convex ℝ s) {f g : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ s f) (hg_conv : ConvexOn ℝ s g)
    (hf_nn : ∀ z ∈ s, 0 ≤ f z) (hg_nn : ∀ z ∈ s, 0 ≤ g z)
    (hdir : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f x - f y) * (g x - g y)) :
    ConvexOn ℝ s (fun z ↦ f z * g z) := by
  refine ⟨hs, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  dsimp only; simp only [smul_eq_mul]
  have hf_le : f (α * x + β * y) ≤ α * f x + β * f y := by
    simpa [smul_eq_mul] using hf_conv.2 hx hy hα hβ hαβ
  have hg_le : g (α * x + β * y) ≤ α * g x + β * g y := by
    simpa [smul_eq_mul] using hg_conv.2 hx hy hα hβ hαβ
  have hprod := mul_le_mul hf_le hg_le (hg_nn _ (hs hx hy hα hβ hαβ))
    (add_nonneg (mul_nonneg hα (hf_nn x hx)) (mul_nonneg hβ (hf_nn y hy)))
  have hcross := mul_nonneg (mul_nonneg hα hβ) (hdir x hx y hy)
  have hid : (α * f x + β * f y) * (α * g x + β * g y) + α * β * ((f x - f y) * (g x - g y)) =
      α * (f x * g x) + β * (f y * g y) := by
    linear_combination (α * f x * g x + β * f y * g y) * hαβ
  linarith

private lemma convexOn_prod_affine {S : Set ℝ} (hS : Convex ℝ S) (c d : ℕ → ℝ)
    (hnn : ∀ k, ∀ z ∈ S, 0 ≤ c k + d k * z)
    (hdir : (∀ k, d k ≤ 0) ∨ (∀ k, 0 ≤ d k)) (n : ℕ) :
    ConvexOn ℝ S (fun z ↦ ∏ k ∈ range n, (c k + d k * z)) := by
  induction n with
  | zero => simpa using convexOn_const 1 hS
  | succ m ih =>
    have heq : (fun z ↦ ∏ k ∈ range (m + 1), (c k + d k * z)) =
        fun z ↦ (∏ k ∈ range m, (c k + d k * z)) * (c m + d m * z) := by
      ext z; exact prod_range_succ _ m
    rw [heq]
    have hg_conv : ConvexOn ℝ S (fun z ↦ c m + d m * z) := ⟨hS, fun x _ y _ α β _ _ hαβ ↦ by
      dsimp only; simp only [smul_eq_mul]
      linear_combination -c m * hαβ⟩
    refine convexOn_mul_of_same_monotone hS ih hg_conv
      (fun z hz ↦ prod_nonneg fun k _ ↦ hnn k z hz) (fun z hz ↦ hnn m z hz) (fun x hx y hy ↦ ?_)
    have hanti : (∀ k, d k ≤ 0) → ∀ u ∈ S, ∀ v ∈ S, u ≤ v →
        ∏ k ∈ range m, (c k + d k * v) ≤ ∏ k ∈ range m, (c k + d k * u) :=
      fun hd u _ v hv huv ↦ Finset.prod_le_prod₀ (fun k _ ↦ hnn k v hv) fun k _ ↦
        add_le_add_right (mul_le_mul_of_nonpos_left huv (hd k)) (c k)
    have hmono : (∀ k, 0 ≤ d k) → ∀ u ∈ S, ∀ v ∈ S, u ≤ v →
        ∏ k ∈ range m, (c k + d k * u) ≤ ∏ k ∈ range m, (c k + d k * v) :=
      fun hd u hu v _ huv ↦ Finset.prod_le_prod₀ (fun k _ ↦ hnn k u hu) fun k _ ↦
        add_le_add_right (mul_le_mul_of_nonneg_left huv (hd k)) (c k)
    rcases le_total x y with hxy | hyx
    · rcases hdir with hd | hd
      · exact mul_nonneg (sub_nonneg.mpr (hanti hd x hx y hy hxy))
          (sub_nonneg.mpr (add_le_add_right (mul_le_mul_of_nonpos_left hxy (hd m)) (c m)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hd x hx y hy hxy))
          (sub_nonpos.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hxy (hd m)) (c m)))
    · rcases hdir with hd | hd
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti hd y hy x hx hyx))
          (sub_nonpos.mpr (add_le_add_right (mul_le_mul_of_nonpos_left hyx (hd m)) (c m)))
      · exact mul_nonneg (sub_nonneg.mpr (hmono hd y hy x hx hyx))
          (sub_nonneg.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hyx (hd m)) (c m)))

private lemma convexOn_posProd {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ConvexOn ℝ (Icc a b) (fun z ↦ posProd X W z n ω) := by
  let c : ℕ → ℝ := fun k ↦ if k < n then 1 + W k ω * X k ω else 1
  let d : ℕ → ℝ := fun k ↦ if k < n then -W k ω else 0
  have heq : (fun z ↦ posProd X W z n ω) = fun z ↦ ∏ k ∈ range n, (c k + d k * z) := by
    ext z; refine prod_congr rfl fun k hk ↦ ?_; simp [c, d, mem_range.mp hk]; ring
  rw [heq]
  refine convexOn_prod_affine (convex_Icc a b) c d (fun k z hz ↦ ?_) (Or.inl fun k ↦ ?_) n
  · by_cases hk : k < n
    · have hk' := mem_range.mpr hk
      have hp := (one_add_mul_sub_pos (hX k hk') (hW_nn k hk') (hW_lt k hk') hz.2).le
      simp only [c, d, hk, ↓reduceIte]; linarith
    · simp [c, d, hk]
  · by_cases hk : k < n
    · simp [d, hk, hW_nn k (mem_range.mpr hk)]
    · simp [d, hk]

private lemma convexOn_negProd {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ConvexOn ℝ (Icc a b) (fun z ↦ negProd X W z n ω) := by
  let c : ℕ → ℝ := fun k ↦ if k < n then 1 - W k ω * X k ω else 1
  let d : ℕ → ℝ := fun k ↦ if k < n then W k ω else 0
  have heq : (fun z ↦ negProd X W z n ω) = fun z ↦ ∏ k ∈ range n, (c k + d k * z) := by
    ext z; refine prod_congr rfl fun k hk ↦ ?_; simp [c, d, mem_range.mp hk]; ring
  rw [heq]
  refine convexOn_prod_affine (convex_Icc a b) c d (fun k z hz ↦ ?_) (Or.inr fun k ↦ ?_) n
  · by_cases hk : k < n
    · have hk' := mem_range.mpr hk
      have hp := (one_sub_mul_sub_pos (hX k hk') (hW_nn k hk') (hW_lt k hk') hz.1).le
      simp only [c, d, hk, ↓reduceIte]; linarith
    · simp [c, d, hk]
  · by_cases hk : k < n
    · simp [d, hk, hW_nn k (mem_range.mpr hk)]
    · simp [d, hk]

/-- **Convexity of `eVarProcess` (repaired Lemma 12)**: `z ↦ eVarProcess X W z n ω` is convex
on `[a, b]`. Note: `article.tex` claims convexity of
`z ↦ Real.log (eVarProcess X W z n ω)` due to a sign error in the second derivative; the
undamped `eVarProcess` itself is convex, whereas `log ∘ eVarProcess` is not. -/
theorem convexOn_eVarProcess {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ConvexOn ℝ (Icc a b) (fun z ↦ eVarProcess X W z n ω) := by
  have hsup := (convexOn_posProd hX hW_nn hW_lt).sup (convexOn_negProd hX hW_nn hW_lt)
  refine ⟨convex_Icc a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  dsimp only; simp only [smul_eq_mul]
  have hstep := hsup.2 hx hy hα hβ hαβ
  dsimp only [Pi.sup_apply] at hstep; simp only [smul_eq_mul] at hstep
  rw [eVarProcess_eq_half_max_prods, eVarProcess_eq_half_max_prods, eVarProcess_eq_half_max_prods]
  linarith

/-- Counterexample showing `z ↦ Real.log (eVarProcess X W z n ω)` need not be convex on `[a, b]`,
refuting the literal statement of `\label{lem:convex}` in `article.tex` (`n = 1`, `[a, b] = [0, 1]`,
`X_0 = 1/2`, `W_0 = 1/2`, evaluated at `x = 1/2`, `y = 1`, `α = β = 1/2`). -/
theorem not_convexOn_log_eVarProcess :
    ¬ ∀ (X W : ℕ → Unit → ℝ) (a b : ℝ) (n : ℕ) (ω : Unit),
      (∀ k ∈ range n, X k ω ∈ Icc a b) →
      (∀ k ∈ range n, 0 ≤ W k ω) →
      (∀ k ∈ range n, W k ω * (b - a) < 1) →
      ConvexOn ℝ (Icc a b) (fun z ↦ Real.log (eVarProcess X W z n ω)) := by
  intro hall
  have hconv := hall (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) 0 1 1 ()
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  have hx : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hineq := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hineq; simp only [smul_eq_mul] at hineq
  have hv1 : eVarProcess (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (1 / 2) + (1 / 2) * 1) 1 () = 9 / 16 := by
    rw [eVarProcess_def, prod_range_one, prod_range_one]; norm_num
  have hv2 : eVarProcess (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) (1 / 2) 1 () = 1 / 2 := by
    rw [eVarProcess_def, prod_range_one, prod_range_one]; norm_num
  have hv3 : eVarProcess (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) 1 1 () = 5 / 8 := by
    rw [eVarProcess_def, prod_range_one, prod_range_one]; norm_num
  rw [hv1, hv2, hv3] at hineq
  have hlog_lt : (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2) * Real.log (5 / 8) <
      Real.log (9 / 16) := by
    have hsq : 2 * Real.log (9 / 16) = Real.log ((9 / 16 : ℝ) ^ 2) := by rw [Real.log_pow]; ring
    have hmul : Real.log (5 / 16) < 2 * Real.log (9 / 16) := by
      rw [hsq]; exact Real.log_lt_log (by norm_num) (by norm_num)
    have hadd : Real.log (1 / 2) + Real.log (5 / 8) = Real.log (5 / 16) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  linarith

private lemma prod_lt_prod_of_nonneg_of_lt {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) (hne : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  rcases eq_or_lt_of_le (prod_nonneg (s := s.erase i₀) fun i hi ↦ hf0 i (mem_of_mem_erase hi)) with
    hzero | hpos
  · rw [← mul_prod_erase s f hi₀, ← hzero, mul_zero]
    exact prod_pos fun i hi ↦ lt_of_le_of_lt (hf0 i hi) (hfg i hi)
  · rw [← insert_erase hi₀, prod_insert (notMem_erase i₀ s), prod_insert (notMem_erase i₀ s)]
    exact mul_lt_mul_of_pos_of_nonneg' (hfg i₀ hi₀)
      (prod_le_prod₀ (fun i hi ↦ hf0 i (mem_of_mem_erase hi))
        (fun i hi ↦ (hfg i (mem_of_mem_erase hi)).le))
      hpos (lt_of_le_of_lt (hf0 i₀ hi₀) (hfg i₀ hi₀)).le

private lemma posProd_strictAntiOn {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    StrictAntiOn (fun z ↦ posProd X W z n ω) (Iic b) := by
  intro z₁ _ z₂ hz₂ hlt
  refine prod_lt_prod_of_nonneg_of_lt (range n)
    (fun k hk ↦ (one_add_mul_sub_pos (hX k hk) (hW_pos k hk).le (hW_lt k hk)
      (mem_Iic.mp hz₂)).le)
    (fun k hk ↦ by
      have h1 := mul_lt_mul_of_pos_left (show X k ω - z₂ < X k ω - z₁ by linarith) (hW_pos k hk)
      linarith)
    ⟨0, mem_range.mpr hn⟩

private lemma negProd_strictMonoOn {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    StrictMonoOn (fun z ↦ negProd X W z n ω) (Ici a) := by
  intro z₁ hz₁ z₂ _ hlt
  refine prod_lt_prod_of_nonneg_of_lt (range n)
    (fun k hk ↦ (one_sub_mul_sub_pos (hX k hk) (hW_pos k hk).le (hW_lt k hk)
      (mem_Ici.mp hz₁)).le)
    (fun k hk ↦ by
      have h1 := mul_lt_mul_of_pos_left (show X k ω - z₂ < X k ω - z₁ by linarith) (hW_pos k hk)
      linarith)
    ⟨0, mem_range.mpr hn⟩

private lemma negProd_lt_posProd_of_lt {X W : ℕ → Ω → ℝ} {a z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, a ≤ X k ω) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hz : z < a) :
    negProd X W z n ω < posProd X W z n ω := by
  calc
    negProd X W z n ω ≤ |negProd X W z n ω| := le_abs_self _
    _ = ∏ k ∈ range n, |1 - W k ω * (X k ω - z)| := Finset.abs_prod _ _
    _ < ∏ k ∈ range n, (1 + W k ω * (X k ω - z)) :=
        prod_lt_prod_of_nonneg_of_lt (range n) (fun _ _ ↦ abs_nonneg _) (fun k hk ↦ by
          have hd : 0 < W k ω * (X k ω - z) := mul_pos (hW_pos k hk) (by linarith [hX k hk])
          exact abs_lt.mpr ⟨by linarith, by linarith⟩) ⟨0, mem_range.mpr hn⟩
    _ = posProd X W z n ω := rfl

private lemma posProd_lt_negProd_of_gt {X W : ℕ → Ω → ℝ} {b z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ≤ b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hz : b < z) :
    posProd X W z n ω < negProd X W z n ω := by
  calc
    posProd X W z n ω ≤ |posProd X W z n ω| := le_abs_self _
    _ = ∏ k ∈ range n, |1 + W k ω * (X k ω - z)| := Finset.abs_prod _ _
    _ < ∏ k ∈ range n, (1 - W k ω * (X k ω - z)) :=
        prod_lt_prod_of_nonneg_of_lt (range n) (fun _ _ ↦ abs_nonneg _) (fun k hk ↦ by
          have hd : 0 < W k ω * (z - X k ω) := mul_pos (hW_pos k hk) (by linarith [hX k hk])
          exact abs_lt.mpr ⟨by linarith, by linarith⟩) ⟨0, mem_range.mpr hn⟩
    _ = negProd X W z n ω := rfl

/-- Existence of a crossover point `μ̂ ∈ [a, b]` where the positive and negative betting wealth
products agree. -/
theorem exists_crossoverPoint {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ∃ z ∈ Icc a b,
      ∏ k ∈ range n, (1 + W k ω * (X k ω - z)) = ∏ k ∈ range n, (1 - W k ω * (X k ω - z)) := by
  have hab : a ≤ b := (hX 0 (mem_range.mpr hn)).1.trans (hX 0 (mem_range.mpr hn)).2
  let g : ℝ → ℝ := fun z ↦ posProd X W z n ω - negProd X W z n ω
  have hg_cont : Continuous g := by dsimp [g, posProd, negProd]; fun_prop
  have hga : 0 ≤ g a := by
    have hp : 1 ≤ posProd X W a n ω := one_le_prod₀ fun k hk ↦ by
      have hnn : 0 ≤ W k ω * (X k ω - a) := mul_nonneg (hW_nn k hk) (by linarith [(hX k hk).1])
      linarith
    have hn_le : negProd X W a n ω ≤ 1 := prod_le_one₀
      (fun k hk ↦ (one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) le_rfl).le)
      (fun k hk ↦ by
        have hnn : 0 ≤ W k ω * (X k ω - a) := mul_nonneg (hW_nn k hk) (by linarith [(hX k hk).1])
        linarith)
    dsimp [g]; linarith
  have hgb : g b ≤ 0 := by
    have hn_ge : 1 ≤ negProd X W b n ω := one_le_prod₀ fun k hk ↦ by
      have hnn : 0 ≤ W k ω * (b - X k ω) := mul_nonneg (hW_nn k hk) (by linarith [(hX k hk).2])
      linarith
    have hp_le : posProd X W b n ω ≤ 1 := prod_le_one₀
      (fun k hk ↦ (one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) le_rfl).le)
      (fun k hk ↦ by
        have hnn : 0 ≤ W k ω * (b - X k ω) := mul_nonneg (hW_nn k hk) (by linarith [(hX k hk).2])
        linarith)
    dsimp [g]; linarith
  obtain ⟨μ, hμ, hμ0⟩ := intermediate_value_Icc' hab hg_cont.continuousOn ⟨hgb, hga⟩
  exact ⟨μ, hμ, sub_eq_zero.mp hμ0⟩

/-- The unique crossover point `μ̂ ∈ [a, b]` where both betting wealth products agree. -/
noncomputable def crossoverPoint (X W : ℕ → Ω → ℝ) (a b : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Classical.epsilon fun z ↦ z ∈ Icc a b ∧
    ∏ k ∈ range n, (1 + W k ω * (X k ω - z)) = ∏ k ∈ range n, (1 - W k ω * (X k ω - z))

/-- `crossoverPoint X W a b n ω` lies in `[a, b]`. -/
theorem crossoverPoint_mem_Icc {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    crossoverPoint X W a b n ω ∈ Icc a b :=
  (Classical.epsilon_spec (exists_crossoverPoint hn hX hW_nn hW_lt)).1

/-- At `crossoverPoint X W a b n ω`, the positive and negative betting products are equal. -/
theorem crossoverPoint_spec {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ∏ k ∈ range n, (1 + W k ω * (X k ω - crossoverPoint X W a b n ω)) =
      ∏ k ∈ range n, (1 - W k ω * (X k ω - crossoverPoint X W a b n ω)) :=
  (Classical.epsilon_spec (exists_crossoverPoint hn hX hW_nn hW_lt)).2

/-- At the crossover point `μ̂`, `eVarProcess X W μ̂ n ω ≤ 1 / 2`. -/
theorem eVarProcess_crossoverPoint_le_half {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    eVarProcess X W (crossoverPoint X W a b n ω) n ω ≤ 1 / 2 := by
  set μ := crossoverPoint X W a b n ω
  have hμ_mem := crossoverPoint_mem_Icc hn hX hW_nn hW_lt
  have hμ_eq : posProd X W μ n ω = negProd X W μ n ω := crossoverPoint_spec hn hX hW_nn hW_lt
  have hp_pos := posProd_pos_of_le hX hW_nn hW_lt hμ_mem.2
  have hprod_le : posProd X W μ n ω * negProd X W μ n ω ≤ 1 := by
    rw [posProd, negProd, ← prod_mul_distrib]
    refine prod_le_one₀ (fun k hk ↦ mul_nonneg
      (one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hμ_mem.2).le
      (one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hμ_mem.1).le) (fun k hk ↦ ?_)
    have heq : (1 + W k ω * (X k ω - μ)) * (1 - W k ω * (X k ω - μ)) =
        1 - (W k ω * (X k ω - μ)) ^ 2 := by ring
    rw [heq]; linarith [sq_nonneg (W k ω * (X k ω - μ))]
  rw [← hμ_eq, ← sq] at hprod_le
  have hp_le_one : posProd X W μ n ω ≤ 1 := by nlinarith
  rw [eVarProcess_eq_half_max_prods, ← hμ_eq, max_self]; linarith

/-- For `0 < α < 1`, the crossover point belongs to `eConfInterval X W α n ω`. -/
theorem crossoverPoint_mem_eConfInterval {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    crossoverPoint X W a b n ω ∈ eConfInterval X W α n ω := by
  rw [mem_eConfInterval_iff]
  have h1 : (1 / 2 : ℝ) ≤ 1 / α := by rw [div_le_div_iff₀ (by norm_num) hα0]; linarith
  exact (eVarProcess_crossoverPoint_le_half hn hX hW_nn hW_lt).trans h1

/-- For `z ≤ crossoverPoint X W a b n ω`, `eVarProcess` equals `(1 / 2) * posProd`. -/
theorem eVarProcess_eq_pos_of_le_crossoverPoint {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ≤ crossoverPoint X W a b n ω) :
    eVarProcess X W z n ω = (1 / 2 : ℝ) * ∏ k ∈ range n, (1 + W k ω * (X k ω - z)) := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  set μ := crossoverPoint X W a b n ω
  have hμ_mem := crossoverPoint_mem_Icc hn hX hW_nn hW_lt
  have hμ_eq : posProd X W μ n ω = negProd X W μ n ω := crossoverPoint_spec hn hX hW_nn hW_lt
  have hle : negProd X W z n ω ≤ posProd X W z n ω := by
    by_cases hza : z < a
    · exact (negProd_lt_posProd_of_lt hn (fun k hk ↦ (hX k hk).1) hW_pos hza).le
    · push Not at hza
      have hneg_le := (negProd_strictMonoOn hn hX hW_pos hW_lt).monotoneOn hza hμ_mem.1 hz
      have hpos_ge := (posProd_strictAntiOn hn hX hW_pos hW_lt).antitoneOn
        (hz.trans hμ_mem.2) hμ_mem.2 hz
      linarith
  rw [eVarProcess_eq_half_max_prods, max_eq_left hle]; rfl

/-- For `crossoverPoint X W a b n ω ≤ z`, `eVarProcess` equals `(1 / 2) * negProd`. -/
theorem eVarProcess_eq_neg_of_ge_crossoverPoint {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : crossoverPoint X W a b n ω ≤ z) :
    eVarProcess X W z n ω = (1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W k ω * (X k ω - z)) := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  set μ := crossoverPoint X W a b n ω
  have hμ_mem := crossoverPoint_mem_Icc hn hX hW_nn hW_lt
  have hμ_eq : posProd X W μ n ω = negProd X W μ n ω := crossoverPoint_spec hn hX hW_nn hW_lt
  have hle : posProd X W z n ω ≤ negProd X W z n ω := by
    by_cases hzb : b < z
    · exact (posProd_lt_negProd_of_gt hn (fun k hk ↦ (hX k hk).2) hW_pos hzb).le
    · push Not at hzb
      have hpos_le := (posProd_strictAntiOn hn hX hW_pos hW_lt).antitoneOn hμ_mem.2 hzb hz
      have hneg_ge := (negProd_strictMonoOn hn hX hW_pos hW_lt).monotoneOn
        hμ_mem.1 (hμ_mem.1.trans hz) hz
      linarith
  rw [eVarProcess_eq_half_max_prods, max_eq_right hle]; rfl

/-- `eVarProcess` is strictly antitone on `(-∞, crossoverPoint]`. -/
theorem strictAntiOn_eVarProcess_Iic_crossoverPoint {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    StrictAntiOn (fun z ↦ eVarProcess X W z n ω) (Iic (crossoverPoint X W a b n ω)) := by
  have hμ_le_b := (crossoverPoint_mem_Icc hn hX (fun k hk ↦ (hW_pos k hk).le) hW_lt).2
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  rw [eVarProcess_eq_pos_of_le_crossoverPoint hn hX hW_pos hW_lt hz₁,
    eVarProcess_eq_pos_of_le_crossoverPoint hn hX hW_pos hW_lt hz₂]
  exact mul_lt_mul_of_pos_left
    ((posProd_strictAntiOn hn hX hW_pos hW_lt) (hz₁.trans hμ_le_b) (hz₂.trans hμ_le_b) hlt)
    (by norm_num)

/-- `eVarProcess` is strictly monotone on `[crossoverPoint, ∞)`. -/
theorem strictMonoOn_eVarProcess_Ici_crossoverPoint {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    StrictMonoOn (fun z ↦ eVarProcess X W z n ω) (Ici (crossoverPoint X W a b n ω)) := by
  have ha_le_μ := (crossoverPoint_mem_Icc hn hX (fun k hk ↦ (hW_pos k hk).le) hW_lt).1
  intro z₁ hz₁ z₂ hz₂ hlt
  dsimp only
  rw [eVarProcess_eq_neg_of_ge_crossoverPoint hn hX hW_pos hW_lt hz₁,
    eVarProcess_eq_neg_of_ge_crossoverPoint hn hX hW_pos hW_lt hz₂]
  exact mul_lt_mul_of_pos_left
    ((negProd_strictMonoOn hn hX hW_pos hW_lt) (ha_le_μ.trans hz₁) (ha_le_μ.trans hz₂) hlt)
    (by norm_num)

end ConvexityAndCrossover

/-! ### Compact interval characterization of `eConfInterval` -/

section ConfidenceIntervalCharacterization

variable {Ω : Type*}

/-- Under `0 < n`, `0 < α < 1`, bounded observations `X k ω ∈ [a, b]`, and positive weights with
`W k ω * (b - a) < 1`, the confidence set `eConfInterval X W α n ω` is a closed bounded interval
`[l, u]` with `l ≤ u` and `eVarProcess X W l n ω = eVarProcess X W u n ω = 1 / α`. -/
theorem eConfInterval_eq_Icc {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ∃ l u : ℝ, l ≤ u ∧ eConfInterval X W α n ω = Icc l u ∧
      eVarProcess X W l n ω = 1 / α ∧ eVarProcess X W u n ω = 1 / α := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  have h0 : 0 ∈ range n := mem_range.mpr hn
  set μ := crossoverPoint X W a b n ω
  have hμ_mem := crossoverPoint_mem_Icc hn hX hW_nn hW_lt
  have hμ_val : eVarProcess X W μ n ω ≤ 1 / α :=
    crossoverPoint_mem_eConfInterval hn hα0 hα1 hX hW_nn hW_lt
  have hcont : Continuous fun z ↦ eVarProcess X W z n ω := by
    rw [show (fun z ↦ eVarProcess X W z n ω) = fun z ↦ (1 / 2 : ℝ) *
      max (∏ k ∈ range n, (1 + W k ω * (X k ω - z)))
        (∏ k ∈ range n, (1 - W k ω * (X k ω - z))) from
      funext fun z ↦ eVarProcess_def X W z n ω]
    fun_prop
  have hw0 : 0 < W 0 ω := hW_pos 0 h0
  have h2α : (1 / 2 : ℝ) * (1 + 2 / α) = 1 / 2 + 1 / α := by ring
  let zLo : ℝ := a - (2 / α) / W 0 ω
  have hzLo_le_a : zLo ≤ a := by dsimp [zLo]; linarith [div_pos (div_pos two_pos hα0) hw0]
  have hzLo_le_μ : zLo ≤ μ := hzLo_le_a.trans hμ_mem.1
  have hzLo_val : 1 / α ≤ eVarProcess X W zLo n ω := by
    rw [eVarProcess_eq_pos_of_le_crossoverPoint hn hX hW_pos hW_lt hzLo_le_μ]
    have hfac0 : 1 + 2 / α ≤ 1 + W 0 ω * (X 0 ω - zLo) := by
      have hstep : W 0 ω * (a - zLo) = 2 / α := by dsimp [zLo]; field_simp [hw0.ne']; ring
      have hdiff : W 0 ω * (a - zLo) ≤ W 0 ω * (X 0 ω - zLo) :=
        mul_le_mul_of_nonneg_left (by linarith [(hX 0 h0).1]) hw0.le
      linarith
    have hrest : 1 ≤ ∏ k ∈ (range n).erase 0, (1 + W k ω * (X k ω - zLo)) :=
      one_le_prod₀ fun k hk ↦ by
        have hk' := mem_of_mem_erase hk
        have hnn : 0 ≤ W k ω * (X k ω - zLo) :=
          mul_nonneg (hW_nn k hk') (by linarith [(hX k hk').1])
        linarith
    have hprod_ge : 1 + 2 / α ≤ ∏ k ∈ range n, (1 + W k ω * (X k ω - zLo)) := by
      rw [← mul_prod_erase (range n) _ h0]
      have hmul : (1 + W 0 ω * (X 0 ω - zLo)) * 1 ≤
          (1 + W 0 ω * (X 0 ω - zLo)) * ∏ k ∈ (range n).erase 0, (1 + W k ω * (X k ω - zLo)) :=
        mul_le_mul_of_nonneg_left hrest (by have := div_pos two_pos hα0; linarith)
      linarith
    linarith [mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  obtain ⟨l, hl_mem, hl_eq⟩ :=
    intermediate_value_Icc' hzLo_le_μ hcont.continuousOn ⟨hμ_val, hzLo_val⟩
  let zHi : ℝ := b + (2 / α) / W 0 ω
  have hb_le_zHi : b ≤ zHi := by dsimp [zHi]; linarith [div_pos (div_pos two_pos hα0) hw0]
  have hμ_le_zHi : μ ≤ zHi := hμ_mem.2.trans hb_le_zHi
  have hzHi_val : 1 / α ≤ eVarProcess X W zHi n ω := by
    rw [eVarProcess_eq_neg_of_ge_crossoverPoint hn hX hW_pos hW_lt hμ_le_zHi]
    have hfac0 : 1 + 2 / α ≤ 1 - W 0 ω * (X 0 ω - zHi) := by
      have hstep : W 0 ω * (zHi - b) = 2 / α := by dsimp [zHi]; field_simp [hw0.ne']; ring
      have hdiff : W 0 ω * (zHi - b) ≤ W 0 ω * (zHi - X 0 ω) :=
        mul_le_mul_of_nonneg_left (by linarith [(hX 0 h0).2]) hw0.le
      linarith
    have hrest : 1 ≤ ∏ k ∈ (range n).erase 0, (1 - W k ω * (X k ω - zHi)) :=
      one_le_prod₀ fun k hk ↦ by
        have hk' := mem_of_mem_erase hk
        have hnn : 0 ≤ W k ω * (zHi - X k ω) :=
          mul_nonneg (hW_nn k hk') (by linarith [(hX k hk').2])
        linarith
    have hprod_ge : 1 + 2 / α ≤ ∏ k ∈ range n, (1 - W k ω * (X k ω - zHi)) := by
      rw [← mul_prod_erase (range n) _ h0]
      have hmul : (1 - W 0 ω * (X 0 ω - zHi)) * 1 ≤
          (1 - W 0 ω * (X 0 ω - zHi)) * ∏ k ∈ (range n).erase 0, (1 - W k ω * (X k ω - zHi)) :=
        mul_le_mul_of_nonneg_left hrest (by have := div_pos two_pos hα0; linarith)
      linarith
    linarith [mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    intermediate_value_Icc hμ_le_zHi hcont.continuousOn ⟨hμ_val, hzHi_val⟩
  have hanti := strictAntiOn_eVarProcess_Iic_crossoverPoint hn hX hW_pos hW_lt
  have hmono := strictMonoOn_eVarProcess_Ici_crossoverPoint hn hX hW_pos hW_lt
  refine ⟨l, u, hl_mem.2.trans hu_mem.1, ?_, hl_eq, hu_eq⟩
  ext z; rw [mem_eConfInterval_iff, Set.mem_Icc]
  refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun ⟨hlz, hzu⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt; linarith [hanti (hlt.le.trans hl_mem.2) hl_mem.2 hlt]
  · by_contra hlt; push Not at hlt; linarith [hmono hu_mem.1 (hu_mem.1.trans hlt.le) hlt]
  · rcases le_total z μ with hzμ | hμz
    · rw [← hl_eq]; exact hanti.antitoneOn hl_mem.2 hzμ hlz
    · rw [← hu_eq]; exact hmono.monotoneOn hμz hu_mem.1 hzu

/-- `eConfInterval X W α n ω` equals `Icc (ciLower ...) (ciUpper ...)`. -/
theorem eConfInterval_eq_Icc_ciLower_ciUpper {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    eConfInterval X W α n ω =
      Icc (ciLower (eConfInterval X W α n ω)) (ciUpper (eConfInterval X W α n ω)) := by
  obtain ⟨l, u, hlu, heq, _, _⟩ := eConfInterval_eq_Icc hn hα0 hα1 hX hW_pos hW_lt
  rw [heq, ciLower_Icc hlu, ciUpper_Icc hlu]

/-- Lower endpoint of `eConfInterval` is at most the upper endpoint. -/
theorem ciLower_eConfInterval_le_ciUpper {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ciLower (eConfInterval X W α n ω) ≤ ciUpper (eConfInterval X W α n ω) := by
  obtain ⟨l, u, hlu, heq, _, _⟩ := eConfInterval_eq_Icc hn hα0 hα1 hX hW_pos hW_lt
  rw [heq, ciLower_Icc hlu, ciUpper_Icc hlu]; exact hlu

/-- At the lower endpoint of `eConfInterval`, `eVarProcess` equals `1 / α`. -/
theorem eVarProcess_ciLower_eq {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    eVarProcess X W (ciLower (eConfInterval X W α n ω)) n ω = 1 / α := by
  obtain ⟨l, u, hlu, heq, hl, _⟩ := eConfInterval_eq_Icc hn hα0 hα1 hX hW_pos hW_lt
  rw [heq, ciLower_Icc hlu]; exact hl

/-- At the upper endpoint of `eConfInterval`, `eVarProcess` equals `1 / α`. -/
theorem eVarProcess_ciUpper_eq {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    eVarProcess X W (ciUpper (eConfInterval X W α n ω)) n ω = 1 / α := by
  obtain ⟨l, u, hlu, heq, _, hu⟩ := eConfInterval_eq_Icc hn hα0 hα1 hX hW_pos hW_lt
  rw [heq, ciUpper_Icc hlu]; exact hu

/-- `ciLower (eConfInterval X W α n ω) ≤ crossoverPoint X W a b n ω`. -/
theorem ciLower_eConfInterval_le_crossoverPoint {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ciLower (eConfInterval X W α n ω) ≤ crossoverPoint X W a b n ω := by
  have hmem := crossoverPoint_mem_eConfInterval hn hα0 hα1 hX (fun k hk ↦ (hW_pos k hk).le) hW_lt
  rw [eConfInterval_eq_Icc_ciLower_ciUpper hn hα0 hα1 hX hW_pos hW_lt] at hmem; exact hmem.1

/-- `crossoverPoint X W a b n ω ≤ ciUpper (eConfInterval X W α n ω)`. -/
theorem crossoverPoint_le_ciUpper_eConfInterval {X W : ℕ → Ω → ℝ} {a b α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    crossoverPoint X W a b n ω ≤ ciUpper (eConfInterval X W α n ω) := by
  have hmem := crossoverPoint_mem_eConfInterval hn hα0 hα1 hX (fun k hk ↦ (hW_pos k hk).le) hW_lt
  rw [eConfInterval_eq_Icc_ciLower_ciUpper hn hα0 hα1 hX hW_pos hW_lt] at hmem; exact hmem.2

end ConfidenceIntervalCharacterization

/-! ### Derivative bounds and MVT increment inequalities (Lemma 13) -/

section DerivativeBounds

variable {Ω : Type*}

/-- Derivative of `z ↦ Real.log (eVarProcess X W z n ω)` for `z > crossoverPoint X W a b n ω`. -/
theorem hasDerivAt_log_eVarProcess_of_gt_crossoverPoint {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hW_pos : ∀ k ∈ range n, 0 < W k ω) (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz : crossoverPoint X W a b n ω < z) :
    HasDerivAt (fun t ↦ Real.log (eVarProcess X W t n ω))
      (∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z))) z := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  have ha_le_μ := (crossoverPoint_mem_Icc hn hX hW_nn hW_lt).1
  have ha_lt_z : a < z := ha_le_μ.trans_lt hz
  have hterm : ∀ k ∈ range n,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 - W k ω * (X k ω - t)))
        (W k ω / (1 - W k ω * (X k ω - z))) z := by
    intro k hk
    have hpos := one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) ha_lt_z.le
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - W k ω * (X k ω - t)) (W k ω) z := by
      have hid : HasDerivAt (fun t : ℝ ↦ X k ω - t) (-1) z := (hasDerivAt_id z).const_sub (X k ω)
      simpa using (hid.const_mul (W k ω)).const_sub 1
    simpa [div_eq_mul_inv] using hlin.log hpos.ne'
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ range n, Real.log (1 - W k ω * (X k ω - t)) - Real.log 2)
      (∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z))) z :=
    (HasDerivAt.fun_sum hterm).sub_const (Real.log 2)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hz] with t ht
  have ha_lt_t : a < t := ha_le_μ.trans_lt ht
  have hpos_k : ∀ k ∈ range n, 0 < 1 - W k ω * (X k ω - t) := fun k hk ↦
    one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) ha_lt_t.le
  rw [eVarProcess_eq_neg_of_ge_crossoverPoint hn hX hW_pos hW_lt ht.le,
    one_div, Real.log_mul (by positivity) (prod_pos hpos_k).ne', Real.log_inv,
    Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
  ring

/-- Derivative of `z ↦ Real.log (eVarProcess X W z n ω)` for `z < crossoverPoint X W a b n ω`. -/
theorem hasDerivAt_log_eVarProcess_of_lt_crossoverPoint {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hW_pos : ∀ k ∈ range n, 0 < W k ω) (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz : z < crossoverPoint X W a b n ω) :
    HasDerivAt (fun t ↦ Real.log (eVarProcess X W t n ω))
      (- ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z))) z := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  have hμ_le_b := (crossoverPoint_mem_Icc hn hX hW_nn hW_lt).2
  have hz_lt_b : z < b := hz.trans_le hμ_le_b
  have hterm : ∀ k ∈ range n,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + W k ω * (X k ω - t)))
        (-(W k ω / (1 + W k ω * (X k ω - z)))) z := by
    intro k hk
    have hpos := one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz_lt_b.le
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + W k ω * (X k ω - t)) (-W k ω) z := by
      have hid : HasDerivAt (fun t : ℝ ↦ X k ω - t) (-1) z := (hasDerivAt_id z).const_sub (X k ω)
      simpa using (hid.const_mul (W k ω)).const_add 1
    convert hlin.log hpos.ne' using 1
    ring
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ range n, Real.log (1 + W k ω * (X k ω - t)) - Real.log 2)
      (- ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z))) z := by
    convert (HasDerivAt.fun_sum hterm).sub_const (Real.log 2) using 1
    simp [sum_neg_distrib]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hz] with t ht
  have ht_lt_b : t < b := ht.trans_le hμ_le_b
  have hpos_k : ∀ k ∈ range n, 0 < 1 + W k ω * (X k ω - t) := fun k hk ↦
    one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) ht_lt_b.le
  rw [eVarProcess_eq_pos_of_le_crossoverPoint hn hX hW_pos hW_lt ht.le,
    one_div, Real.log_mul (by positivity) (prod_pos hpos_k).ne', Real.log_inv,
    Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
  ring

private lemma sum_div_one_add_le_upper {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ≤ b) :
    ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z)) ≤
      ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  refine sum_le_sum fun k hk ↦ ?_
  have hpos_den : 0 < 1 - W k ω * (b - a) := by linarith [hW_lt k hk]
  have hle_den : 1 - W k ω * (b - a) ≤ 1 + W k ω * (X k ω - z) := by
    linarith [mul_sub_le_mul_sub_of_le (hX k hk) (hW_nn k hk) hz]
  exact div_le_div_of_nonneg_left (hW_nn k hk) hpos_den hle_den

private lemma sum_div_one_add_ge_lower {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ∈ Icc a b) :
    ∑ k ∈ range n, W k ω / (1 + W k ω * (b - a)) ≤
      ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z)) := by
  refine sum_le_sum fun k hk ↦ ?_
  have hpos := one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz.2
  have hle_den : 1 + W k ω * (X k ω - z) ≤ 1 + W k ω * (b - a) := by
    linarith [mul_sub_le_mul_sub_of_ge (hX k hk) (hW_nn k hk) hz.1]
  exact div_le_div_of_nonneg_left (hW_nn k hk) hpos hle_den

private lemma sum_div_one_sub_le_upper {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : a ≤ z) :
    ∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z)) ≤
      ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  refine sum_le_sum fun k hk ↦ ?_
  have hpos_den : 0 < 1 - W k ω * (b - a) := by linarith [hW_lt k hk]
  have hle_den : 1 - W k ω * (b - a) ≤ 1 - W k ω * (X k ω - z) := by
    linarith [mul_sub_le_mul_sub_of_ge (hX k hk) (hW_nn k hk) hz]
  exact div_le_div_of_nonneg_left (hW_nn k hk) hpos_den hle_den

private lemma sum_div_one_sub_ge_lower {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_nn : ∀ k ∈ range n, 0 ≤ W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ∈ Icc a b) :
    ∑ k ∈ range n, W k ω / (1 + W k ω * (b - a)) ≤
      ∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z)) := by
  refine sum_le_sum fun k hk ↦ ?_
  have hpos := one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz.1
  have hle_den : 1 - W k ω * (X k ω - z) ≤ 1 + W k ω * (b - a) := by
    linarith [mul_sub_le_mul_sub_of_le (hX k hk) (hW_nn k hk) hz.2]
  exact div_le_div_of_nonneg_left (hW_nn k hk) hpos hle_den

/-- **Lemma 13 (`lem:bound_deriv`)**: for `z ∈ [a, b]` with `z ≠ crossoverPoint X W a b n ω`,
`z ↦ Real.log (eVarProcess X W z n ω)` is differentiable with derivative magnitude bounded by
`∑ W_k / (1 + W_k (b - a)) ≤ |d| ≤ ∑ W_k / (1 - W_k (b - a))`. -/
theorem abs_deriv_log_eVarProcess_bounds {X W : ℕ → Ω → ℝ} {a b z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz : z ∈ Icc a b)
    (hz_ne : z ≠ crossoverPoint X W a b n ω) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ Real.log (eVarProcess X W t n ω)) d z ∧
      ∑ k ∈ range n, W k ω / (1 + W k ω * (b - a)) ≤ |d| ∧
      |d| ≤ ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  rcases lt_or_gt_of_ne hz_ne with hlt | hgt
  · have hnn : 0 ≤ ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z)) := sum_nonneg fun k hk ↦
      div_nonneg (hW_nn k hk) (one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz.2).le
    refine ⟨- ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z)),
      hasDerivAt_log_eVarProcess_of_lt_crossoverPoint hn hX hW_pos hW_lt hlt, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg hnn]
      exact sum_div_one_add_ge_lower hX hW_nn hW_lt hz
    · rw [abs_neg, abs_of_nonneg hnn]
      exact sum_div_one_add_le_upper hX hW_nn hW_lt hz.2
  · have hnn : 0 ≤ ∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z)) := sum_nonneg fun k hk ↦
      div_nonneg (hW_nn k hk) (one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) hz.1).le
    refine ⟨∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z)),
      hasDerivAt_log_eVarProcess_of_gt_crossoverPoint hn hX hW_pos hW_lt hgt, ?_, ?_⟩
    · rw [abs_of_nonneg hnn]
      exact sum_div_one_sub_ge_lower hX hW_nn hW_lt hz
    · rw [abs_of_nonneg hnn]
      exact sum_div_one_sub_le_upper hX hW_nn hW_lt hz.1

private lemma continuousOn_log_sum_sub {s : Set ℝ} {n : ℕ} (f : ℕ → ℝ → ℝ)
    (hf_cont : ∀ k ∈ range n, ContinuousOn (f k) s)
    (hf_pos : ∀ k ∈ range n, ∀ t ∈ s, 0 < f k t) :
    ContinuousOn (fun t ↦ ∑ k ∈ range n, Real.log (f k t) - Real.log 2) s := by
  refine ContinuousOn.sub ?_ continuousOn_const
  have hsum_eq : (fun t ↦ ∑ k ∈ range n, Real.log (f k t)) =
      ∑ k ∈ range n, fun t ↦ Real.log (f k t) := by ext t; simp
  rw [hsum_eq]
  exact Finset.sum_induction _ (fun g ↦ ContinuousOn g s)
    (fun _ _ ha hb ↦ ha.add hb) continuousOn_const
    fun k hk ↦ ContinuousOn.log (hf_cont k hk) fun t ht ↦ (hf_pos k hk t ht).ne'

private lemma continuousOn_log_eVarProcess_Ici_crossover {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hW_pos : ∀ k ∈ range n, 0 < W k ω) (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ContinuousOn (fun t ↦ Real.log (eVarProcess X W t n ω)) (Ici (crossoverPoint X W a b n ω)) := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  have ha_le_μ := (crossoverPoint_mem_Icc hn hX hW_nn hW_lt).1
  refine ContinuousOn.congr
    (continuousOn_log_sum_sub (fun k t ↦ 1 - W k ω * (X k ω - t)) (fun _ _ ↦ by fun_prop)
      fun k hk t ht ↦ one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) (ha_le_μ.trans ht))
    fun t ht ↦ ?_
  have hpos_k : ∀ k ∈ range n, 0 < 1 - W k ω * (X k ω - t) := fun k hk ↦
    one_sub_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) (ha_le_μ.trans ht)
  rw [eVarProcess_eq_neg_of_ge_crossoverPoint hn hX hW_pos hW_lt ht,
    one_div, Real.log_mul (by positivity) (prod_pos hpos_k).ne', Real.log_inv,
    Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
  ring

private lemma continuousOn_log_eVarProcess_Iic_crossover {X W : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hW_pos : ∀ k ∈ range n, 0 < W k ω) (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) :
    ContinuousOn (fun t ↦ Real.log (eVarProcess X W t n ω)) (Iic (crossoverPoint X W a b n ω)) := by
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  have hμ_le_b := (crossoverPoint_mem_Icc hn hX hW_nn hW_lt).2
  refine ContinuousOn.congr
    (continuousOn_log_sum_sub (fun k t ↦ 1 + W k ω * (X k ω - t)) (fun _ _ ↦ by fun_prop)
      fun k hk t ht ↦ one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) (ht.trans hμ_le_b))
    fun t ht ↦ ?_
  have hpos_k : ∀ k ∈ range n, 0 < 1 + W k ω * (X k ω - t) := fun k hk ↦
    one_add_mul_sub_pos (hX k hk) (hW_nn k hk) (hW_lt k hk) (ht.trans hμ_le_b)
  rw [eVarProcess_eq_pos_of_le_crossoverPoint hn hX hW_pos hW_lt ht,
    one_div, Real.log_mul (by positivity) (prod_pos hpos_k).ne', Real.log_inv,
    Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
  ring

private lemma exists_deriv_eq_slope_Ici_crossover {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hW_pos : ∀ k ∈ range n, 0 < W k ω) (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz₁ : crossoverPoint X W a b n ω ≤ z₁) (hlt : z₁ < z₂) :
    ∃ ξ ∈ Ioo z₁ z₂,
      Real.log (eVarProcess X W z₂ n ω) - Real.log (eVarProcess X W z₁ n ω) =
        (∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - ξ))) * (z₂ - z₁) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.log (eVarProcess X W t n ω)) _
    hlt ((continuousOn_log_eVarProcess_Ici_crossover hn hX hW_pos hW_lt).mono
      (fun _ ht ↦ hz₁.trans ht.1))
    fun _ ht ↦ hasDerivAt_log_eVarProcess_of_gt_crossoverPoint hn hX hW_pos hW_lt
      (hz₁.trans_lt ht.1)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; exact ⟨ξ, hξ, hslope.symm⟩

private lemma exists_deriv_eq_slope_Iic_crossover {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hW_pos : ∀ k ∈ range n, 0 < W k ω) (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hlt : z₁ < z₂) (hz₂ : z₂ ≤ crossoverPoint X W a b n ω) :
    ∃ ξ ∈ Ioo z₁ z₂,
      Real.log (eVarProcess X W z₁ n ω) - Real.log (eVarProcess X W z₂ n ω) =
        (∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - ξ))) * (z₂ - z₁) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.log (eVarProcess X W t n ω)) _
    hlt ((continuousOn_log_eVarProcess_Iic_crossover hn hX hW_pos hW_lt).mono
      (fun _ ht ↦ ht.2.trans hz₂))
    fun _ ht ↦ hasDerivAt_log_eVarProcess_of_lt_crossoverPoint hn hX hW_pos hW_lt
      (ht.2.trans_le hz₂)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; exact ⟨ξ, hξ, by linarith⟩

/-- Lower increment bound via MVT for `crossoverPoint ≤ z₁ ≤ z₂ ≤ b`. -/
theorem log_eVarProcess_sub_ge_of_ge_crossover {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz₁ : crossoverPoint X W a b n ω ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ b) :
    (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 + W k ω * (b - a)) ≤
      Real.log (eVarProcess X W z₂ n ω) - Real.log (eVarProcess X W z₁ n ω) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Ici_crossover hn hX hW_pos hW_lt hz₁ hlt
  rw [hslope, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_div_one_sub_ge_lower hX hW_nn hW_lt
    ⟨(crossoverPoint_mem_Icc hn hX hW_nn hW_lt).1.trans (hz₁.trans hξ.1.le), hξ.2.le.trans hz₂⟩)
    (sub_pos.mpr hlt).le

/-- Upper increment bound via MVT for `crossoverPoint ≤ z₁ ≤ z₂` (valid even when `z₂ > b`). -/
theorem log_eVarProcess_sub_le_of_ge_crossover {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz₁ : crossoverPoint X W a b n ω ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    Real.log (eVarProcess X W z₂ n ω) - Real.log (eVarProcess X W z₁ n ω) ≤
      (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Ici_crossover hn hX hW_pos hW_lt hz₁ hlt
  rw [hslope, mul_comm]
  exact mul_le_mul_of_nonneg_left (sum_div_one_sub_le_upper hX hW_nn hW_lt
    ((crossoverPoint_mem_Icc hn hX hW_nn hW_lt).1.trans (hz₁.trans hξ.1.le)))
    (sub_pos.mpr hlt).le

/-- Lower increment bound via MVT for `a ≤ z₁ ≤ z₂ ≤ crossoverPoint`. -/
theorem log_eVarProcess_sub_ge_of_le_crossover {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz₁ : a ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ crossoverPoint X W a b n ω) :
    (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 + W k ω * (b - a)) ≤
      Real.log (eVarProcess X W z₁ n ω) - Real.log (eVarProcess X W z₂ n ω) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Iic_crossover hn hX hW_pos hW_lt hlt hz₂
  rw [hslope, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_div_one_add_ge_lower hX hW_nn hW_lt
    ⟨hz₁.trans hξ.1.le, hξ.2.le.trans (hz₂.trans (crossoverPoint_mem_Icc hn hX hW_nn hW_lt).2)⟩)
    (sub_pos.mpr hlt).le

/-- Upper increment bound via MVT for `z₁ ≤ z₂ ≤ crossoverPoint` (valid even when `z₁ < a`). -/
theorem log_eVarProcess_sub_le_of_le_crossover {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1)
    (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ crossoverPoint X W a b n ω) :
    Real.log (eVarProcess X W z₁ n ω) - Real.log (eVarProcess X W z₂ n ω) ≤
      (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope_Iic_crossover hn hX hW_pos hW_lt hlt hz₂
  rw [hslope, mul_comm]
  exact mul_le_mul_of_nonneg_left (sum_div_one_add_le_upper hX hW_nn hW_lt
    (hξ.2.le.trans (hz₂.trans (crossoverPoint_mem_Icc hn hX hW_nn hW_lt).2)))
    (sub_pos.mpr hlt).le

end DerivativeBounds

/-! ### Fixed-weight confidence interval width bound (Lemma 4 & Eq. (4)) -/

section LengthBounds

variable {Ω : Type*}

/-- Empirical mean of observations in `[a, b]` lies in `[a, b]`. -/
theorem empMean_mem_Icc {X : ℕ → Ω → ℝ} {a b : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) :
    empMean X n ω ∈ Icc a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empMean_def, Set.mem_Icc, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
  refine ⟨?_, ?_⟩
  · calc a * (n : ℝ) = ∑ _k ∈ range n, a := by simp [mul_comm]
      _ ≤ ∑ k ∈ range n, X k ω := sum_le_sum fun k hk ↦ (hX k hk).1
  · calc ∑ k ∈ range n, X k ω ≤ ∑ _k ∈ range n, b := sum_le_sum fun k hk ↦ (hX k hk).2
      _ = b * (n : ℝ) := by simp [mul_comm]

/-- Under constant weights `w > 0` with `w * (b - a) < 1`, the empirical mean `empMean X n ω`
always belongs to `eConfInterval X (fun _ _ ↦ w) α n ω` for `0 < α < 1`. -/
theorem empMean_mem_eConfInterval_const {X : ℕ → Ω → ℝ} {a b w α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) (hw_pos : 0 < w) (hw_lt : w * (b - a) < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) :
    empMean X n ω ∈ eConfInterval X (fun _ _ ↦ w) α n ω := by
  set μhat := empMean X n ω
  have hμ_mem := empMean_mem_Icc hn hX
  let Wc : ℕ → Ω → ℝ := fun _ _ ↦ w
  obtain ⟨hp_pos, hn_pos, _⟩ := eVarProcess_pos_of_mem_Icc (W := Wc) hX
    (fun _ _ ↦ hw_pos.le) (fun _ _ ↦ hw_lt) hμ_mem
  dsimp only [Wc] at hp_pos hn_pos
  have hsum_zero : ∑ k ∈ range n, (X k ω - μhat) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, μhat, empMean_def]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]
  have hp_le : ∏ k ∈ range n, (1 + w * (X k ω - μhat)) ≤ 1 := by
    rw [← Real.log_nonpos_iff hp_pos.le]
    have hpos_k : ∀ k ∈ range n, 0 < 1 + w * (X k ω - μhat) := fun k hk ↦
      one_add_mul_sub_pos (hX k hk) hw_pos.le hw_lt hμ_mem.2
    rw [Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
    calc ∑ k ∈ range n, Real.log (1 + w * (X k ω - μhat))
        ≤ ∑ k ∈ range n, w * (X k ω - μhat) := sum_le_sum fun k hk ↦ by
            linarith [Real.log_le_sub_one_of_pos (hpos_k k hk)]
      _ = 0 := by rw [← mul_sum, hsum_zero, mul_zero]
  have hn_le : ∏ k ∈ range n, (1 - w * (X k ω - μhat)) ≤ 1 := by
    rw [← Real.log_nonpos_iff hn_pos.le]
    have hpos_k : ∀ k ∈ range n, 0 < 1 - w * (X k ω - μhat) := fun k hk ↦
      one_sub_mul_sub_pos (hX k hk) hw_pos.le hw_lt hμ_mem.1
    rw [Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
    calc ∑ k ∈ range n, Real.log (1 - w * (X k ω - μhat))
        ≤ ∑ k ∈ range n, (-w * (X k ω - μhat)) := sum_le_sum fun k hk ↦ by
            linarith [Real.log_le_sub_one_of_pos (hpos_k k hk)]
      _ = 0 := by rw [← mul_sum, hsum_zero, mul_zero]
  rw [mem_eConfInterval_iff, eVarProcess_def]
  have h1 : (1 / 2 : ℝ) ≤ 1 / α := by rw [div_le_div_iff₀ (by norm_num) hα0]; linarith
  have hmax : max (∏ k ∈ range n, (1 + w * (X k ω - μhat)))
      (∏ k ∈ range n, (1 - w * (X k ω - μhat))) ≤ 1 := max_le hp_le hn_le
  linarith

private lemma exists_pos_of_sum_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hsum : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra h; push Not at h; linarith [sum_nonpos h]

private lemma notMem_eConfInterval_const_of_signed_quad_ge {X : ℕ → Ω → ℝ} {a b w α z s : ℝ}
    {n : ℕ} {ω : Ω} (hn : 0 < n) (hw_pos : 0 < w) (hw_lt : w * (b - a) < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hs2 : s ^ 2 = 1)
    (hs_diff : 0 < s * (empMean X n ω - z))
    (hs_bound : ∀ k ∈ range n, -(w * (b - a)) ≤ s * w * (X k ω - z))
    (hs_prod : ∏ k ∈ range n, (1 + s * w * (X k ω - z)) ≤ 2 / α)
    (hge : let v := w ^ 2 / (1 - w * (b - a))
      Real.log (2 / α) ≤ (n : ℝ) * w * (s * (empMean X n ω - z)) -
        (n : ℝ) * v / 2 * (empVar X n ω + (s * (empMean X n ω - z)) ^ 2)) : False := by
  dsimp only at hge
  set v := w ^ 2 / (1 - w * (b - a))
  set μhat := empMean X n ω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hc_nn : 0 ≤ w * (b - a) := by
    have h0 := hX 0 (mem_range.mpr hn)
    exact mul_nonneg hw_pos.le (sub_nonneg.mpr (h0.1.trans h0.2))
  have h1mc : 0 < 1 - w * (b - a) := by linarith
  have hpos_k : ∀ k ∈ range n, 0 < 1 + s * w * (X k ω - z) := fun k hk ↦ by
    linarith [hs_bound k hk, hw_lt]
  have hlog_le : ∑ k ∈ range n, Real.log (1 + s * w * (X k ω - z)) ≤ Real.log (2 / α) := by
    rw [← Real.log_prod fun k hk ↦ (hpos_k k hk).ne']
    exact Real.log_le_log (prod_pos hpos_k) hs_prod
  have hsum_diff : ∑ k ∈ range n, (X k ω - z) = (n : ℝ) * (μhat - z) := by
    simp [sum_sub_distrib, mul_comm, μhat, empMean_def, mul_sub, mul_div_cancel₀ _ hn_ne]
  have hsum_sq : ∑ k ∈ range n, (X k ω - z) ^ 2 =
      (n : ℝ) * empVar X n ω + (n : ℝ) * (z - μhat) ^ 2 := by
    rw [sum_sq_sub_eq_sum_sq_empMean_add, empVar_def, mul_div_cancel₀ _ hn_ne]
  have h1 : ∑ k ∈ range n, s * w * (X k ω - z) = (n : ℝ) * w * (s * (μhat - z)) := by
    simp_rw [mul_assoc]; rw [← mul_sum, ← mul_sum, hsum_diff]; ring
  have hsum_y_pos : 0 < ∑ k ∈ range n, s * w * (X k ω - z) := by
    rw [h1]; exact mul_pos (mul_pos hn_pos hw_pos) hs_diff
  obtain ⟨k₀, hk₀, hy₀⟩ := exists_pos_of_sum_pos (range n) _ hsum_y_pos
  have hterm_eq : ∀ k, (s * w * (X k ω - z)) ^ 2 / (2 * (1 - w * (b - a))) =
      (v / 2) * (s * (X k ω - z)) ^ 2 := by
    intro k; dsimp [v]; field_simp [h1mc.ne']
  have hlt_sum : ∑ k ∈ range n, (s * w * (X k ω - z) - (v / 2) * (s * (X k ω - z)) ^ 2) <
      ∑ k ∈ range n, Real.log (1 + s * w * (X k ω - z)) := by
    refine sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
    · have h := log_one_add_ge_sub_sq_div (hs_bound k hk) hc_nn hw_lt; rw [hterm_eq] at h; exact h
    · have h := log_one_add_gt_sub_sq_div hy₀ hc_nn hw_lt; rw [hterm_eq] at h; exact h
  have h2 : ∑ k ∈ range n, (s * (X k ω - z)) ^ 2 =
      (n : ℝ) * empVar X n ω + (n : ℝ) * (s * (μhat - z)) ^ 2 := by
    simp_rw [mul_pow]; rw [← mul_sum, hsum_sq]
    linear_combination ((n : ℝ) * empVar X n ω) * hs2
  have hquad_eq : ∑ k ∈ range n, (s * w * (X k ω - z) - (v / 2) * (s * (X k ω - z)) ^ 2) =
      (n : ℝ) * w * (s * (μhat - z)) - (n : ℝ) * v / 2 * (empVar X n ω + (s * (μhat - z)) ^ 2) := by
    rw [sum_sub_distrib, h1, ← mul_sum, h2]; ring
  linarith

private lemma notMem_eConfInterval_const_of_quad_ge {X : ℕ → Ω → ℝ} {a b w α z : ℝ} {n : ℕ}
    {ω : Ω} (hn : 0 < n) (hw_pos : 0 < w) (hw_lt : w * (b - a) < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hz_ne : z ≠ empMean X n ω)
    (hge : let v := w ^ 2 / (1 - w * (b - a))
      Real.log (2 / α) ≤ (n : ℝ) * w * |z - empMean X n ω| -
        (n : ℝ) * v / 2 * (empVar X n ω + (z - empMean X n ω) ^ 2)) :
    z ∉ eConfInterval X (fun _ _ ↦ w) α n ω := by
  intro hz_in
  dsimp only at hge
  set μhat := empMean X n ω
  have hμ_mem := empMean_mem_Icc hn hX
  rw [mem_eConfInterval_iff, eVarProcess_def] at hz_in
  have hmax_le : max (∏ k ∈ range n, (1 + w * (X k ω - z)))
      (∏ k ∈ range n, (1 - w * (X k ω - z))) ≤ 2 / α := by
    have h2 : 2 / α = 2 * (1 / α) := by ring
    linarith
  rcases lt_or_gt_of_ne hz_ne with hzμ | hμz
  · refine notMem_eConfInterval_const_of_signed_quad_ge (s := 1) hn hw_pos hw_lt hX (by norm_num)
      (by rw [one_mul]; exact sub_pos.mpr hzμ)
      (fun k hk ↦ by
        have h := mul_sub_le_mul_sub_of_le (hX k hk) hw_pos.le (hzμ.le.trans hμ_mem.2)
        linarith)
      (by simpa using (le_max_left _ _).trans hmax_le) ?_
    have habs : |z - μhat| = 1 * (μhat - z) := by rw [abs_of_neg (sub_neg.mpr hzμ)]; ring
    have hsq : (z - μhat) ^ 2 = (1 * (μhat - z)) ^ 2 := by ring
    change Real.log (2 / α) ≤ (n : ℝ) * w * |z - μhat| -
      (n : ℝ) * (w ^ 2 / (1 - w * (b - a))) / 2 * (empVar X n ω + (z - μhat) ^ 2) at hge
    rw [habs, hsq] at hge; exact hge
  · refine notMem_eConfInterval_const_of_signed_quad_ge (s := -1) hn hw_pos hw_lt hX (by norm_num)
      (by change 0 < -1 * (μhat - z); linarith [sub_pos.mpr hμz])
      (fun k hk ↦ by
        have h := mul_sub_le_mul_sub_of_ge (hX k hk) hw_pos.le (hμ_mem.1.trans hμz.le)
        change -(w * (b - a)) ≤ -1 * w * (X k ω - z); linarith)
      (by
        have hprod : ∏ k ∈ range n, (1 + -1 * w * (X k ω - z)) =
            ∏ k ∈ range n, (1 - w * (X k ω - z)) := prod_congr rfl fun _ _ ↦ by ring
        rw [hprod]; exact (le_max_right _ _).trans hmax_le) ?_
    have habs : |z - μhat| = -1 * (μhat - z) := by rw [abs_of_pos (sub_pos.mpr hμz)]; ring
    have hsq : (z - μhat) ^ 2 = (-1 * (μhat - z)) ^ 2 := by ring
    change Real.log (2 / α) ≤ (n : ℝ) * w * |z - μhat| -
      (n : ℝ) * (w ^ 2 / (1 - w * (b - a))) / 2 * (empVar X n ω + (z - μhat) ^ 2) at hge
    rw [habs, hsq] at hge; exact hge

/-- **Lemma 4 (`lem:length`)**: upper bound on the length `ciLength (eConfInterval X W α n ω)`
for constant weights `W t ω = w`. -/
theorem ciLength_const_weight_le {X : ℕ → Ω → ℝ} {a b w α : ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) (hw_pos : 0 < w) (hw_lt : w * (b - a) < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hdisc : let v := w ^ 2 / (1 - w * (b - a))
      2 * v * ((n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α)) ≤ (n : ℝ) * w ^ 2) :
    let v := w ^ 2 / (1 - w * (b - a))
    ciLength (eConfInterval X (fun _ _ ↦ w) α n ω) ≤
      2 * ((n : ℝ) * w - Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
        2 * (n : ℝ) * v * ((n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α)))) /
        ((n : ℝ) * v) := by
  intro v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < v := div_pos (sq_pos_of_pos hw_pos) (by linarith)
  have hA_pos : 0 < (n : ℝ) * v := mul_pos hn_pos hv_pos
  let Wc : ℕ → Ω → ℝ := fun _ _ ↦ w
  obtain ⟨l, u, hlu, heq, _, _⟩ := eConfInterval_eq_Icc (W := Wc) hn hα0 hα1 hX
    (fun _ _ ↦ hw_pos) (fun _ _ ↦ hw_lt)
  set μhat := empMean X n ω
  have hμ_in : μhat ∈ Icc l u := by
    rw [← heq]; exact empMean_mem_eConfInterval_const hn hα0 hα1 hw_pos hw_lt hX
  let A : ℝ := (n : ℝ) * v
  let B : ℝ := (n : ℝ) * w
  let C : ℝ := (n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α)
  let D : ℝ := B ^ 2 - 2 * A * C
  have hB_pos : 0 < B := mul_pos hn_pos hw_pos
  have hvar_nn : 0 ≤ empVar X n ω := by
    rw [empVar_def]; exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hD_nonneg : 0 ≤ D := by
    have hmul := mul_le_mul_of_nonneg_left hdisc hn_pos.le
    dsimp [D, A, B, C]
    linarith [show (n : ℝ) * ((n : ℝ) * w ^ 2) = ((n : ℝ) * w) ^ 2 by ring,
      show (n : ℝ) * (2 * v * C) = 2 * ((n : ℝ) * v) * C by ring]
  have hsqrt_lt_B : Real.sqrt D < B := by
    rw [← Real.sqrt_sq hB_pos.le]
    refine Real.sqrt_lt_sqrt hD_nonneg ?_
    dsimp [D]; linarith [mul_pos hA_pos hC_pos]
  let r : ℝ := (B - Real.sqrt D) / A
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hsqrt_lt_B) hA_pos
  have hquad_r : Real.log (2 / α) ≤ B * r - A / 2 * (empVar X n ω + r ^ 2) := by
    have hAr : A * r = B - Real.sqrt D := mul_div_cancel₀ _ hA_pos.ne'
    have h2A : 2 * A * (B * r - A / 2 * r ^ 2) = 2 * A * C := by
      calc 2 * A * (B * r - A / 2 * r ^ 2) = 2 * B * (A * r) - (A * r) ^ 2 := by ring
        _ = 2 * B * (B - Real.sqrt D) - (B - Real.sqrt D) ^ 2 := by rw [hAr]
        _ = B ^ 2 - Real.sqrt D ^ 2 := by ring
        _ = B ^ 2 - D := by rw [Real.sq_sqrt hD_nonneg]
        _ = 2 * A * C := by dsimp [D]; ring
    have hval : B * r - A / 2 * r ^ 2 = C :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hA_pos.ne') h2A
    have hC_eq : C - A / 2 * empVar X n ω = Real.log (2 / α) := by dsimp [C, A]; ring
    linarith
  have hu_lt : u < μhat + r := by
    by_contra hle; push Not at hle
    have hmem : μhat + r ∈ eConfInterval X Wc α n ω := by
      rw [heq]; exact ⟨by linarith [hμ_in.1], hle⟩
    refine notMem_eConfInterval_const_of_quad_ge hn hw_pos hw_lt hX (by linarith) ?_ hmem
    dsimp only; rw [add_sub_cancel_left, abs_of_pos hr_pos]; exact hquad_r
  have hl_gt : μhat - r < l := by
    by_contra hle; push Not at hle
    have hmem : μhat - r ∈ eConfInterval X Wc α n ω := by
      rw [heq]; exact ⟨hle, by linarith [hμ_in.2]⟩
    refine notMem_eConfInterval_const_of_quad_ge hn hw_pos hw_lt hX (by linarith) ?_ hmem
    dsimp only; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos, neg_sq]; exact hquad_r
  change ciLength (eConfInterval X Wc α n ω) ≤ _
  rw [heq, ciLength_Icc hlu]
  have h2r : 2 * r = 2 * ((n : ℝ) * w - Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
      2 * (n : ℝ) * v * ((n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α)))) / ((n : ℝ) * v) := by
    dsimp [r, D, A, B, C]; ring_nf
  linarith

/-- Hoeffding-weight corollary of Lemma 4 (`Eq. (4)` with Popoviciu scaling `(b - a)^2 / 8`). -/
theorem ciLength_hoeffding_le {X : ℕ → Ω → ℝ} {a b c α : ℝ} {n : ℕ} {ω : Ω}
    (hab : a < b) (hn : 0 < n) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b)
    (hdisc : let w := hoeffdingFixedWeight a b n c α
      let v := w ^ 2 / (1 - w * (b - a))
      2 * v * ((n : ℝ) * v * (b - a) ^ 2 / 8 + Real.log (2 / α)) ≤ (n : ℝ) * w ^ 2) :
    ciLength (eConfInterval X (fun _ _ ↦ hoeffdingFixedWeight a b n c α) α n ω) ≤
      fixedTimeLengthBound a b n c α := by
  obtain ⟨hw_pos, hw_lt⟩ := hoeffdingFixedWeight_pos_and_mul_lt_one hab hn hc hα0 hα1
  set w := hoeffdingFixedWeight a b n c α
  set v := w ^ 2 / (1 - w * (b - a))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < v := div_pos (sq_pos_of_pos hw_pos) (by linarith)
  have hvar_le : (n : ℝ) * v / 2 * empVar X n ω ≤ (n : ℝ) * v * (b - a) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_left (empVar_le_sq_div_four hX)
      (by positivity : 0 ≤ (n : ℝ) * v / 2)
    linarith
  have hdisc' : 2 * v * ((n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α)) ≤ (n : ℝ) * w ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ 2 * v)).trans hdisc
  have hlen := ciLength_const_weight_le hn hα0 hα1 hw_pos hw_lt hX hdisc'
  have hbound_eq : fixedTimeLengthBound a b n c α =
      2 * ((n : ℝ) * w - Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
        2 * (n : ℝ) * v * ((n : ℝ) * v * (b - a) ^ 2 / 8 + Real.log (2 / α)))) /
        ((n : ℝ) * v) := rfl
  rw [hbound_eq]
  have hsqrt_le : Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
      2 * (n : ℝ) * v * ((n : ℝ) * v * (b - a) ^ 2 / 8 + Real.log (2 / α))) ≤
      Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
        2 * (n : ℝ) * v * ((n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α))) :=
    Real.sqrt_le_sqrt (by
      linarith [mul_le_mul_of_nonneg_left
        (show (n : ℝ) * v / 2 * empVar X n ω + Real.log (2 / α) ≤
          (n : ℝ) * v * (b - a) ^ 2 / 8 + Real.log (2 / α) by linarith)
        (by positivity : 0 ≤ 2 * (n : ℝ) * v)])
  exact hlen.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end LengthBounds

/-! ### Test martingale validity and anytime `(1 - α)` coverage (Section 2.1) -/

section MartingaleAndCoverage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Shifted observation filtration `ℱ` where `ℱ 0 = ⊥` and `ℱ (k + 1) = σ(X_0, ..., X_k)`.
Thus `X k` is `ℱ (k + 1)`-measurable and any predictable weight `W k` is `ℱ k`-measurable. -/
def obsFiltration (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k)) : Filtration ℕ mΩ where
  seq
    | 0 => ⊥
    | k + 1 => Filtration.natural X hXm k
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact (Filtration.natural X hXm).mono (Nat.succ_le_succ_iff.mp hij)
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ i => exact (Filtration.natural X hXm).le i

/-- At step `0`, `obsFiltration X hXm 0 = ⊥`. -/
@[simp]
lemma obsFiltration_zero (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k)) :
    obsFiltration X hXm 0 = ⊥ := by ext s; rfl

/-- At step `k + 1`, `obsFiltration X hXm (k + 1) = Filtration.natural X hXm k`. -/
@[simp]
lemma obsFiltration_succ (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k)) (k : ℕ) :
    obsFiltration X hXm (k + 1) = Filtration.natural X hXm k := by ext s; rfl

/-- Each observation `X k` is strongly measurable with respect to `obsFiltration X hXm (k + 1)`. -/
theorem stronglyMeasurable_obsFiltration_self (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, StronglyMeasurable (X k)) (k : ℕ) :
    StronglyMeasurable[obsFiltration X hXm (k + 1)] (X k) := by
  rw [obsFiltration_succ]
  have hle : MeasurableSpace.comap (X k) inferInstance ≤ Filtration.natural X hXm k :=
    le_iSup₂ (f := fun j (_ : j ≤ k) ↦ MeasurableSpace.comap (X j) inferInstance) k le_rfl
  exact (comap_measurable (X k)).stronglyMeasurable.mono hle

/-- The empirical mean `empMean X t` is `obsFiltration X hXm t`-measurable. -/
theorem stronglyMeasurable_obsFiltration_empMean (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, StronglyMeasurable (X k)) (t : ℕ) :
    StronglyMeasurable[obsFiltration X hXm t] (empMean X t) := by
  cases t with
  | zero =>
    have heq : empMean X 0 = fun _ ↦ 0 := by ext ω; simp [empMean_def]
    rw [heq]; exact stronglyMeasurable_const
  | succ m =>
    have hsum : StronglyMeasurable[obsFiltration X hXm (m + 1)]
        (fun ω ↦ ∑ k ∈ range (m + 1), X k ω) := by
      refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      exact (stronglyMeasurable_obsFiltration_self X hXm k).mono
        ((obsFiltration X hXm).mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hk))))
    have heq : empMean X (m + 1) = fun ω ↦ (∑ k ∈ range (m + 1), X k ω) * ((m + 1 : ℕ) : ℝ)⁻¹ := by
      ext ω; simp [empMean_def, div_eq_mul_inv]
    rw [heq]; exact hsum.mul_const _

/-- The empirical variance `empVar X t` is `obsFiltration X hXm t`-measurable. -/
theorem stronglyMeasurable_obsFiltration_empVar (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, StronglyMeasurable (X k)) (t : ℕ) :
    StronglyMeasurable[obsFiltration X hXm t] (empVar X t) := by
  cases t with
  | zero =>
    have heq : empVar X 0 = fun _ ↦ 0 := by ext ω; simp [empVar_def]
    rw [heq]; exact stronglyMeasurable_const
  | succ m =>
    have hsum : StronglyMeasurable[obsFiltration X hXm (m + 1)]
        (fun ω ↦ ∑ k ∈ range (m + 1), (X k ω - empMean X (m + 1) ω) ^ 2) := by
      refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hXk := (stronglyMeasurable_obsFiltration_self X hXm k).mono
        ((obsFiltration X hXm).mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hk))))
      exact (hXk.sub (stronglyMeasurable_obsFiltration_empMean X hXm (m + 1))).pow 2
    have heq : empVar X (m + 1) =
        fun ω ↦ (∑ k ∈ range (m + 1), (X k ω - empMean X (m + 1) ω) ^ 2) * ((m + 1 : ℕ) : ℝ)⁻¹ := by
      ext ω; simp [empVar_def, div_eq_mul_inv]
    rw [heq]; exact hsum.mul_const _

/-- Fixed-time Bernstein weights `bernsteinFixedWeight a b n α X t` are predictable with respect
to `obsFiltration X hXm`. -/
theorem stronglyMeasurable_obsFiltration_bernsteinFixedWeight (a b : ℝ) (n : ℕ) (α : ℝ)
    (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k)) (t : ℕ) :
    StronglyMeasurable[obsFiltration X hXm t] (bernsteinFixedWeight a b n α X t) := by
  have hsqrt := Real.continuous_sqrt.comp_stronglyMeasurable
    (((stronglyMeasurable_obsFiltration_empVar X hXm t).const_mul (n : ℝ)).measurable.div_const
      (2 * Real.log (2 / α))).stronglyMeasurable
  have heq : bernsteinFixedWeight a b n α X t =
      fun ω ↦ 1 / ((b - a) + Real.sqrt ((n : ℝ) * empVar X t ω / (2 * Real.log (2 / α)))) := rfl
  rw [heq]
  exact ((@stronglyMeasurable_const _ _ (obsFiltration X hXm t) _ _).add
    hsqrt).measurable.const_div _ |>.stronglyMeasurable

/-- Anytime weights `anytimeWeight a b t₀ c α X t` are predictable with respect to
`obsFiltration X hXm`. -/
theorem stronglyMeasurable_obsFiltration_anytimeWeight (a b : ℝ) (t₀ : ℕ) (c α : ℝ)
    (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k)) (t : ℕ) :
    StronglyMeasurable[obsFiltration X hXm t] (anytimeWeight a b t₀ c α X t) := by
  by_cases ht : t < t₀
  · have heq : anytimeWeight a b t₀ c α X t = fun _ ↦
        (1 / (b - a)) * (1 / (1 + Real.sqrt (((t + 1 : ℕ) : ℝ) *
          Real.log (((t + 1 : ℕ) : ℝ) + 1) / (8 * c ^ 2 * Real.log (2 / α))))) := by
      ext ω; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [heq]; exact stronglyMeasurable_const
  · have hsqrt := Real.continuous_sqrt.comp_stronglyMeasurable
      (((stronglyMeasurable_obsFiltration_empVar X hXm t).const_mul
        (((t + 1 : ℕ) : ℝ) * Real.log (1 + ((t + 1 : ℕ) : ℝ)))).measurable.div_const
          (2 * Real.log (2 / α))).stronglyMeasurable
    have hleft : StronglyMeasurable[obsFiltration X hXm t]
        (fun ω ↦ 1 / ((b - a) + Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 + ((t + 1 : ℕ) : ℝ)) *
          empVar X t ω / (2 * Real.log (2 / α))))) :=
      ((@stronglyMeasurable_const _ _ (obsFiltration X hXm t) _ _).add
        hsqrt).measurable.const_div _ |>.stronglyMeasurable
    have hright : StronglyMeasurable[obsFiltration X hXm t] (fun _ : Ω ↦
        (1 / (b - a)) * (1 / (1 + Real.sqrt ((t₀ : ℝ) *
          Real.log (((t + 1 : ℕ) : ℝ) + 1) / (8 * c ^ 2 * Real.log (2 / α)))))) :=
      stronglyMeasurable_const
    have heq : anytimeWeight a b t₀ c α X t = fun ω ↦ min
        (1 / ((b - a) + Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log (1 + ((t + 1 : ℕ) : ℝ)) *
          empVar X t ω / (2 * Real.log (2 / α)))))
        ((1 / (b - a)) * (1 / (1 + Real.sqrt ((t₀ : ℝ) *
          Real.log (((t + 1 : ℕ) : ℝ) + 1) / (8 * c ^ 2 * Real.log (2 / α)))))) := by
      ext ω; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht
    rw [heq]
    exact (hleft.measurable.inf hright.measurable).stronglyMeasurable

/-- Under independent bounded observations with mean `μ` and predictable weights `W` satisfying
`0 ≤ W k ω` and `W k ω * (b - a) < 1`, both `bettingWealthProcess X W μ` and
`bettingWealthProcess X (-W) μ` are test martingales with respect to `obsFiltration X hXm`. -/
theorem isTestMartingale_bettingWealthProcess_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : ℕ → Ω → ℝ} {a b μ : ℝ}
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k))
    (hW_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω)
    (hW_lt : ∀ k, ∀ᵐ ω ∂P, W k ω * (b - a) < 1) :
    IsTestMartingale (bettingWealthProcess X W μ) (obsFiltration X hXm) P ∧
      IsTestMartingale (bettingWealthProcess X (-W) μ) (obsFiltration X hXm) P := by
  have hμ_mem : μ ∈ Icc a b := by
    refine ⟨?_, ?_⟩
    · simpa [hX_mean 0] using integral_mono_ae (integrable_const a) (hX_int 0)
        (by filter_upwards [hX_bound 0] with ω hω using hω.1)
    · simpa [hX_mean 0] using integral_mono_ae (hX_int 0) (integrable_const b)
        (by filter_upwards [hX_bound 0] with ω hω using hω.2)
  have hfac_pos : ∀ k, 0 ≤ᵐ[P] fun ω ↦ 1 + W k ω * (X k ω - μ) := fun k ↦ by
    filter_upwards [hX_bound k, hW_nn k, hW_lt k] with ω hXω hW0 hW1
    dsimp only [Pi.zero_apply]
    have h1 : W k ω * (μ - X k ω) ≤ W k ω * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hXω.1, hμ_mem.2]) hW0
    linarith
  have hfac_neg : ∀ k, 0 ≤ᵐ[P] fun ω ↦ 1 + (-W) k ω * (X k ω - μ) := fun k ↦ by
    filter_upwards [hX_bound k, hW_nn k, hW_lt k] with ω hXω hW0 hW1
    dsimp only [Pi.zero_apply, Pi.neg_apply]
    have h1 : W k ω * (X k ω - μ) ≤ W k ω * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hXω.2, hμ_mem.1]) hW0
    linarith
  have hcond : ∀ k, P[X k | obsFiltration X hXm k] =ᵐ[P] fun _ ↦ μ := fun k ↦ by
    cases k with
    | zero => rw [obsFiltration_zero, condExp_bot (X 0), hX_mean 0]
    | succ m =>
      rw [obsFiltration_succ]
      exact (hX_indep.condExp_natural_ae_eq_of_lt hXm (Nat.lt_succ_self m)).trans
        (Filter.Eventually.of_forall fun _ ↦ hX_mean (m + 1))
  exact ⟨isTestMartingale_bettingWealthProcess
      (stronglyMeasurable_obsFiltration_self X hXm) hX_int hW_pred hfac_pos hcond,
    isTestMartingale_bettingWealthProcess
      (stronglyMeasurable_obsFiltration_self X hXm) hX_int (fun k ↦ (hW_pred k).neg) hfac_neg hcond⟩

/-- **Anytime `(1 - α)` coverage from test martingales (`Section 2.1`)**: if both positive and
negative betting wealth processes at `μ` are test martingales, then
`P.real {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} ≤ α`. -/
theorem measureReal_notMem_eConfInterval_le_of_isTestMartingale {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X W : ℕ → Ω → ℝ} {α μ : ℝ} (hα : 0 < α)
    (hK_pos : IsTestMartingale (bettingWealthProcess X W μ) ℱ P)
    (hK_neg : IsTestMartingale (bettingWealthProcess X (-W) μ) ℱ P) :
    P.real {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} ≤ α := by
  have hsub : {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} ⊆
      {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X W μ n ω} ∪
        {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X (-W) μ n ω} := by
    rintro ω ⟨n, hn⟩
    rw [mem_eConfInterval_iff, eVarProcess_eq_half_max_bettingWealthProcess, not_le] at hn
    have hgt :
        2 / α < max (bettingWealthProcess X W μ n ω) (bettingWealthProcess X (-W) μ n ω) := by
      rw [div_lt_iff₀ hα] at hn ⊢; linarith
    have heq_div : 1 / (α / 2) = 2 / α := by ring
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, heq_div]
    exact (lt_max_iff.mp hgt).imp (fun h1 ↦ ⟨n, h1.le⟩) (fun h2 ↦ ⟨n, h2.le⟩)
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P)
      {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X W μ n ω}
      {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X (-W) μ n ω},
    hK_pos.isEProcess.measureReal_exists_one_div_le (half_pos hα),
    hK_neg.isEProcess.measureReal_exists_one_div_le (half_pos hα)]

/-- **Anytime `(1 - α)` coverage (`Section 2.1`)**: for independent bounded observations with mean
`μ` and predictable weights `0 ≤ W k ω`, `W k ω * (b - a) < 1`,
`P.real {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} ≤ α`. -/
theorem measureReal_notMem_eConfInterval_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : ℕ → Ω → ℝ} {a b α μ : ℝ} (hα : 0 < α)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k))
    (hW_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω)
    (hW_lt : ∀ k, ∀ᵐ ω ∂P, W k ω * (b - a) < 1) :
    P.real {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} ≤ α :=
  let ⟨hK_pos, hK_neg⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hXm hX_indep hX_int hX_mean hX_bound hW_pred hW_nn hW_lt
  measureReal_notMem_eConfInterval_le_of_isTestMartingale hα hK_pos hK_neg

/-- Fixed-time `(1 - α)` coverage corollary at any sample size `n : ℕ`. -/
theorem measureReal_notMem_eConfInterval_at_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : ℕ → Ω → ℝ} {a b α μ : ℝ} (hα : 0 < α)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k))
    (hW_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω)
    (hW_lt : ∀ k, ∀ᵐ ω ∂P, W k ω * (b - a) < 1) (n : ℕ) :
    P.real {ω | μ ∉ eConfInterval X W α n ω} ≤ α :=
  (measureReal_mono (μ := P) (s₁ := {ω | μ ∉ eConfInterval X W α n ω})
    (s₂ := {ω | ∃ k : ℕ, μ ∉ eConfInterval X W α k ω}) fun _ hω ↦ ⟨n, hω⟩).trans
    (measureReal_notMem_eConfInterval_le hα hXm hX_indep hX_int hX_mean hX_bound hW_pred
      hW_nn hW_lt)
end MartingaleAndCoverage
end Papers.arxiv_2503_03567
