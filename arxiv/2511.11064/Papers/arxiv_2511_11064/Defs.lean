module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Nabadwip Sarkar, Molla
   Basir Ahamed, "Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of
   Stable Harmonic Maps", arXiv:2511.11064, https://arxiv.org/abs/2511.11064. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskTaylorL1
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Convolution.BoundaryHolder
import PaperLib.Analysis.HarmonicMapping.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions, Series Identities, and Root Helpers for `arXiv:2511.11064`

Foundational definitions and analytic estimates for Majumder, Sarkar, and Ahamed
(`arXiv:2511.11064`) under standard Lean axioms:

* Harmonic differential operators `harmonicD` ($D$), `harmonicScriptD` ($\mathscr{D}$),
  `harmonicD2` ($D^2$), `harmonicScriptD2` ($\mathscr{D}^2$), `harmonicCombD` ($F_\lambda^D$),
  and `harmonicCombScriptD` ($F_\lambda^{\mathscr{D}}$), with canonical $h + \overline{g}$
  expansions (noting the $+$ sign in both $D^2$ and $\mathscr{D}^2$).
* Canonical Taylor coefficients (`Complex.taylorCoeff`, via `taylorCoeff_eq_div`,
  `taylorCoeff_one`, and `taylorCoeff_congr`), Bohr majorants `bohrMajorantPair` and
  `tailMajorantPair`, and boundary distance `boundaryDist` linked to `Complex.koebeRadius`.
* Closed-form power-series identities for $\sum n^k r^n$ ($k = 1, \dots, 5$) and tail sums
  (`tsum_tail_pow`, `tsum_tail_pow_two`, `tsum_tail_mul_pow`, `tsum_tail_mul_pow_two`,
  `tsum_tail_sq_mul_pow_two`).
* `HasSum` expansions, summability criteria (`summable_bohrMajorantPair`,
  `summable_pair_mul_pow_of_le`, `summable_pair_mul_pow_of_le_mul`), and norm bounds for the
  differential operators.
* Root existence and uniqueness helpers on `[0, 1)` / `(0, 1)` via
  `existsUnique_root_Ioo_of_continuousOn_strictMono` and `uniqueRootIoo`.
-/

public section

namespace Papers.arxiv_2511_11064

open Filter Metric Set
open scoped Topology

/-! ### Harmonic differential operators -/

section DifferentialOperators

/-- First-order harmonic differential operator $Df(z) = z f_z(z) - \bar{z} f_{\bar{z}}(z)$. -/
noncomputable def harmonicD (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.planarWirtingerDeriv f z - starRingEnd ℂ z * Complex.planarWirtingerDerivBar f z

/-- Definitional formula for `harmonicD`. -/
theorem harmonicD_def (f : ℂ → ℂ) : harmonicD f = fun z ↦
    z * Complex.planarWirtingerDeriv f z -
      starRingEnd ℂ z * Complex.planarWirtingerDerivBar f z := by rfl

/-- Pointwise evaluation formula for `harmonicD`. -/
@[simp, grind =] theorem harmonicD_apply (f : ℂ → ℂ) (z : ℂ) : harmonicD f z =
    z * Complex.planarWirtingerDeriv f z -
      starRingEnd ℂ z * Complex.planarWirtingerDerivBar f z := by rfl

/-- Germ invariance of `harmonicD`. -/
theorem harmonicD_congr_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    harmonicD f₁ z = harmonicD f₂ z := by
  simp only [harmonicD_apply, h.planarWirtingerDeriv, h.planarWirtingerDerivBar]

/-- Congruence of `harmonicD` on an open set. -/
theorem harmonicD_congr_eqOn {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h : Set.EqOn f₁ f₂ U)
    {z : ℂ} (hz : z ∈ U) : harmonicD f₁ z = harmonicD f₂ z :=
  harmonicD_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, h⟩)

/-- Action of `harmonicD` on $h + \bar{g}$ at a point of complex differentiability. -/
theorem harmonicD_add_conj {h g : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z)
    (hg : DifferentiableAt ℂ g z) :
    harmonicD (fun w ↦ h w + starRingEnd ℂ (g w)) z =
      z * deriv h z - starRingEnd ℂ (z * deriv g z) := by
  rw [harmonicD_apply, Complex.planarWirtingerDeriv_add_conj hh hg,
    Complex.planarWirtingerDerivBar_add_conj hh hg, map_mul]

/-- Plus-sign harmonic differential operator
$\mathscr{D}f(z) = z f_z(z) + \bar{z} f_{\bar{z}}(z)$. -/
noncomputable def harmonicScriptD (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.planarWirtingerDeriv f z + starRingEnd ℂ z * Complex.planarWirtingerDerivBar f z

/-- Definitional formula for `harmonicScriptD`. -/
theorem harmonicScriptD_def (f : ℂ → ℂ) : harmonicScriptD f = fun z ↦
    z * Complex.planarWirtingerDeriv f z +
      starRingEnd ℂ z * Complex.planarWirtingerDerivBar f z := by rfl

/-- Pointwise evaluation formula for `harmonicScriptD`. -/
@[simp, grind =] theorem harmonicScriptD_apply (f : ℂ → ℂ) (z : ℂ) : harmonicScriptD f z =
    z * Complex.planarWirtingerDeriv f z +
      starRingEnd ℂ z * Complex.planarWirtingerDerivBar f z := by rfl

/-- Germ invariance of `harmonicScriptD`. -/
theorem harmonicScriptD_congr_nhds {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    harmonicScriptD f₁ z = harmonicScriptD f₂ z := by
  simp only [harmonicScriptD_apply, h.planarWirtingerDeriv, h.planarWirtingerDerivBar]

/-- Congruence of `harmonicScriptD` on an open set. -/
theorem harmonicScriptD_congr_eqOn {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : Set.EqOn f₁ f₂ U) {z : ℂ} (hz : z ∈ U) : harmonicScriptD f₁ z = harmonicScriptD f₂ z :=
  harmonicScriptD_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, h⟩)

/-- Action of `harmonicScriptD` on $h + \bar{g}$ at a point of complex differentiability. -/
theorem harmonicScriptD_add_conj {h g : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z)
    (hg : DifferentiableAt ℂ g z) :
    harmonicScriptD (fun w ↦ h w + starRingEnd ℂ (g w)) z =
      z * deriv h z + starRingEnd ℂ (z * deriv g z) := by
  rw [harmonicScriptD_apply, Complex.planarWirtingerDeriv_add_conj hh hg,
    Complex.planarWirtingerDerivBar_add_conj hh hg, map_mul]

/-- Second-order harmonic differential operator $D^2 f = D(Df)$. -/
noncomputable def harmonicD2 (f : ℂ → ℂ) : ℂ → ℂ := harmonicD (harmonicD f)

/-- Definitional formula for `harmonicD2`. -/
theorem harmonicD2_def (f : ℂ → ℂ) : harmonicD2 f = harmonicD (harmonicD f) := by rfl

/-- Pointwise evaluation formula for `harmonicD2`. -/
@[simp, grind =] theorem harmonicD2_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicD2 f z = harmonicD (harmonicD f) z := by rfl

/-- Congruence of `harmonicD2` on an open set. -/
theorem harmonicD2_congr_eqOn {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : Set.EqOn f₁ f₂ U) {z : ℂ} (hz : z ∈ U) : harmonicD2 f₁ z = harmonicD2 f₂ z :=
  harmonicD_congr_nhds ((Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, h⟩
    ).eventually_nhds.mono fun _ hw ↦ harmonicD_congr_nhds hw)

/-- Action of `harmonicD2` on $h + \bar{g}$ where $h, g$ are analytic at $z$: both terms carry a
$+$ sign because $\bar{z} \partial_{\bar z}$ is applied twice. -/
theorem harmonicD2_add_conj {h g : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z)
    (hg : AnalyticAt ℂ g z) :
    harmonicD2 (fun w ↦ h w + starRingEnd ℂ (g w)) z =
      z * deriv (fun u ↦ u * deriv h u) z +
        starRingEnd ℂ (z * deriv (fun u ↦ u * deriv g u) z) := by
  let H₁ : ℂ → ℂ := fun u ↦ u * deriv h u
  let G₁ : ℂ → ℂ := fun u ↦ -(u * deriv g u)
  have hev : harmonicD (fun w ↦ h w + starRingEnd ℂ (g w)) =ᶠ[𝓝 z]
      fun w ↦ H₁ w + starRingEnd ℂ (G₁ w) := by
    filter_upwards [hh.eventually_analyticAt, hg.eventually_analyticAt] with w hw₁ hw₂
    rw [harmonicD_add_conj hw₁.differentiableAt hw₂.differentiableAt]
    simp [H₁, G₁, sub_eq_add_neg]
  have hH₁ : DifferentiableAt ℂ H₁ z := differentiableAt_id.mul hh.deriv.differentiableAt
  have hG₁ : DifferentiableAt ℂ G₁ z := (differentiableAt_id.mul hg.deriv.differentiableAt).neg
  have hderivG₁ : deriv G₁ z = -deriv (fun u ↦ u * deriv g u) z :=
    deriv.neg (f := fun u ↦ u * deriv g u)
  rw [harmonicD2_apply, harmonicD_congr_nhds hev, harmonicD_add_conj hH₁ hG₁,
    hderivG₁, mul_neg, map_neg, sub_neg_eq_add]

/-- Second-order harmonic differential operator $\mathscr{D}^2 f = \mathscr{D}(\mathscr{D} f)$. -/
noncomputable def harmonicScriptD2 (f : ℂ → ℂ) : ℂ → ℂ := harmonicScriptD (harmonicScriptD f)

/-- Definitional formula for `harmonicScriptD2`. -/
theorem harmonicScriptD2_def (f : ℂ → ℂ) :
    harmonicScriptD2 f = harmonicScriptD (harmonicScriptD f) := by rfl

/-- Pointwise evaluation formula for `harmonicScriptD2`. -/
@[simp, grind =] theorem harmonicScriptD2_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicScriptD2 f z = harmonicScriptD (harmonicScriptD f) z := by rfl

/-- Congruence of `harmonicScriptD2` on an open set. -/
theorem harmonicScriptD2_congr_eqOn {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : Set.EqOn f₁ f₂ U) {z : ℂ} (hz : z ∈ U) : harmonicScriptD2 f₁ z = harmonicScriptD2 f₂ z :=
  harmonicScriptD_congr_nhds ((Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, h⟩
    ).eventually_nhds.mono fun _ hw ↦ harmonicScriptD_congr_nhds hw)

/-- Action of `harmonicScriptD2` on $h + \bar{g}$ where $h, g$ are analytic at $z$. -/
theorem harmonicScriptD2_add_conj {h g : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z)
    (hg : AnalyticAt ℂ g z) :
    harmonicScriptD2 (fun w ↦ h w + starRingEnd ℂ (g w)) z =
      z * deriv (fun u ↦ u * deriv h u) z +
        starRingEnd ℂ (z * deriv (fun u ↦ u * deriv g u) z) := by
  let H₁ : ℂ → ℂ := fun u ↦ u * deriv h u
  let G₁ : ℂ → ℂ := fun u ↦ u * deriv g u
  have hev : harmonicScriptD (fun w ↦ h w + starRingEnd ℂ (g w)) =ᶠ[𝓝 z]
      fun w ↦ H₁ w + starRingEnd ℂ (G₁ w) := by
    filter_upwards [hh.eventually_analyticAt, hg.eventually_analyticAt] with w hw₁ hw₂
    exact harmonicScriptD_add_conj hw₁.differentiableAt hw₂.differentiableAt
  have hH₁ : DifferentiableAt ℂ H₁ z := differentiableAt_id.mul hh.deriv.differentiableAt
  have hG₁ : DifferentiableAt ℂ G₁ z := differentiableAt_id.mul hg.deriv.differentiableAt
  rw [harmonicScriptD2_apply, harmonicScriptD_congr_nhds hev, harmonicScriptD_add_conj hH₁ hG₁]

/-- Real linear combination $F_\lambda^D f(z) = (1 - \lambda) f(z) + \lambda D f(z)$. -/
noncomputable def harmonicCombD (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * harmonicD f z

/-- Definitional formula for `harmonicCombD`. -/
theorem harmonicCombD_def (lam : ℝ) (f : ℂ → ℂ) : harmonicCombD lam f = fun z ↦
    ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * harmonicD f z := by rfl

/-- Pointwise evaluation formula for `harmonicCombD`. -/
@[simp, grind =] theorem harmonicCombD_apply (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicCombD lam f z = ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * harmonicD f z := by rfl

/-- Congruence of `harmonicCombD` on an open set. -/
theorem harmonicCombD_congr_eqOn (lam : ℝ) {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : Set.EqOn f₁ f₂ U) {z : ℂ} (hz : z ∈ U) :
    harmonicCombD lam f₁ z = harmonicCombD lam f₂ z := by
  rw [harmonicCombD_apply, harmonicCombD_apply, h hz, harmonicD_congr_eqOn hU h hz]

/-- Action of `harmonicCombD` on $h + \bar{g}$ at a point of complex differentiability. -/
theorem harmonicCombD_add_conj (lam : ℝ) {h g : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z)
    (hg : DifferentiableAt ℂ g z) :
    harmonicCombD lam (fun w ↦ h w + starRingEnd ℂ (g w)) z =
      ((1 - lam : ℝ) : ℂ) * (h z + starRingEnd ℂ (g z)) +
        (lam : ℂ) * (z * deriv h z - starRingEnd ℂ (z * deriv g z)) := by
  rw [harmonicCombD_apply, harmonicD_add_conj hh hg]

/-- Real linear combination
$F_\lambda^{\mathscr{D}} f(z) = (1 - \lambda) f(z) + \lambda \mathscr{D} f(z)$. -/
noncomputable def harmonicCombScriptD (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * harmonicScriptD f z

/-- Definitional formula for `harmonicCombScriptD`. -/
theorem harmonicCombScriptD_def (lam : ℝ) (f : ℂ → ℂ) : harmonicCombScriptD lam f = fun z ↦
    ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * harmonicScriptD f z := by rfl

/-- Pointwise evaluation formula for `harmonicCombScriptD`. -/
@[simp, grind =] theorem harmonicCombScriptD_apply (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicCombScriptD lam f z =
      ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * harmonicScriptD f z := by rfl

/-- Congruence of `harmonicCombScriptD` on an open set. -/
theorem harmonicCombScriptD_congr_eqOn (lam : ℝ) {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : Set.EqOn f₁ f₂ U) {z : ℂ} (hz : z ∈ U) :
    harmonicCombScriptD lam f₁ z = harmonicCombScriptD lam f₂ z := by
  rw [harmonicCombScriptD_apply, harmonicCombScriptD_apply, h hz,
    harmonicScriptD_congr_eqOn hU h hz]

/-- Action of `harmonicCombScriptD` on $h + \bar{g}$ at a point of complex differentiability. -/
theorem harmonicCombScriptD_add_conj (lam : ℝ) {h g : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z)
    (hg : DifferentiableAt ℂ g z) :
    harmonicCombScriptD lam (fun w ↦ h w + starRingEnd ℂ (g w)) z =
      ((1 - lam : ℝ) : ℂ) * (h z + starRingEnd ℂ (g z)) +
        (lam : ℂ) * (z * deriv h z + starRingEnd ℂ (z * deriv g z)) := by
  rw [harmonicCombScriptD_apply, harmonicScriptD_add_conj hh hg]

end DifferentialOperators

/-! ### Taylor coefficients, Bohr majorant, and boundary distance -/

section MajorantAndDistance

/-- Rewriting `Complex.taylorCoeff φ n` as `iteratedDeriv n φ 0 / (n.factorial : ℂ)`. -/
theorem taylorCoeff_eq_div (φ : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeff φ n = iteratedDeriv n φ 0 / (n.factorial : ℂ) := by
  rw [Complex.taylorCoeff_def, div_eq_inv_mul]

/-- The `1`-st Taylor coefficient at the origin is `deriv φ 0`. -/
theorem taylorCoeff_one (φ : ℂ → ℂ) : Complex.taylorCoeff φ 1 = deriv φ 0 := by
  simp [taylorCoeff_eq_div]

/-- Germ invariance of `Complex.taylorCoeff` at `0`. -/
theorem taylorCoeff_congr {φ₁ φ₂ : ℂ → ℂ} (h : φ₁ =ᶠ[𝓝 0] φ₂) (n : ℕ) :
    Complex.taylorCoeff φ₁ n = Complex.taylorCoeff φ₂ n := by
  rw [taylorCoeff_eq_div, taylorCoeff_eq_div, h.iteratedDeriv_eq n]

/-- Congruence of `Complex.taylorCoeff` on an open neighborhood of `0`. -/
theorem taylorCoeff_congr_eqOn {φ₁ φ₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (h : Set.EqOn φ₁ φ₂ U) (n : ℕ) :
    Complex.taylorCoeff φ₁ n = Complex.taylorCoeff φ₂ n :=
  taylorCoeff_congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds h0, h⟩) n

private lemma iteratedDeriv_id_zero :
    ∀ i : ℕ, iteratedDeriv i (id : ℂ → ℂ) 0 = if i = 1 then 1 else 0
  | 0 => by simp
  | 1 => by simp
  | i + 2 => by
      rw [ite_eq_right_iff.mpr (by omega), iteratedDeriv_succ', deriv_id',
        iteratedDeriv_succ', deriv_const']; simp

/-- Taylor coefficients of $w \mapsto w \varphi'(w)$ satisfy
`Complex.taylorCoeff (fun w ↦ w * deriv φ w) n = n * Complex.taylorCoeff φ n`. -/
theorem taylorCoeff_id_mul_deriv {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (n : ℕ) :
    Complex.taylorCoeff (fun w ↦ w * deriv φ w) n = (n : ℂ) * Complex.taylorCoeff φ n := by
  cases n with
  | zero => simp
  | succ k =>
      have hfun : (fun w ↦ w * deriv φ w) = (id : ℂ → ℂ) * deriv φ := rfl
      rw [taylorCoeff_eq_div, hfun, iteratedDeriv_mul contDiffAt_id hφ.deriv.contDiffAt]
      have hsum : (∑ i ∈ Finset.range (k + 2),
          ((k + 1).choose i : ℂ) * iteratedDeriv i (id : ℂ → ℂ) 0 *
            iteratedDeriv (k + 1 - i) (deriv φ) 0) =
          (k + 1 : ℂ) * iteratedDeriv (k + 1) φ 0 := by
        rw [Finset.sum_eq_single 1]
        · simp [iteratedDeriv_id_zero, Nat.choose_one_right, iteratedDeriv_succ']
        · intro i _ hi; simp [iteratedDeriv_id_zero i, hi]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      rw [hsum, taylorCoeff_eq_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk]

/-- The Bohr majorant series of a harmonic pair `(h, g)` at radius `r`. -/
noncomputable def bohrMajorantPair (h g : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n

/-- Definitional formula for `bohrMajorantPair`. -/
theorem bohrMajorantPair_def (h g : ℂ → ℂ) : bohrMajorantPair h g = fun r ↦
    ∑' n : ℕ, (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n := by rfl

/-- Pointwise evaluation formula for `bohrMajorantPair`. -/
@[simp, grind =] theorem bohrMajorantPair_apply (h g : ℂ → ℂ) (r : ℝ) : bohrMajorantPair h g r =
    ∑' n : ℕ, (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n := by rfl

/-- Nonnegativity of `bohrMajorantPair` for `0 ≤ r`. -/
theorem bohrMajorantPair_nonneg (h g : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ bohrMajorantPair h g r :=
  tsum_nonneg fun n ↦ mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr n)

/-- Tail Bohr majorant series starting at index `N`. -/
noncomputable def tailMajorantPair (h g : ℂ → ℂ) (N : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ,
    if N ≤ n then (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n else 0

/-- Definitional formula for `tailMajorantPair`. -/
theorem tailMajorantPair_def (h g : ℂ → ℂ) (N : ℕ) : tailMajorantPair h g N = fun r ↦
    ∑' n : ℕ,
      if N ≤ n then (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n else 0 := by
  rfl

/-- Pointwise evaluation formula for `tailMajorantPair`. -/
@[simp, grind =] theorem tailMajorantPair_apply (h g : ℂ → ℂ) (N : ℕ) (r : ℝ) :
    tailMajorantPair h g N r =
      ∑' n : ℕ,
        if N ≤ n then (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n else 0 := by
  rfl

/-- At `N = 0`, `tailMajorantPair` reduces to `bohrMajorantPair`. -/
theorem tailMajorantPair_zero (h g : ℂ → ℂ) (r : ℝ) :
    tailMajorantPair h g 0 r = bohrMajorantPair h g r := by
  simp [tailMajorantPair_apply, bohrMajorantPair_apply]

/-- Nonnegativity of `tailMajorantPair` for `0 ≤ r`. -/
theorem tailMajorantPair_nonneg (h g : ℂ → ℂ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ tailMajorantPair h g N r :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- Euclidean distance from `f 0` to the boundary `frontier (f '' Metric.ball 0 1)`. -/
noncomputable def boundaryDist (f : ℂ → ℂ) : ℝ :=
  Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1))

/-- Definitional formula for `boundaryDist`. -/
theorem boundaryDist_def (f : ℂ → ℂ) :
    boundaryDist f = Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) := by rfl

/-- Pointwise evaluation formula for `boundaryDist`. -/
@[simp, grind =] theorem boundaryDist_apply (f : ℂ → ℂ) :
    boundaryDist f = Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) := by rfl

/-- `boundaryDist f` is nonnegative. -/
theorem boundaryDist_nonneg (f : ℂ → ℂ) : 0 ≤ boundaryDist f := Metric.infDist_nonneg

/-- When `f 0 = 0` and `(f '' Metric.ball 0 1)ᶜ` is nonempty, `boundaryDist f` equals
`Complex.koebeRadius (f '' Metric.ball 0 1)`. -/
theorem boundaryDist_eq_koebeRadius {f : ℂ → ℂ} (hf0 : f 0 = 0)
    (hcompl : (f '' Metric.ball 0 1)ᶜ.Nonempty) :
    boundaryDist f = Complex.koebeRadius (f '' Metric.ball 0 1) := by
  have hne : f '' Metric.ball 0 1 ≠ Set.univ := fun heq ↦ by simp [heq] at hcompl
  have hmem : (0 : ℂ) ∈ f '' Metric.ball 0 1 := ⟨0, Metric.mem_ball_self zero_lt_one, hf0⟩
  rw [boundaryDist_apply, hf0, Complex.koebeRadius_def,
    Metric.infDist_compl_eq_infDist_frontier hne hmem]

end MajorantAndDistance

/-! ### Closed-form power-series summation identities -/

section PowerSeriesSums

private lemma summable_nat_pow_mul_pow (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) :=
  summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg hr0] using hr1)

private lemma tsum_nat_pow_step {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r) * (∑' n : ℕ, (n : ℝ) ^ k * r ^ n) =
      r * ∑' n : ℕ, ((n + 1 : ℝ) ^ k - (n : ℝ) ^ k) * r ^ n := by
  have hf := summable_nat_pow_mul_pow k hr0 hr1
  have hf1 : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ k * r ^ (n + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hf
  have hrf : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ (n + 1)) := by
    simpa [pow_succ', mul_left_comm, mul_assoc] using hf.mul_left r
  have hshift : (∑' n : ℕ, (n : ℝ) ^ k * r ^ n) = ∑' n : ℕ, (n + 1 : ℝ) ^ k * r ^ (n + 1) := by
    rw [hf.tsum_eq_zero_add, Nat.cast_zero, zero_pow hk, zero_mul, zero_add]
    simp [Nat.cast_add, Nat.cast_one]
  have hmul : r * (∑' n : ℕ, (n : ℝ) ^ k * r ^ n) = ∑' n : ℕ, (n : ℝ) ^ k * r ^ (n + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ']; ring
  calc
    (1 - r) * (∑' n : ℕ, (n : ℝ) ^ k * r ^ n)
      = (∑' n : ℕ, (n : ℝ) ^ k * r ^ n) - r * ∑' n : ℕ, (n : ℝ) ^ k * r ^ n := by ring
    _ = (∑' n : ℕ, (n + 1 : ℝ) ^ k * r ^ (n + 1)) -
          ∑' n : ℕ, (n : ℝ) ^ k * r ^ (n + 1) := by rw [hmul, hshift]
    _ = ∑' n : ℕ, ((n + 1 : ℝ) ^ k - (n : ℝ) ^ k) * r ^ (n + 1) := by
          rw [← hf1.tsum_sub hrf]; exact tsum_congr fun n ↦ by ring
    _ = r * ∑' n : ℕ, ((n + 1 : ℝ) ^ k - (n : ℝ) ^ k) * r ^ n := by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ']; ring

private lemma hasSum_nat_pow_of_hasSum_diff {k : ℕ} (hk : k ≠ 0) {r S D : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hD : HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) ^ k - (n : ℝ) ^ k) * r ^ n) D)
    (hS : (1 - r) * S = r * D) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) S := by
  have htsum : (∑' n : ℕ, (n : ℝ) ^ k * r ^ n) = S :=
    mul_left_cancel₀ (sub_ne_zero.mpr hr1.ne')
      (by rw [tsum_nat_pow_step hk hr0 hr1, hD.tsum_eq, hS])
  exact htsum ▸ (summable_nat_pow_mul_pow k hr0 hr1).hasSum

/-- `HasSum` for `∑ n * r^n = r / (1 - r)^2` when `0 ≤ r < 1`. -/
theorem hasSum_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  simpa only [pow_one] using hasSum_nat_pow_of_hasSum_diff one_ne_zero hr0 hr1
    ((hasSum_geometric_of_lt_one hr0 hr1).congr_fun fun n ↦ by ring) (by field_simp [hne])

/-- Closed-form `tsum` for `∑' n, n * r^n` when `0 ≤ r < 1`. -/
theorem tsum_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) * r ^ n) = r / (1 - r) ^ 2 :=
  (hasSum_nat_mul_pow hr0 hr1).tsum_eq

/-- `HasSum` for `∑ n^2 * r^n = r * (1 + r) / (1 - r)^3` when `0 ≤ r < 1`. -/
theorem hasSum_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) (r * (1 + r) / (1 - r) ^ 3) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  refine hasSum_nat_pow_of_hasSum_diff (by decide) hr0 hr1
    ((((hasSum_nat_mul_pow hr0 hr1).mul_left 2).add
      (hasSum_geometric_of_lt_one hr0 hr1)).congr_fun fun n ↦ by ring) ?_
  field_simp [hne]; ring

/-- Closed-form `tsum` for `∑' n, n^2 * r^n` when `0 ≤ r < 1`. -/
theorem tsum_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) = r * (1 + r) / (1 - r) ^ 3 :=
  (hasSum_nat_sq_mul_pow hr0 hr1).tsum_eq

/-- `HasSum` for `∑ n^3 * r^n = r * (1 + 4 * r + r^2) / (1 - r)^4` when `0 ≤ r < 1`. -/
theorem hasSum_nat_cube_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 3 * r ^ n) (r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  refine hasSum_nat_pow_of_hasSum_diff (by decide) hr0 hr1
    (((((hasSum_nat_sq_mul_pow hr0 hr1).mul_left 3).add
      ((hasSum_nat_mul_pow hr0 hr1).mul_left 3)).add
      (hasSum_geometric_of_lt_one hr0 hr1)).congr_fun fun n ↦ by ring) ?_
  field_simp [hne]; ring

/-- Closed-form `tsum` for `∑' n, n^3 * r^n` when `0 ≤ r < 1`. -/
theorem tsum_nat_cube_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 3 * r ^ n) = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 :=
  (hasSum_nat_cube_mul_pow hr0 hr1).tsum_eq

private lemma hasSum_nat_pow_four_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 4 * r ^ n)
      (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  refine hasSum_nat_pow_of_hasSum_diff (by decide) hr0 hr1
    ((((((hasSum_nat_cube_mul_pow hr0 hr1).mul_left 4).add
      ((hasSum_nat_sq_mul_pow hr0 hr1).mul_left 6)).add
      ((hasSum_nat_mul_pow hr0 hr1).mul_left 4)).add
      (hasSum_geometric_of_lt_one hr0 hr1)).congr_fun fun n ↦ by ring) ?_
  field_simp [hne]; ring

/-- `HasSum` for `∑ n^5 * r^n = (r + 26 * r^2 + 66 * r^3 + 26 * r^4 + r^5) / (1 - r)^6`
when `0 ≤ r < 1`. -/
theorem hasSum_nat_pow_five_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 5 * r ^ n)
      ((r + 26 * r ^ 2 + 66 * r ^ 3 + 26 * r ^ 4 + r ^ 5) / (1 - r) ^ 6) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  refine hasSum_nat_pow_of_hasSum_diff (by decide) hr0 hr1
    (((((((hasSum_nat_pow_four_mul_pow hr0 hr1).mul_left 5).add
      ((hasSum_nat_cube_mul_pow hr0 hr1).mul_left 10)).add
      ((hasSum_nat_sq_mul_pow hr0 hr1).mul_left 10)).add
      ((hasSum_nat_mul_pow hr0 hr1).mul_left 5)).add
      (hasSum_geometric_of_lt_one hr0 hr1)).congr_fun fun n ↦ by ring) ?_
  field_simp [hne]; ring

/-- Closed-form `tsum` for `∑' n, n^5 * r^n` when `0 ≤ r < 1`. -/
theorem tsum_nat_pow_five_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 5 * r ^ n) =
      (r + 26 * r ^ 2 + 66 * r ^ 3 + 26 * r ^ 4 + r ^ 5) / (1 - r) ^ 6 :=
  (hasSum_nat_pow_five_mul_pow hr0 hr1).tsum_eq

/-- Reindexing an `if N ≤ n then f n else 0` series as `∑' k, f (k + N)`. -/
theorem tsum_ite_le_eq_tsum_add {α : Type*} [NormedAddCommGroup α]
    {f : ℕ → α} (hf : Summable f) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then f n else 0) = ∑' k : ℕ, f (k + N) := by
  let g : ℕ → α := fun n ↦ if N ≤ n then f n else 0
  have hgadd : (fun k : ℕ ↦ g (k + N)) = fun k : ℕ ↦ f (k + N) := by ext k; simp [g]
  have hg : Summable g := (summable_nat_add_iff N).mp (hgadd ▸ (summable_nat_add_iff N).mpr hf)
  have hsum := hg.sum_add_tsum_nat_add N
  have hrange : ∑ i ∈ Finset.range N, g i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [g, not_le.mpr (Finset.mem_range.mp hi)]
  rw [hrange, zero_add, hgadd] at hsum; exact hsum.symm

/-- Tail geometric sum `∑' n, (if N ≤ n then r^n else 0) = r^N / (1 - r)` for `0 ≤ r < 1`. -/
theorem tsum_tail_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then r ^ n else 0) = r ^ N / (1 - r) := by
  rw [tsum_ite_le_eq_tsum_add (summable_geometric_of_lt_one hr0 hr1) N]
  have hsum : HasSum (fun k : ℕ ↦ r ^ (k + N)) (r ^ N * (1 - r)⁻¹) :=
    ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ N)).congr_fun fun k ↦ by
      rw [pow_add, mul_comm]
  rw [hsum.tsum_eq, div_eq_mul_inv]

/-- Specialization of `tsum_tail_pow` at `N = 2`. -/
theorem tsum_tail_pow_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, if 2 ≤ n then r ^ n else 0) = r ^ 2 / (1 - r) := by
  simpa using tsum_tail_pow hr0 hr1 2

/-- Tail weighted geometric sum `∑' n, (if N ≤ n then n * r^n else 0)`. -/
theorem tsum_tail_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then (n : ℝ) * r ^ n else 0) =
      r ^ N * (N + r - N * r) / (1 - r) ^ 2 := by
  rw [tsum_ite_le_eq_tsum_add (by simpa using summable_nat_pow_mul_pow 1 hr0 hr1) N]
  have hsum : HasSum (fun k : ℕ ↦ ((k + N : ℕ) : ℝ) * r ^ (k + N))
      (r ^ N * (r / (1 - r) ^ 2) + r ^ N * N * (1 - r)⁻¹) :=
    (((hasSum_nat_mul_pow hr0 hr1).mul_left (r ^ N)).add
      ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ N * N))).congr_fun fun k ↦ by
        push_cast; rw [pow_add]; ring
  rw [hsum.tsum_eq]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hne]; ring

/-- Specialization of `tsum_tail_mul_pow` at `N = 2`: `(2 * r^2 - r^3) / (1 - r)^2`. -/
theorem tsum_tail_mul_pow_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, if 2 ≤ n then (n : ℝ) * r ^ n else 0) = (2 * r ^ 2 - r ^ 3) / (1 - r) ^ 2 := by
  rw [tsum_tail_mul_pow hr0 hr1 2]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hne]; ring

/-- Tail squared weighted geometric sum at `N = 2`:
`∑' n, (if 2 ≤ n then n^2 * r^n else 0) = r^2 * (4 - 3 * r + r^2) / (1 - r)^3`. -/
theorem tsum_tail_sq_mul_pow_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, if 2 ≤ n then (n : ℝ) ^ 2 * r ^ n else 0) =
      r ^ 2 * (4 - 3 * r + r ^ 2) / (1 - r) ^ 3 := by
  rw [tsum_ite_le_eq_tsum_add (summable_nat_pow_mul_pow 2 hr0 hr1) 2]
  have hsum : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ (k + 2))
      (r ^ 2 * (r * (1 + r) / (1 - r) ^ 3) + 4 * r ^ 2 * (r / (1 - r) ^ 2) +
        4 * r ^ 2 * (1 - r)⁻¹) :=
    ((((hasSum_nat_sq_mul_pow hr0 hr1).mul_left (r ^ 2)).add
      ((hasSum_nat_mul_pow hr0 hr1).mul_left (4 * r ^ 2))).add
      ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (4 * r ^ 2))).congr_fun fun k ↦ by
        push_cast; rw [pow_add]; ring
  rw [hsum.tsum_eq]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hne]; ring

end PowerSeriesSums

/-! ### Series norms and bounds for differential operators -/

section SeriesBounds

/-- Taylor series expansion in terms of `Complex.taylorCoeff` on `Metric.ball 0 1`. -/
theorem hasSum_taylorCoeff_on_ball {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeff φ n * w ^ n) (φ w) := by
  refine (Complex.hasSum_taylorSeries_on_ball hφ hw).congr_fun fun n ↦ ?_
  simp only [Complex.taylorCoeff_def, sub_zero, smul_eq_mul]; ring

/-- Unconditional summability of `n^k * ‖Complex.taylorCoeff φ n‖ * r^n` for `0 ≤ r < 1` when `φ`
is complex-differentiable on the open unit disc. -/
theorem summable_nat_pow_mul_norm_taylorCoeff_mul_pow {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖Complex.taylorCoeff φ n‖ * r ^ n) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    dsimp [ρ]; linarith
  have hlim :
      Tendsto (fun n : ℕ ↦ ‖Complex.taylorCoeff φ n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hasSum_taylorCoeff_on_ball hφ hρ_ball).summable.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0 hρ_pos.le
  have hq1 : r / ρ < 1 := (div_lt_one hρ_pos).mpr (by dsimp [ρ]; linarith)
  refine ((summable_nat_pow_mul_pow k hq0 hq1).mul_left C).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ ?_
  have hnC : ‖Complex.taylorCoeff φ n‖ * ρ ^ n ≤ C := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] using
      hC (Set.mem_range_self n)
  have hcancel : ρ ^ n * (r / ρ) ^ n = r ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ hρ_pos.ne']
  calc
    (n : ℝ) ^ k * ‖Complex.taylorCoeff φ n‖ * r ^ n
      = (n : ℝ) ^ k * ‖Complex.taylorCoeff φ n‖ * (ρ ^ n * (r / ρ) ^ n) := by rw [hcancel]
    _ = (‖Complex.taylorCoeff φ n‖ * ρ ^ n) * ((n : ℝ) ^ k * (r / ρ) ^ n) := by ring
    _ ≤ C * ((n : ℝ) ^ k * (r / ρ) ^ n) := mul_le_mul_of_nonneg_right hnC (by positivity)

/-- Unconditional summability of `n^k * (‖a_n‖ + ‖b_n‖) * r^n` on `[0, 1)` for analytic `h, g`. -/
theorem summable_nat_pow_mul_pair_of_analytic {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n) := by
  have hs₁ := summable_nat_pow_mul_norm_taylorCoeff_mul_pow hh.differentiableOn k hr0 hr1
  have hs₂ := summable_nat_pow_mul_norm_taylorCoeff_mul_pow hg.differentiableOn k hr0 hr1
  simpa only [mul_add, add_mul, mul_assoc] using hs₁.add hs₂

/-- Unconditional summability of `bohrMajorantPair h g r` on `[0, 1)` for analytic `h, g`. -/
theorem summable_bohrMajorantPair {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n) := by
  simpa only [pow_zero, one_mul] using summable_nat_pow_mul_pair_of_analytic hh hg 0 hr0 hr1

/-- Unconditional summability of `tailMajorantPair h g N r` on `[0, 1)` for analytic `h, g`. -/
theorem summable_tailMajorantPair {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      if N ≤ n then (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n else 0) :=
  (summable_bohrMajorantPair hh hg hr0 hr1).of_nonneg_of_le
    (fun n ↦ by split_ifs <;> positivity) (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- Summability of `n^k * (‖a_n‖ + ‖b_n‖) * r^n` under a constant bound `‖a_n‖ + ‖b_n‖ ≤ M`. -/
theorem summable_nat_pow_mul_pair_of_le {h g : ℂ → ℂ} {M : ℝ} (k : ℕ)
    (hle : ∀ n : ℕ, ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n) := by
  refine ((summable_nat_pow_mul_pow k hr0 hr1).mul_left M).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  calc (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n
      ≤ (n : ℝ) ^ k * M * r ^ n := by gcongr; exact hle n
    _ = M * ((n : ℝ) ^ k * r ^ n) := by ring

/-- Summability of `n^k * (‖a_n‖ + ‖b_n‖) * r^n` under a linear bound `‖a_n‖ + ‖b_n‖ ≤ M * n`. -/
theorem summable_nat_pow_mul_pair_of_le_mul {h g : ℂ → ℂ} {M : ℝ} (k : ℕ)
    (hle : ∀ n : ℕ, ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ M * n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n) := by
  refine ((summable_nat_pow_mul_pow (k + 1) hr0 hr1).mul_left M).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  calc (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n
      ≤ (n : ℝ) ^ k * (M * n) * r ^ n := by gcongr; exact hle n
    _ = M * ((n : ℝ) ^ (k + 1) * r ^ n) := by rw [pow_succ]; ring

/-- Summability of `bohrMajorantPair` terms when `‖a_n‖ + ‖b_n‖ ≤ M`. -/
theorem summable_pair_mul_pow_of_le {h g : ℂ → ℂ} {M : ℝ}
    (hle : ∀ n : ℕ, ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n) := by
  simpa only [pow_zero, one_mul] using summable_nat_pow_mul_pair_of_le 0 hle hr0 hr1

/-- Summability of `bohrMajorantPair` terms when `‖a_n‖ + ‖b_n‖ ≤ M * n`. -/
theorem summable_pair_mul_pow_of_le_mul {h g : ℂ → ℂ} {M : ℝ}
    (hle : ∀ n : ℕ, ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ M * n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * r ^ n) := by
  simpa only [pow_zero, one_mul] using summable_nat_pow_mul_pair_of_le_mul 0 hle hr0 hr1

/-- Taylor series `HasSum` expansion of `w * deriv φ w` on `Metric.ball 0 1`. -/
theorem hasSum_id_mul_deriv_on_ball {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1)) {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * Complex.taylorCoeff φ n * w ^ n) (w * deriv φ w) := by
  refine (hasSum_taylorCoeff_on_ball (analyticOnNhd_id.mul hφ.deriv).differentiableOn hw
    ).congr_fun fun n ↦ ?_
  rw [taylorCoeff_id_mul_deriv (hφ 0 (Metric.mem_ball_self zero_lt_one)) n]

private lemma hasSum_id_mul_deriv_sq_of_analytic {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1)) {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * Complex.taylorCoeff φ n * w ^ n)
      (w * deriv (fun u ↦ u * deriv φ u) w) := by
  refine (hasSum_id_mul_deriv_on_ball (analyticOnNhd_id.mul hφ.deriv) hw).congr_fun fun n ↦ ?_
  rw [taylorCoeff_id_mul_deriv (hφ 0 (Metric.mem_ball_self zero_lt_one)) n]; ring

/-- Taylor series `HasSum` expansion of `harmonicD f w` on `Metric.ball 0 1`. -/
theorem hasSum_harmonicD_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * Complex.taylorCoeff h n * w ^ n -
      starRingEnd ℂ ((n : ℂ) * Complex.taylorCoeff g n * w ^ n)) (harmonicD f w) := by
  have heq : harmonicD f w = w * deriv h w - starRingEnd ℂ (w * deriv g w) := by
    rw [harmonicD_congr_eqOn isOpen_ball hf hw,
      harmonicD_add_conj (hh w hw).differentiableAt (hg w hw).differentiableAt]
  exact heq ▸ (hasSum_id_mul_deriv_on_ball hh hw).sub
    ((hasSum_id_mul_deriv_on_ball hg hw).map (starRingEnd ℂ) Complex.continuous_conj)

/-- Taylor series `HasSum` expansion of `harmonicScriptD f w` on `Metric.ball 0 1`. -/
theorem hasSum_harmonicScriptD_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * Complex.taylorCoeff h n * w ^ n +
      starRingEnd ℂ ((n : ℂ) * Complex.taylorCoeff g n * w ^ n)) (harmonicScriptD f w) := by
  have heq : harmonicScriptD f w = w * deriv h w + starRingEnd ℂ (w * deriv g w) := by
    rw [harmonicScriptD_congr_eqOn isOpen_ball hf hw,
      harmonicScriptD_add_conj (hh w hw).differentiableAt (hg w hw).differentiableAt]
  exact heq ▸ (hasSum_id_mul_deriv_on_ball hh hw).add
    ((hasSum_id_mul_deriv_on_ball hg hw).map (starRingEnd ℂ) Complex.continuous_conj)

/-- Taylor series `HasSum` expansion of `harmonicD2 f w` on `Metric.ball 0 1`. -/
theorem hasSum_harmonicD2_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * Complex.taylorCoeff h n * w ^ n +
      starRingEnd ℂ ((n : ℂ) ^ 2 * Complex.taylorCoeff g n * w ^ n)) (harmonicD2 f w) := by
  have heq : harmonicD2 f w = w * deriv (fun u ↦ u * deriv h u) w +
      starRingEnd ℂ (w * deriv (fun u ↦ u * deriv g u) w) := by
    rw [harmonicD2_congr_eqOn isOpen_ball hf hw, harmonicD2_add_conj (hh w hw) (hg w hw)]
  exact heq ▸ (hasSum_id_mul_deriv_sq_of_analytic hh hw).add
    ((hasSum_id_mul_deriv_sq_of_analytic hg hw).map (starRingEnd ℂ) Complex.continuous_conj)

/-- Taylor series `HasSum` expansion of `harmonicScriptD2 f w` on `Metric.ball 0 1`. -/
theorem hasSum_harmonicScriptD2_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * Complex.taylorCoeff h n * w ^ n +
      starRingEnd ℂ ((n : ℂ) ^ 2 * Complex.taylorCoeff g n * w ^ n)) (harmonicScriptD2 f w) := by
  have heq : harmonicScriptD2 f w = w * deriv (fun u ↦ u * deriv h u) w +
      starRingEnd ℂ (w * deriv (fun u ↦ u * deriv g u) w) := by
    rw [harmonicScriptD2_congr_eqOn isOpen_ball hf hw,
      harmonicScriptD2_add_conj (hh w hw) (hg w hw)]
  exact heq ▸ (hasSum_id_mul_deriv_sq_of_analytic hh hw).add
    ((hasSum_id_mul_deriv_sq_of_analytic hg hw).map (starRingEnd ℂ) Complex.continuous_conj)

private lemma norm_le_tsum_of_hasSum_bound {h g : ℂ → ℂ} {val : ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) (k : ℕ) {s : ℕ → ℂ} (hs : HasSum s val)
    (hle : ∀ n : ℕ,
      ‖s n‖ ≤ (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n) :
    ‖val‖ ≤ ∑' n : ℕ,
        (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n := by
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hs_sum := summable_nat_pow_mul_pair_of_analytic hh hg k (norm_nonneg w) hw_lt
  have hsn : Summable (fun n ↦ ‖s n‖) := hs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖val‖ = ‖∑' n : ℕ, s n‖ := by rw [hs.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖s n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ,
          (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n :=
          hsn.tsum_le_tsum hle hs_sum

/-- Norm bound `‖f w‖ ≤ bohrMajorantPair h g ‖w‖` for `f = h + conj g` on `Metric.ball 0 1`. -/
theorem norm_add_conj_le_bohrMajorantPair {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    ‖f w‖ ≤ bohrMajorantPair h g ‖w‖ := by
  have hsum : HasSum (fun n : ℕ ↦ Complex.taylorCoeff h n * w ^ n +
      starRingEnd ℂ (Complex.taylorCoeff g n * w ^ n)) (f w) :=
    (hf hw).symm ▸ (hasSum_taylorCoeff_on_ball hh.differentiableOn hw).add
      ((hasSum_taylorCoeff_on_ball hg.differentiableOn hw).map
        (starRingEnd ℂ) Complex.continuous_conj)
  simpa only [pow_zero, one_mul, bohrMajorantPair_apply] using
    norm_le_tsum_of_hasSum_bound hh hg hw 0 hsum fun n ↦
      (norm_add_le _ _).trans_eq (by simp [norm_pow]; ring)

/-- Series norm bound for `harmonicD` on `Metric.ball 0 1`. -/
theorem norm_harmonicD_le_tsum {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    ‖harmonicD f w‖ ≤
      ∑' n : ℕ, (n : ℝ) * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n := by
  simpa only [pow_one] using norm_le_tsum_of_hasSum_bound hh hg hw 1
    (hasSum_harmonicD_of_add_conj hh hg hf hw) fun n ↦
      (norm_sub_le _ _).trans_eq (by simp [norm_pow]; ring)

/-- Series norm bound for `harmonicScriptD` on `Metric.ball 0 1`. -/
theorem norm_harmonicScriptD_le_tsum {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    ‖harmonicScriptD f w‖ ≤
      ∑' n : ℕ, (n : ℝ) * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n := by
  simpa only [pow_one] using norm_le_tsum_of_hasSum_bound hh hg hw 1
    (hasSum_harmonicScriptD_of_add_conj hh hg hf hw) fun n ↦
      (norm_add_le _ _).trans_eq (by simp [norm_pow]; ring)

/-- Series norm bound for `harmonicD2` on `Metric.ball 0 1`. -/
theorem norm_harmonicD2_le_tsum {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    ‖harmonicD2 f w‖ ≤
      ∑' n : ℕ,
        (n : ℝ) ^ 2 * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n :=
  norm_le_tsum_of_hasSum_bound hh hg hw 2 (hasSum_harmonicD2_of_add_conj hh hg hf hw) fun n ↦
    (norm_add_le _ _).trans_eq (by simp [norm_pow]; ring)

/-- Series norm bound for `harmonicScriptD2` on `Metric.ball 0 1`. -/
theorem norm_harmonicScriptD2_le_tsum {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hf : Set.EqOn f (fun w ↦ h w + starRingEnd ℂ (g w)) (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    ‖harmonicScriptD2 f w‖ ≤
      ∑' n : ℕ,
        (n : ℝ) ^ 2 * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n :=
  norm_le_tsum_of_hasSum_bound hh hg hw 2 (hasSum_harmonicScriptD2_of_add_conj hh hg hf hw)
    fun n ↦ (norm_add_le _ _).trans_eq (by simp [norm_pow]; ring)

end SeriesBounds

/-! ### Root existence and uniqueness on `(0, 1)` -/

section RootHelpers

/-- Existence and uniqueness of a root in `(0, 1)` for a continuous strictly increasing function
on `[0, 1)` with `G 0 < 0` and a positive value on `(0, 1)`. -/
theorem existsUnique_root_Ioo_of_continuousOn_strictMono_of_pos {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Set.Ico 0 1)) (hmono : StrictMonoOn G (Set.Ico 0 1))
    (h0 : G 0 < 0) (hpos : ∃ b ∈ Set.Ioo 0 1, 0 < G b) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ G r = 0 := by
  obtain ⟨b, hb, hGb⟩ := hpos
  have hsub : Set.Icc (0 : ℝ) b ⊆ Set.Ico 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb.2⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hb.1.le (hcont.mono hsub) ⟨h0, hGb⟩
  refine ⟨r, ⟨⟨hr_mem.1, hr_mem.2.trans hb.2⟩, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ ?_⟩
  exact (hmono.mono Set.Ioo_subset_Ico_self).injOn
    hr'_mem ⟨hr_mem.1, hr_mem.2.trans hb.2⟩ (hr'_eq.trans hr_eq.symm)

/-- Existence and uniqueness of a root in `(0, 1)` for a continuous strictly increasing function
on `[0, 1)` with `G 0 < 0` and `Tendsto G (𝓝[<] 1) atTop`. -/
theorem existsUnique_root_Ioo_of_continuousOn_strictMono {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Set.Ico 0 1)) (hmono : StrictMonoOn G (Set.Ico 0 1))
    (h0 : G 0 < 0) (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ G r = 0 :=
  existsUnique_root_Ioo_of_continuousOn_strictMono_of_pos hcont hmono h0
    ((Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (htop.eventually (Filter.Ioi_mem_atTop 0))).exists)

/-- Canonical unique root in `(0, 1)` of a continuous strictly increasing function on `[0, 1)`
satisfying `G 0 < 0` and `Tendsto G (𝓝[<] 1) atTop`. -/
noncomputable def uniqueRootIoo {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) : ℝ :=
  Classical.choose (existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop).exists

/-- The canonical root `uniqueRootIoo` belongs to `Set.Ioo 0 1`. -/
theorem uniqueRootIoo_mem_Ioo {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) :
    uniqueRootIoo hcont hmono h0 htop ∈ Set.Ioo 0 1 :=
  (Classical.choose_spec
    (existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop).exists).1

/-- Evaluating `G` at `uniqueRootIoo` yields `0`. -/
theorem uniqueRootIoo_eval_eq_zero {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) : G (uniqueRootIoo hcont hmono h0 htop) = 0 :=
  (Classical.choose_spec
    (existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop).exists).2

/-- For `0 ≤ r ≤ uniqueRootIoo`, we have `G r ≤ 0`. -/
theorem uniqueRootIoo_le_zero_of_le {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ uniqueRootIoo hcont hmono h0 htop) : G r ≤ 0 := by
  have hroot := uniqueRootIoo_mem_Ioo hcont hmono h0 htop
  rw [← uniqueRootIoo_eval_eq_zero hcont hmono h0 htop]
  exact hmono.monotoneOn ⟨hr0, hr.trans_lt hroot.2⟩ ⟨hroot.1.le, hroot.2⟩ hr

/-- For `0 ≤ r < uniqueRootIoo`, we have `G r < 0`. -/
theorem uniqueRootIoo_lt_zero_of_lt {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < uniqueRootIoo hcont hmono h0 htop) : G r < 0 := by
  have hroot := uniqueRootIoo_mem_Ioo hcont hmono h0 htop
  rw [← uniqueRootIoo_eval_eq_zero hcont hmono h0 htop]
  exact hmono ⟨hr0, hr.trans hroot.2⟩ ⟨hroot.1.le, hroot.2⟩ hr

/-- For `uniqueRootIoo < r < 1`, we have `0 < G r`. -/
theorem uniqueRootIoo_pos_of_gt {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) {r : ℝ}
    (hr : uniqueRootIoo hcont hmono h0 htop < r) (hr1 : r < 1) : 0 < G r := by
  have hroot := uniqueRootIoo_mem_Ioo hcont hmono h0 htop
  rw [← uniqueRootIoo_eval_eq_zero hcont hmono h0 htop]
  exact hmono ⟨hroot.1.le, hroot.2⟩ ⟨(hroot.1.trans hr).le, hr1⟩ hr

/-- Any root of `G` in `(0, 1)` equals `uniqueRootIoo`. -/
theorem uniqueRootIoo_eq_of_eq_zero {G : ℝ → ℝ} (hcont : ContinuousOn G (Set.Ico 0 1))
    (hmono : StrictMonoOn G (Set.Ico 0 1)) (h0 : G 0 < 0)
    (htop : Filter.Tendsto G (𝓝[<] 1) Filter.atTop) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hGr : G r = 0) : uniqueRootIoo hcont hmono h0 htop = r :=
  (existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop).unique
    ⟨uniqueRootIoo_mem_Ioo hcont hmono h0 htop,
      uniqueRootIoo_eval_eq_zero hcont hmono h0 htop⟩ ⟨hr, hGr⟩

end RootHelpers

end Papers.arxiv_2511_11064
