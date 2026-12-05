module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Uniform
public import Papers.arxiv_2507_03426.ElementaryResistance
public import Papers.arxiv_2507_03426.FiniteApproximation
public import Papers.arxiv_2507_03426.GraphHypergraphExamples
public import Papers.arxiv_2507_03426.ResistanceMetric

import PaperLib.MeasureTheory.Function.Lp.Clarkson
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# $p$-Resistance Forms, Kigami Quadratic Forms, and Hypergraph Counterexample

Formalization of Section 5.3, Remark 4.12(a), Remark 3.7 (after Corollary 3.6), and the
counterexample and sharp repair for Remark 5.12(a) of *Nonlinear resistance forms* by Simon
Puchert and Marcel Schmidt (`arXiv:2507.03426v1`), proved under standard Lean axioms.

## Main declarations

* **Asymmetric Luxemburg kernel classification (Remark 3.7 after Corollary 3.6)**:
  `Papers.arxiv_2507_03426.luxemburgKernel_four_options`.
* **Generalized $p$-contraction and $p$-resistance forms (Lemma 5.10 & Proposition 5.11)**:
  `Papers.arxiv_2507_03426.operatesOn_of_hasGenPContraction`,
  `Papers.arxiv_2507_03426.clarkson_luxemburgQuotient_of_isPResistanceForm`,
  `Papers.arxiv_2507_03426.uniformConvexSpace_luxemburgQuotient_of_isPResistanceForm`,
  `Papers.arxiv_2507_03426.isReflexiveModular_of_complete_uniformConvex_quotient`,
  `Papers.arxiv_2507_03426.isLeftContinuous_of_isPosHomogeneous`,
  `Papers.arxiv_2507_03426.isNonlinearResistanceForm_of_isPResistanceForm`.
* **Kigami quadratic resistance forms (Remark 4.12(a))**:
  `Papers.arxiv_2507_03426.IsKigamiResistanceForm`,
  `Papers.arxiv_2507_03426.isNonlinearResistanceForm_of_isKigamiResistanceForm`,
  `Papers.arxiv_2507_03426.tResistance_two_eq_elementaryResistance_sq_of_isKigamiResistanceForm`.
* **Remark 5.12(a) counterexample and sharp repair**:
  `Papers.arxiv_2507_03426.threeHyperedgeWeight`,
  `Papers.arxiv_2507_03426.not_hasGenPContraction_threeHyperedgeWeight`,
  `Papers.arxiv_2507_03426.not_forall_hypergraphForm_isPResistanceForm`,
  `Papers.arxiv_2507_03426.hasGenPContraction_two_hypergraphForm_of_card_le_two`,
  `Papers.arxiv_2507_03426.isPResistanceForm_hypergraphForm_of_card_le_two`.
* **Joint non-vacuity witness**:
  `Papers.arxiv_2507_03426.path3Weight`,
  `Papers.arxiv_2507_03426.path3_joint_witness`.

## Source correspondence

Read against `25_nonlinear_resistance_forms_2.tex`
(`arXiv:2507.03426v1`):
* Remark 3.7 after Corollary 3.6 (lines 1096--1098): four possibilities for the asymmetric Luxemburg
  kernel under finite elementary resistance.
* Remark 4.12(a) (line 1740): Kigami quadratic resistance forms as nonlinear resistance forms.
* Section 5.3 (`\label{lemma:contraction property for p resistance}`,
  `\label{proposition:p resistance}`, Remark 5.12(a), lines 2198--2247): Lemma 5.10, Proposition
  5.11, and Remark 5.12(a).

## Formalization notes

Remark 5.12(a) (`25_nonlinear_resistance_forms_2.tex:2243`, `arXiv:2507.03426v1`) asserts that
under the local summability condition of Proposition 5.5, the hypergraph form $\mathcal{E}_\mu$ is
a $2$-resistance form. A single $3$-vertex hyperedge (`threeHyperedgeWeight`) satisfies
connectedness, local summability, and `IsNonlinearResistanceForm`, yet fails the generalized
$2$-contraction property $(\mathrm{RF5})_2$ (`not_hasGenPContraction_threeHyperedgeWeight`,
`not_forall_hypergraphForm_isPResistanceForm`). Restricting to hyperedges of cardinality at most $2$
repairs the claim (`isPResistanceForm_hypergraphForm_of_card_le_two`); see
`Papers/arxiv_2507_03426/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Remark 3.7 (after Corollary 3.6): Four Options for the Asymmetric Luxemburg Kernel -/

section AsymmetricKernel

/-- **Remark 3.7 (after Corollary 3.6)** (lines 1096--1098): when $R_{\mathcal{E}}(x,y) < \infty$
for all $x,y \in X$, the Luxemburg kernel $\{f \in \mathcal{F}(X) \mid \|f\|_L = 0\}$ can only be
one of the four cones $\{0\}$, $[0,\infty)\cdot\mathbf{1}$, $(-\infty,0]\cdot\mathbf{1}$, or
$\mathbb{R}\cdot\mathbf{1}$. -/
theorem luxemburgKernel_four_options {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hR : ∀ x y : X, elementaryResistance ℰ x y < ⊤) :
    let K : Set (X → ℝ) := {f : X → ℝ | Convex.luxemburgFunctional ℰ f = 0}
    K = {0} ∨ K = {f : X → ℝ | ∃ c : ℝ, 0 ≤ c ∧ f = Function.const X c} ∨
      K = {f : X → ℝ | ∃ c : ℝ, c ≤ 0 ∧ f = Function.const X c} ∨
      K = (constSubmodule X : Set (X → ℝ)) := by
  intro K
  have hsub : ∀ f ∈ K, f ∈ constSubmodule X := fun f hf ↦
    mem_constSubmodule_of_luxemburgFunctional_eq_zero hℰ hR
      ((hℰ.luxemburgFunctional_lt_top_iff f).mp (by rw [hf]; exact ENNReal.zero_lt_top)) hf
  have h0K : (0 : X → ℝ) ∈ K := hℰ.luxemburgFunctional_zero
  have hcone : ∀ (c : ℝ), 0 ≤ c → ∀ {f : X → ℝ}, f ∈ K → c • f ∈ K := fun c hc f hf ↦ by
    change Convex.luxemburgFunctional ℰ (c • f) = 0
    rw [hℰ.luxemburgFunctional_smul f hc, hf, mul_zero]
  have hpos_smul (c : ℝ) : c • Function.const X (1 : ℝ) = Function.const X c := by ext; simp
  have hneg_smul (c : ℝ) : (-c) • Function.const X (-1 : ℝ) = Function.const X c := by ext; simp
  have hinv_pos {c : ℝ} (hc : c ≠ 0) : c⁻¹ • Function.const X c = Function.const X (1 : ℝ) := by
    ext; simp [inv_mul_cancel₀ hc]
  have hinv_neg {c : ℝ} (hc : c ≠ 0) :
      (-c)⁻¹ • Function.const X c = Function.const X (-1 : ℝ) := by
    ext; simp [inv_mul_cancel₀ hc]
  by_cases hp : Function.const X (1 : ℝ) ∈ K <;> by_cases hn : Function.const X (-1 : ℝ) ∈ K
  · refine Or.inr (Or.inr (Or.inr (Set.Subset.antisymm hsub fun f hf ↦ ?_)))
    obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff f).mp hf
    rcases le_total 0 c with hc | hc
    · exact hpos_smul c ▸ hcone c hc hp
    · exact hneg_smul c ▸ hcone (-c) (neg_nonneg.mpr hc) hn
  · refine Or.inr (Or.inl (Set.ext fun f ↦ ⟨fun hf ↦ ?_, ?_⟩))
    · obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff f).mp (hsub f hf)
      refine ⟨c, ?_, rfl⟩
      by_contra hlt; push Not at hlt
      exact hn (hinv_neg hlt.ne ▸ hcone (-c)⁻¹ (inv_pos.mpr (neg_pos.mpr hlt)).le hf)
    · rintro ⟨c, hc, rfl⟩
      exact hpos_smul c ▸ hcone c hc hp
  · refine Or.inr (Or.inr (Or.inl (Set.ext fun f ↦ ⟨fun hf ↦ ?_, ?_⟩)))
    · obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff f).mp (hsub f hf)
      refine ⟨c, ?_, rfl⟩
      by_contra hlt; push Not at hlt
      exact hp (hinv_pos hlt.ne' ▸ hcone c⁻¹ (inv_pos.mpr hlt).le hf)
    · rintro ⟨c, hc, rfl⟩
      exact hneg_smul c ▸ hcone (-c) (neg_nonneg.mpr hc) hn
  · refine Or.inl (Set.ext fun f ↦ ⟨fun hf ↦ ?_, fun hf ↦ hf.symm ▸ h0K⟩)
    obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff f).mp (hsub f hf)
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · exact absurd (hinv_neg hlt.ne ▸ hcone (-c)⁻¹ (inv_pos.mpr (neg_pos.mpr hlt)).le hf) hn
    · rfl
    · exact absurd (hinv_pos hgt.ne' ▸ hcone c⁻¹ (inv_pos.mpr hgt).le hf) hp

end AsymmetricKernel

/-! ### 2. Lemma 5.10 & Proposition 5.11: Generalized $p$-Contraction and $p$-Resistance Forms -/

section PResistance

private lemma norm_toLp_nonneg (q : ℝ≥0∞) {d : ℕ} (v : Fin d → ℝ) :
    0 ≤ ‖WithLp.toLp q v‖ := by
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [PiLp.norm_eq_ciSup]
    by_cases hd : IsEmpty (Fin d)
    · simp
    · have _ : Nonempty (Fin d) := not_isEmpty_iff.mp hd
      exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (Classical.arbitrary _)
        (norm_nonneg _)
  · rcases eq_or_ne q 0 with rfl | hq0
    · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hq0 hqtop)]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

private lemma norm_toLp_zero (q : ℝ≥0∞) (d : ℕ) :
    ‖WithLp.toLp q (fun _ : Fin d ↦ (0 : ℝ))‖ = 0 := by
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [PiLp.norm_eq_ciSup]; simp
  · rcases eq_or_ne q 0 with rfl | hq0
    · rw [PiLp.norm_eq_card]; simp
    · have hqp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      rw [PiLp.norm_eq_sum hqp]
      simp [Real.zero_rpow hqp.ne', Real.zero_rpow (inv_pos.mpr hqp).ne']

private lemma norm_toLp_fin2_rpow {r : ℝ} (hr : 0 < r) (v : Fin 2 → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal r) v‖ ^ r = |v 0| ^ r + |v 1| ^ r := by
  have htr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [PiLp.norm_eq_sum (by rw [htr]; exact hr), htr, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one]

private lemma norm_toLp_fin2_eq {r : ℝ} (hr : 0 < r) (v : Fin 2 → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal r) v‖ = (|v 0| ^ r + |v 1| ^ r) ^ (1 / r) := by
  have htr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [PiLp.norm_eq_sum (by rw [htr]; exact hr), htr, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]

/-- **Lemma 5.10**: If $\mathcal{E}$ satisfies the generalized $p$-contraction property ($p \ge 1$),
then every normal contraction operates on $\mathcal{E}$. -/
theorem operatesOn_of_hasGenPContraction {X : Type*} {p : ℝ} (hp : 1 ≤ p) {ℰ : (X → ℝ) → ℝ≥0∞}
    (hcon : HasGenPContraction p ℰ) {C : ℝ → ℝ} (hC : ProbabilityTheory.IsNormalContraction C) :
    Convex.OperatesOn ℰ C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv_pow : Convex.IsGroundedConvex (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ p)) := by
    rw [Convex.isGroundedConvex_iff]
    refine ⟨by simp [Real.zero_rpow hp0.ne'], fun x y a b ha hb hab ↦ ?_⟩
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| := (abs_add_le _ _).trans
      (add_le_add (by rw [abs_mul, abs_of_nonneg ha]) (by rw [abs_mul, abs_of_nonneg hb]))
    have hpow := Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
    have hcv := (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y))
      ha hb hab
    simp only [smul_eq_mul] at hcv
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (by positivity)) (mul_nonneg hb (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hpow.trans hcv)
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    ![(v 0 + v 1) / 2 + C ((v 0 - v 1) / 2), (v 0 + v 1) / 2 - C ((v 0 - v 1) / 2)]
  have hT0 : T 0 = 0 := by ext i; fin_cases i <;> simp [T, hC.map_zero]
  have hTlip : ∀ x y : Fin 2 → ℝ,
      ‖WithLp.toLp (ENNReal.ofReal p) (T x - T y)‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p) (x - y)‖ := by
    intro x y
    set a := (x 0 + x 1) / 2 - (y 0 + y 1) / 2
    set b := (x 0 - x 1) / 2 - (y 0 - y 1) / 2
    set d := C ((x 0 - x 1) / 2) - C ((y 0 - y 1) / 2)
    have hlip : |d| ≤ |b| := hC.abs_sub_le _ _
    set lam : ℝ := if b = 0 then 0 else d / b
    have hlam_abs : |lam| ≤ 1 := by
      by_cases hb : b = 0
      · simp [lam, hb]
      · simp only [lam, hb, ↓reduceIte, abs_div]; exact (div_le_one (abs_pos.mpr hb)).mpr hlip
    have hlam_mul : lam • b = d := by
      simp only [smul_eq_mul]
      by_cases hb : b = 0
      · simp [lam, hb, show d = 0 by simpa [hb] using hlip]
      · simp only [lam, hb, ↓reduceIte]; exact div_mul_cancel₀ d hb
    have hle_enn := hconv_pow.add_smul_add_sub_smul_le a b hlam_abs
    rw [hlam_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle_enn
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    have h1 : (T x - T y) 0 = a + d := by simp [T, a, d]; ring
    have h2 : (T x - T y) 1 = a - d := by simp [T, a, d]; ring
    have h3 : (x - y) 0 = a + b := by simp [a, b]; ring
    have h4 : (x - y) 1 = a - b := by simp [a, b]; ring
    rw [norm_toLp_fin2_eq hp0, norm_toLp_fin2_eq hp0, h1, h2, h3, h4]
    exact Real.rpow_le_rpow (by positivity) hle_real (by positivity)
  rw [Convex.operatesOn_iff]; intro f g
  by_cases hfg : ℰ (f + g) = ⊤ ∨ ℰ (f - g) = ⊤
  · rcases hfg with h | h <;> simp [h]
  · push Not at hfg
    have hdom : ∀ i : Fin 2, (![f + g, f - g] : Fin 2 → X → ℝ) i ∈ Convex.modularDomain ℰ := by
      intro i; fin_cases i
      · exact (Convex.mem_modularDomain_iff_ne_top _ _).mpr hfg.1
      · exact (Convex.mem_modularDomain_iff_ne_top _ _).mpr hfg.2
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    obtain ⟨hTdom, hTnorm⟩ := (hasGenPContraction_def p ℰ ▸ hcon) h1p le_rfl le_rfl T hT0 hTlip
      ![f + g, f - g] hdom
    have hTf0 : (fun x ↦ T (fun i ↦ ![f + g, f - g] i x) 0) = f + C ∘ g := by
      ext x; simp [T]
    have hTf1 : (fun x ↦ T (fun i ↦ ![f + g, f - g] i x) 1) = f - C ∘ g := by
      ext x; simp [T]
    have hpow := Real.rpow_le_rpow (norm_toLp_nonneg _ _) hTnorm hp0.le
    rw [norm_toLp_fin2_rpow hp0, norm_toLp_fin2_rpow hp0] at hpow
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hTf0, hTf1] at hpow
    have hsimp (u : X → ℝ) : |(ℰ u).toReal ^ (1 / p)| ^ p = (ℰ u).toReal := by
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg, one_div,
        inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    rw [hsimp, hsimp, hsimp, hsimp] at hpow
    have hdom0 : ℰ (f + C ∘ g) ≠ ⊤ :=
      (Convex.mem_modularDomain_iff_ne_top _ _).mp (hTf0 ▸ hTdom 0)
    have hdom1 : ℰ (f - C ∘ g) ≠ ⊤ :=
      (Convex.mem_modularDomain_iff_ne_top _ _).mp (hTf1 ▸ hTdom 1)
    rw [← ENNReal.ofReal_toReal hdom0, ← ENNReal.ofReal_toReal hdom1,
      ← ENNReal.ofReal_toReal hfg.1, ← ENNReal.ofReal_toReal hfg.2,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hpow

/-- Scalar Clarkson inequality for $r \ge 2$ and Hölder conjugate $s$:
$|a + b|^r + |a - b|^r \le 2(|a|^s + |b|^s)^{r - 1}$, instantiated from
`MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le_two_mul_rpow_add`. -/
private lemma scalar_clarkson_ge_two {r s : ℝ} (hr : 2 ≤ r) (hrs : r.HolderConjugate s) (a b : ℝ) :
    |a + b| ^ r + |a - b| ^ r ≤ 2 * (|a| ^ s + |b| ^ s) ^ (r - 1) := by
  let _ : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ ENNReal.ofReal r := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ r)
  have _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨h1r⟩
  have hμ_univ : μ.real Set.univ = 1 := by
    simp [μ, Measure.real, Measure.dirac_apply' _ MeasurableSet.univ]
  have hnorm (c : ℝ) : ‖Lp.const (ENNReal.ofReal r) μ c‖ = |c| := by
    rw [Lp.norm_const' (p := ENNReal.ofReal r) (μ := μ) (c := c)
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      hμ_univ, Real.one_rpow, mul_one, Real.norm_eq_abs]
  have hcl := MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le_two_mul_rpow_add (μ := μ)
    (E := ℝ) hr hrs (Lp.const (ENNReal.ofReal r) μ a) (Lp.const (ENNReal.ofReal r) μ b)
  rw [← map_add, ← map_sub, hnorm, hnorm, hnorm, hnorm] at hcl
  exact hcl

/-- **Clarkson inequality for $p$-resistance forms**: for $1 < p < \infty$, $q = p/(p-1)$,
$r = \max(p, q) \ge 2$, and $s = \min(p, q) \in (1, 2]$, the Luxemburg quotient of a
$p$-resistance form satisfies $\|u + v\|^r + \|u - v\|^r \le 2(\|u\|^s + \|v\|^s)^{r - 1}$. -/
theorem clarkson_luxemburgQuotient_of_isPResistanceForm {X : Type*} {p : ℝ} (hp : 1 < p)
    {ℰ : (X → ℝ) → ℝ≥0∞} (hP : IsPResistanceForm p hp ℰ) :
    let q := p / (p - 1)
    let r := max p q
    let s := min p q
    ∀ u v : LuxemburgQuotient (hP.seminorm.groundedConvex hp.le)
        (hP.seminorm.even (zero_lt_one.trans hp)),
      ‖u + v‖ ^ r + ‖u - v‖ ^ r ≤ 2 * (‖u‖ ^ s + ‖v‖ ^ s) ^ (r - 1) := by
  intro q r s u v
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    dsimp only [q]; field_simp; ring
  have hq1 : 1 < q := hpq.symm.lt
  have hrs : r.HolderConjugate s := by
    rcases le_total p q with hle | hle
    · simp only [r, s, max_eq_right hle, min_eq_left hle]; exact hpq.symm
    · simp only [r, s, max_eq_left hle, min_eq_right hle]; exact hpq
  have hr2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    have hltp : p < 2 := (le_max_left p q).trans_lt hlt
    have hltq : q < 2 := (le_max_right p q).trans_lt hlt
    have h1 : (2 : ℝ)⁻¹ < p⁻¹ := inv_strictAnti₀ hp0 hltp
    have h2 : (2 : ℝ)⁻¹ < q⁻¹ := inv_strictAnti₀ (zero_lt_one.trans hq1) hltq
    linarith [hpq.inv_add_inv_eq_one]
  have hs1 : 1 < s := lt_min hp hq1
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsr : s * (r - 1) = r := by
    have hinv := hrs.inv_add_inv_eq_one
    have : r ≠ 0 := hr0.ne'
    have : s ≠ 0 := hs0.ne'
    field_simp at hinv; linarith
  let c : ℝ := (2 : ℝ) ^ (-(1 / r))
  have hc0 : 0 < c := by positivity
  have hcr : c ^ r = 2⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul zero_le_two, neg_mul, one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_neg_one]
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![c * (w 0 + w 1), c * (w 0 - w 1)]
  have hT0 : T 0 = 0 := by ext i; fin_cases i <;> simp [T]
  have hTlip : ∀ x y : Fin 2 → ℝ,
      ‖WithLp.toLp (ENNReal.ofReal r) (T x - T y)‖ ≤ ‖WithLp.toLp (ENNReal.ofReal s) (x - y)‖ := by
    intro x y
    set a := x 0 - y 0; set b := x 1 - y 1
    have h0 : (T x - T y) 0 = c * (a + b) := by simp [T, a, b]; ring
    have h1 : (T x - T y) 1 = c * (a - b) := by simp [T, a, b]; ring
    have hlhs : ‖WithLp.toLp (ENNReal.ofReal r) (T x - T y)‖ ^ r =
        2⁻¹ * (|a + b| ^ r + |a - b| ^ r) := by
      rw [norm_toLp_fin2_rpow hr0, h0, h1, abs_mul, abs_mul, abs_of_pos hc0,
        Real.mul_rpow hc0.le (abs_nonneg _), Real.mul_rpow hc0.le (abs_nonneg _),
        hcr, ← mul_add]
    have hrhs : ‖WithLp.toLp (ENNReal.ofReal s) (x - y)‖ ^ r =
        (|a| ^ s + |b| ^ s) ^ (r - 1) := by
      rw [norm_toLp_fin2_eq hs0, ← Real.rpow_mul (by positivity),
        show 1 / s * r = r - 1 by
          have : s ≠ 0 := hs0.ne'; field_simp; linarith [hsr]]
      rfl
    have hpow : ‖WithLp.toLp (ENNReal.ofReal r) (T x - T y)‖ ^ r ≤
        ‖WithLp.toLp (ENNReal.ofReal s) (x - y)‖ ^ r := by
      rw [hlhs, hrhs]
      have hcl := scalar_clarkson_ge_two hr2 hrs a b
      linarith
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg (norm_toLp_nonneg _ _) r) hpow
      (one_div_nonneg.mpr hr0.le)
    rw [← Real.rpow_mul (norm_toLp_nonneg _ _), ← Real.rpow_mul (norm_toLp_nonneg _ _), one_div,
      mul_inv_cancel₀ hr0.ne', Real.rpow_one, Real.rpow_one] at hfin
    exact hfin
  have hconv := hP.seminorm.groundedConvex hp.le
  have heven := hP.seminorm.even hp0
  have hhom := hP.seminorm.isPosHomogeneous hp0
  obtain ⟨f, rfl⟩ := surjective_mkLuxemburgQuotient hconv heven u
  obtain ⟨g, rfl⟩ := surjective_mkLuxemburgQuotient hconv heven v
  have hdom_eq := modularCone_eq_modularDomain_of_isPosHomogeneous hconv hhom
  have hfdom : f.1 ∈ Convex.modularDomain ℰ :=
    hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp f.2
  have hgdom : g.1 ∈ Convex.modularDomain ℰ :=
    hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp g.2
  have h1s : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs1.le
  have hsp : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal (min_le_left p q)
  have hpr : ENNReal.ofReal p ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (le_max_left p q)
  obtain ⟨_, hTnorm⟩ := (hasGenPContraction_def p ℰ ▸ hP.genPContraction) h1s hsp hpr T hT0 hTlip
    ![f.1, g.1] fun i ↦ by fin_cases i; exacts [hfdom, hgdom]
  have hnorm_eq (z : hconv.modularConeSubmodule heven) :
      ‖mkLuxemburgQuotient hconv heven z‖ = (ℰ z.1).toReal ^ (1 / p) := by
    rw [norm_mkLuxemburgQuotient, luxemburgFunctional_eq_rpow hp0 hhom z.1,
      ENNReal.toReal_rpow]
  have hTf0 : (fun x ↦ T (fun i ↦ ![f.1, g.1] i x) 0) = c • (f + g).1 := by
    ext x; simp [T]
  have hTf1 : (fun x ↦ T (fun i ↦ ![f.1, g.1] i x) 1) = c • (f - g).1 := by
    ext x; simp [T]
  have hEsmul (z : hconv.modularConeSubmodule heven) :
      (ℰ (c • z.1)).toReal ^ (1 / p) = c * (ℰ z.1).toReal ^ (1 / p) := by
    rw [hP.seminorm.rpow_smul c (hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp z.2),
      abs_of_pos hc0]
  have hpow := Real.rpow_le_rpow (norm_toLp_nonneg _ _) hTnorm hr0.le
  rw [norm_toLp_fin2_rpow hr0, norm_toLp_fin2_eq hs0, ← Real.rpow_mul (by positivity),
    show 1 / s * r = r - 1 by have : s ≠ 0 := hs0.ne'; field_simp; linarith [hsr]] at hpow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hTf0, hTf1, hEsmul,
    abs_mul, abs_of_pos hc0] at hpow
  rw [← map_add, ← map_sub, hnorm_eq (f + g), hnorm_eq (f - g), hnorm_eq f, hnorm_eq g]
  have habs (t : ℝ) (ht : 0 ≤ t) : |t| = t := abs_of_nonneg ht
  simp only [habs _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hpow
  rw [Real.mul_rpow hc0.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    Real.mul_rpow hc0.le (Real.rpow_nonneg ENNReal.toReal_nonneg _), hcr] at hpow
  linarith

/-- Any normed additive group satisfying a Clarkson inequality
$\|u + v\|^r + \|u - v\|^r \le 2(\|u\|^s + \|v\|^s)^{r - 1}$ with $r \ge 2$ is uniformly
convex. -/
theorem uniformConvexSpace_of_clarkson {E : Type*} [NormedAddCommGroup E]
    {r s : ℝ} (hr : 2 ≤ r)
    (hcl : ∀ u v : E, ‖u + v‖ ^ r + ‖u - v‖ ^ r ≤ 2 * (‖u‖ ^ s + ‖v‖ ^ s) ^ (r - 1)) :
    UniformConvexSpace E := by
  have hr0 : 0 < r := by linarith
  refine ⟨fun ε hε ↦ ?_⟩
  set e : ℝ := min ε 1
  have he0 : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right ε 1
  have h2r : e ^ r < (2 : ℝ) ^ r := Real.rpow_lt_rpow he0.le (by linarith) hr0
  have hsub_pos : 0 < (2 : ℝ) ^ r - e ^ r := sub_pos.mpr h2r
  have hroot_lt : ((2 : ℝ) ^ r - e ^ r) ^ (1 / r) < 2 := by
    calc ((2 : ℝ) ^ r - e ^ r) ^ (1 / r)
        < ((2 : ℝ) ^ r) ^ (1 / r) :=
          Real.rpow_lt_rpow hsub_pos.le (by linarith [Real.rpow_pos_of_pos he0 r]) (by positivity)
      _ = 2 := by rw [← Real.rpow_mul zero_le_two, one_div, mul_inv_cancel₀ hr0.ne', Real.rpow_one]
  refine ⟨2 - ((2 : ℝ) ^ r - e ^ r) ^ (1 / r), sub_pos.mpr hroot_lt, fun x hx y hy hxy ↦ ?_⟩
  have hcl_xy := hcl x y
  rw [hx, hy, Real.one_rpow, one_add_one_eq_two,
    show (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring] at hcl_xy
  have hsub_le : e ^ r ≤ ‖x - y‖ ^ r :=
    Real.rpow_le_rpow he0.le ((min_le_left ε 1).trans hxy) hr0.le
  have hadd_le : ‖x + y‖ ^ r ≤ (2 : ℝ) ^ r - e ^ r := by linarith
  have hfin := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) r) hadd_le
    (one_div_nonneg.mpr hr0.le)
  rw [← Real.rpow_mul (norm_nonneg _), show r * (1 / r) = 1 by field_simp,
    Real.rpow_one] at hfin
  linarith

/-- The Luxemburg quotient of a $p$-resistance form ($1 < p < \infty$) is uniformly convex. -/
theorem uniformConvexSpace_luxemburgQuotient_of_isPResistanceForm {X : Type*} {p : ℝ} (hp : 1 < p)
    {ℰ : (X → ℝ) → ℝ≥0∞} (hP : IsPResistanceForm p hp ℰ) :
    UniformConvexSpace (LuxemburgQuotient (hP.seminorm.groundedConvex hp.le)
      (hP.seminorm.even (zero_lt_one.trans hp))) := by
  have hr2 : 2 ≤ max p (p / (p - 1)) := by
    by_contra hlt; push Not at hlt
    have hltp : p < 2 := (le_max_left _ _).trans_lt hlt
    have hltq : p / (p - 1) < 2 := (le_max_right _ _).trans_lt hlt
    rw [div_lt_iff₀ (sub_pos.mpr hp)] at hltq
    linarith
  exact uniformConvexSpace_of_clarkson hr2
    (clarkson_luxemburgQuotient_of_isPResistanceForm hp hP)

/-- If the Luxemburg quotient of a symmetric grounded convex functional is complete and uniformly
convex, then the functional is reflexive (Milman--Pettis via
`TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace`). -/
theorem isReflexiveModular_of_complete_uniformConvex_quotient {V : Type*} [AddCommGroup V]
    [Module ℝ V] {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    [CompleteSpace (LuxemburgQuotient hρ hsym)]
    [UniformConvexSpace (LuxemburgQuotient hρ hsym)] :
    IsReflexiveModular hρ hsym := by
  rw [isReflexiveModular_iff_surjective_inclusionInDoubleDual]
  let p := hρ.luxemburgSeminorm hsym
  have hsurj : Function.Surjective p.localQuotientToCompletion := by
    have hclosed : IsClosed (Set.range p.localQuotientToCompletion) :=
      p.localQuotientToCompletion.isometry.isUniformInducing.isComplete_range.isClosed
    have hrange : Set.range p.localQuotientToCompletion = Set.univ := by
      rw [← hclosed.closure_eq, p.denseRange_localQuotientToCompletion.closure_eq]
    intro y
    exact Set.mem_range.mp (hrange.symm ▸ Set.mem_univ y)
  let e : p.LocalQuotient ≃ₗᵢ[ℝ] p.LocalCompletion :=
    LinearIsometryEquiv.ofSurjective p.localQuotientToCompletion hsurj
  have _ : UniformConvexSpace p.LocalCompletion := ⟨fun ε hε ↦ by
    obtain ⟨δ, hδ, huc⟩ := UniformConvexSpace.uniform_convex (E := p.LocalQuotient) hε
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have h := huc (x := e.symm x) (by simpa using hx) (y := e.symm y) (by simpa using hy)
      (by simpa [← map_sub] using hxy)
    simpa [← map_add] using h⟩
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Any positively $p$-homogeneous functional is radially left-continuous. -/
theorem isLeftContinuous_of_isPosHomogeneous {V : Type*} [SMul ℝ V] {p : ℝ}
    {ρ : V → ℝ≥0∞} (hhom : Convex.IsPosHomogeneous p ρ) : Convex.IsLeftContinuous ρ := by
  rw [Convex.isLeftContinuous_iff]; intro x
  have hpow : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ p)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ ENNReal.ofReal (r ^ p)) 1 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)))
    simpa [Real.one_rpow] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ p) * ρ x) (𝓝[<] 1) (𝓝 (ρ x)) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hpow (Or.inl one_ne_zero)
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (hhom.smul x hr.1.le).symm

/-- **Proposition 5.11**: Every $p$-resistance form ($1 < p < \infty$) in the sense of
Kajino--Shimizu is a nonlinear resistance form. -/
theorem isNonlinearResistanceForm_of_isPResistanceForm {X : Type*} {p : ℝ} (hp : 1 < p)
    {ℰ : (X → ℝ) → ℝ≥0∞} (hP : IsPResistanceForm p hp ℰ) :
    IsNonlinearResistanceForm ℰ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hconv := hP.seminorm.groundedConvex hp.le
  have heven := hP.seminorm.even hp0
  have hhom := hP.seminorm.isPosHomogeneous hp0
  have _ : CompleteSpace (LuxemburgQuotient hconv heven) := hP.completeQuotient
  have _ : UniformConvexSpace (LuxemburgQuotient hconv heven) :=
    uniformConvexSpace_luxemburgQuotient_of_isPResistanceForm hp hP
  have hrefl : IsReflexiveModular hconv heven :=
    isReflexiveModular_of_complete_uniformConvex_quotient hconv heven
  have hker : luxemburgKernelSubmodule hconv heven = constSubmodule X := by
    ext f
    rw [mem_luxemburgKernelSubmodule_iff, luxemburgFunctional_eq_rpow hp0 hhom f,
      ENNReal.rpow_eq_zero_iff]
    have h0 : ℰ f = 0 ↔ f ∈ (constSubmodule X : Set (X → ℝ)) := by
      rw [← hP.seminorm.ker_eq_const]; rfl
    rw [← SetLike.mem_coe, ← h0]
    exact ⟨fun h ↦ h.elim And.left fun h2 ↦ absurd h2.2 (not_lt.mpr (by positivity)),
      fun h ↦ Or.inl ⟨h, by positivity⟩⟩
  have hlsc : LowerSemicontinuous ℰ :=
    (lowerSemicontinuous_iff_completeSpace_of_const_kernel hconv heven hrefl hker
      hP.elementaryResistance_lt_top).mpr
      ⟨hP.completeQuotient, isLeftContinuous_of_isPosHomogeneous hhom⟩
  exact ⟨hconv, hlsc, hP.elementaryResistance_lt_top,
    fun _ hC ↦ operatesOn_of_hasGenPContraction hp.le hP.genPContraction hC⟩

end PResistance

/-! ### 3. Remark 4.12(a): Kigami Quadratic Resistance Forms -/

section KigamiForms

/-- A quadratic resistance form in the sense of Kigami (Remark 4.12(a)): a $2$-homogeneous
functional satisfying $(\mathrm{RF1})_2$, the parallelogram identity, completeness of
$D(\mathcal{E}) / \mathbb{R} \cdot \mathbf{1}$, point separation, finite elementary resistance,
and the Markov truncation contraction $\mathcal{E}(f \wedge 1) \le \mathcal{E}(f)$. -/
structure IsKigamiResistanceForm {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) : Prop where
  /-- $\ker \mathcal{E} = \mathbb{R}\cdot\mathbf{1}$ and $\mathcal{E}^{1/2}$ is a seminorm on
  $D(\mathcal{E})$. -/
  seminorm : PFormSeminorm 2 ℰ
  /-- Parallelogram identity $\mathcal{E}(f + g) + \mathcal{E}(f - g) =
  2\mathcal{E}(f) + 2\mathcal{E}(g)$. -/
  parallelogram : ∀ f g : X → ℝ, ℰ (f + g) + ℰ (f - g) = 2 * ℰ f + 2 * ℰ g
  /-- $(D(\mathcal{E}) / \mathbb{R} \cdot \mathbf{1}, \mathcal{E}^{1/2})$ is complete. -/
  completeQuotient :
    CompleteSpace (LuxemburgQuotient (seminorm.groundedConvex one_le_two)
      (seminorm.even zero_lt_two))
  /-- $D(\mathcal{E})$ separates the points of $X$. -/
  separatesPoints : ∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ Convex.modularDomain ℰ, f x ≠ f y
  /-- Elementary resistance is finite everywhere. -/
  elementaryResistance_lt_top : ∀ x y : X, elementaryResistance ℰ x y < ⊤
  /-- Markov truncation property $\mathcal{E}(f \wedge 1) \le \mathcal{E}(f)$. -/
  truncOne_le : ∀ f : X → ℝ, ℰ (Convex.truncContraction 1 ∘ f) ≤ ℰ f

/-- **Remark 4.12(a)**: Every Kigami quadratic resistance form is a nonlinear resistance form. -/
theorem isNonlinearResistanceForm_of_isKigamiResistanceForm {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hK : IsKigamiResistanceForm ℰ) : IsNonlinearResistanceForm ℰ := by
  have hconv := hK.seminorm.groundedConvex one_le_two
  have heven := hK.seminorm.even zero_lt_two
  have hhom := hK.seminorm.isPosHomogeneous zero_lt_two
  have _ : CompleteSpace (LuxemburgQuotient hconv heven) := hK.completeQuotient
  have hdom_eq := modularCone_eq_modularDomain_of_isPosHomogeneous hconv hhom
  have hpar_q : ∀ u v : LuxemburgQuotient hconv heven,
      ‖u + v‖ ^ (2 : ℝ) + ‖u - v‖ ^ (2 : ℝ) ≤
        2 * (‖u‖ ^ (2 : ℝ) + ‖v‖ ^ (2 : ℝ)) ^ ((2 : ℝ) - 1) := by
    intro u v
    obtain ⟨f, rfl⟩ := surjective_mkLuxemburgQuotient hconv heven u
    obtain ⟨g, rfl⟩ := surjective_mkLuxemburgQuotient hconv heven v
    have hnorm2 (z : hconv.modularConeSubmodule heven) :
        ‖mkLuxemburgQuotient hconv heven z‖ ^ (2 : ℝ) = (ℰ z.1).toReal := by
      rw [norm_mkLuxemburgQuotient, luxemburgFunctional_eq_rpow zero_lt_two hhom z.1,
        ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hf_ne : ℰ f.1 ≠ ⊤ := (Convex.mem_modularDomain_iff_ne_top _ _).mp
      (hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp f.2)
    have hg_ne : ℰ g.1 ≠ ⊤ := (Convex.mem_modularDomain_iff_ne_top _ _).mp
      (hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp g.2)
    have hadd_ne : ℰ (f.1 + g.1) ≠ ⊤ := (Convex.mem_modularDomain_iff_ne_top _ _).mp
      (hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp (f + g).2)
    have hsub_ne : ℰ (f.1 - g.1) ≠ ⊤ := (Convex.mem_modularDomain_iff_ne_top _ _).mp
      (hdom_eq ▸ (hconv.mem_modularConeSubmodule heven).mp (f - g).2)
    have hpar_r := congrArg ENNReal.toReal (hK.parallelogram f.1 g.1)
    rw [ENNReal.toReal_add hadd_ne hsub_ne,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf_ne)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hg_ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hpar_r
    rw [← map_add, ← map_sub, hnorm2, hnorm2, hnorm2, hnorm2,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    change (ℰ (f.1 + g.1)).toReal + (ℰ (f.1 - g.1)).toReal ≤ _
    linarith
  have _ : UniformConvexSpace (LuxemburgQuotient hconv heven) :=
    uniformConvexSpace_of_clarkson le_rfl hpar_q
  have hrefl : IsReflexiveModular hconv heven :=
    isReflexiveModular_of_complete_uniformConvex_quotient hconv heven
  have hker : luxemburgKernelSubmodule hconv heven = constSubmodule X := by
    ext f
    rw [mem_luxemburgKernelSubmodule_iff, luxemburgFunctional_eq_rpow zero_lt_two hhom f,
      ENNReal.rpow_eq_zero_iff]
    have h0 : ℰ f = 0 ↔ f ∈ (constSubmodule X : Set (X → ℝ)) := by
      rw [← hK.seminorm.ker_eq_const]; rfl
    rw [← SetLike.mem_coe, ← h0]
    exact ⟨fun h ↦ h.elim And.left fun h2 ↦ absurd h2.2 (not_lt.mpr (by positivity)),
      fun h ↦ Or.inl ⟨h, by positivity⟩⟩
  have hlsc : LowerSemicontinuous ℰ :=
    (lowerSemicontinuous_iff_completeSpace_of_const_kernel hconv heven hrefl hker
      hK.elementaryResistance_lt_top).mpr
      ⟨hK.completeQuotient, isLeftContinuous_of_isPosHomogeneous hhom⟩
  have hop : ∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C :=
    (operatesOn_iff_truncOne_le_of_parallelogram hconv hlsc hhom hK.parallelogram).mpr
      hK.truncOne_le
  exact ⟨hconv, hlsc, hK.elementaryResistance_lt_top, hop⟩

/-- For a Kigami quadratic resistance form, the $2$-resistance equals the square of the elementary
resistance: $\mathcal{R}_2(x, y) = R_{\mathcal{E}}(x, y)^2$. -/
theorem tResistance_two_eq_elementaryResistance_sq_of_isKigamiResistanceForm {X : Type*}
    {ℰ : (X → ℝ) → ℝ≥0∞} (hK : IsKigamiResistanceForm ℰ) (x y : X) :
    tResistance ℰ 2 x y = elementaryResistance ℰ x y ^ (2 : ℝ) := by
  have hRF := isNonlinearResistanceForm_of_isKigamiResistanceForm hK
  have hhom := hK.seminorm.isPosHomogeneous zero_lt_two
  have h := tResistance_at_p_eq hRF.groundedConvex hRF.lowerSemicontinuous hhom
    one_lt_two (by norm_num : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1) x y
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h

end KigamiForms

/-! ### 4. Remark 5.12(a): Counterexample ($|K| = 3$) and Sharp Repair ($|K| \le 2$) -/

section Remark512

/-- Hyperedge weight on `Fin 3` placing unit weight on the single $3$-vertex hyperedge
`Finset.univ` and zero elsewhere. -/
def threeHyperedgeWeight (K : Finset (Fin 3)) : ℝ≥0 :=
  if K = Finset.univ then 1 else 0

theorem hypergraphForm_threeHyperedgeWeight (f : Fin 3 → ℝ) :
    hypergraphForm threeHyperedgeWeight f =
      ENNReal.ofReal ((finsetOscillation (Finset.univ : Finset (Fin 3)) f) ^ 2) := by
  rw [hypergraphForm_apply, tsum_eq_single (Finset.univ : Finset (Fin 3))]
  · simp [threeHyperedgeWeight]
  · intro K hK; simp [threeHyperedgeWeight, hK]

/-- The simple graph of `threeHyperedgeWeight` is connected. -/
theorem connected_threeHyperedgeWeight :
    (hypergraphSimpleGraph threeHyperedgeWeight).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl x
  · exact SimpleGraph.Adj.reachable <|
      (hypergraphSimpleGraph_adj _ x y).mpr
        ⟨hxy, Finset.univ, by simp [threeHyperedgeWeight], Finset.mem_univ x, Finset.mem_univ y⟩

/-- `threeHyperedgeWeight` satisfies local summability of Proposition 5.5. -/
theorem summable_threeHyperedgeWeight (x : Fin 3) :
    (∑' K : {K : Finset (Fin 3) // x ∈ K}, (threeHyperedgeWeight K.1 : ℝ≥0∞)) < ⊤ := by
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun K _ ↦ ENNReal.coe_lt_top

/-- `hypergraphForm threeHyperedgeWeight` is a nonlinear resistance form. -/
theorem isNonlinearResistanceForm_threeHyperedgeWeight :
    IsNonlinearResistanceForm (hypergraphForm threeHyperedgeWeight) :=
  (isNonlinearResistanceForm_hypergraphForm_iff threeHyperedgeWeight).mpr
    connected_threeHyperedgeWeight

/-- **Counterexample to Remark 5.12(a)**: `hypergraphForm threeHyperedgeWeight` fails the
generalized $2$-contraction property $(\mathrm{RF5})_2$ (witnessed by the $45^\circ$ orthogonal
rotation $T(a, b) = 2^{-1/2}(a + b, a - b)$ on $f_0 = (1, 1, 0)$ and $f_1 = (0, 1, 1)$). -/
theorem not_hasGenPContraction_threeHyperedgeWeight :
    ¬ HasGenPContraction 2 (hypergraphForm threeHyperedgeWeight) := by
  intro hcon
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc0 : 0 < c := by positivity
  have hcsq : c ^ 2 = 2⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt zero_le_two]
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![c * (w 0 + w 1), c * (w 0 - w 1)]
  have hT0 : T 0 = 0 := by ext i; fin_cases i <;> simp [T]
  have hTlip : ∀ x y : Fin 2 → ℝ,
      ‖WithLp.toLp (ENNReal.ofReal 2) (T x - T y)‖ ≤
        ‖WithLp.toLp (ENNReal.ofReal 2) (x - y)‖ := by
    intro x y
    have hsq : ‖WithLp.toLp (ENNReal.ofReal 2) (T x - T y)‖ ^ (2 : ℝ) =
        ‖WithLp.toLp (ENNReal.ofReal 2) (x - y)‖ ^ (2 : ℝ) := by
      rw [norm_toLp_fin2_rpow zero_lt_two, norm_toLp_fin2_rpow zero_lt_two]
      simp only [Pi.sub_apply, T, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_two, sq_abs]
      have h1 : (c * (x 0 + x 1) - c * (y 0 + y 1)) ^ 2 +
          (c * (x 0 - x 1) - c * (y 0 - y 1)) ^ 2 =
            2 * c ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
      rw [h1, hcsq]; ring
    have hfin := congrArg (fun t : ℝ ↦ t ^ (1 / (2 : ℝ))) hsq
    rw [← Real.rpow_mul (norm_toLp_nonneg _ _), ← Real.rpow_mul (norm_toLp_nonneg _ _), one_div,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one] at hfin
    exact hfin.le
  let f0 : Fin 3 → ℝ := ![1, 1, 0]
  let f1 : Fin 3 → ℝ := ![0, 1, 1]
  have hosc (g : Fin 3 → ℝ) (a b : ℝ) (hsup : ∀ i, g i ≤ a) (hinf : ∀ i, b ≤ g i)
      (i₀ j₀ : Fin 3) (hi₀ : g i₀ = a) (hj₀ : g j₀ = b) :
      finsetOscillation (Finset.univ : Finset (Fin 3)) g = a - b := by
    rw [finsetOscillation_of_nonempty Finset.univ_nonempty]
    have hs : Finset.univ.sup' Finset.univ_nonempty g = a :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hsup i)
        (hi₀ ▸ Finset.le_sup' g (Finset.mem_univ i₀))
    have hi : Finset.univ.inf' Finset.univ_nonempty g = b :=
      le_antisymm (hj₀ ▸ Finset.inf'_le g (Finset.mem_univ j₀))
        (Finset.le_inf' _ _ fun i _ ↦ hinf i)
    rw [hs, hi]
  have hosc_f0 : finsetOscillation (Finset.univ : Finset (Fin 3)) f0 = 1 := by
    simpa using hosc f0 1 0 (fun i ↦ by fin_cases i <;> norm_num [f0])
      (fun i ↦ by fin_cases i <;> norm_num [f0]) 0 2 (by simp [f0]) (by simp [f0])
  have hosc_f1 : finsetOscillation (Finset.univ : Finset (Fin 3)) f1 = 1 := by
    simpa using hosc f1 1 0 (fun i ↦ by fin_cases i <;> norm_num [f1])
      (fun i ↦ by fin_cases i <;> norm_num [f1]) 1 0 (by simp [f1]) (by simp [f1])
  have hdom : ∀ i : Fin 2, (![f0, f1] : Fin 2 → Fin 3 → ℝ) i ∈
      Convex.modularDomain (hypergraphForm threeHyperedgeWeight) := by
    intro i
    rw [Convex.mem_modularDomain_iff, hypergraphForm_threeHyperedgeWeight]
    exact ENNReal.ofReal_lt_top
  have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by simp
  obtain ⟨_, hnorm⟩ := (hasGenPContraction_def 2 (hypergraphForm threeHyperedgeWeight) ▸ hcon)
    h12 le_rfl le_rfl T hT0 hTlip ![f0, f1] hdom
  have hTf0 : (fun x ↦ T (fun i ↦ ![f0, f1] i x) 0) = ![c, 2 * c, c] := by
    ext x; fin_cases x <;> simp [T, f0, f1]; ring
  have hTf1 : (fun x ↦ T (fun i ↦ ![f0, f1] i x) 1) = ![c, 0, -c] := by
    ext x; fin_cases x <;> simp [T, f0, f1]
  have hosc_Tf0 : finsetOscillation (Finset.univ : Finset (Fin 3)) ![c, 2 * c, c] = c := by
    simpa [show 2 * c - c = c by ring] using
      hosc ![c, 2 * c, c] (2 * c) c
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        1 0 (by simp) (by simp)
  have hosc_Tf1 : finsetOscillation (Finset.univ : Finset (Fin 3)) ![c, 0, -c] = 2 * c := by
    simpa [show c - -c = 2 * c by ring] using
      hosc ![c, 0, -c] c (-c)
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        0 2 (by simp) (by simp)
  have hpow := Real.rpow_le_rpow (norm_toLp_nonneg _ _) hnorm zero_le_two
  rw [norm_toLp_fin2_rpow zero_lt_two, norm_toLp_fin2_rpow zero_lt_two] at hpow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hTf0, hTf1,
    hypergraphForm_threeHyperedgeWeight, hosc_f0, hosc_f1, hosc_Tf0, hosc_Tf1] at hpow
  have hsimp (a : ℝ) (ha : 0 ≤ a) :
      |(ENNReal.ofReal (a ^ 2)).toReal ^ (1 / (2 : ℝ))| ^ (2 : ℝ) = a ^ 2 := by
    rw [ENNReal.toReal_ofReal (sq_nonneg a), abs_of_nonneg (by positivity),
      ← Real.rpow_mul (sq_nonneg a), one_div, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
  rw [hsimp c hc0.le, hsimp (2 * c) (by positivity), hsimp 1 zero_le_one] at hpow
  have hlhs : c ^ 2 + (2 * c) ^ 2 = 5 / 2 := by
    have : c ^ 2 + (2 * c) ^ 2 = 5 * c ^ 2 := by ring
    rw [this, hcsq]; norm_num
  linarith

/-- **Universal disproof of Remark 5.12(a)**: it is false that every connected, locally summable
hypergraph form $\mathcal{E}_\mu$ is a $2$-resistance form. -/
theorem not_forall_hypergraphForm_isPResistanceForm :
    ¬ (∀ (X : Type) [Countable X] (μ : Finset X → ℝ≥0),
      (hypergraphSimpleGraph μ).Connected →
      (∀ x : X, (∑' K : {K : Finset X // x ∈ K}, (μ K.1 : ℝ≥0∞)) < ⊤) →
      IsPResistanceForm 2 one_lt_two (hypergraphForm μ)) := fun hall ↦
  not_hasGenPContraction_threeHyperedgeWeight
    (hall (Fin 3) threeHyperedgeWeight connected_threeHyperedgeWeight
      summable_threeHyperedgeWeight).genPContraction

private lemma tsum_finset_sum_rpow_le {ι α : Type*} {r : ℝ} (hr : 1 ≤ r)
    (F : ι → α → ℝ≥0∞) (s : Finset ι) :
    (∑' a : α, (∑ i ∈ s, F i a) ^ r) ^ (1 / r) ≤ ∑ i ∈ s, (∑' a : α, F i a ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  induction s using Finset.induction with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos hr0, hr0]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hstep := ENNReal.lintegral_Lp_add_le (μ := Measure.count) (f := F i)
      (g := fun a ↦ ∑ j ∈ s, F j a) (Measurable.aemeasurable fun _ _ ↦ trivial)
      (Measurable.aemeasurable fun _ _ ↦ trivial) hr
    simp only [Pi.add_apply, MeasureTheory.lintegral_count] at hstep
    exact hstep.trans (add_le_add_right ih _)

private lemma finset_sum_tsum_rpow_le {ι α : Type*} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (F : ι → α → ℝ≥0∞) (t : Finset ι) :
    ∑ i ∈ t, (∑' a : α, F i a ^ s) ^ (1 / s) ≤ (∑' a : α, (∑ i ∈ t, F i a) ^ s) ^ (1 / s) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  induction t using Finset.induction with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos hs0, hs0]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have hstep := ENNReal.lintegral_rpow_add_ge_add_lintegral_rpow (μ := Measure.count)
      hs0 hs1 (f := F i) (g := fun a ↦ ∑ j ∈ t, F j a)
      (Measurable.aemeasurable fun _ _ ↦ trivial) (Measurable.aemeasurable fun _ _ ↦ trivial)
    simp only [MeasureTheory.lintegral_count] at hstep
    exact (add_le_add_right ih _).trans hstep

private lemma finsetOscillation_eq_abs_sub_of_card_eq_two {X : Type*} [DecidableEq X]
    {K : Finset X} {x y : X} (hK : K = {x, y}) (f : X → ℝ) :
    finsetOscillation K f = |f x - f y| := by
  subst hK
  have hne : ({x, y} : Finset X).Nonempty := ⟨x, by simp⟩
  rw [finsetOscillation_of_nonempty hne]
  have hsup : ({x, y} : Finset X).sup' hne f = max (f x) (f y) := by
    refine le_antisymm (Finset.sup'_le _ _ fun z hz ↦ ?_)
      (max_le (Finset.le_sup' f (by simp)) (Finset.le_sup' f (by simp)))
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_max_left _ _
    · rw [Finset.mem_singleton.mp hz]; exact le_max_right _ _
  have hinf : ({x, y} : Finset X).inf' hne f = min (f x) (f y) := by
    refine le_antisymm (le_min (Finset.inf'_le f (by simp)) (Finset.inf'_le f (by simp)))
      (Finset.le_inf' _ _ fun z hz ↦ ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact min_le_left _ _
    · rw [Finset.mem_singleton.mp hz]; exact min_le_right _ _
  rw [hsup, hinf, max_sub_min_eq_abs, abs_sub_comm]

private lemma finsetOscillation_eq_zero_of_card_le_one {X : Type*} {K : Finset X}
    (hcard : K.card ≤ 1) (f : X → ℝ) : finsetOscillation K f = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact finsetOscillation_empty f
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
    rw [finsetOscillation_of_nonempty hne]
    simp

/-- **Sharp repair for Remark 5.12(a)**: if every hyperedge $K$ with $\mu(K) > 0$ has cardinality
at most $2$, then $\mathcal{E}_\mu$ satisfies the generalized $2$-contraction property
$(\mathrm{RF5})_2$. -/
theorem hasGenPContraction_two_hypergraphForm_of_card_le_two {X : Type*} {μ : Finset X → ℝ≥0}
    (hcard : ∀ K : Finset X, 0 < μ K → K.card ≤ 2) :
    HasGenPContraction 2 (hypergraphForm μ) := by
  classical
  rw [hasGenPContraction_def]
  intro q₁ q₂ h1q₁ hq₁2 h2q₂ d₁ d₂ T hT0 hTlip f hfdom
  have hq₁_ne_top : q₁ ≠ ⊤ := (hq₁2.trans_lt ENNReal.ofReal_lt_top).ne
  have hq₁_ge1 : 1 ≤ q₁.toReal := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hq₁_ne_top h1q₁
  have hq₁_le2 : q₁.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hq₁2
  have hq₁_pos : 0 < q₁.toReal := zero_lt_one.trans_le hq₁_ge1
  let Tf : Fin d₂ → X → ℝ := fun j x ↦ T (fun i ↦ f i x) j
  -- Pointwise contraction per hyperedge K: ‖w_K‖_{q₂} ≤ ‖v_K‖_{q₁}
  have hedge (K : Finset X) :
      (μ K : ℝ≥0∞) * ENNReal.ofReal
          (‖WithLp.toLp q₂ (fun j : Fin d₂ ↦ finsetOscillation K (Tf j))‖ ^ 2) ≤
        (μ K : ℝ≥0∞) * ENNReal.ofReal
          (‖WithLp.toLp q₁ (fun i : Fin d₁ ↦ finsetOscillation K (f i))‖ ^ 2) := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ μ K) with hμ0 | hμpos
    · rw [← hμ0]; simp
    · have hle2 := hcard K hμpos
      rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
      · have hoscT (j : Fin d₂) : finsetOscillation K (Tf j) = 0 :=
          finsetOscillation_eq_zero_of_card_le_one (Nat.lt_succ_iff.mp hlt2) (Tf j)
        have hoscF (i : Fin d₁) : finsetOscillation K (f i) = 0 :=
          finsetOscillation_eq_zero_of_card_le_one (Nat.lt_succ_iff.mp hlt2) (f i)
        simp only [hoscT, hoscF, norm_toLp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, ENNReal.ofReal_zero, mul_zero, le_refl]
      · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp heq2
        have hoscT (j : Fin d₂) : finsetOscillation ({x, y} : Finset X) (Tf j) =
            |T (fun i ↦ f i x) j - T (fun i ↦ f i y) j| :=
          finsetOscillation_eq_abs_sub_of_card_eq_two rfl (Tf j)
        have hoscF (i : Fin d₁) : finsetOscillation ({x, y} : Finset X) (f i) = |f i x - f i y| :=
          finsetOscillation_eq_abs_sub_of_card_eq_two rfl (f i)
        have hnorm_abs (q : ℝ≥0∞) {d : ℕ} (v : Fin d → ℝ) :
            ‖WithLp.toLp q (fun i ↦ |v i|)‖ = ‖WithLp.toLp q v‖ := by
          rcases eq_or_ne q ⊤ with rfl | hqtop
          · simp [PiLp.norm_eq_ciSup]
          · rcases eq_or_ne q 0 with rfl | hq0
            · simp [PiLp.norm_eq_card]
            · have hqp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
              simp [PiLp.norm_eq_sum hqp]
        have hle := hTlip (fun i ↦ f i x) (fun i ↦ f i y)
        rw [← hnorm_abs q₂, ← hnorm_abs q₁] at hle
        simp only [Pi.sub_apply] at hle
        simp only [hoscT, hoscF]
        have hnn := norm_toLp_nonneg q₂
          (fun j : Fin d₂ ↦ |T (fun i ↦ f i x) j - T (fun i ↦ f i y) j|)
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hle)) _
  -- Upper bound on middle L²(μ) quantity via forward Minkowski with r = 2 / q₁.toReal ≥ 1
  let mid : ℝ≥0∞ := ∑' K : Finset X, (μ K : ℝ≥0∞) *
    ENNReal.ofReal (‖WithLp.toLp q₁ (fun i : Fin d₁ ↦ finsetOscillation K (f i))‖ ^ 2)
  have hmid_le : mid ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal
        ‖WithLp.toLp q₁ (fun i : Fin d₁ ↦ (hypergraphForm μ (f i)).toReal ^ (1 / (2 : ℝ)))‖ := by
    let r : ℝ := 2 / q₁.toReal
    have hr1 : 1 ≤ r := (one_le_div hq₁_pos).mpr hq₁_le2
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    let F : Fin d₁ → Finset X → ℝ≥0∞ := fun i K ↦
      (μ K : ℝ≥0∞) ^ (1 / r) * ENNReal.ofReal (finsetOscillation K (f i) ^ q₁.toReal)
    have hterm (K : Finset X) :
        (μ K : ℝ≥0∞) *
            ENNReal.ofReal (‖WithLp.toLp q₁ (fun i : Fin d₁ ↦ finsetOscillation K (f i))‖ ^ 2) =
          (∑ i : Fin d₁, F i K) ^ r := by
      rw [PiLp.norm_eq_sum hq₁_pos]
      have hnonneg : 0 ≤ ∑ i : Fin d₁, ‖finsetOscillation K (f i)‖ ^ q₁.toReal :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hnonneg,
        show (1 / q₁.toReal) * 2 = r by dsimp only [r]; ring,
        ← ENNReal.ofReal_rpow_of_nonneg hnonneg hr0.le,
        ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
      congr 2
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (finsetOscillation_nonneg K (f i))]
    have hFpow (i : Fin d₁) (K : Finset X) :
        F i K ^ r = ENNReal.ofReal ((μ K : ℝ) * (finsetOscillation K (f i)) ^ 2) := by
      dsimp only [F]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg
          (Real.rpow_nonneg (finsetOscillation_nonneg K (f i)) q₁.toReal) hr0.le,
        ← Real.rpow_mul (finsetOscillation_nonneg K (f i)),
        show q₁.toReal * r = 2 by dsimp only [r]; field_simp, Real.rpow_two,
        ENNReal.ofReal_mul (μ K).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hmink := tsum_finset_sum_rpow_le hr1 F Finset.univ
    have hmid_eq : mid = ∑' K : Finset X, (∑ i : Fin d₁, F i K) ^ r := tsum_congr hterm
    have hFi_eq (i : Fin d₁) : (∑' K : Finset X, F i K ^ r) = hypergraphForm μ (f i) := by
      rw [hypergraphForm_apply]; exact tsum_congr (hFpow i)
    rw [← hmid_eq] at hmink
    simp_rw [hFi_eq] at hmink
    have hpow := ENNReal.rpow_le_rpow hmink (one_div_nonneg.mpr hq₁_pos.le)
    rw [← ENNReal.rpow_mul, show (1 / r) * (1 / q₁.toReal) = 1 / (2 : ℝ) by
      dsimp only [r]; field_simp] at hpow
    refine hpow.trans_eq ?_
    rw [PiLp.norm_eq_sum hq₁_pos, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfin : hypergraphForm μ (f i) ≠ ⊤ := (Convex.mem_modularDomain_iff_ne_top _ _).mp (hfdom i)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← Real.rpow_mul ENNReal.toReal_nonneg,
      show 1 / (2 : ℝ) * q₁.toReal = 1 / r by dsimp only [r]; field_simp,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hfin]
  have hmid_lt_top : mid ^ (1 / (2 : ℝ)) < ⊤ := hmid_le.trans_lt ENNReal.ofReal_lt_top
  -- Bound the target energy by mid
  let midT : ℝ≥0∞ := ∑' K : Finset X, (μ K : ℝ≥0∞) *
    ENNReal.ofReal (‖WithLp.toLp q₂ (fun j : Fin d₂ ↦ finsetOscillation K (Tf j))‖ ^ 2)
  have hmidT_le_mid : midT ≤ mid := tsum_le_tsum hedge
  have hmidT_lt_top : midT ^ (1 / (2 : ℝ)) < ⊤ :=
    (ENNReal.rpow_le_rpow hmidT_le_mid (by positivity)).trans_lt hmid_lt_top
  have hsingle_le (j : Fin d₂) : hypergraphForm μ (Tf j) ≤ midT := by
    rw [hypergraphForm_apply]
    refine tsum_le_tsum fun K ↦ ?_
    rw [ENNReal.ofReal_mul (μ K).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have h1q₂ : (1 : ℝ≥0∞) ≤ q₂ := (by simp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2).trans h2q₂
    have hcoord : finsetOscillation K (Tf j) ≤
        ‖WithLp.toLp q₂ (fun l : Fin d₂ ↦ finsetOscillation K (Tf l))‖ := by
      rcases eq_or_ne q₂ ⊤ with rfl | hq₂top
      · rw [PiLp.norm_eq_ciSup]
        have hle := le_ciSup (f := fun l : Fin d₂ ↦ ‖finsetOscillation K (Tf l)‖)
          (Set.Finite.bddAbove (Set.finite_range _)) j
        simpa [Real.norm_eq_abs, abs_of_nonneg (finsetOscillation_nonneg K (Tf j))] using hle
      · have hq₂pos : 0 < q₂.toReal :=
          zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hq₂top h1q₂)
        rw [PiLp.norm_eq_sum hq₂pos]
        have hle : finsetOscillation K (Tf j) ^ q₂.toReal ≤
            ∑ l : Fin d₂, ‖finsetOscillation K (Tf l)‖ ^ q₂.toReal := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (finsetOscillation_nonneg K (Tf j))] using
            Finset.single_le_sum (f := fun l : Fin d₂ ↦ ‖finsetOscillation K (Tf l)‖ ^ q₂.toReal)
              (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (finsetOscillation_nonneg K (Tf j)) _) hle
          (one_div_nonneg.mpr hq₂pos.le)
        rw [← Real.rpow_mul (finsetOscillation_nonneg K (Tf j)),
          show q₂.toReal * (1 / q₂.toReal) = 1 by field_simp, Real.rpow_one] at hpow
        exact hpow
    exact sq_le_sq' (by linarith [finsetOscillation_nonneg K (Tf j)]) hcoord
  have hTdom : ∀ j : Fin d₂, Tf j ∈ Convex.modularDomain (hypergraphForm μ) := fun j ↦ by
    rw [Convex.mem_modularDomain_iff]
    by_contra htop; simp only [not_lt, top_le_iff] at htop
    have htop' : midT = ⊤ := top_le_iff.mp (htop ▸ hsingle_le j)
    rw [htop', ENNReal.top_rpow_of_pos (by positivity)] at hmidT_lt_top
    exact lt_irrefl ⊤ hmidT_lt_top
  refine ⟨hTdom, ?_⟩
  -- Lower bound on midT^{1/2} in terms of ‖(ℰ(Tf j))^{1/2}‖_{q₂}
  have hlhs_le : ENNReal.ofReal
      ‖WithLp.toLp q₂ (fun j : Fin d₂ ↦ (hypergraphForm μ (Tf j)).toReal ^ (1 / (2 : ℝ)))‖ ≤
      midT ^ (1 / (2 : ℝ)) := by
    rcases eq_or_ne q₂ ⊤ with rfl | hq₂_ne_top
    · rw [PiLp.norm_eq_ciSup]
      by_cases hd₂ : IsEmpty (Fin d₂)
      · simp
      · have _ : Nonempty (Fin d₂) := not_isEmpty_iff.mp hd₂
        have hmidT_ne_top : midT ≠ ⊤ := fun htop ↦ by
          rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hmidT_lt_top
          exact lt_irrefl ⊤ hmidT_lt_top
        rw [ENNReal.ofReal_le_iff_le_toReal hmidT_lt_top.ne]
        refine ciSup_le fun j ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← ENNReal.toReal_rpow]
        change (hypergraphForm μ (Tf j)).toReal ^ (1 / (2 : ℝ)) ≤ midT.toReal ^ (1 / (2 : ℝ))
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hmidT_ne_top (hsingle_le j)) (by positivity)
    · have hq₂_ge2 : 2 ≤ q₂.toReal := by
        simpa using ENNReal.toReal_mono hq₂_ne_top h2q₂
      have hq₂_pos : 0 < q₂.toReal := by linarith
      let s : ℝ := 2 / q₂.toReal
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 := (div_le_one hq₂_pos).mpr hq₂_ge2
      let G : Fin d₂ → Finset X → ℝ≥0∞ := fun j K ↦
        (μ K : ℝ≥0∞) ^ (1 / s) * ENNReal.ofReal (finsetOscillation K (Tf j) ^ q₂.toReal)
      have hGpow (j : Fin d₂) (K : Finset X) :
          G j K ^ s = ENNReal.ofReal ((μ K : ℝ) * (finsetOscillation K (Tf j)) ^ 2) := by
        dsimp only [G]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (finsetOscillation_nonneg K (Tf j)) q₂.toReal) hs0.le,
          ← Real.rpow_mul (finsetOscillation_nonneg K (Tf j)),
          show q₂.toReal * s = 2 by dsimp only [s]; field_simp, Real.rpow_two,
          ENNReal.ofReal_mul (μ K).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      have htermT (K : Finset X) :
          (μ K : ℝ≥0∞) *
              ENNReal.ofReal (‖WithLp.toLp q₂ (fun j : Fin d₂ ↦ finsetOscillation K (Tf j))‖ ^ 2) =
            (∑ j : Fin d₂, G j K) ^ s := by
        rw [PiLp.norm_eq_sum hq₂_pos]
        have hnonneg : 0 ≤ ∑ j : Fin d₂, ‖finsetOscillation K (Tf j)‖ ^ q₂.toReal :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hnonneg,
          show (1 / q₂.toReal) * 2 = s by dsimp only [s]; ring,
          ← ENNReal.ofReal_rpow_of_nonneg hnonneg hs0.le,
          ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
          ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one]
        congr 2
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (finsetOscillation_nonneg K (Tf j))]
      have hrev := finset_sum_tsum_rpow_le hs0 hs1 G Finset.univ
      have hmidT_eq : midT = ∑' K : Finset X, (∑ j : Fin d₂, G j K) ^ s := tsum_congr htermT
      have hGj_eq (j : Fin d₂) : (∑' K : Finset X, G j K ^ s) = hypergraphForm μ (Tf j) := by
        rw [hypergraphForm_apply]; exact tsum_congr (hGpow j)
      rw [← hmidT_eq] at hrev
      simp_rw [hGj_eq] at hrev
      have hpow := ENNReal.rpow_le_rpow hrev (one_div_nonneg.mpr hq₂_pos.le)
      rw [← ENNReal.rpow_mul, show (1 / s) * (1 / q₂.toReal) = 1 / (2 : ℝ) by
        dsimp only [s]; field_simp] at hpow
      refine le_trans (le_of_eq ?_) hpow
      rw [PiLp.norm_eq_sum hq₂_pos, ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfin : hypergraphForm μ (Tf j) ≠ ⊤ :=
        (Convex.mem_modularDomain_iff_ne_top _ _).mp (hTdom j)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ← Real.rpow_mul ENNReal.toReal_nonneg,
        show 1 / (2 : ℝ) * q₂.toReal = 1 / s by dsimp only [s]; field_simp,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hfin]
  have hchain : ENNReal.ofReal
      ‖WithLp.toLp q₂ (fun j : Fin d₂ ↦ (hypergraphForm μ (Tf j)).toReal ^ (1 / (2 : ℝ)))‖ ≤
      ENNReal.ofReal
        ‖WithLp.toLp q₁ (fun i : Fin d₁ ↦ (hypergraphForm μ (f i)).toReal ^ (1 / (2 : ℝ)))‖ :=
    hlhs_le.trans ((ENNReal.rpow_le_rpow hmidT_le_mid (by positivity)).trans hmid_le)
  exact (ENNReal.ofReal_le_ofReal_iff (norm_toLp_nonneg _ _)).mp hchain

/-- **Repaired Remark 5.12(a)**: if $G_\mu$ is connected, locally summable, and every positively
weighted hyperedge has cardinality at most $2$, then $\mathcal{E}_\mu$ is a $2$-resistance form. -/
theorem isPResistanceForm_hypergraphForm_of_card_le_two {X : Type*} {μ : Finset X → ℝ≥0}
    (hconn : (hypergraphSimpleGraph μ).Connected)
    (hsum : ∀ x : X, (∑' K : {K : Finset X // x ∈ K}, (μ K.1 : ℝ≥0∞)) < ⊤)
    (hcard : ∀ K : Finset X, 0 < μ K → K.card ≤ 2) :
    IsPResistanceForm 2 one_lt_two (hypergraphForm μ) := by
  have _ : Nonempty X := hconn.nonempty
  have hRF : IsNonlinearResistanceForm (hypergraphForm μ) :=
    (isNonlinearResistanceForm_hypergraphForm_iff μ).mpr hconn
  have hsem : PFormSeminorm 2 (hypergraphForm μ) := pFormSeminorm_hypergraphForm hconn
  have hhom := hsem.isPosHomogeneous zero_lt_two
  have hker : luxemburgKernelSubmodule (hsem.groundedConvex one_le_two)
      (hsem.even zero_lt_two) = constSubmodule X := by
    ext f
    rw [mem_luxemburgKernelSubmodule_iff, luxemburgFunctional_eq_rpow zero_lt_two hhom f,
      ENNReal.rpow_eq_zero_iff]
    have h0 : hypergraphForm μ f = 0 ↔ f ∈ (constSubmodule X : Set (X → ℝ)) := by
      rw [← hsem.ker_eq_const]; rfl
    rw [← SetLike.mem_coe, ← h0]
    exact ⟨fun h ↦ h.elim And.left fun h2 ↦ absurd h2.2 (not_lt.mpr (by positivity)),
      fun h ↦ Or.inl ⟨h, by positivity⟩⟩
  have hcomp : CompleteSpace (LuxemburgQuotient (hsem.groundedConvex one_le_two)
      (hsem.even zero_lt_two)) :=
    (lowerSemicontinuous_const_kernel_imp (hsem.groundedConvex one_le_two)
      (hsem.even zero_lt_two) hker hRF.elementaryResistance_lt_top hRF.lowerSemicontinuous).1
  exact ⟨hsem, hcomp,
    (finsupp_mem_modularDomain_hypergraphForm_and_separatesPoints μ hsum).2.2,
    hRF.elementaryResistance_lt_top,
    hasGenPContraction_two_hypergraphForm_of_card_le_two hcard⟩

end Remark512

/-! ### 5. Joint Non-Vacuity Witness: 3-Vertex Path Graph -/

section JointWitness

/-- Edge weights on the $3$-vertex path $0 - 1 - 2$ with unit conductances on $\{0, 1\}$ and
$\{1, 2\}$. -/
def path3Weight (K : Finset (Fin 3)) : ℝ≥0 :=
  if K = {0, 1} ∨ K = {1, 2} then 1 else 0

theorem hypergraphForm_path3Weight (f : Fin 3 → ℝ) :
    hypergraphForm path3Weight f =
      ENNReal.ofReal ((f 0 - f 1) ^ 2) + ENNReal.ofReal ((f 1 - f 2) ^ 2) := by
  have hne : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  rw [hypergraphForm_apply, tsum_fintype,
    Finset.sum_eq_add ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) hne
      (fun K hK1 hK2 ↦ by simp [path3Weight, hK2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [path3Weight, true_or, or_true, ↓reduceIte, NNReal.coe_one, one_mul]
  rw [finsetOscillation_eq_abs_sub_of_card_eq_two rfl,
    finsetOscillation_eq_abs_sub_of_card_eq_two rfl, sq_abs, sq_abs]

/-- **Joint non-vacuity witness**: the $3$-vertex path graph simultaneously satisfies
`IsNonlinearResistanceForm`, `IsPResistanceForm 2`, `IsKigamiResistanceForm`, and has strictly
positive elementary resistance and $2$-resistance between its endpoints $0$ and $2$. -/
theorem path3_joint_witness :
    IsNonlinearResistanceForm (hypergraphForm path3Weight) ∧
    IsPResistanceForm 2 one_lt_two (hypergraphForm path3Weight) ∧
    IsKigamiResistanceForm (hypergraphForm path3Weight) ∧
    0 < elementaryResistance (hypergraphForm path3Weight) 0 2 ∧
    0 < tResistance (hypergraphForm path3Weight) 2 0 2 := by
  have hcard : ∀ K : Finset (Fin 3), 0 < path3Weight K → K.card ≤ 2 := by
    intro K hpos
    have hK : K = {0, 1} ∨ K = {1, 2} := by
      by_contra h; simp [path3Weight, h] at hpos
    rcases hK with rfl | rfl <;> decide
  have hconn : (hypergraphSimpleGraph path3Weight).Connected := by
    have h01 : (hypergraphSimpleGraph path3Weight).Adj 0 1 :=
      (hypergraphSimpleGraph_adj _ _ _).mpr
        ⟨by decide, {0, 1}, by simp [path3Weight], by simp, by simp⟩
    have h12 : (hypergraphSimpleGraph path3Weight).Adj 1 2 :=
      (hypergraphSimpleGraph_adj _ _ _).mpr
        ⟨by decide, {1, 2}, by simp [path3Weight], by simp, by simp⟩
    refine ⟨fun x y ↦ ?_⟩
    fin_cases x <;> fin_cases y
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .refl 1
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .refl 2
  have hsum : ∀ x : Fin 3, (∑' K : {K : Finset (Fin 3) // x ∈ K}, (path3Weight K.1 : ℝ≥0∞)) < ⊤ :=
    fun _ ↦ by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top
  have hP : IsPResistanceForm 2 one_lt_two (hypergraphForm path3Weight) :=
    isPResistanceForm_hypergraphForm_of_card_le_two hconn hsum hcard
  have hRF : IsNonlinearResistanceForm (hypergraphForm path3Weight) :=
    isNonlinearResistanceForm_of_isPResistanceForm one_lt_two hP
  have hpar : ∀ f g : Fin 3 → ℝ,
      hypergraphForm path3Weight (f + g) + hypergraphForm path3Weight (f - g) =
        2 * hypergraphForm path3Weight f + 2 * hypergraphForm path3Weight g := by
    intro f g
    simp only [hypergraphForm_path3Weight, Pi.add_apply, Pi.sub_apply]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have htrunc : ∀ f : Fin 3 → ℝ,
      hypergraphForm path3Weight (Convex.truncContraction 1 ∘ f) ≤ hypergraphForm path3Weight f :=
    (operatesOn_iff_truncOne_le_of_parallelogram hRF.groundedConvex hRF.lowerSemicontinuous
      (hP.seminorm.isPosHomogeneous zero_lt_two) hpar).mp hRF.operatesOn
  have hK : IsKigamiResistanceForm (hypergraphForm path3Weight) :=
    ⟨hP.seminorm, hpar, hP.completeQuotient, hP.separatesPoints,
      hP.elementaryResistance_lt_top, htrunc⟩
  have hRpos : 0 < elementaryResistance (hypergraphForm path3Weight) 0 2 := by
    let g : Fin 3 → ℝ := ![1, (1 / 2 : ℝ), 0]
    have hgE : hypergraphForm path3Weight g ≤ 1 := by
      rw [hypergraphForm_path3Weight]
      have : ENNReal.ofReal ((g 0 - g 1) ^ 2) + ENNReal.ofReal ((g 1 - g 2) ^ 2) =
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        congr 1; norm_num [g]
      rw [this]; exact ENNReal.ofReal_le_one.mpr (by norm_num)
    have hle :
        ENNReal.ofReal (g 0 - g 2) ≤ elementaryResistance (hypergraphForm path3Weight) 0 2 := by
      rw [elementaryResistance_apply]
      exact le_iSup₂_of_le g hgE le_rfl
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num [g])) hle
  have hR2pos : 0 < tResistance (hypergraphForm path3Weight) 2 0 2 := by
    rw [tResistance_two_eq_elementaryResistance_sq_of_isKigamiResistanceForm hK 0 2]
    exact ENNReal.rpow_pos hRpos (hRF.elementaryResistance_lt_top 0 2).ne
  exact ⟨hRF, hP, hK, hRpos, hR2pos⟩

end JointWitness

end Papers.arxiv_2507_03426
