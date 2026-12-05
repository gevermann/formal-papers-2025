module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.SaddleClosedForm

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Concave-Convexity, Saddle-Point Existence, and Closed-Form Solutions for ULDP Optimization

This module formalizes the optimization analysis of the ULDP privacy-utility trade-off objective
$M(\alpha, t) = M_1(\alpha, t) + M_2(\alpha, t) + M_3(\alpha, t)$ from `arXiv:2509.24173v1`
under standard Lean axioms:

- Concave-convexity of $M(\alpha, t)$ on $[0, 1] \times (\Delta_v \setminus \{\delta^{(v; v)}\})$
  (`weighted_harmonic_mean_concaveOn`, `uldpObjective_concaveOn_alpha`,
  `uldpObjective_convexOn_t`).
- Saddle-point existence on $[0, 1] \times \Delta_v$ and minimax equality in
  $\mathbb{R}_{\ge 0}^\infty$ (`IsUldpSaddlePoint`, `exists_saddlePoint_uldpObjective`,
  `iSup_iInf_uldpObjectiveENNReal_eq_of_saddlePoint`, `saddlePoint_minimax_uldpObjectiveENNReal`).
- First-order optimality condition for $F(\alpha^*, t^*) = \frac{\partial}{\partial \alpha}
  M(\alpha^*, t^*)$ (`uldpObjectiveDeriv_foc_of_isMaxOn`,
  `uldpObjectiveDeriv_foc_of_isUldpSaddlePoint`).
- Closed-form saddle-point solutions across high-privacy, low-privacy, and $v = 2$ regimes,
  including tightness of the sensitive-domain LDP converse bound
  (`closedForm_saddlePoint_caseA`, `closedForm_minimax_caseA`,
  `uldpObjective_one_pointMass_eq_bdError`, `isUldpSaddlePoint_one_of_mem_bdOptimalKSet`,
  `closedForm_saddlePoint_caseB`, `closedForm_minimax_caseB`).

## Main declarations

- `Papers.arxiv_2509_24173.weighted_harmonic_mean_concaveOn`,
  `Papers.arxiv_2509_24173.uldpObjective_concaveOn_alpha`,
  `Papers.arxiv_2509_24173.uldpObjective_convexOn_t`
- `Papers.arxiv_2509_24173.IsUldpSaddlePoint`,
  `Papers.arxiv_2509_24173.exists_saddlePoint_uldpObjective`,
  `Papers.arxiv_2509_24173.iSup_iInf_uldpObjectiveENNReal_eq_of_saddlePoint`,
  `Papers.arxiv_2509_24173.saddlePoint_minimax_uldpObjectiveENNReal`
- `Papers.arxiv_2509_24173.uldpObjectiveDeriv_foc_of_isMaxOn`,
  `Papers.arxiv_2509_24173.uldpObjectiveDeriv_foc_of_isUldpSaddlePoint`
- `Papers.arxiv_2509_24173.closedForm_saddlePoint_caseA`,
  `Papers.arxiv_2509_24173.closedForm_minimax_caseA`,
  `Papers.arxiv_2509_24173.uldpObjective_one_pointMass_eq_bdError`,
  `Papers.arxiv_2509_24173.isUldpSaddlePoint_one_of_mem_bdOptimalKSet`,
  `Papers.arxiv_2509_24173.closedForm_saddlePoint_caseB`,
  `Papers.arxiv_2509_24173.closedForm_minimax_caseB`

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Appendix B (`\label{app:objCvxandAttainSaddle}`, lines 1036–1044) & Section IV, Theorem 3
  (`\label{thm:ULDP_opt_PUT}`, lines 411–413): `weighted_harmonic_mean_concaveOn`,
  `uldpObjective_concaveOn_alpha`, `uldpObjective_convexOn_t`, `IsUldpSaddlePoint`,
  `exists_saddlePoint_uldpObjective`, `iSup_iInf_uldpObjectiveENNReal_eq_of_saddlePoint`,
  `saddlePoint_minimax_uldpObjectiveENNReal`.
- Section VI-B, Corollary 12 proof (eq. (38), lines 838–844):
  `uldpObjectiveDeriv_foc_of_isMaxOn`, `uldpObjectiveDeriv_foc_of_isUldpSaddlePoint`.
- Section IV, Theorem 4 (`\label{thm:closedFormExpPreciseForm}`, lines 432–455),
  Remark 3 (`\label{rmk:ULDPtoLDPTight}`, lines 474–481), and Appendix E
  (`\label{app:proofClosedFormExpPreciseForm}`, lines 1399–1514):
  `closedForm_saddlePoint_caseA`, `closedForm_minimax_caseA`,
  `uldpObjective_one_pointMass_eq_bdError`, `isUldpSaddlePoint_one_of_mem_bdOptimalKSet`,
  `closedForm_saddlePoint_caseB`, `closedForm_minimax_caseB`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_24173

private lemma div_mul_inv_split (a b c : ℝ) : a / (b * c) = (a / b) * c⁻¹ := by
  rw [← div_div, div_eq_mul_inv]

private lemma simplexPointMass_ne_of_ne {v : ℕ} {i j : Fin v} (hij : i ≠ j) :
    simplexPointMass v i ≠ simplexPointMass v j := by
  intro h; have := congrFun h i; simp [simplexPointMass_apply, hij] at this

/-! ### Section 1: Concave-Convexity of the ULDP Objective -/

/-- Weighted harmonic mean of positive concave functions on a convex set `s` is concave on `s`. -/
theorem weighted_harmonic_mean_concaveOn {E I : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype I] {s : Set E} (hs : Convex ℝ s) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {f : I → E → ℝ} (hf_pos : ∀ i, ∀ x ∈ s, 0 < f i x)
    (hf_conc : ∀ i, ConcaveOn ℝ s (f i))
    (hsum_pos : ∀ x ∈ s, 0 < ∑ i : I, w i / f i x) :
    ConcaveOn ℝ s (fun x ↦ (∑ i : I, w i / f i x)⁻¹) := by
  refine ⟨hs, fun a ha b hb p q hp hq hpq ↦ ?_⟩
  set A : ℝ := (∑ i : I, w i / f i a)⁻¹
  set B : ℝ := (∑ i : I, w i / f i b)⁻¹
  have hA : 0 < A := inv_pos.mpr (hsum_pos a ha)
  have hB : 0 < B := inv_pos.mpr (hsum_pos b hb)
  have hpq_pos : 0 < p * A + q * B := by rcases hp.eq_or_lt with rfl | _ <;> nlinarith
  have hSc : 0 < ∑ i : I, w i / f i (p • a + q • b) := hsum_pos _ (hs ha hb hp hq hpq)
  have hterm : ∀ i : I, (p * A + q * B) ^ 2 * (w i / f i (p • a + q • b)) ≤
      p * A ^ 2 * (w i / f i a) + q * B ^ 2 * (w i / f i b) := fun i ↦ by
    have hfa := hf_pos i a ha
    have hfb := hf_pos i b hb
    have hlin_pos : 0 < p * f i a + q * f i b := by rcases hp.eq_or_lt with rfl | _ <;> nlinarith
    have hconc : p * f i a + q * f i b ≤ f i (p • a + q • b) := by
      simpa [smul_eq_mul] using (hf_conc i).2 ha hb hp hq hpq
    have hdiff : p * A ^ 2 / f i a + q * B ^ 2 / f i b -
        (p * A + q * B) ^ 2 / (p * f i a + q * f i b) =
        (p * q * (A * f i b - B * f i a) ^ 2) / (f i a * f i b * (p * f i a + q * f i b)) := by
      field_simp [hfa.ne', hfb.ne', hlin_pos.ne']; ring
    have hdiv2 : (p * A + q * B) ^ 2 / (p * f i a + q * f i b) ≤
        p * A ^ 2 / f i a + q * B ^ 2 / f i b := by rw [← sub_nonneg, hdiff]; positivity
    calc (p * A + q * B) ^ 2 * (w i / f i (p • a + q • b))
        ≤ (p * A + q * B) ^ 2 * (w i / (p * f i a + q * f i b)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hw i) hlin_pos hconc) (sq_nonneg _)
      _ = w i * ((p * A + q * B) ^ 2 / (p * f i a + q * f i b)) := by ring
      _ ≤ w i * (p * A ^ 2 / f i a + q * B ^ 2 / f i b) := mul_le_mul_of_nonneg_left hdiv2 (hw i)
      _ = p * A ^ 2 * (w i / f i a) + q * B ^ 2 * (w i / f i b) := by ring
  have hsum_le : (p * A + q * B) ^ 2 * ∑ i : I, w i / f i (p • a + q • b) ≤ p * A + q * B := by
    calc (p * A + q * B) ^ 2 * ∑ i : I, w i / f i (p • a + q • b)
        = ∑ i : I, (p * A + q * B) ^ 2 * (w i / f i (p • a + q • b)) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : I, (p * A ^ 2 * (w i / f i a) + q * B ^ 2 * (w i / f i b)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = p * A ^ 2 * A⁻¹ + q * B ^ 2 * B⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp [A, B]
      _ = p * A + q * B := by field_simp [hA.ne', hB.ne']
  have hmul_le : (p * A + q * B) * ∑ i : I, w i / f i (p • a + q • b) ≤ 1 :=
    le_of_mul_le_mul_left (by linarith :
      (p * A + q * B) * ((p * A + q * B) * ∑ i : I, w i / f i (p • a + q • b)) ≤
        (p * A + q * B) * 1) hpq_pos
  simpa [smul_eq_mul, A, B, one_div] using (le_div_iff₀ hSc).mpr hmul_le

private lemma uldpM1_concaveOn_alpha {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ uldpM1 v ε α t) := by
  by_cases hv1 : v = 1
  · subst hv1; simpa [uldpM1_def] using concaveOn_const 0 (convex_Icc 0 1)
  · have hv2 : 2 ≤ v := by omega
    have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
    let wt : Fin v → ℝ := fun i ↦ t i * ((i.1 + 1 : ℝ) * (v - (i.1 + 1 : ℝ)))
    let f : Fin v → ℝ → ℝ := fun i α ↦
      (α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) * ((i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ))
    have hwt : ∀ i : Fin v, 0 ≤ wt i := fun i ↦ by
      have : (i.1 + 1 : ℝ) ≤ v := by exact_mod_cast i.2
      exact mul_nonneg (ht.nonneg i) (mul_nonneg (by positivity) (by linarith))
    have hf_pos : ∀ i : Fin v, ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < f i α := fun i α hα ↦ by
      have h1 : 0 ≤ α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
        mul_nonneg (mul_nonneg hα.1 (by positivity)) hexp_sub.le
      have h2 : 0 ≤ (i.1 + 1 : ℝ) * (Real.exp ε - 1) := by positivity
      exact mul_pos (by linarith) (by linarith)
    have hf_conc : ∀ i : Fin v, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (f i) := fun i ↦
      ⟨convex_Icc 0 1, fun a _ b _ p q _ _ hpq ↦ by
        have hq_eq : q = 1 - p := by linarith
        dsimp only [f]; simp only [smul_eq_mul, hq_eq]; exact le_of_eq (by ring)⟩
    have hdenom_eq : ∀ α : ℝ, uldpDenom1 v ε α t = ∑ i : Fin v, wt i / f i α := fun α ↦ by
      rw [uldpDenom1_def]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [wt, f]; ring
    have hsum_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin v, wt i / f i α := fun α hα ↦ by
      rw [← hdenom_eq]; exact (uldpDenom1_pos_iff hv2 ht hε hα.1).mpr (ht_ne hv2)
    have hhm := weighted_harmonic_mean_concaveOn (convex_Icc 0 1) hwt hf_pos hf_conc hsum_pos
    have hfun : (fun α ↦ uldpM1 v ε α t) = fun α ↦
        ((v - 1 : ℝ) ^ 2 / (v * (Real.exp ε - 1) ^ 2)) • (∑ i : Fin v, wt i / f i α)⁻¹ := by
      ext α; simp only [uldpM1_def, hv1, ite_false, hdenom_eq α, smul_eq_mul, div_mul_inv_split]
    rw [hfun]; exact hhm.smul (by positivity)

private lemma uldpM2_concaveOn_alpha {w v : ℕ} {ε : ℝ} {t : Fin v → ℝ} :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ uldpM2 w v ε α t) :=
  ⟨convex_Icc 0 1, fun a _ b _ p q _ _ hpq ↦ by
    have hq_eq : q = 1 - p := by linarith
    simp only [uldpM2_def, smul_eq_mul, hq_eq]; exact le_of_eq (by ring)⟩

private lemma uldpM3_concaveOn_alpha {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε : ℝ} (hε : 0 < ε)
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ uldpM3 w v ε α t) := by
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  let wt : Fin v → ℝ := fun i ↦ t i * (i.1 + 1 : ℝ)
  let f : Fin v → ℝ → ℝ := fun i α ↦ (1 - α) * (α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v)
  have hwt : ∀ i : Fin v, 0 ≤ wt i := fun i ↦ mul_nonneg (ht.nonneg i) (by positivity)
  have hf_pos : ∀ i : Fin v, ∀ α ∈ Set.Ico (0 : ℝ) 1, 0 < f i α := fun i α hα ↦ by
    have : 0 ≤ α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
      mul_nonneg (mul_nonneg hα.1 (by positivity)) hexp_sub.le
    exact mul_pos (sub_pos.mpr hα.2) (by linarith)
  have hf_conc : ∀ i : Fin v, ConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (f i) := fun i ↦
    ⟨convex_Ico 0 1, fun a _ b _ p q hp hq hpq ↦ by
      have hq_eq : q = 1 - p := by linarith
      dsimp only [f]; simp only [smul_eq_mul, hq_eq]
      have hdiff : (1 - (p * a + (1 - p) * b)) *
            ((p * a + (1 - p) * b) * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) -
          (p * ((1 - a) * (a * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v)) +
            (1 - p) * ((1 - b) * (b * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v))) =
          p * (1 - p) * (i.1 + 1 : ℝ) * (Real.exp ε - 1) * (a - b) ^ 2 := by ring
      have : 0 ≤ 1 - p := by linarith
      have hnn : 0 ≤ p * (1 - p) * (i.1 + 1 : ℝ) * (Real.exp ε - 1) * (a - b) ^ 2 := by positivity
      linarith⟩
  have hsum_eq : ∀ α : ℝ, ∑ i : Fin v, wt i / f i α = uldpDenom3 v ε α t / (1 - α) := fun α ↦ by
    rw [uldpDenom3_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [wt, f]; rw [mul_comm (1 - α), ← div_div, mul_div_assoc]
  have hIco : ConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (fun α ↦ uldpM3 w v ε α t) := by
    have hsum_pos : ∀ α ∈ Set.Ico (0 : ℝ) 1, 0 < ∑ i : Fin v, wt i / f i α := fun α hα ↦ by
      rw [hsum_eq α]; exact div_pos (uldpDenom3_pos ht hε hα.1) (sub_pos.mpr hα.2)
    have hhm := weighted_harmonic_mean_concaveOn (convex_Ico 0 1) hwt hf_pos hf_conc hsum_pos
    have hfun : (fun α ↦ uldpM3 w v ε α t) = fun α ↦
        ((w : ℝ) / (v * (w - v : ℝ) * (Real.exp ε - 1))) • (∑ i : Fin v, wt i / f i α)⁻¹ := by
      ext α; rw [uldpM3_def, hsum_eq α, inv_div]
      simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
    rw [hfun]; exact hhm.smul (by positivity)
  have hM3_one : uldpM3 w v ε 1 t = 0 := by rw [uldpM3_def, sub_self, mul_zero, zero_div]
  have hleft_one : ∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      p * uldpM3 w v ε a t + q * uldpM3 w v ε 1 t ≤ uldpM3 w v ε (p * a + q * 1) t := by
    intro a ha p q hp hq hpq
    rw [hM3_one, mul_zero, add_zero, mul_one]
    rcases hp.eq_or_lt with rfl | hp_pos
    · simp [show q = 1 by linarith, hM3_one]
    · have ha_le : a ≤ p * a + q := by nlinarith [ha.2]
      have hd_le : uldpDenom3 v ε (p * a + q) t ≤ uldpDenom3 v ε a t := by
        rw [uldpDenom3_def, uldpDenom3_def]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
        have : 0 ≤ a * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
          mul_nonneg (mul_nonneg ha.1 (by positivity)) hexp_sub.le
        have hcoef : 0 ≤ (i.1 + 1 : ℝ) * (Real.exp ε - 1) := by positivity
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
      have hd_comb_pos := uldpDenom3_pos ht hε (by nlinarith [ha.1] : 0 ≤ p * a + q)
      have h1_a : 0 ≤ 1 - a := by linarith [ha.2]
      rw [uldpM3_def, uldpM3_def, show 1 - (p * a + q) = p * (1 - a) by linarith]
      calc p * (((w : ℝ) * (1 - a)) /
            (v * (w - v : ℝ) * (Real.exp ε - 1) * uldpDenom3 v ε a t))
          = ((w : ℝ) * (p * (1 - a))) /
              (v * (w - v : ℝ) * (Real.exp ε - 1) * uldpDenom3 v ε a t) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hd_le (by positivity))
  refine ⟨convex_Icc 0 1, fun a ha b hb p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha.2 with rfl | ha_lt <;> rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
  · rw [show p * 1 + q * 1 = 1 by linarith, hM3_one]; linarith
  · rw [add_comm (p * 1), add_comm (p * uldpM3 w v ε 1 t)]
    exact hleft_one b ⟨hb.1, hb_lt⟩ q p hq hp (by linarith)
  · exact hleft_one a ⟨ha.1, ha_lt⟩ p q hp hq hpq
  · simpa [smul_eq_mul] using hIco.2 ⟨ha.1, ha_lt⟩ ⟨hb.1, hb_lt⟩ hp hq hpq

/-- For $1 \le v < w$, $\epsilon > 0$, and $t \in \Delta_v$ ($t \ne \delta^{(v; v)}$ when
$v \ge 2$), the objective $\alpha \mapsto M(\alpha, t)$ is concave on $[0, 1]$. -/
theorem uldpObjective_concaveOn_alpha {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ uldpObjective w v ε α t) := by
  rw [show (fun α ↦ uldpObjective w v ε α t) =
      ((fun α ↦ uldpM1 v ε α t) + fun α ↦ uldpM2 w v ε α t) + fun α ↦ uldpM3 w v ε α t from
    funext fun α ↦ uldpObjective_def w v ε α t]
  exact ((uldpM1_concaveOn_alpha hv hε ht ht_ne).add uldpM2_concaveOn_alpha).add
    (uldpM3_concaveOn_alpha hv hwv hε ht)

private lemma convex_probSimplex (v : ℕ) : Convex ℝ (probSimplex v) := by
  intro t₁ ht₁ t₂ ht₂ p q hp hq hpq
  rw [mem_probSimplex_iff] at ht₁ ht₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg hp (ht₁.1 i)) (mul_nonneg hq (ht₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ht₁.2, ht₂.2, mul_one, hpq]

private lemma convexOn_const_div_linear {v : ℕ} {T : Set (Fin v → ℝ)} (hT : Convex ℝ T)
    {c : ℝ} (hc : 0 ≤ c) {d : (Fin v → ℝ) → ℝ} (hd_pos : ∀ t ∈ T, 0 < d t)
    (hd_lin : ∀ t₁ t₂ : Fin v → ℝ, ∀ p q : ℝ, d (p • t₁ + q • t₂) = p * d t₁ + q * d t₂) :
    ConvexOn ℝ T (fun t ↦ c / d t) := by
  refine ⟨hT, fun t₁ ht₁ t₂ ht₂ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul, hd_lin]
  have ha := hd_pos t₁ ht₁
  have hb := hd_pos t₂ ht₂
  have hlin_pos : 0 < p * d t₁ + q * d t₂ := by rcases hp.eq_or_lt with rfl | _ <;> nlinarith
  have hdiff : (p * (d t₁)⁻¹ + q * (d t₂)⁻¹) * (p * d t₁ + q * d t₂) - (p + q) ^ 2 =
      (p * q * (d t₁ - d t₂) ^ 2) / (d t₁ * d t₂) := by field_simp [ha.ne', hb.ne']; ring
  have hinv : (p * d t₁ + q * d t₂)⁻¹ ≤ p * (d t₁)⁻¹ + q * (d t₂)⁻¹ := by
    have : 0 ≤ (p * q * (d t₁ - d t₂) ^ 2) / (d t₁ * d t₂) := by positivity
    rw [hpq, one_pow] at hdiff
    rw [← one_div, div_le_iff₀ hlin_pos]; linarith
  calc c / (p * d t₁ + q * d t₂) = c * (p * d t₁ + q * d t₂)⁻¹ := div_eq_mul_inv _ _
    _ ≤ c * (p * (d t₁)⁻¹ + q * (d t₂)⁻¹) := mul_le_mul_of_nonneg_left hinv hc
    _ = p * (c / d t₁) + q * (c / d t₂) := by simp only [div_eq_mul_inv]; ring

/-- For $1 \le v < w$, $\epsilon > 0$, and $\alpha \in [0, 1]$, the objective $t \mapsto
M(\alpha, t)$ is convex on $\Delta_v \setminus \{\delta^{(v; v)}\}$ (or all of $\Delta_v$
when $v = 1$). -/
theorem uldpObjective_convexOn_t {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ {t ∈ probSimplex v | ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩}
      (fun t ↦ uldpObjective w v ε α t) := by
  let T : Set (Fin v → ℝ) :=
    {t ∈ probSimplex v | ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩}
  have hsum_lin : ∀ wt : Fin v → ℝ, ∀ t₁ t₂ : Fin v → ℝ, ∀ p q : ℝ,
      (∑ i : Fin v, (p • t₁ + q • t₂) i * wt i) =
        p * (∑ i : Fin v, t₁ i * wt i) + q * (∑ i : Fin v, t₂ i * wt i) := fun wt t₁ t₂ p q ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd1_lin : ∀ t₁ t₂ p q,
      uldpDenom1 v ε α (p • t₁ + q • t₂) = p * uldpDenom1 v ε α t₁ + q * uldpDenom1 v ε α t₂ :=
    fun t₁ t₂ p q ↦ by simp only [uldpDenom1_def]; exact hsum_lin _ t₁ t₂ p q
  have hT_conv : Convex ℝ T := fun t₁ ht₁ t₂ ht₂ p q hp hq hpq ↦ by
    refine ⟨convex_probSimplex v ht₁.1 ht₂.1 hp hq hpq, fun hv2 ↦ ?_⟩
    have hd₁ := (uldpDenom1_pos_iff hv2 ht₁.1 hε hα.1).mpr (ht₁.2 hv2)
    have hd₂ := (uldpDenom1_pos_iff hv2 ht₂.1 hε hα.1).mpr (ht₂.2 hv2)
    have hpos : 0 < uldpDenom1 v ε α (p • t₁ + q • t₂) := by
      rw [hd1_lin]; rcases hp.eq_or_lt with rfl | _ <;> nlinarith
    exact (uldpDenom1_pos_iff hv2 (convex_probSimplex v ht₁.1 ht₂.1 hp hq hpq) hε hα.1).mp hpos
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hwv1_nn : 0 ≤ (w - v - 1 : ℝ) := by
    have : (v : ℝ) + 1 ≤ w := by exact_mod_cast (by omega : v + 1 ≤ w)
    linarith
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hM1 : ConvexOn ℝ T (fun t ↦ uldpM1 v ε α t) := by
    by_cases hv1 : v = 1
    · subst hv1; simpa [uldpM1_def] using convexOn_const 0 hT_conv
    · have hv2 : 2 ≤ v := by omega
      simpa [uldpM1_def, hv1, ite_false, div_div] using convexOn_const_div_linear hT_conv
        (by positivity : 0 ≤ (v - 1 : ℝ) ^ 2 / (v * (Real.exp ε - 1) ^ 2))
        (fun t ht ↦ (uldpDenom1_pos_iff hv2 ht.1 hε hα.1).mpr (ht.2 hv2)) hd1_lin
  have hM2 : ConvexOn ℝ T (fun t ↦ uldpM2 w v ε α t) := by
    simpa [uldpM2_def, div_div] using convexOn_const_div_linear hT_conv
      (by positivity : 0 ≤ ((w - v - 1 : ℝ) * (1 - α)) / ((w - v : ℝ) * (Real.exp ε - 1)))
      (fun t ht ↦ uldpDenom2_pos ht.1 hε)
      (fun t₁ t₂ p q ↦ by simp only [uldpDenom2_def]; exact hsum_lin _ t₁ t₂ p q)
  have hM3 : ConvexOn ℝ T (fun t ↦ uldpM3 w v ε α t) := by
    simpa [uldpM3_def, div_div] using convexOn_const_div_linear hT_conv
      (by positivity : 0 ≤ ((w : ℝ) * (1 - α)) / (v * (w - v : ℝ) * (Real.exp ε - 1)))
      (fun t ht ↦ uldpDenom3_pos ht.1 hε hα.1)
      (fun t₁ t₂ p q ↦ by simp only [uldpDenom3_def]; exact hsum_lin _ t₁ t₂ p q)
  rw [show (fun t ↦ uldpObjective w v ε α t) =
      ((fun t ↦ uldpM1 v ε α t) + fun t ↦ uldpM2 w v ε α t) + fun t ↦ uldpM3 w v ε α t from
    funext fun t ↦ uldpObjective_def w v ε α t]
  exact (hM1.add hM2).add hM3

/-! ### Section 2: Saddle-Point Existence and Minimax Equality -/

/-- A pair $(\alpha^*, t^*) \in [0, 1] \times \Delta_v$ (with $t^* \ne \delta^{(v; v)}$ when
$v \ge 2$) is a saddle point of the ULDP objective $M(\alpha, t)$ if $M(\alpha, t^*) \le
M(\alpha^*, t^*) \le M(\alpha^*, t)$ for all $\alpha \in [0, 1]$ and $t \in \Delta_v$ away from
$\delta^{(v; v)}$. -/
def IsUldpSaddlePoint (w v : ℕ) (ε αStar : ℝ) (tStar : Fin v → ℝ) : Prop :=
  αStar ∈ Set.Icc (0 : ℝ) 1 ∧ tStar ∈ probSimplex v ∧
    (∀ h : 2 ≤ v, tStar ≠ simplexPointMass v ⟨v - 1, by omega⟩) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, uldpObjective w v ε α tStar ≤ uldpObjective w v ε αStar tStar) ∧
    (∀ t ∈ probSimplex v, (∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩) →
      uldpObjective w v ε αStar tStar ≤ uldpObjective w v ε αStar t)

/-- Definitional unfolding of `IsUldpSaddlePoint`. -/
theorem isUldpSaddlePoint_def (w v : ℕ) (ε αStar : ℝ) (tStar : Fin v → ℝ) :
    IsUldpSaddlePoint w v ε αStar tStar =
      (αStar ∈ Set.Icc (0 : ℝ) 1 ∧ tStar ∈ probSimplex v ∧
        (∀ h : 2 ≤ v, tStar ≠ simplexPointMass v ⟨v - 1, by omega⟩) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          uldpObjective w v ε α tStar ≤ uldpObjective w v ε αStar tStar) ∧
        (∀ t ∈ probSimplex v, (∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩) →
          uldpObjective w v ε αStar tStar ≤ uldpObjective w v ε αStar t)) := by
  rfl

/-- Logical characterization of `IsUldpSaddlePoint`. -/
@[simp, grind =]
theorem isUldpSaddlePoint_iff {w v : ℕ} {ε αStar : ℝ} {tStar : Fin v → ℝ} :
    IsUldpSaddlePoint w v ε αStar tStar ↔
      αStar ∈ Set.Icc (0 : ℝ) 1 ∧ tStar ∈ probSimplex v ∧
        (∀ h : 2 ≤ v, tStar ≠ simplexPointMass v ⟨v - 1, by omega⟩) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          uldpObjective w v ε α tStar ≤ uldpObjective w v ε αStar tStar) ∧
        (∀ t ∈ probSimplex v, (∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩) →
          uldpObjective w v ε αStar tStar ≤ uldpObjective w v ε αStar t) := by
  rfl

/-- Equivalence between `IsUldpSaddlePoint` and `IsSaddlePointOn` for the negated objective
$-M(\alpha, t)$. -/
theorem isUldpSaddlePoint_iff_isSaddlePointOn_neg {w v : ℕ} {ε αStar : ℝ} {tStar : Fin v → ℝ} :
    IsUldpSaddlePoint w v ε αStar tStar ↔
      αStar ∈ Set.Icc (0 : ℝ) 1 ∧ tStar ∈ probSimplex v ∧
        (∀ h : 2 ≤ v, tStar ≠ simplexPointMass v ⟨v - 1, by omega⟩) ∧
        IsSaddlePointOn (Set.Icc (0 : ℝ) 1)
          {t ∈ probSimplex v | ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩}
          (fun α t ↦ -uldpObjective w v ε α t) αStar tStar := by
  rw [isUldpSaddlePoint_iff]
  constructor
  · rintro ⟨hα, ht, hne, hmax, hmin⟩
    exact ⟨hα, ht, hne, fun α hα' t ht' ↦ neg_le_neg ((hmax α hα').trans (hmin t ht'.1 ht'.2))⟩
  · rintro ⟨hα, ht, hne, hs⟩
    exact ⟨hα, ht, hne, fun α hα' ↦ neg_le_neg_iff.mp (hs α hα' tStar ⟨ht, hne⟩),
      fun t ht' htne ↦ neg_le_neg_iff.mp (hs αStar hα t ⟨ht', htne⟩)⟩

/-- Equivalence between `IsUldpSaddlePoint` and `IsSaddlePointOn` for the extended-nonnegative-real
objective `uldpObjectiveENNReal` on $\Delta_v \times [0, 1]$. -/
theorem isUldpSaddlePoint_iff_isSaddlePointOn_ennreal {w v : ℕ} (_hv : 1 ≤ v) (hwv : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε) :
    IsUldpSaddlePoint w v ε αStar tStar ↔
      αStar ∈ Set.Icc (0 : ℝ) 1 ∧ tStar ∈ probSimplex v ∧
        (∀ h : 2 ≤ v, tStar ≠ simplexPointMass v ⟨v - 1, by omega⟩) ∧
        IsSaddlePointOn (probSimplex v) (Set.Icc (0 : ℝ) 1)
          (fun t α ↦ uldpObjectiveENNReal w v ε α t) tStar αStar := by
  rw [isUldpSaddlePoint_iff]
  constructor
  · rintro ⟨hα, ht, hne, hmax, hmin⟩
    refine ⟨hα, ht, hne, fun t ht' α hα' ↦ ?_⟩
    dsimp only
    rw [uldpObjectiveENNReal_of_ne w v ε α tStar hne]
    by_cases hlast : ∃ h : 2 ≤ v, t = simplexPointMass v ⟨v - 1, by omega⟩
    · rcases hlast with ⟨hv2, rfl⟩
      rw [uldpObjectiveENNReal_pointMass_last w v ε αStar hv2]
      exact le_top
    · push Not at hlast
      rw [uldpObjectiveENNReal_of_ne w v ε αStar t hlast]
      exact ENNReal.ofReal_le_ofReal ((hmax α hα').trans (hmin t ht' hlast))
  · rintro ⟨hα, ht, hne, hs⟩
    refine ⟨hα, ht, hne, fun α hα' ↦ ?_, fun t ht' htne ↦ ?_⟩
    · have hle := hs tStar ht α hα'; dsimp only at hle
      rw [uldpObjectiveENNReal_of_ne w v ε α tStar hne,
        uldpObjectiveENNReal_of_ne w v ε αStar tStar hne] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (uldpObjective_nonneg hwv ht hε hα)).mp hle
    · have hle := hs t ht' αStar hα; dsimp only at hle
      rw [uldpObjectiveENNReal_of_ne w v ε αStar tStar hne,
        uldpObjectiveENNReal_of_ne w v ε αStar t htne] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (uldpObjective_nonneg hwv ht' hε hα)).mp hle

private lemma isCompact_probSimplex (v : ℕ) : IsCompact (probSimplex v) := by
  have heq : probSimplex v =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin v) ↦ ⇑t.weights) := by
    ext p; rw [probSimplex_def, Set.mem_ofPred_eq, ProbabilityTheory.isProbDist_iff_mem_stdSimplex]
  rw [heq]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin v)).continuous

private lemma continuousOn_uldpObjective {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε) {Y : Set (Fin v → ℝ)}
    (hY : Y ⊆ {t ∈ probSimplex v | ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩}) :
    ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpObjective w v ε p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hsum_cont : ∀ g : Fin v → ℝ → ℝ, (∀ i, ContinuousOn (g i) (Set.Icc (0 : ℝ) 1)) →
      ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ ∑ i : Fin v, p.2 i * g i p.1)
        (Set.Icc (0 : ℝ) 1 ×ˢ Y) := fun g hg ↦ continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i |>.comp continuous_snd).continuousOn.mul
      ((hg i).comp continuousOn_fst fun _ hp ↦ hp.1)
  have hlin_cont : ∀ i : Fin v, ContinuousOn
      (fun α : ℝ ↦ α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) (Set.Icc (0 : ℝ) 1) := fun i ↦
    (((continuous_id.mul continuous_const).mul continuous_const).add continuous_const).continuousOn
  have hlin_pos : ∀ i : Fin v, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      0 < α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v := fun i α hα ↦ by
    have : 0 ≤ α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
      mul_nonneg (mul_nonneg hα.1 (by positivity)) hexp_sub.le
    linarith
  have hexp_pos : ∀ i : Fin v, 0 < (i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ) := fun i ↦ by
    have : 0 ≤ (i.1 + 1 : ℝ) * (Real.exp ε - 1) := by positivity
    linarith
  have hd1_cont : ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpDenom1 v ε p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
    simp only [uldpDenom1_def]
    exact hsum_cont _ fun i ↦ continuousOn_const.div ((hlin_cont i).mul continuousOn_const)
      fun α hα ↦ (mul_pos (hlin_pos i α hα) (hexp_pos i)).ne'
  have hd2_cont : ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpDenom2 v ε p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
    simp only [uldpDenom2_def]; exact hsum_cont _ fun _ ↦ continuousOn_const
  have hd3_cont : ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpDenom3 v ε p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
    simp only [uldpDenom3_def]
    exact hsum_cont _ fun i ↦ continuousOn_const.div (hlin_cont i) fun α hα ↦ (hlin_pos i α hα).ne'
  have hM1_cont : ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpM1 v ε p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
    by_cases hv1 : v = 1
    · subst hv1; simp only [uldpM1_def, ite_true]; exact continuousOn_const
    · have hv2 : 2 ≤ v := by omega
      simp only [uldpM1_def, hv1, ite_false]
      refine continuousOn_const.div (continuousOn_const.mul hd1_cont) fun ⟨α, t⟩ ⟨hα, ht⟩ ↦ ?_
      have hd1 := (uldpDenom1_pos_iff hv2 (hY ht).1 hε hα.1).mpr ((hY ht).2 hv2); positivity
  have hM2_cont : ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpM2 w v ε p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
    simp only [uldpM2_def]
    refine (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).div
      (continuousOn_const.mul hd2_cont) fun ⟨_, t⟩ ⟨_, ht⟩ ↦ ?_
    have hd2 := uldpDenom2_pos (hY ht).1 hε; positivity
  have hM3_cont : ContinuousOn (fun p : ℝ × (Fin v → ℝ) ↦ uldpM3 w v ε p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Y) := by
    simp only [uldpM3_def]
    refine (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).div
      (continuousOn_const.mul hd3_cont) fun ⟨α, t⟩ ⟨hα, ht⟩ ↦ ?_
    have hd3 := uldpDenom3_pos (hY ht).1 hε hα.1; positivity
  simp only [uldpObjective_def]; exact (hM1_cont.add hM2_cont).add hM3_cont

private lemma uldpDenom1_le_mul_one_sub_last {v : ℕ} (hv : 1 ≤ v) {ε α B : ℝ}
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hbnd : ∀ i : Fin v, i.1 ≠ v - 1 →
      ((i.1 + 1 : ℝ) * (v - (i.1 + 1 : ℝ))) /
        ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) *
          ((i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ))) ≤ B) :
    uldpDenom1 v ε α t ≤ B * (1 - t ⟨v - 1, by omega⟩) := by
  let ilast : Fin v := ⟨v - 1, by omega⟩
  rw [uldpDenom1_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ilast)]
  have hlast : t ilast * (((ilast.1 + 1 : ℝ) * (v - (ilast.1 + 1 : ℝ))) /
      ((α * (ilast.1 + 1 : ℝ) * (Real.exp ε - 1) + v) *
        ((ilast.1 + 1 : ℝ) * Real.exp ε + v - (ilast.1 + 1 : ℝ)))) = 0 := by
    have hsub : (v : ℝ) - ((ilast.1 : ℝ) + 1) = 0 := by
      simp only [ilast]; rw [Nat.cast_sub hv]; ring
    rw [hsub]; ring
  rw [hlast, zero_add]
  calc ∑ i ∈ Finset.univ.erase ilast, _
      ≤ ∑ i ∈ Finset.univ.erase ilast, t i * B := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left
          (hbnd i fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)) (ht.nonneg i)
    _ = B * ∑ i ∈ Finset.univ.erase ilast, t i := by rw [← Finset.sum_mul, mul_comm]
    _ = B * (1 - t ilast) := by
        have := Finset.add_sum_erase Finset.univ t (Finset.mem_univ ilast)
        rw [show ∑ i ∈ Finset.univ.erase ilast, t i = 1 - t ilast by linarith [ht.sum_eq_one]]

/-- **Existence of a saddle point** for the ULDP objective $M(\alpha, t)$ on
$[0, 1] \times (\Delta_v \setminus \{\delta^{(v; v)}\})$ (or $[0, 1] \times \Delta_1$ when
$v = 1$). -/
theorem exists_saddlePoint_uldpObjective {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ αStar : ℝ, ∃ tStar : Fin v → ℝ, IsUldpSaddlePoint w v ε αStar tStar := by
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hwv1_nn : 0 ≤ (w - v - 1 : ℝ) := by
    have : (v : ℝ) + 1 ≤ w := by exact_mod_cast (by omega : v + 1 ≤ w)
    linarith
  by_cases hv1 : v = 1
  · subst hv1
    let tStar : Fin 1 → ℝ := simplexPointMass 1 ⟨0, by omega⟩
    have htStar : tStar ∈ probSimplex 1 := simplexPointMass_mem_stdSimplex 1 ⟨0, by omega⟩
    have hcont : ContinuousOn (fun α ↦ uldpObjective w 1 ε α tStar) (Set.Icc (0 : ℝ) 1) := by
      have hd2 := (uldpDenom2_pos htStar hε).ne'
      have hM1 : ContinuousOn (fun α ↦ uldpM1 1 ε α tStar) (Set.Icc (0 : ℝ) 1) := by
        simp only [uldpM1_def, ite_true]; exact continuousOn_const
      have hM2 : ContinuousOn (fun α ↦ uldpM2 w 1 ε α tStar) (Set.Icc (0 : ℝ) 1) := by
        simp only [uldpM2_def]
        exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const _
      have hd3_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < uldpDenom3 1 ε α tStar := fun α hα ↦
        uldpDenom3_pos htStar hε hα.1
      have hd3 : ContinuousOn (fun α ↦ uldpDenom3 1 ε α tStar) (Set.Icc (0 : ℝ) 1) := by
        simp only [uldpDenom3_def]
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul <|
          continuousOn_const.div (((continuous_id.mul continuous_const).mul continuous_const).add
            continuous_const).continuousOn fun α hα ↦ by
              have hcast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
              have : 0 ≤ α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
                mul_nonneg (mul_nonneg hα.1 (by positivity)) hexp_sub.le
              linarith
      have hM3 : ContinuousOn (fun α ↦ uldpM3 w 1 ε α tStar) (Set.Icc (0 : ℝ) 1) := by
        simp only [uldpM3_def]
        refine (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
          (continuousOn_const.mul hd3) fun α hα ↦ ?_
        have hd3p := hd3_pos α hα; positivity
      simp only [uldpObjective_def]; exact (hM1.add hM2).add hM3
    obtain ⟨αStar, hαStar, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
    refine ⟨αStar, tStar, hαStar, htStar, fun h ↦ by omega, fun α hα ↦ hmax hα, fun t ht _ ↦ ?_⟩
    have h1 : t ⟨0, by omega⟩ = 1 := by simpa using ht.sum_eq_one
    rw [eq_simplexPointMass_of_apply_eq_one ht h1]
  · have hv2 : 2 ≤ v := by omega
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
    let t₀ : Fin v → ℝ := simplexPointMass v ⟨0, by omega⟩
    have ht₀ : t₀ ∈ probSimplex v := simplexPointMass_mem_stdSimplex v ⟨0, by omega⟩
    have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
      have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
      linarith
    have hd_bnd : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ((v - 1 : ℝ) / ((Real.exp ε - 1 + v) ^ 2) ≤ uldpDenom1 v ε α t₀) ∧
        (1 / (Real.exp ε - 1 + v) ≤ uldpDenom2 v ε t₀) ∧
        (1 / (Real.exp ε - 1 + v) ≤ uldpDenom3 v ε α t₀) := fun α hα ↦ by
      have hα_le : α * (Real.exp ε - 1) + v ≤ Real.exp ε - 1 + v := by nlinarith [hα.2]
      have hα_pos : 0 < α * (Real.exp ε - 1) + v := by
        have : 0 ≤ α * (Real.exp ε - 1) := mul_nonneg hα.1 hexp_sub.le; linarith
      have hd1 : uldpDenom1 v ε α t₀ =
          ((v : ℝ) - 1) / ((α * (Real.exp ε - 1) + v) * (Real.exp ε - 1 + v)) := by
        rw [uldpDenom1_def, sum_simplexPointMass_mul ⟨0, by omega⟩]
        simp only [Nat.cast_zero, zero_add, one_mul, mul_one]; congr 2; ring
      have hd2 : uldpDenom2 v ε t₀ = 1 / (Real.exp ε - 1 + v) := by
        rw [uldpDenom2_def, sum_simplexPointMass_mul ⟨0, by omega⟩]
        simp only [Nat.cast_zero, zero_add, one_mul]; congr 1; ring
      have hd3 : uldpDenom3 v ε α t₀ = 1 / (α * (Real.exp ε - 1) + v) := by
        rw [uldpDenom3_def, sum_simplexPointMass_mul ⟨0, by omega⟩]
        simp only [Nat.cast_zero, zero_add, mul_one]
      refine ⟨?_, hd2.ge, ?_⟩
      · rw [hd1, sq]; exact div_le_div_of_nonneg_left hv1_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right hα_le (by positivity))
      · rw [hd3]; exact div_le_div_of_nonneg_left zero_le_one hα_pos hα_le
    set C : ℝ := ((v - 1 : ℝ) ^ 2 / (v * (Real.exp ε - 1) ^ 2 *
          ((v - 1 : ℝ) / (Real.exp ε - 1 + v) ^ 2)) +
        (w - v - 1 : ℝ) / ((w - v : ℝ) * (Real.exp ε - 1) * (1 / (Real.exp ε - 1 + v))) +
        (w : ℝ) / (v * (w - v : ℝ) * (Real.exp ε - 1) * (1 / (Real.exp ε - 1 + v)))) + 1
    have hC_pos : 0 < C := by positivity
    have hM_le_C : ∀ α ∈ Set.Icc (0 : ℝ) 1, uldpObjective w v ε α t₀ ≤ C := fun α hα ↦ by
      obtain ⟨hd1_ge, hd2_ge, hd3_ge⟩ := hd_bnd α hα
      have h1α : 1 - α ≤ 1 := by linarith [hα.1]
      have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
      have hm1 : uldpM1 v ε α t₀ ≤ (v - 1 : ℝ) ^ 2 /
          (v * (Real.exp ε - 1) ^ 2 * ((v - 1 : ℝ) / (Real.exp ε - 1 + v) ^ 2)) := by
        simp only [uldpM1_def, hv1, ite_false]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hd1_ge (by positivity))
      have hm2 : uldpM2 w v ε α t₀ ≤
          (w - v - 1 : ℝ) / ((w - v : ℝ) * (Real.exp ε - 1) * (1 / (Real.exp ε - 1 + v))) := by
        rw [uldpM2_def]; exact div_le_div₀ (by positivity)
          (mul_le_of_le_one_right hwv1_nn h1α) (by positivity)
          (mul_le_mul_of_nonneg_left hd2_ge (by positivity))
      have hm3 : uldpM3 w v ε α t₀ ≤
          (w : ℝ) / (v * (w - v : ℝ) * (Real.exp ε - 1) * (1 / (Real.exp ε - 1 + v))) := by
        rw [uldpM3_def]; exact div_le_div₀ (by positivity)
          (mul_le_of_le_one_right (by positivity) h1α) (by positivity)
          (mul_le_mul_of_nonneg_left hd3_ge (by positivity))
      rw [uldpObjective_def]; dsimp only [C]; linarith
    set K : ℝ := (v - 1 : ℝ) ^ 2 / (v * (Real.exp ε - 1) ^ 2)
    have hK_pos : 0 < K := by positivity
    set δ : ℝ := min (1 / 2) (K / (2 * C))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    let ilast : Fin v := ⟨v - 1, by omega⟩
    let Yδ : Set (Fin v → ℝ) := {t ∈ probSimplex v | t ilast ≤ 1 - δ}
    have ht₀_Yδ : t₀ ∈ Yδ := ⟨ht₀, by
      have hne0 : (⟨0, by omega⟩ : Fin v) ≠ ilast := Fin.ne_of_val_ne (by dsimp [ilast]; omega)
      have hval : t₀ ilast = 0 := by simp [t₀, hne0.symm]
      linarith [min_le_left (1 / 2) (K / (2 * C))]⟩
    have hYδ_sub : Yδ ⊆ {t ∈ probSimplex v | ∀ h : 2 ≤ v, t ≠ simplexPointMass v ilast} :=
      fun t ⟨ht, hle⟩ ↦ ⟨ht, fun _ heq ↦ by
        rw [heq] at hle; simp only [simplexPointMass_apply, ite_true] at hle; linarith⟩
    have hYδ_comp : IsCompact Yδ :=
      (isCompact_probSimplex v).inter_right (isClosed_le (continuous_apply ilast) continuous_const)
    have hYδ_conv : Convex ℝ Yδ := fun t₁ ht₁ t₂ ht₂ p q hp hq hpq ↦
      ⟨convex_probSimplex v ht₁.1 ht₂.1 hp hq hpq, by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc p * t₁ ilast + q * t₂ ilast
            ≤ p * (1 - δ) + q * (1 - δ) := by gcongr; exacts [ht₁.2, ht₂.2]
          _ = 1 - δ := by rw [← add_mul, hpq, one_mul]⟩
    obtain ⟨αStar, hαStar, tStar, htStar, hsaddle⟩ :=
      GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
        (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc ⟨t₀, ht₀_Yδ⟩ hYδ_comp
        (continuousOn_uldpObjective hv hwv hε hYδ_sub).neg
        (fun t ht ↦ (uldpObjective_concaveOn_alpha hv hwv hε ht.1 (hYδ_sub ht).2).neg.quasiconvexOn)
        (fun α hα ↦
          ((uldpObjective_convexOn_t hv hwv hε hα).subset hYδ_sub hYδ_conv).neg.quasiconcaveOn)
    refine ⟨αStar, tStar, hαStar, htStar.1, (hYδ_sub htStar).2,
      fun α hα ↦ neg_le_neg_iff.mp (hsaddle α hα tStar htStar), fun t ht ht_ne ↦ ?_⟩
    by_cases ht_Yδ : t ∈ Yδ
    · exact neg_le_neg_iff.mp (hsaddle αStar hαStar t ht_Yδ)
    · have hgt : 1 - δ < t ilast := by by_contra! hle; exact ht_Yδ ⟨ht, hle⟩
      have hdenom_pos := (uldpDenom1_pos_iff hv2 ht hε hαStar.1).mpr (ht_ne hv2)
      have hdenom_le : uldpDenom1 v ε αStar t ≤ 1 - t ilast := by
        simpa using uldpDenom1_le_mul_one_sub_last hv ht (B := 1) fun i _ ↦ by
          have hle : (i.1 + 1 : ℝ) ≤ v := by exact_mod_cast i.2
          have h1 : (v : ℝ) ≤ αStar * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v := by
            have : 0 ≤ αStar * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
              mul_nonneg (mul_nonneg hαStar.1 (by positivity)) hexp_sub.le
            linarith
          have h2 : (v : ℝ) ≤ (i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ) := by
            have : 0 ≤ (i.1 + 1 : ℝ) * (Real.exp ε - 1) := by positivity
            linarith
          rw [div_le_one (by nlinarith)]
          exact (mul_le_mul hle (by linarith) (by linarith) hv_pos.le).trans
            (mul_le_mul h1 h2 hv_pos.le (by linarith))
      have hsub_pos : 0 < 1 - t ilast := lt_of_lt_of_le hdenom_pos hdenom_le
      have hM1_ge : 2 * C < uldpM1 v ε αStar t := by
        simp only [uldpM1_def, show v ≠ 1 by omega, ite_false]; rw [← div_div]
        have h1 : K / δ < K / (1 - t ilast) := div_lt_div_of_pos_left hK_pos hsub_pos (by linarith)
        have h2 := div_le_div_of_nonneg_left hK_pos.le hdenom_pos hdenom_le
        have h3 : 2 * C ≤ K / δ := (le_div_iff₀ hδ_pos).mpr <|
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
            (by field_simp [hC_pos.ne'])
        dsimp only [K] at h1 h2 h3; linarith
      have hM2_nn : 0 ≤ uldpM2 w v ε αStar t := by
        rw [uldpM2_def]; have := (uldpDenom2_pos ht hε).le
        have := sub_nonneg.mpr hαStar.2; positivity
      have hM3_nn : 0 ≤ uldpM3 w v ε αStar t := by
        rw [uldpM3_def]; have := (uldpDenom3_pos ht hε hαStar.1).le
        have := sub_nonneg.mpr hαStar.2; positivity
      have hM_gt_C : C < uldpObjective w v ε αStar t := by rw [uldpObjective_def]; linarith
      have hstar_le_t0 := neg_le_neg_iff.mp (hsaddle αStar hαStar t₀ ht₀_Yδ)
      exact (hstar_le_t0.trans (hM_le_C αStar hαStar)).trans hM_gt_C.le

/-- If $(\alpha^*, t^*)$ is a saddle point of `uldpObjective`, then
$\sup_{\alpha \in [0, 1]} \inf_{t \in \Delta_v} M(\alpha, t) = M(\alpha^*, t^*)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem iSup_iInf_uldpObjectiveENNReal_eq_of_saddlePoint {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar) :
    (⨆ α ∈ Set.Icc (0 : ℝ) 1, ⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (uldpObjective w v ε αStar tStar) := by
  obtain ⟨hα, ht, hne, hs_enn⟩ :=
    (isUldpSaddlePoint_iff_isSaddlePointOn_ennreal hv hwv hε).mp hs
  have hval := isSaddlePointOn_value (X := probSimplex v) (Y := Set.Icc (0 : ℝ) 1)
    (f := fun t α ↦ uldpObjectiveENNReal w v ε α t) ht hα hs_enn
  rw [hval.2, uldpObjectiveENNReal_of_ne w v ε αStar tStar hne]

/-- At any saddle point $(\alpha^*, t^*)$ of `uldpObjective`, both minimax extrema in
$\mathbb{R}_{\ge 0}^\infty$ coincide with `ENNReal.ofReal (uldpObjective w v ε αStar tStar)`. -/
theorem saddlePoint_minimax_uldpObjectiveENNReal {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar) :
    (⨆ α ∈ Set.Icc (0 : ℝ) 1, ⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (uldpObjective w v ε αStar tStar) ∧
    (⨅ t ∈ probSimplex v, ⨆ α ∈ Set.Icc (0 : ℝ) 1, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (uldpObjective w v ε αStar tStar) := by
  obtain ⟨hα, ht, hne, hs_enn⟩ :=
    (isUldpSaddlePoint_iff_isSaddlePointOn_ennreal hv hwv hε).mp hs
  have hval := isSaddlePointOn_value (X := probSimplex v) (Y := Set.Icc (0 : ℝ) 1)
    (f := fun t α ↦ uldpObjectiveENNReal w v ε α t) ht hα hs_enn
  rw [uldpObjectiveENNReal_of_ne w v ε αStar tStar hne] at hval
  exact ⟨hval.2, hval.1⟩

/-! ### Section 3: First-Order Optimality Condition -/

/-- First-order optimality conditions for $F(\alpha^*, t) = \frac{\partial}{\partial \alpha}
M(\alpha^*, t)$ at a maximizer $\alpha^* \in [0, 1]$ of $\alpha \mapsto M(\alpha, t)$:
$F(\alpha^*, t) = 0$ on $(0, 1)$, $F(0, t) \le 0$ at $0$, and $F(1, t) \ge 0$ at $1$. -/
theorem uldpObjectiveDeriv_foc_of_isMaxOn {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w)
    {ε αStar : ℝ} {t : Fin v → ℝ} (hε : 0 < ε) (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    (hα : αStar ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (fun α ↦ uldpObjective w v ε α t) (Set.Icc (0 : ℝ) 1) αStar) :
    (αStar ∈ Set.Ioo (0 : ℝ) 1 → uldpObjectiveDeriv w v ε αStar t = 0) ∧
    (αStar = 0 → uldpObjectiveDeriv w v ε 0 t ≤ 0) ∧
    (αStar = 1 → 0 ≤ uldpObjectiveDeriv w v ε 1 t) := by
  have hd : HasDerivAt (fun a ↦ uldpObjective w v ε a t)
      (uldpObjectiveDeriv w v ε αStar t) αStar := by
    rw [uldpObjectiveDeriv_eq_formula hv hwv ht ht_ne hε hα.1]
    exact hasDerivAt_uldpObjective hv hwv ht ht_ne hε hα.1
  refine ⟨fun hIoo ↦ (hmax.isLocalMax (Icc_mem_nhds hIoo.1 hIoo.2)).hasDerivAt_eq_zero hd,
    fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · subst h0
    refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
    have hmem : 0 + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hle := sub_nonpos.mpr (hmax hmem)
    simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.1.le) hle
  · subst h1
    refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with h hh
    have hmem : 1 + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hle := sub_nonpos.mpr (hmax hmem)
    simpa [smul_eq_mul] using mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le) hle

/-- First-order optimality condition at any saddle point $(\alpha^*, t^*)$ of `uldpObjective`. -/
theorem uldpObjectiveDeriv_foc_of_isUldpSaddlePoint {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar) :
    (αStar ∈ Set.Ioo (0 : ℝ) 1 → uldpObjectiveDeriv w v ε αStar tStar = 0) ∧
    (αStar = 0 → uldpObjectiveDeriv w v ε 0 tStar ≤ 0) ∧
    (αStar = 1 → 0 ≤ uldpObjectiveDeriv w v ε 1 tStar) :=
  uldpObjectiveDeriv_foc_of_isMaxOn hv hwv hε hs.2.1 hs.2.2.1 hs.1 hs.2.2.2.1

/-! ### Section 4: Closed-Form Saddle Points (Cases (a) and (b)) and LDP Tightness -/

private lemma uldpObjective_pointMass_zero_eq {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) :
    uldpObjective w v ε α (simplexPointMass v ⟨0, by omega⟩) =
      ((v - 1 : ℝ) * (α * (Real.exp ε - 1) + v) * (Real.exp ε - 1 + v)) /
          (v * (Real.exp ε - 1) ^ 2) +
        ((w - v - 1 : ℝ) * (1 - α) * (Real.exp ε - 1 + v)) / ((w - v : ℝ) * (Real.exp ε - 1)) +
        ((w : ℝ) * (1 - α) * (α * (Real.exp ε - 1) + v)) /
          (v * (w - v : ℝ) * (Real.exp ε - 1)) := by
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have h1_pos : 0 < α * (Real.exp ε - 1) + v := by
    have : 0 ≤ α * (Real.exp ε - 1) := mul_nonneg hα hexp_sub.le; linarith
  have h2_pos : 0 < Real.exp ε - 1 + v := by linarith
  have hd1 : uldpDenom1 v ε α (simplexPointMass v ⟨0, by omega⟩) =
      ((v : ℝ) - 1) / ((α * (Real.exp ε - 1) + v) * (Real.exp ε - 1 + v)) := by
    rw [uldpDenom1_def, sum_simplexPointMass_mul ⟨0, by omega⟩]
    simp only [Nat.cast_zero, zero_add, one_mul, mul_one]; congr 2; ring
  have hd2 : uldpDenom2 v ε (simplexPointMass v ⟨0, by omega⟩) = 1 / (Real.exp ε - 1 + v) := by
    rw [uldpDenom2_def, sum_simplexPointMass_mul ⟨0, by omega⟩]
    simp only [Nat.cast_zero, zero_add, one_mul]; congr 1; ring
  have hd3 : uldpDenom3 v ε α (simplexPointMass v ⟨0, by omega⟩) =
      1 / (α * (Real.exp ε - 1) + v) := by
    rw [uldpDenom3_def, sum_simplexPointMass_mul ⟨0, by omega⟩]
    simp only [Nat.cast_zero, zero_add, mul_one]
  have hM1 : uldpM1 v ε α (simplexPointMass v ⟨0, by omega⟩) =
      ((v - 1 : ℝ) * (α * (Real.exp ε - 1) + v) * (Real.exp ε - 1 + v)) /
        (v * (Real.exp ε - 1) ^ 2) := by
    rw [uldpM1_def]; split_ifs with hv1
    · subst hv1; norm_num
    · have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
        linarith
      rw [hd1]; field_simp [hv_pos.ne', hexp_sub.ne', hv1_ne, h1_pos.ne', h2_pos.ne']
  have hM2 : uldpM2 w v ε α (simplexPointMass v ⟨0, by omega⟩) =
      ((w - v - 1 : ℝ) * (1 - α) * (Real.exp ε - 1 + v)) / ((w - v : ℝ) * (Real.exp ε - 1)) := by
    rw [uldpM2_def, hd2]; field_simp [hwv_pos.ne', hexp_sub.ne', h2_pos.ne']
  have hM3 : uldpM3 w v ε α (simplexPointMass v ⟨0, by omega⟩) =
      ((w : ℝ) * (1 - α) * (α * (Real.exp ε - 1) + v)) /
        (v * (w - v : ℝ) * (Real.exp ε - 1)) := by
    rw [uldpM3_def, hd3]; field_simp [hv_pos.ne', hwv_pos.ne', hexp_sub.ne', h1_pos.ne']
  rw [uldpObjective_def, hM1, hM2, hM3]

private lemma uldpObjective_pointMass_zero_opt_alpha {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w)
    {ε : ℝ} (hε : 0 < ε) :
    let αStar := max 0 ((v : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - v)) /
      ((w : ℝ) * (Real.exp ε - 1)))
    αStar ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1,
      uldpObjective w v ε α (simplexPointMass v ⟨0, by omega⟩) ≤
        uldpObjective w v ε αStar (simplexPointMass v ⟨0, by omega⟩) := by
  intro αStar
  set E : ℝ := Real.exp ε - 1
  set r : ℝ := (v : ℝ) * (E - ((w : ℝ) - v)) / ((w : ℝ) * E)
  have hexp_sub : 0 < E := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hr_le_one : r ≤ 1 := (div_le_one (by positivity)).mpr <| by
    have : (v : ℝ) * (E - ((w : ℝ) - v)) ≤ v * E := by nlinarith
    have : (v : ℝ) * E ≤ w * E := by nlinarith
    linarith
  have hαStar_mem : αStar ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one hr_le_one⟩
  refine ⟨hαStar_mem, fun α hα ↦ ?_⟩
  let φ : ℝ → ℝ := fun a ↦
    ((v - 1 : ℝ) * (a * E + v) * (E + v)) / (v * E ^ 2) +
      ((w - v - 1 : ℝ) * (1 - a) * (E + v)) / ((w - v : ℝ) * E) +
      ((w : ℝ) * (1 - a) * (a * E + v)) / (v * (w - v : ℝ) * E)
  have hquad_diff : ∀ a b : ℝ,
      φ a - φ b = ((w : ℝ) / (v * ((w : ℝ) - v))) * ((b - r) ^ 2 - (a - r) ^ 2) := fun a b ↦ by
    dsimp only [φ, r]; field_simp [hv_pos.ne', hw_pos.ne', hwv_pos.ne', hexp_sub.ne']; ring
  rw [uldpObjective_pointMass_zero_eq hv hwv hε hα.1,
    uldpObjective_pointMass_zero_eq hv hwv hε hαStar_mem.1, ← sub_nonneg, hquad_diff αStar α]
  refine mul_nonneg (by positivity) ?_
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · rw [show αStar = r from max_eq_right hr_nn, sub_self, zero_pow two_ne_zero, sub_zero]
    positivity
  · rw [show αStar = 0 from max_eq_left hr_neg.le, zero_sub,
      show (α - r) ^ 2 - (-r) ^ 2 = α * (α - 2 * r) by ring]
    exact mul_nonneg hα.1 (by linarith [hα.1])

private lemma sq_sum_le_sum_mul_div_three {m₁ m₂ m₃ c₁ c₂ c₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 < m₃) (hzero : m₂ = 0 → c₂ = 0) :
    (c₁ + c₂ + c₃) ^ 2 ≤
      (m₁ + m₂ + m₃) * (c₁ ^ 2 / m₁ + (if m₂ = 0 then 0 else c₂ ^ 2 / m₂) + c₃ ^ 2 / m₃) := by
  rw [← sub_nonneg]
  rcases hm₂.eq_or_lt with rfl | hm₂_pos
  · simp only [hzero rfl, add_zero, ite_true]
    rw [show (m₁ + m₃) * (c₁ ^ 2 / m₁ + c₃ ^ 2 / m₃) - (c₁ + c₃) ^ 2 =
      (c₁ * m₃ - c₃ * m₁) ^ 2 / (m₁ * m₃) from by field_simp [hm₁.ne', hm₃.ne']; ring]
    positivity
  · simp only [hm₂_pos.ne', ite_false]
    rw [show (m₁ + m₂ + m₃) * (c₁ ^ 2 / m₁ + c₂ ^ 2 / m₂ + c₃ ^ 2 / m₃) - (c₁ + c₂ + c₃) ^ 2 =
      (m₃ * (c₁ * m₂ - c₂ * m₁) ^ 2 + m₁ * (c₂ * m₃ - c₃ * m₂) ^ 2 +
        m₂ * (c₁ * m₃ - c₃ * m₁) ^ 2) / (m₁ * m₂ * m₃) from by
      field_simp [hm₁.ne', hm₂_pos.ne', hm₃.ne']; ring]
    positivity

private lemma caseA_ii_g_le {w v : ℕ} (hv : 2 ≤ v) (hwv : v < w) {E αStar : ℝ}
    (hE : 0 < E) (hE_ge : 0 ≤ E - ((w : ℝ) - v))
    (hα : αStar = (v : ℝ) * (E - ((w : ℝ) - v)) / (w * E))
    (h1α : 1 - αStar = ((w : ℝ) - v) * (E + v) / (w * E))
    (hquad : 0 ≤ (E + v) ^ 2 - 2 * ((w : ℝ) - 1) * (E + v) + w * ((w : ℝ) - 1) / 2)
    (i : Fin v) :
    let ζ : ℝ := E + v
    let g : Fin v → ℝ := fun j ↦
      ((j.1 + 1 : ℝ) * v * (v - (j.1 + 1 : ℝ)) * E ^ 2) /
          ((αStar * (j.1 + 1 : ℝ) * E + v) * ((j.1 + 1 : ℝ) * E + v)) +
        ((j.1 + 1 : ℝ) * ((w : ℝ) - v) * ((w : ℝ) - v - 1) * E) /
          ((1 - αStar) * ((j.1 + 1 : ℝ) * E + v)) +
        ((v : ℝ) * (j.1 + 1 : ℝ) * ((w : ℝ) - v) * E) /
          (w * (1 - αStar) * (αStar * (j.1 + 1 : ℝ) * E + v))
    g i ≤ w * ((w : ℝ) - 1) * E ^ 2 / ζ ^ 2 := by
  intro ζ g
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hζ_pos : 0 < ζ := by dsimp [ζ]; positivity
  by_cases hi0 : i.1 = 0
  · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩)]
    dsimp only [g]; simp only [Nat.cast_zero, zero_add, one_mul]
    rw [h1α, hα]; dsimp only [ζ]
    field_simp [hv_pos.ne', hw_pos.ne', hwv_pos.ne', hE.ne']; ring_nf; exact le_rfl
  · have hk2 : (2 : ℝ) ≤ i.1 + 1 := by exact_mod_cast (by omega : 2 ≤ i.1 + 1)
    have hα_den : αStar * (i.1 + 1 : ℝ) * E + v =
        ((v : ℝ) / w) * ((i.1 + 1 : ℝ) * (E - ((w : ℝ) - v)) + w) := by
      rw [hα]; field_simp [hw_pos.ne', hE.ne']
    have hden_a_pos : 0 < (i.1 + 1 : ℝ) * (E - ((w : ℝ) - v)) + w := by
      have : 0 ≤ (i.1 + 1 : ℝ) * (E - ((w : ℝ) - v)) := mul_nonneg (by positivity) hE_ge
      linarith only [hw_pos, this]
    have hden_b_pos : 0 < (i.1 + 1 : ℝ) * E + v := by positivity
    have hdiff : (w : ℝ) * ((w : ℝ) - 1) * E ^ 2 / ζ ^ 2 - g i =
        ((v : ℝ) * (i.1 + 1 : ℝ) * ((i.1 + 1 : ℝ) - 1) * w * E ^ 2) /
          (ζ ^ 2 * ((i.1 + 1 : ℝ) * E + v) * ((i.1 + 1 : ℝ) * (E - ((w : ℝ) - v)) + w)) *
          (ζ ^ 2 - 2 * ((w : ℝ) - 1) * ζ +
            w * ((w : ℝ) - 1) * (((i.1 + 1 : ℝ) - 1) / (i.1 + 1 : ℝ))) := by
      dsimp only [g]; rw [hα_den, h1α]; dsimp only [ζ]
      field_simp [hv_pos.ne', hw_pos.ne', hwv_pos.ne', hE.ne', hden_a_pos.ne', hden_b_pos.ne']
      ring
    have hfrac_ge : (1 : ℝ) / 2 ≤ ((i.1 + 1 : ℝ) - 1) / (i.1 + 1 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hk2]
    have hquad_k : 0 ≤ ζ ^ 2 - 2 * ((w : ℝ) - 1) * ζ +
        w * ((w : ℝ) - 1) * (((i.1 + 1 : ℝ) - 1) / (i.1 + 1 : ℝ)) := by
      have hw1_ge : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
      have := mul_le_mul_of_nonneg_left hfrac_ge (by nlinarith only [hw_pos, hw1_ge] :
        0 ≤ (w : ℝ) * ((w : ℝ) - 1))
      dsimp only [ζ] at hquad ⊢; linarith only [hquad, this]
    have hpref_nn : 0 ≤ ((v : ℝ) * (i.1 + 1 : ℝ) * ((i.1 + 1 : ℝ) - 1) * w * E ^ 2) /
        (ζ ^ 2 * ((i.1 + 1 : ℝ) * E + v) * ((i.1 + 1 : ℝ) * (E - ((w : ℝ) - v)) + w)) := by
      have : 0 ≤ (i.1 + 1 : ℝ) - 1 := by linarith only [hk2]
      positivity
    exact sub_nonneg.mp (hdiff ▸ mul_nonneg hpref_nn hquad_k)

private lemma uldpObjective_caseA_ii_inf_t {w v : ℕ} (hv : 2 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε)
    (hε_le : Real.log ((w : ℝ) - v + Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ≤ ε) :
    let αStar := max 0 ((v : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - v)) / ((w : ℝ) * (Real.exp ε - 1)))
    ∀ t ∈ probSimplex v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩ →
      uldpObjective w v ε αStar (simplexPointMass v ⟨0, by omega⟩) ≤
        uldpObjective w v ε αStar t := by
  intro αStar t ht ht_ne
  set E : ℝ := Real.exp ε - 1
  have hE_def : Real.exp ε - 1 = E := rfl
  have hE_add : Real.exp ε = E + 1 := by simp [E]
  have hw3 : 3 ≤ w := by omega
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hwv1_nn : 0 ≤ (w : ℝ) - v - 1 := by
    have : (v : ℝ) + 1 ≤ w := by exact_mod_cast (by omega : v + 1 ≤ w)
    linarith
  have hE_pos : 0 < E := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hrad_ge_one : 1 ≤ ((w : ℝ) - 1) * ((w : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ w := by exact_mod_cast hw3
    nlinarith only [this]
  have hsqrt_ge_one : 1 ≤ Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2) :=
    Real.one_le_sqrt.mpr hrad_ge_one
  have hexp_ge : (w : ℝ) - v + Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2) ≤ Real.exp ε := by
    have hlog_pos : 0 < (w : ℝ) - v + Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2) := by
      linarith only [hwv_pos, hsqrt_ge_one]
    have := Real.exp_le_exp.mpr hε_le; rwa [Real.exp_log hlog_pos] at this
  have hE_ge_wv : 0 ≤ E - ((w : ℝ) - v) := by linarith only [hexp_ge, hsqrt_ge_one, hE_add]
  have hαStar_eq : αStar = (v : ℝ) * (E - ((w : ℝ) - v)) / (w * E) := max_eq_right (by positivity)
  have hαStar_nn : 0 ≤ αStar := le_max_left _ _
  have h1α : 1 - αStar = ((w : ℝ) - v) * (E + v) / (w * E) := by
    rw [hαStar_eq]; field_simp [hw_pos.ne', hE_pos.ne']; ring
  have h1α_pos : 0 < 1 - αStar := by rw [h1α]; positivity
  have hquad_ζ : 0 ≤ (E + v) ^ 2 - 2 * ((w : ℝ) - 1) * (E + v) + w * ((w : ℝ) - 1) / 2 := by
    have hsqrt_le : Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2) ≤ (E + v) - ((w : ℝ) - 1) := by
      linarith only [hexp_ge, hE_add]
    have hsq_eq : ((w : ℝ) - 1) * ((w : ℝ) - 2) / 2 =
        (Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ^ 2 :=
      (Real.sq_sqrt (by linarith only [hrad_ge_one])).symm
    have hsq : ((w : ℝ) - 1) * ((w : ℝ) - 2) / 2 ≤ ((E + v) - ((w : ℝ) - 1)) ^ 2 := by
      rw [hsq_eq]; exact sq_le_sq'
        (by linarith only [hsqrt_le, Real.sqrt_nonneg (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)])
        hsqrt_le
    linarith only [hsq]
  have hstar_val : uldpObjective w v ε αStar (simplexPointMass v ⟨0, by omega⟩) =
      ((w : ℝ) - 1) * (E + v) ^ 2 / (w * E ^ 2) := by
    rw [uldpObjective_pointMass_zero_eq (by omega) hwv hε hαStar_nn, hE_def, hαStar_eq]
    field_simp [hv_pos.ne', hw_pos.ne', hwv_pos.ne', hE_pos.ne']; ring
  let g : Fin v → ℝ := fun i ↦
    ((i.1 + 1 : ℝ) * v * (v - (i.1 + 1 : ℝ)) * E ^ 2) /
        ((αStar * (i.1 + 1 : ℝ) * E + v) * ((i.1 + 1 : ℝ) * E + v)) +
      ((i.1 + 1 : ℝ) * ((w : ℝ) - v) * ((w : ℝ) - v - 1) * E) /
        ((1 - αStar) * ((i.1 + 1 : ℝ) * E + v)) +
      ((v : ℝ) * (i.1 + 1 : ℝ) * ((w : ℝ) - v) * E) /
        (w * (1 - αStar) * (αStar * (i.1 + 1 : ℝ) * E + v))
  have hg_le := caseA_ii_g_le hv hwv hE_pos hE_ge_wv hαStar_eq h1α hquad_ζ
  have hd1_pos := (uldpDenom1_pos_iff hv ht hε hαStar_nn).mpr ht_ne
  have hd2_pos := uldpDenom2_pos ht hε
  have hd3_pos := uldpDenom3_pos ht hε hαStar_nn
  set M1 : ℝ := uldpM1 v ε αStar t
  set M2 : ℝ := uldpM2 w v ε αStar t
  set M3 : ℝ := uldpM3 w v ε αStar t
  have hM1_pos : 0 < M1 := by
    dsimp only [M1]; simp only [uldpM1_def, show v ≠ 1 by omega, ite_false]
    have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
    positivity
  have hM2_nn : 0 ≤ M2 := by dsimp only [M2]; rw [uldpM2_def]; positivity
  have hM3_pos : 0 < M3 := by dsimp only [M3]; rw [uldpM3_def]; positivity
  have hM2_zero : M2 = 0 → (w : ℝ) - v - 1 = 0 := fun h0 ↦ by
    dsimp only [M2] at h0; rw [uldpM2_def, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · exact (mul_eq_zero.mp hnum).resolve_right h1α_pos.ne'
    · exact absurd hden (by positivity : (w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε t ≠ 0)
  have hcs := sq_sum_le_sum_mul_div_three (c₁ := (v : ℝ) - 1) (c₃ := 1)
    hM1_pos hM2_nn hM3_pos hM2_zero
  have hsum_c : (v : ℝ) - 1 + ((w : ℝ) - v - 1) + 1 = (w : ℝ) - 1 := by ring
  have hsum_m : M1 + M2 + M3 = uldpObjective w v ε αStar t :=
    (uldpObjective_def w v ε αStar t).symm
  have hdiv_sum : ((v : ℝ) - 1) ^ 2 / M1 +
      (if M2 = 0 then 0 else ((w : ℝ) - v - 1) ^ 2 / M2) + (1 : ℝ) ^ 2 / M3 =
      ∑ i : Fin v, t i * g i := by
    have hb0 : ((v : ℝ) - 1) ^ 2 / M1 = (v : ℝ) * E ^ 2 * uldpDenom1 v ε αStar t := by
      dsimp only [M1]; simp only [uldpM1_def, show v ≠ 1 by omega, ite_false, hE_def]
      have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
        linarith only [this]
      field_simp [hv_pos.ne', hE_pos.ne', hv1_ne, hd1_pos.ne']
    have hb1 : (if M2 = 0 then 0 else ((w : ℝ) - v - 1) ^ 2 / M2) =
        ((w : ℝ) - v) * ((w : ℝ) - v - 1) * E / (1 - αStar) * uldpDenom2 v ε t := by
      split_ifs with h0
      · simp [hM2_zero h0]
      · dsimp only [M2]; rw [uldpM2_def, hE_def]
        have hwv1_ne : (w : ℝ) - v - 1 ≠ 0 := fun hb ↦
          h0 (by dsimp only [M2]; rw [uldpM2_def, hb, zero_mul, zero_div])
        field_simp [hwv_pos.ne', hwv1_ne, hE_pos.ne', h1α_pos.ne', hd2_pos.ne']
    have hb2 : (1 : ℝ) ^ 2 / M3 =
        (v : ℝ) * ((w : ℝ) - v) * E / (w * (1 - αStar)) * uldpDenom3 v ε αStar t := by
      dsimp only [M3]; rw [uldpM3_def, hE_def]
      field_simp [hv_pos.ne', hw_pos.ne', hwv_pos.ne', hE_pos.ne', h1α_pos.ne', hd3_pos.ne']
    rw [hb0, hb1, hb2, uldpDenom1_def, uldpDenom2_def, uldpDenom3_def,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    have hden1 : 0 < αStar * (i.1 + 1 : ℝ) * E + v := by
      have : 0 ≤ αStar * (i.1 + 1 : ℝ) * E :=
        mul_nonneg (mul_nonneg hαStar_nn (by positivity)) hE_pos.le
      linarith only [hv_pos, this]
    have hden2 : 0 < (i.1 + 1 : ℝ) * E + v := by positivity
    rw [hE_def, show (i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ) = (i.1 + 1 : ℝ) * E + v by
      rw [hE_add]; ring]
    field_simp [hw_pos.ne', h1α_pos.ne', hden1.ne', hden2.ne']
  rw [hsum_c, hsum_m, hdiv_sum] at hcs
  have hsum_g : ∑ i : Fin v, t i * g i ≤ w * ((w : ℝ) - 1) * E ^ 2 / (E + v) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg_le i) (ht.nonneg i)).trans_eq
      (by rw [← Finset.sum_mul, ht.sum_eq_one, one_mul])
  have hobj_nn : 0 ≤ uldpObjective w v ε αStar t := by
    rw [← hsum_m]; linarith only [hM1_pos, hM2_nn, hM3_pos]
  have hg0_pos : 0 < (w : ℝ) * ((w : ℝ) - 1) * E ^ 2 / (E + v) ^ 2 := by
    have : (1 : ℝ) < w := by exact_mod_cast (by omega : 1 < w)
    positivity
  have hdiv := (div_le_iff₀ hg0_pos).mpr (hcs.trans (mul_le_mul_of_nonneg_left hsum_g hobj_nn))
  rwa [← show ((w : ℝ) - 1) ^ 2 / (w * ((w : ℝ) - 1) * E ^ 2 / (E + v) ^ 2) =
      uldpObjective w v ε αStar (simplexPointMass v ⟨0, by omega⟩) from by
    rw [hstar_val]; field_simp [hw_pos.ne', hE_pos.ne']]

private lemma uldpObjective_caseA_iii_inf_t {w : ℕ} (hw : 2 < w) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)))) :
    let αStar := max 0 ((2 : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - 2)) / ((w : ℝ) * (Real.exp ε - 1)))
    αStar = 0 ∧
      ∀ t ∈ probSimplex 2, t ≠ simplexPointMass 2 ⟨1, by omega⟩ →
        uldpObjective w 2 ε αStar (simplexPointMass 2 ⟨0, by omega⟩) ≤
          uldpObjective w 2 ε αStar t := by
  intro αStar
  have hw3 : 3 ≤ w := by omega
  have hw2_pos : (0 : ℝ) < (w : ℝ) - 2 := by
    have : (2 : ℝ) < w := by exact_mod_cast hw
    linarith
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by linarith
  have hw3_nn : 0 ≤ (w : ℝ) - 3 := by
    have : (3 : ℝ) ≤ w := by exact_mod_cast hw3
    linarith
  have hrad_nn : 0 ≤ 2 * ((w : ℝ) - 2) / ((w : ℝ) - 1) := by positivity
  have hexp_le : Real.exp ε ≤ 1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)) := by
    have := Real.exp_le_exp.mpr hε_le; rwa [Real.exp_log (by positivity)] at this
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hsq_exp : (Real.exp ε - 1) ^ 2 ≤ 2 * ((w : ℝ) - 2) / ((w : ℝ) - 1) := by
    have h0 : 0 ≤ Real.exp ε - 1 := by linarith
    have h1 : Real.exp ε - 1 ≤ Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)) := by linarith
    calc (Real.exp ε - 1) ^ 2 ≤ (Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1))) ^ 2 := by gcongr
      _ = 2 * ((w : ℝ) - 2) / ((w : ℝ) - 1) := Real.sq_sqrt hrad_nn
  have hquad_nn : 0 ≤ 2 * ((w : ℝ) - 2) - ((w : ℝ) - 1) * (Real.exp ε - 1) ^ 2 := by
    linarith [(le_div_iff₀ hw1_pos).mp hsq_exp]
  have hsqrt_le : Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)) ≤ (w : ℝ) - 2 := by
    refine Real.sqrt_le_iff.mpr ⟨hw2_pos.le, (div_le_iff₀ hw1_pos).mpr ?_⟩
    have : (w : ℝ) * ((w : ℝ) - 2) * ((w : ℝ) - 3) ≥ 0 := by positivity
    nlinarith
  have hαStar_eq : αStar = 0 := max_eq_left <| div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by positivity)
  refine ⟨hαStar_eq, fun t ht ht_ne ↦ ?_⟩
  rw [hαStar_eq]
  set x : ℝ := t 0
  have ht1 : t 1 = 1 - x := by have hsum := ht.sum_eq_one; rw [Fin.sum_univ_two] at hsum; linarith
  have hx_nn : 0 ≤ x := ht.nonneg 0
  have hx_le : x ≤ 1 := le_one_of_mem_probSimplex ht 0
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nn fun h ↦
    ht_ne (eq_simplexPointMass_of_apply_eq_one ht (by
      show t ⟨1, by omega⟩ = 1; rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]; linarith))
  have hE1_pos : 0 < Real.exp ε - 1 := by linarith
  have hE_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hEp : Real.exp ε + 1 ≠ 0 := by positivity
  have hEx_pos : 0 < Real.exp ε + 1 - x := by linarith
  have h2x_pos : 0 < 2 - x := by linarith
  have hobj_x : ∀ y : ℝ, ∀ s : Fin 2 → ℝ, s 0 = y → s 1 = 1 - y → 0 < y → y ≤ 1 →
      uldpObjective w 2 ε 0 s =
        (Real.exp ε + 1) / ((Real.exp ε - 1) ^ 2 * y) +
          ((w - 3 : ℝ) * Real.exp ε * (Real.exp ε + 1)) /
            ((w - 2 : ℝ) * (Real.exp ε - 1) * (Real.exp ε + 1 - y)) +
          (w : ℝ) / ((w - 2 : ℝ) * (Real.exp ε - 1) * (2 - y)) :=
    fun y s hs0 hs1 hy_pos hy_le ↦ by
      have hEy : Real.exp ε + 1 - y ≠ 0 := by linarith
      have h2y : 2 - y ≠ 0 := by linarith
      have hd1 : uldpDenom1 2 ε 0 s = y / (2 * (Real.exp ε + 1)) := by
        rw [uldpDenom1_def, Fin.sum_univ_two, hs0, hs1]; norm_num
        rw [show Real.exp ε + 2 - 1 = Real.exp ε + 1 by ring]; field_simp [hEp]
      have hd2 : uldpDenom2 2 ε s = (Real.exp ε + 1 - y) / (Real.exp ε * (Real.exp ε + 1)) := by
        rw [uldpDenom2_def, Fin.sum_univ_two, hs0, hs1]; norm_num
        rw [show Real.exp ε + 2 - 1 = Real.exp ε + 1 by ring]; field_simp [hEp, hE_pos.ne']; ring
      have hd3 : uldpDenom3 2 ε 0 s = (2 - y) / 2 := by
        rw [uldpDenom3_def, Fin.sum_univ_two, hs0, hs1]; norm_num; ring
      have hM1 : uldpM1 2 ε 0 s = (Real.exp ε + 1) / ((Real.exp ε - 1) ^ 2 * y) := by
        simp only [uldpM1_def, show (2 : ℕ) ≠ 1 by omega, ite_false, hd1]
        norm_num; field_simp [hE1_pos.ne', hy_pos.ne', hEp]
      have hM2 : uldpM2 w 2 ε 0 s = ((w - 3 : ℝ) * Real.exp ε * (Real.exp ε + 1)) /
          ((w - 2 : ℝ) * (Real.exp ε - 1) * (Real.exp ε + 1 - y)) := by
        rw [uldpM2_def, hd2]; field_simp [hw2_pos.ne', hE1_pos.ne', hEp, hE_pos.ne', hEy]; ring
      have hM3 : uldpM3 w 2 ε 0 s = (w : ℝ) / ((w - 2 : ℝ) * (Real.exp ε - 1) * (2 - y)) := by
        rw [uldpM3_def, hd3]; field_simp [hw2_pos.ne', hE1_pos.ne', h2y]; push_cast; ring
      rw [uldpObjective_def, hM1, hM2, hM3]
  have ht_eq := hobj_x x t rfl ht1 hx_pos hx_le
  have htstar_eq :=
    hobj_x 1 (simplexPointMass 2 ⟨0, by omega⟩) (by simp) (by simp) zero_lt_one le_rfl
  have hdiff : uldpObjective w 2 ε 0 t -
      uldpObjective w 2 ε 0 (simplexPointMass 2 ⟨0, by omega⟩) =
      ((2 * ((w : ℝ) - 2) - ((w : ℝ) - 1) * (Real.exp ε - 1) ^ 2) /
          (((w : ℝ) - 2) * Real.exp ε * (Real.exp ε - 1) ^ 2)) * (1 - x) +
        (Real.exp ε + 1) / ((Real.exp ε - 1) ^ 2 * x) * (1 - x) ^ 2 +
        ((w : ℝ) - 3) * (Real.exp ε + 1) /
          (((w : ℝ) - 2) * (Real.exp ε - 1) * Real.exp ε * (Real.exp ε + 1 - x)) * (1 - x) ^ 2 +
        (w : ℝ) / (((w : ℝ) - 2) * (Real.exp ε - 1) * (2 - x)) * (1 - x) ^ 2 := by
    rw [ht_eq, htstar_eq]
    field_simp [hw2_pos.ne', hE1_pos.ne', hE_pos.ne', hx_pos.ne', hEx_pos.ne', h2x_pos.ne']; ring
  rw [← sub_nonneg, hdiff]
  have h1x : 0 ≤ 1 - x := by linarith
  have hp1 : 0 ≤ ((2 * ((w : ℝ) - 2) - ((w : ℝ) - 1) * (Real.exp ε - 1) ^ 2) /
      (((w : ℝ) - 2) * Real.exp ε * (Real.exp ε - 1) ^ 2)) * (1 - x) := by
    have : 0 ≤ 2 * ((w : ℝ) - 2) - ((w : ℝ) - 1) * (Real.exp ε - 1) ^ 2 := hquad_nn
    positivity
  positivity

/-- Closed-form saddle point for Case (a) ($v = 1$, high privacy $\epsilon \ge \ln(w - v +
\sqrt{(w - 1)(w - 2)/2})$ for $v \ge 2$, or $v = 2$ with $\epsilon \le \ln(1 +
\sqrt{2(w - 2)/(w - 1)})$): $(\alpha^*, t^*) = ([v(e^\epsilon - 1 - (w - v)) /
(w(e^\epsilon - 1))]_+, \delta^{(1; v)})$ is a saddle point of `uldpObjective`. -/
theorem closedForm_saddlePoint_caseA {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε)
    (hcase : v = 1 ∨
      (2 ≤ v ∧ Real.log ((w : ℝ) - (v : ℝ) +
        Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ≤ ε) ∨
      (v = 2 ∧ ε ≤ Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1))))) :
    IsUldpSaddlePoint w v ε
      (max 0 ((v : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - (v : ℝ))) / ((w : ℝ) * (Real.exp ε - 1))))
      (simplexPointMass v ⟨0, by omega⟩) := by
  obtain ⟨hα_mem, hα_opt⟩ := uldpObjective_pointMass_zero_opt_alpha hv hwv hε
  refine ⟨hα_mem, simplexPointMass_mem_stdSimplex v ⟨0, by omega⟩,
    fun hv2 ↦ simplexPointMass_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hα_opt, ?_⟩
  rcases hcase with rfl | ⟨hv2, hε_hi⟩ | ⟨rfl, hε_lo⟩
  · exact fun t ht _ ↦
      (eq_simplexPointMass_of_apply_eq_one ht (by simpa using ht.sum_eq_one)) ▸ le_rfl
  · exact fun t ht ht_ne ↦ uldpObjective_caseA_ii_inf_t hv2 hwv hε hε_hi t ht (ht_ne hv2)
  · exact fun t ht ht_ne ↦ (uldpObjective_caseA_iii_inf_t hwv hε hε_lo).2 t ht (ht_ne le_rfl)

/-- Closed-form minimax value in $\mathbb{R}_{\ge 0}^\infty$ for Case (a). -/
theorem closedForm_minimax_caseA {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε : ℝ} (hε : 0 < ε)
    (hcase : v = 1 ∨
      (2 ≤ v ∧ Real.log ((w : ℝ) - (v : ℝ) +
        Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ≤ ε) ∨
      (v = 2 ∧ ε ≤ Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1))))) :
    (⨆ α ∈ Set.Icc (0 : ℝ) 1, ⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (uldpObjective w v ε
        (max 0 ((v : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - (v : ℝ))) /
          ((w : ℝ) * (Real.exp ε - 1))))
        (simplexPointMass v ⟨0, by omega⟩)) ∧
    (⨅ t ∈ probSimplex v, ⨆ α ∈ Set.Icc (0 : ℝ) 1, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (uldpObjective w v ε
        (max 0 ((v : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - (v : ℝ))) /
          ((w : ℝ) * (Real.exp ε - 1))))
        (simplexPointMass v ⟨0, by omega⟩)) :=
  saddlePoint_minimax_uldpObjectiveENNReal hv hwv hε
    (closedForm_saddlePoint_caseA hv hwv hε hcase)

/-- At $\alpha = 1$ and any point mass $t = \delta^{(k; v)}$ with $1 \le k \le v - 1$ ($v \ge 2$),
the ULDP objective $M(1, \delta^{(k; v)})$ coincides with the block-design estimation error
$R^{\mathrm{BD}}(v, k, \epsilon)$. -/
theorem uldpObjective_one_pointMass_eq_bdError {w v k : ℕ} (hv : 2 ≤ v)
    (hk1 : 1 ≤ k) (hkv : k ≤ v - 1) {ε : ℝ} (hε : 0 < ε) :
    uldpObjective w v ε 1 (simplexPointMass v ⟨k - 1, by omega⟩) = bdError v k ε := by
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hvk_pos : (0 : ℝ) < (v : ℝ) - k := by
    have : (k : ℝ) < v := by exact_mod_cast (by omega : k < v)
    linarith
  have hd_pos : 0 < (k : ℝ) * Real.exp ε + v - k := by
    rw [show (k : ℝ) * Real.exp ε + v - k = k * (Real.exp ε - 1) + v by ring]; positivity
  have hM2 : uldpM2 w v ε 1 (simplexPointMass v ⟨k - 1, by omega⟩) = 0 := by
    rw [uldpM2_def, sub_self, mul_zero, zero_div]
  have hM3 : uldpM3 w v ε 1 (simplexPointMass v ⟨k - 1, by omega⟩) = 0 := by
    rw [uldpM3_def, sub_self, mul_zero, zero_div]
  have hk_cast : ((⟨k - 1, by omega⟩ : Fin v).1 : ℝ) + 1 = k := by
    simp only; rw [Nat.cast_sub hk1]; ring
  have hd1 : uldpDenom1 v ε 1 (simplexPointMass v ⟨k - 1, by omega⟩) =
      ((k : ℝ) * (v - k)) / ((k : ℝ) * Real.exp ε + v - k) ^ 2 := by
    rw [uldpDenom1_def, sum_simplexPointMass_mul ⟨k - 1, by omega⟩, hk_cast,
      show 1 * (k : ℝ) * (Real.exp ε - 1) + v = k * Real.exp ε + v - k by ring, sq]
  simp only [uldpObjective_def, hM2, hM3, add_zero, uldpM1_def, show v ≠ 1 by omega, ite_false,
    hd1, bdError_def]
  field_simp [hv_pos.ne', hk_pos.ne', hvk_pos.ne', hexp_sub.ne', hd_pos.ne']

private lemma uldpObjectiveDeriv_one_pointMass_nonneg {w v k : ℕ} (hv : 3 ≤ v) (hwv : v < w)
    (hk2 : 2 ≤ k) (hkv : k ≤ v - 1) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ uldpObjectiveDeriv w v ε 1 (simplexPointMass v ⟨k - 1, by omega⟩) := by
  have hk1 : 1 ≤ k := by omega
  let tk : Fin v → ℝ := simplexPointMass v ⟨k - 1, by omega⟩
  have htk : tk ∈ probSimplex v := simplexPointMass_mem_stdSimplex v ⟨k - 1, by omega⟩
  have htk_ne : ∀ h : 2 ≤ v, tk ≠ simplexPointMass v ⟨v - 1, by omega⟩ := fun _ ↦
    simplexPointMass_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
  rw [uldpObjectiveDeriv_eq_formula (by omega) hwv htk htk_ne hε zero_le_one]
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hwv)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hvk_pos : (0 : ℝ) < (v : ℝ) - k := by
    have : (k : ℝ) < v := by exact_mod_cast (by omega : k < v)
    linarith
  set D : ℝ := (k : ℝ) * Real.exp ε + v - k
  have hD_pos : 0 < D := by
    rw [show D = (k : ℝ) * (Real.exp ε - 1) + v by simp only [D]; ring]; positivity
  have hk_cast : ((⟨k - 1, by omega⟩ : Fin v).1 : ℝ) + 1 = k := by
    simp only; rw [Nat.cast_sub hk1]; ring
  have h1D : 1 * (k : ℝ) * (Real.exp ε - 1) + v = D := by simp only [D]; ring
  have hd1 : uldpDenom1 v ε 1 tk = ((k : ℝ) * (v - k)) / D ^ 2 := by
    rw [uldpDenom1_def, sum_simplexPointMass_mul ⟨k - 1, by omega⟩, hk_cast, h1D, sq]
  have hd1' : uldpDenom1Deriv v ε 1 tk = -((k : ℝ) ^ 2 * (v - k) * (Real.exp ε - 1)) / D ^ 3 := by
    change ∑ i : Fin v, -(tk i * ((i.1 + 1 : ℝ) ^ 2 * (v - (i.1 + 1 : ℝ)) *
        (Real.exp ε - 1)) / ((1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) ^ 2 *
          ((i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ)))) = _
    have hrew : ∀ i : Fin v, -(tk i * ((i.1 + 1 : ℝ) ^ 2 * (v - (i.1 + 1 : ℝ)) *
        (Real.exp ε - 1)) / ((1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) ^ 2 *
          ((i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ)))) =
        -(tk i * (((i.1 + 1 : ℝ) ^ 2 * (v - (i.1 + 1 : ℝ)) * (Real.exp ε - 1)) /
          ((1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) ^ 2 *
            ((i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ))))) := fun i ↦ by ring
    simp_rw [hrew, Finset.sum_neg_distrib, tk, sum_simplexPointMass_mul, hk_cast, h1D]; ring
  have hd2 : uldpDenom2 v ε tk = (k : ℝ) / D := by
    rw [uldpDenom2_def, sum_simplexPointMass_mul ⟨k - 1, by omega⟩, hk_cast]
  have hd3 : uldpDenom3 v ε 1 tk = (k : ℝ) / D := by
    rw [uldpDenom3_def, sum_simplexPointMass_mul ⟨k - 1, by omega⟩, hk_cast, h1D]
  have hF_eq : uldpObjectiveDerivFormula w v ε 1 tk =
      D / (v * (Real.exp ε - 1) * k * (v - k)) *
        (((v : ℝ) - 1) ^ 2 * k - (v + 1) * (v - k)) := by
    change (if v = 1 then 0 else -((v - 1 : ℝ) ^ 2 * uldpDenom1Deriv v ε 1 tk) /
        (v * (Real.exp ε - 1) ^ 2 * (uldpDenom1 v ε 1 tk) ^ 2)) +
      (-(w - v - 1 : ℝ) / ((w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε tk)) +
      ((-(w : ℝ) * uldpDenom3 v ε 1 tk - w * (1 - 1) * uldpDenom3Deriv v ε 1 tk) /
        (v * (w - v : ℝ) * (Real.exp ε - 1) * (uldpDenom3 v ε 1 tk) ^ 2)) = _
    simp only [show v ≠ 1 by omega, ite_false, hd1, hd1', hd2, hd3]
    field_simp [hv_pos.ne', hwv_pos.ne', hexp_sub.ne', hk_pos.ne', hvk_pos.ne', hD_pos.ne']; ring
  rw [hF_eq]
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hv_real : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have hpoly : 0 ≤ ((v : ℝ) - 1) ^ 2 * k - (v + 1) * (v - k) := by
    have : 0 ≤ ((v : ℝ) - 1) ^ 2 + (v + 1) := by positivity
    have hstep : 2 * ((v : ℝ) - 1) ^ 2 - (v + 1) * (v - 2) ≤
        ((v : ℝ) - 1) ^ 2 * k - (v + 1) * (v - k) := by nlinarith
    have hquad : 2 * ((v : ℝ) - 1) ^ 2 - (v + 1) * (v - 2) = ((v : ℝ) - 2) ^ 2 + v := by ring
    have : 0 ≤ ((v : ℝ) - 2) ^ 2 + v := by positivity
    linarith
  exact mul_nonneg (by positivity) hpoly

private lemma concaveOn_Icc_le_one_of_deriv_nonneg {g : ℝ → ℝ} {g' : ℝ}
    (hg : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g) (hd : HasDerivAt g g' 1) (hg' : 0 ≤ g') :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ g 1 := by
  intro α hα
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · exact le_rfl
  · have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    have hneg_tend : Filter.Tendsto (fun θ : ℝ ↦ -(1 - α) * θ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Filter.Tendsto (fun θ : ℝ ↦ -(1 - α) * θ)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-(1 - α) * 0)) :=
          (continuous_const.mul continuous_id).continuousWithinAt
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; nlinarith
    have hslope : Filter.Tendsto (fun θ : ℝ ↦ (g (1 - (1 - α) * θ) - g 1) / ((1 - α) * θ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-g')) := by
      refine (hd.tendsto_slope_zero.comp hneg_tend).neg.congr'
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      simp only [Function.comp_apply, smul_eq_mul]
      rw [show -(1 - α) * θ = -((1 - α) * θ) by ring, inv_neg, sub_eq_add_neg]; ring
    have hev : ∀ᶠ θ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (g α - g 1) / (1 - α) ≤ (g (1 - (1 - α) * θ) - g 1) / ((1 - α) * θ) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hh
      have hconc := hg.2 ⟨zero_le_one, le_rfl⟩ hα (by linarith [hh.2]) hh.1.le
        (by ring : (1 - θ) + θ = 1)
      simp only [smul_eq_mul] at hconc
      rw [show (1 - θ) * 1 + θ * α = 1 - (1 - α) * θ by ring] at hconc
      rw [div_le_div_iff₀ h1α_pos (mul_pos h1α_pos hh.1)]; nlinarith
    have hdiv_le : (g α - g 1) / (1 - α) ≤ 0 :=
      (le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev).trans (neg_nonpos.mpr hg')
    have hmul : g α - g 1 = ((g α - g 1) / (1 - α)) * (1 - α) :=
      (div_mul_cancel₀ _ h1α_pos.ne').symm
    nlinarith

private lemma uldpObjective_caseB_inf_t {w v kStar : ℕ} (hv : 2 ≤ v) {ε : ℝ}
    (hε : 0 < ε) (hkStar : kStar ∈ bdOptimalKSet v ε) (hk1 : 1 ≤ kStar) (hkv : kStar ≤ v - 1) :
    ∀ t ∈ probSimplex v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩ →
      uldpObjective w v ε 1 (simplexPointMass v ⟨kStar - 1, by omega⟩) ≤
        uldpObjective w v ε 1 t := by
  intro t ht ht_ne
  rw [uldpObjective_one_pointMass_eq_bdError hv hk1 hkv hε]
  have hM2 : uldpM2 w v ε 1 t = 0 := by rw [uldpM2_def, sub_self, mul_zero, zero_div]
  have hM3 : uldpM3 w v ε 1 t = 0 := by rw [uldpM3_def, sub_self, mul_zero, zero_div]
  simp only [uldpObjective_def, hM2, hM3, add_zero, uldpM1_def, show v ≠ 1 by omega, ite_false]
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
    linarith
  have hkStar_pos : (0 : ℝ) < kStar := Nat.cast_pos.mpr (by omega)
  have hvkStar_pos : (0 : ℝ) < (v : ℝ) - kStar := by
    have : (kStar : ℝ) < v := by exact_mod_cast (by omega : kStar < v)
    linarith
  have hbdStar_pos : 0 < bdError v kStar ε := by
    rw [bdError_def, show (kStar : ℝ) * Real.exp ε + v - kStar = kStar * (Real.exp ε - 1) + v by
      ring]
    positivity
  set C : ℝ := ((v : ℝ) - 1) ^ 2 / (v * (Real.exp ε - 1) ^ 2)
  have hC_pos : 0 < C := by positivity
  have hd1_pos : 0 < uldpDenom1 v ε 1 t := (uldpDenom1_pos_iff hv ht hε zero_le_one).mpr ht_ne
  have hdenom_le : uldpDenom1 v ε 1 t ≤ C / bdError v kStar ε := by
    have hmul := uldpDenom1_le_mul_one_sub_last (by omega) ht (B := C / bdError v kStar ε)
      fun i hi ↦ by
        have hbd_le := hkStar.2 (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hki_pos : (0 : ℝ) < i.1 + 1 := by positivity
        have hvki_pos : (0 : ℝ) < (v : ℝ) - (i.1 + 1 : ℝ) := by
          have : (i.1 + 1 : ℝ) < v := by exact_mod_cast (by omega : i.1 + 1 < v)
          linarith
        have hd_pos : 0 < (i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ) := by
          rw [show (i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ) =
            (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v by ring]; positivity
        have hterm_eq : (((i.1 + 1 : ℝ) * (v - (i.1 + 1 : ℝ))) /
            ((1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v) *
              ((i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ)))) =
            C / bdError v (i.1 + 1) ε := by
          dsimp only [C]; rw [bdError_def]; push_cast
          rw [show 1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + v =
            (i.1 + 1 : ℝ) * Real.exp ε + v - (i.1 + 1 : ℝ) by ring]
          field_simp [hv_pos.ne', hv1_pos.ne', hexp_sub.ne', hki_pos.ne', hvki_pos.ne', hd_pos.ne']
        rw [hterm_eq]
        exact div_le_div_of_nonneg_left hC_pos.le hbdStar_pos hbd_le
    exact hmul.trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 (ht.nonneg ⟨v - 1, by omega⟩)))
  have hinv := div_le_div_of_nonneg_left hC_pos.le hd1_pos hdenom_le
  have hrhs : C / (C / bdError v kStar ε) = bdError v kStar ε := by
    field_simp [hC_pos.ne', hbdStar_pos.ne']
  rw [← div_div]; linarith [hrhs]

/-- For $v \ge 3$, $v < w$, $\epsilon > 0$, and any $k^* \in K^*(v, \epsilon) \cap [2, v - 1]$,
$(1, \delta^{(k^*; v)})$ is a saddle point of `uldpObjective`. -/
theorem isUldpSaddlePoint_one_of_mem_bdOptimalKSet {w v kStar : ℕ} (hv : 3 ≤ v) (hwv : v < w)
    {ε : ℝ} (hε : 0 < ε) (hkStar : kStar ∈ bdOptimalKSet v ε) (hk2 : 2 ≤ kStar)
    (hkv : kStar ≤ v - 1) :
    IsUldpSaddlePoint w v ε 1 (simplexPointMass v ⟨kStar - 1, by omega⟩) := by
  let tk : Fin v → ℝ := simplexPointMass v ⟨kStar - 1, by omega⟩
  have htk : tk ∈ probSimplex v := simplexPointMass_mem_stdSimplex v ⟨kStar - 1, by omega⟩
  have htk_ne : ∀ h : 2 ≤ v, tk ≠ simplexPointMass v ⟨v - 1, by omega⟩ := fun _ ↦
    simplexPointMass_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
  refine ⟨⟨zero_le_one, le_rfl⟩, htk, htk_ne, ?_, ?_⟩
  · have hconc := uldpObjective_concaveOn_alpha (by omega) hwv hε htk htk_ne
    have hderiv := uldpObjectiveDeriv_one_pointMass_nonneg hv hwv hk2 hkv hε
    rw [uldpObjectiveDeriv_eq_formula (by omega) hwv htk htk_ne hε zero_le_one] at hderiv
    exact concaveOn_Icc_le_one_of_deriv_nonneg hconc
      (hasDerivAt_uldpObjective (by omega) hwv htk htk_ne hε zero_le_one) hderiv
  · intro t ht ht_ne
    exact uldpObjective_caseB_inf_t (by omega) hε hkStar (by omega) hkv t ht (ht_ne (by omega))

/-- Closed-form saddle point for Case (b) ($v \ge 4$, $v < w$, and $0 < \epsilon \le
\ln \sqrt{(v - 1)(v - 2) / 2}$): $K^*(v, \epsilon) \cap [2, v - 1]$ is nonempty, and every
$k^* \in K^*(v, \epsilon) \cap [2, v - 1]$ yields a saddle point $(1, \delta^{(k^*; v)})$ with
objective value $R^{\mathrm{BD}}(v, k^*, \epsilon)$. -/
theorem closedForm_saddlePoint_caseB {w v : ℕ} (hv : 4 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε)
    (hε_le : ε ≤ Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2))) :
    (bdOptimalKSet v ε ∩ (Finset.Icc 2 (v - 1) : Set ℕ)).Nonempty ∧
      ∀ kStar ∈ bdOptimalKSet v ε, ∀ hk2 : 2 ≤ kStar, ∀ hkv : kStar ≤ v - 1,
        IsUldpSaddlePoint w v ε 1 (simplexPointMass v ⟨kStar - 1, by omega⟩) ∧
          uldpObjective w v ε 1 (simplexPointMass v ⟨kStar - 1, by omega⟩) =
            bdError v kStar ε := by
  have hε_thr : ε ≤ bdThreshold v 1 := by rw [bdThreshold_one]; exact hε_le
  obtain ⟨k₀, hk₀, hk₀2, hk₀v⟩ := exists_mem_bdOptimalKSet_ge_two hv hε hε_thr
  refine ⟨⟨k₀, hk₀, Finset.mem_Icc.mpr ⟨hk₀2, hk₀v⟩⟩, fun kStar hkStar hk2 hkv ↦
    ⟨isUldpSaddlePoint_one_of_mem_bdOptimalKSet (by omega) hwv hε hkStar hk2 hkv,
     uldpObjective_one_pointMass_eq_bdError (by omega) (by omega) hkv hε⟩⟩

/-- Closed-form minimax value in $\mathbb{R}_{\ge 0}^\infty$ for Case (b) and equivalence with
the optimal block-design error $R^{\mathrm{BD}}(v, k^*, \epsilon)$. -/
theorem closedForm_minimax_caseB {w v kStar : ℕ} (hv : 3 ≤ v) (hwv : v < w) {ε : ℝ}
    (hε : 0 < ε) (hkStar : kStar ∈ bdOptimalKSet v ε) (hk2 : 2 ≤ kStar)
    (hkv : kStar ≤ v - 1) :
    (⨆ α ∈ Set.Icc (0 : ℝ) 1, ⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (bdError v kStar ε) ∧
    (⨅ t ∈ probSimplex v, ⨆ α ∈ Set.Icc (0 : ℝ) 1, uldpObjectiveENNReal w v ε α t) =
      ENNReal.ofReal (bdError v kStar ε) := by
  have hs := isUldpSaddlePoint_one_of_mem_bdOptimalKSet hv hwv hε hkStar hk2 hkv
  have hmm := saddlePoint_minimax_uldpObjectiveENNReal (by omega) hwv hε hs
  rwa [uldpObjective_one_pointMass_eq_bdError (by omega) (by omega) hkv hε] at hmm

end Papers.arxiv_2509_24173
