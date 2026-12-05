module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_07952.DCProgramming
public import Papers.arxiv_2506_07952.ModularityAndDR

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Continuous Non-DC Domains: $\ell_q$-(Quasi)-Norms and $\sqrt{|x - 1/2|}$ (`arXiv:2506.07952`)

Definition and properties of `lqNormPow` (`‖x‖_q^q` for `q > 0` and `‖x‖_0` for `q = 0`), the
continuous DC class predicate `IsDCOn`, univariate non-DCness of `x ↦ 1 - √|x - 1/2|` on `[0, 1]`,
and `prop_lqnormNotDC` showing that `‖x‖_q^q` (`0 ≤ q < 1`, `n ≥ 1`) is modular but not DC on any
box containing `0` in its interior, from George Orfanides, Tim Hoheisel, and Marwa El Halabi,
*Discrete and Continuous Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **$\ell_q$-(quasi)-norm power**: `Papers.arxiv_2506_07952.lqNormPow`,
  `Papers.arxiv_2506_07952.lqNormPow_def`,
  `Papers.arxiv_2506_07952.lqNormPow_zero`,
  `Papers.arxiv_2506_07952.lqNormPow_of_ne_zero`,
  `Papers.arxiv_2506_07952.lqNormPow_zero_vec`,
  `Papers.arxiv_2506_07952.lqNormPow_nonneg`,
  `Papers.arxiv_2506_07952.lqNormPow_single`,
  `Papers.arxiv_2506_07952.isModularOn_lqNormPow`.
- **Continuous DC predicate & non-DCness**: `Papers.arxiv_2506_07952.IsDCOn`,
  `Papers.arxiv_2506_07952.isDCOn_def`,
  `Papers.arxiv_2506_07952.isDCOn_iff`,
  `Papers.arxiv_2506_07952.not_isDCOn_univariate_sqrt`,
  `Papers.arxiv_2506_07952.prop_lqnormNotDC`,
  `Papers.arxiv_2506_07952.isDCOn_lqNormPow_fin_zero`.

## Source correspondence

- `appendix-classesRelations.tex`:
  all declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section NonDC

/-- The `q`-th power of the `ℓ_q`-(quasi)-norm on `Fin n → ℝ`, with `q = 0` giving the
`ℓ_0` support size `|{i | x i ≠ 0}|`. -/
noncomputable def lqNormPow {n : ℕ} (q : ℝ) (x : Fin n → ℝ) : ℝ := by
  classical
  exact if q = 0 then ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ) else ∑ i, |x i| ^ q

/-- Definitional unfolding of `Papers.arxiv_2506_07952.lqNormPow`. -/
theorem lqNormPow_def {n : ℕ} (q : ℝ) (x : Fin n → ℝ) :
    lqNormPow q x =
      (by classical exact if q = 0 then ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ)
        else ∑ i, |x i| ^ q) := rfl

@[simp]
theorem lqNormPow_zero {n : ℕ} (x : Fin n → ℝ) :
    lqNormPow 0 x = (by classical exact ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ)) := by
  classical simp [lqNormPow_def]

@[simp]
theorem lqNormPow_of_ne_zero {n : ℕ} {q : ℝ} (hq : q ≠ 0) (x : Fin n → ℝ) :
    lqNormPow q x = ∑ i, |x i| ^ q := by
  classical simp [lqNormPow_def, hq]

@[simp]
theorem lqNormPow_zero_vec {n : ℕ} (q : ℝ) : lqNormPow q (0 : Fin n → ℝ) = 0 := by
  by_cases hq : q = 0
  · subst hq; classical simp [lqNormPow_def]
  · simp [hq, Real.zero_rpow hq]

/-- Nonnegativity of `lqNormPow`. -/
theorem lqNormPow_nonneg {n : ℕ} (q : ℝ) (x : Fin n → ℝ) : 0 ≤ lqNormPow q x := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [lqNormPow_of_ne_zero hq]
    exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- Evaluation of `lqNormPow q` on a coordinate vector `Pi.single i a` for `q ≠ 0`. -/
theorem lqNormPow_single {n : ℕ} {q : ℝ} (hq : q ≠ 0) (i : Fin n) (a : ℝ) :
    lqNormPow q (Pi.single i a) = |a| ^ q := by
  rw [lqNormPow_of_ne_zero hq]; classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji, Real.zero_rpow hq]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A function `F : (Fin n → ℝ) → ℝ` is DC on a domain `S` if there exist `g, h ∈ Γ₀(ℝ^n)`
such that `(g - h)(x) = F(x)` for all `x ∈ S`. -/
def IsDCOn {n : ℕ} (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g h : (Fin n → ℝ) → EReal, VariationalAnalysis.InGamma0 g ∧ VariationalAnalysis.InGamma0 h ∧
    ∀ x ∈ S, dcObjective g h x = (F x : EReal)

/-- Definitional unfolding of `Papers.arxiv_2506_07952.IsDCOn`. -/
theorem isDCOn_def {n : ℕ} (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) :
    IsDCOn S F = (∃ g h : (Fin n → ℝ) → EReal, VariationalAnalysis.InGamma0 g ∧
      VariationalAnalysis.InGamma0 h ∧ ∀ x ∈ S, dcObjective g h x = (F x : EReal)) := rfl

@[simp, grind =]
theorem isDCOn_iff {n : ℕ} (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) :
    IsDCOn S F ↔ ∃ g h : (Fin n → ℝ) → EReal, VariationalAnalysis.InGamma0 g ∧
      VariationalAnalysis.InGamma0 h ∧ ∀ x ∈ S, dcObjective g h x = (F x : EReal) := Iff.rfl

private lemma abs_sub_le_mul_of_convexOn_Icc {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Set.Icc (-r) r) φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 r, |φ t - φ 0| ≤ C * t := by
  let C : ℝ := max |(φ r - φ 0) / r| |(φ 0 - φ (-r)) / r|
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨C, hC, fun t ⟨ht0, htr⟩ ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr.le⟩
  have hr_mem : r ∈ Set.Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hnr_mem : -r ∈ Set.Icc (-r) r := ⟨le_rfl, by linarith⟩
  have ht_mem : t ∈ Set.Icc (-r) r := ⟨by linarith, htr⟩
  have hup := hφ.2 h0_mem hr_mem (div_nonneg (sub_nonneg.2 htr) hr.le) (div_nonneg ht0 hr.le)
    (by field_simp [hr.ne']; ring)
  have hpt_up : (1 - t / r) • (0 : ℝ) + (t / r) • r = t := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hr.ne']
  have hup' : φ t ≤ (1 - t / r) * φ 0 + (t / r) * φ r := by
    have h := hφ.2 h0_mem hr_mem (div_nonneg (sub_nonneg.2 htr) hr.le) (div_nonneg ht0 hr.le)
      (by field_simp [hr.ne']; ring)
    have hpt2 : ((r - t) / r) • (0 : ℝ) + (t / r) • r = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hr.ne']
    rw [hpt2] at h
    simpa only [smul_eq_mul, sub_div, div_self hr.ne'] using h
  have hub : φ t - φ 0 ≤ ((φ r - φ 0) / r) * t := by
    linarith [show (t / r) * φ r - (t / r) * φ 0 = ((φ r - φ 0) / r) * t by ring]
  have hrt_pos : 0 < r + t := by linarith
  have hlo' : φ 0 ≤ (t / (r + t)) * φ (-r) + (r / (r + t)) * φ t := by
    have hpt : (t / (r + t)) • (-r) + (r / (r + t)) • t = 0 := by
      simp only [smul_eq_mul]; field_simp [hrt_pos.ne']; ring
    have hc := hφ.2 hnr_mem ht_mem (div_nonneg ht0 hrt_pos.le) (div_nonneg hr.le hrt_pos.le)
      (by field_simp [hrt_pos.ne']; ring)
    rw [hpt] at hc; simpa only [smul_eq_mul] using hc
  have hmul : r * ((φ 0 - φ (-r)) / r * t) ≤ r * (φ t - φ 0) := by
    have hmul' := mul_le_mul_of_nonneg_left hlo' hrt_pos.le
    have hid1 : (r + t) * ((t / (r + t)) * φ (-r) + (r / (r + t)) * φ t) =
        t * φ (-r) + r * φ t := by field_simp [hrt_pos.ne']
    have hid2 : r * ((φ 0 - φ (-r)) / r * t) = (φ 0 - φ (-r)) * t := by field_simp [hr.ne']
    rw [hid1] at hmul'; linarith
  have hlb : ((φ 0 - φ (-r)) / r) * t ≤ φ t - φ 0 := le_of_mul_le_mul_left hmul hr
  have hC1 : (φ r - φ 0) / r ≤ C := (le_abs_self _).trans (le_max_left _ _)
  have hC2 : -C ≤ (φ 0 - φ (-r)) / r := by
    linarith [neg_abs_le ((φ 0 - φ (-r)) / r),
      le_max_right |(φ r - φ 0) / r| |(φ 0 - φ (-r)) / r|]
  exact abs_le.2 ⟨le_trans (by nlinarith) hlb, le_trans hub (by nlinarith)⟩

private lemma dcObjective_eq_coe_iff_fin {E : Type*} {g h : E → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hh_bot : ∀ z, h z ≠ ⊥) {x : E} {r : ℝ}
    (hEq : dcObjective g h x = (r : EReal)) :
    g x ≠ ⊤ ∧ h x ≠ ⊤ ∧ (g x).toReal - (h x).toReal = r := by
  have hg_top : g x ≠ ⊤ := fun hgt ↦ by
    rw [dcObjective_eq_top_of_eq_top hgt] at hEq; exact EReal.coe_ne_top r hEq.symm
  have hh_top : h x ≠ ⊤ := fun hht ↦ by
    rw [dcObjective_of_ne_top hg_top, hht, ← EReal.coe_toReal hg_top (hg_bot x)] at hEq
    simp at hEq
  refine ⟨hg_top, hh_top, ?_⟩
  rw [dcObjective_eq_coe_toReal (hg_bot x) hg_top (hh_bot x) hh_top, EReal.coe_eq_coe_iff] at hEq
  exact hEq

private lemma abs_sub_le_mul_of_isDCOn_line {n : ℕ} {S : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (hDC : IsDCOn S F) {x₀ v : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hseg : ∀ t ∈ Set.Icc (-r) r, x₀ + t • v ∈ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 r, |F (x₀ + t • v) - F x₀| ≤ C * t := by
  obtain ⟨g, h, hg, hh, hEq⟩ := hDC
  have hfin (t : ℝ) (ht : t ∈ Set.Icc (-r) r) :=
    dcObjective_eq_coe_iff_fin hg.ne_bot hh.ne_bot (hEq _ (hseg t ht))
  have hmk {f : (Fin n → ℝ) → EReal} (hf : VariationalAnalysis.InGamma0 f)
      (htop : ∀ t ∈ Set.Icc (-r) r, f (x₀ + t • v) ≠ ⊤) :
      ConvexOn ℝ (Set.Icc (-r) r) (fun t ↦ (f (x₀ + t • v)).toReal) := by
    refine ⟨convex_Icc (-r) r, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hline : x₀ + (a * t₁ + b * t₂) • v = a • (x₀ + t₁ • v) + b • (x₀ + t₂ • v) := by
      calc x₀ + (a * t₁ + b * t₂) • v = (a + b) • x₀ + (a * t₁ + b * t₂) • v := by
            rw [hab, one_smul]
        _ = a • (x₀ + t₁ • v) + b • (x₀ + t₂ • v) := by module
    have hle := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph
      (htop t₁ ht₁) (htop t₂ ht₂) ha hb hab
    simp only [smul_eq_mul] at hle ⊢; rw [← hline] at hle
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hle (hf.ne_bot _) (EReal.coe_ne_top _)
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_sub_le_mul_of_convexOn_Icc hr (hmk hg fun t ht ↦ (hfin t ht).1)
  obtain ⟨C₂, hC₂, hbd₂⟩ := abs_sub_le_mul_of_convexOn_Icc hr (hmk hh fun t ht ↦ (hfin t ht).2.1)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun t ht ↦ ?_⟩
  have h0 : F x₀ = (g (x₀ + (0 : ℝ) • v)).toReal - (h (x₀ + (0 : ℝ) • v)).toReal := by
    simpa only [zero_smul, add_zero] using (hfin 0 ⟨by linarith, hr.le⟩).2.2.symm
  have hFt := (hfin t ⟨by linarith [ht.1], ht.2⟩).2.2.symm
  rw [hFt, h0]
  rw [show ((g (x₀ + t • v)).toReal - (h (x₀ + t • v)).toReal) -
      ((g (x₀ + (0 : ℝ) • v)).toReal - (h (x₀ + (0 : ℝ) • v)).toReal) =
      ((g (x₀ + t • v)).toReal - (g (x₀ + (0 : ℝ) • v)).toReal) -
      ((h (x₀ + t • v)).toReal - (h (x₀ + (0 : ℝ) • v)).toReal) by ring]
  exact (abs_sub _ _).trans (by nlinarith [hbd₁ t ht, hbd₂ t ht])

/-- The univariate function `x ↦ 1 - √|x - 1/2|` is not DC on `[0, 1]`. -/
theorem not_isDCOn_univariate_sqrt :
    ¬ IsDCOn {x : Fin 1 → ℝ | x 0 ∈ Set.Icc 0 1} (fun x ↦ 1 - Real.sqrt |x 0 - 1 / 2|) := by
  intro hDC
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let v : Fin 1 → ℝ := fun _ ↦ 1
  have hseg : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      x₀ + t • v ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc 0 1} := fun t ⟨ht1, ht2⟩ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₀, v, mul_one,
      Set.mem_Icc]; constructor <;> linarith
  obtain ⟨C, _, hbd⟩ := abs_sub_le_mul_of_isDCOn_line hDC (by norm_num : (0 : ℝ) < 1 / 2) hseg
  set t : ℝ := min (1 / 2) (1 / (4 * (C + 1) ^ 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have h1 := hbd t ⟨ht_pos.le, min_le_left _ _⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₀, v, mul_one, add_sub_cancel_left,
    sub_self, abs_zero, Real.sqrt_zero, sub_zero, abs_of_pos ht_pos] at h1
  rw [show (1 : ℝ) - Real.sqrt t - 1 = -Real.sqrt t by ring, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  have hsq : t ≤ (C * t) ^ 2 :=
    (Real.sq_sqrt ht_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)
  have h1' : 1 ≤ C ^ 2 * t := by nlinarith
  have htle : t ≤ 1 / (4 * (C + 1) ^ 2) := min_le_right _ _
  have hmul : C ^ 2 * t ≤ C ^ 2 / (4 * (C + 1) ^ 2) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htle (sq_nonneg C)
  have hlt1 : C ^ 2 / (4 * (C + 1) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  linarith

/-- `lqNormPow q` is coordinatewise separable and hence modular on any domain `S : Set (Fin n → ℝ)`
(`prop:lqnormNotDC`). -/
theorem isModularOn_lqNormPow {n : ℕ} (S : Set (Fin n → ℝ)) (q : ℝ) :
    IsModularOn S (lqNormPow q) := by
  by_cases hq : q = 0
  · subst hq
    have heq : lqNormPow 0 = fun x : Fin n → ℝ ↦ ∑ i, if x i ≠ 0 then (1 : ℝ) else 0 := by
      ext x; classical
      rw [lqNormPow_zero, Finset.card_filter, Nat.cast_sum]
      simp
    rw [heq]
    exact isModularOn_of_separable S (fun _ t ↦ if t ≠ 0 then (1 : ℝ) else 0)
  · have heq : lqNormPow q = fun x : Fin n → ℝ ↦ ∑ i, |x i| ^ q := by
      ext x; exact lqNormPow_of_ne_zero hq x
    rw [heq]
    exact isModularOn_of_separable S (fun _ t ↦ |t| ^ q)

/-- **Modularity and non-DCness of `‖x‖_q^q` (`prop:lqnormNotDC`)**: for `0 ≤ q < 1` and
`n ≥ 1`, `x ↦ ‖x‖_q^q` is modular but not DC on any box `∏ i, [a i, b i]` containing `0` in its
interior. -/
theorem prop_lqnormNotDC {n : ℕ} [NeZero n] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : Fin n → ℝ}
    (h0 : (0 : Fin n → ℝ) ∈ interior (Set.univ.pi fun i ↦ Set.Icc (a i) (b i))) :
    IsModularOn (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) (lqNormPow q) ∧
      ¬ IsDCOn (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) (lqNormPow q) := by
  refine ⟨isModularOn_lqNormPow _ q, fun hDC ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  let v : Fin n → ℝ := Pi.single 0 1
  let r : ℝ := δ / (2 * (‖v‖ + 1))
  have hr_pos : 0 < r := by positivity
  have hseg : ∀ t ∈ Set.Icc (-r) r, (0 : Fin n → ℝ) + t • v ∈
      Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := fun t ⟨ht1, ht2⟩ ↦ by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right (abs_le.2 ⟨ht1, ht2⟩) (norm_nonneg _)
      _ < δ := by
        dsimp only [r]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  obtain ⟨C, hC, hbd⟩ := abs_sub_le_mul_of_isDCOn_line hDC hr_pos hseg
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · set t : ℝ := min r (1 / (2 * (C + 1)))
    have ht_pos : 0 < t := lt_min hr_pos (by positivity)
    have h1 := hbd t ⟨ht_pos.le, min_le_left _ _⟩
    have hlq : lqNormPow 0 ((0 : Fin n → ℝ) + t • v) = 1 := by
      classical rw [zero_add, lqNormPow_zero]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ (t • v) i ≠ 0) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Pi.smul_apply, smul_eq_mul, v]
        rcases eq_or_ne i 0 with rfl | hi
        · simp [ht_pos.ne']
        · simp [hi]
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    rw [hlq, lqNormPow_zero_vec, sub_zero, abs_one] at h1
    have htle : t ≤ 1 / (2 * (C + 1)) := min_le_right _ _
    have hmul : C * t ≤ C / (2 * (C + 1)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htle hC
    have hlt1 : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  · have hq_ne : q ≠ 0 := hq_pos.ne'
    have h1q_pos : 0 < 1 - q := sub_pos.2 hq1
    set t : ℝ := min r ((2 * (C + 1)) ^ (-(1 - q)⁻¹))
    have ht_pos : 0 < t := lt_min hr_pos (Real.rpow_pos_of_pos (by positivity) _)
    have h1 := hbd t ⟨ht_pos.le, min_le_left _ _⟩
    have hsingle : t • v = Pi.single (0 : Fin n) t := by
      ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [v, Pi.single_eq_of_ne, *]
    rw [zero_add, hsingle, lqNormPow_single hq_ne, lqNormPow_zero_vec, sub_zero,
      abs_of_pos ht_pos, abs_of_nonneg (Real.rpow_nonneg ht_pos.le q)] at h1
    have hpow_mul : t ^ q * t ^ (1 - q) = t := by
      rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
    have h1' : 1 ≤ C * t ^ (1 - q) := le_of_mul_le_mul_left (by
      calc t ^ q * 1 = t ^ q := mul_one _
        _ ≤ C * t := h1
        _ = C * (t ^ q * t ^ (1 - q)) := by rw [hpow_mul]
        _ = t ^ q * (C * t ^ (1 - q)) := by ring) (Real.rpow_pos_of_pos ht_pos q)
    have htle : t ≤ (2 * (C + 1)) ^ (-(1 - q)⁻¹) := min_le_right _ _
    have ht1q : t ^ (1 - q) ≤ (2 * (C + 1))⁻¹ := by
      calc t ^ (1 - q) ≤ ((2 * (C + 1)) ^ (-(1 - q)⁻¹)) ^ (1 - q) :=
            Real.rpow_le_rpow ht_pos.le htle h1q_pos.le
        _ = (2 * (C + 1)) ^ (-(1 - q)⁻¹ * (1 - q)) := (Real.rpow_mul (by positivity) _ _).symm
        _ = (2 * (C + 1)) ^ (-1 : ℝ) := by rw [neg_mul, inv_mul_cancel₀ h1q_pos.ne']
        _ = (2 * (C + 1))⁻¹ := Real.rpow_neg_one _
    have hmul : C * t ^ (1 - q) ≤ C * (2 * (C + 1))⁻¹ := mul_le_mul_of_nonneg_left ht1q hC
    have hlt1 : C * (2 * (C + 1))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    linarith

/-- Boundary witness at `n = 0`: `(0 : Fin 0 → ℝ)` lies in the interior of `[0, 1]^0` and
`lqNormPow q` is identically `0` and therefore DC, confirming `[NeZero n]` is needed in
`prop_lqnormNotDC`. -/
theorem isDCOn_lqNormPow_fin_zero (q : ℝ) :
    (0 : Fin 0 → ℝ) ∈ interior (Set.univ.pi fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1) ∧
      IsDCOn (Set.univ.pi fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1) (lqNormPow q) := by
  have huniv : (Set.univ.pi fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1) = Set.univ := by
    ext x; simp
  refine ⟨by rw [huniv, interior_univ]; exact Set.mem_univ _, ?_⟩
  have hg0 : VariationalAnalysis.InGamma0 (fun _ : Fin 0 → ℝ ↦ (0 : EReal)) := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      continuous_const.lowerSemicontinuous, ?_⟩
    intro ⟨_, t₁⟩ h₁ ⟨_, t₂⟩ h₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    nlinarith
  refine ⟨_, _, hg0, hg0, fun x _ ↦ ?_⟩
  rw [dcObjective_zero_right, show x = 0 from Subsingleton.elim x 0, lqNormPow_zero_vec,
    EReal.coe_zero]

end NonDC

end Papers.arxiv_2506_07952
