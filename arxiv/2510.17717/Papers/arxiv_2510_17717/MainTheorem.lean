module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.Applications
public import Papers.arxiv_2510_17717.MainCombinatorial
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Dynamic Cell-Probe Lower Bounds (`arxiv-2510.17717`, Sections 1, 3, 4)

Formalizes the unified dynamic cell-probe lower bound `thm:main_formal` (`main.tex:299-304`) in
both explicit finite-`n` and super-logarithmic forms, its instantiation on inner product mod 2
(`cor_multiphase_ip_lower_bound`), and a concrete non-degenerate joint-hypothesis witness
(`thm_main_formal_nonvacuous`) built on `Cslib.CellProbe.IndexedScheme`.

## Main results

* `Papers.arxiv_2510_17717.thm_main_formal_finite`: finite-`n` combination of `thm_simulation`
  and `thm_main_combinatorial`.
* `Papers.arxiv_2510_17717.thm_main_formal`: explicit super-logarithmic lower bound on dynamic
  query time `t_tot` (`thm:main_formal`).
* `Papers.arxiv_2510_17717.thm_main_formal_superlog`: specialization yielding
  `Ω(g_i² (log n)^(3/2) / log²(w t_u))`.
* `Papers.arxiv_2510_17717.cor_multiphase_ip_lower_bound`: dynamic lower bound for `ipGMP`.
* `Papers.arxiv_2510_17717.thm_main_formal_nonvacuous`: concrete non-degenerate joint-hypothesis
  witness for `thm_main_formal_finite` on `ipGMP` using a genuine `DynamicGMPDS`.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Unified Dynamic Cell-Probe Lower Bounds (`thm:main_formal`, `main.tex:299-304`) -/

/-- **Finite-`n` Unified Dynamic Cell-Probe Lower Bound (`thm:main_formal`, `main.tex:299-304`)**:
Combines `thm_simulation` and `thm_main_combinatorial` into a single explicit finite-`n` inequality
for any dynamic cell-probe data structure `D` solving a hard Generalized Multiphase Problem `f`. -/
theorem thm_main_formal_finite {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w tu l : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool)))
    (D : DynamicGMPDS m epochSize k cells w)
    (hsolves : D.Solves f) (htu : D.HasUpdateTime tu)
    {t_tot g_i β δ_err p η : ℝ} (C_hard : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot) (hg0 : 0 < g_i) (hg1 : g_i ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hl1 : 1 ≤ l) (hl4 : 4 * (l : ℝ) ≤ g_i * (m : ℝ) / 2)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (havg : ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hhard : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      IsHardAtEpoch f i (μSEp i) (μTEp i) (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i)
        g_i β δ_err (C_hard i))
    (hcap : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * epochSize i : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j) ≤
        C_hard i) :
    ∃ (i : Fin ℓ) (_ : ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6),
      let S := tu * epochSize i
      let S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
      let C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
      let t_tot' := 30 * t_tot / g_i ^ 2
      let t_q' := 60 * t_tot / (g_i ^ 2 * (ℓ : ℝ))
      (1 - 2 * η) * (1 - 10 * δ_err) *
        ((1 / 2 : ℝ) *
          (Real.exp (-((3000 : ℝ) *
            (Real.log p⁻¹ *
              ((t_q' + 1) +
                Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
              Real.log β⁻¹ + 3))) -
            Real.exp (-(6 * p * (S : ℝ))))) ≤
        Real.sqrt (2 * (4 * (C_msg : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) +
        2 * (5 * Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / (g_i * (m : ℝ) / 2)) + 100 * δ_err) +
        η⁻¹ * δ_err := by
  classical
  obtain ⟨i, hi_range, sO, tO, hQ₁_card, hQ₁_good, hprobE₂, M, hsim⟩ :=
    thm_simulation hm hℓ f μSEp μTEp D hsolves htu C_hard ht_tot_nn hg0 hg1 hβ0 hβ1 hδ0 hδ90 hp0
      hp_half havg hhard
  refine ⟨i, hi_range, ?_⟩
  let C := C_hard i
  let Q₁ := goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C sO tO
  let Q₂ : (Fin m → Fin (epochSize i) → (Fin k → Bool)) → Finset (Fin m) :=
    fun sEp => goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp
  let E₂ : Finset (Fin m → Fin (epochSize i) → (Fin k → Bool)) :=
    Finset.univ.filter fun sEp => (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤ ((Q₂ sEp).card : ℝ)
  let S := tu * epochSize i
  let S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
  let C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
  have hQ₁_ge_l : 4 * l ≤ Q₁.card := by
    have hr : ((4 * l : ℕ) : ℝ) ≤ (Q₁.card : ℝ) := by
      push_cast; exact hl4.trans hQ₁_card
    exact_mod_cast hr
  have hC_le : C_msg ≤ C := hcap i hi_range.1 hi_range.2
  have hprobE₂' : (9 / 10 : ℝ) ≤ ∑ sEp ∈ E₂, ((PMF.pi fun _ : Fin m => μSEp i) sEp).toReal := by
    convert hprobE₂ using 2
  have hcomb := thm_main_combinatorial (Q₁ := Q₁) hl1 hQ₁_ge_l (μSEp i) (μTEp i)
    (fun q => normalizedRow (epochSlice f i (sO q) tO) (μTEp i))
    (fun q s t => abs_normalizedRow_le_one _ _ _ _)
    M E₂ Q₂ hη0 hη4 hδ90 hprobE₂'
    (fun sEp _ => goodQuerySet2_subset_goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp)
    (fun sEp hs => (Finset.mem_filter.mp hs).2)
    (fun q hq => (oneWayDiscBound_mono _ _ _ hC_le).trans (hQ₁_good q hq).2)
  have hgm_pos : 0 < g_i * (m : ℝ) / 2 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hdiv_le : ((C_msg : ℝ) + (l : ℝ)) / (Q₁.card : ℝ) ≤
      ((C_msg : ℝ) + (l : ℝ)) / (g_i * (m : ℝ) / 2) :=
    div_le_div_of_nonneg_left (by positivity) hgm_pos hQ₁_card
  have hsqrt_le : Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) ≤
      Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / (g_i * (m : ℝ) / 2)) :=
    Real.sqrt_le_sqrt hdiv_le
  have hcoeff_nn : 0 ≤ (1 - 2 * η) * (1 - 10 * δ_err) := mul_nonneg (by linarith) (by linarith)
  have hsim' : (1 / 2 : ℝ) *
        (Real.exp (-((3000 : ℝ) *
          (Real.log p⁻¹ *
            ((60 * t_tot / (g_i ^ 2 * (ℓ : ℝ)) + 1) +
              Real.sqrt ((30 * t_tot / g_i ^ 2 + 1) *
                ((60 * t_tot / (g_i ^ 2 * (ℓ : ℝ)) + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
            Real.log β⁻¹ + 3))) -
          Real.exp (-(6 * p * (S : ℝ)))) ≤
      ∑ sEp ∈ E₂, (((PMF.pi fun _ : Fin m => μSEp i) sEp).toReal /
          ∑ sEp ∈ E₂, ((PMF.pi fun _ : Fin m => μSEp i) sEp).toReal) *
        (if hne : (Q₂ sEp).Nonempty then
          oneWayProtocolAdv
            (fun q : {q : Fin m // q ∈ Q₂ sEp} =>
              normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1))
            (unifFinsetPMF _ hne) (μTEp i) (M sEp)
        else 0) := by
    convert hsim using 2
  have hmid := (mul_le_mul_of_nonneg_left hsim' hcoeff_nn).trans hcomb
  exact hmid.trans (by linarith)

/-- Pure real-algebraic inversion of the Larsen–Yu / simulation exponent:
if `a ≤ L * ((2 x / ℓ + 1) + √(x * ((2 x / ℓ + 1) * L + B)))` with `4 L ≤ a`, `x ≥ 1`, `ℓ > 0`,
`L > 0`, `B ≥ 0`, then `x` satisfies the three-branch lower bound matching
`Ω((log n)^(3/2) / log²(w t_u))`. -/
private theorem query_time_inversion {x a L ℓ B : ℝ}
    (hx : 0 ≤ x) (ha : 0 < a) (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (h4L : 4 * L ≤ a)
    (hineq : a ≤ L * ((2 * x / ℓ + 1) + Real.sqrt (x * ((2 * x / ℓ + 1) * L + B)))) :
    min (a * ℓ / (12 * L))
      (min (a * Real.sqrt ℓ / (6 * L * Real.sqrt L))
        (a ^ 2 / (9 * L ^ 2 * (2 * L + B)))) ≤ x := by
  by_cases hregime : 1 ≤ 2 * x / ℓ
  · -- Regime 1: `2 x / ℓ ≥ 1`, so `2 x / ℓ + 1 ≤ 4 x / ℓ`.
    have hq_le : 2 * x / ℓ + 1 ≤ 4 * x / ℓ := by
      have : 4 * x / ℓ = 2 * (2 * x / ℓ) := by ring
      linarith
    have hsqrt_le : Real.sqrt (x * ((2 * x / ℓ + 1) * L + B)) ≤
        2 * Real.sqrt (L / ℓ) * x + Real.sqrt (x * B) := by
      have h1 : x * ((2 * x / ℓ + 1) * L + B) ≤ x * (4 * x * L / ℓ) + x * B := by
        have : (2 * x / ℓ + 1) * L ≤ 4 * x * L / ℓ := by
          calc (2 * x / ℓ + 1) * L ≤ (4 * x / ℓ) * L := mul_le_mul_of_nonneg_right hq_le hL.le
            _ = 4 * x * L / ℓ := by ring
        nlinarith
      have h2 : Real.sqrt (x * (4 * x * L / ℓ) + x * B) ≤
          Real.sqrt (x * (4 * x * L / ℓ)) + Real.sqrt (x * B) := by
        have hu : 0 ≤ x * (4 * x * L / ℓ) := by positivity
        have hv : 0 ≤ x * B := by positivity
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        nlinarith [Real.sqrt_nonneg (x * (4 * x * L / ℓ)), Real.sqrt_nonneg (x * B)]
      have h3 : Real.sqrt (x * (4 * x * L / ℓ)) = 2 * Real.sqrt (L / ℓ) * x := by
        have heq : x * (4 * x * L / ℓ) = (2 * Real.sqrt (L / ℓ) * x) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [heq, Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt h1).trans (h2.trans_eq (by rw [h3]))
    have hsum : a ≤ 4 * L * x / ℓ + 2 * L * Real.sqrt (L / ℓ) * x + L * Real.sqrt (x * B) := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hq_le hsqrt_le) hL.le
      have heq : L * (4 * x / ℓ + (2 * Real.sqrt (L / ℓ) * x + Real.sqrt (x * B))) =
          4 * L * x / ℓ + 2 * L * Real.sqrt (L / ℓ) * x + L * Real.sqrt (x * B) := by ring
      linarith
    have hbranch : a / 3 ≤ 4 * L * x / ℓ ∨
        a / 3 ≤ 2 * L * Real.sqrt (L / ℓ) * x ∨
        a / 3 ≤ L * Real.sqrt (x * B) := by
      by_contra h
      push Not at h
      linarith
    rcases hbranch with h1 | h2 | h3
    · refine (min_le_left _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : a * ℓ ≤ 12 * L * x := by
        have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hℓ).mp h1
        linarith
      linarith
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
      have hsqℓ : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
      rw [Real.sqrt_div hL.le] at h2
      rw [div_le_iff₀ (by positivity)]
      have hmul : a * Real.sqrt ℓ ≤ 6 * L * Real.sqrt L * x := by
        have h2' : a / 3 ≤ (2 * L * Real.sqrt L * x) / Real.sqrt ℓ := by
          calc a / 3 ≤ 2 * L * (Real.sqrt L / Real.sqrt ℓ) * x := h2
            _ = (2 * L * Real.sqrt L * x) / Real.sqrt ℓ := by ring
        have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hsqℓ).mp h2'
        linarith
      linarith
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      have hsq : (a / 3) ^ 2 ≤ (L * Real.sqrt (x * B)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hden : 0 < 9 * L ^ 2 * (2 * L + B) := by positivity
      rw [div_le_iff₀ hden]
      have hB_le : L ^ 2 * (x * B) ≤ L ^ 2 * (x * (2 * L + B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hx) (sq_nonneg L)
      nlinarith
  · -- Regime 2: `2 x / ℓ < 1`, so `2 x / ℓ + 1 ≤ 2`.
    have hq_le : 2 * x / ℓ + 1 ≤ 2 := by linarith
    have hsqrt_ge : a / 2 ≤ L * Real.sqrt (x * (2 * L + B)) := by
      have h1 : x * ((2 * x / ℓ + 1) * L + B) ≤ x * (2 * L + B) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hq_le hL.le) le_rfl) hx
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : L * ((2 * x / ℓ + 1) + Real.sqrt (x * ((2 * x / ℓ + 1) * L + B))) ≤
          2 * L + L * Real.sqrt (x * (2 * L + B)) := by nlinarith
      linarith
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    have hsq : (a / 2) ^ 2 ≤ (L * Real.sqrt (x * (2 * L + B))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsqrt_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hden : 0 < 9 * L ^ 2 * (2 * L + B) := by positivity
    rw [div_le_iff₀ hden]
    nlinarith

/-- **Main Theorem (`thm:main_formal`, `main.tex:299-304`)**:
Under the finite-`n` hardness, message-capacity, Chernoff-tail, and combinatorial-bound conditions
at exponent `E > 0`, any dynamic cell-probe data structure `D` solving `f` with update time `t_u`
and average query time `≤ t_tot` must satisfy the explicit super-logarithmic lower bound on
`30 * t_tot / g_i² + 1`. -/
theorem thm_main_formal {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w tu l : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool)))
    (D : DynamicGMPDS m epochSize k cells w)
    (hsolves : D.Solves f) (htu : D.HasUpdateTime tu)
    {t_tot g_i β δ_err p η E : ℝ} (C_hard : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot) (hg0 : 0 < g_i) (hg1 : g_i ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hl1 : 1 ≤ l) (hl4 : 4 * (l : ℝ) ≤ g_i * (m : ℝ) / 2)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hE0 : 0 < E)
    (hβ_small : Real.log β⁻¹ + 3 ≤ E / 6000)
    (hL_small : 4 * Real.log p⁻¹ ≤ E / 6000)
    (havg : ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hhard : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      IsHardAtEpoch f i (μSEp i) (μTEp i) (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i)
        g_i β δ_err (C_hard i))
    (hcap : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * epochSize i : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j) ≤
        C_hard i)
    (htail : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      Real.exp (-(6 * p * ((tu * epochSize i : ℕ) : ℝ))) ≤ Real.exp (-E) / 2)
    (hcomb_small : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      let C_msg := lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * epochSize i : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j)
      Real.sqrt (2 * (4 * (C_msg : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) +
        2 * (5 * Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / (g_i * (m : ℝ) / 2)) + 100 * δ_err) +
        η⁻¹ * δ_err ≤
        (1 - 2 * η) * (1 - 10 * δ_err) * (Real.exp (-E) / 4)) :
    let a := E / 6000
    let L := Real.log p⁻¹
    let B_β := Real.log β⁻¹ + 3
    min (a * (ℓ : ℝ) / (12 * L))
      (min (a * Real.sqrt (ℓ : ℝ) / (6 * L * Real.sqrt L))
        (a ^ 2 / (9 * L ^ 2 * (2 * L + B_β)))) ≤
      30 * t_tot / g_i ^ 2 + 1 := by
  obtain ⟨i, hi_range, hfin⟩ := thm_main_formal_finite hm hℓ f μSEp μTEp D hsolves htu C_hard
    ht_tot_nn hg0 hg1 hβ0 hβ1 hδ0 hδ90 hp0 hp_half hl1 hl4 hη0 hη4 havg hhard hcap
  set S := tu * epochSize i
  set S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
  set C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
  set t_tot' := 30 * t_tot / g_i ^ 2
  set t_q' := 60 * t_tot / (g_i ^ 2 * (ℓ : ℝ))
  have hcoeff_pos : 0 < (1 - 2 * η) * (1 - 10 * δ_err) := mul_pos (by linarith) (by linarith)
  have ht_i := htail i hi_range.1 hi_range.2
  have hc_i := hcomb_small i hi_range.1 hi_range.2
  have hexp_le :
      Real.exp (-((3000 : ℝ) *
        (Real.log p⁻¹ *
          ((t_q' + 1) +
            Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
          Real.log β⁻¹ + 3))) ≤ Real.exp (-E) := by
    have h1 : (1 - 2 * η) * (1 - 10 * δ_err) *
          ((1 / 2 : ℝ) * (Real.exp (-((3000 : ℝ) *
            (Real.log p⁻¹ *
              ((t_q' + 1) +
                Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
              Real.log β⁻¹ + 3))) - Real.exp (-(6 * p * (S : ℝ))))) ≤
        (1 - 2 * η) * (1 - 10 * δ_err) * (Real.exp (-E) / 4) :=
      hfin.trans hc_i
    have h2 : (1 / 2 : ℝ) * (Real.exp (-((3000 : ℝ) *
          (Real.log p⁻¹ *
            ((t_q' + 1) +
              Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
            Real.log β⁻¹ + 3))) - Real.exp (-(6 * p * (S : ℝ)))) ≤ Real.exp (-E) / 4 :=
      le_of_mul_le_mul_left h1 hcoeff_pos
    linarith
  have hlog_ge : E ≤ 3000 *
      (Real.log p⁻¹ *
        ((t_q' + 1) +
          Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
        Real.log β⁻¹ + 3) := by
    have := Real.exp_le_exp.mp hexp_le
    linarith
  have hL_pos : 0 < Real.log p⁻¹ := by
    apply Real.log_pos
    rw [one_lt_inv₀ hp0]; linarith
  have hB_nn : 0 ≤ Real.log β⁻¹ + 3 := by
    have h1 : 0 ≤ Real.log β⁻¹ := Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)
    linarith
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have htq_le : t_q' ≤ 2 * (t_tot' + 1) / (ℓ : ℝ) := by
    dsimp only [t_q', t_tot']
    have : 60 * t_tot / (g_i ^ 2 * (ℓ : ℝ)) = 2 * (30 * t_tot / g_i ^ 2) / (ℓ : ℝ) := by ring
    rw [this]
    have : 2 * (30 * t_tot / g_i ^ 2) ≤ 2 * (30 * t_tot / g_i ^ 2 + 1) := by linarith
    exact div_le_div_of_nonneg_right this hℓ_pos.le
  have hineq : E / 6000 ≤ Real.log p⁻¹ *
      ((2 * (t_tot' + 1) / (ℓ : ℝ) + 1) +
        Real.sqrt ((t_tot' + 1) *
          ((2 * (t_tot' + 1) / (ℓ : ℝ) + 1) * Real.log p⁻¹ + (Real.log β⁻¹ + 3)))) := by
    have hstep1 : E / 6000 ≤ Real.log p⁻¹ *
        ((t_q' + 1) +
          Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + (Real.log β⁻¹ + 3)))) := by
      have h3000 : Real.log p⁻¹ *
            ((t_q' + 1) +
              Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
          Real.log β⁻¹ + 3 =
          Real.log p⁻¹ *
            ((t_q' + 1) +
              Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + (Real.log β⁻¹ + 3)))) +
          (Real.log β⁻¹ + 3) := by simp only [add_assoc]
      rw [h3000] at hlog_ge
      linarith
    refine hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add (by linarith) ?_) hL_pos.le)
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith
  exact query_time_inversion (by positivity) (by positivity) hL_pos hℓ_pos hB_nn hL_small hineq

/-- **Super-logarithmic Specialization (`thm:main_formal`, `main.tex:302`)**:
When `E ≥ c_E log n`, `ℓ ≥ c_ℓ log n / log(w t_u)`, `L = log(p⁻¹) ≤ c_L log(w t_u)`, and
`2 L + log(β⁻¹) + 3 ≤ c_B √(log n)`, `thm_main_formal` directly implies
`c₀ * g_i² * (log n)^(3/2) / (log(w t_u))² ≤ t_tot + g_i² / 30` with an explicit positive constant
`c₀` depending only on `(c_E, c_ℓ, c_L, c_B)`. -/
theorem thm_main_formal_superlog {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w tu l : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool)))
    (D : DynamicGMPDS m epochSize k cells w)
    (hsolves : D.Solves f) (htu : D.HasUpdateTime tu)
    {t_tot g_i β δ_err p η E n_param wt_param cE cℓ cL cB : ℝ} (C_hard : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot) (hg0 : 0 < g_i) (hg1 : g_i ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hl1 : 1 ≤ l) (hl4 : 4 * (l : ℝ) ≤ g_i * (m : ℝ) / 2)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hlogn : 1 ≤ Real.log n_param) (hlogwt : 1 ≤ Real.log wt_param)
    (hcE : 0 < cE) (hcℓ : 0 < cℓ) (hcL : 0 < cL) (hcB : 0 < cB)
    (hE_ge : cE * Real.log n_param ≤ E)
    (hℓ_ge : cℓ * Real.log n_param / Real.log wt_param ≤ (ℓ : ℝ))
    (hL_le : Real.log p⁻¹ ≤ cL * Real.log wt_param)
    (hB_le : 2 * Real.log p⁻¹ + (Real.log β⁻¹ + 3) ≤ cB * Real.sqrt (Real.log n_param))
    (hβ_small : Real.log β⁻¹ + 3 ≤ E / 6000)
    (hL_small : 4 * Real.log p⁻¹ ≤ E / 6000)
    (havg : ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hhard : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      IsHardAtEpoch f i (μSEp i) (μTEp i) (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i)
        g_i β δ_err (C_hard i))
    (hcap : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * epochSize i : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j) ≤
        C_hard i)
    (htail : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      Real.exp (-(6 * p * ((tu * epochSize i : ℕ) : ℝ))) ≤ Real.exp (-E) / 2)
    (hcomb_small : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      let C_msg := lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * epochSize i : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j)
      Real.sqrt (2 * (4 * (C_msg : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) +
        2 * (5 * Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / (g_i * (m : ℝ) / 2)) + 100 * δ_err) +
        η⁻¹ * δ_err ≤
        (1 - 2 * η) * (1 - 10 * δ_err) * (Real.exp (-E) / 4)) :
    let c₀ := min (cE * cℓ / (72000 * cL))
      (min (cE * Real.sqrt cℓ / (36000 * cL * Real.sqrt cL))
        (cE ^ 2 / (324000000 * cL ^ 2 * cB)))
    (c₀ / 30) * g_i ^ 2 *
        ((Real.log n_param) ^ (3 / 2 : ℝ) / (Real.log wt_param) ^ 2) ≤
      t_tot + g_i ^ 2 / 30 := by
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE_ge
  have hmain := thm_main_formal hm hℓ f μSEp μTEp D hsolves htu C_hard ht_tot_nn hg0 hg1 hβ0 hβ1
    hδ0 hδ90 hp0 hp_half hl1 hl4 hη0 hη4 hE0 hβ_small hL_small havg hhard hcap htail hcomb_small
  set L := Real.log p⁻¹
  set B_β := Real.log β⁻¹ + 3
  set ln := Real.log n_param
  set lw := Real.log wt_param
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_inv₀ hp0]; linarith)
  have hB_nn : 0 ≤ B_β := by
    have : 0 ≤ Real.log β⁻¹ := Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)
    linarith
  have hpow32 : ln ^ (3 / 2 : ℝ) = ln * Real.sqrt ln := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]
    congr 1; norm_num
  have hln_le : ln * Real.sqrt ln ≤ ln ^ 2 := by
    have hsq : Real.sqrt ln ≤ ln := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    nlinarith
  have hb1 : (cE * cℓ / (72000 * cL)) * (ln ^ (3 / 2 : ℝ) / lw ^ 2) ≤
      (E / 6000) * (ℓ : ℝ) / (12 * L) := by
    rw [hpow32]
    have hnum : cE * cℓ * (ln * Real.sqrt ln) / lw ≤ E * (ℓ : ℝ) := by
      calc cE * cℓ * (ln * Real.sqrt ln) / lw
          ≤ cE * cℓ * ln ^ 2 / lw :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hln_le (by positivity))
              (by linarith)
        _ = (cE * ln) * (cℓ * ln / lw) := by ring
        _ ≤ E * (ℓ : ℝ) := mul_le_mul hE_ge hℓ_ge (by positivity) hE0.le
    calc (cE * cℓ / (72000 * cL)) * (ln * Real.sqrt ln / lw ^ 2)
        = (cE * cℓ * (ln * Real.sqrt ln) / lw) / (72000 * (cL * lw)) := by ring
      _ ≤ (E * (ℓ : ℝ)) / (72000 * L) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)
      _ = (E / 6000) * (ℓ : ℝ) / (12 * L) := by ring
  have hb2 : (cE * Real.sqrt cℓ / (36000 * cL * Real.sqrt cL)) * (ln ^ (3 / 2 : ℝ) / lw ^ 2) ≤
      (E / 6000) * Real.sqrt (ℓ : ℝ) / (6 * L * Real.sqrt L) := by
    rw [hpow32]
    have hsq_ℓ : Real.sqrt cℓ * Real.sqrt ln / Real.sqrt lw ≤ Real.sqrt (ℓ : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hℓ_ge
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hcℓ.le] at h1
      exact h1
    have hsq_L : L * Real.sqrt L ≤ (cL * Real.sqrt cL) * (lw * Real.sqrt lw) := by
      have h1 : Real.sqrt L ≤ Real.sqrt cL * Real.sqrt lw := by
        have := Real.sqrt_le_sqrt hL_le
        rwa [Real.sqrt_mul hcL.le] at this
      have h2 := mul_le_mul hL_le h1 (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hnum : (cE * Real.sqrt cℓ) * (ln * Real.sqrt ln) / Real.sqrt lw ≤
        E * Real.sqrt (ℓ : ℝ) := by
      calc (cE * Real.sqrt cℓ) * (ln * Real.sqrt ln) / Real.sqrt lw
          = (cE * ln) * (Real.sqrt cℓ * Real.sqrt ln / Real.sqrt lw) := by ring
        _ ≤ E * Real.sqrt (ℓ : ℝ) := mul_le_mul hE_ge hsq_ℓ (by positivity) hE0.le
    have hden_eq : (36000 * cL * Real.sqrt cL) * (lw * Real.sqrt lw) * Real.sqrt lw =
        (36000 * cL * Real.sqrt cL) * lw ^ 2 := by
      have hsqw : Real.sqrt lw * Real.sqrt lw = lw := Real.mul_self_sqrt (by linarith)
      calc (36000 * cL * Real.sqrt cL) * (lw * Real.sqrt lw) * Real.sqrt lw
          = (36000 * cL * Real.sqrt cL) * lw * (Real.sqrt lw * Real.sqrt lw) := by ring
        _ = (36000 * cL * Real.sqrt cL) * lw ^ 2 := by rw [hsqw]; ring
    calc (cE * Real.sqrt cℓ / (36000 * cL * Real.sqrt cL)) * (ln * Real.sqrt ln / lw ^ 2)
        = ((cE * Real.sqrt cℓ) * (ln * Real.sqrt ln) / Real.sqrt lw) /
            ((36000 * cL * Real.sqrt cL) * (lw * Real.sqrt lw)) := by
          have hsqw_ne : Real.sqrt lw ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp
          rw [Real.sq_sqrt (by linarith)]
      _ ≤ (E * Real.sqrt (ℓ : ℝ)) / (36000 * (L * Real.sqrt L)) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (by rw [show 36000 * cL * Real.sqrt cL * (lw * Real.sqrt lw) =
              36000 * ((cL * Real.sqrt cL) * (lw * Real.sqrt lw)) by ring]
                exact mul_le_mul_of_nonneg_left hsq_L (by norm_num))
      _ = (E / 6000) * Real.sqrt (ℓ : ℝ) / (6 * L * Real.sqrt L) := by ring
  have hb3 : (cE ^ 2 / (324000000 * cL ^ 2 * cB)) * (ln ^ (3 / 2 : ℝ) / lw ^ 2) ≤
      (E / 6000) ^ 2 / (9 * L ^ 2 * (2 * L + B_β)) := by
    rw [hpow32]
    have hE2 : cE ^ 2 * ln ^ 2 ≤ E ^ 2 := by
      have := mul_le_mul hE_ge hE_ge (by positivity) hE0.le; linarith
    have hL2 : L ^ 2 ≤ cL ^ 2 * lw ^ 2 := by
      have := mul_le_mul hL_le hL_le hL_pos.le (by positivity); linarith
    have hden_le : L ^ 2 * (2 * L + B_β) ≤ (cL ^ 2 * lw ^ 2) * (cB * Real.sqrt ln) :=
      mul_le_mul hL2 hB_le (by positivity) (by positivity)
    have hsqn_pos : 0 < Real.sqrt ln := Real.sqrt_pos.mpr (by linarith)
    calc (cE ^ 2 / (324000000 * cL ^ 2 * cB)) * (ln * Real.sqrt ln / lw ^ 2)
        = (cE ^ 2 * ln ^ 2) / (324000000 * ((cL ^ 2 * lw ^ 2) * (cB * Real.sqrt ln))) := by
          have hsqn_ne : Real.sqrt ln ≠ 0 := hsqn_pos.ne'
          field_simp
          rw [Real.sq_sqrt (by linarith)]
      _ ≤ E ^ 2 / (324000000 * (L ^ 2 * (2 * L + B_β))) :=
          div_le_div₀ (by positivity) hE2 (by positivity)
            (mul_le_mul_of_nonneg_left hden_le (by norm_num))
      _ = (E / 6000) ^ 2 / (9 * L ^ 2 * (2 * L + B_β)) := by field_simp; ring
  set c₀ := min (cE * cℓ / (72000 * cL))
    (min (cE * Real.sqrt cℓ / (36000 * cL * Real.sqrt cL))
      (cE ^ 2 / (324000000 * cL ^ 2 * cB)))
  have hmin_le : c₀ * (ln ^ (3 / 2 : ℝ) / lw ^ 2) ≤
      min ((E / 6000) * (ℓ : ℝ) / (12 * L))
        (min ((E / 6000) * Real.sqrt (ℓ : ℝ) / (6 * L * Real.sqrt L))
          ((E / 6000) ^ 2 / (9 * L ^ 2 * (2 * L + B_β)))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hb1
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (by positivity)).trans hb2
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans hb3
  have htot := hmin_le.trans hmain
  have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ g_i ^ 2 / 30 by positivity)
  have hrhs : g_i ^ 2 / 30 * (30 * t_tot / g_i ^ 2 + 1) = t_tot + g_i ^ 2 / 30 := by
    have hg2 : g_i ^ 2 ≠ 0 := (sq_pos_of_pos hg0).ne'
    field_simp
  rw [hrhs] at hmul
  linarith

/-! ### Instantiation on Multiphase Inner Product mod 2 (`cor_multiphase_ip_lower_bound`) -/

/-- **Corollary**: Dynamic cell-probe lower bound for the Generalized Multiphase Problem with
inner product mod 2 (`ipGMP`), obtained by plugging `lem_ip_hard` into `thm_main_formal_finite`. -/
theorem cor_multiphase_ip_lower_bound {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {cells w tu l : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ)
    (D : DynamicGMPDS m epochSize 1 cells w)
    (hsolves : D.Solves (ipGMP (epochSize := epochSize))) (htu : D.HasUpdateTime tu)
    {t_tot β δ_err p η : ℝ} (C_hard : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hl1 : 1 ≤ l) (hl4 : 4 * (l : ℝ) ≤ (m : ℝ) / 2)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hbal_bd : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      (2 : ℝ) ^ (-(epochSize i : ℝ)) ≤ δ_err)
    (hdisc_bd : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      (2 : ℝ) ^ (-(((epochSize i : ℝ) - (C_hard i : ℝ)) / 2)) ≤ δ_err)
    (havg : ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T,
          (PMF.pi (fun _ : Fin m => PMF.pi fun j : Fin ℓ =>
            PMF.uniformOfFintype (Fin (epochSize j) → (Fin 1 → Bool))) Svec).toReal *
          (PMF.pi (fun j : Fin ℓ =>
            PMF.uniformOfFintype (Fin (epochSize j) → (Fin 1 → Bool))) T).toReal *
          (D.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hcap : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * epochSize i : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j) ≤
        C_hard i) :
    ∃ (i : Fin ℓ) (_ : ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6),
      let S := tu * epochSize i
      let S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
      let C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
      let t_tot' := 30 * t_tot
      let t_q' := 60 * t_tot / (ℓ : ℝ)
      (1 - 2 * η) * (1 - 10 * δ_err) *
        ((1 / 2 : ℝ) *
          (Real.exp (-((3000 : ℝ) *
            (Real.log p⁻¹ *
              ((t_q' + 1) +
                Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
              Real.log β⁻¹ + 3))) -
            Real.exp (-(6 * p * (S : ℝ))))) ≤
        Real.sqrt (2 * (4 * (C_msg : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) +
        2 * (5 * Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / ((m : ℝ) / 2)) + 100 * δ_err) +
        η⁻¹ * δ_err := by
  have h := thm_main_formal_finite hm hℓ (ipGMP (epochSize := epochSize))
    (fun j => PMF.uniformOfFintype _) (fun j => PMF.uniformOfFintype _)
    D hsolves htu C_hard ht_tot_nn (by norm_num : (0 : ℝ) < 1) le_rfl hβ0 hβ1 hδ0 hδ90
    hp0 hp_half hl1 (by simpa using hl4) hη0 hη4 havg
    (fun i h1 h2 => lem_ip_hard i _ _ hβ0 hβ1 (hbal_bd i h1 h2) (hdisc_bd i h1 h2))
    hcap
  simpa using h

/-! ### Concrete Non-Degenerate Joint-Hypothesis Witness (`thm_main_formal_nonvacuous`) -/

/-- Probe tree that reads all cells `0, 1, ..., n - 1` of a `Mem cells w`, builds their partial
memory snapshot, and applies `cont` to the full memory state. -/
private def readPrefixCells {cells w : ℕ} :
    (n : ℕ) → n ≤ cells → (Mem cells w → Bool) → ProbeTree cells w Bool
  | 0, _, cont => .pure (cont (zeroMem cells w))
  | n + 1, hn, cont =>
      .liftBind (.read ⟨n, hn⟩) fun v =>
        readPrefixCells n (Nat.le_of_succ_le hn) fun m => cont (Function.update m ⟨n, hn⟩ v)

private theorem readPrefixCells_eval {cells w : ℕ} :
    ∀ (n : ℕ) (hn : n ≤ cells) (cont : Mem cells w → Bool) (m : Mem cells w),
      (readPrefixCells n hn cont).eval m =
        cont (fun c => if c.1 < n then m c else ⟨0, Nat.two_pow_pos w⟩)
  | 0, _, _, _ => rfl
  | n + 1, hn, cont, m => by
      change (readPrefixCells n (Nat.le_of_succ_le hn)
        (fun m' => cont (Function.update m' ⟨n, hn⟩ (m ⟨n, hn⟩)))).eval m = _
      rw [readPrefixCells_eval n (Nat.le_of_succ_le hn) _ m]
      congr 1
      funext c
      by_cases hcn : c = ⟨n, hn⟩
      · subst hcn; simp
      · have hne : c.1 ≠ n := fun h => hcn (Fin.ext h)
        rw [Function.update_of_ne hcn]
        have hiff : c.1 < n ↔ c.1 < n + 1 := by omega
        simp [hiff]

private theorem readPrefixCells_probes {cells w : ℕ} :
    ∀ (n : ℕ) (hn : n ≤ cells) (cont : Mem cells w → Bool) (m : Mem cells w),
      (readPrefixCells n hn cont).probes m = n
  | 0, _, _, _ => rfl
  | n + 1, hn, cont, m => by
      change 1 + (readPrefixCells n (Nat.le_of_succ_le hn) _).probes m = n + 1
      rw [readPrefixCells_probes n (Nat.le_of_succ_le hn) _ m]
      omega

/-- Concrete `1`-bit-per-cell memory-logging `DynamicGMPDS` solving ANY `k = 1` GMP function `f`
with worst-case update time `tu = 1` and exact query time `cells = ∑ j, epochSize j`. -/
private def loggingGMPDS (m : ℕ) {ℓ : ℕ} (epochSize : Fin ℓ → ℕ)
    (f : EpochInput epochSize 1 → EpochInput epochSize 1 → Bool) :
    DynamicGMPDS m epochSize 1 (∑ j : Fin ℓ, epochSize j) 1 where
  initMem := fun _ => zeroMem _ 1
  scheme := fun _ =>
    { init := zeroMem _ 1
      step := fun step op =>
        if h : step < ∑ j : Fin ℓ, epochSize j then
          ProbeTree.write ⟨step, h⟩ ⟨(op.2 0).toNat, by cases op.2 0 <;> decide⟩
        else .pure PUnit.unit }
  query := fun Svec q =>
    readPrefixCells (∑ j : Fin ℓ, epochSize j) le_rfl fun mem =>
      f (Svec q) fun i idx _ =>
        let pos := IndexedScheme.segStart
          (epochSeg epochSize 1 (fun _ _ _ => false)) 0 (ℓ - 1 - i.1) + idx.1
        if h : pos < ∑ j : Fin ℓ, epochSize j then
          (mem ⟨pos, h⟩).1 == 1
        else false

private theorem loggingGMPDS_hasUpdateTime (m : ℕ) {ℓ : ℕ} (epochSize : Fin ℓ → ℕ)
    (f : EpochInput epochSize 1 → EpochInput epochSize 1 → Bool) :
    (loggingGMPDS m epochSize f).HasUpdateTime 1 := by
  intro Svec step op
  dsimp only [loggingGMPDS]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1

private theorem loggingGMPDS_totalProbes (m : ℕ) {ℓ : ℕ} (epochSize : Fin ℓ → ℕ)
    (f : EpochInput epochSize 1 → EpochInput epochSize 1 → Bool)
    (Svec : Fin m → EpochInput epochSize 1) (T : EpochInput epochSize 1) (q : Fin m) :
    (loggingGMPDS m epochSize f).totalProbes Svec T q = ∑ j : Fin ℓ, epochSize j :=
  readPrefixCells_probes _ le_rfl _ _

private theorem loggingGMPDS_solves (m : ℕ) {ℓ : ℕ} (epochSize : Fin ℓ → ℕ)
    (f : EpochInput epochSize 1 → EpochInput epochSize 1 → Bool) :
    (loggingGMPDS m epochSize f).Solves f := by
  intro Svec T q
  set cells := ∑ j : Fin ℓ, epochSize j
  set D := loggingGMPDS m epochSize f
  dsimp only [D, loggingGMPDS]
  rw [DynamicGMPDS.finalMem_eq]
  rw [readPrefixCells_eval]
  have hmem_full : (fun c : Fin cells =>
      if c.1 < cells then (D.finalMem Svec T) c else ⟨0, Nat.two_pow_pos 1⟩) =
      D.finalMem Svec T := by
    funext c; simp [c.isLt]
  change f (Svec q) (fun i idx _ => _) = f (Svec q) T
  congr 1
  -- Show that `runInterval` of `D.scheme` writes `op.2 0` at `step` and leaves all other cells
  -- unchanged.
  have hrun_step (step : ℕ) (mem : Mem cells 1) (op : BlockUpdate 1) (c : Fin cells) :
      (((D.scheme Svec).step step op).run mem).2 c =
        if c.1 = step then ⟨(op.2 0).toNat, by cases op.2 0 <;> decide⟩ else mem c := by
    dsimp only [D, loggingGMPDS]
    split_ifs with hlt hceq
    · have hc : c = ⟨step, hlt⟩ := Fin.ext hceq
      subst hc
      change Function.update mem ⟨step, hlt⟩ _ ⟨step, hlt⟩ = _
      simp
    · have hc : c ≠ ⟨step, hlt⟩ := fun h => hceq (congrArg Fin.val h)
      change Function.update mem ⟨step, hlt⟩ _ c = mem c
      exact Function.update_of_ne hc _ _
    · omega
    · rfl
  have hrun_interval : ∀ (ops : List (BlockUpdate 1)) (t₀ : ℕ) (mem : Mem cells 1) (c : Fin cells),
      ((D.scheme Svec).runInterval t₀ mem ops).2 c =
        if h : t₀ ≤ c.1 ∧ c.1 < t₀ + ops.length then
          ⟨((ops.get ⟨c.1 - t₀, by omega⟩).2 0).toNat, by
            cases (ops.get ⟨c.1 - t₀, by omega⟩).2 0 <;> decide⟩
        else mem c := by
    intro ops
    induction ops with
    | nil =>
      intro t₀ mem c
      simp [IndexedScheme.runInterval]
    | cons op rest ih =>
      intro t₀ mem c
      change ((D.scheme Svec).runInterval (t₀ + 1) (((D.scheme Svec).step t₀ op).run mem).2 rest).2
        c = _
      rw [ih (t₀ + 1) _ c, hrun_step t₀ mem op c]
      by_cases h0 : c.1 = t₀
      · have hnot : ¬(t₀ + 1 ≤ c.1 ∧ c.1 < t₀ + 1 + rest.length) := by omega
        have hin : t₀ ≤ c.1 ∧ c.1 < t₀ + (op :: rest).length := by simp; omega
        rw [dite_eq_right hnot, ite_eq_left h0, dite_eq_left hin]
        have hsub : c.1 - t₀ = 0 := by omega
        simp [hsub]
      · by_cases hrest : t₀ + 1 ≤ c.1 ∧ c.1 < t₀ + 1 + rest.length
        · have hin : t₀ ≤ c.1 ∧ c.1 < t₀ + (op :: rest).length := by simp; omega
          rw [dite_eq_left hrest, dite_eq_left hin]
          have hidx : c.1 - t₀ = (c.1 - (t₀ + 1)) + 1 := by omega
          congr 1; simp [hidx]
        · have hnot : ¬(t₀ ≤ c.1 ∧ c.1 < t₀ + (op :: rest).length) := by simp; omega
          rw [dite_eq_right hrest, ite_eq_right h0, dite_eq_right hnot]
  have hsegStart_eq (s : ℕ) :
      IndexedScheme.segStart (epochSeg epochSize 1 T) 0 s =
        IndexedScheme.segStart (epochSeg epochSize 1 (fun _ _ _ => false)) 0 s := by
    dsimp only [IndexedScheme.segStart]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r < ℓ
    · rw [epochSeg_length _ _ _ hr, epochSeg_length _ _ _ hr]
    · rw [epochSeg_of_ge _ _ _ (not_lt.mp hr), epochSeg_of_ge _ _ _ (not_lt.mp hr)]
  have hsegStart_lt (i : Fin ℓ) (idx : Fin (epochSize i)) :
      IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 < cells := by
    have hi := i.isLt
    have hidx := idx.isLt
    have hsum_all : ∑ s ∈ Finset.range ℓ, (epochSeg epochSize 1 T s).length = cells := by
      dsimp only [cells]
      symm
      refine Finset.sum_bij (fun j _ => ℓ - 1 - j.1) ?_ ?_ ?_ ?_
      · intro j _; have := j.isLt; exact Finset.mem_range.mpr (by omega)
      · intro j₁ _ j₂ _ h; have := j₁.isLt; have := j₂.isLt; ext; omega
      · intro s hs
        have hsl : s < ℓ := Finset.mem_range.mp hs
        exact ⟨⟨ℓ - 1 - s, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro j _
        have hj := j.isLt
        rw [epochSeg_length _ _ _ (by omega)]
        congr 1; ext; dsimp only; omega
    have hle : IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) +
        (epochSeg epochSize 1 T (ℓ - 1 - i.1)).length ≤ cells := by
      rw [← hsum_all]
      dsimp only [IndexedScheme.segStart]
      rw [zero_add, ← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hlen : (epochSeg epochSize 1 T (ℓ - 1 - i.1)).length = epochSize i := by
      rw [epochSeg_length _ _ _ (by omega)]
      congr 1; ext; dsimp only; omega
    omega
  have hsegMem_at (s : ℕ) (hs : s ≤ ℓ) (i : Fin ℓ) (idx : Fin (epochSize i))
      (hsi : ℓ - 1 - i.1 < s) :
      ((D.scheme Svec).segMem (epochSeg epochSize 1 T) 0 (D.initMem Svec) s)
        ⟨IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1,
          hsegStart_lt i idx⟩ =
        ⟨(T i idx 0).toNat, by cases T i idx 0 <;> decide⟩ := by
    have hi := i.isLt
    have hidx := idx.isLt
    induction s with
    | zero => omega
    | succ r ih =>
      change ((D.scheme Svec).runInterval
        (IndexedScheme.segStart (epochSeg epochSize 1 T) 0 r)
        ((D.scheme Svec).segMem (epochSeg epochSize 1 T) 0 (D.initMem Svec) r)
        (epochSeg epochSize 1 T r)).2 _ = _
      rw [hrun_interval]
      by_cases hreq : r = ℓ - 1 - i.1
      · subst hreq
        have hlen : (epochSeg epochSize 1 T (ℓ - 1 - i.1)).length = epochSize i := by
          rw [epochSeg_length _ _ _ (by omega)]
          congr 1; ext; dsimp only; omega
        have hin : IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) ≤
            IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 ∧
            IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 <
            IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) +
              (epochSeg epochSize 1 T (ℓ - 1 - i.1)).length := by omega
        rw [dite_eq_left hin]
        have hget : (epochSeg epochSize 1 T (ℓ - 1 - i.1)).get
            ⟨IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 -
              IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1), by omega⟩ =
            (idx.1, T i idx) := by
          have hi_eq : (⟨ℓ - 1 - (ℓ - 1 - i.1), by omega⟩ : Fin ℓ) = i := by ext; dsimp only; omega
          simp only [epochSeg_of_lt _ _ _ (show ℓ - 1 - i.1 < ℓ by omega),
            List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
          have hsub : IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 -
              IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) = idx.1 := by omega
          have hcast : ∀ (j : Fin ℓ) (hj : j = i) (k : Fin (epochSize j)) (hk : k.1 = idx.1),
              (k.1, T j k) = (idx.1, T i idx) := by
            rintro j rfl k hk; cases Fin.ext hk; rfl
          exact hcast _ hi_eq _ (by simp [hsub])
        exact Fin.ext (congrArg (fun p : BlockUpdate 1 => (p.2 0).toNat) hget)
      · have hlt : ℓ - 1 - i.1 < r := by omega
        have hnot : ¬(IndexedScheme.segStart (epochSeg epochSize 1 T) 0 r ≤
            IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 ∧
            IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 <
            IndexedScheme.segStart (epochSeg epochSize 1 T) 0 r +
              (epochSeg epochSize 1 T r).length) := by
          intro h
          have hlen : (epochSeg epochSize 1 T (ℓ - 1 - i.1)).length = epochSize i := by
            rw [epochSeg_length _ _ _ (by omega)]
            congr 1; ext; dsimp only; omega
          have hstart_ge :
              IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + epochSize i ≤
                IndexedScheme.segStart (epochSeg epochSize 1 T) 0 r := by
            dsimp only [IndexedScheme.segStart]
            rw [zero_add, zero_add, ← hlen, ← Finset.sum_range_succ]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          omega
        rw [dite_eq_right hnot]
        exact ih (by omega) hlt
  funext i idx j0
  fin_cases j0
  dsimp only
  have hpos_eq :
      IndexedScheme.segStart (epochSeg epochSize 1 (fun _ _ _ => false)) 0 (ℓ - 1 - i.1) + idx.1 =
        IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1 := by
    rw [hsegStart_eq]
  have hlt := hsegStart_lt i idx
  have hlt' : IndexedScheme.segStart (epochSeg epochSize 1 (fun _ _ _ => false)) 0 (ℓ - 1 - i.1) +
      idx.1 < cells := hpos_eq ▸ hlt
  rw [dite_eq_left hlt']
  have hlt_c :
      (⟨IndexedScheme.segStart (epochSeg epochSize 1 (fun _ _ _ => false)) 0 (ℓ - 1 - i.1) + idx.1,
        hlt'⟩ : Fin cells).1 < cells := hlt'
  rw [ite_eq_left hlt_c]
  have hcell_eq :
      (⟨IndexedScheme.segStart (epochSeg epochSize 1 (fun _ _ _ => false)) 0 (ℓ - 1 - i.1) + idx.1,
        hlt'⟩ : Fin cells) =
      ⟨IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1, hlt⟩ :=
    Fin.ext hpos_eq
  rw [hcell_eq]
  have hval := hsegMem_at ℓ le_rfl i idx (by have := i.isLt; omega)
  change ((((D.scheme Svec).segMem (epochSeg epochSize 1 T) 0 (D.initMem Svec) ℓ)
    ⟨IndexedScheme.segStart (epochSeg epochSize 1 T) 0 (ℓ - 1 - i.1) + idx.1, hlt⟩).1 == 1) =
    T i idx 0
  rw [hval]
  cases T i idx 0 <;> rfl

/-- **Joint Non-Vacuity Witness for `thm_main_formal_finite` and `cor_multiphase_ip_lower_bound`**:
Constructs a concrete non-degenerate intended-domain instance (`m = 16`, `ℓ = 6`, geometric
`epochSize j = 2 ^ (12 * j + 12)`, `k = 1`, `w = 1`, `tu = 1`, `f = ipGMP`, genuine cell-probe
data structure `D = loggingGMPDS` solving `ipGMP`) satisfying ALL hypotheses of
`thm_main_formal_finite` simultaneously. -/
theorem thm_main_formal_nonvacuous :
    let m := 16
    let ℓ := 6
    let epochSize : Fin ℓ → ℕ := fun j => 2 ^ (12 * j.1 + 12)
    let cells := ∑ j : Fin ℓ, epochSize j
    let f := ipGMP (epochSize := epochSize)
    let μSEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
      fun _ => PMF.uniformOfFintype _
    let μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
      fun _ => PMF.uniformOfFintype _
    let C_hard : Fin ℓ → ℕ := fun j => epochSize j / 2
    ∃ (D : DynamicGMPDS m epochSize 1 cells 1),
      0 < m ∧ 6 ≤ ℓ ∧
      D.Solves f ∧ D.HasUpdateTime 1 ∧
      (∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) ≤ (cells : ℝ)) ∧
      (∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
        IsHardAtEpoch f i (μSEp i) (μTEp i) (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i)
          1 (1 / 2) (1 / 100) (C_hard i)) ∧
      (∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
        lyMsgBits cells 1
          (Nat.floor (8 * ((1 : ℝ) / 2 ^ 14) * ((1 * epochSize i : ℕ) : ℝ)) +
            1 * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j) ≤
          C_hard i) := by
  intro m ℓ epochSize cells f μSEp μTEp C_hard
  refine ⟨loggingGMPDS m epochSize f, by decide, by decide,
    loggingGMPDS_solves m epochSize f, loggingGMPDS_hasUpdateTime m epochSize f, ?_, ?_, ?_⟩
  · -- Average query time equals `cells`.
    have hpt (Svec : Fin m → EpochInput epochSize 1) (T : EpochInput epochSize 1) (q : Fin m) :
        ((loggingGMPDS m epochSize f).totalProbes Svec T q : ℝ) = (cells : ℝ) := by
      exact_mod_cast loggingGMPDS_totalProbes m epochSize f Svec T q
    simp_rw [hpt]
    have hinner : ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
        (PMF.pi μTEp T).toReal * (cells : ℝ) = (cells : ℝ) := by
      have hT (Svec : Fin m → EpochInput epochSize 1) :
          ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
              (PMF.pi μTEp T).toReal * (cells : ℝ) =
            (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal * (cells : ℝ) := by
        have hrew : ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
              (PMF.pi μTEp T).toReal * (cells : ℝ) =
            (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal * (cells : ℝ) *
              ∑ T, (PMF.pi μTEp T).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
        rw [hrew, sum_toReal, mul_one]
      simp_rw [hT, ← Finset.sum_mul, sum_toReal, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (m : ℝ) ≠ 0), one_mul]
  · -- Hardness on `[ℓ/3, 5ℓ/6]` via `lem_ip_hard`.
    intro i h1 h2
    refine lem_ip_hard i _ _ (by norm_num) (by norm_num) ?_ ?_
    · have hge : 12 ≤ epochSize i := by
        dsimp only [epochSize]
        have : 12 ≤ 12 * i.1 + 12 := by omega
        exact (by norm_num : 12 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by norm_num) this)
      have hge_r : (12 : ℝ) ≤ (epochSize i : ℝ) := by exact_mod_cast hge
      calc (2 : ℝ) ^ (-(epochSize i : ℝ))
          ≤ (2 : ℝ) ^ (-(12 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 1 / 100 := by norm_num
    · have hge : 16 ≤ epochSize i - C_hard i := by
        dsimp only [C_hard, epochSize]
        have h12 : 2 ^ 12 ≤ 2 ^ (12 * i.1 + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hreal : (8 : ℝ) ≤ ((epochSize i : ℝ) - (C_hard i : ℝ)) / 2 := by
        have hsub : C_hard i ≤ epochSize i := Nat.div_le_self _ _
        have hr : (16 : ℝ) ≤ (epochSize i : ℝ) - (C_hard i : ℝ) := by
          rw [← Nat.cast_sub hsub]; exact_mod_cast hge
        linarith
      calc (2 : ℝ) ^ (-(((epochSize i : ℝ) - (C_hard i : ℝ)) / 2))
          ≤ (2 : ℝ) ^ (-(8 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 1 / 100 := by norm_num
  · -- Message capacity `lyMsgBits cells 1 (⌊8 p S⌋ + S_cac) ≤ epochSize i / 2`.
    intro i h1 h2
    have hclog_le : Nat.clog 2 (cells + 1) ≤ 73 := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      dsimp only [cells, epochSize]; decide
    have hfloor_le : Nat.floor (8 * ((1 : ℝ) / 2 ^ 14) * ((1 * epochSize i : ℕ) : ℝ)) ≤
        epochSize i / 2048 := by
      have hdiv : (epochSize i : ℝ) / 2048 = ((epochSize i / 2048 : ℕ) : ℝ) := by
        have hdvd : 2048 ∣ epochSize i := by
          dsimp only [epochSize]
          have : 11 ≤ 12 * i.1 + 12 := by omega
          exact (show 2048 = 2 ^ 11 by norm_num) ▸ Nat.pow_dvd_pow 2 this
        rw [Nat.cast_div hdvd (by norm_num)]; norm_num
      have hEq : 8 * ((1 : ℝ) / 2 ^ 14) * ((1 * epochSize i : ℕ) : ℝ) =
          (epochSize i : ℝ) / 2048 := by push_cast; ring
      rw [hEq, hdiv, Nat.floor_natCast]
    have hScac_le : ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j ≤
        epochSize i / 2048 := by
      fin_cases i <;> dsimp only [epochSize, ℓ] at h1 h2 ⊢ <;> decide
    have hB_le : Nat.floor (8 * ((1 : ℝ) / 2 ^ 14) * ((1 * epochSize i : ℕ) : ℝ)) +
        1 * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j ≤
        epochSize i / 512 := by
      have hdiv_add : epochSize i / 2048 + epochSize i / 2048 ≤ epochSize i / 512 := by
        dsimp only [epochSize]
        have : 11 ≤ 12 * i.1 + 12 := by omega
        have heq : 12 * i.1 + 12 = (12 * i.1 + 1) + 11 := by omega
        rw [heq, pow_add]; omega
      omega
    have hep_ge : 512 ≤ epochSize i := by
      dsimp only [epochSize]
      exact (by norm_num : 512 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    dsimp only [C_hard]
    rw [lyMsgBits_eq]
    calc (Nat.floor (8 * ((1 : ℝ) / 2 ^ 14) * ((1 * epochSize i : ℕ) : ℝ)) +
            1 * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j) *
            (1 + Nat.clog 2 (cells + 1)) + 1
        ≤ (epochSize i / 512) * (1 + 73) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hB_le (Nat.add_le_add_left hclog_le 1)) 1
      _ ≤ epochSize i / 2 := by omega

end Papers.arxiv_2510_17717
