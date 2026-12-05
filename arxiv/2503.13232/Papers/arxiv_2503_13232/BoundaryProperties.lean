module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2503_13232.ScenariosAndNoInspect

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Properties of No-Inspection Boundaries and All-Inspection Boundaries

Formalizes Appendix A (`append:proofs_no_custs`, continuity, piecewise differentiability, strict
monotonicity, and `R → ∞` limit of `C_{I,0}^1`, `C_{I,0}^{2,3}`, and `C_{I,0}`), Section 4.2 and
Appendix B (`sec:all_custs`, `append:proofs_all_custs`, `C_{I,1}^3`, `C_{I,1}^{1,2}`, `C_{I,1}`,
and `sawtoothHeight`), and the Section 4.3 boundary curves `\widehat{C}_{B,0}^2` and `C_{J,0}^3`.

## Main declarations

- `costNoInspect1_continuousOn`, `costNoInspect1_hasDerivAt`,
  `costNoInspect1_not_differentiableAt`, `costNoInspect1_strictAntiOn`,
  `costNoInspect1_tendsto_zero`: Appendix A properties of `C_{I,0}^1(R)`.
- `costNoInspect23_continuousOn`, `costNoInspect23_differentiableAt`,
  `costNoInspect23_not_differentiableAt`, `costNoInspect23_strictMonoOn`: Appendix A properties of
  `C_{I,0}^{2,3}(R)`.
- `costNoInspect_continuousOn_and_differentiable`, `costNoInspect_not_differentiableAt`:
  Proposition 7 (`thm:no_toll`) regularity of `C_{I,0}(R)`.
- `costAllInspect3`, `costAllInspect12`, `costAllInspect`, `sawtoothHeight`: Section 4.2 / Table 2
  (`tab:HR_all_custs`) boundary curves for `P_I = 1` and sawtooth heights
  (`\eqref{eqn:toothheight}`).
- `costAllInspect3_hasDerivAt`, `costAllInspect_nonneg`,
  `costAllInspect12_nonneg_and_eq_zero_iff`, `costAllInspect12_eq_on_interval_and_strictAnti`,
  `costAllInspect12_sawtooth_and_discontinuous`, `costAllInspect_continuousAt_of_ne_breakpoint`:
  Section 4.2, Appendix B, and Proposition 8 (`thm:all_toll`) regularity of `C_{I,1}(R)`.
- `costNoBalkBound` (`\widehat{C}_{B,0}^2`), `costNoBlindJoin3` (`C_{J,0}^3`),
  `costNoBlindJoin3Paper` (uncorrected `c_w = 1` formula in `\eqref{eqn:defn_CJO}`), and
  `scenario3NoBlindJoinProp` (Section 4.3 Scenario 3 `P_J = 0` region proportion).

## Source correspondence

- `PriceofInfo.tex`, Sections 4.1–4.3 (`sec:no_custs`,
  `sec:all_custs`, `sec:somecusts`), Proposition 7 (`thm:no_toll`), Proposition 8 (`thm:all_toll`),
  Corollary 9 (`corol:bound_on_p*,1`), Proposition 10 (`prop:pI,0:class`), and Appendices A–B
  (`append:proofs_no_custs`, `append:proofs_all_custs`).

## Formalization Notes

- Proposition 10 (`prop:pI,0:class`, `\eqref{eqn:defn_CJO}`) omits a factor of `c_w` in the
  denominator of `C_{J,0}^3(R)`. `costNoBlindJoin3` uses the dimensionally sharp formula
  `(R * μ - c_w) * (2 * c_w - R * μ) / (c_w * μ)`, while `costNoBlindJoin3Paper` records the
  uncorrected expression `(R * μ - c_w) * (2 * c_w - R * μ) / μ`. See
  `Papers/arxiv_2503_13232/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

private lemma piecewise_naor_continuousOn {c_w mu : ℝ} (hcw : 0 < c_w) (hmu : 0 < mu)
    {f : ℝ → ℝ} {piece : ℕ → ℝ → ℝ}
    (hpiece : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ,
      (n : ℝ) * c_w / mu < R → R ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu → f R = piece n R)
    (hbp : ∀ x : ℕ, 2 ≤ x → f ((x : ℝ) * c_w / mu) = piece x ((x : ℝ) * c_w / mu))
    (hcont : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, c_w / mu < R → ContinuousAt (piece n) R) :
    ContinuousOn f (Set.Ioi (c_w / mu)) := by
  intro R0 hR0
  rw [Set.mem_Ioi] at hR0
  set n := naorThreshold mu R0 c_w
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hR0)
  obtain ⟨hlt, hle⟩ := (naorThreshold_eq_iff hcw hn1).1 rfl
  have hlo : (n : ℝ) * c_w / mu < R0 := (div_lt_iff₀ hmu).2 hlt
  have hhi : R0 ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu := (le_div_iff₀ hmu).2 hle
  by_cases hstrict : R0 < ((n + 1 : ℕ) : ℝ) * c_w / mu
  · have hopen : Set.Ioo ((n : ℝ) * c_w / mu) (((n + 1 : ℕ) : ℝ) * c_w / mu) ∈ nhds R0 :=
      Ioo_mem_nhds hlo hstrict
    have heq_on : Set.EqOn f (piece n)
        (Set.Ioo ((n : ℝ) * c_w / mu) (((n + 1 : ℕ) : ℝ) * c_w / mu)) :=
      fun R hR ↦ hpiece n hn1 R hR.1 hR.2.le
    exact ((hcont n hn1 R0 hR0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hopen heq_on)).continuousWithinAt
  · have hR0_eq : R0 = ((n + 1 : ℕ) : ℝ) * c_w / mu := le_antisymm hhi (not_lt.mp hstrict)
    set x := n + 1
    have hleft_eq : Set.EqOn f (piece n) (Set.Ioc ((n : ℝ) * c_w / mu) R0) :=
      fun R hR ↦ hpiece n hn1 R hR.1 (hR0_eq ▸ hR.2)
    have hright_eq : Set.EqOn f (piece x) (Set.Ioo R0 (((x + 1 : ℕ) : ℝ) * c_w / mu)) := by
      intro R hR
      exact hpiece x (by omega) R (hR0_eq ▸ hR.1) hR.2.le
    have hval_eq : f R0 = piece x R0 := by
      rw [hR0_eq]; exact hbp x (by omega)
    have hleft_tend : Filter.Tendsto f (nhdsWithin R0 (Set.Iic R0)) (nhds (f R0)) := by
      have hmem : Set.Ioc ((n : ℝ) * c_w / mu) R0 ∈ nhdsWithin R0 (Set.Iic R0) :=
        Ioc_mem_nhdsLE hlo
      have hlin : Filter.Tendsto (piece n) (nhdsWithin R0 (Set.Iic R0)) (nhds (piece n R0)) :=
        (hcont n hn1 R0 hR0).continuousWithinAt
      rw [← hpiece n hn1 R0 hlo hhi] at hlin
      exact hlin.congr' (Filter.eventuallyEq_of_mem hmem fun R hR ↦ (hleft_eq hR).symm)
    have hright_tend : Filter.Tendsto f (nhdsWithin R0 (Set.Ici R0)) (nhds (f R0)) := by
      have hlt_x : R0 < ((x + 1 : ℕ) : ℝ) * c_w / mu := by
        rw [hR0_eq]
        refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ hcw) hmu
        exact_mod_cast Nat.lt_succ_self x
      have hmem : Set.Ico R0 (((x + 1 : ℕ) : ℝ) * c_w / mu) ∈ nhdsWithin R0 (Set.Ici R0) :=
        Ico_mem_nhdsGE hlt_x
      have hlin : Filter.Tendsto (piece x) (nhdsWithin R0 (Set.Ici R0)) (nhds (piece x R0)) :=
        (hcont x (by omega) R0 hR0).continuousWithinAt
      rw [← hval_eq] at hlin
      refine hlin.congr' (Filter.eventuallyEq_of_mem hmem fun R hR ↦ ?_)
      rcases eq_or_lt_of_le hR.1 with rfl | hgt
      · exact hval_eq.symm
      · exact (hright_eq ⟨hgt, hR.2⟩).symm
    exact (continuousAt_iff_continuous_left_right.2 ⟨hleft_tend, hright_tend⟩).continuousWithinAt

private lemma piecewise_strictMono_Ioi {step : ℝ} (hstep : 0 < step) {f : ℝ → ℝ}
    (hmono : ∀ k : ℕ, 1 ≤ k →
      StrictMonoOn f (Set.Ioc ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step)))
    (hbp : ∀ k : ℕ, 2 ≤ k →
      StrictMonoOn f (Set.Icc ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step))) :
    StrictMonoOn f (Set.Ioi step) := by
  have hfloor : ∀ R : ℝ, step < R → ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) * step < R ∧ R ≤ ((k + 1 : ℕ) : ℝ) * step := by
    intro R hR
    set k := Nat.ceil (R / step) - 1
    have h1 : 1 < R / step := (one_lt_div hstep).2 hR
    have hceil : 2 ≤ Nat.ceil (R / step) := by
      by_contra hlt
      push Not at hlt
      have : R / step ≤ (1 : ℕ) := Nat.ceil_le.1 (Nat.le_of_lt_succ hlt)
      linarith
    have hk1 : 1 ≤ k := by omega
    have hce : Nat.ceil (R / step) = k + 1 := by omega
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)] at hce
    refine ⟨k, hk1, (lt_div_iff₀ hstep).1 (by simpa using hce.1), (div_le_iff₀ hstep).1 hce.2⟩
  have hind : ∀ d : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ a b : ℝ,
      (k : ℝ) * step < a → a < b → b ≤ ((k + d + 1 : ℕ) : ℝ) * step → f a < f b := by
    intro d
    induction d with
    | zero =>
      intro k hk a b ha hab hb
      exact hmono k hk ⟨ha, le_trans hab.le hb⟩ ⟨lt_trans ha hab, hb⟩ hab
    | succ d ih =>
      intro k hk a b ha hab hb
      by_cases hb' : b ≤ ((k + d + 1 : ℕ) : ℝ) * step
      · exact ih k hk a b ha hab hb'
      · have hgt : ((k + d + 1 : ℕ) : ℝ) * step < b := not_le.mp hb'
        set M := ((k + d + 1 : ℕ) : ℝ) * step
        have hfb : f M < f b := by
          have hb_le : b ≤ (((k + d + 1) + 1 : ℕ) : ℝ) * step := by
            convert hb using 2
          exact hbp (k + d + 1) (by omega) ⟨le_rfl, by
            refine mul_le_mul_of_nonneg_right ?_ hstep.le
            exact_mod_cast Nat.le_succ _⟩ ⟨hgt.le, hb_le⟩ hgt
        by_cases ha_lt : a < M
        · exact lt_trans (ih k hk a M ha ha_lt le_rfl) hfb
        · have ha_ge : M ≤ a := not_lt.mp ha_lt
          have hb_le : b ≤ (((k + d + 1) + 1 : ℕ) : ℝ) * step := by
            convert hb using 2
          exact hbp (k + d + 1) (by omega) ⟨ha_ge, le_trans hab.le hb_le⟩
            ⟨le_trans ha_ge hab.le, hb_le⟩ hab
  intro a ha b hb hab
  obtain ⟨k1, hk1, ha1, ha2⟩ := hfloor a ha
  obtain ⟨k2, hk2, hb1, hb2⟩ := hfloor b hb
  have hk_le : k1 ≤ k2 := by
    by_contra hlt
    push Not at hlt
    have hstep1 : ((k2 + 1 : ℕ) : ℝ) ≤ (k1 : ℝ) := Nat.cast_le.mpr hlt
    have hmul := mul_le_mul_of_nonneg_right hstep1 hstep.le
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_le
  exact hind d k1 hk1 a b ha1 hab hb2

private lemma piecewise_strictAnti_Ioi {step : ℝ} (hstep : 0 < step) {f : ℝ → ℝ}
    (hanti : ∀ k : ℕ, 1 ≤ k →
      StrictAntiOn f (Set.Ioc ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step)))
    (hbp : ∀ k : ℕ, 2 ≤ k →
      StrictAntiOn f (Set.Icc ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step))) :
    StrictAntiOn f (Set.Ioi step) := by
  have hm := piecewise_strictMono_Ioi hstep (f := fun x ↦ -f x)
    (fun k hk x hx y hy hxy ↦ neg_lt_neg (hanti k hk hx hy hxy))
    (fun k hk x hx y hy hxy ↦ neg_lt_neg (hbp k hk hx hy hxy))
  intro a ha b hb hab
  exact neg_lt_neg_iff.mp (hm ha hb hab)

lemma costNoInspect1_eq_on_interval {lam mu c_w : ℝ} (hcw : 0 < c_w) (hmu : 0 < mu)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hlo : (n : ℝ) * c_w / mu < R) (hhi : R ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu) :
    costNoInspect1 lam mu R c_w =
      (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R) := by
  have hth : naorThreshold mu R c_w = n :=
    (naorThreshold_eq_iff hcw hn).2 ⟨(div_lt_iff₀ hmu).1 hlo, (le_div_iff₀ hmu).1 hhi⟩
  rw [costNoInspect1_def, trafficIntensity_apply, hth]

lemma costNoInspect1_breakpoint_eq {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) {x : ℕ} (hx : 2 ≤ x) :
    costNoInspect1 lam mu ((x : ℝ) * c_w / mu) c_w =
      (lam / mu) ^ x * (c_w * (x : ℝ) / mu + c_w / (mu - lam) - (x : ℝ) * c_w / mu) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hlo : ((x - 1 : ℕ) : ℝ) * c_w / mu < (x : ℝ) * c_w / mu := by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ hcw) hmu
    exact_mod_cast (by omega : x - 1 < x)
  have hhi : (x : ℝ) * c_w / mu ≤ ((x - 1 + 1 : ℕ) : ℝ) * c_w / mu := by
    rw [show x - 1 + 1 = x by omega]
  rw [costNoInspect1_eq_on_interval hcw hmu (by omega : 1 ≤ x - 1) hlo hhi]
  have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ x)]
  rw [hcast]
  have hpow : (lam / mu) ^ x = (lam / mu) ^ (x - 1) * (lam / mu) := by
    have hx1 : x = (x - 1) + 1 := by omega
    conv_lhs => rw [hx1, pow_succ]
  rw [hpow]
  have hid : c_w * ((x : ℝ) - 1) / mu + c_w / (mu - lam) - (x : ℝ) * c_w / mu =
      (lam / mu) * (c_w * (x : ℝ) / mu + c_w / (mu - lam) - (x : ℝ) * c_w / mu) := by
    field_simp [hmu.ne', hml.ne']
    ring
  rw [hid]
  ring

/-- `C_{I,0}^1(R)` is continuous on `(c_w / μ, ∞)` (Appendix A). -/
theorem costNoInspect1_continuousOn {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) :
    ContinuousOn (fun R ↦ costNoInspect1 lam mu R c_w) (Set.Ioi (c_w / mu)) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  exact piecewise_naor_continuousOn hcw hmu
    (fun n hn R hlo hhi ↦ costNoInspect1_eq_on_interval hcw hmu hn hlo hhi)
    (fun x hx ↦ costNoInspect1_breakpoint_eq hlam hlmu hcw hx)
    (fun n _ R _ ↦ by fun_prop)

/-- `C_{I,0}^1(R)` is differentiable with derivative `-ρ ^ (n_e)` away from breakpoints
`x * c_w / μ` (`x ≥ 2`, Appendix A). -/
lemma costNoInspect1_hasDerivAt {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) {R : ℝ} (hR : c_w / mu < R)
    (hnb : ∀ x : ℕ, 2 ≤ x → R ≠ (x : ℝ) * c_w / mu) :
    HasDerivAt (fun r ↦ costNoInspect1 lam mu r c_w)
      (-(lam / mu) ^ naorThreshold mu R c_w) R := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  set n := naorThreshold mu R c_w
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hR)
  obtain ⟨hlt, hle⟩ := (naorThreshold_eq_iff hcw hn1).1 rfl
  have hlo : (n : ℝ) * c_w / mu < R := (div_lt_iff₀ hmu).2 hlt
  have hhi : R < ((n + 1 : ℕ) : ℝ) * c_w / mu :=
    lt_of_le_of_ne ((le_div_iff₀ hmu).2 hle) (hnb (n + 1) (by omega))
  have hopen : Set.Ioo ((n : ℝ) * c_w / mu) (((n + 1 : ℕ) : ℝ) * c_w / mu) ∈ nhds R :=
    Ioo_mem_nhds hlo hhi
  have heq : (fun r ↦ costNoInspect1 lam mu r c_w) =ᶠ[nhds R]
      (fun r ↦ (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - r)) :=
    Filter.eventuallyEq_of_mem hopen fun r hr ↦
      costNoInspect1_eq_on_interval hcw hmu hn1 hr.1 hr.2.le
  have hderiv : HasDerivAt
      (fun r ↦ (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - r))
      ((lam / mu) ^ n * (0 - 1)) R :=
    HasDerivAt.const_mul _
      (HasDerivAt.sub (hasDerivAt_const R (c_w * (n : ℝ) / mu + c_w / (mu - lam)))
        (hasDerivAt_id R))
  rw [zero_sub, mul_neg_one] at hderiv
  exact hderiv.congr_of_eventuallyEq heq

/-- `C_{I,0}^1(R)` is strictly decreasing on `(c_w / μ, ∞)` (Appendix A). -/
lemma costNoInspect1_strictAntiOn {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) :
    StrictAntiOn (fun R ↦ costNoInspect1 lam mu R c_w) (Set.Ioi (c_w / mu)) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hstep : 0 < c_w / mu := div_pos hcw hmu
  have hr_pos : 0 < lam / mu := div_pos hlam hmu
  have hmul_div : ∀ k : ℕ, (k : ℝ) * (c_w / mu) = (k : ℝ) * c_w / mu := fun k ↦ by ring
  refine piecewise_strictAnti_Ioi hstep (fun k hk R1 hR1 R2 hR2 h12 ↦ ?_)
    (fun k hk R1 hR1 R2 hR2 h12 ↦ ?_)
  · rw [hmul_div k, hmul_div (k + 1)] at hR1 hR2
    rw [costNoInspect1_eq_on_interval hcw hmu hk hR1.1 hR1.2,
      costNoInspect1_eq_on_interval hcw hmu hk hR2.1 hR2.2]
    exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hr_pos k)
  · rw [hmul_div k, hmul_div (k + 1)] at hR1 hR2
    have heq1 : costNoInspect1 lam mu R1 c_w =
        (lam / mu) ^ k * (c_w * (k : ℝ) / mu + c_w / (mu - lam) - R1) := by
      rcases eq_or_lt_of_le hR1.1 with rfl | hlt
      · exact costNoInspect1_breakpoint_eq hlam hlmu hcw hk
      · exact costNoInspect1_eq_on_interval hcw hmu (by omega) hlt hR1.2
    have heq2 : costNoInspect1 lam mu R2 c_w =
        (lam / mu) ^ k * (c_w * (k : ℝ) / mu + c_w / (mu - lam) - R2) :=
      costNoInspect1_eq_on_interval hcw hmu (by omega) (lt_of_le_of_lt hR1.1 h12) hR2.2
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hr_pos k)

private lemma tendsto_naorThreshold_atTop {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w) :
    Filter.Tendsto (fun R ↦ naorThreshold mu R c_w) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  refine ⟨((N + 1 : ℕ) : ℝ) * c_w / mu + 1, fun R hR ↦ ?_⟩
  rw [naorThreshold_def]
  have h1 : ((N + 1 : ℕ) : ℝ) < R * mu / c_w := by
    rw [lt_div_iff₀ hcw, ← div_lt_iff₀ hmu]
    linarith
  have h2 : N + 1 ≤ Nat.ceil (R * mu / c_w) := by
    by_contra hlt
    push Not at hlt
    have hle : Nat.ceil (R * mu / c_w) ≤ N := Nat.le_of_lt_succ hlt
    have : R * mu / c_w ≤ (N : ℝ) := Nat.ceil_le.1 hle
    have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
    linarith
  omega

/-- `C_{I,0}^1(R) → 0` as `R → ∞` (Appendix A). -/
lemma costNoInspect1_tendsto_zero {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) :
    Filter.Tendsto (fun R ↦ costNoInspect1 lam mu R c_w) Filter.atTop (nhds 0) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ (lam / mu) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have htend_scaled : Filter.Tendsto
      (fun R ↦ (lam / mu) ^ naorThreshold mu R c_w * (c_w / (mu - lam)))
      Filter.atTop (nhds 0) := by
    have hcomp := (htend_pow.mul_const (c_w / (mu - lam))).comp
      (tendsto_naorThreshold_atTop hmu hcw)
    simpa [zero_mul, Function.comp_def] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_scaled ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨c_w / mu + 1, fun R hR ↦ ?_⟩
    have hp : IsValidBaseParams lam mu R c_w :=
      isValidBaseParams_iff.mpr
        ⟨hlam, hlmu, hcw, (div_lt_iff₀ hmu).1 (by linarith [div_pos hcw hmu])⟩
    exact (costNoInspect_pos hp).1.le
  · rw [Filter.eventually_atTop]
    refine ⟨c_w / mu + 1, fun R hR ↦ ?_⟩
    have hR_lt : c_w / mu < R := by linarith [div_pos hcw hmu]
    have hn := naorThreshold_mul_lt hcw ((div_lt_iff₀ hmu).1 hR_lt)
    have hlt : c_w * (naorThreshold mu R c_w : ℝ) / mu < R :=
      (div_lt_iff₀ hmu).2 (by linarith)
    rw [costNoInspect1_def, trafficIntensity_apply]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 _)

lemma costNoInspect23_eq_on_interval {mu c_w : ℝ} (hcw : 0 < c_w) (hmu : 0 < mu)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hlo : (n : ℝ) * c_w / mu < R) (hhi : R ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu) :
    costNoInspect23 mu R c_w = (n : ℝ) * c_w / mu * (1 - c_w / (R * mu)) ^ n := by
  have hth : naorThreshold mu R c_w = n :=
    (naorThreshold_eq_iff hcw hn).2 ⟨(div_lt_iff₀ hmu).1 hlo, (le_div_iff₀ hmu).1 hhi⟩
  rw [costNoInspect23_def, hth]

lemma costNoInspect23_breakpoint_eq {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w)
    {x : ℕ} (hx : 2 ≤ x) :
    costNoInspect23 mu ((x : ℝ) * c_w / mu) c_w =
      (x : ℝ) * c_w / mu * (1 - c_w / (((x : ℝ) * c_w / mu) * mu)) ^ x := by
  have hlo : ((x - 1 : ℕ) : ℝ) * c_w / mu < (x : ℝ) * c_w / mu := by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ hcw) hmu
    exact_mod_cast (by omega : x - 1 < x)
  have hhi : (x : ℝ) * c_w / mu ≤ ((x - 1 + 1 : ℕ) : ℝ) * c_w / mu := by
    rw [show x - 1 + 1 = x by omega]
  rw [costNoInspect23_eq_on_interval hcw hmu (by omega : 1 ≤ x - 1) hlo hhi]
  have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have harg : 1 - c_w / ((x : ℝ) * c_w / mu * mu) = ((x : ℝ) - 1) / (x : ℝ) := by
    field_simp [hmu.ne', hcw.ne', hx_ne]
  have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ x)]
  set q := ((x : ℝ) - 1) / (x : ℝ)
  have hpow : q ^ x = q ^ (x - 1) * q := by
    have hx1 : x = (x - 1) + 1 := by omega
    conv_lhs => rw [hx1, pow_succ]
  rw [harg, hcast, hpow]
  change ((x : ℝ) - 1) * c_w / mu * (((x : ℝ) - 1) / (x : ℝ)) ^ (x - 1) =
    (x : ℝ) * c_w / mu * ((((x : ℝ) - 1) / (x : ℝ)) ^ (x - 1) * (((x : ℝ) - 1) / (x : ℝ)))
  field_simp [hx_ne, hmu.ne']

/-- `C_{I,0}^{2,3}(R)` is continuous on `(c_w / μ, ∞)` (Appendix A). -/
theorem costNoInspect23_continuousOn {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w) :
    ContinuousOn (fun R ↦ costNoInspect23 mu R c_w) (Set.Ioi (c_w / mu)) :=
  piecewise_naor_continuousOn hcw hmu
    (fun n hn R hlo hhi ↦ costNoInspect23_eq_on_interval hcw hmu hn hlo hhi)
    (fun x hx ↦ costNoInspect23_breakpoint_eq hmu hcw hx)
    (fun n _ R hR ↦ by
      have hR_ne : R * mu ≠ 0 := (mul_pos (lt_trans (div_pos hcw hmu) hR) hmu).ne'
      fun_prop (disch := exact hR_ne))

/-- `C_{I,0}^{2,3}(R)` is differentiable away from breakpoints `x * c_w / μ` (`x ≥ 2`,
Appendix A). -/
lemma costNoInspect23_differentiableAt {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w)
    {R : ℝ} (hR : c_w / mu < R) (hnb : ∀ x : ℕ, 2 ≤ x → R ≠ (x : ℝ) * c_w / mu) :
    DifferentiableAt ℝ (fun r ↦ costNoInspect23 mu r c_w) R := by
  set n := naorThreshold mu R c_w
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hR)
  obtain ⟨hlt, hle⟩ := (naorThreshold_eq_iff hcw hn1).1 rfl
  have hlo : (n : ℝ) * c_w / mu < R := (div_lt_iff₀ hmu).2 hlt
  have hhi : R < ((n + 1 : ℕ) : ℝ) * c_w / mu :=
    lt_of_le_of_ne ((le_div_iff₀ hmu).2 hle) (hnb (n + 1) (by omega))
  have hopen : Set.Ioo ((n : ℝ) * c_w / mu) (((n + 1 : ℕ) : ℝ) * c_w / mu) ∈ nhds R :=
    Ioo_mem_nhds hlo hhi
  have heq : (fun r ↦ costNoInspect23 mu r c_w) =ᶠ[nhds R]
      (fun r ↦ (n : ℝ) * c_w / mu * (1 - c_w / (r * mu)) ^ n) :=
    Filter.eventuallyEq_of_mem hopen fun r hr ↦
      costNoInspect23_eq_on_interval hcw hmu hn1 hr.1 hr.2.le
  have hR_pos : 0 < R := lt_trans (div_pos hcw hmu) hR
  have hdiff : DifferentiableAt ℝ (fun r ↦ (n : ℝ) * c_w / mu * (1 - c_w / (r * mu)) ^ n) R := by
    fun_prop (disch := exact (mul_pos hR_pos hmu).ne')
  exact hdiff.congr_of_eventuallyEq heq

/-- `C_{I,0}^{2,3}(R)` is strictly increasing on `(c_w / μ, ∞)` (Appendix A). -/
lemma costNoInspect23_strictMonoOn {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w) :
    StrictMonoOn (fun R ↦ costNoInspect23 mu R c_w) (Set.Ioi (c_w / mu)) := by
  have hstep : 0 < c_w / mu := div_pos hcw hmu
  have hmul_div : ∀ k : ℕ, (k : ℝ) * (c_w / mu) = (k : ℝ) * c_w / mu := fun k ↦ by ring
  have hpiece : ∀ k : ℕ, 1 ≤ k → ∀ R1 R2 : ℝ,
      (k : ℝ) * c_w / mu ≤ R1 → R1 < R2 → R1 > 0 →
      (k : ℝ) * c_w / mu * (1 - c_w / (R1 * mu)) ^ k <
        (k : ℝ) * c_w / mu * (1 - c_w / (R2 * mu)) ^ k := by
    intro k hk R1 R2 hlo h12 hR1_pos
    have hR2_pos : 0 < R2 := lt_trans hR1_pos h12
    have hdiv : c_w / (R2 * mu) < c_w / (R1 * mu) :=
      div_lt_div_of_pos_left hcw (mul_pos hR1_pos hmu) (mul_lt_mul_of_pos_right h12 hmu)
    have hbase : 1 - c_w / (R1 * mu) < 1 - c_w / (R2 * mu) := sub_lt_sub_left hdiv 1
    have hbase_nonneg : 0 ≤ 1 - c_w / (R1 * mu) := by
      rw [sub_nonneg, div_le_one (mul_pos hR1_pos hmu)]
      have h1 : c_w ≤ (k : ℝ) * c_w := le_mul_of_one_le_left hcw.le (by exact_mod_cast hk)
      have h2 : (k : ℝ) * c_w ≤ R1 * mu := (div_le_iff₀ hmu).1 hlo
      linarith
    have hpow := pow_lt_pow_left₀ hbase hbase_nonneg (by omega : k ≠ 0)
    have hcoef_pos : 0 < (k : ℝ) * c_w / mu :=
      div_pos (mul_pos (by exact_mod_cast (by omega : 0 < k)) hcw) hmu
    exact mul_lt_mul_of_pos_left hpow hcoef_pos
  refine piecewise_strictMono_Ioi hstep (fun k hk R1 hR1 R2 hR2 h12 ↦ ?_)
    (fun k hk R1 hR1 R2 hR2 h12 ↦ ?_)
  · rw [hmul_div k, hmul_div (k + 1)] at hR1 hR2
    rw [costNoInspect23_eq_on_interval hcw hmu hk hR1.1 hR1.2,
      costNoInspect23_eq_on_interval hcw hmu hk hR2.1 hR2.2]
    have hR1_pos : 0 < R1 := lt_of_le_of_lt
      (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hcw.le) hmu.le) hR1.1
    exact hpiece k hk R1 R2 hR1.1.le h12 hR1_pos
  · rw [hmul_div k, hmul_div (k + 1)] at hR1 hR2
    have heq1 : costNoInspect23 mu R1 c_w =
        (k : ℝ) * c_w / mu * (1 - c_w / (R1 * mu)) ^ k := by
      rcases eq_or_lt_of_le hR1.1 with rfl | hlt
      · exact costNoInspect23_breakpoint_eq hmu hcw hk
      · exact costNoInspect23_eq_on_interval hcw hmu (by omega) hlt hR1.2
    have heq2 : costNoInspect23 mu R2 c_w =
        (k : ℝ) * c_w / mu * (1 - c_w / (R2 * mu)) ^ k :=
      costNoInspect23_eq_on_interval hcw hmu (by omega) (lt_of_le_of_lt hR1.1 h12) hR2.2
    rw [heq1, heq2]
    have hR1_pos : 0 < R1 := lt_of_lt_of_le
      (div_pos (mul_pos (by exact_mod_cast (by omega : 0 < k)) hcw) hmu) hR1.1
    exact hpiece k (by omega) R1 R2 hR1.1 h12 hR1_pos

/-- `C_{I,0}(R)` is continuous on `(c_w / μ, ∞)` and differentiable away from `c_w / (μ - λ)` and
`x * c_w / μ` (`x ≥ 2`, Proposition 7, `thm:no_toll`). -/
theorem costNoInspect_continuousOn_and_differentiable {lam mu c_w : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) :
    ContinuousOn (fun R ↦ costNoInspect lam mu R c_w) (Set.Ioi (c_w / mu)) ∧
      ∀ R : ℝ, c_w / mu < R → R ≠ c_w / (mu - lam) →
        (∀ x : ℕ, 2 ≤ x → R ≠ (x : ℝ) * c_w / mu) →
        DifferentiableAt ℝ (fun r ↦ costNoInspect lam mu r c_w) R := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hcont23 := costNoInspect23_continuousOn hmu hcw
  have hcont1 := costNoInspect1_continuousOn hlam hlmu hcw
  have hag := costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw
  have hB_gt : c_w / mu < c_w / (mu - lam) := by
    have hdiff : c_w / (mu - lam) - c_w / mu = lam * c_w / (mu * (mu - lam)) := by
      field_simp [hmu.ne', hml.ne']; ring
    linarith [div_pos (mul_pos hlam hcw) (mul_pos hmu hml)]
  refine ⟨fun R0 hR0 ↦ ?_, fun R hR hne_B hnb ↦ ?_⟩
  · rw [Set.mem_Ioi] at hR0
    by_cases hlt : R0 < c_w / (mu - lam)
    · have hopen : Set.Iio (c_w / (mu - lam)) ∈ nhds R0 := Iio_mem_nhds hlt
      have heq : Set.EqOn (fun R ↦ costNoInspect lam mu R c_w) (fun R ↦ costNoInspect23 mu R c_w)
          (Set.Iio (c_w / (mu - lam))) := fun R hR ↦ by
        dsimp only; rw [costNoInspect_def, ite_eq_left hR.le]
      exact ((hcont23 R0 hR0).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds (Filter.eventuallyEq_of_mem hopen heq))
        (by rw [costNoInspect_def, ite_eq_left hlt.le]))
    · by_cases hgt : c_w / (mu - lam) < R0
      · have hopen : Set.Ioi (c_w / (mu - lam)) ∈ nhds R0 := Ioi_mem_nhds hgt
        have heq : Set.EqOn (fun R ↦ costNoInspect lam mu R c_w)
            (fun R ↦ costNoInspect1 lam mu R c_w) (Set.Ioi (c_w / (mu - lam))) := fun R hR ↦ by
          dsimp only; rw [costNoInspect_def, ite_eq_right (not_le.mpr hR)]
        exact ((hcont1 R0 hR0).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_eventually_nhds (Filter.eventuallyEq_of_mem hopen heq))
          (by rw [costNoInspect_def, ite_eq_right (not_le.mpr hgt)]))
      · have hR0_eq : R0 = c_w / (mu - lam) := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hR0_eq
        have hleft_eq : Set.EqOn (fun R ↦ costNoInspect lam mu R c_w)
            (fun R ↦ costNoInspect23 mu R c_w) (Set.Iic (c_w / (mu - lam))) := fun R hR ↦ by
          dsimp only; rw [costNoInspect_def, ite_eq_left (Set.mem_Iic.mp hR)]
        have hright_eq : Set.EqOn (fun R ↦ costNoInspect lam mu R c_w)
            (fun R ↦ costNoInspect1 lam mu R c_w) (Set.Ici (c_w / (mu - lam))) := fun R hR ↦ by
          dsimp only
          rw [costNoInspect_def]
          split_ifs with hle
          · have : R = c_w / (mu - lam) := le_antisymm hle hR
            subst this; exact hag.symm
          · rfl
        have h23_at : ContinuousAt (fun R ↦ costNoInspect23 mu R c_w) (c_w / (mu - lam)) :=
          hcont23.continuousAt (Ioi_mem_nhds hB_gt)
        have h1_at : ContinuousAt (fun R ↦ costNoInspect1 lam mu R c_w) (c_w / (mu - lam)) :=
          hcont1.continuousAt (Ioi_mem_nhds hB_gt)
        have hleft : Filter.Tendsto (fun R ↦ costNoInspect lam mu R c_w)
            (nhdsWithin (c_w / (mu - lam)) (Set.Iic (c_w / (mu - lam))))
            (nhds (costNoInspect lam mu (c_w / (mu - lam)) c_w)) := by
          have heq0 : costNoInspect lam mu (c_w / (mu - lam)) c_w =
              costNoInspect23 mu (c_w / (mu - lam)) c_w := by
            rw [costNoInspect_def, ite_eq_left le_rfl]
          rw [heq0]
          exact h23_at.continuousWithinAt.congr'
            (eventually_nhdsWithin_of_forall fun R hR ↦ (hleft_eq hR).symm)
        have hright : Filter.Tendsto (fun R ↦ costNoInspect lam mu R c_w)
            (nhdsWithin (c_w / (mu - lam)) (Set.Ici (c_w / (mu - lam))))
            (nhds (costNoInspect lam mu (c_w / (mu - lam)) c_w)) := by
          have heq0 : costNoInspect lam mu (c_w / (mu - lam)) c_w =
              costNoInspect1 lam mu (c_w / (mu - lam)) c_w := by
            rw [costNoInspect_def, ite_eq_left le_rfl, hag]
          rw [heq0]
          exact h1_at.continuousWithinAt.congr'
            (eventually_nhdsWithin_of_forall fun R hR ↦ (hright_eq hR).symm)
        exact (continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩).continuousWithinAt
  · by_cases hlt : R < c_w / (mu - lam)
    · have hopen : Set.Iio (c_w / (mu - lam)) ∈ nhds R := Iio_mem_nhds hlt
      have heq : (fun r ↦ costNoInspect lam mu r c_w) =ᶠ[nhds R]
          (fun r ↦ costNoInspect23 mu r c_w) :=
        Filter.eventuallyEq_of_mem hopen fun r hr ↦ by
          rw [costNoInspect_def, ite_eq_left (Set.mem_Iio.mp hr).le]
      exact (costNoInspect23_differentiableAt hmu hcw hR hnb).congr_of_eventuallyEq heq
    · have hgt : c_w / (mu - lam) < R := lt_of_le_of_ne (not_lt.mp hlt) hne_B.symm
      have hopen : Set.Ioi (c_w / (mu - lam)) ∈ nhds R := Ioi_mem_nhds hgt
      have heq : (fun r ↦ costNoInspect lam mu r c_w) =ᶠ[nhds R]
          (fun r ↦ costNoInspect1 lam mu r c_w) :=
        Filter.eventuallyEq_of_mem hopen fun r hr ↦ by
          rw [costNoInspect_def, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hr))]
      exact (costNoInspect1_hasDerivAt hlam hlmu hcw hR hnb).differentiableAt.congr_of_eventuallyEq
        heq

private lemma not_differentiableAt_of_hasDerivWithinAt_ne {f : ℝ → ℝ} {x dL dR : ℝ}
    (hL : HasDerivWithinAt f dL (Set.Iic x) x)
    (hR : HasDerivWithinAt f dR (Set.Ici x) x) (hne : dL ≠ dR) :
    ¬ DifferentiableAt ℝ f x := by
  intro hdiff
  have h1 : deriv f x = dL :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic x)).derivWithin
      (uniqueDiffWithinAt_Iic x)).symm.trans (hL.derivWithin (uniqueDiffWithinAt_Iic x))
  have h2 : deriv f x = dR :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici x)).derivWithin
      (uniqueDiffWithinAt_Ici x)).symm.trans (hR.derivWithin (uniqueDiffWithinAt_Ici x))
  exact hne (h1.symm.trans h2)

private lemma step_lt_succ_div {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w) (k : ℕ) :
    (k : ℝ) * c_w / mu < ((k + 1 : ℕ) : ℝ) * c_w / mu :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hcw) hmu

private lemma costNoInspect1_piece_hasDerivAt (lam mu c_w : ℝ) (n : ℕ) (R : ℝ) :
    HasDerivAt (fun r ↦ (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - r))
      (-(lam / mu) ^ n) R := by
  have h : HasDerivAt (fun r ↦ (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - r))
      ((lam / mu) ^ n * (0 - 1)) R :=
    HasDerivAt.const_mul _
      (HasDerivAt.sub (hasDerivAt_const R (c_w * (n : ℝ) / mu + c_w / (mu - lam)))
        (hasDerivAt_id R))
  rwa [zero_sub, mul_neg_one] at h

private lemma costNoInspect1_hasDerivWithinAt_Ici_of {lam mu c_w R0 : ℝ} (hmu : 0 < mu)
    (hcw : 0 < c_w) {n : ℕ} (hn : 1 ≤ n) (hhi : R0 < ((n + 1 : ℕ) : ℝ) * c_w / mu)
    (hlo : (n : ℝ) * c_w / mu ≤ R0)
    (h0 : costNoInspect1 lam mu R0 c_w =
      (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R0)) :
    HasDerivWithinAt (fun r ↦ costNoInspect1 lam mu r c_w) (-(lam / mu) ^ n) (Set.Ici R0) R0 := by
  have hpiece : ∀ r ∈ Set.Ico R0 (((n + 1 : ℕ) : ℝ) * c_w / mu),
      costNoInspect1 lam mu r c_w =
        (lam / mu) ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - r) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · exact h0
    · exact costNoInspect1_eq_on_interval hcw hmu hn (lt_of_le_of_lt hlo hgt) hr.2.le
  exact (costNoInspect1_piece_hasDerivAt lam mu c_w n R0).hasDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hhi) hpiece) h0

/-- `C_{I,0}^1(R)` is not differentiable at any breakpoint `x * c_w / μ` (`x ≥ 2`,
Appendix A). -/
lemma costNoInspect1_not_differentiableAt {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) {x : ℕ} (hx : 2 ≤ x) :
    ¬ DifferentiableAt ℝ (fun r ↦ costNoInspect1 lam mu r c_w) ((x : ℝ) * c_w / mu) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  set R0 := (x : ℝ) * c_w / mu
  have ha : ((x - 1 : ℕ) : ℝ) * c_w / mu < R0 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using step_lt_succ_div hmu hcw (x - 1)
  have hpieceL : ∀ r ∈ Set.Ioc (((x - 1 : ℕ) : ℝ) * c_w / mu) R0,
      costNoInspect1 lam mu r c_w =
        (lam / mu) ^ (x - 1) * (c_w * ((x - 1 : ℕ) : ℝ) / mu + c_w / (mu - lam) - r) :=
    fun r hr ↦ costNoInspect1_eq_on_interval hcw hmu (by omega) hr.1
      (by rw [show x - 1 + 1 = x by omega]; exact hr.2)
  have hL := (costNoInspect1_piece_hasDerivAt lam mu c_w (x - 1) R0).hasDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE ha) hpieceL)
    (hpieceL R0 ⟨ha, le_rfl⟩)
  have hR := costNoInspect1_hasDerivWithinAt_Ici_of hmu hcw (by omega : 1 ≤ x)
    (step_lt_succ_div hmu hcw x) le_rfl (costNoInspect1_breakpoint_eq hlam hlmu hcw hx)
  have hpow : (lam / mu) ^ x < (lam / mu) ^ (x - 1) :=
    pow_lt_pow_right_of_lt_one₀ (div_pos hlam hmu) ((div_lt_one hmu).2 hlmu) (by omega)
  exact not_differentiableAt_of_hasDerivWithinAt_ne hL hR (by linarith)

private lemma costNoInspect23_piece_hasDerivAt {mu c_w R : ℝ} (hmu : 0 < mu) (hR : 0 < R)
    (n : ℕ) :
    HasDerivAt (fun r ↦ (n : ℝ) * c_w / mu * (1 - c_w / (r * mu)) ^ n)
      ((n : ℝ) * c_w / mu * ((n : ℝ) * (1 - c_w / (R * mu)) ^ (n - 1) * (c_w / (R ^ 2 * mu))))
      R := by
  have hbase : HasDerivAt (fun r ↦ 1 - c_w / (r * mu)) (c_w / (R ^ 2 * mu)) R := by
    have hd := ((hasDerivAt_inv hR.ne').const_mul (c_w / mu)).const_sub 1
    have hfun : (fun r ↦ 1 - c_w / (r * mu)) = (fun r ↦ 1 - c_w / mu * r⁻¹) := by
      ext r; rw [mul_comm r mu, ← div_div, div_eq_mul_inv]
    have hval : -(c_w / mu * -(R ^ 2)⁻¹) = c_w / (R ^ 2 * mu) := by field_simp [hmu.ne', hR.ne']
    rwa [← hfun, hval] at hd
  exact (hbase.fun_pow n).const_mul ((n : ℝ) * c_w / mu)

private lemma costNoInspect23_hasDerivWithinAt_Iic_of {mu c_w R0 : ℝ} (hmu : 0 < mu)
    (hcw : 0 < c_w) {n : ℕ} (hn : 1 ≤ n) (hlo : (n : ℝ) * c_w / mu < R0)
    (hhi : R0 ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu) :
    HasDerivWithinAt (fun r ↦ costNoInspect23 mu r c_w)
      ((n : ℝ) * c_w / mu * ((n : ℝ) * (1 - c_w / (R0 * mu)) ^ (n - 1) * (c_w / (R0 ^ 2 * mu))))
      (Set.Iic R0) R0 := by
  have hR0_pos : 0 < R0 := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hcw.le) hmu.le) hlo
  have hpiece : ∀ r ∈ Set.Ioc ((n : ℝ) * c_w / mu) R0,
      costNoInspect23 mu r c_w = (n : ℝ) * c_w / mu * (1 - c_w / (r * mu)) ^ n :=
    fun r hr ↦ costNoInspect23_eq_on_interval hcw hmu hn hr.1 (hr.2.trans hhi)
  exact (costNoInspect23_piece_hasDerivAt hmu hR0_pos n).hasDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE hlo) hpiece)
    (hpiece R0 ⟨hlo, le_rfl⟩)

/-- `C_{I,0}^{2,3}(R)` is not differentiable at any breakpoint `x * c_w / μ` (`x ≥ 2`,
Appendix A). -/
lemma costNoInspect23_not_differentiableAt {mu c_w : ℝ} (hmu : 0 < mu) (hcw : 0 < c_w)
    {x : ℕ} (hx : 2 ≤ x) :
    ¬ DifferentiableAt ℝ (fun r ↦ costNoInspect23 mu r c_w) ((x : ℝ) * c_w / mu) := by
  set R0 := (x : ℝ) * c_w / mu
  have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hR0_pos : 0 < R0 := div_pos (mul_pos (by exact_mod_cast (by omega : 0 < x)) hcw) hmu
  have ha : ((x - 1 : ℕ) : ℝ) * c_w / mu < R0 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using step_lt_succ_div hmu hcw (x - 1)
  have hb : R0 < ((x + 1 : ℕ) : ℝ) * c_w / mu := step_lt_succ_div hmu hcw x
  have hL_raw := costNoInspect23_hasDerivWithinAt_Iic_of hmu hcw (by omega : 1 ≤ x - 1) ha
    (by rw [show x - 1 + 1 = x by omega])
  have hpieceR : ∀ r ∈ Set.Ico R0 (((x + 1 : ℕ) : ℝ) * c_w / mu),
      costNoInspect23 mu r c_w = (x : ℝ) * c_w / mu * (1 - c_w / (r * mu)) ^ x := by
    intro r hr; rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · exact costNoInspect23_breakpoint_eq hmu hcw hx
    · exact costNoInspect23_eq_on_interval hcw hmu (by omega) hgt hr.2.le
  have hR_raw := (costNoInspect23_piece_hasDerivAt hmu hR0_pos x).hasDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hb) hpieceR)
    (hpieceR R0 ⟨le_rfl, hb⟩)
  set q := ((x : ℝ) - 1) / (x : ℝ)
  have harg : 1 - c_w / (R0 * mu) = q := by
    dsimp only [R0, q]; field_simp [hx_ne, hmu.ne', hcw.ne']
  have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ x)]
  have hpow : q ^ x = q ^ 2 * q ^ (x - 2) := by rw [← pow_add, Nat.add_sub_cancel' hx]
  have hdL : ((x - 1 : ℕ) : ℝ) * c_w / mu * (((x - 1 : ℕ) : ℝ) * (1 - c_w / (R0 * mu)) ^
      (x - 1 - 1) * (c_w / (R0 ^ 2 * mu))) = q ^ x := by
    rw [harg, hcast, show x - 1 - 1 = x - 2 by omega, hpow]
    dsimp only [R0, q]; field_simp [hx_ne, hmu.ne', hcw.ne']
  have hdR : (x : ℝ) * c_w / mu * ((x : ℝ) * (1 - c_w / (R0 * mu)) ^ (x - 1) *
      (c_w / (R0 ^ 2 * mu))) = q ^ (x - 1) := by
    rw [harg]; dsimp only [R0]; field_simp [hx_ne, hmu.ne', hcw.ne']
  rw [hdL] at hL_raw; rw [hdR] at hR_raw
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  exact not_differentiableAt_of_hasDerivWithinAt_ne hL_raw hR_raw
    (pow_lt_pow_right_of_lt_one₀ (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith)) (by omega)).ne

/-- `C_{I,0}(R)` is not differentiable at `c_w / (μ - λ)` or at any breakpoint `x * c_w / μ`
(`x ≥ 2`, Proposition 7, `thm:no_toll`). -/
theorem costNoInspect_not_differentiableAt {lam mu c_w : ℝ} (hlam : 0 < lam)
    (hlmu : lam < mu) (hcw : 0 < c_w) :
    (¬ DifferentiableAt ℝ (fun r ↦ costNoInspect lam mu r c_w) (c_w / (mu - lam))) ∧
      (∀ x : ℕ, 2 ≤ x → ¬ DifferentiableAt ℝ (fun r ↦ costNoInspect lam mu r c_w)
        ((x : ℝ) * c_w / mu)) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  set Rb := c_w / (mu - lam)
  have hRb_gt : c_w / mu < Rb := div_lt_div_of_pos_left hcw (sub_pos.mpr hlmu) (by linarith)
  have hB : ¬ DifferentiableAt ℝ (fun r ↦ costNoInspect lam mu r c_w) Rb := by
    set n := naorThreshold mu Rb c_w
    have hn1 : 1 ≤ n := one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hRb_gt)
    obtain ⟨hlt, hle⟩ := (naorThreshold_eq_iff hcw hn1).1 rfl
    have hlo : (n : ℝ) * c_w / mu < Rb := (div_lt_iff₀ hmu).2 hlt
    have hhi : Rb ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu := (le_div_iff₀ hmu).2 hle
    have h1 : 0 < 1 - c_w / (Rb * mu) := by
      rw [sub_pos, div_lt_one (mul_pos (lt_trans (div_pos hcw hmu) hRb_gt) hmu)]
      exact (div_lt_iff₀ hmu).1 hRb_gt
    have hdL_pos : 0 < (n : ℝ) * c_w / mu * ((n : ℝ) * (1 - c_w / (Rb * mu)) ^ (n - 1) *
        (c_w / (Rb ^ 2 * mu))) := by
      have hRb_pos : 0 < Rb := lt_trans (div_pos hcw hmu) hRb_gt
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hL : HasDerivWithinAt (fun r ↦ costNoInspect lam mu r c_w) _ (Set.Iic Rb) Rb :=
      (costNoInspect23_hasDerivWithinAt_Iic_of hmu hcw hn1 hlo hhi).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          dsimp only; rw [costNoInspect_def, ite_eq_left (Set.mem_Iic.mp hr)])
        (by rw [costNoInspect_def, ite_eq_left le_rfl])
    obtain ⟨dR, hdR_neg, hdR⟩ : ∃ dR < 0,
        HasDerivWithinAt (fun r ↦ costNoInspect1 lam mu r c_w) dR (Set.Ici Rb) Rb := by
      have hr_pos : 0 < lam / mu := div_pos hlam hmu
      by_cases hlt_hi : Rb < ((n + 1 : ℕ) : ℝ) * c_w / mu
      · exact ⟨-(lam / mu) ^ n, neg_lt_zero.mpr (pow_pos hr_pos n),
          costNoInspect1_hasDerivWithinAt_Ici_of hmu hcw hn1 hlt_hi hlo.le
            (costNoInspect1_eq_on_interval hcw hmu hn1 hlo hhi)⟩
      · have hRb_eq : Rb = ((n + 1 : ℕ) : ℝ) * c_w / mu := le_antisymm hhi (not_lt.mp hlt_hi)
        refine ⟨-(lam / mu) ^ (n + 1), neg_lt_zero.mpr (pow_pos hr_pos _),
          costNoInspect1_hasDerivWithinAt_Ici_of hmu hcw (by omega : 1 ≤ n + 1)
            (hRb_eq ▸ step_lt_succ_div hmu hcw (n + 1)) hRb_eq.ge
            (by rw [hRb_eq]; exact costNoInspect1_breakpoint_eq hlam hlmu hcw (by omega))⟩
    have hR : HasDerivWithinAt (fun r ↦ costNoInspect lam mu r c_w) dR (Set.Ici Rb) Rb := by
      have hag := costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw
      refine hdR.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
        (by rw [costNoInspect_def, ite_eq_left le_rfl]; exact hag.symm)
      dsimp only; rw [costNoInspect_def]; split_ifs with hle
      · have : r = Rb := le_antisymm hle (Set.mem_Ici.mp hr); subst this; exact hag.symm
      · rfl
    exact not_differentiableAt_of_hasDerivWithinAt_ne hL hR (ne_of_gt (lt_trans hdR_neg hdL_pos))
  refine ⟨hB, fun x hx hdiff ↦ ?_⟩
  rcases lt_trichotomy ((x : ℝ) * c_w / mu) Rb with hlt | heq | hgt
  · exact costNoInspect23_not_differentiableAt hmu hcw hx (hdiff.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun r hr ↦ by
        rw [costNoInspect_def, ite_eq_left (Set.mem_Iio.mp hr).le]))
  · exact hB (heq ▸ hdiff)
  · exact costNoInspect1_not_differentiableAt hlam hlmu hcw hx (hdiff.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ by
        rw [costNoInspect_def, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hr))]))

/-- Boundary curve `C_{I,1}^3(R)` (Table 2, `tab:HR_all_custs`) for `P_I = 1` in Scenario 3. -/
def costAllInspect3 (lam mu R c_w : ℝ) : ℝ :=
  (R * mu - c_w) / (mu + lam)

lemma costAllInspect3_def (lam mu R c_w : ℝ) :
    costAllInspect3 lam mu R c_w = (R * mu - c_w) / (mu + lam) := by
  dsimp only [costAllInspect3]

@[simp]
lemma costAllInspect3_apply (lam mu R c_w : ℝ) :
    costAllInspect3 lam mu R c_w = (R * mu - c_w) / (mu + lam) := by
  rw [costAllInspect3_def]

/-- Boundary curve `C_{I,1}^{1,2}(R)` (Table 2, `tab:HR_all_custs`) for `P_I = 1` in Scenarios 1
and 2. -/
def costAllInspect12 (lam mu R c_w : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  let r := trafficIntensity lam mu
  (1 - r) * r ^ n / (1 - r ^ (n + 1)) * (c_w * (n : ℝ) / mu + c_w / mu - R)

lemma costAllInspect12_def (lam mu R c_w : ℝ) :
    costAllInspect12 lam mu R c_w =
      (1 - trafficIntensity lam mu) * trafficIntensity lam mu ^ naorThreshold mu R c_w /
        (1 - trafficIntensity lam mu ^ (naorThreshold mu R c_w + 1)) *
        (c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu - R) := by
  dsimp only [costAllInspect12]

/-- Piecewise boundary curve `C_{I,1}(R)` (Proposition 8, `thm:all_toll`). -/
def costAllInspect (lam mu R c_w : ℝ) : ℝ :=
  if R ≤ c_w * (2 / mu - 1 / (mu + lam)) then
    costAllInspect3 lam mu R c_w
  else
    costAllInspect12 lam mu R c_w

lemma costAllInspect_def (lam mu R c_w : ℝ) :
    costAllInspect lam mu R c_w =
      if R ≤ c_w * (2 / mu - 1 / (mu + lam)) then
        costAllInspect3 lam mu R c_w
      else
        costAllInspect12 lam mu R c_w := by
  dsimp only [costAllInspect]

/-- Right-hand tooth heights `\lim_{δ ↓ 0} C_{I,1}^{1,2}(x c_w / μ + δ)` (`\eqref{eqn:toothheight}`,
Appendix B). -/
def sawtoothHeight (lam mu c_w : ℝ) (x : ℕ) : ℝ :=
  let r := trafficIntensity lam mu
  c_w * (1 - r) * r ^ x / (mu * (1 - r ^ (x + 1)))

lemma sawtoothHeight_def (lam mu c_w : ℝ) (x : ℕ) :
    sawtoothHeight lam mu c_w x =
      c_w * (1 - trafficIntensity lam mu) * trafficIntensity lam mu ^ x /
        (mu * (1 - trafficIntensity lam mu ^ (x + 1))) := by
  dsimp only [sawtoothHeight]

/-- In Scenario 3 (`n_e = 1`), `C_I ≤ C_{I,1}^3(R)` iff `0 ≤ U_I(1, 0)`. -/
lemma le_costAllInspect3_iff_zero_le_utilityInspect {lam mu R c_w C_I : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hn1 : naorThreshold mu R c_w = 1) :
    C_I ≤ costAllInspect3 lam mu R c_w ↔ 0 ≤ utilityInspect lam mu R c_w C_I 1 0 := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hmu : 0 < mu := hp.mu_pos
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  rw [utilityInspect_one_zero hp, hn1, costAllInspect3_apply]
  change C_I ≤ _ ↔ 0 ≤ _
  rw [trafficIntensity_apply, show (1 + 1 : ℕ) = 2 by decide]
  push_cast
  simp only [pow_one]
  have h1r : 1 - lam / mu ≠ 0 := by
    have : lam / mu < 1 := (div_lt_one hmu).2 hp_raw.2.1
    linarith
  have h1r2 : 1 - (lam / mu) ^ 2 ≠ 0 := by
    have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
    have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hp_raw.2.1
    linarith [pow_lt_one₀ hr0 hr1 (by decide : 2 ≠ 0)]
  have hm2l2 : mu ^ 2 - lam ^ 2 ≠ 0 := by
    have hml : 0 < mu - lam := sub_pos.mpr hp_raw.2.1
    nlinarith
  have hident :
      R * (1 - lam / mu) / (1 - (lam / mu) ^ 2) -
        c_w * (1 + 1 * (lam / mu) ^ 2 - (1 + 1) * (lam / mu)) /
          ((mu - lam) * (1 - (lam / mu) ^ 2)) =
      (R * mu - c_w) / (mu + lam) := by
    have hpoly : 1 + 1 * (lam / mu) ^ 2 - (1 + 1) * (lam / mu) = (1 - lam / mu) ^ 2 := by ring
    have hmu_r : mu - lam = mu * (1 - lam / mu) := by field_simp [hmu.ne']
    rw [hpoly, hmu_r]
    field_simp [hmu.ne', hmplus.ne', h1r2, h1r, hm2l2]
    ring
  rw [hident]
  constructor <;> intro h <;> linarith

/-- Across all valid parameters, `C_I ≤ C_{I,1}^{1,2}(R)` iff `U_J(1, 0) ≤ U_I(1, 0)`. -/
lemma le_costAllInspect12_iff_utilityJoin_le_utilityInspect {lam mu R c_w C_I : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    C_I ≤ costAllInspect12 lam mu R c_w ↔
      utilityJoin lam mu R c_w 1 0 ≤ utilityInspect lam mu R c_w C_I 1 0 := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hmu : 0 < mu := hp.mu_pos
  have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have h1r : 1 - lam / mu ≠ 0 := by linarith
  have h1rn : 1 - (lam / mu) ^ (naorThreshold mu R c_w + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero _))).ne'
  rw [utilityJoin_one_zero hp, utilityInspect_one_zero hp, costAllInspect12_def]
  change C_I ≤ _ ↔ R - _ ≤ _ - C_I
  rw [trafficIntensity_apply]
  set n := naorThreshold mu R c_w
  set r := lam / mu
  have hident :
      (R * (1 - r ^ n) / (1 - r ^ (n + 1)) -
        c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) /
          ((mu - lam) * (1 - r ^ (n + 1)))) -
      (R - c_w * (1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
        ((mu - lam) * (1 - r ^ (n + 1)))) =
      (1 - r) * r ^ n / (1 - r ^ (n + 1)) * (c_w * (n : ℝ) / mu + c_w / mu - R) := by
    have hmu_r : mu - lam = mu * (1 - r) := by
      change mu - lam = mu * (1 - lam / mu)
      field_simp [hmu.ne']
    rw [hmu_r]
    have hp1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    field_simp [hmu.ne', h1r, h1rn]
    rw [hp1]
    ring
  constructor <;> intro h <;> linarith

/-- `C_{I,1}^3` and `C_{I,1}^{1,2}` coincide at the Scenario 3 / Scenario 2 boundary
`R = c_w * (2 / μ - 1 / (μ + λ))`. -/
lemma costAllInspect3_eq_costAllInspect12_at_boundary {lam mu c_w : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) :
    costAllInspect3 lam mu (c_w * (2 / mu - 1 / (mu + lam))) c_w =
      costAllInspect12 lam mu (c_w * (2 / mu - 1 / (mu + lam))) c_w := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  have hm2l2 : mu ^ 2 - lam ^ 2 ≠ 0 := by
    have hml : 0 < mu - lam := sub_pos.mpr hlmu
    nlinarith
  set Rb := c_w * (2 / mu - 1 / (mu + lam))
  have hRb_mul : c_w < Rb * mu ∧ Rb * mu ≤ 2 * c_w := by
    have hp : IsValidBaseParams lam mu Rb c_w := by
      refine isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, ?_⟩
      have h1 : 1 / mu < 2 / mu - 1 / (mu + lam) := by
        have hdiff : (2 / mu - 1 / (mu + lam)) - 1 / mu = lam / (mu * (mu + lam)) := by
          field_simp; ring
        linarith [div_pos hlam (mul_pos hmu hmplus)]
      rw [← div_lt_iff₀ hmu]
      have := mul_lt_mul_of_pos_left h1 hcw
      rwa [mul_one_div] at this
    have hlt := scenario_thresholds_lt hp
    exact ⟨(div_lt_iff₀ hmu).1 hlt.1, (le_div_iff₀ hmu).1 hlt.2.1.le⟩
  have hne : naorThreshold mu Rb c_w = 1 := by
    rw [naorThreshold_eq_iff hcw le_rfl]
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_one, one_mul]; exact hRb_mul.1
    · have : ((1 + 1 : ℕ) : ℝ) * c_w = 2 * c_w := by push_cast; ring
      rw [this]; exact hRb_mul.2
  rw [costAllInspect3_apply, costAllInspect12_def, hne, trafficIntensity_apply,
    show (1 + 1 : ℕ) = 2 by decide]
  push_cast
  simp only [pow_one]
  have h1r2 : 1 - (lam / mu) ^ 2 ≠ 0 := by
    have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
    have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
    linarith [pow_lt_one₀ hr0 hr1 (by decide : 2 ≠ 0)]
  have hRb_val : Rb = c_w * (2 / mu - 1 / (mu + lam)) := rfl
  field_simp [hmu.ne', hmplus.ne', h1r2, hm2l2]
  rw [hRb_val]
  field_simp [hmu.ne', hmplus.ne', hm2l2]
  ring

/-- `C_{I,1}^3` increases linearly from `0` at `R = c_w / μ` (Section 4.2). -/
lemma costAllInspect3_props {lam mu c_w : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    costAllInspect3 lam mu (c_w / mu) c_w = 0 ∧
      StrictMono (fun R ↦ costAllInspect3 lam mu R c_w) := by
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  refine ⟨?_, fun R1 R2 h12 ↦ ?_⟩
  · rw [costAllInspect3_apply, div_mul_cancel₀ _ hmu.ne', sub_self, zero_div]
  · simp only [costAllInspect3_apply]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_right h12 hmu) c_w) hmplus

/-- `C_{I,1}^3(R)` has constant derivative `μ / (μ + λ)` (Section 4.2). -/
lemma costAllInspect3_hasDerivAt {lam mu c_w : ℝ} (hmplus : mu + lam ≠ 0) (R : ℝ) :
    HasDerivAt (fun r ↦ costAllInspect3 lam mu r c_w) (mu / (mu + lam)) R := by
  have h : HasDerivAt (fun r ↦ (r * mu - c_w) / (mu + lam))
      ((1 * mu * (mu + lam) - (R * mu - c_w) * 0) / (mu + lam) ^ 2) R :=
    (((hasDerivAt_id R).mul_const mu).sub_const c_w).div (hasDerivAt_const R (mu + lam)) hmplus
  have hs : (1 * mu * (mu + lam) - (R * mu - c_w) * 0) / (mu + lam) ^ 2 = mu / (mu + lam) := by
    field_simp [hmplus]; ring
  rw [hs] at h
  simpa only [costAllInspect3_def] using h

/-- `C_{I,1}^{1,2}(R) ≥ 0` on `(c_w / μ, ∞)` and vanishes iff `R = x * c_w / μ` for some
`x ≥ 2` (Appendix B). -/
lemma costAllInspect12_nonneg_and_eq_zero_iff {lam mu R c_w : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    0 ≤ costAllInspect12 lam mu R c_w ∧
      (costAllInspect12 lam mu R c_w = 0 ↔ ∃ x : ℕ, 2 ≤ x ∧ R = (x : ℝ) * c_w / mu) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hp.mu_pos
  have hr_pos : 0 < lam / mu := div_pos hlam hmu
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have hcoef_pos : 0 < (1 - lam / mu) * (lam / mu) ^ naorThreshold mu R c_w /
      (1 - (lam / mu) ^ (naorThreshold mu R c_w + 1)) := by
    have h1r : 0 < 1 - lam / mu := sub_pos.mpr hr1
    have h1rn : 0 < 1 - (lam / mu) ^ (naorThreshold mu R c_w + 1) :=
      sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _))
    exact div_pos (mul_pos h1r (pow_pos hr_pos _)) h1rn
  have hle := le_naorThreshold_add_one_mul hcw hp_raw.2.2.2
  push_cast at hle
  have hdiff_nonneg : 0 ≤ c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu - R := by
    have hR_le : R ≤ ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu :=
      (le_div_iff₀ hmu).2 hle
    linarith [show c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu =
      ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu by ring]
  rw [costAllInspect12_def, trafficIntensity_apply]
  refine ⟨mul_nonneg hcoef_pos.le hdiff_nonneg, ?_⟩
  constructor
  · intro h0
    have hbr : c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu - R = 0 :=
      (mul_eq_zero.mp h0).resolve_left hcoef_pos.ne'
    have hn1 := one_le_naorThreshold hcw hp_raw.2.2.2
    refine ⟨naorThreshold mu R c_w + 1, by omega, ?_⟩
    push_cast
    linarith [show ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu =
      c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu by ring]
  · rintro ⟨x, hx2, rfl⟩
    have hn_eq : naorThreshold mu ((x : ℝ) * c_w / mu) c_w = x - 1 := by
      rw [naorThreshold_eq_iff hcw (by omega : 1 ≤ x - 1)]
      have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ x)]
      have hsub1 : ((x - 1 + 1 : ℕ) : ℝ) = (x : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ x)
      rw [div_mul_cancel₀ _ hmu.ne', hcast, hsub1]
      exact ⟨by linarith, le_rfl⟩
    rw [hn_eq]
    have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ x)]
    rw [hcast]
    have hzero : c_w * ((x : ℝ) - 1) / mu + c_w / mu - (x : ℝ) * c_w / mu = 0 := by ring
    rw [hzero, mul_zero]

/-- On `(n * c_w / μ, (n + 1) * c_w / μ]`, `C_{I,1}^{1,2}(R)` is linear and strictly decreasing
(Appendix B). -/
lemma costAllInspect12_eq_on_interval_and_strictAnti {lam mu c_w : ℝ} (hlam : 0 < lam)
    (hlmu : lam < mu) (hcw : 0 < c_w) {n : ℕ} (hn : 1 ≤ n) :
    (∀ {R : ℝ}, (n : ℝ) * c_w / mu < R → R ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu →
      costAllInspect12 lam mu R c_w =
        (1 - lam / mu) * (lam / mu) ^ n / (1 - (lam / mu) ^ (n + 1)) *
          (c_w * (n : ℝ) / mu + c_w / mu - R)) ∧
    StrictAntiOn (fun R ↦ costAllInspect12 lam mu R c_w)
      (Set.Ioc ((n : ℝ) * c_w / mu) (((n + 1 : ℕ) : ℝ) * c_w / mu)) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hr_pos : 0 < lam / mu := div_pos hlam hmu
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have heq : ∀ {R : ℝ}, (n : ℝ) * c_w / mu < R → R ≤ ((n + 1 : ℕ) : ℝ) * c_w / mu →
      costAllInspect12 lam mu R c_w =
        (1 - lam / mu) * (lam / mu) ^ n / (1 - (lam / mu) ^ (n + 1)) *
          (c_w * (n : ℝ) / mu + c_w / mu - R) := by
    intro R hlo hhi
    have hth : naorThreshold mu R c_w = n :=
      (naorThreshold_eq_iff hcw hn).2 ⟨(div_lt_iff₀ hmu).1 hlo, (le_div_iff₀ hmu).1 hhi⟩
    rw [costAllInspect12_def, trafficIntensity_apply, hth]
  refine ⟨heq, fun R1 hR1 R2 hR2 h12 ↦ ?_⟩
  dsimp only
  rw [heq hR1.1 hR1.2, heq hR2.1 hR2.2]
  have hcoef_pos : 0 < (1 - lam / mu) * (lam / mu) ^ n / (1 - (lam / mu) ^ (n + 1)) :=
    div_pos (mul_pos (sub_pos.mpr hr1) (pow_pos hr_pos _))
      (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _)))
  exact mul_lt_mul_of_pos_left (by linarith) hcoef_pos

/-- Sawtooth limit `\lim_{δ ↓ 0} C_{I,1}^{1,2}(x c_w / μ + δ) = sawtoothHeight x`, plus jump
discontinuity of `C_{I,1}^{1,2}` at `x * c_w / μ` for `x ≥ 2`, strict decrease of `sawtoothHeight`,
and `sawtoothHeight x → 0` as `x → ∞` (eq. `\eqref{eqn:toothheight}`, Appendix B). -/
theorem costAllInspect12_sawtooth_and_discontinuous {lam mu c_w : ℝ} (hlam : 0 < lam)
    (hlmu : lam < mu) (hcw : 0 < c_w) :
    (∀ x : ℕ, 2 ≤ x →
      Filter.Tendsto (fun δ ↦ costAllInspect12 lam mu ((x : ℝ) * c_w / mu + δ) c_w)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sawtoothHeight lam mu c_w x))) ∧
    (∀ x : ℕ, 2 ≤ x →
      ¬ ContinuousAt (fun R ↦ costAllInspect12 lam mu R c_w) ((x : ℝ) * c_w / mu)) ∧
    StrictAnti (fun x : ℕ ↦ sawtoothHeight lam mu c_w x) ∧
    Filter.Tendsto (fun x : ℕ ↦ sawtoothHeight lam mu c_w x) Filter.atTop (nhds 0) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hr_pos : 0 < lam / mu := div_pos hlam hmu
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have h1r : 0 < 1 - lam / mu := sub_pos.mpr hr1
  have hright_lim : ∀ x : ℕ, 2 ≤ x →
      Filter.Tendsto (fun δ ↦ costAllInspect12 lam mu ((x : ℝ) * c_w / mu + δ) c_w)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sawtoothHeight lam mu c_w x)) := by
    intro x hx
    have hmem : Set.Ioc 0 (c_w / mu) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioc_mem_nhdsGT (div_pos hcw hmu)
    have hval : (1 - lam / mu) * (lam / mu) ^ x / (1 - (lam / mu) ^ (x + 1)) *
        (c_w * (x : ℝ) / mu + c_w / mu - ((x : ℝ) * c_w / mu + 0)) =
        sawtoothHeight lam mu c_w x := by
      rw [sawtoothHeight_def, trafficIntensity_apply]
      have hsimp : c_w * (x : ℝ) / mu + c_w / mu - ((x : ℝ) * c_w / mu + 0) = c_w / mu := by ring
      rw [hsimp]
      have h1rx : 1 - (lam / mu) ^ (x + 1) ≠ 0 :=
        (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _))).ne'
      field_simp [hmu.ne', h1rx]
    have ht : Filter.Tendsto (fun δ : ℝ ↦
        (1 - lam / mu) * (lam / mu) ^ x / (1 - (lam / mu) ^ (x + 1)) *
          (c_w * (x : ℝ) / mu + c_w / mu - ((x : ℝ) * c_w / mu + δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sawtoothHeight lam mu c_w x)) := by
      rw [← hval]
      exact (by fun_prop : ContinuousAt (fun δ : ℝ ↦
        (1 - lam / mu) * (lam / mu) ^ x / (1 - (lam / mu) ^ (x + 1)) *
          (c_w * (x : ℝ) / mu + c_w / mu - ((x : ℝ) * c_w / mu + δ))) 0).continuousWithinAt
    refine ht.congr' (Filter.eventuallyEq_of_mem hmem fun δ hδ ↦ ?_)
    have hlo : (x : ℝ) * c_w / mu < (x : ℝ) * c_w / mu + δ := lt_add_of_pos_right _ hδ.1
    have hhi : (x : ℝ) * c_w / mu + δ ≤ ((x + 1 : ℕ) : ℝ) * c_w / mu := by
      push_cast
      linarith [hδ.2, show ((x : ℝ) + 1) * c_w / mu = (x : ℝ) * c_w / mu + c_w / mu by ring]
    exact ((costAllInspect12_eq_on_interval_and_strictAnti hlam hlmu hcw (by omega : 1 ≤ x)).1
      hlo hhi).symm
  refine ⟨hright_lim, fun x hx hcont ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · have hhp : IsValidBaseParams lam mu ((x : ℝ) * c_w / mu) c_w := by
      refine isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, ?_⟩
      rw [div_mul_cancel₀ _ hmu.ne']
      exact lt_mul_of_one_lt_left hcw (by exact_mod_cast (by omega : 1 < x))
    have hval0 : costAllInspect12 lam mu ((x : ℝ) * c_w / mu) c_w = 0 :=
      (costAllInspect12_nonneg_and_eq_zero_iff hhp).2.mpr ⟨x, hx, rfl⟩
    have hsh_pos : 0 < sawtoothHeight lam mu c_w x := by
      rw [sawtoothHeight_def, trafficIntensity_apply]
      exact div_pos (mul_pos (mul_pos hcw h1r) (pow_pos hr_pos _))
        (mul_pos hmu (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _))))
    have htend_zero :
        Filter.Tendsto (fun δ ↦ costAllInspect12 lam mu ((x : ℝ) * c_w / mu + δ) c_w)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht0 : ContinuousAt (fun δ : ℝ ↦ (x : ℝ) * c_w / mu + δ) 0 := by fun_prop
      have hadd : Filter.Tendsto (fun δ : ℝ ↦ (x : ℝ) * c_w / mu + δ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x : ℝ) * c_w / mu)) := by
        have h1 : Filter.Tendsto (fun δ : ℝ ↦ (x : ℝ) * c_w / mu + δ)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x : ℝ) * c_w / mu + 0)) := ht0.continuousWithinAt
        rwa [add_zero] at h1
      have hcomp := hcont.tendsto.comp hadd
      rwa [hval0] at hcomp
    have heq := tendsto_nhds_unique (hright_lim x hx) htend_zero
    linarith
  · dsimp only
    rw [sawtoothHeight_def, sawtoothHeight_def, trafficIntensity_apply]
    set r := lam / mu
    have h1a : 0 < 1 - r ^ (a + 1) :=
      sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _))
    have hpow_lt : r ^ b < r ^ a := pow_lt_pow_right_of_lt_one₀ hr_pos hr1 hab
    have hpow_le : r ^ (b + 1) ≤ r ^ (a + 1) :=
      pow_le_pow_of_le_one hr_pos.le hr1.le (by omega)
    have hden_le : 1 - r ^ (a + 1) ≤ 1 - r ^ (b + 1) := by linarith
    have hfrac : r ^ b / (1 - r ^ (b + 1)) < r ^ a / (1 - r ^ (a + 1)) := by
      calc
        r ^ b / (1 - r ^ (b + 1)) ≤ r ^ b / (1 - r ^ (a + 1)) :=
          div_le_div_of_nonneg_left (pow_nonneg hr_pos.le _) h1a hden_le
        _ < r ^ a / (1 - r ^ (a + 1)) :=
          div_lt_div_of_pos_right hpow_lt h1a
    have hcoef_pos : 0 < c_w * (1 - r) / mu := div_pos (mul_pos hcw h1r) hmu
    have hmul := mul_lt_mul_of_pos_left hfrac hcoef_pos
    have hrew : ∀ k : ℕ, c_w * (1 - r) / mu * (r ^ k / (1 - r ^ (k + 1))) =
        c_w * (1 - r) * r ^ k / (mu * (1 - r ^ (k + 1))) :=
      fun k ↦ by rw [div_mul_div_comm]
    rwa [hrew b, hrew a] at hmul
  · have htend_pow : Filter.Tendsto (fun x : ℕ ↦ (lam / mu) ^ x) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr1
    have htend_den : Filter.Tendsto (fun x : ℕ ↦ mu * (1 - (lam / mu) ^ (x + 1)))
        Filter.atTop (nhds (mu * (1 - 0))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (htend_pow.comp (Filter.tendsto_add_atTop_nat 1)))
    have htend_num : Filter.Tendsto (fun x : ℕ ↦ c_w * (1 - lam / mu) * (lam / mu) ^ x)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using htend_pow.const_mul (c_w * (1 - lam / mu))
    have hdiv := htend_num.div htend_den (by rw [sub_zero, mul_one]; exact hmu.ne')
    rw [zero_div] at hdiv
    exact hdiv.congr fun x ↦ by rw [sawtoothHeight_def, trafficIntensity_apply]; rfl

/-- `C_{I,1}(R)` is continuous at every `R > c_w / μ` that is not a breakpoint `x * c_w / μ`
(`x ≥ 2`), including at the Scenario 3 / Scenario 2 boundary `c_w * (2 / μ - 1 / (μ + λ))`
(Proposition 8, `thm:all_toll`). -/
theorem costAllInspect_continuousAt_of_ne_breakpoint {lam mu c_w : ℝ} (hlam : 0 < lam)
    (hlmu : lam < mu) (hcw : 0 < c_w) {R0 : ℝ} (hR0 : c_w / mu < R0)
    (hnb : ∀ x : ℕ, 2 ≤ x → R0 ≠ (x : ℝ) * c_w / mu) :
    ContinuousAt (fun R ↦ costAllInspect lam mu R c_w) R0 := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  set Rb := c_w * (2 / mu - 1 / (mu + lam))
  have hcont12 : ContinuousAt (fun R ↦ costAllInspect12 lam mu R c_w) R0 := by
    set n := naorThreshold mu R0 c_w
    have hn1 : 1 ≤ n := one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hR0)
    obtain ⟨hlt, hle⟩ := (naorThreshold_eq_iff hcw hn1).1 rfl
    have hlo : (n : ℝ) * c_w / mu < R0 := (div_lt_iff₀ hmu).2 hlt
    have hhi : R0 < ((n + 1 : ℕ) : ℝ) * c_w / mu :=
      lt_of_le_of_ne ((le_div_iff₀ hmu).2 hle) (hnb (n + 1) (by omega))
    have hopen : Set.Ioo ((n : ℝ) * c_w / mu) (((n + 1 : ℕ) : ℝ) * c_w / mu) ∈ nhds R0 :=
      Ioo_mem_nhds hlo hhi
    have heq : (fun R ↦ costAllInspect12 lam mu R c_w) =ᶠ[nhds R0]
        (fun R ↦ (1 - lam / mu) * (lam / mu) ^ n / (1 - (lam / mu) ^ (n + 1)) *
          (c_w * (n : ℝ) / mu + c_w / mu - R)) :=
      Filter.eventuallyEq_of_mem hopen fun R hR ↦
        (costAllInspect12_eq_on_interval_and_strictAnti hlam hlmu hcw hn1).1 hR.1 hR.2.le
    exact (by fun_prop : ContinuousAt (fun R ↦
      (1 - lam / mu) * (lam / mu) ^ n / (1 - (lam / mu) ^ (n + 1)) *
        (c_w * (n : ℝ) / mu + c_w / mu - R)) R0).congr_of_eventuallyEq heq
  have hcont3 : ContinuousAt (fun R ↦ costAllInspect3 lam mu R c_w) R0 := by
    simp only [costAllInspect3_def]
    fun_prop (disch := exact hmplus.ne')
  by_cases hlt : R0 < Rb
  · have hopen : Set.Iio Rb ∈ nhds R0 := Iio_mem_nhds hlt
    have heq : (fun R ↦ costAllInspect lam mu R c_w) =ᶠ[nhds R0]
        (fun R ↦ costAllInspect3 lam mu R c_w) :=
      Filter.eventuallyEq_of_mem hopen fun R hR ↦ by
        rw [costAllInspect_def, ite_eq_left (Set.mem_Iio.mp hR).le]
    exact hcont3.congr_of_eventuallyEq heq
  · by_cases hgt : Rb < R0
    · have hopen : Set.Ioi Rb ∈ nhds R0 := Ioi_mem_nhds hgt
      have heq : (fun R ↦ costAllInspect lam mu R c_w) =ᶠ[nhds R0]
          (fun R ↦ costAllInspect12 lam mu R c_w) :=
        Filter.eventuallyEq_of_mem hopen fun R hR ↦ by
          rw [costAllInspect_def, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hR))]
      exact hcont12.congr_of_eventuallyEq heq
    · have hR0_eq : R0 = Rb := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hR0_eq
      have hag := costAllInspect3_eq_costAllInspect12_at_boundary hlam hlmu hcw
      have hleft : Filter.Tendsto (fun R ↦ costAllInspect lam mu R c_w)
          (nhdsWithin Rb (Set.Iic Rb)) (nhds (costAllInspect lam mu Rb c_w)) := by
        have heq0 : costAllInspect lam mu Rb c_w = costAllInspect3 lam mu Rb c_w := by
          rw [costAllInspect_def, ite_eq_left le_rfl]
        rw [heq0]
        exact hcont3.continuousWithinAt.congr' (eventually_nhdsWithin_of_forall fun R hR ↦ by
          dsimp only
          rw [costAllInspect_def, ite_eq_left (Set.mem_Iic.mp hR)])
      have hright : Filter.Tendsto (fun R ↦ costAllInspect lam mu R c_w)
          (nhdsWithin Rb (Set.Ici Rb)) (nhds (costAllInspect lam mu Rb c_w)) := by
        have heq0 : costAllInspect lam mu Rb c_w = costAllInspect12 lam mu Rb c_w := by
          rw [costAllInspect_def, ite_eq_left le_rfl, hag]
        rw [heq0]
        refine hcont12.continuousWithinAt.congr' (eventually_nhdsWithin_of_forall fun R hR ↦ ?_)
        dsimp only
        rw [costAllInspect_def]
        split_ifs with hle
        · have : R = Rb := le_antisymm hle hR
          subst this; exact hag.symm
        · rfl
      exact continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩

/-- `C_{I,1}(R)` is discontinuous at every breakpoint `x * c_w / μ` (`x ≥ 2`), so `{x * c_w / μ :
x ≥ 2}` are the exact discontinuities of `C_{I,1}(R)` (Proposition 8, `thm:all_toll`). -/
theorem costAllInspect_not_continuousAt {lam mu c_w : ℝ} (hlam : 0 < lam)
    (hlmu : lam < mu) (hcw : 0 < c_w) {x : ℕ} (hx : 2 ≤ x) :
    ¬ ContinuousAt (fun R ↦ costAllInspect lam mu R c_w) ((x : ℝ) * c_w / mu) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  set Rb := c_w * (2 / mu - 1 / (mu + lam))
  have hRb_lt : Rb < (x : ℝ) * c_w / mu := by
    have hdiff : 2 * c_w / mu - Rb = c_w / (mu + lam) := by
      dsimp only [Rb]
      ring
    have h2le : 2 * c_w / mu ≤ (x : ℝ) * c_w / mu :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hcw.le) hmu.le
    linarith [div_pos hcw hmplus]
  intro hcont
  have hopen : Set.Ioi Rb ∈ nhds ((x : ℝ) * c_w / mu) := Ioi_mem_nhds hRb_lt
  have heq : (fun R ↦ costAllInspect12 lam mu R c_w) =ᶠ[nhds ((x : ℝ) * c_w / mu)]
      (fun R ↦ costAllInspect lam mu R c_w) :=
    Filter.eventuallyEq_of_mem hopen fun R hR ↦ by
      rw [costAllInspect_def, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hR))]
  have hcont12 : ContinuousAt (fun R ↦ costAllInspect12 lam mu R c_w) ((x : ℝ) * c_w / mu) :=
    hcont.congr_of_eventuallyEq heq
  exact (costAllInspect12_sawtooth_and_discontinuous hlam hlmu hcw).2.1 x hx hcont12

/-- `C_{I,1}(R) ≥ 0` on `(c_w / μ, ∞)` (Section 4.2, Appendix B). -/
lemma costAllInspect_nonneg {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    0 ≤ costAllInspect lam mu R c_w := by
  rw [costAllInspect_def]
  split_ifs
  · have hp_raw := isValidBaseParams_iff.mp hp
    have hmplus : 0 < mu + lam := add_pos hp.mu_pos hp_raw.1
    rw [costAllInspect3_apply]
    exact div_nonneg (sub_nonneg.mpr hp_raw.2.2.2.le) hmplus.le
  · exact (costAllInspect12_nonneg_and_eq_zero_iff hp).1

/-- `\tilde{P}_J(R) = (R μ - c_w) / (R λ)` is strictly increasing in `R > 0` (Section 4.1). -/
lemma blindJoinEquilNoInspect_strictMonoOn {lam mu c_w : ℝ} (hlam : 0 < lam) (hcw : 0 < c_w) :
    StrictMonoOn (fun R ↦ blindJoinEquilNoInspect lam mu R c_w) (Set.Ioi 0) := by
  intro R1 hR1 R2 hR2 h12
  rw [Set.mem_Ioi] at hR1 hR2
  simp only [blindJoinEquilNoInspect_apply]
  have hid : ∀ R : ℝ, 0 < R → (R * mu - c_w) / (R * lam) = mu / lam - c_w / (R * lam) := by
    intro R hR
    field_simp [hR.ne', hlam.ne']
  rw [hid R1 hR1, hid R2 hR2]
  exact sub_lt_sub_left
    (div_lt_div_of_pos_left hcw (mul_pos hR1 hlam) (mul_lt_mul_of_pos_right h12 hlam)) _

/-- Explicit upper bound `\widehat{C}_{B,0}^2(R)` (Corollary 9, `\eqref{eqn:bound_C_J,1^2(R)}`)
guaranteeing `P_B = 0` in Scenario 2 whenever `C_I < \widehat{C}_{B,0}^2(R)`. -/
def costNoBalkBound (lam mu R c_w : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  let r := trafficIntensity lam mu
  R * (1 - r ^ n) + c_w * (((n : ℝ) + 1) * r ^ n - (n : ℝ) * r ^ (n + 1) - 1) / (mu - lam)

lemma costNoBalkBound_def (lam mu R c_w : ℝ) :
    costNoBalkBound lam mu R c_w =
      R * (1 - trafficIntensity lam mu ^ naorThreshold mu R c_w) +
        c_w * (((naorThreshold mu R c_w : ℝ) + 1) *
          trafficIntensity lam mu ^ naorThreshold mu R c_w -
          (naorThreshold mu R c_w : ℝ) *
            trafficIntensity lam mu ^ (naorThreshold mu R c_w + 1) - 1) /
          (mu - lam) := by
  dsimp only [costNoBalkBound]

/-- For fixed `n_e`, `\widehat{C}_{B,0}^2(R)` increases strictly linearly in `R` (Section 4.3). -/
lemma costNoBalkBound_strictMono_fixed_ne {lam mu R1 R2 c_w : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w)
    (hR1 : c_w / mu < R1) (h12 : R1 < R2)
    (hn : naorThreshold mu R1 c_w = naorThreshold mu R2 c_w) :
    costNoBalkBound lam mu R1 c_w < costNoBalkBound lam mu R2 c_w := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
  have hn1 : 1 ≤ naorThreshold mu R1 c_w :=
    one_le_naorThreshold hcw ((div_lt_iff₀ hmu).1 hR1)
  have h1rn : 0 < 1 - trafficIntensity lam mu ^ naorThreshold mu R1 c_w := by
    rw [trafficIntensity_apply]
    exact sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  rw [costNoBalkBound_def, costNoBalkBound_def, ← hn]
  linarith [mul_lt_mul_of_pos_right h12 h1rn]

/-- Equivalence `U_I(0, 1) > 0 ↔ C_I < \widehat{C}_{B,0}^2(R)` (proof of Corollary 9). -/
lemma utilityInspect_zero_one_pos_iff {lam mu R c_w C_I : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    0 < utilityInspect lam mu R c_w C_I 0 1 ↔ C_I < costNoBalkBound lam mu R c_w := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hml : mu - lam ≠ 0 := (sub_pos.mpr hp_raw.2.1).ne'
  rw [utilityInspect_zero_left hp zero_le_one le_rfl, costNoBalkBound_def]
  change _ - C_I > 0 ↔ _
  simp only [mul_one]
  set n := naorThreshold mu R c_w
  set r := trafficIntensity lam mu
  have hdiff :
      R * (1 - r ^ n) - c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) / (mu - lam) =
      R * (1 - r ^ n) + c_w * (((n : ℝ) + 1) * r ^ n - (n : ℝ) * r ^ (n + 1) - 1) / (mu - lam) := by
    field_simp [hml]
    ring
  rw [hdiff]
  constructor <;> intro h <;> linarith

/-- Dimensionally sharp upper threshold `C_{J,0}^3(R) = (R μ - c_w) (2 c_w - R μ) / (c_w μ)` for
Proposition 10 (`prop:pI,0:class`, Scenario 3 equilibrium `(P_I^*, 0)`). -/
def costNoBlindJoin3 (mu R c_w : ℝ) : ℝ :=
  (R * mu - c_w) * (2 * c_w - R * mu) / (c_w * mu)

lemma costNoBlindJoin3_def (mu R c_w : ℝ) :
    costNoBlindJoin3 mu R c_w = (R * mu - c_w) * (2 * c_w - R * mu) / (c_w * mu) := by
  dsimp only [costNoBlindJoin3]

@[simp]
lemma costNoBlindJoin3_apply (mu R c_w : ℝ) :
    costNoBlindJoin3 mu R c_w = (R * mu - c_w) * (2 * c_w - R * mu) / (c_w * mu) := by
  rw [costNoBlindJoin3_def]

/-- `C_{J,0}^3(c_w / μ) = 0` at the lower Scenario 3 endpoint (Section 4.3). -/
lemma costNoBlindJoin3_at_base {mu c_w : ℝ} (hmu : 0 < mu) :
    costNoBlindJoin3 mu (c_w / mu) c_w = 0 := by
  rw [costNoBlindJoin3_apply, div_mul_cancel₀ _ hmu.ne', sub_self, zero_mul, zero_div]

/-- The paper's printed formula `(R μ - c_w) (2 c_w - R μ) / μ` in `\eqref{eqn:defn_CJO}` and
`\eqref{eqn:t_cond_p_I_0}`, omitting the factor `c_w` in the denominator
(see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`). -/
def costNoBlindJoin3Paper (mu R c_w : ℝ) : ℝ :=
  (R * mu - c_w) * (2 * c_w - R * mu) / mu

lemma costNoBlindJoin3Paper_def (mu R c_w : ℝ) :
    costNoBlindJoin3Paper mu R c_w = (R * mu - c_w) * (2 * c_w - R * mu) / mu := by
  dsimp only [costNoBlindJoin3Paper]

/-- At the Scenario 3 / Scenario 2 boundary `R = c_w * (2 / μ - 1 / (μ + λ))`, `C_{J,0}^3(R)`
coincides with both `C_{I,1}^3(R)` and `C_{I,1}^{1,2}(R)` (Section 4.3). -/
lemma costNoBlindJoin3_eq_costAllInspect3_at_boundary {lam mu c_w : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) :
    costNoBlindJoin3 mu (c_w * (2 / mu - 1 / (mu + lam))) c_w =
      costAllInspect3 lam mu (c_w * (2 / mu - 1 / (mu + lam))) c_w := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  rw [costNoBlindJoin3_apply, costAllInspect3_apply]
  field_simp [hcw.ne', hmu.ne', hmplus.ne']
  ring

/-- Proportion `(C_{J,0}^3(R) - C_{I,1}^3(R)) / (C_{I,0}^{2,3}(R) - C_{I,1}^3(R))` of the
intermediate inspection-cost region where the Scenario 3 equilibrium has `P_J = 0`
(Section 4.3). -/
def scenario3NoBlindJoinProp (lam mu R c_w : ℝ) : ℝ :=
  (costNoBlindJoin3 mu R c_w - costAllInspect3 lam mu R c_w) /
    (costNoInspect23 mu R c_w - costAllInspect3 lam mu R c_w)

lemma scenario3NoBlindJoinProp_def (lam mu R c_w : ℝ) :
    scenario3NoBlindJoinProp lam mu R c_w =
      (costNoBlindJoin3 mu R c_w - costAllInspect3 lam mu R c_w) /
        (costNoInspect23 mu R c_w - costAllInspect3 lam mu R c_w) := by
  dsimp only [scenario3NoBlindJoinProp]

private lemma scenario3NoBlindJoinProp_eq_on_Ioc {lam mu c_w : ℝ} (hlam : 0 < lam)
    (hlmu : lam < mu) (hcw : 0 < c_w) {R : ℝ}
    (hR : R ∈ Set.Ioc (c_w / mu) (c_w * (2 / mu - 1 / (mu + lam)))) :
    0 < R * mu / c_w - 1 ∧ R * mu / c_w - 1 < lam / mu ∧
      costNoInspect23 mu R c_w - costNoBlindJoin3 mu R c_w =
        (R * mu - c_w) ^ 3 / (R * c_w * mu ^ 2) ∧
      scenario3NoBlindJoinProp lam mu R c_w =
        (1 + (R * mu / c_w - 1)) * (lam / mu - (1 + lam / mu) * (R * mu / c_w - 1)) /
          (lam / mu - (R * mu / c_w - 1)) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  have hR_pos : 0 < R := lt_trans (div_pos hcw hmu) hR.1
  have hRmu_pos : 0 < R * mu - c_w := sub_pos.mpr ((div_lt_iff₀ hmu).1 hR.1)
  have hR_lt2 : R * mu ≤ ((1 + 1 : ℕ) : ℝ) * c_w := by
    have hlt2 : c_w * (2 / mu - 1 / (mu + lam)) < 2 * c_w / mu := by
      have hm := mul_lt_mul_of_pos_left (sub_lt_self (2 / mu) (one_div_pos.mpr hmplus)) hcw
      linarith [show c_w * (2 / mu) = 2 * c_w / mu by ring]
    push_cast; exact (le_div_iff₀ hmu).1 (hR.2.trans hlt2.le)
  have hn1 : naorThreshold mu R c_w = 1 :=
    (naorThreshold_eq_iff hcw le_rfl).2 ⟨by simpa using (div_lt_iff₀ hmu).1 hR.1, hR_lt2⟩
  have h23 : costNoInspect23 mu R c_w = c_w * (R * mu - c_w) / (R * mu ^ 2) := by
    rw [costNoInspect23_def, hn1]; simp only [Nat.cast_one, one_mul, pow_one]
    field_simp [hR_pos.ne', hmu.ne']
  have hu_pos : 0 < R * mu / c_w - 1 := sub_pos.mpr ((one_lt_div hcw).2 ((div_lt_iff₀ hmu).1 hR.1))
  have hu_lt : R * mu / c_w - 1 < lam / mu := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hcw]
    have h1 : R * mu * (mu + lam) ≤ c_w * (mu + 2 * lam) := by
      have hm := mul_le_mul_of_nonneg_right hR.2 (mul_pos hmu hmplus).le
      have hid : c_w * (2 / mu - 1 / (mu + lam)) * (mu * (mu + lam)) = c_w * (mu + 2 * lam) := by
        field_simp [hmu.ne', hmplus.ne']; ring
      linarith
    have h2 : c_w * (mu + 2 * lam) < (lam / mu + 1) * c_w * (mu + lam) := by
      have hd : (lam / mu + 1) * c_w * (mu + lam) - c_w * (mu + 2 * lam) = c_w * lam ^ 2 / mu := by
        field_simp [hmu.ne']; ring
      linarith [div_pos (mul_pos hcw (sq_pos_of_pos hlam)) hmu]
    exact (mul_lt_mul_iff_left₀ hmplus).mp (lt_of_le_of_lt h1 h2)
  have hident : c_w * (R * mu - c_w) / (R * mu ^ 2) - (R * mu - c_w) / (mu + lam) =
      c_w * (R * mu - c_w) * (lam / mu - (R * mu / c_w - 1)) / (R * mu * (mu + lam)) := by
    field_simp [hR_pos.ne', hmu.ne', hmplus.ne', hcw.ne']; ring
  refine ⟨hu_pos, hu_lt, ?_, ?_⟩
  · rw [h23, costNoBlindJoin3_apply]; field_simp [hR_pos.ne', hcw.ne', hmu.ne']; ring
  · rw [scenario3NoBlindJoinProp_def, costNoBlindJoin3_apply, costAllInspect3_apply, h23, hident]
    field_simp [(sub_pos.mpr hu_lt).ne', hRmu_pos.ne', hR_pos.ne', hcw.ne', hmu.ne', hmplus.ne']
    ring

/-- Properties of `scenario3NoBlindJoinProp` on `(c_w / μ, c_w * (2 / μ - 1 / (μ + λ))]`:
`C_{I,1}^3 < C_{J,0}^3 < C_{I,0}^{2,3}` and proportion in `(0, 1)` on the interior, strict
antitonicity on `(R0, R1]`, right limit `1` at `R0`, and value `0` at `R1` (Section 4.3). -/
theorem scenario3NoBlindJoinProp_props {lam mu c_w : ℝ} (hlam : 0 < lam) (hlmu : lam < mu)
    (hcw : 0 < c_w) :
    let R0 := c_w / mu
    let R1 := c_w * (2 / mu - 1 / (mu + lam))
    (∀ R ∈ Set.Ioo R0 R1,
      costAllInspect3 lam mu R c_w < costNoBlindJoin3 mu R c_w ∧
      costNoBlindJoin3 mu R c_w < costNoInspect23 mu R c_w ∧
      0 < scenario3NoBlindJoinProp lam mu R c_w ∧
      scenario3NoBlindJoinProp lam mu R c_w < 1) ∧
    StrictAntiOn (fun R ↦ scenario3NoBlindJoinProp lam mu R c_w) (Set.Ioc R0 R1) ∧
    Filter.Tendsto (fun R ↦ scenario3NoBlindJoinProp lam mu R c_w)
      (nhdsWithin R0 (Set.Ioi R0)) (nhds 1) ∧
    scenario3NoBlindJoinProp lam mu R1 c_w = 0 := by
  intro R0 R1
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  have hR01 : R0 < R1 := by
    have hdiff : R1 - R0 = c_w * lam / (mu * (mu + lam)) := by
      dsimp only [R0, R1]; field_simp [hmu.ne', hmplus.ne']; ring
    linarith [div_pos (mul_pos hcw hlam) (mul_pos hmu hmplus)]
  refine ⟨fun R hR ↦ ?_, fun Ra hRa Rb hRb hRab ↦ ?_, ?_, ?_⟩
  · have hsub := scenario3NoBlindJoinProp_eq_on_Ioc hlam hlmu hcw ⟨hR.1, hR.2.le⟩
    have hBA : costNoBlindJoin3 mu R c_w - costAllInspect3 lam mu R c_w =
        mu / c_w * (R - R0) * (R1 - R) := by
      rw [costNoBlindJoin3_apply, costAllInspect3_apply]
      dsimp only [R0, R1]; field_simp [hcw.ne', hmu.ne', hmplus.ne']; ring
    have hBA_pos : 0 < costNoBlindJoin3 mu R c_w - costAllInspect3 lam mu R c_w := by
      rw [hBA]; exact mul_pos (mul_pos (div_pos hmu hcw) (sub_pos.mpr hR.1)) (sub_pos.mpr hR.2)
    have hCB_pos : 0 < costNoInspect23 mu R c_w - costNoBlindJoin3 mu R c_w := by
      rw [hsub.2.2.1]
      have hR_pos : 0 < R := lt_trans (div_pos hcw hmu) hR.1
      have hRmu : 0 < R * mu - c_w := sub_pos.mpr ((div_lt_iff₀ hmu).1 hR.1)
      positivity
    have hCA_pos : 0 < costNoInspect23 mu R c_w - costAllInspect3 lam mu R c_w := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [scenario3NoBlindJoinProp_def]; exact div_pos hBA_pos hCA_pos
    · rw [scenario3NoBlindJoinProp_def, div_lt_one hCA_pos]; linarith
  · have ha := scenario3NoBlindJoinProp_eq_on_Ioc hlam hlmu hcw hRa
    have hb := scenario3NoBlindJoinProp_eq_on_Ioc hlam hlmu hcw hRb
    dsimp only; rw [ha.2.2.2, hb.2.2.2]
    set ua := Ra * mu / c_w - 1; set ub := Rb * mu / c_w - 1; set r := lam / mu
    have hua_lt : ua < ub := by
      dsimp only [ua, ub]
      linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hRab hmu) hcw]
    have hdiff : (1 + ua) * (r - (1 + r) * ua) / (r - ua) -
        (1 + ub) * (r - (1 + r) * ub) / (r - ub) =
        (r + 1) * (ub - ua) * (ua * (r - ub) + r * ub) / ((r - ua) * (r - ub)) := by
      field_simp [(sub_pos.mpr ha.2.1).ne', (sub_pos.mpr hb.2.1).ne']; ring
    have hpos : 0 < (r + 1) * (ub - ua) * (ua * (r - ub) + r * ub) / ((r - ua) * (r - ub)) := by
      have hr : 0 < r := div_pos hlam hmu
      have hua0 : 0 < ua := ha.1; have hub0 : 0 < ub := hb.1
      have hru_a : 0 < r - ua := sub_pos.mpr ha.2.1
      have hru_b : 0 < r - ub := sub_pos.mpr hb.2.1
      have huba : 0 < ub - ua := sub_pos.mpr hua_lt
      positivity
    linarith
  · let g : ℝ → ℝ := fun R ↦ (1 + (R * mu / c_w - 1)) *
        (lam / mu - (1 + lam / mu) * (R * mu / c_w - 1)) / (lam / mu - (R * mu / c_w - 1))
    have hg_at : g R0 = 1 := by dsimp only [g, R0]; field_simp [hlam.ne', hmu.ne', hcw.ne']; ring
    have hden_ne : lam / mu - (R0 * mu / c_w - 1) ≠ 0 := by
      dsimp only [R0]; rw [div_mul_cancel₀ _ hmu.ne', div_self hcw.ne', sub_self, sub_zero]
      exact div_ne_zero hlam.ne' hmu.ne'
    have htend : Filter.Tendsto g (nhdsWithin R0 (Set.Ioi R0)) (nhds 1) := by
      rw [← hg_at]; exact (by dsimp only [g]; fun_prop (disch := exact hden_ne) :
        ContinuousAt g R0).continuousWithinAt
    exact htend.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hR01) fun R hR ↦
      (scenario3NoBlindJoinProp_eq_on_Ioc hlam hlmu hcw ⟨hR.1, hR.2.le⟩).2.2.2.symm)
  · rw [scenario3NoBlindJoinProp_def, costNoBlindJoin3_eq_costAllInspect3_at_boundary hlam hlmu hcw,
      sub_self, zero_div]

end

end Papers.arxiv_2503_13232
