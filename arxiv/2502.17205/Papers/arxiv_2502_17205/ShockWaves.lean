module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ElementaryWaves
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Shock Waves, Lax Entropy Conditions, and Temple-Field Property

This module formalizes the second half of Section 5.1 (`S_2def`–`eq: 24b`) of Rahul Barthwal and
Christian Rohde, *A hyperbolic model for two-layer thin film flow with a perfectly soluble
anti-surfactant* (`arXiv:2502.17205`, DOI `10.1137/25m1736992`).

## Main declarations

* `shock2Phi`, `shock2Speed`, `InShock2Curve`, `satisfiesRankineHugoniot_shock2`,
  `laxEntropy2_iff`: 2-shock curve $S_2$ (`S_2def`), Rankine–Hugoniot verification, and
  equivalence with the Lax entropy conditions (`eq: 25`).
* `shock4Speed`, `InShock4Curve`, `satisfiesRankineHugoniot_shock4`, `laxEntropy4_iff`:
  4-shock curve $S_4$ (`eq: 24b`), Rankine–Hugoniot verification, and Lax entropy equivalence.
* `fourth_field_temple_property`, `second_field_not_temple`: proof that the 4th characteristic
  field is a Temple field while the 2nd characteristic field is not.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-! ### Shock wave curves and Lax entropy conditions -/

/-- Nonlinear jump function $\Phi(f_l, b_l, g_l, q_l, f, b, g, q)$ defining the 2-shock curve
$S_2$ (`S_2def`). -/
def shock2Phi (fl bl gl ql f b g q : ℝ) : ℝ :=
  (2 * fl / (bl * (fl ^ 2 + fl * f + f ^ 2))) *
    ((1 / 2 : ℝ) * g ^ 2 * q - (1 / 2 : ℝ) * gl ^ 2 * ql + f * b * g - fl * bl * gl)

lemma shock2Phi_def (fl bl gl ql f b g q : ℝ) :
    shock2Phi fl bl gl ql f b g q =
      (2 * fl / (bl * (fl ^ 2 + fl * f + f ^ 2))) *
        ((1 / 2 : ℝ) * g ^ 2 * q - (1 / 2 : ℝ) * gl ^ 2 * ql + f * b * g - fl * bl * gl) := by
  unfold shock2Phi
  rfl

/-- Propagation speed $\sigma_2 = \frac{b_l (f_l^2 + f_l f + f^2)}{2 f_l}$ of a 2-shock wave
(`S_2def`). -/
def shock2Speed (Ul U : State) : ℝ :=
  Ul 1 * ((Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2) / (2 * Ul 0)

@[simp] lemma shock2Speed_apply (Ul U : State) :
    shock2Speed Ul U = Ul 1 * ((Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2) / (2 * Ul 0) := by
  unfold shock2Speed
  rfl

/-- States $\mathbf{U}$ lying on the entropy-admissible 2-shock curve $S_2$ emanating from
$\mathbf{U}_l$ (`S_2def`). -/
def InShock2Curve (Ul U : State) : Prop :=
  U 0 / U 1 = Ul 0 / Ul 1 ∧
  U 2 / U 3 = Ul 2 / Ul 3 ∧
  U 2 = Ul 2 + shock2Phi (Ul 0) (Ul 1) (Ul 2) (Ul 3) (U 0) (U 1) (U 2) (U 3) ∧
  U 0 * U 1 < Ul 0 * Ul 1

lemma inShock2Curve_iff (Ul U : State) :
    InShock2Curve Ul U ↔
      U 0 / U 1 = Ul 0 / Ul 1 ∧
      U 2 / U 3 = Ul 2 / Ul 3 ∧
      U 2 = Ul 2 + shock2Phi (Ul 0) (Ul 1) (Ul 2) (Ul 3) (U 0) (U 1) (U 2) (U 3) ∧
      U 0 * U 1 < Ul 0 * Ul 1 := by
  unfold InShock2Curve
  rfl

/-- Every pair $(\mathbf{U}_l, \mathbf{U})$ on the 2-shock curve $S_2$ in $\mathcal{U}$ satisfies
the Rankine–Hugoniot jump condition with speed $\sigma_2$ (`S_2def`, `eq: 4.8`). -/
theorem satisfiesRankineHugoniot_shock2 {Ul U : State} (hUl : InStateSpace Ul)
    (hU : InStateSpace U) (hS2 : InShock2Curve Ul U) :
    SatisfiesRankineHugoniot (shock2Speed Ul U) Ul U := by
  rw [inStateSpace_iff] at hUl hU
  rcases hUl with ⟨hfl, hbl, hgl, hql, _⟩
  rcases hU with ⟨hf, hb, hg, hq, _⟩
  rw [inShock2Curve_iff] at hS2
  rcases hS2 with ⟨hfb_ratio, hgq_ratio, hg_phi, _⟩
  have hfl0 : Ul 0 ≠ 0 := hfl.ne'
  have hbl0 : Ul 1 ≠ 0 := hbl.ne'
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hql0 : Ul 3 ≠ 0 := hql.ne'
  have hb0 : U 1 ≠ 0 := hb.ne'
  have hq0 : U 3 ≠ 0 := hq.ne'
  have hfb_cross : U 0 * Ul 1 = Ul 0 * U 1 := (div_eq_div_iff hb0 hbl0).mp hfb_ratio
  have hgq_cross : U 2 * Ul 3 = Ul 2 * U 3 := (div_eq_div_iff hq0 hql0).mp hgq_ratio
  have hpoly_ne : (Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2 ≠ 0 := by positivity
  rw [shock2Phi_def] at hg_phi
  have hcomp2 :
      shock2Speed Ul U * (U 2 - Ul 2) =
        ((1 / 2 : ℝ) * (U 2) ^ 2 * U 3 + U 0 * U 1 * U 2) -
          ((1 / 2 : ℝ) * (Ul 2) ^ 2 * Ul 3 + Ul 0 * Ul 1 * Ul 2) := by
    have hdiff : U 2 - Ul 2 =
        (2 * Ul 0 / (Ul 1 * ((Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2))) *
          ((1 / 2 : ℝ) * (U 2) ^ 2 * U 3 - (1 / 2 : ℝ) * (Ul 2) ^ 2 * Ul 3 +
            U 0 * U 1 * U 2 - Ul 0 * Ul 1 * Ul 2) := by linarith
    rw [hdiff, shock2Speed_apply]
    field_simp
    ring
  rw [satisfiesRankineHugoniot_iff]
  refine ⟨?_, ?_, hcomp2, ?_⟩
  · simp only [shock2Speed_apply]
    have hcube : ((Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2) * (U 0 - Ul 0) =
        (U 0) ^ 3 - (Ul 0) ^ 3 := by ring
    calc
      Ul 1 * ((Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2) / (2 * Ul 0) * (U 0 - Ul 0)
        = Ul 1 * ((U 0) ^ 3 - (Ul 0) ^ 3) / (2 * Ul 0) := by
          rw [div_mul_eq_mul_div, mul_assoc (Ul 1), hcube]
      _ = ((U 0 * Ul 1) * (U 0) ^ 2 - Ul 0 * (Ul 0) ^ 2 * Ul 1) / (2 * Ul 0) := by ring
      _ = ((Ul 0 * U 1) * (U 0) ^ 2 - Ul 0 * (Ul 0) ^ 2 * Ul 1) / (2 * Ul 0) := by rw [hfb_cross]
      _ = 1 / 2 * (U 0) ^ 2 * U 1 - 1 / 2 * (Ul 0) ^ 2 * Ul 1 := by field_simp
  · simp only [shock2Speed_apply]
    have hb_eq : U 1 = U 0 * Ul 1 / Ul 0 := by field_simp; linarith [hfb_cross]
    rw [hb_eq]
    field_simp
    ring
  · have hq_eq : U 3 = U 2 * Ul 3 / Ul 2 := by field_simp; linarith [hgq_cross]
    calc
      shock2Speed Ul U * (U 3 - Ul 3)
        = (Ul 3 / Ul 2) * (shock2Speed Ul U * (U 2 - Ul 2)) := by
          rw [hq_eq]; field_simp
      _ = (Ul 3 / Ul 2) * (((1 / 2 : ℝ) * (U 2) ^ 2 * U 3 + U 0 * U 1 * U 2) -
            ((1 / 2 : ℝ) * (Ul 2) ^ 2 * Ul 3 + Ul 0 * Ul 1 * Ul 2)) := by rw [hcomp2]
      _ = ((1 / 2 : ℝ) * U 2 * (U 3) ^ 2 + U 0 * U 1 * U 3) -
            ((1 / 2 : ℝ) * Ul 2 * (Ul 3) ^ 2 + Ul 0 * Ul 1 * Ul 3) := by
          rw [hq_eq]; field_simp

private lemma cubic_mean_bounds {x y c : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    (c * (3 * x ^ 2) < c * (y ^ 2 + y * x + x ^ 2) ∧
      c * (y ^ 2 + y * x + x ^ 2) < c * (3 * y ^ 2) ∧
      c * (y ^ 2) < c * (y ^ 2 + y * x + x ^ 2)) ↔ x < y := by
  constructor
  · rintro ⟨_, hlt2, _⟩
    have hnum : y ^ 2 + y * x + x ^ 2 < 3 * y ^ 2 := by
      by_contra hge
      push Not at hge
      linarith [mul_le_mul_of_nonneg_left hge hc.le]
    nlinarith
  · intro hlt
    refine ⟨mul_lt_mul_of_pos_left (by nlinarith) hc,
      mul_lt_mul_of_pos_left (by nlinarith) hc,
      mul_lt_mul_of_pos_left (by nlinarith) hc⟩

/-- Equivalence of the Lax 2-shock entropy inequalities (`eq: 25`)
$\lambda_2(\mathbf{U}) < \sigma_2 < \lambda_2(\mathbf{U}_l)$ and
$\lambda_1(\mathbf{U}_l) < \sigma_2$ with $f b < f_l b_l$ for states on $\mathcal{U}$
satisfying $f/b = f_l/b_l$. -/
theorem laxEntropy2_iff {Ul U : State} (hUl : InStateSpace Ul) (hU : InStateSpace U)
    (hfb_ratio : U 0 / U 1 = Ul 0 / Ul 1) :
    (eigenval2 U < shock2Speed Ul U ∧
      shock2Speed Ul U < eigenval2 Ul ∧
      eigenval1 Ul < shock2Speed Ul U) ↔ U 0 * U 1 < Ul 0 * Ul 1 := by
  rw [inStateSpace_iff] at hUl hU
  rcases hUl with ⟨hfl, hbl, _, _, _⟩
  rcases hU with ⟨hf, hb, _, _, _⟩
  have hfl0 : Ul 0 ≠ 0 := hfl.ne'
  have hbl0 : Ul 1 ≠ 0 := hbl.ne'
  have hb0 : U 1 ≠ 0 := hb.ne'
  have hfb_cross : U 0 * Ul 1 = Ul 0 * U 1 := (div_eq_div_iff hb0 hbl0).mp hfb_ratio
  have hb_eq : U 1 = U 0 * Ul 1 / Ul 0 := by field_simp; linarith [hfb_cross]
  have heig2U : eigenval2 U = (Ul 1 / (2 * Ul 0)) * (3 * (U 0) ^ 2) := by
    simp only [eigenval2_apply, hb_eq]; field_simp
  have heig2Ul : eigenval2 Ul = (Ul 1 / (2 * Ul 0)) * (3 * (Ul 0) ^ 2) := by
    simp only [eigenval2_apply]; field_simp
  have heig1Ul : eigenval1 Ul = (Ul 1 / (2 * Ul 0)) * ((Ul 0) ^ 2) := by
    simp only [eigenval1_apply]; field_simp
  have hsig : shock2Speed Ul U =
      (Ul 1 / (2 * Ul 0)) * ((Ul 0) ^ 2 + Ul 0 * U 0 + (U 0) ^ 2) := by
    simp only [shock2Speed_apply]; ring
  have hc : 0 < Ul 1 / (2 * Ul 0) := by positivity
  have hfb_lt_iff : U 0 * U 1 < Ul 0 * Ul 1 ↔ U 0 < Ul 0 := by
    have hprod : U 0 * U 1 = (Ul 1 / Ul 0) * (U 0) ^ 2 := by rw [hb_eq]; ring
    have hprod_l : Ul 0 * Ul 1 = (Ul 1 / Ul 0) * (Ul 0) ^ 2 := by field_simp
    rw [hprod, hprod_l]
    exact ⟨fun hlt ↦ by
      have : (U 0) ^ 2 < (Ul 0) ^ 2 := lt_of_mul_lt_mul_left hlt (by positivity)
      nlinarith,
      fun hlt ↦ mul_lt_mul_of_pos_left (by nlinarith) (by positivity)⟩
  rw [hfb_lt_iff, heig2U, heig2Ul, heig1Ul, hsig]
  exact cubic_mean_bounds hc hf hfl

/-- Propagation speed $\sigma_4 = f_l b_l + \frac{q_l (g_l^2 + g_l g + g^2)}{2 g_l}$ of a
4-shock wave (`eq: 24b`). -/
def shock4Speed (Ul U : State) : ℝ :=
  Ul 0 * Ul 1 + Ul 3 * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) / (2 * Ul 2)

@[simp] lemma shock4Speed_apply (Ul U : State) :
    shock4Speed Ul U =
      Ul 0 * Ul 1 + Ul 3 * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) / (2 * Ul 2) := by
  unfold shock4Speed
  rfl

/-- States $\mathbf{U}$ lying on the entropy-admissible 4-shock curve $S_4$ emanating from
$\mathbf{U}_l$ (`eq: 24b`). -/
def InShock4Curve (Ul U : State) : Prop :=
  U 3 / U 2 = Ul 3 / Ul 2 ∧ U 0 = Ul 0 ∧ U 1 = Ul 1 ∧ U 2 * U 3 < Ul 2 * Ul 3

lemma inShock4Curve_iff (Ul U : State) :
    InShock4Curve Ul U ↔
      U 3 / U 2 = Ul 3 / Ul 2 ∧ U 0 = Ul 0 ∧ U 1 = Ul 1 ∧ U 2 * U 3 < Ul 2 * Ul 3 := by
  unfold InShock4Curve
  rfl

/-- Every pair $(\mathbf{U}_l, \mathbf{U})$ on the 4-shock curve $S_4$ in $\mathcal{U}$ satisfies
the Rankine–Hugoniot jump condition with speed $\sigma_4$ (`eq: 24b`, `eq: 4.8`). -/
theorem satisfiesRankineHugoniot_shock4 {Ul U : State} (hUl : InStateSpace Ul)
    (hU : InStateSpace U) (hS4 : InShock4Curve Ul U) :
    SatisfiesRankineHugoniot (shock4Speed Ul U) Ul U := by
  rw [inStateSpace_iff] at hUl hU
  rcases hUl with ⟨_, _, hgl, _, _⟩
  rcases hU with ⟨_, _, hg, _, _⟩
  rw [inShock4Curve_iff] at hS4
  rcases hS4 with ⟨hqg_ratio, hf, hb, _⟩
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hg0 : U 2 ≠ 0 := hg.ne'
  have hqg_cross : U 3 * Ul 2 = Ul 3 * U 2 := (div_eq_div_iff hg0 hgl0).mp hqg_ratio
  have hq_eq : U 3 = U 2 * Ul 3 / Ul 2 := by field_simp; linarith [hqg_cross]
  rw [satisfiesRankineHugoniot_iff]
  simp only [shock4Speed_apply, hf, hb]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · have hcube : ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) * (U 2 - Ul 2) =
        (U 2) ^ 3 - (Ul 2) ^ 3 := by ring
    calc
      (Ul 0 * Ul 1 + Ul 3 * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) / (2 * Ul 2)) * (U 2 - Ul 2)
        = Ul 0 * Ul 1 * (U 2 - Ul 2) +
            Ul 3 * ((U 2) ^ 3 - (Ul 2) ^ 3) / (2 * Ul 2) := by
          rw [add_mul, div_mul_eq_mul_div, mul_assoc (Ul 3), hcube]
      _ = ((1 / 2 : ℝ) * (U 2) ^ 2 * (U 2 * Ul 3 / Ul 2) + Ul 0 * Ul 1 * U 2) -
            ((1 / 2 : ℝ) * (Ul 2) ^ 2 * Ul 3 + Ul 0 * Ul 1 * Ul 2) := by
          field_simp; ring
      _ = ((1 / 2 : ℝ) * (U 2) ^ 2 * U 3 + Ul 0 * Ul 1 * U 2) -
            ((1 / 2 : ℝ) * (Ul 2) ^ 2 * Ul 3 + Ul 0 * Ul 1 * Ul 2) := by rw [← hq_eq]
  · rw [hq_eq]; field_simp; ring

/-- Equivalence of the Lax 4-shock entropy inequalities
$\lambda_4(\mathbf{U}) < \sigma_4 < \lambda_4(\mathbf{U}_l)$ and
$\lambda_3(\mathbf{U}_l) < \sigma_4$ with $g q < g_l q_l$ for states with $f = f_l$,
$b = b_l$, and $q/g = q_l/g_l$. -/
theorem laxEntropy4_iff {Ul U : State} (hUl : InStateSpace Ul) (hU : InStateSpace U)
    (hf : U 0 = Ul 0) (hb : U 1 = Ul 1) (hqg_ratio : U 3 / U 2 = Ul 3 / Ul 2) :
    (eigenval4 U < shock4Speed Ul U ∧
      shock4Speed Ul U < eigenval4 Ul ∧
      eigenval3 Ul < shock4Speed Ul U) ↔ U 2 * U 3 < Ul 2 * Ul 3 := by
  rw [inStateSpace_iff] at hUl hU
  rcases hUl with ⟨_, _, hgl, hql, _⟩
  rcases hU with ⟨_, _, hg, _, _⟩
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hg0 : U 2 ≠ 0 := hg.ne'
  have hqg_cross : U 3 * Ul 2 = Ul 3 * U 2 := (div_eq_div_iff hg0 hgl0).mp hqg_ratio
  have hq_eq : U 3 = U 2 * Ul 3 / Ul 2 := by field_simp; linarith [hqg_cross]
  have heig4U : eigenval4 U = Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * (3 * (U 2) ^ 2) := by
    simp only [eigenval4_apply, hf, hb, hq_eq]; field_simp
  have heig4Ul : eigenval4 Ul = Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * (3 * (Ul 2) ^ 2) := by
    simp only [eigenval4_apply]; field_simp
  have heig3Ul : eigenval3 Ul = Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2) := by
    simp only [eigenval3_apply]; field_simp
  have hsig : shock4Speed Ul U =
      Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) := by
    simp only [shock4Speed_apply]; ring
  have hc : 0 < Ul 3 / (2 * Ul 2) := by positivity
  have hgq_lt_iff : U 2 * U 3 < Ul 2 * Ul 3 ↔ U 2 < Ul 2 := by
    have hprod : U 2 * U 3 = (Ul 3 / Ul 2) * (U 2) ^ 2 := by rw [hq_eq]; ring
    have hprod_l : Ul 2 * Ul 3 = (Ul 3 / Ul 2) * (Ul 2) ^ 2 := by field_simp
    rw [hprod, hprod_l]
    constructor
    · intro hlt
      have hsq : (U 2) ^ 2 < (Ul 2) ^ 2 := lt_of_mul_lt_mul_left hlt (by positivity)
      nlinarith
    · intro hlt
      exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  rw [hgq_lt_iff, heig4U, heig4Ul, heig3Ul, hsig]
  have hshift :
      (Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * (3 * (U 2) ^ 2) <
        Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) ∧
      Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) <
        Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * (3 * (Ul 2) ^ 2) ∧
      Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2) <
        Ul 0 * Ul 1 + (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2)) ↔
      ((Ul 3 / (2 * Ul 2)) * (3 * (U 2) ^ 2) <
        (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) ∧
      (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2) <
        (Ul 3 / (2 * Ul 2)) * (3 * (Ul 2) ^ 2) ∧
      (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2) <
        (Ul 3 / (2 * Ul 2)) * ((Ul 2) ^ 2 + Ul 2 * U 2 + (U 2) ^ 2)) := by
    simp only [add_lt_add_iff_left]
  rw [hshift]
  exact cubic_mean_bounds hc hg hgl

/-- **Temple-field property (`sec: 5`, `eq: 24b`)**: for $\mathbf{U}_l, \mathbf{U} \in \mathcal{U}$,
$\mathbf{U}$ lies on the 4-shock curve $S_4(\mathbf{U}_l)$ or the 4-rarefaction curve
$R_4(\mathbf{U}_l)$ if and only if $\mathbf{U}$ lies on the affine line
$\mathbf{U}_l + s\,\mathbf{r}_4(\mathbf{U}_l)$ with $s > -q_l$. -/
theorem fourth_field_temple_property {Ul U : State} (hUl : InStateSpace Ul)
    (hU : InStateSpace U) :
    (InShock4Curve Ul U ∨ InRarefaction4Curve Ul U) ↔
      ∃ s : ℝ, -Ul 3 < s ∧ U = Ul + s • rightEigenvector4 Ul := by
  rw [inStateSpace_iff] at hUl hU
  rcases hUl with ⟨_, _, hgl, hql, _⟩
  rcases hU with ⟨_, _, hg, hq, _⟩
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hql0 : Ul 3 ≠ 0 := hql.ne'
  have hg0 : U 2 ≠ 0 := hg.ne'
  have hq0 : U 3 ≠ 0 := hq.ne'
  constructor
  · rintro (hS4 | hR4)
    · rw [inShock4Curve_iff] at hS4
      rcases hS4 with ⟨hqg_ratio, hf, hb, _⟩
      have hcross : U 3 * Ul 2 = Ul 3 * U 2 := (div_eq_div_iff hg0 hgl0).mp hqg_ratio
      refine ⟨U 3 - Ul 3, by linarith, ?_⟩
      ext i
      fin_cases i
      · simp [hf, rightEigenvector4_apply]
      · simp [hb, rightEigenvector4_apply]
      · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          rightEigenvector4_apply, mkState_two]
        field_simp
        linarith
      · simp [rightEigenvector4_apply]
    · rw [inRarefaction4Curve_iff] at hR4
      rcases hR4 with ⟨hgq_ratio, hf, hb, _⟩
      have hcross : U 2 * Ul 3 = Ul 2 * U 3 := (div_eq_div_iff hq0 hql0).mp hgq_ratio
      refine ⟨U 3 - Ul 3, by linarith, ?_⟩
      ext i
      fin_cases i
      · simp [hf, rightEigenvector4_apply]
      · simp [hb, rightEigenvector4_apply]
      · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          rightEigenvector4_apply, mkState_two]
        field_simp
        linarith
      · simp [rightEigenvector4_apply]
  · rintro ⟨s, hs, hline⟩
    have hf : U 0 = Ul 0 := by
      simpa [rightEigenvector4_apply] using congrFun hline 0
    have hb : U 1 = Ul 1 := by
      simpa [rightEigenvector4_apply] using congrFun hline 1
    have hg_eq : U 2 = Ul 2 + s * (Ul 2 / Ul 3) := by
      simpa [rightEigenvector4_apply] using congrFun hline 2
    have hq_eq : U 3 = Ul 3 + s := by
      simpa [rightEigenvector4_apply] using congrFun hline 3
    have hcross : U 2 * Ul 3 = Ul 2 * U 3 := by
      rw [hg_eq, hq_eq]; field_simp
    rcases lt_or_ge (U 2 * U 3) (Ul 2 * Ul 3) with hlt | hge
    · left
      rw [inShock4Curve_iff]
      refine ⟨?_, hf, hb, hlt⟩
      rw [div_eq_div_iff hg0 hgl0]
      linarith
    · right
      rw [inRarefaction4Curve_iff]
      refine ⟨?_, hf, hb, hge⟩
      rw [div_eq_div_iff hq0 hql0]
      exact hcross

/-- Unlike the 4th characteristic field, the 2nd characteristic field is not a Temple field:
the 2-shock and 2-rarefaction curves do not coincide with the affine line
$\mathbf{U}_l + s\,\mathbf{r}_2(\mathbf{U}_l)$. -/
theorem second_field_not_temple :
    ¬ ∀ (Ul U : State), InStateSpace Ul → InStateSpace U →
      ((InShock2Curve Ul U ∨ InRarefaction2Curve Ul U) ↔
        ∃ s : ℝ, U = Ul + s • rightEigenvector2 Ul) := by
  intro hall
  let Ul : State := mkState 1 1 2 2
  let U : State := Ul + (4 / 11 : ℝ) • rightEigenvector2 Ul
  have hUl : InStateSpace Ul := witness_inStateSpace
  have hU_vals : U 0 = 1 / 2 ∧ U 1 = 1 / 2 ∧ U 2 = 26 / 11 ∧ U 3 = 26 / 11 := by
    simp only [U, Ul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightEigenvector2_apply,
      mkState_zero, mkState_one, mkState_two, mkState_three]
    norm_num
  have hU : InStateSpace U := by
    rw [inStateSpace_iff, hU_vals.1, hU_vals.2.1, hU_vals.2.2.1, hU_vals.2.2.2]
    norm_num
  have hcurve := (hall Ul U hUl hU).mpr ⟨4 / 11, rfl⟩
  rcases hcurve with hS2 | hR2
  · rw [inShock2Curve_iff, shock2Phi_def] at hS2
    rcases hS2 with ⟨_, _, hg_phi, _⟩
    rw [hU_vals.1, hU_vals.2.1, hU_vals.2.2.1, hU_vals.2.2.2] at hg_phi
    simp only [Ul, mkState_zero, mkState_one, mkState_two, mkState_three] at hg_phi
    norm_num at hg_phi
  · rw [inRarefaction2Curve_iff] at hR2
    rcases hR2 with ⟨_, _, _, hle⟩
    rw [hU_vals.1, hU_vals.2.1] at hle
    simp only [Ul, mkState_zero, mkState_one] at hle
    norm_num at hle

end Papers.arxiv_2502_17205
