module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_19910.FactorGraph
public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $(2,3)$-Regular Log-Supermodular Graphical Models and SPA Fixed Points

Formalizes Sections V-A and V-B (`sec:class:log:supermodular:nfg:1:definition:1` and
`sec:class:log:supermodular:nfg:1:Bethe:1`) and Appendix B
(`app:proof:lemma:SPA:fixed:point:messages:1`) of Pascal O. Vontobel,
*Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers*
(`arXiv:2509.19910v1`).

## Main declarations

- `ternaryLogSupermodularPotential`: the symmetric ternary potential $f_0(a_1, a_2, a_3)$ equal to
  $1$ if $a_1 = a_2 = a_3$ and $\theta$ otherwise.
- `ternaryLogSupermodularPotential_symm`, `ternaryLogSupermodularPotential_logSupermodular`,
  `ternaryLogSupermodularPotential_isLogSupermodular`: permutation symmetry and log-supermodularity
  of $f_0$ on $\{0, 1\}^3$ for $0 < \theta \le 1$, bridging to
  `ProbabilityTheory.IsLogSupermodular`.
- `IsRegularTernaryLogSupermodularNFG`, `handshaking_three_mul_eq_two_mul`: closed $(2,3)$-regular
  normal factor graphs with local potential $f_0$ and the relation $3m = 2n$.
- `spaMessageRatioUpdate`, `spaFixedPointPoly`, `spaFixedPointPoly_at_fifth`,
  `spaFixedPointPlus`, `spaFixedPointMinus`: uniform SPA message fixed-point equation,
  phase transition at $\theta^* = 1/5$ (with triple root $\Lambda = 1$), explicit roots
  $\Lambda_0 = 1$ and $\Lambda_\pm$, reciprocity $\Lambda_- = \Lambda_+^{-1}$, and linear
  stability derivatives (Lemma 1 and Appendix B).
- `uniformSPAMessage_isSPAFixedPoint_iff`, `uniformSPAMessage_pm_isSPAFixedPoint`,
  `boundaryZeroMessage`, `uniformBoundaryMessage_not_isSPAFixedPoint`,
  `eq_of_homogeneous_isSPAFixedPoint`: complete classification of homogeneous SPA fixed-point
  messages on $(2,3)$-regular log-supermodular NFGs and exclusion of the $\Lambda = +\infty$
  boundary message (Lemma 1).
- `regularTernary_spaBethePartitionSum`: exact Bethe partition sum
  $Z_{\mathrm{B}}(\mathcal{N}) = (2 + 6\theta)^m / 2^n = ((2 + 6\theta)/\sqrt{8})^m$ for
  $1/5 \le \theta \le 1$ (Proposition 2).

## Source correspondence

- Section V-A (`sec:class:log:supermodular:nfg:1:definition:1`):
  `ternaryLogSupermodularPotential`, `ternaryLogSupermodularPotential_symm`,
  `ternaryLogSupermodularPotential_logSupermodular`,
  `ternaryLogSupermodularPotential_isLogSupermodular`, `IsRegularTernaryLogSupermodularNFG`,
  `handshaking_three_mul_eq_two_mul`.
- Lemma 1 (`lemma:SPA:fixed:point:messages:1`) and Appendix B
  (`app:proof:lemma:SPA:fixed:point:messages:1`): `spaFixedPointPoly_factor`,
  `spaFixedPointPoly_at_fifth`, `spaFixedPoint_regime_ge_fifth`, `spaFixedPoint_regime_lt_fifth`,
  `spaFixedPointMinus_eq_inv_plus`, `spaFixedPoint_stability_at_one`,
  `deriv_spaMessageRatioUpdate_at_pm`, `spaFixedPoint_stability_at_pm`,
  `uniformSPAMessage_isSPAFixedPoint_iff`, `uniformSPAMessage_pm_isSPAFixedPoint`,
  `boundaryZeroMessage`, `uniformBoundaryMessage_not_isSPAFixedPoint`,
  `eq_of_homogeneous_isSPAFixedPoint`.
- Proposition 2 (Section V-B): `uniformSPAMessage_one_isSPAFixedPoint`,
  `regularTernary_spaBethePartitionSum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19910

open scoped BigOperators

section TernaryPotential

/-- The symmetric ternary local potential $f_0 : \{0, 1\}^3 \to \mathbb{R}$ from Section V-A,
equal to $1$ when $a_1 = a_2 = a_3$ and $\theta$ otherwise. -/
def ternaryLogSupermodularPotential (θ : ℝ) (x : Fin 3 → Bool) : ℝ :=
  if x 0 = x 1 ∧ x 1 = x 2 then 1 else θ

@[simp]
theorem ternaryLogSupermodularPotential_zero (θ : ℝ) :
    ternaryLogSupermodularPotential θ (fun _ ↦ false) = 1 := by
  simp [ternaryLogSupermodularPotential]

@[simp]
theorem ternaryLogSupermodularPotential_one (θ : ℝ) :
    ternaryLogSupermodularPotential θ (fun _ ↦ true) = 1 := by
  simp [ternaryLogSupermodularPotential]

theorem ternaryLogSupermodularPotential_pos {θ : ℝ} (hθ : 0 < θ) (x : Fin 3 → Bool) :
    0 < ternaryLogSupermodularPotential θ x := by
  unfold ternaryLogSupermodularPotential
  split_ifs <;> linarith

/-- Symmetry of $f_0$ under all permutations $\sigma \in S_3$ (Section V-A). -/
theorem ternaryLogSupermodularPotential_symm (θ : ℝ) (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → Bool) :
    ternaryLogSupermodularPotential θ (x ∘ σ) = ternaryLogSupermodularPotential θ x := by
  unfold ternaryLogSupermodularPotential
  have hiff : ((x ∘ σ) 0 = (x ∘ σ) 1 ∧ (x ∘ σ) 1 = (x ∘ σ) 2) ↔
      (x 0 = x 1 ∧ x 1 = x 2) := by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    simp only [Function.comp_apply]
    generalize h0 : σ 0 = v0
    generalize h1 : σ 1 = v1
    generalize h2 : σ 2 = v2
    fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> simp_all <;> grind
  by_cases h1 : (x ∘ σ) 0 = (x ∘ σ) 1 ∧ (x ∘ σ) 1 = (x ∘ σ) 2 <;>
    by_cases h2 : x 0 = x 1 ∧ x 1 = x 2 <;> simp_all; grind

/-- Log-supermodularity of $f_0$ on the Boolean lattice $\{0, 1\}^3$ for $0 < \theta \le 1$:
$$f_0(\mathbf{a} \vee \mathbf{b}) \cdot f_0(\mathbf{a} \wedge \mathbf{b})
\ge f_0(\mathbf{a}) \cdot f_0(\mathbf{b}).$$ -/
theorem ternaryLogSupermodularPotential_logSupermodular {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (a b : Fin 3 → Bool) :
    ternaryLogSupermodularPotential θ (fun i ↦ a i || b i) *
      ternaryLogSupermodularPotential θ (fun i ↦ a i && b i) ≥
      ternaryLogSupermodularPotential θ a * ternaryLogSupermodularPotential θ b := by
  rcases ha0 : a 0 with _ | _ <;> rcases ha1 : a 1 with _ | _ <;> rcases ha2 : a 2 with _ | _ <;>
    rcases hb0 : b 0 with _ | _ <;> rcases hb1 : b 1 with _ | _ <;> rcases hb2 : b 2 with _ | _ <;>
    simp only [ternaryLogSupermodularPotential, ha0, ha1, ha2, hb0, hb1, hb2, Bool.false_or,
      Bool.true_or, Bool.false_and, Bool.true_and, and_self, and_false, false_and, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, mul_one, one_mul, ge_iff_le]
  all_goals nlinarith

/-- Bridge to canonical `ProbabilityTheory.IsLogSupermodular` for the symmetric ternary potential
$f_0$ on the Boolean lattice $\{0, 1\}^3$ with $0 < \theta \le 1$. -/
theorem ternaryLogSupermodularPotential_isLogSupermodular {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ProbabilityTheory.IsLogSupermodular (ternaryLogSupermodularPotential θ) := by
  rw [ProbabilityTheory.isLogSupermodular_iff]
  refine ⟨fun x ↦ (ternaryLogSupermodularPotential_pos hθ0 x).le, fun a b ↦ ?_⟩
  exact ternaryLogSupermodularPotential_logSupermodular hθ0 hθ1 a b

/-- Predicate stating that a closed binary normal factor graph $\mathcal{N}$ belongs to the
$(2,3)$-regular class of Section V-A with parameter `θ`: every function node has degree $3$ and
local potential $f_0$. -/
structure IsRegularTernaryLogSupermodularNFG {F E : Type*}
    (N : NormalFactorGraph F Empty E Bool) (θ : ℝ) : Prop where
  /-- Every function node has degree $3$. -/
  arity_eq_three : ∀ f : F, N.arity f = 3
  /-- Every function node represents the symmetric ternary potential $f_0$. -/
  potential_eq : ∀ (f : F) (x : Fin (N.arity f) → Bool),
    N.potential f x =
      ternaryLogSupermodularPotential θ (fun i ↦ x ⟨i.1, (arity_eq_three f).symm ▸ i.2⟩)

/-- Handshaking identity in Section V-A: $3m = 2n$, where $m = |F|$ is the number of degree-$3$
function nodes and $n = |E|$ is the number of full edges. -/
theorem handshaking_three_mul_eq_two_mul {F E : Type*} [Fintype F] [Fintype E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) :
    3 * Fintype.card F = 2 * Fintype.card E := by
  have hcard := Fintype.card_congr N.portEquiv
  simp only [Fintype.card_sigma, hN.arity_eq_three, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_sum, Fintype.card_empty, zero_add,
    Fintype.card_prod, Fintype.card_bool] at hcard
  linarith

end TernaryPotential

section SPAFixedPoints

/-! ### Lemma 1 (`lemma:SPA:fixed:point:messages:1`) and Appendix B -/

/-- The uniform SPA message ratio update map
$$\Lambda \mapsto \frac{\Lambda^2 + 2\theta\Lambda + \theta}{\theta\Lambda^2 + 2\theta\Lambda + 1}$$
from Appendix B (`app:proof:lemma:SPA:fixed:point:messages:1`). -/
noncomputable def spaMessageRatioUpdate (θ Λ : ℝ) : ℝ :=
  (Λ ^ 2 + 2 * θ * Λ + θ) / (θ * Λ ^ 2 + 2 * θ * Λ + 1)

/-- The cubic fixed-point polynomial
$$P_\theta(\Lambda) = \Lambda^3 + (2 - \theta^{-1})\Lambda^2 + (\theta^{-1} - 2)\Lambda - 1$$
from Equation (13) (`eq:SPA:fixed:point:Lambda:1`). -/
noncomputable def spaFixedPointPoly (θ Λ : ℝ) : ℝ :=
  Λ ^ 3 + (2 - θ⁻¹) * Λ ^ 2 + (θ⁻¹ - 2) * Λ - 1

/-- Factorization of Equation (13) in Appendix B:
$$P_\theta(\Lambda) = (\Lambda - 1)\bigl(\Lambda^2 + (3 - \theta^{-1})\Lambda + 1\bigr).$$ -/
theorem spaFixedPointPoly_factor (θ Λ : ℝ) :
    spaFixedPointPoly θ Λ = (Λ - 1) * (Λ ^ 2 + (3 - θ⁻¹) * Λ + 1) := by
  simp only [spaFixedPointPoly]
  ring

/-- Triple-root factorization at the critical parameter $\theta = 1/5$ (Appendix B):
$$P_{1/5}(\Lambda) = (\Lambda - 1)^3.$$ -/
theorem spaFixedPointPoly_at_fifth (Λ : ℝ) :
    spaFixedPointPoly (1 / 5) Λ = (Λ - 1) ^ 3 := by
  simp only [spaFixedPointPoly]
  norm_num
  ring

/-- Equivalence between the SPA message ratio fixed-point equation and $P_\theta(\Lambda) = 0$
for $\theta > 0$ and $\Lambda \ge 0$ (Appendix B). -/
theorem spaMessageRatioUpdate_eq_self_iff {θ Λ : ℝ} (hθ : 0 < θ) (hΛ : 0 ≤ Λ) :
    spaMessageRatioUpdate θ Λ = Λ ↔ spaFixedPointPoly θ Λ = 0 := by
  have hden : 0 < θ * Λ ^ 2 + 2 * θ * Λ + 1 := by positivity
  simp only [spaMessageRatioUpdate, spaFixedPointPoly, div_eq_iff hden.ne']
  constructor
  · intro h
    have hmul : θ * (Λ ^ 3 + (2 - θ⁻¹) * Λ ^ 2 + (θ⁻¹ - 2) * Λ - 1) = 0 := by
      have hinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
      calc
        θ * (Λ ^ 3 + (2 - θ⁻¹) * Λ ^ 2 + (θ⁻¹ - 2) * Λ - 1) =
          θ * Λ ^ 3 + 2 * θ * Λ ^ 2 - (θ * θ⁻¹) * Λ ^ 2 + (θ * θ⁻¹) * Λ -
            2 * θ * Λ - θ := by ring
        _ = (θ * Λ ^ 2 + 2 * θ * Λ + 1) * Λ - (Λ ^ 2 + 2 * θ * Λ + θ) := by
          rw [hinv]
          ring
        _ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hθ.ne'
  · intro h
    have hinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
    have hmul : θ * (Λ ^ 3 + (2 - θ⁻¹) * Λ ^ 2 + (θ⁻¹ - 2) * Λ - 1) = 0 := by rw [h, mul_zero]
    have h' : (θ * Λ ^ 2 + 2 * θ * Λ + 1) * Λ - (Λ ^ 2 + 2 * θ * Λ + θ) = 0 := by
      calc
        (θ * Λ ^ 2 + 2 * θ * Λ + 1) * Λ - (Λ ^ 2 + 2 * θ * Λ + θ) =
          θ * Λ ^ 3 + 2 * θ * Λ ^ 2 - (θ * θ⁻¹) * Λ ^ 2 + (θ * θ⁻¹) * Λ -
            2 * θ * Λ - θ := by rw [hinv]; ring
        _ = θ * (Λ ^ 3 + (2 - θ⁻¹) * Λ ^ 2 + (θ⁻¹ - 2) * Λ - 1) := by ring
        _ = 0 := hmul
    linarith

/-- Lemma 1, Case 1 (`lemma:SPA:fixed:point:messages:1`, Appendix B):
for $1/5 \le \theta \le 1$, $\Lambda_0 = 1$ is the unique nonnegative real root of the SPA
fixed-point equation (with multiplicity $3$ at $\theta = 1/5$, while at $\theta = 1$ the only other
root is $\Lambda = -1 < 0$). -/
theorem spaFixedPoint_regime_ge_fifth {θ Λ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) (hΛ : 0 ≤ Λ) :
    spaFixedPointPoly θ Λ = 0 ↔ Λ = 1 := by
  have hθ_pos : 0 < θ := by linarith
  rw [spaFixedPointPoly_factor, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | hquad)
    · exact h
    · by_cases heq15 : θ = 1 / 5
      · subst heq15
        have hsq : Λ ^ 2 + (3 - (1 / 5 : ℝ)⁻¹) * Λ + 1 = (Λ - 1) ^ 2 := by norm_num; ring
        rw [hsq, sq_eq_zero_iff, sub_eq_zero] at hquad
        exact hquad
      · exfalso
        by_cases heq1 : θ = 1
        · subst heq1
          have hpos : 0 < Λ ^ 2 + (3 - (1 : ℝ)⁻¹) * Λ + 1 := by norm_num; nlinarith
          linarith
        · have hgt15 : 1 / 5 < θ := lt_of_le_of_ne hθ0 (Ne.symm heq15)
          have hlt1 : θ < 1 := lt_of_le_of_ne hθ1 heq1
          have hinv_gt : 1 < θ⁻¹ := (one_lt_inv₀ hθ_pos).mpr hlt1
          have hinv_lt : θ⁻¹ < 5 := by
            rw [inv_lt_comm₀ hθ_pos (by norm_num)]
            linarith
          have hprod_pos : 0 < (θ⁻¹ - 1) * (5 - θ⁻¹) := mul_pos (by linarith) (by linarith)
          have hdiscr : (3 - θ⁻¹) ^ 2 - 4 < 0 := by nlinarith
          have hquarter : (3 - θ⁻¹) ^ 2 / 4 < 1 := by linarith
          have hsq : (Λ + (3 - θ⁻¹) / 2) ^ 2 + (1 - (3 - θ⁻¹) ^ 2 / 4) = 0 := by linarith
          have hpos : 0 < (Λ + (3 - θ⁻¹) / 2) ^ 2 + (1 - (3 - θ⁻¹) ^ 2 / 4) := by
            have : 0 ≤ (Λ + (3 - θ⁻¹) / 2) ^ 2 := sq_nonneg _
            linarith
          linarith
  · intro h
    exact Or.inl h

/-- The larger asymmetric SPA fixed-point ratio
$$\Lambda_+ = \frac{1}{2\theta}\bigl(1 - 3\theta + \sqrt{5\theta^2 - 6\theta + 1}\bigr)$$
for $0 < \theta < 1/5$ (Lemma 1). -/
noncomputable def spaFixedPointPlus (θ : ℝ) : ℝ :=
  (1 - 3 * θ + Real.sqrt (5 * θ ^ 2 - 6 * θ + 1)) / (2 * θ)

/-- The smaller asymmetric SPA fixed-point ratio
$$\Lambda_- = \frac{1}{2\theta}\bigl(1 - 3\theta - \sqrt{5\theta^2 - 6\theta + 1}\bigr)$$
for $0 < \theta < 1/5$ (Lemma 1). -/
noncomputable def spaFixedPointMinus (θ : ℝ) : ℝ :=
  (1 - 3 * θ - Real.sqrt (5 * θ ^ 2 - 6 * θ + 1)) / (2 * θ)

private theorem spaDiscr_pos {θ : ℝ} (hθ1 : θ < 1 / 5) :
    0 < 5 * θ ^ 2 - 6 * θ + 1 := by
  have : 5 * θ ^ 2 - 6 * θ + 1 = (1 - 5 * θ) * (1 - θ) := by ring
  rw [this]
  have h1 : 0 < 1 - 5 * θ := by linarith
  have h2 : 0 < 1 - θ := by linarith
  exact mul_pos h1 h2

private theorem spaQuad_eq_zero_iff {θ Λ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 5) :
    Λ ^ 2 + (3 - θ⁻¹) * Λ + 1 = 0 ↔
      Λ = spaFixedPointPlus θ ∨ Λ = spaFixedPointMinus θ := by
  have hd : 0 < 5 * θ ^ 2 - 6 * θ + 1 := spaDiscr_pos hθ1
  have hsqrt : Real.sqrt (5 * θ ^ 2 - 6 * θ + 1) ^ 2 = 5 * θ ^ 2 - 6 * θ + 1 :=
    Real.sq_sqrt hd.le
  have hinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ0.ne'
  have h2θ : 2 * θ ≠ 0 := by positivity
  have hfactor : Λ ^ 2 + (3 - θ⁻¹) * Λ + 1 =
      (Λ - spaFixedPointPlus θ) * (Λ - spaFixedPointMinus θ) := by
    simp only [spaFixedPointPlus, spaFixedPointMinus]
    rw [sub_div' h2θ, sub_div' h2θ, div_mul_div_comm,
      eq_div_iff (mul_ne_zero h2θ h2θ)]
    calc
      (Λ ^ 2 + (3 - θ⁻¹) * Λ + 1) * (2 * θ * (2 * θ)) =
        4 * θ ^ 2 * Λ ^ 2 + 12 * θ ^ 2 * Λ - 4 * θ * (θ * θ⁻¹) * Λ + 4 * θ ^ 2 := by ring
      _ = (2 * θ * Λ - (1 - 3 * θ)) ^ 2 - (5 * θ ^ 2 - 6 * θ + 1) := by
        rw [hinv]
        ring
      _ = (2 * θ * Λ - (1 - 3 * θ)) ^ 2 - Real.sqrt (5 * θ ^ 2 - 6 * θ + 1) ^ 2 := by
        rw [hsqrt]
      _ = (Λ * (2 * θ) - (1 - 3 * θ + Real.sqrt (5 * θ ^ 2 - 6 * θ + 1))) *
            (Λ * (2 * θ) - (1 - 3 * θ - Real.sqrt (5 * θ ^ 2 - 6 * θ + 1))) := by ring
  rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Lemma 1, Case 2 (`lemma:SPA:fixed:point:messages:1`, Appendix B):
for $0 < \theta < 1/5$, the SPA fixed-point polynomial has the three roots
$\Lambda_0 = 1$, $\Lambda_+$, and $\Lambda_-$. -/
theorem spaFixedPoint_regime_lt_fifth {θ Λ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 5) :
    spaFixedPointPoly θ Λ = 0 ↔
      Λ = 1 ∨ Λ = spaFixedPointPlus θ ∨ Λ = spaFixedPointMinus θ := by
  rw [spaFixedPointPoly_factor, mul_eq_zero, sub_eq_zero, spaQuad_eq_zero_iff hθ0 hθ1]

/-- Lemma 1 reciprocity and ordering: for $0 < \theta < 1/5$,
$\Lambda_- = \Lambda_+^{-1}$ and $0 < \Lambda_- < 1 < \Lambda_+$. -/
theorem spaFixedPointMinus_eq_inv_plus {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 5) :
    spaFixedPointMinus θ = (spaFixedPointPlus θ)⁻¹ ∧
      0 < spaFixedPointMinus θ ∧
      spaFixedPointMinus θ < 1 ∧
      1 < spaFixedPointPlus θ := by
  have hd : 0 < 5 * θ ^ 2 - 6 * θ + 1 := spaDiscr_pos hθ1
  have hsqrt_pos : 0 < Real.sqrt (5 * θ ^ 2 - 6 * θ + 1) := Real.sqrt_pos.mpr hd
  have hsqrt_sq : Real.sqrt (5 * θ ^ 2 - 6 * θ + 1) ^ 2 = 5 * θ ^ 2 - 6 * θ + 1 :=
    Real.sq_sqrt hd.le
  have h1m3 : 0 < 1 - 3 * θ := by linarith
  have hplus_pos : 0 < spaFixedPointPlus θ := by
    unfold spaFixedPointPlus
    positivity
  have hprod : spaFixedPointPlus θ * spaFixedPointMinus θ = 1 := by
    simp only [spaFixedPointPlus, spaFixedPointMinus]
    have h2θ : 2 * θ ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2θ h2θ)]
    calc
      (1 - 3 * θ + Real.sqrt (5 * θ ^ 2 - 6 * θ + 1)) *
          (1 - 3 * θ - Real.sqrt (5 * θ ^ 2 - 6 * θ + 1)) =
        (1 - 3 * θ) ^ 2 - Real.sqrt (5 * θ ^ 2 - 6 * θ + 1) ^ 2 := by ring
      _ = (1 - 3 * θ) ^ 2 - (5 * θ ^ 2 - 6 * θ + 1) := by rw [hsqrt_sq]
      _ = 2 * θ * (2 * θ) := by ring
  have hinv : spaFixedPointMinus θ = (spaFixedPointPlus θ)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  have hplus_gt_one : 1 < spaFixedPointPlus θ := by
    unfold spaFixedPointPlus
    rw [one_lt_div (by positivity)]
    linarith
  have hminus_pos : 0 < spaFixedPointMinus θ := by
    rw [hinv]
    exact inv_pos.mpr hplus_pos
  have hminus_lt_one : spaFixedPointMinus θ < 1 := by
    rw [hinv]
    exact inv_lt_one_of_one_lt₀ hplus_gt_one
  exact ⟨hinv, hminus_pos, hminus_lt_one, hplus_gt_one⟩

/-- Derivative of the uniform SPA message ratio update map:
$$\frac{d}{d\Lambda}\left(\frac{\Lambda^2 + 2\theta\Lambda + \theta}{\theta\Lambda^2 +
2\theta\Lambda + 1}\right)
= \frac{2(1 - \theta)(\theta\Lambda^2 + (1 + \theta)\Lambda + \theta)}
{(\theta\Lambda^2 + 2\theta\Lambda + 1)^2}.$$ -/
theorem deriv_spaMessageRatioUpdate {θ Λ : ℝ} (hθ : 0 < θ) (hΛ : 0 ≤ Λ) :
    deriv (spaMessageRatioUpdate θ) Λ =
      2 * (1 - θ) * (θ * Λ ^ 2 + (1 + θ) * Λ + θ) /
        (θ * Λ ^ 2 + 2 * θ * Λ + 1) ^ 2 := by
  have hden : θ * Λ ^ 2 + 2 * θ * Λ + 1 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2 * θ * x + θ) (2 * Λ + 2 * θ) Λ := by
    simpa [mul_comm] using
      ((hasDerivAt_pow 2 Λ).add ((hasDerivAt_id Λ).const_mul (2 * θ))).add_const θ
  have hdenD : HasDerivAt (fun x : ℝ ↦ θ * x ^ 2 + 2 * θ * x + 1)
      (θ * (2 * Λ) + 2 * θ) Λ := by
    simpa using
      (((hasDerivAt_pow 2 Λ).const_mul θ).add ((hasDerivAt_id Λ).const_mul (2 * θ))).add_const 1
  have hq := (hnum.div hdenD hden).deriv
  change deriv ((fun x : ℝ ↦ x ^ 2 + 2 * θ * x + θ) /
    fun x : ℝ ↦ θ * x ^ 2 + 2 * θ * x + 1) Λ = _
  rw [hq]
  field_simp [hden]
  ring

/-- Linear stability at $\Lambda_0 = 1$ (Lemma 1):
the derivative at $\Lambda_0 = 1$ equals $\frac{2(1 - \theta)}{1 + 3\theta}$, which lies in
$[0, 1]$ for $1/5 \le \theta \le 1$ (strictly $< 1$ for $\theta > 1/5$, stable) and exceeds $1$
for $0 < \theta < 1/5$ (unstable). -/
theorem spaFixedPoint_stability_at_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    deriv (spaMessageRatioUpdate θ) 1 = 2 * (1 - θ) / (1 + 3 * θ) ∧
      0 ≤ deriv (spaMessageRatioUpdate θ) 1 ∧
      (1 / 5 < θ → deriv (spaMessageRatioUpdate θ) 1 < 1) ∧
      (θ < 1 / 5 → 1 < deriv (spaMessageRatioUpdate θ) 1) := by
  have hden : 1 + 3 * θ ≠ 0 := by positivity
  have hd : deriv (spaMessageRatioUpdate θ) 1 = 2 * (1 - θ) / (1 + 3 * θ) := by
    rw [deriv_spaMessageRatioUpdate hθ0 zero_le_one]
    have h4 : θ * (1 : ℝ) ^ 2 + 2 * θ * 1 + 1 = 1 + 3 * θ := by ring
    rw [h4, div_eq_div_iff (pow_ne_zero 2 hden) hden]
    ring
  refine ⟨hd, ?_, fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hd]
    have : 0 ≤ 1 - θ := by linarith
    positivity
  · rw [hd, div_lt_one (by positivity)]
    linarith
  · rw [hd, one_lt_div (by positivity)]
    linarith

/-- Explicit update derivative at the asymmetric fixed points $\Lambda_\pm$ for
$0 < \theta < 1/5$ (Appendix B): both equal $\frac{4\theta}{1 - \theta}$. -/
theorem deriv_spaMessageRatioUpdate_at_pm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 5) :
    deriv (spaMessageRatioUpdate θ) (spaFixedPointPlus θ) = 4 * θ / (1 - θ) ∧
      deriv (spaMessageRatioUpdate θ) (spaFixedPointMinus θ) = 4 * θ / (1 - θ) := by
  obtain ⟨_, hminus_pos, _, hplus_gt1⟩ := spaFixedPointMinus_eq_inv_plus hθ0 hθ1
  have hplus_pos : 0 < spaFixedPointPlus θ := by linarith
  have h1mθ : 0 < 1 - θ := by linarith
  have hderiv_root : ∀ Λ : ℝ, 0 < Λ → Λ ^ 2 + (3 - θ⁻¹) * Λ + 1 = 0 →
      deriv (spaMessageRatioUpdate θ) Λ = 4 * θ / (1 - θ) := by
    intro Λ hΛ hquad
    rw [deriv_spaMessageRatioUpdate hθ0 hΛ.le]
    have hinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ0.ne'
    have hθquad : θ * Λ ^ 2 + (3 * θ - 1) * Λ + θ = 0 := by
      calc
        θ * Λ ^ 2 + (3 * θ - 1) * Λ + θ =
          θ * (Λ ^ 2 + (3 - θ⁻¹) * Λ + 1) + (θ * θ⁻¹ - 1) * Λ := by ring
        _ = 0 := by rw [hquad, hinv]; ring
    have hden_eq : θ * Λ ^ 2 + 2 * θ * Λ + 1 = (1 - θ) * (Λ + 1) := by linarith
    have hnum_eq : θ * Λ ^ 2 + (1 + θ) * Λ + θ = 2 * (1 - θ) * Λ := by linarith
    have hsq_eq : θ * (Λ + 1) ^ 2 = (1 - θ) * Λ := by linarith
    have hΛ1 : Λ + 1 ≠ 0 := by linarith
    rw [hden_eq, hnum_eq, div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h1mθ.ne' hΛ1)) h1mθ.ne']
    calc
      2 * (1 - θ) * (2 * (1 - θ) * Λ) * (1 - θ) =
        4 * (1 - θ) ^ 2 * ((1 - θ) * Λ) := by ring
      _ = 4 * (1 - θ) ^ 2 * (θ * (Λ + 1) ^ 2) := by rw [hsq_eq]
      _ = 4 * θ * ((1 - θ) * (Λ + 1)) ^ 2 := by ring
  have hquad_plus : spaFixedPointPlus θ ^ 2 + (3 - θ⁻¹) * spaFixedPointPlus θ + 1 = 0 :=
    (spaQuad_eq_zero_iff hθ0 hθ1).mpr (Or.inl rfl)
  have hquad_minus : spaFixedPointMinus θ ^ 2 + (3 - θ⁻¹) * spaFixedPointMinus θ + 1 = 0 :=
    (spaQuad_eq_zero_iff hθ0 hθ1).mpr (Or.inr rfl)
  exact ⟨hderiv_root (spaFixedPointPlus θ) hplus_pos hquad_plus,
    hderiv_root (spaFixedPointMinus θ) hminus_pos hquad_minus⟩

/-- Linear stability at $\Lambda_\pm$ for $0 < \theta < 1/5$ (Lemma 1):
at both $\Lambda_+$ and $\Lambda_-$, the update derivative equals $\frac{4\theta}{1 - \theta}$
and lies strictly in $(0, 1)$. -/
theorem spaFixedPoint_stability_at_pm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 5) :
    0 < deriv (spaMessageRatioUpdate θ) (spaFixedPointPlus θ) ∧
    deriv (spaMessageRatioUpdate θ) (spaFixedPointPlus θ) < 1 ∧
    0 < deriv (spaMessageRatioUpdate θ) (spaFixedPointMinus θ) ∧
    deriv (spaMessageRatioUpdate θ) (spaFixedPointMinus θ) < 1 := by
  obtain ⟨hd_plus, hd_minus⟩ := deriv_spaMessageRatioUpdate_at_pm hθ0 hθ1
  have h1mθ : 0 < 1 - θ := by linarith
  have hpos_val : 0 < 4 * θ / (1 - θ) := by positivity
  have hlt1_val : 4 * θ / (1 - θ) < 1 := by
    rw [div_lt_one h1mθ]
    linarith
  exact ⟨hd_plus ▸ hpos_val, hd_plus ▸ hlt1_val, hd_minus ▸ hpos_val, hd_minus ▸ hlt1_val⟩

end SPAFixedPoints

section BethePartitionSum

/-! ### Proposition 2 (Section V-B) -/

/-- Homogeneous (edge- and direction-independent) binary SPA message
$\mu = \frac{1}{\Lambda + 1}(\Lambda, 1)$ from Section V-B. -/
noncomputable def uniformSPAMessage {E : Type*} (Λ : ℝ) : NormalFactorGraph.SPAMessage E Bool where
  msg _ _ a := (if a then 1 else Λ) / (Λ + 1)

private def mkFin3Bool (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

private theorem sum_fin3_bool (g : (Fin 3 → Bool) → ℝ) :
    (∑ y : Fin 3 → Bool, g y) =
      g (mkFin3Bool false false false) + g (mkFin3Bool false false true) +
      g (mkFin3Bool false true false) + g (mkFin3Bool false true true) +
      g (mkFin3Bool true false false) + g (mkFin3Bool true false true) +
      g (mkFin3Bool true true false) + g (mkFin3Bool true true true) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1, y 2)
      invFun := fun p ↦ mkFin3Bool p.1 p.2.1 p.2.2
      left_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ g (mkFin3Bool p.1 p.2.1 p.2.2))
    (fun y ↦ by congr 1; exact (e.left_inv y).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- The symmetric uniform message $\mu = (1/2, 1/2)$ ($\Lambda_0 = 1$) is a stationary SPA
fixed point on every $(2,3)$-regular closed NFG with local potential $f_0$ and $\theta > 0$. -/
theorem uniformSPAMessage_one_isSPAFixedPoint {F E : Type*}
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ : 0 < θ) :
    N.IsSPAFixedPoint (uniformSPAMessage 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e b a
    cases a <;> simp [uniformSPAMessage]
  · intro e b
    simp [uniformSPAMessage]
    norm_num
  · intro e b
    let p := N.fullAttach e (!b)
    have hp_arity : N.arity p.1 = 3 := hN.arity_eq_three p.1
    have hsum_eq : ∀ a : Bool,
        (∑ x : Fin (N.arity p.1) → Bool,
          if x p.2 = a then
            N.potential p.1 x *
              ∏ j ∈ Finset.univ.erase p.2,
                match N.portEquiv ⟨p.1, j⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)
          else 0) = (1 + 3 * θ) / 4 := by
      intro a
      have hconst : ∀ x : Fin (N.arity p.1) → Bool,
          (∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)) = (1 / 4 : ℝ) := by
        intro x
        have hterm : ∀ j ∈ Finset.univ.erase p.2,
            (match N.portEquiv ⟨p.1, j⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)) = (1 / 2 : ℝ) := by
          intro j _
          cases N.portEquiv ⟨p.1, j⟩ with
          | inl h => exact Empty.elim h
          | inr eb =>
            cases x j <;> simp [uniformSPAMessage] <;> norm_num
        rw [Finset.prod_congr rfl hterm, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_univ,
          Fintype.card_fin, hp_arity]
        norm_num
      let eIdx : Fin (N.arity p.1) ≃ Fin 3 := finCongr hp_arity
      let idx0 : Fin 3 := eIdx p.2
      have hreidx : (∑ x : Fin (N.arity p.1) → Bool,
          if x p.2 = a then N.potential p.1 x * (1 / 4 : ℝ) else 0) =
          (∑ y : Fin 3 → Bool,
            if y idx0 = a then ternaryLogSupermodularPotential θ y * (1 / 4 : ℝ) else 0) := by
        refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
        have hx0 : (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx x) idx0 = x p.2 := by
          simp [idx0, Equiv.piCongrLeft'_apply]
        rw [hx0, hN.potential_eq p.1 x]
        congr 2
      calc
        (∑ x : Fin (N.arity p.1) → Bool,
          if x p.2 = a then
            N.potential p.1 x *
              ∏ j ∈ Finset.univ.erase p.2,
                match N.portEquiv ⟨p.1, j⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)
          else 0) =
          (∑ x : Fin (N.arity p.1) → Bool,
            if x p.2 = a then N.potential p.1 x * (1 / 4 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hconst x]
        _ = (∑ y : Fin 3 → Bool,
            if y idx0 = a then ternaryLogSupermodularPotential θ y * (1 / 4 : ℝ) else 0) :=
          hreidx
        _ = (1 + 3 * θ) / 4 := by
          rw [sum_fin3_bool]
          generalize hidx : idx0 = k
          fin_cases k <;> cases a <;>
          · simp only [mkFin3Bool, ternaryLogSupermodularPotential, ↓reduceIte,
              Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and]
            ring
    have hZout : (∑ x : Fin (N.arity p.1) → Bool,
        N.potential p.1 x *
          ∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)) =
        (1 + 3 * θ) / 2 := by
      have hsplit : ∀ x : Fin (N.arity p.1) → Bool,
          (N.potential p.1 x *
            ∏ j ∈ Finset.univ.erase p.2,
              match N.portEquiv ⟨p.1, j⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)) =
          (if x p.2 = false then
            N.potential p.1 x *
              ∏ j ∈ Finset.univ.erase p.2,
                match N.portEquiv ⟨p.1, j⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)
          else 0) +
          (if x p.2 = true then
            N.potential p.1 x *
              ∏ j ∈ Finset.univ.erase p.2,
                match N.portEquiv ⟨p.1, j⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)
          else 0) := by
        intro x
        cases x p.2 <;> simp
      rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib,
        hsum_eq false, hsum_eq true]
      ring
    have hZout_ne : (∑ x : Fin (N.arity p.1) → Bool,
        N.potential p.1 x *
          ∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => (uniformSPAMessage 1).msg e' b' (x j)) ≠ 0 := by
      rw [hZout]
      positivity
    refine ⟨hZout_ne, fun a ↦ ?_⟩
    symm
    trans ((1 + 3 * θ) / 4) / ((1 + 3 * θ) / 2)
    · congr 1
      exact hsum_eq a
    · cases a <;>
      · simp only [uniformSPAMessage, ↓reduceIte, Bool.false_eq_true]
        have hden : 1 + 3 * θ ≠ 0 := by positivity
        field_simp [hden]
        ring

private theorem prod_erase_fin3 (k : Fin 3) (g : Fin 3 → ℝ) :
    (∏ i ∈ Finset.univ.erase k, g i) =
      match k with
      | 0 => g 1 * g 2
      | 1 => g 0 * g 2
      | 2 => g 0 * g 1 := by
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · change (∏ i ∈ Finset.univ.erase (0 : Fin 3), g i) = g 1 * g 2
    rw [h0, Finset.prod_pair (by decide)]
  · change (∏ i ∈ Finset.univ.erase (1 : Fin 3), g i) = g 0 * g 2
    rw [h1, Finset.prod_pair (by decide)]
  · change (∏ i ∈ Finset.univ.erase (2 : Fin 3), g i) = g 0 * g 1
    rw [h2, Finset.prod_pair (by decide)]
  · omega

private theorem constantSPAMessage_outSum {F E : Type*}
    {N : NormalFactorGraph F Empty E Bool} {θ m0 m1 : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ)
    (μ : NormalFactorGraph.SPAMessage E Bool)
    (hμ : ∀ (e : E) (b a : Bool), μ.msg e b a = if a then m1 else m0)
    (p : Σ f : F, Fin (N.arity f)) (a : Bool) :
    (∑ x : Fin (N.arity p.1) → Bool,
      if x p.2 = a then
        N.potential p.1 x *
          ∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => μ.msg e' b' (x j)
      else 0) =
      if a then θ * m0 ^ 2 + 2 * θ * m0 * m1 + m1 ^ 2
      else m0 ^ 2 + 2 * θ * m0 * m1 + θ * m1 ^ 2 := by
  have hp_arity : N.arity p.1 = 3 := hN.arity_eq_three p.1
  let eIdx : Fin (N.arity p.1) ≃ Fin 3 := finCongr hp_arity
  let idx0 : Fin 3 := eIdx p.2
  have hterm : ∀ (x : Fin (N.arity p.1) → Bool) (j : Fin (N.arity p.1)),
      (match N.portEquiv ⟨p.1, j⟩ with
        | Sum.inl h => Empty.elim h
        | Sum.inr (e', b') => μ.msg e' b' (x j)) =
        if x j then m1 else m0 := by
    intro x j
    cases N.portEquiv ⟨p.1, j⟩ with
    | inl h => exact Empty.elim h
    | inr eb => exact hμ eb.1 eb.2 (x j)
  have hreidx :
      (∑ x : Fin (N.arity p.1) → Bool,
        if x p.2 = a then
          N.potential p.1 x *
            ∏ j ∈ Finset.univ.erase p.2,
              match N.portEquiv ⟨p.1, j⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e', b') => μ.msg e' b' (x j)
        else 0) =
      (∑ y : Fin 3 → Bool,
        if y idx0 = a then
          ternaryLogSupermodularPotential θ y *
            ∏ k ∈ Finset.univ.erase idx0, (if y k then m1 else m0)
        else 0) := by
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
    have hx0 : (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx x) idx0 = x p.2 := by
      simp [idx0, Equiv.piCongrLeft'_apply]
    rw [hx0]
    by_cases hxa : x p.2 = a
    · simp only [hxa, ↓reduceIte]
      rw [hN.potential_eq p.1 x]
      congr 1
      simp_rw [hterm x]
      refine Finset.prod_bij (fun (j : Fin (N.arity p.1)) _ ↦ eIdx j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_erase] at hj ⊢
        exact ⟨fun h ↦ hj.1 (eIdx.injective h), Finset.mem_univ _⟩
      · intro j1 _ j2 _ h
        exact eIdx.injective h
      · intro k hk
        rw [Finset.mem_erase] at hk
        refine ⟨eIdx.symm k, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          eIdx.apply_symm_apply k⟩
        intro h
        apply hk.1
        simpa [idx0] using congrArg eIdx h
      · intro j _
        have hxj : (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx x) (eIdx j) = x j := by
          simp [Equiv.piCongrLeft'_apply]
        rw [hxj]
    · simp only [hxa, ↓reduceIte]
  rw [hreidx, sum_fin3_bool]
  simp only [prod_erase_fin3]
  generalize hidx : idx0 = k
  fin_cases k <;> cases a <;>
  · simp only [mkFin3Bool, ternaryLogSupermodularPotential, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and]
    ring

private theorem constantSPAMessage_Zout {F E : Type*}
    {N : NormalFactorGraph F Empty E Bool} {θ m0 m1 : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ)
    (μ : NormalFactorGraph.SPAMessage E Bool)
    (hμ : ∀ (e : E) (b a : Bool), μ.msg e b a = if a then m1 else m0)
    (p : Σ f : F, Fin (N.arity f)) :
    (∑ x : Fin (N.arity p.1) → Bool,
      N.potential p.1 x *
        ∏ j ∈ Finset.univ.erase p.2,
          match N.portEquiv ⟨p.1, j⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e', b') => μ.msg e' b' (x j)) =
      (m0 ^ 2 + 2 * θ * m0 * m1 + θ * m1 ^ 2) +
        (θ * m0 ^ 2 + 2 * θ * m0 * m1 + m1 ^ 2) := by
  have hsplit : ∀ x : Fin (N.arity p.1) → Bool,
      (N.potential p.1 x *
        ∏ j ∈ Finset.univ.erase p.2,
          match N.portEquiv ⟨p.1, j⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e', b') => μ.msg e' b' (x j)) =
      (if x p.2 = false then
        N.potential p.1 x *
          ∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => μ.msg e' b' (x j)
      else 0) +
      (if x p.2 = true then
        N.potential p.1 x *
          ∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => μ.msg e' b' (x j)
      else 0) := by
    intro x
    cases x p.2 <;> simp
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib,
    constantSPAMessage_outSum hN μ hμ p false, constantSPAMessage_outSum hN μ hμ p true]
  simp

/-- Complete characterization of finite-ratio homogeneous SPA fixed-point messages
$\mu = \frac{1}{\Lambda + 1}(\Lambda, 1)$ ($\Lambda \ge 0$) on a nonempty $(2,3)$-regular
closed NFG with local potential $f_0$ and $\theta > 0$ (Lemma 1 and Appendix B):
`uniformSPAMessage Λ` is an SPA fixed point if and only if $P_\theta(\Lambda) = 0$. -/
theorem uniformSPAMessage_isSPAFixedPoint_iff {F E : Type*} [Nonempty E]
    {N : NormalFactorGraph F Empty E Bool} {θ Λ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) :
    N.IsSPAFixedPoint (uniformSPAMessage Λ) ↔ spaFixedPointPoly θ Λ = 0 := by
  have hΛ1_pos : 0 < Λ + 1 := by linarith
  have hΛ1_ne : Λ + 1 ≠ 0 := hΛ1_pos.ne'
  have hμ : ∀ (e : E) (b a : Bool),
      (uniformSPAMessage Λ).msg e b a = if a then 1 / (Λ + 1) else Λ / (Λ + 1) := by
    intro e b a
    cases a <;> simp [uniformSPAMessage]
  have hnum0_pos : 0 < Λ ^ 2 + 2 * θ * Λ + θ := by positivity
  have hnum1_pos : 0 < θ * Λ ^ 2 + 2 * θ * Λ + 1 := by positivity
  have hS0 : ∀ p : Σ f : F, Fin (N.arity f),
      (∑ x : Fin (N.arity p.1) → Bool,
        if x p.2 = false then
          N.potential p.1 x *
            ∏ j ∈ Finset.univ.erase p.2,
              match N.portEquiv ⟨p.1, j⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e', b') => (uniformSPAMessage Λ).msg e' b' (x j)
        else 0) = (Λ ^ 2 + 2 * θ * Λ + θ) / (Λ + 1) ^ 2 := by
    intro p
    rw [constantSPAMessage_outSum hN (uniformSPAMessage Λ) hμ p false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [hΛ1_ne]
  have hS1 : ∀ p : Σ f : F, Fin (N.arity f),
      (∑ x : Fin (N.arity p.1) → Bool,
        if x p.2 = true then
          N.potential p.1 x *
            ∏ j ∈ Finset.univ.erase p.2,
              match N.portEquiv ⟨p.1, j⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e', b') => (uniformSPAMessage Λ).msg e' b' (x j)
        else 0) = (θ * Λ ^ 2 + 2 * θ * Λ + 1) / (Λ + 1) ^ 2 := by
    intro p
    rw [constantSPAMessage_outSum hN (uniformSPAMessage Λ) hμ p true]
    simp only [↓reduceIte]
    field_simp [hΛ1_ne]
  have hZ : ∀ p : Σ f : F, Fin (N.arity f),
      (∑ x : Fin (N.arity p.1) → Bool,
        N.potential p.1 x *
          ∏ j ∈ Finset.univ.erase p.2,
            match N.portEquiv ⟨p.1, j⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e', b') => (uniformSPAMessage Λ).msg e' b' (x j)) =
      ((Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1)) / (Λ + 1) ^ 2 := by
    intro p
    rw [constantSPAMessage_Zout hN (uniformSPAMessage Λ) hμ p]
    field_simp [hΛ1_ne]
  have hZ_pos : 0 < ((Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1)) / (Λ + 1) ^ 2 := by
    positivity
  rw [← spaMessageRatioUpdate_eq_self_iff hθ hΛ]
  constructor
  · intro hfp
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hmsg0 : (uniformSPAMessage Λ).msg e₀ false false =
        ((Λ ^ 2 + 2 * θ * Λ + θ) / (Λ + 1) ^ 2) /
          (((Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1)) / (Λ + 1) ^ 2) := by
      have h := (hfp.2.2 e₀ false).2 false
      calc
        (uniformSPAMessage Λ).msg e₀ false false = _ := h
        _ = ((Λ ^ 2 + 2 * θ * Λ + θ) / (Λ + 1) ^ 2) /
              (((Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1)) / (Λ + 1) ^ 2) := by
          congr 1
          · exact hS0 (N.fullAttach e₀ (!false))
          · exact hZ (N.fullAttach e₀ (!false))
    simp only [uniformSPAMessage, Bool.false_eq_true, ↓reduceIte] at hmsg0
    have hden_sum : (Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1) ≠ 0 := by positivity
    have hsq_ne : (Λ + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hΛ1_ne
    rw [div_div_div_cancel_right₀ hsq_ne, div_eq_div_iff hΛ1_ne hden_sum] at hmsg0
    have hcross : Λ ^ 2 + 2 * θ * Λ + θ = Λ * (θ * Λ ^ 2 + 2 * θ * Λ + 1) := by linarith
    simp only [spaMessageRatioUpdate]
    rw [div_eq_iff hnum1_pos.ne']
    linarith
  · intro hratio
    simp only [spaMessageRatioUpdate, div_eq_iff hnum1_pos.ne'] at hratio
    refine ⟨?_, ?_, ?_⟩
    · intro e b a
      cases a <;> simp only [uniformSPAMessage, ↓reduceIte, Bool.false_eq_true] <;> positivity
    · intro e b
      simp only [Fintype.sum_bool, uniformSPAMessage, Bool.false_eq_true, ↓reduceIte]
      field_simp [hΛ1_ne]
      linarith
    · intro e b
      dsimp only
      refine ⟨?_, fun a ↦ ?_⟩
      · intro hzero
        apply hZ_pos.ne'
        exact (hZ (N.fullAttach e (!b))).symm.trans hzero
      · have hden_sum : (Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1) ≠ 0 := by positivity
        have hsq_ne : (Λ + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hΛ1_ne
        cases a
        · calc
            (uniformSPAMessage Λ).msg e b false =
                ((Λ ^ 2 + 2 * θ * Λ + θ) / (Λ + 1) ^ 2) /
                  (((Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1)) / (Λ + 1) ^ 2) := by
              simp only [uniformSPAMessage, Bool.false_eq_true, ↓reduceIte]
              rw [div_div_div_cancel_right₀ hsq_ne, div_eq_div_iff hΛ1_ne hden_sum]
              linarith
            _ = _ := by
              congr 1
              · exact (hS0 (N.fullAttach e (!b))).symm
              · exact (hZ (N.fullAttach e (!b))).symm
        · calc
            (uniformSPAMessage Λ).msg e b true =
                ((θ * Λ ^ 2 + 2 * θ * Λ + 1) / (Λ + 1) ^ 2) /
                  (((Λ ^ 2 + 2 * θ * Λ + θ) + (θ * Λ ^ 2 + 2 * θ * Λ + 1)) / (Λ + 1) ^ 2) := by
              simp only [uniformSPAMessage, ↓reduceIte]
              rw [div_div_div_cancel_right₀ hsq_ne, div_eq_div_iff hΛ1_ne hden_sum]
              linarith
            _ = _ := by
              congr 1
              · exact (hS1 (N.fullAttach e (!b))).symm
              · exact (hZ (N.fullAttach e (!b))).symm

/-- For $0 < \theta < 1/5$, the two asymmetric homogeneous messages corresponding to
$\Lambda_+$ and $\Lambda_-$ are stationary SPA fixed points on every $(2,3)$-regular closed NFG
with local potential $f_0$ (Lemma 1). -/
theorem uniformSPAMessage_pm_isSPAFixedPoint {F E : Type*}
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 5) :
    N.IsSPAFixedPoint (uniformSPAMessage (spaFixedPointPlus θ)) ∧
      N.IsSPAFixedPoint (uniformSPAMessage (spaFixedPointMinus θ)) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨⟨fun e ↦ IsEmpty.elim hE e, fun e ↦ IsEmpty.elim hE e, fun e ↦ IsEmpty.elim hE e⟩,
      ⟨fun e ↦ IsEmpty.elim hE e, fun e ↦ IsEmpty.elim hE e, fun e ↦ IsEmpty.elim hE e⟩⟩
  · obtain ⟨_, hminus_pos, _, hplus_gt1⟩ := spaFixedPointMinus_eq_inv_plus hθ0 hθ1
    have hplus_nonneg : 0 ≤ spaFixedPointPlus θ := by linarith
    have hroot_plus : spaFixedPointPoly θ (spaFixedPointPlus θ) = 0 :=
      (spaFixedPoint_regime_lt_fifth hθ0 hθ1).mpr (Or.inr (Or.inl rfl))
    have hroot_minus : spaFixedPointPoly θ (spaFixedPointMinus θ) = 0 :=
      (spaFixedPoint_regime_lt_fifth hθ0 hθ1).mpr (Or.inr (Or.inr rfl))
    exact ⟨(uniformSPAMessage_isSPAFixedPoint_iff hN hθ0 hplus_nonneg).mpr hroot_plus,
      (uniformSPAMessage_isSPAFixedPoint_iff hN hθ0 hminus_pos.le).mpr hroot_minus⟩

/-- Boundary homogeneous binary SPA message $\mu = (1, 0)$ corresponding to $\Lambda = +\infty$
in Section V-B. -/
def boundaryZeroMessage {E : Type*} : NormalFactorGraph.SPAMessage E Bool where
  msg _ _ a := if a then 0 else 1

/-- Exclusion of the boundary value $\Lambda = +\infty$ ($\mu = (1, 0)$) in Lemma 1: for
$\theta > 0$ on a nonempty $(2,3)$-regular closed NFG with local potential $f_0$,
`boundaryZeroMessage` is never an SPA fixed point because its outgoing weight for `true` is
$\theta > 0$. -/
theorem uniformBoundaryMessage_not_isSPAFixedPoint {F E : Type*} [Nonempty E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ : 0 < θ) :
    ¬ N.IsSPAFixedPoint boundaryZeroMessage := by
  intro hfp
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hμ : ∀ (e : E) (b a : Bool),
      (boundaryZeroMessage (E := E)).msg e b a = if a then 0 else 1 := fun _ _ _ ↦ rfl
  have hmsg1 : (boundaryZeroMessage (E := E)).msg e₀ false true = θ / (1 + θ) := by
    have h := (hfp.2.2 e₀ false).2 true
    calc
      (boundaryZeroMessage (E := E)).msg e₀ false true = _ := h
      _ = θ / (1 + θ) := by
        congr 1
        · calc
            _ = if true then θ * (1 : ℝ) ^ 2 + 2 * θ * 1 * 0 + 0 ^ 2
                else 1 ^ 2 + 2 * θ * 1 * 0 + θ * 0 ^ 2 :=
              constantSPAMessage_outSum hN boundaryZeroMessage hμ
                (N.fullAttach e₀ (!false)) true
            _ = θ := by simp only [↓reduceIte]; ring
        · calc
            _ = ((1 : ℝ) ^ 2 + 2 * θ * 1 * 0 + θ * 0 ^ 2) +
                (θ * 1 ^ 2 + 2 * θ * 1 * 0 + 0 ^ 2) :=
              constantSPAMessage_Zout hN boundaryZeroMessage hμ
                (N.fullAttach e₀ (!false))
            _ = 1 + θ := by ring
  simp only [boundaryZeroMessage, ↓reduceIte] at hmsg1
  have hpos : 0 < θ / (1 + θ) := by positivity
  linarith

/-- Complete classification of arbitrary homogeneous (edge- and direction-independent) SPA
fixed-point messages $\mu$ on a nonempty $(2,3)$-regular closed NFG with local potential $f_0$ and
$0 < \theta \le 1$ (Lemma 1): without prior finite-ratio assumptions, $\mu$ must equal
`uniformSPAMessage 1` for $1/5 \le \theta \le 1$, and one of `uniformSPAMessage 1`,
`uniformSPAMessage (spaFixedPointPlus θ)`, or `uniformSPAMessage (spaFixedPointMinus θ)` for
$0 < \theta < 1/5$. -/
theorem eq_of_homogeneous_isSPAFixedPoint {F E : Type*} [Nonempty E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {μ : NormalFactorGraph.SPAMessage E Bool}
    (hhom : ∀ (e₁ : E) (b₁ : Bool) (e₂ : E) (b₂ : Bool) (a : Bool),
      μ.msg e₁ b₁ a = μ.msg e₂ b₂ a)
    (hfp : N.IsSPAFixedPoint μ) :
    (1 / 5 ≤ θ → μ = uniformSPAMessage 1) ∧
    (θ < 1 / 5 →
      μ = uniformSPAMessage 1 ∨
      μ = uniformSPAMessage (spaFixedPointPlus θ) ∨
      μ = uniformSPAMessage (spaFixedPointMinus θ)) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  set m0 : ℝ := μ.msg e₀ false false
  set m1 : ℝ := μ.msg e₀ false true
  have hμ : ∀ (e : E) (b a : Bool), μ.msg e b a = if a then m1 else m0 := by
    intro e b a
    cases a
    · exact hhom e b e₀ false false
    · exact hhom e b e₀ false true
  have hsum : m0 + m1 = 1 := by
    have hnorm := hfp.2.1 e₀ false
    simp only [Fintype.sum_bool] at hnorm
    linarith
  set S0 : ℝ := m0 ^ 2 + 2 * θ * m0 * m1 + θ * m1 ^ 2
  set S1 : ℝ := θ * m0 ^ 2 + 2 * θ * m0 * m1 + m1 ^ 2
  have hS0_pos : 0 < S0 := by
    have hsq : S0 = (m0 + θ * m1) ^ 2 + θ * (1 - θ) * m1 ^ 2 := by
      dsimp only [S0]
      ring
    rw [hsq]
    rcases eq_or_lt_of_le hθ1 with rfl | hθlt
    · have : m0 + 1 * m1 = 1 := by linarith
      rw [this]
      norm_num
    · by_cases hm1 : m1 = 0
      · have hm0 : m0 = 1 := by linarith
        rw [hm0, hm1]
        norm_num
      · have h1 : 0 ≤ (m0 + θ * m1) ^ 2 := sq_nonneg _
        have h2 : 0 < θ * (1 - θ) * m1 ^ 2 :=
          mul_pos (mul_pos hθ0 (by linarith)) (sq_pos_of_ne_zero hm1)
        linarith
  have hS1_pos : 0 < S1 := by
    have hsq : S1 = (m1 + θ * m0) ^ 2 + θ * (1 - θ) * m0 ^ 2 := by
      dsimp only [S1]
      ring
    rw [hsq]
    rcases eq_or_lt_of_le hθ1 with rfl | hθlt
    · have : m1 + 1 * m0 = 1 := by linarith
      rw [this]
      norm_num
    · by_cases hm0 : m0 = 0
      · have hm1 : m1 = 1 := by linarith
        rw [hm0, hm1]
        norm_num
      · have h1 : 0 ≤ (m1 + θ * m0) ^ 2 := sq_nonneg _
        have h2 : 0 < θ * (1 - θ) * m0 ^ 2 :=
          mul_pos (mul_pos hθ0 (by linarith)) (sq_pos_of_ne_zero hm0)
        linarith
  have hm0_eq : m0 = S0 / (S0 + S1) := by
    have h := (hfp.2.2 e₀ false).2 false
    calc
      m0 = _ := h
      _ = S0 / (S0 + S1) := by
        congr 1
        · exact (constantSPAMessage_outSum hN μ hμ (N.fullAttach e₀ (!false)) false).trans
            (by simp only [Bool.false_eq_true, ↓reduceIte, S0])
        · exact constantSPAMessage_Zout hN μ hμ (N.fullAttach e₀ (!false))
  have hm1_eq : m1 = S1 / (S0 + S1) := by
    have h := (hfp.2.2 e₀ false).2 true
    calc
      m1 = _ := h
      _ = S1 / (S0 + S1) := by
        congr 1
        · exact (constantSPAMessage_outSum hN μ hμ (N.fullAttach e₀ (!false)) true).trans
            (by simp only [↓reduceIte, S1])
        · exact constantSPAMessage_Zout hN μ hμ (N.fullAttach e₀ (!false))
  have hm0_pos : 0 < m0 := by
    rw [hm0_eq]
    exact div_pos hS0_pos (add_pos hS0_pos hS1_pos)
  have hm1_pos : 0 < m1 := by
    rw [hm1_eq]
    exact div_pos hS1_pos (add_pos hS0_pos hS1_pos)
  set Λ : ℝ := m0 / m1
  have hΛ_pos : 0 < Λ := div_pos hm0_pos hm1_pos
  have hμ_eq : μ = uniformSPAMessage Λ := by
    cases μ with
    | mk msg =>
      congr 1
      funext e b a
      have hmsg := hμ e b a
      dsimp only at hmsg
      rw [hmsg]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte, Λ]
        have hm1_ne : m1 ≠ 0 := hm1_pos.ne'
        have hden : m0 / m1 + 1 ≠ 0 := by positivity
        field_simp [hm1_ne, hden]
        linarith
      · simp only [↓reduceIte, Λ]
        have hm1_ne : m1 ≠ 0 := hm1_pos.ne'
        have hden : m0 / m1 + 1 ≠ 0 := by positivity
        field_simp [hm1_ne, hden]
        linarith
  have hroot : spaFixedPointPoly θ Λ = 0 :=
    (uniformSPAMessage_isSPAFixedPoint_iff hN hθ0 hΛ_pos.le).mp (hμ_eq ▸ hfp)
  refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · have hΛ1 : Λ = 1 := (spaFixedPoint_regime_ge_fifth hge hθ1 hΛ_pos.le).mp hroot
    rw [hμ_eq, hΛ1]
  · rcases (spaFixedPoint_regime_lt_fifth hθ0 hlt).mp hroot with h1 | hp | hm
    · exact Or.inl (by rw [hμ_eq, h1])
    · exact Or.inr (Or.inl (by rw [hμ_eq, hp]))
    · exact Or.inr (Or.inr (by rw [hμ_eq, hm]))

/-- Proposition 2 (Section V-B): for $1/5 \le \theta \le 1$ and a $(2,3)$-regular closed NFG
$\mathcal{N}$ with $m$ function nodes and $n$ full edges ($3m = 2n$), at the unique SPA
fixed-point message $\mu = (1/2, 1/2)$ ($\Lambda_0 = 1$),
$$Z_{\mathrm{B}}(\mathcal{N}) = \frac{(2 + 6\theta)^m}{2^n}
= \left(\frac{2 + 6\theta}{\sqrt{8}}\right)^m.$$ -/
theorem regularTernary_spaBethePartitionSum {F E : Type*} [Fintype F] [Fintype E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    let m := Fintype.card F
    let n := Fintype.card E
    (∀ Λ : ℝ, 0 ≤ Λ → spaFixedPointPoly θ Λ = 0 → Λ = 1) ∧
    N.spaBethePartitionSum (uniformSPAMessage 1) = (2 + 6 * θ) ^ m / (2 : ℝ) ^ n ∧
    N.spaBethePartitionSum (uniformSPAMessage 1) = ((2 + 6 * θ) / Real.sqrt 8) ^ m := by
  intro m n
  have huniq : ∀ Λ : ℝ, 0 ≤ Λ → spaFixedPointPoly θ Λ = 0 → Λ = 1 :=
    fun Λ hΛ ↦ (spaFixedPoint_regime_ge_fifth hθ0 hθ1 hΛ).mp
  have hZf : ∀ f : F, N.nodePartitionSum (uniformSPAMessage 1) f = (2 + 6 * θ) / 8 := by
    intro f
    have hfarity : N.arity f = 3 := hN.arity_eq_three f
    let eIdx : Fin (N.arity f) ≃ Fin 3 := finCongr hfarity
    have hconst : ∀ x : Fin (N.arity f) → Bool,
        (∏ i : Fin (N.arity f),
          match N.portEquiv ⟨f, i⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e, b) => (uniformSPAMessage 1).msg e b (x i)) = (1 / 8 : ℝ) := by
      intro x
      have hterm : ∀ i : Fin (N.arity f),
          (match N.portEquiv ⟨f, i⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e, b) => (uniformSPAMessage 1).msg e b (x i)) = (1 / 2 : ℝ) := by
        intro i
        cases N.portEquiv ⟨f, i⟩ with
        | inl h => exact Empty.elim h
        | inr eb => cases x i <;> simp [uniformSPAMessage] <;> norm_num
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfarity]
      norm_num
    have hnode_eq : N.nodePartitionSum (uniformSPAMessage 1) f =
        ∑ x : Fin (N.arity f) → Bool, N.potential f x * (1 / 8 : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      exact hconst x
    rw [hnode_eq]
    rw [Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _
      (fun y : Fin 3 → Bool ↦ ternaryLogSupermodularPotential θ y * (1 / 8 : ℝ))]
    · rw [sum_fin3_bool]
      simp only [mkFin3Bool, ternaryLogSupermodularPotential, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, and_self, and_false, false_and]
      ring
    · intro x
      rw [hN.potential_eq f x]
      congr 2
  have hZe : ∀ e : E, NormalFactorGraph.edgePartitionSum (uniformSPAMessage 1) e = 1 / 2 := by
    intro e
    simp [NormalFactorGraph.edgePartitionSum, uniformSPAMessage]
    norm_num
  have hZB1 : N.spaBethePartitionSum (uniformSPAMessage 1) = (2 + 6 * θ) ^ m / (2 : ℝ) ^ n := by
    simp only [NormalFactorGraph.spaBethePartitionSum, hZf, hZe, Finset.prod_const,
      Finset.card_univ]
    change ((2 + 6 * θ) / 8) ^ m / (1 / 2 : ℝ) ^ n = (2 + 6 * θ) ^ m / (2 : ℝ) ^ n
    have hhand : 3 * m = 2 * n := handshaking_three_mul_eq_two_mul hN
    have h8 : (8 : ℝ) ^ m = (2 : ℝ) ^ (3 * m) := by
      calc (8 : ℝ) ^ m = ((2 : ℝ) ^ 3) ^ m := by norm_num
        _ = (2 : ℝ) ^ (3 * m) := by rw [← pow_mul]
    rw [div_pow, h8, hhand, one_div, inv_pow, div_inv_eq_mul, div_mul_eq_mul_div]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc
      (2 + 6 * θ) ^ m * (2 : ℝ) ^ n / (2 : ℝ) ^ (2 * n) =
        (2 + 6 * θ) ^ m * (2 : ℝ) ^ n / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [two_mul, pow_add]
      _ = (2 + 6 * θ) ^ m / (2 : ℝ) ^ n := by field_simp [h2n]
  refine ⟨huniq, hZB1, ?_⟩
  rw [hZB1, div_pow]
  have hhand : 3 * m = 2 * n := handshaking_three_mul_eq_two_mul hN
  have hsqrt8 : Real.sqrt 8 ^ m = (2 : ℝ) ^ n := by
    have hsq : Real.sqrt 8 ^ 2 = (2 : ℝ) ^ 3 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hpow2 : (Real.sqrt 8 ^ m) ^ 2 = ((2 : ℝ) ^ n) ^ 2 := by
      calc
        (Real.sqrt 8 ^ m) ^ 2 = (Real.sqrt 8 ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((2 : ℝ) ^ 3) ^ m := by rw [hsq]
        _ = (2 : ℝ) ^ (3 * m) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (2 * n) := by rw [hhand]
        _ = ((2 : ℝ) ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
    have hnonneg1 : 0 ≤ Real.sqrt 8 ^ m := by positivity
    have hnonneg2 : 0 ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  rw [hsqrt8]

end BethePartitionSum

end Papers.arxiv_2509_19910
