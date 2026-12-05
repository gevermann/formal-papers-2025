module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Scale Generation Expansion Planning Optimization Formulations

Formalizes the full-scale Generation Expansion Planning (GEP) mixed-integer linear programming
(MILP) and mixed-integer quadratic programming (MIQP) optimization formulations and Euclidean
$\ell^2$ operational regularization penalties under standard Lean axioms:

1. **Euclidean $\ell^2$ regularization and stacked GEP vectors**: squared Euclidean norms on
   `EuclideanSpace ℝ ι` (`WithLp.toLp 2`), discrete Jensen inequality for finite-average $\ell^2$
   penalties, stacked capacity vectors (`concatCap`, `capGen`, `capSto`), stacked storage power
   vectors (`concatStoPower`), stacked operational vectors (`opVec`), the storage-state penalty
   selection matrix (`storagePenaltyMatrix`), and storage-state column independence
   (`IsStateIndependentMatrix`).
2. **Full-scale MILP and MIQP formulations**: horizon problem data `GEPProgram`, full-scale
   decision trajectories `FullDecision`, continuous, binary, unit-interval relaxation, and
   fixed-binary feasibility predicates and sets, and objective functionals `fullMILPObj` ($J$)
   and `fullMIQPObj` ($\bar{J}$).

## Main declarations

- **Euclidean & vector primitives**: `norm_toLp_two_sq`, `card_mul_norm_toLp_two_sq_avg_le`,
  `concatCap`, `capGen`, `capSto`, `concatStoPower`, `opGenIdx`, `opNsIdx`, `opStoIdx`,
  `opChrIdx`, `opDisIdx`, `opVec`, `storagePenaltyMatrix`, `storagePenaltyMatrix_mulVec_opVec`,
  `IsStateIndependentMatrix`, `isStateIndependentMatrix_iff_mulVec_opVec_eq`.
- **Full-scale GEP**: `GEPProgram`, `FullDecision`, `IsFullContinuousFeasible`, `IsFullFeasible`,
  `IsFullLPRelaxFeasible`, `IsFullFixedBinaryFeasible`, `fullFeasibleSet`,
  `fullLPRelaxFeasibleSet`, `fullFixedBinaryFeasibleSet`, `fullInvCost`, `fullPeriodOpCost`,
  `fullOpCost`, `fullMILPObj`, `fullQuadPenalty`, `fullMIQPObj`, `storage_quadratic_penalty`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Sections 2.1–2.2 and 2.5: `\label{subsec:problem_statement}`, and
`\label{LP_MIQP_full_scale_investment_model}`.

## Formalization Notes

None in the full-scale formulations; `IsStateIndependentMatrix` characterizes the exact matrix
condition under which the cluster-initial-state aggregated MIQP lower bound holds (see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Euclidean $\ell^2$ squared norms and stacked GEP vectors -/

section EuclideanAndVectors

/-- Squared Euclidean $\ell^2$ norm of `WithLp.toLp 2 v` equals the sum of squared coordinates. -/
theorem norm_toLp_two_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ t ∈ S, f t) ^ 2 ≤ (S.card : ℝ) * ∑ t ∈ S, (f t) ^ 2 := by
  have hNonneg : 0 ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S, (f t₁ - f t₂) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hExpand : (∑ t₁ ∈ S, ∑ t₂ ∈ S, (f t₁ - f t₂) ^ 2) =
      2 * ((S.card : ℝ) * ∑ t ∈ S, (f t) ^ 2 - (∑ t ∈ S, f t) ^ 2) := by
    have hSub : ∀ t₁ : α, (∑ t₂ ∈ S, (f t₁ - f t₂) ^ 2) =
        (S.card : ℝ) * (f t₁) ^ 2 - f t₁ * (2 * ∑ t₂ ∈ S, f t₂) + ∑ t₂ ∈ S, (f t₂) ^ 2 := by
      intro t₁
      have hTerm : ∀ t₂ : α, (f t₁ - f t₂) ^ 2 = (f t₁) ^ 2 - f t₁ * (2 * f t₂) + (f t₂) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hSub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- Discrete Jensen inequality for the squared Euclidean $\ell^2$ norm of a finite average. -/
theorem card_mul_norm_toLp_two_sq_avg_le {α ι : Type*} [Fintype ι] (S : Finset α)
    (f : α → ι → ℝ) :
    (S.card : ℝ) * ‖(WithLp.toLp 2 ((1 / (S.card : ℝ)) • ∑ t ∈ S, f t) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      ∑ t ∈ S, ‖(WithLp.toLp 2 (f t) : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    simp only [norm_toLp_two_sq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hEq : (S.card : ℝ) * (1 / (S.card : ℝ) * ∑ t ∈ S, f t i) ^ 2 =
        (∑ t ∈ S, f t i) ^ 2 / (S.card : ℝ) := by field_simp [hPos.ne']
    rw [hEq, div_le_iff₀ hPos]
    linarith [sq_sum_le_card_mul_sum_sq S (fun t ↦ f t i)]

section CapAndPowerConcat
variable {G N : ℕ}

/-- Stacked capacity vector $\boldsymbol{x} = [{\boldsymbol{x}^{\mathrm{p}}}^\top,
{\boldsymbol{x}^{\mathrm{s}}}^\top]^\top \in \mathbb{R}^{G + N}$. -/
def concatCap (xP : Fin G → ℝ) (xS : Fin N → ℝ) : Fin (G + N) → ℝ := Fin.append xP xS
lemma concatCap_def (xP : Fin G → ℝ) (xS : Fin N → ℝ) : concatCap xP xS = Fin.append xP xS := rfl
@[simp, grind =] lemma concatCap_castAdd (xP : Fin G → ℝ) (xS : Fin N → ℝ) (g : Fin G) :
    concatCap xP xS (Fin.castAdd N g) = xP g := Fin.append_left xP xS g
@[simp, grind =] lemma concatCap_natAdd (xP : Fin G → ℝ) (xS : Fin N → ℝ) (n : Fin N) :
    concatCap xP xS (Fin.natAdd G n) = xS n := Fin.append_right xP xS n

/-- Generator subvector $\boldsymbol{x}^{\mathrm{p}} \in \mathbb{R}^G$ of $\boldsymbol{x}$. -/
def capGen (x : Fin (G + N) → ℝ) : Fin G → ℝ := fun g ↦ x (Fin.castAdd N g)
lemma capGen_def (x : Fin (G + N) → ℝ) : capGen x = fun g ↦ x (Fin.castAdd N g) := rfl
@[simp, grind =] lemma capGen_apply (x : Fin (G + N) → ℝ) (g : Fin G) :
    capGen x g = x (Fin.castAdd N g) := rfl

/-- Storage subvector $\boldsymbol{x}^{\mathrm{s}} \in \mathbb{R}^N$ of $\boldsymbol{x}$. -/
def capSto (x : Fin (G + N) → ℝ) : Fin N → ℝ := fun n ↦ x (Fin.natAdd G n)
lemma capSto_def (x : Fin (G + N) → ℝ) : capSto x = fun n ↦ x (Fin.natAdd G n) := rfl
@[simp, grind =] lemma capSto_apply (x : Fin (G + N) → ℝ) (n : Fin N) :
    capSto x n = x (Fin.natAdd G n) := rfl

@[simp, grind =] theorem capGen_concatCap (xP : Fin G → ℝ) (xS : Fin N → ℝ) :
    capGen (concatCap xP xS) = xP := by ext g; exact concatCap_castAdd xP xS g
@[simp, grind =] theorem capSto_concatCap (xP : Fin G → ℝ) (xS : Fin N → ℝ) :
    capSto (concatCap xP xS) = xS := by ext n; exact concatCap_natAdd xP xS n
@[simp, grind =] theorem concatCap_capGen_capSto (x : Fin (G + N) → ℝ) :
    concatCap (capGen x) (capSto x) = x := by
  ext i; exact Fin.addCases (fun g ↦ concatCap_castAdd _ _ g) (fun n ↦ concatCap_natAdd _ _ n) i

/-- Componentwise inequality characterization for stacked capacity vectors. -/
theorem concatCap_le_concatCap_iff {uP vP : Fin G → ℝ} {uS vS : Fin N → ℝ} :
    concatCap uP uS ≤ concatCap vP vS ↔ uP ≤ vP ∧ uS ≤ vS := by
  refine ⟨fun h ↦ ⟨fun g ↦ ?_, fun n ↦ ?_⟩, fun ⟨hP, hS⟩ i ↦ ?_⟩
  · simpa only [concatCap_castAdd] using h (Fin.castAdd N g)
  · simpa only [concatCap_natAdd] using h (Fin.natAdd G n)
  · exact Fin.addCases (fun g ↦ by simpa only [concatCap_castAdd] using hP g)
      (fun n ↦ by simpa only [concatCap_natAdd] using hS n) i

/-- Dot product decomposition on stacked capacity vectors $\mathbb{R}^{G + N}$. -/
theorem dotProduct_concatCap (c : Fin (G + N) → ℝ) (xP : Fin G → ℝ) (xS : Fin N → ℝ) :
    dotProduct c (concatCap xP xS) = dotProduct (capGen c) xP + dotProduct (capSto c) xS := by
  simp only [dotProduct, Fin.sum_univ_add, concatCap_castAdd, concatCap_natAdd,
    capGen_apply, capSto_apply]

/-- Stacked storage charging and discharging power vector $\boldsymbol{p}^{\mathrm{s}} =
[{\boldsymbol{p}^{\mathrm{c}}}^\top, {\boldsymbol{p}^{\mathrm{d}}}^\top]^\top$. -/
def concatStoPower (pC pD : Fin N → ℝ) : Fin (N + N) → ℝ := Fin.append pC pD
lemma concatStoPower_def (pC pD : Fin N → ℝ) : concatStoPower pC pD = Fin.append pC pD := rfl
@[simp, grind =] lemma concatStoPower_castAdd (pC pD : Fin N → ℝ) (n : Fin N) :
    concatStoPower pC pD (Fin.castAdd N n) = pC n := Fin.append_left pC pD n
@[grind =] lemma concatStoPower_natAdd (pC pD : Fin N → ℝ) (n : Fin N) :
    concatStoPower pC pD (Fin.natAdd N n) = pD n := Fin.append_right pC pD n
@[simp, grind =] lemma concatStoPower_addNat (pC pD : Fin N → ℝ) (n : Fin N) :
    concatStoPower pC pD (Fin.addNat n N) = pD n := by
  have h : Fin.addNat n N = Fin.natAdd N n := by ext; simp [Nat.add_comm]
  rw [h, concatStoPower_natAdd]

/-- Componentwise inequality characterization for stacked storage power vectors. -/
theorem concatStoPower_le_concatStoPower_iff {uC vC uD vD : Fin N → ℝ} :
    concatStoPower uC uD ≤ concatStoPower vC vD ↔ uC ≤ vC ∧ uD ≤ vD := concatCap_le_concatCap_iff

end CapAndPowerConcat

/-- Coordinate embedding of generator `g : Fin G` in $\boldsymbol{z}^{\mathrm{op}}_t$. -/
def opGenIdx (G N : ℕ) (g : Fin G) : Fin (G + 3 * N + 1) := ⟨g.1, by omega⟩
lemma opGenIdx_def (G N : ℕ) (g : Fin G) : opGenIdx G N g = ⟨g.1, by omega⟩ := rfl
@[simp, grind =] lemma val_opGenIdx (G N : ℕ) (g : Fin G) : (opGenIdx G N g).1 = g.1 := rfl

/-- Coordinate index of non-supplied demand $d^{\mathrm{ns}}_t$ in $\boldsymbol{z}^{\mathrm{op}}_t$.
-/
def opNsIdx (G N : ℕ) : Fin (G + 3 * N + 1) := ⟨G, by omega⟩
lemma opNsIdx_def (G N : ℕ) : opNsIdx G N = ⟨G, by omega⟩ := rfl
@[simp, grind =] lemma val_opNsIdx (G N : ℕ) : (opNsIdx G N).1 = G := rfl

/-- Coordinate embedding of storage state $s_{t,n}$ in $\boldsymbol{z}^{\mathrm{op}}_t$. -/
def opStoIdx (G N : ℕ) (n : Fin N) : Fin (G + 3 * N + 1) := ⟨G + 1 + n.1, by omega⟩
lemma opStoIdx_def (G N : ℕ) (n : Fin N) : opStoIdx G N n = ⟨G + 1 + n.1, by omega⟩ := rfl
@[simp, grind =] lemma val_opStoIdx (G N : ℕ) (n : Fin N) : (opStoIdx G N n).1 = G + 1 + n.1 := rfl

/-- Injectivity of `opStoIdx G N`. -/
theorem opStoIdx_injective (G N : ℕ) : Function.Injective (opStoIdx G N) := by
  intro n₁ n₂ h; ext; have hv := congrArg Fin.val h; simp only [val_opStoIdx] at hv; omega

/-- Coordinate embedding of storage charging power $p^{\mathrm{c}}_{t,n}$ in
$\boldsymbol{z}^{\mathrm{op}}_t$. -/
def opChrIdx (G N : ℕ) (n : Fin N) : Fin (G + 3 * N + 1) := ⟨G + 1 + N + n.1, by omega⟩
lemma opChrIdx_def (G N : ℕ) (n : Fin N) : opChrIdx G N n = ⟨G + 1 + N + n.1, by omega⟩ := rfl
@[simp, grind =] lemma val_opChrIdx (G N : ℕ) (n : Fin N) :
    (opChrIdx G N n).1 = G + 1 + N + n.1 := rfl

/-- Coordinate embedding of storage discharging power $p^{\mathrm{d}}_{t,n}$ in
$\boldsymbol{z}^{\mathrm{op}}_t$. -/
def opDisIdx (G N : ℕ) (n : Fin N) : Fin (G + 3 * N + 1) := ⟨G + 1 + 2 * N + n.1, by omega⟩
lemma opDisIdx_def (G N : ℕ) (n : Fin N) : opDisIdx G N n = ⟨G + 1 + 2 * N + n.1, by omega⟩ := rfl
@[simp, grind =] lemma val_opDisIdx (G N : ℕ) (n : Fin N) :
    (opDisIdx G N n).1 = G + 1 + 2 * N + n.1 := rfl

/-- Stacked operational vector $\boldsymbol{z}^{\mathrm{op}} =
[\boldsymbol{p}^\top, d^{\mathrm{ns}}, \boldsymbol{s}^\top,
{\boldsymbol{p}^{\mathrm{c}}}^\top, {\boldsymbol{p}^{\mathrm{d}}}^\top]^\top \in
\mathbb{R}^{G + 3N + 1}$. -/
def opVec {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) :
    Fin (G + 3 * N + 1) → ℝ := fun i ↦
  if h1 : i.1 < G then p ⟨i.1, h1⟩
  else if _ : i.1 = G then dNs
  else if h3 : i.1 < G + 1 + N then s ⟨i.1 - (G + 1), by omega⟩
  else if h4 : i.1 < G + 1 + 2 * N then pC ⟨i.1 - (G + 1 + N), by omega⟩
  else pD ⟨i.1 - (G + 1 + 2 * N), by omega⟩
lemma opVec_def {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) :
    opVec p dNs s pC pD = fun i ↦
      if h1 : i.1 < G then p ⟨i.1, h1⟩
      else if _ : i.1 = G then dNs
      else if h3 : i.1 < G + 1 + N then s ⟨i.1 - (G + 1), by omega⟩
      else if h4 : i.1 < G + 1 + 2 * N then pC ⟨i.1 - (G + 1 + N), by omega⟩
      else pD ⟨i.1 - (G + 1 + 2 * N), by omega⟩ := rfl

@[simp, grind =]
theorem opVec_opGenIdx {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) (g : Fin G) :
    opVec p dNs s pC pD (opGenIdx G N g) = p g := by simp [opVec, opGenIdx]
@[simp, grind =]
theorem opVec_opNsIdx {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) :
    opVec p dNs s pC pD (opNsIdx G N) = dNs := by simp [opVec, opNsIdx]
@[simp, grind =]
theorem opVec_opStoIdx {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) (n : Fin N) :
    opVec p dNs s pC pD (opStoIdx G N n) = s n := by
  have h1 : ¬ (G + 1 + n.1 < G) := by omega
  have h2 : ¬ (G + 1 + n.1 = G) := by omega
  have h3 : G + 1 + n.1 < G + 1 + N := by omega
  simp [opVec, opStoIdx, h1, h2, h3]
@[simp, grind =]
theorem opVec_opChrIdx {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) (n : Fin N) :
    opVec p dNs s pC pD (opChrIdx G N n) = pC n := by
  have h1 : ¬ (G + 1 + N + n.1 < G) := by omega
  have h2 : ¬ (G + 1 + N + n.1 = G) := by omega
  have h3 : ¬ (G + 1 + N + n.1 < G + 1 + N) := by omega
  have h4 : G + 1 + N + n.1 < G + 1 + 2 * N := by omega
  have hSub : G + 1 + N + n.1 - (G + 1 + N) = n.1 := by omega
  simp [opVec, opChrIdx, h1, h2, h3, h4, hSub]
@[simp, grind =]
theorem opVec_opDisIdx {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) (n : Fin N) :
    opVec p dNs s pC pD (opDisIdx G N n) = pD n := by
  have h1 : ¬ (G + 1 + 2 * N + n.1 < G) := by omega
  have h2 : ¬ (G + 1 + 2 * N + n.1 = G) := by omega
  have h3 : ¬ (G + 1 + 2 * N + n.1 < G + 1 + N) := by omega
  have h4 : ¬ (G + 1 + 2 * N + n.1 < G + 1 + 2 * N) := by omega
  have hSub : G + 1 + 2 * N + n.1 - (G + 1 + 2 * N) = n.1 := by omega
  simp [opVec, opDisIdx, h1, h2, h3, h4, hSub]

/-- Zero operational vector identity. -/
@[simp, grind =] theorem opVec_zero (G N : ℕ) :
    opVec (0 : Fin G → ℝ) 0 (0 : Fin N → ℝ) 0 0 = 0 := by
  ext i; simp only [opVec, Pi.zero_apply]; split_ifs <;> rfl

/-- Additivity of `opVec` in all five component blocks. -/
theorem opVec_add {G N : ℕ} (p₁ p₂ : Fin G → ℝ) (d₁ d₂ : ℝ) (s₁ s₂ pC₁ pC₂ pD₁ pD₂ : Fin N → ℝ) :
    opVec (p₁ + p₂) (d₁ + d₂) (s₁ + s₂) (pC₁ + pC₂) (pD₁ + pD₂) =
      opVec p₁ d₁ s₁ pC₁ pD₁ + opVec p₂ d₂ s₂ pC₂ pD₂ := by
  ext i; simp only [opVec, Pi.add_apply]; split_ifs <;> rfl

/-- Subtraction linearity of `opVec` in all five component blocks. -/
theorem opVec_sub {G N : ℕ} (p₁ p₂ : Fin G → ℝ) (d₁ d₂ : ℝ) (s₁ s₂ pC₁ pC₂ pD₁ pD₂ : Fin N → ℝ) :
    opVec (p₁ - p₂) (d₁ - d₂) (s₁ - s₂) (pC₁ - pC₂) (pD₁ - pD₂) =
      opVec p₁ d₁ s₁ pC₁ pD₁ - opVec p₂ d₂ s₂ pC₂ pD₂ := by
  ext i; simp only [opVec, Pi.sub_apply]; split_ifs <;> rfl

/-- Scalar-multiplication linearity of `opVec`. -/
theorem opVec_smul {G N : ℕ} (c : ℝ) (p : Fin G → ℝ) (dNs : ℝ) (s pC pD : Fin N → ℝ) :
    opVec (c • p) (c * dNs) (c • s) (c • pC) (c • pD) = c • opVec p dNs s pC pD := by
  ext i; simp only [opVec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

/-- Finite-sum linearity of `opVec` across a `Finset`. -/
theorem opVec_sum {α : Type*} {G N : ℕ} (S : Finset α) (p : α → Fin G → ℝ) (dNs : α → ℝ)
    (s pC pD : α → Fin N → ℝ) :
    opVec (∑ a ∈ S, p a) (∑ a ∈ S, dNs a) (∑ a ∈ S, s a) (∑ a ∈ S, pC a) (∑ a ∈ S, pD a) =
      ∑ a ∈ S, opVec (p a) (dNs a) (s a) (pC a) (pD a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [Finset.sum_insert ha, opVec_add, ih]

private lemma opVec_sto_only_eq_zero_of_forall_ne {G N : ℕ} (s : Fin N → ℝ)
    {j : Fin (G + 3 * N + 1)} (hj : ∀ n : Fin N, j ≠ opStoIdx G N n) :
    opVec (0 : Fin G → ℝ) 0 s 0 0 j = 0 := by
  simp only [opVec, Pi.zero_apply]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso; refine hj ⟨j.1 - (G + 1), by omega⟩ ?_; ext; simp [opStoIdx]; omega
  · rfl
  · rfl

/-- Action of any matrix `A` on `opVec 0 0 s 0 0` extracts the storage-state columns of `A`. -/
theorem mulVec_opVec_sto_only {G N R : ℕ} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (s : Fin N → ℝ) (r : Fin R) :
    A.mulVec (opVec 0 0 s 0 0) r = ∑ n : Fin N, A r (opStoIdx G N n) * s n := by
  simp only [Matrix.mulVec, dotProduct]
  have hMap : (∑ n : Fin N, A r (opStoIdx G N n) * s n) =
      ∑ j ∈ Finset.univ.image (opStoIdx G N), A r j * opVec 0 0 s 0 0 j := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ opStoIdx_injective G N h)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [opVec_opStoIdx]
  rw [hMap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjNotMem ↦ ?_).symm
  have hj : ∀ n : Fin N, j ≠ opStoIdx G N n :=
    fun n hEq ↦ hjNotMem (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, hEq.symm⟩)
  rw [opVec_sto_only_eq_zero_of_forall_ne s hj, mul_zero]

/-- Storage-state penalty selection matrix
$\mathbf{A} = [\mathbf{0}_{N \times (G+1)}, \mathbf{I}_N, \mathbf{0}_{N \times 2N}]$. -/
def storagePenaltyMatrix (G N : ℕ) : Matrix (Fin N) (Fin (G + 3 * N + 1)) ℝ :=
  Matrix.of fun n j ↦ if j = opStoIdx G N n then 1 else 0
lemma storagePenaltyMatrix_def (G N : ℕ) :
    storagePenaltyMatrix G N = Matrix.of fun n j ↦ if j = opStoIdx G N n then 1 else 0 := rfl
@[simp, grind =] lemma storagePenaltyMatrix_apply (G N : ℕ) (n : Fin N) (j : Fin (G + 3 * N + 1)) :
    storagePenaltyMatrix G N n j = if j = opStoIdx G N n then 1 else 0 := rfl

/-- Multiplying `storagePenaltyMatrix G N` by `opVec p dNs s pC pD` extracts `s`. -/
@[simp, grind =] theorem storagePenaltyMatrix_mulVec_opVec {G N : ℕ} (p : Fin G → ℝ) (dNs : ℝ)
    (s pC pD : Fin N → ℝ) : (storagePenaltyMatrix G N).mulVec (opVec p dNs s pC pD) = s := by
  ext n; simp [Matrix.mulVec, dotProduct, storagePenaltyMatrix]

/-- Predicate asserting that the `N` columns of `A` corresponding to storage states vanish. -/
def IsStateIndependentMatrix {G N R : ℕ} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) : Prop :=
  ∀ (r : Fin R) (n : Fin N), A r (opStoIdx G N n) = 0
lemma isStateIndependentMatrix_def {G N R : ℕ} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) :
    IsStateIndependentMatrix A = ∀ (r : Fin R) (n : Fin N), A r (opStoIdx G N n) = 0 := rfl
@[simp, grind =] lemma isStateIndependentMatrix_iff {G N R : ℕ}
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} :
    IsStateIndependentMatrix A ↔ ∀ (r : Fin R) (n : Fin N), A r (opStoIdx G N n) = 0 := Iff.rfl

/-- `A` has zero storage-state columns iff `A.mulVec (opVec p dNs s pC pD)` is invariant under
changes to `s`. -/
theorem isStateIndependentMatrix_iff_mulVec_opVec_eq {G N R : ℕ}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) :
    IsStateIndependentMatrix A ↔
      ∀ (p : Fin G → ℝ) (dNs : ℝ) (s₁ s₂ pC pD : Fin N → ℝ),
        A.mulVec (opVec p dNs s₁ pC pD) = A.mulVec (opVec p dNs s₂ pC pD) := by
  constructor
  · intro hA p dNs s₁ s₂ pC pD; ext r
    rw [← sub_eq_zero, ← Pi.sub_apply, ← Matrix.mulVec_sub]
    have hDiff : opVec p dNs s₁ pC pD - opVec p dNs s₂ pC pD = opVec 0 0 (s₁ - s₂) 0 0 := by
      simpa using (opVec_sub p p dNs dNs s₁ s₂ pC pC pD pD).symm
    rw [hDiff, mulVec_opVec_sto_only]; exact Finset.sum_eq_zero fun n _ ↦ by simp [hA r n]
  · intro hEq r n; classical
    have hEval := congrFun (hEq 0 0 (Pi.single n 1) 0 0 0) r
    rw [opVec_zero, Matrix.mulVec_zero, Pi.zero_apply, mulVec_opVec_sto_only] at hEval
    simpa [Pi.single_apply] using hEval

/-- For positive storage count `N`, `storagePenaltyMatrix G N` is not state-independent. -/
theorem not_isStateIndependentMatrix_storagePenaltyMatrix {G N : ℕ} (hN : 0 < N) :
    ¬ IsStateIndependentMatrix (storagePenaltyMatrix G N) := by
  intro hA; have h0 := hA ⟨0, hN⟩ ⟨0, hN⟩; simp at h0

end EuclideanAndVectors

/-! ### Full-scale MILP and MIQP GEP optimization formulations -/

section FullScaleGEP

/-- Horizon problem specification for a Generation Expansion Planning program with `G` generators,
`N` energy storage units, and `T` discrete time periods. -/
@[ext] structure GEPProgram (G N T : ℕ) where
  /-- Capital investment cost vector $\boldsymbol{C}^{\mathrm{inv}} \in \mathbb{R}^{G + N}$. -/
  cInv : Fin (G + N) → ℝ
  /-- Generator operational cost vector $\boldsymbol{C}^{\mathrm{p}} \in \mathbb{R}^G$. -/
  cP : Fin G → ℝ
  /-- Penalty cost $C^{\mathrm{ns}} \in \mathbb{R}$ for non-supplied energy demand. -/
  cNs : ℝ
  /-- Sampling duration $\Delta \in \mathbb{R}$ of each discrete time period. -/
  delta : ℝ
  /-- Storage charging efficiency vector $\boldsymbol{\eta}^{\mathrm{c}} \in \mathbb{R}^N$. -/
  etaC : Fin N → ℝ
  /-- Storage discharging efficiency vector $\boldsymbol{\eta}^{\mathrm{d}} \in \mathbb{R}^N$. -/
  etaD : Fin N → ℝ
  /-- Initial storage state-of-charge vector $\boldsymbol{S}^0 \in \mathbb{R}^N$. -/
  sInit : Fin N → ℝ
  /-- Minimum storage charging power $\underline{\boldsymbol{P}}^{\mathrm{c}} \in \mathbb{R}^N$. -/
  pCLower : Fin N → ℝ
  /-- Maximum storage charging power $\overline{\boldsymbol{P}}^{\mathrm{c}} \in \mathbb{R}^N$. -/
  pCUpper : Fin N → ℝ
  /-- Minimum storage discharging power $\underline{\boldsymbol{P}}^{\mathrm{d}}$. -/
  pDLower : Fin N → ℝ
  /-- Maximum storage discharging power $\overline{\boldsymbol{P}}^{\mathrm{d}}$. -/
  pDUpper : Fin N → ℝ
  /-- Lower installed capacity limits $\underline{\boldsymbol{X}} \in \mathbb{R}^{G + N}$. -/
  xLower : Fin (G + N) → ℝ
  /-- Upper installed capacity limits $\overline{\boldsymbol{X}} \in \mathbb{R}^{G + N}$. -/
  xUpper : Fin (G + N) → ℝ
  /-- Energy demand time series $D_t \in \mathbb{R}$ for $t \in \boldsymbol{T}$. -/
  demand : Fin T → ℝ
  /-- Generator availability / capacity factor vectors $\boldsymbol{F}_t \in \mathbb{R}^G$. -/
  capFactor : Fin T → Fin G → ℝ

/-- Stacked lower storage power limit $\underline{\boldsymbol{P}}^{\mathrm{s}}$. -/
def GEPProgram.pSLower {G N T : ℕ} (P : GEPProgram G N T) : Fin (N + N) → ℝ :=
  concatStoPower P.pCLower P.pDLower
lemma GEPProgram.pSLower_def {G N T : ℕ} (P : GEPProgram G N T) :
    P.pSLower = concatStoPower P.pCLower P.pDLower := rfl
@[simp, grind =] lemma GEPProgram.pSLower_castAdd {G N T : ℕ} (P : GEPProgram G N T) (n : Fin N) :
    P.pSLower (Fin.castAdd N n) = P.pCLower n := concatStoPower_castAdd _ _ n
@[grind =] lemma GEPProgram.pSLower_natAdd {G N T : ℕ} (P : GEPProgram G N T) (n : Fin N) :
    P.pSLower (Fin.natAdd N n) = P.pDLower n := concatStoPower_natAdd _ _ n
@[simp, grind =] lemma GEPProgram.pSLower_addNat {G N T : ℕ} (P : GEPProgram G N T) (n : Fin N) :
    P.pSLower (Fin.addNat n N) = P.pDLower n := concatStoPower_addNat _ _ n

/-- Stacked upper storage power limit $\overline{\boldsymbol{P}}^{\mathrm{s}}$. -/
def GEPProgram.pSUpper {G N T : ℕ} (P : GEPProgram G N T) : Fin (N + N) → ℝ :=
  concatStoPower P.pCUpper P.pDUpper
lemma GEPProgram.pSUpper_def {G N T : ℕ} (P : GEPProgram G N T) :
    P.pSUpper = concatStoPower P.pCUpper P.pDUpper := rfl
@[simp, grind =] lemma GEPProgram.pSUpper_castAdd {G N T : ℕ} (P : GEPProgram G N T) (n : Fin N) :
    P.pSUpper (Fin.castAdd N n) = P.pCUpper n := concatStoPower_castAdd _ _ n
@[grind =] lemma GEPProgram.pSUpper_natAdd {G N T : ℕ} (P : GEPProgram G N T) (n : Fin N) :
    P.pSUpper (Fin.natAdd N n) = P.pDUpper n := concatStoPower_natAdd _ _ n
@[simp, grind =] lemma GEPProgram.pSUpper_addNat {G N T : ℕ} (P : GEPProgram G N T) (n : Fin N) :
    P.pSUpper (Fin.addNat n N) = P.pDUpper n := concatStoPower_addNat _ _ n

/-- Decision variables $\boldsymbol{z}$ of the full-scale GEP optimization formulations over `G`
generators, `N` storage units, and `T` time periods. -/
@[ext] structure FullDecision (G N T : ℕ) where
  /-- Installed generator capacities $\boldsymbol{x}^{\mathrm{p}} \in \mathbb{R}^G$. -/
  xP : Fin G → ℝ
  /-- Installed storage capacities $\boldsymbol{x}^{\mathrm{s}} \in \mathbb{R}^N$. -/
  xS : Fin N → ℝ
  /-- Binary investment indicators $\boldsymbol{b} \in \mathbb{R}^{G + N}$. -/
  b : Fin (G + N) → ℝ
  /-- Generator power dispatch $\boldsymbol{p}_t \in \mathbb{R}^G$ at period $t$. -/
  p : Fin T → Fin G → ℝ
  /-- Storage state of charge $\boldsymbol{s}_t \in \mathbb{R}^N$ at $t \in \{0, \dots, T\}$. -/
  s : Fin (T + 1) → Fin N → ℝ
  /-- Storage charging power $\boldsymbol{p}^{\mathrm{c}}_t \in \mathbb{R}^N$ at period $t$. -/
  pC : Fin T → Fin N → ℝ
  /-- Storage discharging power $\boldsymbol{p}^{\mathrm{d}}_t \in \mathbb{R}^N$ at period $t$. -/
  pD : Fin T → Fin N → ℝ
  /-- Non-supplied energy demand $d^{\mathrm{ns}}_t \in \mathbb{R}$ at period $t$. -/
  dNs : Fin T → ℝ

/-- Stacked installed capacity vector $\boldsymbol{x}$ of `z`. -/
def FullDecision.x {G N T : ℕ} (z : FullDecision G N T) : Fin (G + N) → ℝ := concatCap z.xP z.xS
lemma FullDecision.x_def {G N T : ℕ} (z : FullDecision G N T) : z.x = concatCap z.xP z.xS := rfl
@[simp, grind =] lemma FullDecision.x_castAdd {G N T : ℕ} (z : FullDecision G N T) (g : Fin G) :
    z.x (Fin.castAdd N g) = z.xP g := concatCap_castAdd _ _ g
@[simp, grind =] lemma FullDecision.x_natAdd {G N T : ℕ} (z : FullDecision G N T) (n : Fin N) :
    z.x (Fin.natAdd G n) = z.xS n := concatCap_natAdd _ _ n

/-- Stacked storage power vector $\boldsymbol{p}^{\mathrm{s}}_t$ at `t`. -/
def FullDecision.pS {G N T : ℕ} (z : FullDecision G N T) (t : Fin T) : Fin (N + N) → ℝ :=
  concatStoPower (z.pC t) (z.pD t)
lemma FullDecision.pS_def {G N T : ℕ} (z : FullDecision G N T) (t : Fin T) :
    z.pS t = concatStoPower (z.pC t) (z.pD t) := rfl
@[simp, grind =] lemma FullDecision.pS_castAdd {G N T : ℕ} (z : FullDecision G N T) (t : Fin T)
    (n : Fin N) : z.pS t (Fin.castAdd N n) = z.pC t n := concatStoPower_castAdd _ _ n
@[grind =] lemma FullDecision.pS_natAdd {G N T : ℕ} (z : FullDecision G N T) (t : Fin T)
    (n : Fin N) : z.pS t (Fin.natAdd N n) = z.pD t n := concatStoPower_natAdd _ _ n
@[simp, grind =] lemma FullDecision.pS_addNat {G N T : ℕ} (z : FullDecision G N T) (t : Fin T)
    (n : Fin N) : z.pS t (Fin.addNat n N) = z.pD t n := concatStoPower_addNat _ _ n

/-- Stacked operational vector $\boldsymbol{z}^{\mathrm{op}}_t \in \mathbb{R}^{G + 3N + 1}$ at `t`.
-/
def FullDecision.zOp {G N T : ℕ} (z : FullDecision G N T) (t : Fin T) :
    Fin (G + 3 * N + 1) → ℝ := opVec (z.p t) (z.dNs t) (z.s t.castSucc) (z.pC t) (z.pD t)
lemma FullDecision.zOp_def {G N T : ℕ} (z : FullDecision G N T) (t : Fin T) :
    z.zOp t = opVec (z.p t) (z.dNs t) (z.s t.castSucc) (z.pC t) (z.pD t) := rfl
@[simp, grind =] lemma FullDecision.zOp_opStoIdx {G N T : ℕ} (z : FullDecision G N T) (t : Fin T)
    (n : Fin N) : z.zOp t (opStoIdx G N n) = z.s t.castSucc n := opVec_opStoIdx _ _ _ _ _ n

/-- Continuous full-scale GEP constraints: non-negativity of all decision variables together with
energy balance, storage dynamics and initialization, storage power and energy limits, generator
dispatch limits, and indicator-scaled investment capacity bounds. -/
structure IsFullContinuousFeasible {G N T : ℕ} (P : GEPProgram G N T)
    (z : FullDecision G N T) : Prop where
  /-- Non-negativity of installed generator capacities $\boldsymbol{x}^{\mathrm{p}} \ge 0$. -/
  xP_nonneg : 0 ≤ z.xP
  /-- Non-negativity of installed storage capacities $\boldsymbol{x}^{\mathrm{s}} \ge 0$. -/
  xS_nonneg : 0 ≤ z.xS
  /-- Non-negativity of investment indicator variables $\boldsymbol{b} \ge 0$. -/
  b_nonneg : 0 ≤ z.b
  /-- Non-negativity of storage charging power $\boldsymbol{p}^{\mathrm{c}}_t \ge 0$. -/
  pC_nonneg : ∀ t : Fin T, 0 ≤ z.pC t
  /-- Non-negativity of storage discharging power $\boldsymbol{p}^{\mathrm{d}}_t \ge 0$. -/
  pD_nonneg : ∀ t : Fin T, 0 ≤ z.pD t
  /-- Non-negativity of non-supplied demand $d^{\mathrm{ns}}_t \ge 0$. -/
  dNs_nonneg : ∀ t : Fin T, 0 ≤ z.dNs t
  /-- Period energy balance. -/
  power_balance : ∀ t : Fin T,
    (∑ g : Fin G, z.p t g) * P.delta +
      (∑ n : Fin N, (z.pD t n - z.pC t n)) * P.delta + z.dNs t = P.demand t
  /-- Discrete-time storage state transition. -/
  storage_state : ∀ t : Fin T,
    z.s t.succ = z.s t.castSucc + P.delta • (P.etaC * z.pC t - P.etaD * z.pD t)
  /-- Initial storage state condition $\boldsymbol{s}_0 = \boldsymbol{S}^0$. -/
  storage_init : z.s 0 = P.sInit
  /-- Storage charging and discharging power bounds. -/
  storage_power_limits : ∀ t : Fin T, P.pSLower ≤ z.pS t ∧ z.pS t ≤ P.pSUpper
  /-- Storage energy capacity bounds $0 \le \boldsymbol{s}_t \le \boldsymbol{x}^{\mathrm{s}}
  \Delta$. -/
  storage_limits : ∀ t : Fin (T + 1), 0 ≤ z.s t ∧ z.s t ≤ P.delta • z.xS
  /-- Generator dispatch bounds $0 \le \boldsymbol{p}_t \le \boldsymbol{F}_t \circ
  \boldsymbol{x}^{\mathrm{p}}$. -/
  gen_limits : ∀ t : Fin T, 0 ≤ z.p t ∧ z.p t ≤ P.capFactor t * z.xP
  /-- Investment capacity bounds $\boldsymbol{b} \circ \underline{\boldsymbol{X}} \le
  \boldsymbol{x} \le \boldsymbol{b} \circ \overline{\boldsymbol{X}}$. -/
  inv_limits : z.b * P.xLower ≤ z.x ∧ z.x ≤ z.b * P.xUpper

section FullFeasibilityAndObjectives
variable {G N T R : ℕ}

/-- Full-scale MILP and MIQP feasibility with binary $\boldsymbol{b} \in \{0, 1\}^{G + N}$. -/
def IsFullFeasible (P : GEPProgram G N T) (z : FullDecision G N T) : Prop :=
  IsFullContinuousFeasible P z ∧ Optimization.IsBinaryVec z.b
lemma isFullFeasible_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    IsFullFeasible P z = (IsFullContinuousFeasible P z ∧ Optimization.IsBinaryVec z.b) := rfl
@[simp, grind =] lemma isFullFeasible_iff {P : GEPProgram G N T} {z : FullDecision G N T} :
    IsFullFeasible P z ↔ IsFullContinuousFeasible P z ∧ Optimization.IsBinaryVec z.b := Iff.rfl

/-- Full-scale LP/QP relaxation feasibility with $\boldsymbol{b} \in [0, 1]^{G + N}$. -/
def IsFullLPRelaxFeasible (P : GEPProgram G N T) (z : FullDecision G N T) : Prop :=
  IsFullContinuousFeasible P z ∧ Optimization.IsUnitIntervalVec z.b
lemma isFullLPRelaxFeasible_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    IsFullLPRelaxFeasible P z =
      (IsFullContinuousFeasible P z ∧ Optimization.IsUnitIntervalVec z.b) := rfl
@[simp, grind =] lemma isFullLPRelaxFeasible_iff {P : GEPProgram G N T} {z : FullDecision G N T} :
    IsFullLPRelaxFeasible P z ↔
      IsFullContinuousFeasible P z ∧ Optimization.IsUnitIntervalVec z.b := Iff.rfl

/-- Every full-scale MIP-feasible decision is feasible for the unit-interval relaxation. -/
theorem IsFullFeasible.isFullLPRelaxFeasible {P : GEPProgram G N T} {z : FullDecision G N T}
    (hz : IsFullFeasible P z) : IsFullLPRelaxFeasible P z := ⟨hz.1, hz.2.isUnitIntervalVec⟩

/-- Convex full-scale second-stage subproblem feasibility with fixed binaries $\boldsymbol{b} =
\boldsymbol{b}^\star$. -/
def IsFullFixedBinaryFeasible (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ)
    (z : FullDecision G N T) : Prop := IsFullContinuousFeasible P z ∧ z.b = bStar
lemma isFullFixedBinaryFeasible_def (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ)
    (z : FullDecision G N T) :
    IsFullFixedBinaryFeasible P bStar z = (IsFullContinuousFeasible P z ∧ z.b = bStar) := rfl
@[simp, grind =] lemma isFullFixedBinaryFeasible_iff {P : GEPProgram G N T}
    {bStar : Fin (G + N) → ℝ} {z : FullDecision G N T} :
    IsFullFixedBinaryFeasible P bStar z ↔ IsFullContinuousFeasible P z ∧ z.b = bStar := Iff.rfl

/-- Any feasible solution of the fixed-binary full-scale subproblem with binary `bStar` is feasible
for the full-scale MILP and MIQP formulations. -/
theorem IsFullFixedBinaryFeasible.isFullFeasible {P : GEPProgram G N T} {bStar : Fin (G + N) → ℝ}
    {z : FullDecision G N T} (hz : IsFullFixedBinaryFeasible P bStar z)
    (hb : Optimization.IsBinaryVec bStar) : IsFullFeasible P z := ⟨hz.1, hz.2 ▸ hb⟩

/-- Feasible set of the full-scale MILP and MIQP GEP formulations. -/
def fullFeasibleSet (P : GEPProgram G N T) : Set (FullDecision G N T) := {z | IsFullFeasible P z}
lemma fullFeasibleSet_def (P : GEPProgram G N T) : fullFeasibleSet P = {z | IsFullFeasible P z} :=
  rfl
@[simp, grind =] lemma mem_fullFeasibleSet_iff {P : GEPProgram G N T} {z : FullDecision G N T} :
    z ∈ fullFeasibleSet P ↔ IsFullFeasible P z := Iff.rfl

/-- Feasible set of the unit-interval relaxation of the full-scale GEP formulations. -/
def fullLPRelaxFeasibleSet (P : GEPProgram G N T) : Set (FullDecision G N T) :=
  {z | IsFullLPRelaxFeasible P z}
lemma fullLPRelaxFeasibleSet_def (P : GEPProgram G N T) :
    fullLPRelaxFeasibleSet P = {z | IsFullLPRelaxFeasible P z} := rfl
@[simp, grind =] lemma mem_fullLPRelaxFeasibleSet_iff {P : GEPProgram G N T}
    {z : FullDecision G N T} :
    z ∈ fullLPRelaxFeasibleSet P ↔ IsFullLPRelaxFeasible P z := Iff.rfl

/-- Feasible set of the fixed-binary convex full-scale subproblem. -/
def fullFixedBinaryFeasibleSet (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) :
    Set (FullDecision G N T) := {z | IsFullFixedBinaryFeasible P bStar z}
lemma fullFixedBinaryFeasibleSet_def (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) :
    fullFixedBinaryFeasibleSet P bStar = {z | IsFullFixedBinaryFeasible P bStar z} := rfl
@[simp, grind =] lemma mem_fullFixedBinaryFeasibleSet_iff {P : GEPProgram G N T}
    {bStar : Fin (G + N) → ℝ} {z : FullDecision G N T} :
    z ∈ fullFixedBinaryFeasibleSet P bStar ↔ IsFullFixedBinaryFeasible P bStar z := Iff.rfl

/-- Inclusion of `fullFixedBinaryFeasibleSet P bStar` into `fullFeasibleSet P` for binary `bStar`.
-/
theorem fullFixedBinaryFeasibleSet_subset_fullFeasibleSet (P : GEPProgram G N T)
    {bStar : Fin (G + N) → ℝ} (hb : Optimization.IsBinaryVec bStar) :
    fullFixedBinaryFeasibleSet P bStar ⊆ fullFeasibleSet P := fun _ hz ↦ hz.isFullFeasible hb

/-- Inclusion of `fullFeasibleSet P` into `fullLPRelaxFeasibleSet P`. -/
theorem fullFeasibleSet_subset_fullLPRelaxFeasibleSet (P : GEPProgram G N T) :
    fullFeasibleSet P ⊆ fullLPRelaxFeasibleSet P := fun _ hz ↦ hz.isFullLPRelaxFeasible

/-- Capital investment cost ${\boldsymbol{C}^{\mathrm{inv}}}^\top \boldsymbol{x}$ of `z`. -/
def fullInvCost (P : GEPProgram G N T) (z : FullDecision G N T) : ℝ := dotProduct P.cInv z.x
lemma fullInvCost_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullInvCost P z = dotProduct P.cInv z.x := rfl
@[simp, grind =] lemma fullInvCost_apply (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullInvCost P z = dotProduct P.cInv z.x := rfl

/-- Single-period operational cost ${\boldsymbol{C}^{\mathrm{p}}}^\top \boldsymbol{p}_t \Delta +
C^{\mathrm{ns}} d^{\mathrm{ns}}_t$ at period `t`. -/
def fullPeriodOpCost (P : GEPProgram G N T) (z : FullDecision G N T) (t : Fin T) : ℝ :=
  dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t
lemma fullPeriodOpCost_def (P : GEPProgram G N T) (z : FullDecision G N T) (t : Fin T) :
    fullPeriodOpCost P z t = dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t := rfl
@[simp, grind =] lemma fullPeriodOpCost_apply (P : GEPProgram G N T) (z : FullDecision G N T)
    (t : Fin T) :
    fullPeriodOpCost P z t = dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t := rfl

/-- Total operational cost over the horizon. -/
def fullOpCost (P : GEPProgram G N T) (z : FullDecision G N T) : ℝ :=
  ∑ t : Fin T, fullPeriodOpCost P z t
lemma fullOpCost_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullOpCost P z = ∑ t : Fin T, fullPeriodOpCost P z t := rfl
@[simp, grind =] lemma fullOpCost_apply (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullOpCost P z = ∑ t : Fin T, (dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t) := rfl

/-- Full-scale MILP objective functional $J(\boldsymbol{z})$. -/
def fullMILPObj (P : GEPProgram G N T) (z : FullDecision G N T) : ℝ :=
  dotProduct P.cInv z.x + ∑ t : Fin T, (dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t)
lemma fullMILPObj_def (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullMILPObj P z = dotProduct P.cInv z.x +
      ∑ t : Fin T, (dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t) := rfl
@[simp, grind =] lemma fullMILPObj_apply (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullMILPObj P z = dotProduct P.cInv z.x +
      ∑ t : Fin T, (dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t) := rfl

/-- Decomposition of `fullMILPObj` into investment and operational cost components. -/
theorem fullMILPObj_eq_invCost_add_opCost (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullMILPObj P z = fullInvCost P z + fullOpCost P z := rfl

/-- Full-scale quadratic operational regularization penalty. -/
noncomputable def fullQuadPenalty (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) : ℝ :=
  ∑ t : Fin T, ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2
lemma fullQuadPenalty_def (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) :
    fullQuadPenalty A zRef z =
      ∑ t : Fin T,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl
@[simp, grind =] lemma fullQuadPenalty_apply (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) :
    fullQuadPenalty A zRef z =
      ∑ t : Fin T,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl

/-- Full-scale MIQP objective functional $\bar{J}(\boldsymbol{z})$. -/
noncomputable def fullMIQPObj (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) : ℝ :=
  fullMILPObj P z +
    ∑ t : Fin T, ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2
lemma fullMIQPObj_def (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) :
    fullMIQPObj P A zRef z = fullMILPObj P z +
      ∑ t : Fin T,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl
@[simp, grind =] lemma fullMIQPObj_apply (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) :
    fullMIQPObj P A zRef z = fullMILPObj P z +
      ∑ t : Fin T,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl

/-- Evaluating the quadratic penalty with `storagePenaltyMatrix G N` penalizes squared Euclidean
deviations of the storage states $\boldsymbol{s}_t$ from $\boldsymbol{Z}^{\mathrm{ref}}_t$. -/
theorem storage_quadratic_penalty (z : FullDecision G N T) (zRef : Fin T → Fin N → ℝ) :
    (∑ t : Fin T,
      ‖(WithLp.toLp 2 ((storagePenaltyMatrix G N).mulVec (z.zOp t) - zRef t) :
        EuclideanSpace ℝ (Fin N))‖ ^ 2) =
      ∑ t : Fin T,
        ‖(WithLp.toLp 2 (z.s t.castSucc - zRef t) : EuclideanSpace ℝ (Fin N))‖ ^ 2 :=
  Finset.sum_congr rfl fun t _ ↦ by rw [FullDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec]

end FullFeasibilityAndObjectives
end FullScaleGEP

end Papers.arxiv_2510_09357
