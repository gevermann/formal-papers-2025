module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2025_33.Prelims

/-!
# Tree Pointer Jumping Lower Bound (Theorem 5)

Formalizes **Theorem 5** of `lipics-ccc-2025-33` (§1.1.2): every `(k - 1)`-round reverse-order
communication protocol (deterministic or public-coin randomized) computing `TPJ_{k,t}` with
accuracy at least `2 / 3` under `Unif(TPJInput k t)` has maximum per-round communication cost
`R_max(Π) ≥ (1 / 900) * t / k` (i.e., `Ω(t / k)`).

## Main definitions
- `unifTPJ`: the uniform distribution over `TPJInput k t`.
- `tpjAcc`: deterministic accuracy `Pr_{φ ~ Unif}[P.run φ = tpjEval hk φ]`.
- `randTpjAcc`: public-coin randomized accuracy under `Unif(TPJInput k t)`.

## Main results
- `tpjAcc_le_bound`: `tpjAcc hk P ≤ 3 / 5 + 60 * k * P.rmax / t`.
- `theorem_5_tpj_lower_bound`: deterministic `Ω(t / k)` lower bound (`(1 / 900) * t / k ≤ P.rmax`).
- `theorem_5_tpj_lower_bound_randomized`: public-coin randomized `Ω(t / k)` lower bound.
- `tpj_nondegenerate_witness`: unconditional witness inhabiting `ReverseRoundTree` and Theorem 5.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators ENNReal

/-! ### 1. Local Characterization Helpers, Instances, and Accuracy Definitions -/

private lemma tpjLevelType_lt {k t : ℕ} {i : Fin k} (h : i.1 + 1 < k) :
    TPJLevelType k t i = ((Fin i.1 → Fin t) → Fin t) := by
  change (if i.1 + 1 < k then _ else _) = _
  rw [ite_eq_left_iff]; exact fun hn => absurd h hn

private lemma tpjLevelType_ge {k t : ℕ} {i : Fin k} (h : ¬ i.1 + 1 < k) :
    TPJLevelType k t i = ((Fin i.1 → Fin t) → Bool) := by
  change (if i.1 + 1 < k then _ else _) = _
  rw [ite_eq_right_iff]; exact fun hp => absurd hp h

private lemma rrt_run_output {k : ℕ} {X : Fin k → Type*} {Z : Type*} (hk : 0 < k)
    (out : X ⟨0, hk⟩ → Z) (x : ∀ i, X i) :
    (ReverseRoundTree.output hk out).run x = out (x ⟨0, hk⟩) := rfl

private lemma rrt_run_nextRound {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r : ℕ} (hk : 0 < k)
    (cont : ReverseRoundTree k X Z r (k - 1)) (x : ∀ i, X i) :
    (ReverseRoundTree.nextRound hk cont).run x = cont.run x := rfl

private lemma rrt_run_nextPlayer {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r p : ℕ}
    (cont : ReverseRoundTree k X Z (r + 1) p) (x : ∀ i, X i) :
    (ReverseRoundTree.nextPlayer cont).run x = cont.run x := rfl

private lemma rrt_run_send {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r p : ℕ} (hp : p < k)
    (bit : X ⟨p, hp⟩ → Bool) (b0 b1 : ReverseRoundTree k X Z (r + 1) p) (x : ∀ i, X i) :
    (ReverseRoundTree.send hp bit b0 b1).run x =
      if bit (x ⟨p, hp⟩) then b1.run x else b0.run x := rfl

private lemma rrt_costPair_nextRound {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r : ℕ} (hk : 0 < k)
    (cont : ReverseRoundTree k X Z r (k - 1)) :
    (ReverseRoundTree.nextRound hk cont).costPair = (0, cont.costPair.2) := rfl

private lemma rrt_costPair_send {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r p : ℕ} (hp : p < k)
    (bit : X ⟨p, hp⟩ → Bool) (b0 b1 : ReverseRoundTree k X Z (r + 1) p) :
    (ReverseRoundTree.send hp bit b0 b1).costPair =
      let r0 := b0.costPair; let r1 := b1.costPair
      let cur := max r0.1 r1.1 + 1; (cur, max cur (max r0.2 r1.2)) := rfl

private lemma rrt_rmax_eq {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r p : ℕ}
    (P : ReverseRoundTree k X Z r p) : P.rmax = P.costPair.2 := rfl

instance instFintypeTPJLevelType (k t : ℕ) (i : Fin k) : Fintype (TPJLevelType k t i) := by
  by_cases h : i.1 + 1 < k
  · have ht : TPJLevelType k t i = ((Fin i.1 → Fin t) → Fin t) := by
      change (if i.1 + 1 < k then _ else _) = _; rw [ite_eq_left_iff]; exact fun hn => absurd h hn
    rw [ht]; exact inferInstance
  · have hg : TPJLevelType k t i = ((Fin i.1 → Fin t) → Bool) := by
      change (if i.1 + 1 < k then _ else _) = _; rw [ite_eq_right_iff]; exact fun hp => absurd hp h
    rw [hg]; exact inferInstance

instance instDecidableEqTPJLevelType (k t : ℕ) (i : Fin k) : DecidableEq (TPJLevelType k t i) := by
  by_cases h : i.1 + 1 < k
  · have ht : TPJLevelType k t i = ((Fin i.1 → Fin t) → Fin t) := by
      change (if i.1 + 1 < k then _ else _) = _; rw [ite_eq_left_iff]; exact fun hn => absurd h hn
    rw [ht]; exact inferInstance
  · have hg : TPJLevelType k t i = ((Fin i.1 → Fin t) → Bool) := by
      change (if i.1 + 1 < k then _ else _) = _; rw [ite_eq_right_iff]; exact fun hp => absurd hp h
    rw [hg]; exact inferInstance

instance instNonemptyTPJLevelType (k t : ℕ) [NeZero t] (i : Fin k) :
    Nonempty (TPJLevelType k t i) := by
  by_cases h : i.1 + 1 < k
  · have ht : TPJLevelType k t i = ((Fin i.1 → Fin t) → Fin t) := by
      change (if i.1 + 1 < k then _ else _) = _; rw [ite_eq_left_iff]; exact fun hn => absurd h hn
    rw [ht]; exact ⟨fun _ => ⟨0, NeZero.pos t⟩⟩
  · have hg : TPJLevelType k t i = ((Fin i.1 → Fin t) → Bool) := by
      change (if i.1 + 1 < k then _ else _) = _; rw [ite_eq_right_iff]; exact fun hp => absurd hp h
    rw [hg]; exact ⟨fun _ => false⟩

/-- Uniform distribution `Unif(TPJInput k t)` over all valid `TPJ_{k,t}` inputs (§1.1.2). -/
noncomputable def unifTPJ (k t : ℕ) [NeZero t] : PMF (TPJInput k t) :=
  Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty

lemma unifTPJ_apply (k t : ℕ) [NeZero t] (φ : TPJInput k t) :
    unifTPJ k t φ = (Fintype.card (TPJInput k t) : ℝ≥0∞)⁻¹ := by simp [unifTPJ]

/-- Accuracy `Pr_{φ ~ Unif(TPJInput k t)}[P.run φ = tpjEval hk φ]` of a deterministic
`(k - 1)`-round reverse-order protocol `P` (§1.1.2, Theorem 5). -/
noncomputable def tpjAcc {k t : ℕ} [NeZero t] (hk : 0 < k)
    (P : ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1)) : ℝ :=
  ((unifTPJ k t).toOuterMeasure {φ | P.run φ = tpjEval hk φ}).toReal

lemma tpjAcc_eq {k t : ℕ} [NeZero t] (hk : 0 < k)
    (P : ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1)) :
    tpjAcc hk P = ((unifTPJ k t).toOuterMeasure {φ | P.run φ = tpjEval hk φ}).toReal := by
  unfold tpjAcc; rfl

/-- Public-coin randomized accuracy `Pr_{φ ~ Unif, P ~ μ}[P.run φ = tpjEval hk φ]` (§1.1.2). -/
noncomputable def randTpjAcc {k t : ℕ} [NeZero t] (hk : 0 < k)
    (μ : PMF (ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1))) : ℝ :=
  (((unifTPJ k t).bind fun φ => μ.map fun P => (φ, P.run φ)).toOuterMeasure
    {p | p.2 = tpjEval hk p.1}).toReal

lemma randTpjAcc_eq {k t : ℕ} [NeZero t] (hk : 0 < k)
    (μ : PMF (ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1))) :
    randTpjAcc hk μ =
      (((unifTPJ k t).bind fun φ => μ.map fun P => (φ, P.run φ)).toOuterMeasure
        {p | p.2 = tpjEval hk p.1}).toReal := by
  unfold randTpjAcc; rfl

/-! ### 2. Analytic Constants and Density-Restoring Potential Helpers -/

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans
    (by rw [Real.log_exp])

private lemma inv_log_two_le_two : (Real.log 2)⁻¹ ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at h
  rw [inv_le_comm₀ (Real.log_pos one_lt_two) (by norm_num)]; linarith

private lemma two_rpow_neg_three_fourths_le : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
  have h1 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (3 / 5 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(3 / 4 : ℝ) * (4 : ℕ) = -3 by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - 3 / 5),
    sq_nonneg (((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 - (3 / 5) ^ 2)]

private lemma rpow_neg_internal_gamma_le {t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) ^ (-(1 - 1 / (10 * Real.log t))) ≤ 2 / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := by positivity
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  rw [show -(1 - 1 / (10 * Real.log t)) = -1 + 1 / (10 * Real.log t) by ring,
    Real.rpow_add ht_pos, Real.rpow_neg_one, Real.rpow_def_of_pos ht_pos,
    show Real.log t * (1 / (10 * Real.log t)) = 1 / 10 by field_simp]
  have hexp : Real.exp (1 / 10 : ℝ) ≤ 2 := by
    have hinv : Real.exp (1 / 10 : ℝ) ≤ (1 - 1 / 10 : ℝ)⁻¹ := by
      conv_lhs => rw [← neg_neg (1 / 10 : ℝ), Real.exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))])
    linarith [hinv, show (1 - 1 / 10 : ℝ)⁻¹ ≤ 2 by norm_num]
  calc (t : ℝ)⁻¹ * Real.exp (1 / 10) ≤ (t : ℝ)⁻¹ * 2 :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 / (t : ℝ) := by ring

private noncomputable def levelPot {M n : ℕ} (X : Finset (Fin M → Fin n)) (hX : X.Nonempty)
    (J : Finset (Fin M)) : ℝ :=
  minEntropyDeficiency n J (flatProjPMF X hX J) + (1 / 10 : ℝ) * ((M : ℝ) - #J)

private lemma levelPot_congr {M n : ℕ} {X₁ X₂ : Finset (Fin M → Fin n)}
    (h₁ : X₁.Nonempty) (h₂ : X₂.Nonempty) {J₁ J₂ : Finset (Fin M)} (hX : X₁ = X₂) (hJ : J₁ = J₂) :
    levelPot X₁ h₁ J₁ = levelPot X₂ h₂ J₂ := by subst hX; subst hJ; rfl

private lemma isGammaDense_congr {M n : ℕ} {γ : ℝ} {X₁ X₂ : Finset (Fin M → Fin n)}
    (h₁ : X₁.Nonempty) (h₂ : X₂.Nonempty) {J₁ J₂ : Finset (Fin M)} (hX : X₁ = X₂) (hJ : J₁ = J₂) :
    IsGammaDense n γ J₁ (flatProjPMF X₁ h₁ J₁) → IsGammaDense n γ J₂ (flatProjPMF X₂ h₂ J₂) := by
  subst hX; subst hJ; exact id

private lemma levelPot_nonneg {M n : ℕ} (X : Finset (Fin M → Fin n)) (hX : X.Nonempty)
    (J : Finset (Fin M)) : 0 ≤ levelPot X hX J := by
  refine add_nonneg (minEntropyDeficiency_nonneg (Fintype.card_fin n) J _) ?_
  have hle : (#J : ℝ) ≤ M := by simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ J)
  linarith

private lemma greedy_partition_potential_avg {M n : ℕ} [NeZero n] {γ : ℝ}
    (hgap : (1 / 10 : ℝ) ≤ (1 - γ) * Real.logb 2 n) (J : Finset (Fin M))
    (Xb : Finset (Fin M →
      Fin n)) (hXb : Xb.Nonempty) (hfix : ∀ x ∈ Xb, ∀ y ∈ Xb, ∀ j ∉ J, x j = y j) :
    let L := greedyDensityPartition γ J Xb
    let hp := isDensityRestoringPartition_greedyDensityPartition γ J Xb hfix
    (∑ idx : Fin L.length, ((#(L[idx].part) : ℝ) / #Xb) *
      levelPot L[idx].part (hp.part_nonempty idx) (J \ L[idx].coords)) ≤
      levelPot Xb hXb J + (Real.log 2)⁻¹ := by
  intro L hp
  have hXb_pos : (0 : ℝ) < #Xb := Nat.cast_pos.mpr (Finset.card_pos.mpr hXb)
  have hsc : (∑ idx : Fin L.length, (#(L[idx].part) : ℝ)) = #Xb := by
    exact_mod_cast sum_card_part_eq hp
  let p : Fin L.length → ℝ := fun idx => (#(L[idx].part) : ℝ) / #Xb
  have hp_nn : ∀ idx, 0 ≤ p idx := fun idx => by dsimp only [p]; positivity
  have hp_sum : ∑ idx : Fin L.length, p idx = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, hsc, div_self hXb_pos.ne']
  have hpiece : ∀ idx : Fin L.length,
      levelPot L[idx].part (hp.part_nonempty idx) (J \ L[idx].coords) ≤
        levelPot Xb hXb J + Real.logb 2 (1 / ∑ j : Fin L.length with idx ≤ j, p j) := by
    intro idx
    have hdef := hp.deficiency_le hXb idx; have hsub := hp.coords_subset idx
    have hcs : (#(J \ L[idx].coords) : ℝ) = (#J : ℝ) - #(L[idx].coords) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hgm := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg #(L[idx].coords))
    have ht_eq : ((#Xb : ℝ) / ∑ j : Fin L.length with idx ≤ j, (#(L[j].part) : ℝ)) =
        1 / ∑ j : Fin L.length with idx ≤ j, p j := by
      dsimp only [p]; rw [← Finset.sum_div, one_div_div]
    have ht_c : (∑ j : Fin L.length with idx ≤ j, (#(L[j].part) : ℝ)) =
        ((∑ j : Fin L.length with idx ≤ j, #(L[j].part) : ℕ) : ℝ) := by push_cast; rfl
    rw [← ht_c, ht_eq] at hdef; dsimp only [levelPot]; rw [hcs]; linarith
  calc ∑ idx : Fin L.length, p idx * levelPot L[idx].part (hp.part_nonempty idx) (J \ L[idx].coords)
      ≤ ∑ idx : Fin L.length, p idx *
          (levelPot Xb hXb J + Real.logb 2 (1 / ∑ j : Fin L.length with idx ≤ j, p j)) :=
        Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (hpiece idx) (hp_nn idx)
    _ = (∑ idx : Fin L.length, p idx) * levelPot Xb hXb J +
        ∑ idx : Fin L.length, p idx * Real.logb 2 (1 / ∑ j : Fin L.length with idx ≤ j, p j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ levelPot Xb hXb J + (Real.log 2)⁻¹ := by
        rw [hp_sum, one_mul]; linarith [sum_mul_logb_inv_tail_le p hp_nn hp_sum]

private lemma binary_split_levelPot_avg {M n : ℕ} (J : Finset (Fin M))
    (X X0 X1 : Finset (Fin M → Fin n)) (hX : X.Nonempty) (hX0 : X0.Nonempty) (hX1 : X1.Nonempty)
    (hcard : #X0 + #X1 = #X) (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ j ∉ J, x j = y j)
    (hsub0 : X0 ⊆ X) (hsub1 : X1 ⊆ X) :
    ((#X0 : ℝ) / #X) * levelPot X0 hX0 J + ((#X1 : ℝ) / #X) * levelPot X1 hX1 J ≤
      levelPot X hX J + 1 := by
  dsimp only [levelPot]
  rw [minEntropyDeficiency_flatProjPMF_of_fixed_compl n hX0
        (fun x hx y hy => hfix x (hsub0 hx) y (hsub0 hy)),
    minEntropyDeficiency_flatProjPMF_of_fixed_compl n hX1
        (fun x hx y hy => hfix x (hsub1 hx) y (hsub1 hy)),
    minEntropyDeficiency_flatProjPMF_of_fixed_compl n hX hfix]
  have h0p : (0 : ℝ) < #X0 := Nat.cast_pos.mpr (Finset.card_pos.mpr hX0)
  have h1p : (0 : ℝ) < #X1 := Nat.cast_pos.mpr (Finset.card_pos.mpr hX1)
  have hXp : (0 : ℝ) < #X := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hsum : (#X0 : ℝ) + (#X1 : ℝ) = #X := by exact_mod_cast hcard
  have hbin := binary_partition_logb_le_one h0p.le h1p.le (by linarith)
  rw [hsum, Real.logb_div hXp.ne' h0p.ne', Real.logb_div hXp.ne' h1p.ne'] at hbin
  have hpq : (#X0 : ℝ) / #X + (#X1 : ℝ) / #X = 1 := by rw [← add_div, hsum, div_self hXp.ne']
  have hc1 : ((#X0 : ℝ) / #X + (#X1 : ℝ) / #X) *
      ((#J : ℝ) * Real.logb 2 n + (1 / 10 : ℝ) * ((M : ℝ) - #J)) =
      (#J : ℝ) * Real.logb 2 n + (1 / 10 : ℝ) * ((M : ℝ) - #J) := by rw [hpq, one_mul]
  have hc2 : ((#X0 : ℝ) / #X + (#X1 : ℝ) / #X) * Real.logb 2 #X = Real.logb 2 #X := by
    rw [hpq, one_mul]
  linarith

/-! ### 3. Coordinate Encoding of `TPJ_{k,t}` and `ReverseRoundTree` Transport -/

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x.1 = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> decide

private def tpjDomCard (t r : ℕ) : ℕ := Fintype.card (Fin r → Fin t)
private noncomputable def tpjDomEquiv (t r : ℕ) : (Fin r → Fin t) ≃ Fin (tpjDomCard t r) :=
  Fintype.equivFin (Fin r → Fin t)
private def tpjValCard (k t : ℕ) (i : Fin k) : ℕ := if i.1 + 1 < k then t else 2

private instance instNeZeroTpjValCard (k t : ℕ) [NeZero t] (i : Fin k) :
    NeZero (tpjValCard k t i) := by
  dsimp only [tpjValCard]; split_ifs
  · exact inferInstance
  · exact ⟨by decide⟩

private abbrev TPJVecLevel (k t : ℕ) (i : Fin k) : Type :=
  Fin (tpjDomCard t i.1) → Fin (tpjValCard k t i)
private abbrev TPJVec (k t : ℕ) : Type := ∀ i : Fin k, TPJVecLevel k t i

private def valToFinT {k t r : ℕ} (hr : r + 1 < k) : Fin (tpjValCard k t ⟨r, by omega⟩) ≃ Fin t :=
  finCongr (by simp [tpjValCard, hr])

private def valToBool {k t : ℕ} (hk : 0 < k) : Fin (tpjValCard k t ⟨k - 1, by omega⟩) ≃ Bool :=
  (finCongr (by dsimp [tpjValCard]; rw [ite_eq_right_iff.mpr (by omega)])).trans boolEquivFin2.symm

private noncomputable def tpjLevelEquiv (k t : ℕ) (i : Fin k) :
    TPJLevelType k t i ≃ TPJVecLevel k t i :=
  if h : i.1 + 1 < k then
    (Equiv.cast (tpjLevelType_lt h)).trans
      ((Equiv.arrowCongr (tpjDomEquiv t i.1) (Equiv.refl (Fin t))).trans
        (Equiv.arrowCongr (Equiv.refl _) (finCongr (by simp [tpjValCard, h])).symm))
  else
    (Equiv.cast (tpjLevelType_ge h)).trans
      ((Equiv.arrowCongr (tpjDomEquiv t i.1) boolEquivFin2).trans
        (Equiv.arrowCongr (Equiv.refl _) (finCongr (by simp [tpjValCard, h])).symm))

private noncomputable def tpjInputEquiv (k t : ℕ) : TPJInput k t ≃ TPJVec k t :=
  Equiv.piCongrRight (tpjLevelEquiv k t)

private noncomputable def tpjStepVec {k t : ℕ} (ψ : TPJVec k t) {r : ℕ} (hr : r + 1 < k)
    (v : Fin r → Fin t) : Fin t := valToFinT hr (ψ ⟨r, by omega⟩ (tpjDomEquiv t r v))

private noncomputable def tpjNodeVec {k t : ℕ} (hk : 0 < k) (ψ : TPJVec k t) :
    ∀ r : ℕ, r < k → (Fin r → Fin t)
  | 0, _ => Fin.elim0
  | r + 1, hr => Fin.snoc (tpjNodeVec hk ψ r (by omega))
    (tpjStepVec ψ hr (tpjNodeVec hk ψ r (by omega)))

private noncomputable def tpjEvalVec {k t : ℕ} (hk : 0 < k) (ψ : TPJVec k t) : Bool :=
  valToBool hk (ψ ⟨k - 1, by omega⟩ (tpjDomEquiv t (k - 1) (tpjNodeVec hk ψ (k - 1) (by omega))))

private lemma tpjStepVec_equiv {k t : ℕ} (φ : TPJInput k t) {r : ℕ} (hr : r + 1 < k)
    (v : Fin r → Fin t) :
    tpjStepVec (tpjInputEquiv k t φ) hr v =
      (cast (by simp [TPJLevelType, hr]) (φ ⟨r, by omega⟩) : (Fin r → Fin t) → Fin t) v := by
  dsimp only [tpjStepVec, tpjInputEquiv]; rw [Equiv.piCongrRight_apply]; unfold tpjLevelEquiv
  dsimp only [Pi.map]; split_ifs; simp [valToFinT, Equiv.cast_apply, finCongr]

private lemma tpjNodeVec_equiv {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) :
    ∀ (r : ℕ) (hr : r < k), tpjNodeVec hk (tpjInputEquiv k t φ) r hr = tpjNode hk φ r hr
  | 0, _ => rfl
  | r + 1, hr => by
      simp only [tpjNodeVec, tpjNode_succ]; rw [tpjNodeVec_equiv hk φ r (by omega),
        tpjStepVec_equiv]

private lemma tpjEvalVec_equiv {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) :
    tpjEvalVec hk (tpjInputEquiv k t φ) = tpjEval hk φ := by
  rw [tpjEval_eq]; dsimp only [tpjEvalVec]; rw [tpjNodeVec_equiv]
  dsimp only [tpjInputEquiv]; rw [Equiv.piCongrRight_apply]; unfold tpjLevelEquiv
  dsimp only [Pi.map]; split_ifs with h
  · exact absurd h (by omega)
  · simp [valToBool, Equiv.cast_apply, finCongr]

private lemma tpjNodeVec_congr {k t : ℕ} (hk : 0 < k) {ψ₁ ψ₂ : TPJVec k t} :
    ∀ (r : ℕ) (hr : r < k), (∀ i : Fin k, i.1 < r → ψ₁ i = ψ₂ i) →
      tpjNodeVec hk ψ₁ r hr = tpjNodeVec hk ψ₂ r hr
  | 0, _, _ => rfl
  | r + 1, hr, h => by
      simp only [tpjNodeVec]
      rw [tpjNodeVec_congr hk r (by omega) (fun i hi => h i (by omega))]
      dsimp only [tpjStepVec]; rw [h ⟨r, by omega⟩ (Nat.lt_succ_self r)]

private def ReverseRoundTree.mapInput {k : ℕ} {X Y : Fin k → Type*} {Z : Type*}
    (f : ∀ i, Y i → X i) : {r p : ℕ} → ReverseRoundTree k X Z r p → ReverseRoundTree k Y Z r p
  | _, _, .output hk out => .output hk (fun y => out (f ⟨0, hk⟩ y))
  | _, _, .nextRound hk cont => .nextRound hk (cont.mapInput f)
  | _, _, .nextPlayer cont => .nextPlayer (cont.mapInput f)
  | _, _, .send hp bit b0 b1 => .send hp (fun y => bit (f ⟨_,
    hp⟩ y)) (b0.mapInput f) (b1.mapInput f)

private lemma ReverseRoundTree.run_mapInput {k : ℕ} {X Y : Fin k → Type*} {Z : Type*}
    (f : ∀ i, Y i → X i) : ∀ {r p : ℕ} (P : ReverseRoundTree k X Z r p) (y : ∀ i, Y i),
      (P.mapInput f).run y = P.run (fun i => f i (y i))
  | _, _, .output _ _, _ => rfl
  | _, _, .nextRound _ cont, y => cont.run_mapInput f y
  | _, _, .nextPlayer cont, y => cont.run_mapInput f y
  | _, _, .send hp bit b0 b1, y => by
      dsimp only [mapInput]; rw [rrt_run_send, rrt_run_send]
      split_ifs <;> [exact b1.run_mapInput f y; exact b0.run_mapInput f y]

private lemma ReverseRoundTree.costPair_mapInput {k : ℕ} {X Y : Fin k → Type*} {Z : Type*}
    (f : ∀ i, Y i → X i) : ∀ {r p : ℕ} (P : ReverseRoundTree k X Z r p),
      (P.mapInput f).costPair = P.costPair
  | _, _, .output _ _ => rfl
  | _, _, .nextRound hk cont => by
      dsimp only [mapInput]; rw [rrt_costPair_nextRound, rrt_costPair_nextRound,
        cont.costPair_mapInput f]
  | _, _, .nextPlayer cont => cont.costPair_mapInput f
  | _, _, .send hp bit b0 b1 => by
      dsimp only [mapInput]; rw [rrt_costPair_send, rrt_costPair_send, b0.costPair_mapInput f,
        b1.costPair_mapInput f]

private lemma ReverseRoundTree.costPair_fst_le_snd {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    ∀ {r p : ℕ} (P : ReverseRoundTree k X Z r p), P.costPair.1 ≤ P.costPair.2
  | _, _, .output _ _ => le_rfl
  | _, _, .nextRound _ _ => Nat.zero_le _
  | _, _, .nextPlayer cont => cont.costPair_fst_le_snd
  | _, _, .send _ _ _ _ => le_max_left _ _

private def totalBudget {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r p : ℕ}
    (P : ReverseRoundTree k X Z r p) : ℕ :=
      if r = 0 then 0 else P.costPair.1 + (r - 1) * P.costPair.2

private lemma totalBudget_send_le {k : ℕ} {X : Fin k → Type*} {Z : Type*} {r p : ℕ}
    (hp : p < k) (bit : X ⟨p, hp⟩ → Bool) (b0 b1 : ReverseRoundTree k X Z (r + 1) p) :
    totalBudget b0 + 1 ≤ totalBudget (ReverseRoundTree.send hp bit b0 b1) ∧
      totalBudget b1 + 1 ≤ totalBudget (ReverseRoundTree.send hp bit b0 b1) := by
  dsimp only [totalBudget]; rw [rrt_costPair_send]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hm0 := Nat.mul_le_mul_left r ((le_max_left b0.costPair.2 b1.costPair.2).trans
    (le_max_right (max b0.costPair.1 b1.costPair.1 + 1) _))
  have hm1 := Nat.mul_le_mul_left r ((le_max_right b0.costPair.2 b1.costPair.2).trans
    (le_max_right (max b0.costPair.1 b1.costPair.1 + 1) _))
  exact ⟨by have := le_max_left b0.costPair.1 b1.costPair.1; omega,
    by have := le_max_right b0.costPair.1 b1.costPair.1; omega⟩

/-! ### 4. Product Rectangles, Structured States, and Master Induction -/

private noncomputable def tpjGamma (k t : ℕ) (i : Fin k) : ℝ :=
  if i.1 + 1 < k then 1 - 1 / (10 * Real.log t) else 3 / 4

private lemma tpjGamma_le_one {k t : ℕ} (ht : 2 ≤ t) (i : Fin k) : tpjGamma k t i ≤ 1 := by
  dsimp only [tpjGamma]; split_ifs
  · have : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    linarith [show (0 : ℝ) < 1 / (10 * Real.log t) by positivity]
  · norm_num

private lemma tpjGamma_gap {k t : ℕ} (ht : 2 ≤ t) (i : Fin k) :
    (1 / 10 : ℝ) ≤ (1 - tpjGamma k t i) * Real.logb 2 (tpjValCard k t i) := by
  dsimp only [tpjGamma, tpjValCard]; split_ifs
  · have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have h1 : (1 - (1 - 1 / (10 * Real.log t))) * Real.logb 2 t = 1 / (10 * Real.log 2) := by
      rw [Real.logb]; field_simp; ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [log_two_le_one]
  · rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]; norm_num

private def revCount (k r p : ℕ) : ℕ :=
  if r = 0 then k - 1 else if k - r ≤ p then k - r - 1 else k - r

private def rectFactors {k t : ℕ} (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) (i : Fin k) : Finset (TPJVecLevel k t i) :=
  if i.1 < s then {base i} else X i

private def rectFinset {k t : ℕ} (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) : Finset (TPJVec k t) :=
  Fintype.piFinset (rectFactors s base X)

private lemma card_rectFinset {k t : ℕ} (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) :
    #(rectFinset s base X) = ∏ i : Fin k, if i.1 < s then 1 else #(X i) := by
  rw [rectFinset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ => by dsimp only [rectFactors]; split_ifs <;> simp

private lemma card_rectFinset_pos {k t : ℕ} (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) (hX : ∀ i, (X i).Nonempty) :
    0 < #(rectFinset s base X) := by
  rw [card_rectFinset]; refine Finset.prod_pos fun i _ => ?_
  split_ifs
  · exact Nat.one_pos
  · exact Finset.card_pos.mpr (hX i)

private noncomputable def rectAcc {k t : ℕ} (hk : 0 < k) {r p : ℕ}
    (Q : ReverseRoundTree k (TPJVecLevel k t) Bool r p) (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) : ℝ :=
  (#((rectFinset s base X).filter fun ψ => Q.run ψ = tpjEvalVec hk ψ) : ℝ) / #(rectFinset s base X)

private lemma rectAcc_le_one {k t : ℕ} (hk : 0 < k) {r p : ℕ}
    (Q : ReverseRoundTree k (TPJVecLevel k t) Bool r p) (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) : rectAcc hk Q s base X ≤ 1 := by
  dsimp only [rectAcc]
  by_cases h0 : #(rectFinset s base X) = 0
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
      (Nat.cast_le.mpr (Finset.card_filter_le _ _))

private lemma rectAcc_congr_run {k t : ℕ} (hk : 0 < k) {r₁ p₁ r₂ p₂ : ℕ}
    (Q₁ : ReverseRoundTree k (TPJVecLevel k t) Bool r₁ p₁)
    (Q₂ : ReverseRoundTree k (TPJVecLevel k t) Bool r₂ p₂)
    (s : ℕ) (base : TPJVec k t) (X : ∀ i : Fin k, Finset (TPJVecLevel k t i))
    (hrun : ∀ ψ ∈ rectFinset s base X, Q₁.run ψ = Q₂.run ψ) :
    rectAcc hk Q₁ s base X = rectAcc hk Q₂ s base X := by
  dsimp only [rectAcc]; congr 2
  exact congrArg Finset.card (Finset.filter_congr fun ψ hψ => by rw [hrun ψ hψ])

private structure TPJState (k t : ℕ) where
  X : ∀ i : Fin k, Finset (TPJVecLevel k t i)
  hX : ∀ i : Fin k, (X i).Nonempty
  J : ∀ i : Fin k, Finset (Fin (tpjDomCard t i.1))
  hfix : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ∀ j ∉ J i, x j = y j
  hdense : ∀ i, IsGammaDense (tpjValCard k t i) (tpjGamma k t i) (J i)
    (flatProjPMF (X i) (hX i) (J i))

private noncomputable def TPJState.pot {k t : ℕ} (st : TPJState k t) (s : ℕ) : ℝ :=
  ∑ i : Fin k with s < i.1, levelPot (st.X i) (st.hX i) (st.J i)

private lemma TPJState.pot_nonneg {k t : ℕ} (st : TPJState k t) (s : ℕ) : 0 ≤ st.pot s :=
  Finset.sum_nonneg fun _ _ => levelPot_nonneg _ _ _

private def TPJState.update {k t : ℕ} (st : TPJState k t) (ip : Fin k)
    (Xp : Finset (TPJVecLevel k t ip)) (hXp : Xp.Nonempty)
    (Jp : Finset (Fin (tpjDomCard t ip.1))) (hfixp : ∀ x ∈ Xp, ∀ y ∈ Xp, ∀ j ∉ Jp, x j = y j)
    (hdensep : IsGammaDense (tpjValCard k t ip) (tpjGamma k t ip) Jp (flatProjPMF Xp hXp Jp)) :
    TPJState k t where
  X := Function.update st.X ip Xp
  hX i := by
    by_cases hi : i = ip
    · subst hi; simpa using hXp
    · simp [hi, st.hX i]
  J := Function.update st.J ip Jp
  hfix i x hx y hy j hj := by
    by_cases hi : i = ip
    · subst hi; simp only [Function.update_self] at hx hy hj; exact hfixp x hx y hy j hj
    · simp only [Function.update_of_ne hi] at hx hy hj; exact st.hfix i x hx y hy j hj
  hdense i := by
    by_cases hi : i = ip
    · subst hi
      exact isGammaDense_congr hXp _ (by rw [Function.update_self])
        (by rw [Function.update_self]) hdensep
    · exact isGammaDense_congr (st.hX i) _ (by rw [Function.update_of_ne hi])
        (by rw [Function.update_of_ne hi]) (st.hdense i)

private lemma TPJState.pot_update {k t : ℕ} (st : TPJState k t) {s : ℕ} (ip : Fin k)
    (hsp : s < ip.1) (Xp : Finset (TPJVecLevel k t ip)) (hXp : Xp.Nonempty)
    (Jp : Finset (Fin (tpjDomCard t ip.1))) (hfixp : ∀ x ∈ Xp, ∀ y ∈ Xp, ∀ j ∉ Jp, x j = y j)
    (hdensep : IsGammaDense (tpjValCard k t ip) (tpjGamma k t ip) Jp (flatProjPMF Xp hXp Jp)) :
    (st.update ip Xp hXp Jp hfixp hdensep).pot s =
      st.pot s - levelPot (st.X ip) (st.hX ip) (st.J ip) + levelPot Xp hXp Jp := by
  let st' := st.update ip Xp hXp Jp hfixp hdensep
  change st'.pot s = st.pot s - levelPot (st.X ip) (st.hX ip) (st.J ip) + levelPot Xp hXp Jp
  have hip : ip ∈ Finset.univ.filter fun i : Fin k => s < i.1 := by simp [hsp]
  have h1 := Finset.add_sum_erase (s := Finset.univ.filter fun i : Fin k => s < i.1)
    (f := fun i => levelPot (st'.X i) (st'.hX i) (st'.J i)) hip
  have h2 := Finset.add_sum_erase (s := Finset.univ.filter fun i : Fin k => s < i.1)
    (f := fun i => levelPot (st.X i) (st.hX i) (st.J i)) hip
  have hrest :
      ∑ i ∈ (Finset.univ.filter fun i : Fin k => s < i.1).erase ip,
          levelPot (st'.X i) (st'.hX i) (st'.J i) =
      ∑ i ∈ (Finset.univ.filter fun i : Fin k => s < i.1).erase ip,
          levelPot (st.X i) (st.hX i) (st.J i) :=
    Finset.sum_congr rfl fun i hi => levelPot_congr (st'.hX i) (st.hX i)
      (by dsimp [st', TPJState.update]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      (by dsimp [st', TPJState.update]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hself : levelPot (st'.X ip) (st'.hX ip) (st'.J ip) = levelPot Xp hXp Jp :=
    levelPot_congr (st'.hX ip) hXp (by dsimp [st', TPJState.update]; rw [Function.update_self])
      (by dsimp [st', TPJState.update]; rw [Function.update_self])
  dsimp only [TPJState.pot]; rw [← h1, ← h2, hrest, hself]; ring

private lemma TPJState.pot_succ {k t : ℕ} (st : TPJState k t) {p : ℕ} (hpk : p + 1 < k) :
    st.pot p = st.pot (p + 1) + levelPot (st.X ⟨p + 1, hpk⟩) (st.hX _) (st.J ⟨p + 1, hpk⟩) := by
  dsimp only [TPJState.pot]; let ip1 : Fin k := ⟨p + 1, hpk⟩
  have hfilt : (Finset.univ.filter fun i : Fin k => p < i.1) =
      insert ip1 (Finset.univ.filter fun i : Fin k => p + 1 < i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      ip1, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp [ip1]), add_comm]

private def GoodNode {k t : ℕ} (hk : 0 < k) (base : TPJVec k t)
    (J : ∀ i : Fin k, Finset (Fin (tpjDomCard t i.1))) (s : ℕ) : Prop :=
  ∀ hs : s < k, tpjDomEquiv t s (tpjNodeVec hk base s hs) ∈ J ⟨s, hs⟩

private lemma rectAcc_partition_coord {k t : ℕ} (hk : 0 < k) {r p : ℕ}
    (Q : ReverseRoundTree k (TPJVecLevel k t) Bool r p) (s : ℕ) (base : TPJVec k t)
    (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) (hX : ∀ i, (X i).Nonempty)
    (ip : Fin k) (hip : s ≤ ip.1) {ι : Type*} (S : Finset ι) (parts : ι →
      Finset (TPJVecLevel k t ip))
    (hdisj : Set.PairwiseDisjoint (↑S : Set ι) parts) (hcov : S.biUnion parts = X ip)
    (hpart_ne : ∀ idx ∈ S, (parts idx).Nonempty) :
    rectAcc hk Q s base X =
      ∑ idx ∈ S, ((#(parts idx) : ℝ) / #(X ip)) *
        rectAcc hk Q s base (Function.update X ip (parts idx)) := by
  have hRect_cov : rectFinset s base X =
      S.biUnion fun idx => rectFinset s base (Function.update X ip (parts idx)) := by
    ext ψ; simp only [rectFinset, Fintype.mem_piFinset, Finset.mem_biUnion]; constructor
    · intro hψ
      have hψp : ψ ip ∈ X ip := by simpa [rectFactors, show ¬ ip.1 < s by omega] using hψ ip
      obtain ⟨idx, hidx, hmem⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hψp)
      refine ⟨idx, hidx, fun i => ?_⟩
      by_cases hi : i = ip
      · subst hi; simp [rectFactors, show ¬ i.1 < s by omega, hmem]
      · simpa [rectFactors, Function.update_of_ne hi] using hψ i
    · rintro ⟨idx, hidx, hψ⟩ i
      by_cases hi : i = ip
      · subst hi
        have hmem : ψ i ∈ parts idx := by simpa [rectFactors, show ¬ i.1 < s by omega] using hψ i
        simpa [rectFactors, show ¬ i.1 < s by omega] using hcov ▸ Finset.mem_biUnion.mpr ⟨idx, hidx,
          hmem⟩
      · simpa [rectFactors, Function.update_of_ne hi] using hψ i
  have hRect_disj : Set.PairwiseDisjoint (↑S : Set ι)
      (fun idx => (rectFinset s base (Function.update X ip (parts idx))).filter
        fun ψ => Q.run ψ = tpjEvalVec hk ψ) := fun a ha b hb hab =>
    Finset.disjoint_left.mpr fun ψ hψa hψb => by
      have ha' := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hψa).1) ip
      have hb' := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hψb).1) ip
      simp only [rectFactors, show ¬ ip.1 < s by omega, ↓reduceIte, Function.update_self] at ha' hb'
      exact Finset.disjoint_left.mp (hdisj ha hb hab) ha' hb'
  have hfc : #((rectFinset s base X).filter fun ψ => Q.run ψ = tpjEvalVec hk ψ) =
      ∑ idx ∈ S, #((rectFinset s base (Function.update X ip (parts idx))).filter
        fun ψ => Q.run ψ = tpjEvalVec hk ψ) := by
    rw [hRect_cov, Finset.filter_biUnion, Finset.card_biUnion hRect_disj]
  have hratio : ∀ idx ∈ S,
      (#(rectFinset s base (Function.update X ip (parts idx))) : ℝ) / #(rectFinset s base X) =
        (#(parts idx) : ℝ) / #(X ip) := by
    intro idx _
    have hmul : #(rectFinset s base (Function.update X ip (parts idx))) * #(X ip) =
        #(parts idx) * #(rectFinset s base X) := by
      rw [card_rectFinset, card_rectFinset]
      have h1 := Finset.mul_prod_erase (s := Finset.univ)
        (f := fun i : Fin k => if i.1 < s then 1 else #(Function.update X ip (parts idx) i))
        (Finset.mem_univ ip)
      have h2 := Finset.mul_prod_erase (s := Finset.univ)
        (f := fun i : Fin k => if i.1 < s then 1 else #(X i)) (Finset.mem_univ ip)
      have hpe : ∏ i ∈ Finset.univ.erase ip,
          (if i.1 < s then 1 else #(Function.update X ip (parts idx) i)) =
          ∏ i ∈ Finset.univ.erase ip, (if i.1 < s then 1 else #(X i)) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [← h1, ← h2, hpe]; simp [show ¬ ip.1 < s by omega]; ring
    have hXp : (0 : ℝ) < #(X ip) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hX ip))
    have hRp : (0 : ℝ) < #(rectFinset s base X) :=
      Nat.cast_pos.mpr (card_rectFinset_pos s base X hX)
    rw [div_eq_div_iff hRp.ne' hXp.ne']; exact_mod_cast hmul
  dsimp only [rectAcc]; rw [hfc, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  have hRp : (0 : ℝ) < #(rectFinset s base (Function.update X ip (parts idx))) := by
    refine Nat.cast_pos.mpr (card_rectFinset_pos s base _ fun i => ?_)
    by_cases hi : i = ip
    · subst hi; simpa using hpart_ne idx hidx
    · simp [hi, hX i]
  rw [← hratio idx hidx]; field_simp [hRp.ne']

private lemma rectAcc_reveal {k t : ℕ} (hk : 0 < k) {r p : ℕ}
    (Q : ReverseRoundTree k (TPJVecLevel k t) Bool r p) {s : ℕ} (hs : s < k)
    (base : TPJVec k t) (X : ∀ i : Fin k, Finset (TPJVecLevel k t i)) (hX : ∀ i, (X i).Nonempty) :
    rectAcc hk Q s base X =
      (∑ x ∈ X ⟨s, hs⟩, rectAcc hk Q (s +
        1) (Function.update base ⟨s, hs⟩ x) X) / #(X ⟨s, hs⟩) := by
  let is : Fin k := ⟨s, hs⟩
  have hpart := rectAcc_partition_coord hk Q s base X hX is le_rfl (X is) (fun x => {x})
    (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab) (by ext x; simp)
    (fun x _ => Finset.singleton_nonempty x)
  rw [hpart, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrect : rectFinset s base (Function.update X is {x}) =
      rectFinset (s + 1) (Function.update base is x) X := by
    ext ψ; simp only [rectFinset, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_; dsimp only [rectFactors]
    by_cases hi : i = is
    · subst hi; simp [is]
    · have hne : i.1 ≠ s := fun h => hi (Fin.ext h)
      simp [show i.1 < s + 1 ↔ i.1 < s by omega, Function.update_of_ne hi]
  simp only [rectAcc, hrect, Finset.card_singleton, Nat.cast_one, div_eq_inv_mul, mul_one, is]

private lemma bad_reveal_fraction_le {k t : ℕ} [NeZero t] (ht : 2 ≤ t) {s : ℕ} (hs : s + 1 < k)
    (v : Fin s → Fin t) (Xs : Finset (TPJVecLevel k t ⟨s, by omega⟩)) (hXs : Xs.Nonempty)
    (Js : Finset (Fin (tpjDomCard t s)))
    (hdense : IsGammaDense (tpjValCard k t ⟨s, by omega⟩) (tpjGamma k t ⟨s, by omega⟩) Js
      (flatProjPMF Xs hXs Js)) (hv : tpjDomEquiv t s v ∈ Js)
    (Jnext : Finset (Fin (tpjDomCard t (s + 1)))) :
    let step := fun x : TPJVecLevel k t ⟨s, by omega⟩ =>
      tpjDomEquiv t (s + 1) (Fin.snoc v (valToFinT hs (x (tpjDomEquiv t s v))))
    (#(Xs.filter fun x => step x ∉ Jnext) : ℝ) / #Xs ≤
      ((tpjDomCard t (s + 1) : ℝ) - #Jnext) * (2 / (t : ℝ)) := by
  intro step
  have hXs_pos : (0 : ℝ) < #Xs := Nat.cast_pos.mpr (Finset.card_pos.mpr hXs)
  let complJ : Finset (Fin (tpjDomCard t (s + 1))) := Finset.univ \ Jnext
  have hsub : (Xs.filter fun x => step x ∉ Jnext) ⊆ complJ.biUnion fun w =>
      Xs.filter fun x => step x = w := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_biUnion, complJ, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hx ⊢
    exact ⟨step x, hx.2, hx.1, rfl⟩
  have hcard_le : (#(Xs.filter fun x => step x ∉ Jnext) : ℝ) ≤
      ∑ w ∈ complJ, (#(Xs.filter fun x => step x = w) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsingle : ∀ w ∈ complJ, (#(Xs.filter fun x => step x = w) : ℝ) / #Xs ≤ 2 / (t : ℝ) := by
    intro w _
    by_cases hne : (Xs.filter fun x => step x = w).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne; let a₀ := x₀ (tpjDomEquiv t s v)
      have hfs : (Xs.filter fun x => step x = w) ⊆ Xs.filter fun x => x (tpjDomEquiv t s v) =
        a₀ := by
        intro x hx; obtain ⟨hxX, hxw⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxX, (valToFinT hs).injective ?_⟩
        have hsnoc := congrFun
          ((tpjDomEquiv t (s + 1)).injective (hxw.trans (Finset.mem_filter.mp hx₀).2.symm))
          (Fin.last s)
        simpa [Fin.snoc_last] using hsnoc
      have h1 := div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hfs)) hXs_pos.le
      have h2 := flatProjPMF_singleton_le_rpow hXs hdense hv a₀
      have h3 : (tpjValCard k t ⟨s, by omega⟩ : ℝ) ^ (-(tpjGamma k t ⟨s, by omega⟩)) ≤
        2 / (t : ℝ) := by
        simp only [tpjValCard, tpjGamma, hs, ↓reduceIte]; exact rpow_neg_internal_gamma_le ht
      exact (h1.trans h2).trans h3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have hcc : (#complJ : ℝ) = (tpjDomCard t (s + 1) : ℝ) - #Jnext := by
    have hc : #complJ = tpjDomCard t (s + 1) - #Jnext := by
      dsimp only [complJ]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hc, Nat.cast_sub (by simpa using Finset.card_le_univ Jnext)]
  calc (#(Xs.filter fun x => step x ∉ Jnext) : ℝ) / #Xs
      ≤ (∑ w ∈ complJ, (#(Xs.filter fun x => step x = w) : ℝ)) / #Xs :=
        div_le_div_of_nonneg_right hcard_le hXs_pos.le
    _ = ∑ w ∈ complJ, (#(Xs.filter fun x => step x = w) : ℝ) / #Xs := Finset.sum_div _ _ _
    _ ≤ ∑ _w ∈ complJ, (2 / (t : ℝ)) := Finset.sum_le_sum hsingle
    _ = ((tpjDomCard t (s + 1) : ℝ) - #Jnext) * (2 / (t : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcc]

private lemma master_output_bound {k t : ℕ} [NeZero t] (hk : 2 ≤ k) (hk0 : 0 < k)
    (out : TPJVecLevel k t ⟨0, hk0⟩ → Bool) (base : TPJVec k t) (st : TPJState k t)
    (hv : GoodNode hk0 base st.J (k - 1)) :
    rectAcc hk0 (ReverseRoundTree.output hk0 out) (k - 1) base st.X ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
  let il : Fin k := ⟨k - 1, by omega⟩; let bOut : Bool := out (base ⟨0, hk0⟩)
  let aOut : Fin (tpjValCard k t il) := (valToBool hk0).symm bOut
  have hbij : #((rectFinset (k - 1) base st.X).filter fun ψ =>
        (ReverseRoundTree.output hk0 out).run ψ = tpjEvalVec hk0 ψ) =
      #((st.X il).filter fun x =>
        x (tpjDomEquiv t (k - 1) (tpjNodeVec hk0 base (k - 1) (by omega))) = aOut) := by
    refine Finset.card_bij (fun ψ _ => ψ il) ?_ ?_ ?_
    · intro ψ hψ; obtain ⟨hψR, hψeq⟩ := Finset.mem_filter.mp hψ
      have hmem := Fintype.mem_piFinset.mp hψR
      have hψlt : ∀ i : Fin k, i.1 < k - 1 → ψ i = base i := fun i hi => by
        simpa [rectFactors, hi] using hmem i
      have hψ0 := hψlt ⟨0, hk0⟩ (show 0 < k - 1 by omega)
      have hnode := tpjNodeVec_congr hk0 (k - 1) (by omega) hψlt
      rw [rrt_run_output, hψ0] at hψeq; dsimp only [tpjEvalVec] at hψeq; rw [hnode] at hψeq
      refine Finset.mem_filter.mpr ⟨by simpa [rectFactors, il] using hmem il,
        (valToBool hk0).injective ?_⟩
      simpa [aOut, bOut, il] using hψeq.symm
    · intro ψ₁ hψ₁ ψ₂ hψ₂ heq; funext i
      by_cases hi : i = il
      · subst hi; exact heq
      · have hlt : i.1 < k - 1 := by have : i.1 ≠ k - 1 := fun h => hi (Fin.ext h); omega
        have h1 : ψ₁ i = base i := by
          simpa [rectFactors, hlt] using Fintype.mem_piFinset.mp (Finset.mem_filter.mp hψ₁).1 i
        have h2 : ψ₂ i = base i := by
          simpa [rectFactors, hlt] using Fintype.mem_piFinset.mp (Finset.mem_filter.mp hψ₂).1 i
        exact h1.trans h2.symm
    · intro x hx; obtain ⟨hxX, hxa⟩ := Finset.mem_filter.mp hx
      refine ⟨Function.update base il x, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
      · rw [rectFinset, Fintype.mem_piFinset]; intro i; dsimp only [rectFactors]
        by_cases hi : i = il
        · subst hi; simp [il, hxX]
        · have hlt : i.1 < k - 1 := by have : i.1 ≠ k - 1 := fun h => hi (Fin.ext h); omega
          simp [hlt, Function.update_of_ne hi]
      · have hlt : ∀ i : Fin k, i.1 < k - 1 → Function.update base il x i = base i := fun i hi =>
          Function.update_of_ne (fun heq : i = il => by
            have := congrArg Fin.val heq; dsimp [il] at this; omega) x base
        have h0 := hlt ⟨0, hk0⟩ (show 0 < k - 1 by omega)
        have hnode := tpjNodeVec_congr hk0 (k - 1) (by omega) hlt
        rw [rrt_run_output, h0]; dsimp only [tpjEvalVec]; rw [hnode]
        change bOut = valToBool hk0 (Function.update base il x il _)
        rw [Function.update_self, hxa]; simp [aOut]
  have hcard : #(rectFinset (k - 1) base st.X) = #(st.X il) := by
    rw [card_rectFinset]
    have h1 := Finset.mul_prod_erase (s := Finset.univ)
      (f := fun i : Fin k => if i.1 < k - 1 then 1 else #(st.X i)) (Finset.mem_univ il)
    have hr : ∏ i ∈ Finset.univ.erase il, (if i.1 < k - 1 then 1 else #(st.X i)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have : i.1 ≠ k - 1 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        simp [show i.1 < k - 1 by omega]
    rw [← h1, hr, mul_one]; simp [il]
  dsimp only [rectAcc]; rw [hbij, hcard]
  have hle := flatProjPMF_singleton_le_rpow (st.hX il) (st.hdense il) (hv (by omega)) aOut
  have hnot : ¬ ((k - 1) + 1 < k) := by omega
  have hrhs : (tpjValCard k t il : ℝ) ^ (-(tpjGamma k t il)) = (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    simp [tpjValCard, tpjGamma, il, hnot]
  rwa [hrhs] at hle

private lemma send_branch_bound {k t : ℕ} [NeZero t] (ht : 2 ≤ t) (hk0 : 0 < k) {r p s : ℕ}
    (hp : p < k) (hsp : s < p) (base : TPJVec k t) (st : TPJState k t)
    (hv : GoodNode hk0 base st.J s) (child : ReverseRoundTree k (TPJVecLevel k t) Bool (r + 1) p)
    (Xb : Finset (TPJVecLevel k t ⟨p, hp⟩)) (hXb : Xb.Nonempty) (hXb_sub : Xb ⊆ st.X ⟨p, hp⟩)
    (hIH : ∀ st' : TPJState k t, GoodNode hk0 base st'.J s →
      rectAcc hk0 child s base st'.X ≤
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st'.pot s + 3 * (totalBudget child : ℝ))) :
    rectAcc hk0 child s base (Function.update st.X ⟨p, hp⟩ Xb) ≤
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) *
        (st.pot s - levelPot (st.X ⟨p, hp⟩) (st.hX _) (st.J ⟨p, hp⟩) +
          levelPot Xb hXb (st.J ⟨p, hp⟩) + (Real.log 2)⁻¹ + 3 * (totalBudget child : ℝ)) := by
  let ip : Fin k := ⟨p, hp⟩
  have hXb_fix : ∀ x ∈ Xb, ∀ y ∈ Xb, ∀ j ∉ st.J ip, x j = y j :=
    fun x hx y hy => st.hfix ip x (hXb_sub hx) y (hXb_sub hy)
  let L := greedyDensityPartition (tpjGamma k t ip) (st.J ip) Xb
  have hp_part :=
    isDensityRestoringPartition_greedyDensityPartition (tpjGamma k t ip) (st.J ip) Xb hXb_fix
  have hX'_ne : ∀ i, (Function.update st.X ip Xb i).Nonempty := fun i => by
    by_cases hi : i = ip
    · subst hi; simpa using hXb
    · simp [hi, st.hX i]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun idx : Fin L.length => L[idx].part) := fun a _ b _ hab => by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hp_part.pairwise_disjoint a.1 b.1 a.2 b.2 hlt
    · exact (List.pairwise_iff_getElem.mp hp_part.pairwise_disjoint b.1 a.1 b.2 a.2 hgt).symm
  have hcov : Finset.univ.biUnion (fun idx : Fin L.length => L[idx].part) =
      Function.update st.X ip Xb ip := by
    rw [Function.update_self]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact (hp_part.mem_iff x).symm
  have hdecomp := rectAcc_partition_coord hk0 child s base (Function.update st.X ip Xb) hX'_ne
    ip (le_of_lt hsp) Finset.univ (fun idx : Fin L.length => L[idx].part) hdisj hcov
    (fun idx _ => hp_part.part_nonempty idx)
  simp only [Function.update_self, Function.update_idem] at hdecomp; rw [hdecomp]
  have hXb_pos : (0 : ℝ) < #Xb := Nat.cast_pos.mpr (Finset.card_pos.mpr hXb)
  have hsum_w : (∑ idx : Fin L.length, (#(L[idx].part) : ℝ) / #Xb) = 1 := by
    rw [← Finset.sum_div]
    have hsc : (∑ idx : Fin L.length, (#(L[idx].part) : ℝ)) = #Xb := by
      exact_mod_cast sum_card_part_eq hp_part
    rw [hsc, div_self hXb_pos.ne']
  let baseTerm := (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) *
    (st.pot s - levelPot (st.X ip) (st.hX ip) (st.J ip) + 3 * (totalBudget child : ℝ))
  have hpiece : ∀ idx : Fin L.length,
      rectAcc hk0 child s base (Function.update st.X ip L[idx].part) ≤
        baseTerm + (20 / (t : ℝ)) *
          levelPot L[idx].part (hp_part.part_nonempty idx) (st.J ip \ L[idx].coords) := by
    intro idx
    have hfixp : ∀ x ∈ L[idx].part, ∀ y ∈ L[idx].part, ∀ j ∉ st.J ip \ L[idx].coords, x j =
      y j := by
      intro x hx y hy j hj
      by_cases hjJ : j ∈ st.J ip
      · have hjC : j ∈ L[idx].coords := by by_contra hc; exact hj (Finset.mem_sdiff.mpr ⟨hjJ, hc⟩)
        rw [hp_part.fixed_on_coords idx x hx j hjC, hp_part.fixed_on_coords idx y hy j hjC]
      · exact hXb_fix x (hp_part.part_subset idx hx) y (hp_part.part_subset idx hy) j hjJ
    let st' := st.update ip L[idx].part (hp_part.part_nonempty idx) (st.J ip \ L[idx].coords)
      hfixp (hp_part.dense_sdiff idx)
    have hv' : GoodNode hk0 base st'.J s := fun hs => by
      have hne : (⟨s, hs⟩ : Fin k) ≠ ip := fun heq => by
        have := congrArg Fin.val heq; dsimp [ip] at this; omega
      simpa [st', TPJState.update, Function.update_of_ne hne] using hv hs
    have ih := hIH st' hv'; rw [st.pot_update ip hsp] at ih
    dsimp only [st', TPJState.update] at ih; dsimp only [baseTerm]; linarith
  have havg := greedy_partition_potential_avg (tpjGamma_gap ht ip) (st.J ip) Xb hXb hXb_fix
  have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 20 / t)
  calc ∑ idx : Fin L.length, ((#(L[idx].part) : ℝ) / #Xb) *
        rectAcc hk0 child s base (Function.update st.X ip L[idx].part)
      ≤ ∑ idx : Fin L.length, ((#(L[idx].part) : ℝ) / #Xb) *
          (baseTerm + (20 / (t : ℝ)) *
            levelPot L[idx].part (hp_part.part_nonempty idx) (st.J ip \ L[idx].coords)) :=
        Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (hpiece idx) (by positivity)
    _ = (∑ idx : Fin L.length, (#(L[idx].part) : ℝ) / #Xb) * baseTerm +
        (20 / (t : ℝ)) * ∑ idx : Fin L.length, ((#(L[idx].part) : ℝ) / #Xb) *
          levelPot L[idx].part (hp_part.part_nonempty idx) (st.J ip \ L[idx].coords) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun idx _ => by ring
    _ ≤ _ := by rw [hsum_w, one_mul]; dsimp only [baseTerm]; linarith

private lemma send_unrevealed_step {k t : ℕ} [NeZero t] (ht : 2 ≤ t) (hk0 : 0 < k) {r p s : ℕ}
    (hp : p < k) (hsp : s < p) (bit : TPJVecLevel k t ⟨p, hp⟩ → Bool)
    (b0 b1 : ReverseRoundTree k (TPJVecLevel k t) Bool (r + 1) p)
    (hbud0 : totalBudget b0 + 1 ≤ totalBudget (ReverseRoundTree.send hp bit b0 b1))
    (hbud1 : totalBudget b1 + 1 ≤ totalBudget (ReverseRoundTree.send hp bit b0 b1))
    (base : TPJVec k t) (st : TPJState k t) (hv : GoodNode hk0 base st.J s)
    (hIH0 : ∀ st' : TPJState k t, GoodNode hk0 base st'.J s →
      rectAcc hk0 b0 s base st'.X ≤
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st'.pot s + 3 * (totalBudget b0 : ℝ)))
    (hIH1 : ∀ st' : TPJState k t, GoodNode hk0 base st'.J s →
      rectAcc hk0 b1 s base st'.X ≤
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st'.pot s + 3 * (totalBudget b1 : ℝ))) :
    rectAcc hk0 (ReverseRoundTree.send hp bit b0 b1) s base st.X ≤
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) +
        (20 / (t : ℝ)) * (st.pot s +
          3 * (totalBudget (ReverseRoundTree.send hp bit b0 b1) : ℝ)) := by
  let ip : Fin k := ⟨p, hp⟩; let Q := ReverseRoundTree.send hp bit b0 b1
  let X0 : Finset (TPJVecLevel k t ip) := (st.X ip).filter fun x => bit x = false
  let X1 : Finset (TPJVecLevel k t ip) := (st.X ip).filter fun x => bit x = true
  have hnot_ip : ¬ ip.1 < s := by dsimp [ip]; omega
  have hrun0 : rectAcc hk0 Q s base (Function.update st.X ip X0) =
      rectAcc hk0 b0 s base (Function.update st.X ip X0) :=
    rectAcc_congr_run hk0 Q b0 s base _ fun ψ hψ => by
      have hmem : ψ ip ∈ X0 := by simpa [rectFactors, hnot_ip] using Fintype.mem_piFinset.mp hψ ip
      have hbit : bit (ψ ⟨p, hp⟩) = false := (Finset.mem_filter.mp hmem).2
      dsimp only [Q]; rw [rrt_run_send]; simp [hbit]
  have hrun1 : rectAcc hk0 Q s base (Function.update st.X ip X1) =
      rectAcc hk0 b1 s base (Function.update st.X ip X1) :=
    rectAcc_congr_run hk0 Q b1 s base _ fun ψ hψ => by
      have hmem : ψ ip ∈ X1 := by simpa [rectFactors, hnot_ip] using Fintype.mem_piFinset.mp hψ ip
      have hbit : bit (ψ ⟨p, hp⟩) = true := (Finset.mem_filter.mp hmem).2
      dsimp only [Q]; rw [rrt_run_send]; simp [hbit]
  have hc_nn : (0 : ℝ) ≤ 20 / t := by positivity
  have hinv_log2 := inv_log_two_le_two
  have hbud0_r : (totalBudget b0 : ℝ) + 1 ≤ (totalBudget Q : ℝ) := by exact_mod_cast hbud0
  have hbud1_r : (totalBudget b1 : ℝ) + 1 ≤ (totalBudget Q : ℝ) := by exact_mod_cast hbud1
  by_cases hX0 : X0.Nonempty
  · by_cases hX1 : X1.Nonempty
    · have hdisj01 : Set.PairwiseDisjoint (↑(Finset.univ : Finset Bool))
          (fun b : Bool => if b then X1 else X0) := fun a _ b _ _ =>
        Finset.disjoint_left.mpr fun x hxa hxb => by cases a <;> cases b <;> simp_all [X0, X1]
      have hcov01 : Finset.univ.biUnion (fun b : Bool => if b then X1 else X0) = st.X ip := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bool.exists_bool,
          ↓reduceIte, Bool.false_eq_true, X0, X1, Finset.mem_filter]
        cases bit x <;> simp
      have hdecomp := rectAcc_partition_coord hk0 Q s base st.X st.hX ip (le_of_lt hsp)
        Finset.univ (fun b : Bool => if b then X1 else X0) hdisj01 hcov01
        (fun b _ => by cases b <;> simpa)
      rw [Fintype.sum_bool] at hdecomp; simp only [↓reduceIte, Bool.false_eq_true] at hdecomp
      have hb0 := hrun0 ▸
        send_branch_bound ht hk0 hp hsp base st hv b0 X0 hX0 (Finset.filter_subset _ _) hIH0
      have hb1 := hrun1 ▸
        send_branch_bound ht hk0 hp hsp base st hv b1 X1 hX1 (Finset.filter_subset _ _) hIH1
      have hcard01 : #X0 + #X1 = #(st.X ip) := by
        have hd : Disjoint X0 X1 := hdisj01 (by simp) (by simp) Bool.false_ne_true
        have hu : X0 ∪ X1 = st.X ip := by
          ext x; simp only [Finset.mem_union, X0, X1, Finset.mem_filter]; cases bit x <;> simp
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hbin := binary_split_levelPot_avg (st.J ip) (st.X ip) X0 X1 (st.hX ip) hX0 hX1
        hcard01 (st.hfix ip) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hXp_pos : (0 : ℝ) < #(st.X ip) := Nat.cast_pos.mpr (Finset.card_pos.mpr (st.hX ip))
      set w0 := (#X0 : ℝ) / #(st.X ip); set w1 := (#X1 : ℝ) / #(st.X ip)
      have hw_sum : w0 + w1 = 1 := by
        dsimp only [w0, w1]; rw [← add_div]
        have hs : (#X0 : ℝ) + (#X1 : ℝ) = #(st.X ip) := by exact_mod_cast hcard01
        rw [hs, div_self hXp_pos.ne']
      have hw0 : 0 ≤ w0 := by positivity
      have hw1 : 0 ≤ w1 := by positivity
      have hcomb0 := mul_le_mul_of_nonneg_left hb0 hw0
      have hcomb1 := mul_le_mul_of_nonneg_left hb1 hw1
      have hbud_avg : w0 * (3 * (totalBudget b0 : ℝ)) + w1 * (3 * (totalBudget b1 : ℝ)) ≤
          3 * (totalBudget Q : ℝ) - 3 := by nlinarith
      have hscaled := mul_le_mul_of_nonneg_left hbin hc_nn
      have hbud_s := mul_le_mul_of_nonneg_left hbud_avg hc_nn
      have hlog_s := mul_le_mul_of_nonneg_left hinv_log2 hc_nn
      let lp := levelPot (st.X ip) (st.hX ip) (st.J ip)
      have hident :
          w0 * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) *
            (st.pot s - lp + levelPot X0 hX0 (st.J ip) + (Real.log 2)⁻¹ +
              3 * (totalBudget b0 : ℝ))) +
          w1 * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) *
            (st.pot s - lp + levelPot X1 hX1 (st.J ip) + (Real.log 2)⁻¹ +
              3 * (totalBudget b1 : ℝ))) =
          (w0 + w1) * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st.pot s - lp +
            (Real.log 2)⁻¹)) +
          (20 / (t : ℝ)) * (w0 * levelPot X0 hX0 (st.J ip) + w1 * levelPot X1 hX1 (st.J ip)) +
          (20 / (t : ℝ)) * (w0 * (3 * (totalBudget b0 : ℝ)) + w1 * (3 * (totalBudget b1 : ℝ))) := by
            ring
      rw [hw_sum, one_mul] at hident; rw [hdecomp]; linarith
    · have hX0_eq : X0 = st.X ip := by
        ext x; simp only [X0, Finset.mem_filter, and_iff_left_iff_imp]; intro hx
        by_contra h; exact hX1 ⟨x, Finset.mem_filter.mpr ⟨hx, by cases hb : bit x <;> simp_all⟩⟩
      have hb0 := hrun0 ▸
        send_branch_bound ht hk0 hp hsp base st hv b0 X0 hX0 (Finset.filter_subset _ _) hIH0
      rw [levelPot_congr hX0 (st.hX ip) hX0_eq rfl] at hb0
      rw [hX0_eq, Function.update_eq_self] at hb0; nlinarith
  · have hX1_eq : X1 = st.X ip := by
      ext x; simp only [X1, Finset.mem_filter, and_iff_left_iff_imp]; intro hx
      by_contra h; exact hX0 ⟨x, Finset.mem_filter.mpr ⟨hx, by cases hb : bit x <;> simp_all⟩⟩
    have hX1 : X1.Nonempty := hX1_eq ▸ st.hX ip
    have hb1 := hrun1 ▸
      send_branch_bound ht hk0 hp hsp base st hv b1 X1 hX1 (Finset.filter_subset _ _) hIH1
    rw [levelPot_congr hX1 (st.hX ip) hX1_eq rfl] at hb1
    rw [hX1_eq, Function.update_eq_self] at hb1; nlinarith

private lemma reveal_step {k t : ℕ} [NeZero t] (ht : 2 ≤ t) (hk0 : 0 < k) {r p : ℕ}
    (hpk : p + 1 < k) (cont : ReverseRoundTree k (TPJVecLevel k t) Bool (r + 1) p)
    (base : TPJVec k t) (st : TPJState k t) (hv : GoodNode hk0 base st.J p)
    (hIH : ∀ base', GoodNode hk0 base' st.J (p + 1) →
      rectAcc hk0 cont (p + 1) base' st.X ≤
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st.pot (p + 1) + 3 * (totalBudget cont : ℝ))) :
    rectAcc hk0 (ReverseRoundTree.nextPlayer cont) p base st.X ≤
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st.pot p + 3 * (totalBudget cont : ℝ)) := by
  classical
  let ip : Fin k := ⟨p, by omega⟩; let ip1 : Fin k := ⟨p + 1, hpk⟩
  let vp := tpjNodeVec hk0 base p (by omega)
  have hacc_rev : rectAcc hk0 (ReverseRoundTree.nextPlayer cont) p base st.X =
      (∑ x ∈ st.X ip, rectAcc hk0 cont (p + 1) (Function.update base ip x) st.X) / #(st.X ip) := by
    rw [rectAcc_congr_run hk0 (ReverseRoundTree.nextPlayer cont) cont p base st.X
      (fun ψ _ => rrt_run_nextPlayer cont ψ)]
    exact rectAcc_reveal hk0 cont (by omega : p < k) base st.X st.hX
  let isBad : TPJVecLevel k t ip → Prop := fun x =>
    tpjDomEquiv t (p + 1) (Fin.snoc vp (valToFinT hpk (x (tpjDomEquiv t p vp)))) ∉ st.J ip1
  let B : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st.pot (p + 1) +
    3 * (totalBudget cont : ℝ))
  have hterm : ∀ x ∈ st.X ip,
      rectAcc hk0 cont (p + 1) (Function.update base ip x) st.X ≤
        (if isBad x then (1 : ℝ) else 0) + B := by
    intro x _; split_ifs with hbad
    · have := rectAcc_le_one hk0 cont (p + 1) (Function.update base ip x) st.X
      have : 0 ≤ B := by have := st.pot_nonneg (p + 1); positivity
      linarith
    · simp only [zero_add]; refine hIH (Function.update base ip x) (fun _ => ?_)
      have hnp : tpjNodeVec hk0 (Function.update base ip x) p (by omega) = vp :=
        tpjNodeVec_congr hk0 p (by omega) fun i _ => Function.update_of_ne
          (fun heq : i = ip => by have := congrArg Fin.val heq; dsimp [ip] at this; omega) x base
      simp only [tpjNodeVec, hnp, tpjStepVec]
      have hupd : Function.update base ip x ⟨p, by omega⟩ = x := Function.update_self ip x base
      rw [hupd]; exact not_not.mp hbad
  have hXp_pos : (0 : ℝ) < #(st.X ip) := Nat.cast_pos.mpr (Finset.card_pos.mpr (st.hX ip))
  have hsum_le :
      (∑ x ∈ st.X ip, rectAcc hk0 cont (p + 1) (Function.update base ip x) st.X) / #(st.X ip) ≤
        (#((st.X ip).filter isBad) : ℝ) / #(st.X ip) + B := by
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ x ∈ st.X ip, ((if isBad x then (1 : ℝ) else 0) + B) =
        (#((st.X ip).filter isBad) : ℝ) + (#(st.X ip) : ℝ) * B := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; simp [Finset.sum_boole]
    rw [h2] at h1
    calc _ ≤ ((#((st.X ip).filter isBad) : ℝ) + (#(st.X ip) : ℝ) * B) / #(st.X ip) :=
            div_le_div_of_nonneg_right h1 hXp_pos.le
      _ = _ := by rw [add_div, mul_div_cancel_left₀ B hXp_pos.ne']
  have hbad_le := bad_reveal_fraction_le ht hpk vp (st.X ip) (st.hX ip) (st.J ip) (st.hdense ip)
    (hv (by omega)) (st.J ip1)
  have hdef_nn : 0 ≤ minEntropyDeficiency (tpjValCard k t ⟨p + 1, hpk⟩) (st.J ⟨p + 1, hpk⟩)
      (flatProjPMF (st.X ⟨p + 1, hpk⟩) (st.hX _) (st.J ⟨p + 1, hpk⟩)) :=
    minEntropyDeficiency_nonneg (Fintype.card_fin _) _ _
  have hc_nn : (0 : ℝ) ≤ 20 / t := by positivity
  have hgap : ((tpjDomCard t (p + 1) : ℝ) - #(st.J ip1)) * (2 / (t : ℝ)) ≤
      (20 / (t : ℝ)) * levelPot (st.X ⟨p + 1, hpk⟩) (st.hX _) (st.J ⟨p + 1, hpk⟩) := by
    dsimp only [levelPot, ip1] at hbad_le ⊢
    change ((tpjDomCard t (p + 1) : ℝ) - #(st.J ⟨p + 1, hpk⟩)) * (2 / (t : ℝ)) ≤
      (20 / (t : ℝ)) * (minEntropyDeficiency (tpjValCard k t ⟨p + 1, hpk⟩) (st.J ⟨p + 1, hpk⟩)
          (flatProjPMF (st.X ⟨p + 1, hpk⟩) (st.hX _) (st.J ⟨p + 1, hpk⟩)) +
        (1 / 10 : ℝ) * ((tpjDomCard t (p + 1) : ℝ) - #(st.J ⟨p + 1, hpk⟩)))
    have h0 : 0 ≤ (20 / (t : ℝ)) * minEntropyDeficiency (tpjValCard k t ⟨p + 1, hpk⟩)
        (st.J ⟨p + 1, hpk⟩) (flatProjPMF (st.X ⟨p + 1, hpk⟩) (st.hX _) (st.J ⟨p + 1, hpk⟩)) :=
      mul_nonneg hc_nn hdef_nn
    have h1 : (20 / (t : ℝ)) * ((1 / 10 : ℝ) * ((tpjDomCard t (p + 1) : ℝ) - #(st.J ⟨p +
      1, hpk⟩))) =
        ((tpjDomCard t (p + 1) : ℝ) - #(st.J ⟨p + 1, hpk⟩)) * (2 / (t : ℝ)) := by ring
    rw [mul_add, h1]; linarith [h0]
  rw [hacc_rev, st.pot_succ hpk]; dsimp only [B] at hsum_le; nlinarith

private lemma master_tpj_bound {k t : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 2 ≤ t) (hk0 : 0 < k) :
    ∀ {r p : ℕ} (Q : ReverseRoundTree k (TPJVecLevel k t) Bool r p), r ≤ k - 1 →
      ∀ (base : TPJVec k t) (st : TPJState k t), GoodNode hk0 base st.J (revCount k r p) →
        rectAcc hk0 Q (revCount k r p) base st.X ≤
          (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (st.pot (revCount k r p) +
            3 * (totalBudget Q : ℝ))
  | _, _, .output _ out, _, base, st, hv => by
      have hbase := master_output_bound hk hk0 out base st hv
      have hpot := st.pot_nonneg (k - 1); have hc_nn : (0 : ℝ) ≤ 20 / t := by positivity
      have hrev : revCount k 0 (k - 1) = k - 1 := rfl
      have hbud : (totalBudget (ReverseRoundTree.output hk0 out) : ℝ) = 0 := by simp [totalBudget]
      rw [hrev, hbud]; nlinarith
  | r + 1, 0, .nextRound _ cont, hr, base, st, hv => by
      have hrev : revCount k (r + 1) 0 = revCount k r (k - 1) := by
        dsimp only [revCount]
        by_cases hr0 : r = 0
        · subst hr0; simp [show ¬ k - 1 ≤ 0 by omega]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hr0,
            show ¬ k - (r + 1) ≤ 0 by omega, show k - r ≤ k - 1 by omega]; omega
      have hbud : totalBudget cont ≤ totalBudget (ReverseRoundTree.nextRound hk0 cont) := by
        dsimp only [totalBudget]; rw [rrt_costPair_nextRound]
        by_cases hr0 : r = 0
        · subst hr0; simp
        · simp only [hr0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, zero_add]
          calc cont.costPair.1 + (r - 1) * cont.costPair.2
              ≤ cont.costPair.2 + (r - 1) * cont.costPair.2 :=
                Nat.add_le_add_right cont.costPair_fst_le_snd _
            _ = r * cont.costPair.2 := by
                rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
      have ih := master_tpj_bound hk ht hk0 cont (by omega) base st (hrev ▸ hv)
      rw [hrev, rectAcc_congr_run hk0 (ReverseRoundTree.nextRound hk0 cont) cont _ base _
        (fun ψ _ => rrt_run_nextRound hk0 cont ψ)]
      have hbr : (totalBudget cont : ℝ) ≤
        (totalBudget (ReverseRoundTree.nextRound hk0 cont) : ℝ) := by
        exact_mod_cast hbud
      have hc_nn : (0 : ℝ) ≤ 20 / t := by positivity
      nlinarith
  | r + 1, p + 1, .nextPlayer cont, hr, base, st, hv => by
      have hbud_eq : totalBudget (ReverseRoundTree.nextPlayer cont) = totalBudget cont := rfl
      by_cases hrev_eq : revCount k (r + 1) (p + 1) = revCount k (r + 1) p
      · have ih := master_tpj_bound hk ht hk0 cont hr base st (hrev_eq ▸ hv)
        rw [hrev_eq, hbud_eq, rectAcc_congr_run hk0 (ReverseRoundTree.nextPlayer cont) cont
          _ base _ (fun ψ _ => rrt_run_nextPlayer cont ψ)]
        exact ih
      · have hp_eq : p + 1 = k - (r + 1) := by
          dsimp only [revCount] at hrev_eq
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hrev_eq
          split_ifs at hrev_eq <;> omega
        have hs_eq : revCount k (r + 1) (p + 1) = p := by
          dsimp only [revCount]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, show k - (r + 1) ≤ p + 1 by omega]; omega
        have hs1_eq : revCount k (r + 1) p = p + 1 := by
          dsimp only [revCount]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, show ¬ k - (r + 1) ≤ p by omega]; omega
        rw [hs_eq, hbud_eq]
        exact reveal_step ht hk0 (by omega : p + 1 < k) cont base st (hs_eq ▸ hv)
          fun base' hv' => by
            have ih := master_tpj_bound hk ht hk0 cont hr base' st (hs1_eq.symm ▸ hv')
            rwa [hs1_eq] at ih
  | r + 1, p, .send hp bit b0 b1, hr, base, st, hv => by
      obtain ⟨hbud0, hbud1⟩ := totalBudget_send_le hp bit b0 b1
      have hp_ne : p ≠ revCount k (r + 1) p := by
        dsimp only [revCount]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs <;> omega
      by_cases hps : p < revCount k (r + 1) p
      · have hrun : ∀ ψ ∈ rectFinset (revCount k (r + 1) p) base st.X,
            (ReverseRoundTree.send hp bit b0 b1).run ψ =
              (if bit (base ⟨p, hp⟩) then b1 else b0).run ψ :=
          fun ψ hψ => by
            have hmem : ψ ⟨p, hp⟩ = base ⟨p, hp⟩ := by
              simpa [rectFactors, hps] using Fintype.mem_piFinset.mp hψ ⟨p, hp⟩
            rw [rrt_run_send, hmem]; split_ifs <;> rfl
        rw [rectAcc_congr_run hk0 _ _ _ base _ hrun]
        have hc_nn : (0 : ℝ) ≤ 20 / t := by positivity
        cases bit (base ⟨p, hp⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := master_tpj_bound hk ht hk0 b0 hr base st hv
          have hbr : (totalBudget b0 : ℝ) ≤
            (totalBudget (ReverseRoundTree.send hp bit b0 b1) : ℝ) := by
            exact_mod_cast Nat.le_of_succ_le hbud0
          nlinarith
        · simp only [↓reduceIte]
          have ih := master_tpj_bound hk ht hk0 b1 hr base st hv
          have hbr : (totalBudget b1 : ℝ) ≤
            (totalBudget (ReverseRoundTree.send hp bit b0 b1) : ℝ) := by
            exact_mod_cast Nat.le_of_succ_le hbud1
          nlinarith
      · exact send_unrevealed_step ht hk0 hp (by omega) bit b0 b1 hbud0 hbud1 base st hv
          (fun st' hv' => master_tpj_bound hk ht hk0 b0 hr base st' hv')
          (fun st' hv' => master_tpj_bound hk ht hk0 b1 hr base st' hv')

/-! ### 5. Theorem 5: Deterministic and Public-Coin Randomized Lower Bounds -/

private lemma lower_of_acc_le {k t R : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) {acc : ℝ}
    (hacc : (2 / 3 : ℝ) ≤ acc) (hbound : acc ≤ (3 / 5 : ℝ) + 60 * (k : ℝ) * (R : ℝ) / (t : ℝ)) :
    (1 / 900 : ℝ) * (t : ℝ) / (k : ℝ) ≤ (R : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have h1 : (1 / 15 : ℝ) ≤ 60 * (k : ℝ) * (R : ℝ) / (t : ℝ) := by linarith
  have h2 : (t : ℝ) ≤ 900 * (k : ℝ) * (R : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 ht_pos.le
    rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul; linarith
  rw [div_le_iff₀ hk_pos]; linarith

/-- Quantitative accuracy upper bound for any `(k - 1)`-round reverse-order protocol `P` on
`TPJ_{k,t}` (`k ≥ 2`, `t ≥ 2`): `tpjAcc hk P ≤ 3 / 5 + 60 * k * P.rmax / t`. -/
theorem tpjAcc_le_bound {k t : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 2 ≤ t)
    (P : ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1)) :
    tpjAcc (by omega : 0 < k) P ≤ (3 / 5 : ℝ) + 60 * (k : ℝ) * (P.rmax : ℝ) / (t : ℝ) := by
  let hk0 : 0 < k := by omega
  let Pvec := P.mapInput (fun i => (tpjLevelEquiv k t i).symm)
  let base : TPJVec k t := fun _ _ => 0
  let st : TPJState k t :=
    { X := fun _ => Finset.univ, hX := fun _ => Finset.univ_nonempty, J := fun _ => Finset.univ
      hfix := fun _ _ _ _ _ j hj => absurd (Finset.mem_univ j) hj
      hdense := fun i => isGammaDense_flatProjPMF_univ (tpjGamma_le_one ht i) Finset.univ }
  have hrev0 : revCount k (k - 1) (k - 1) = 0 := by
    dsimp only [revCount]
    simp only [show k - 1 ≠ 0 by omega, show k - (k - 1) ≤ k - 1 by omega, ↓reduceIte]; omega
  have hacc_eq : tpjAcc hk0 P = rectAcc hk0 Pvec 0 base st.X := by
    rw [tpjAcc_eq]
    have hunif : ((unifTPJ k t).toOuterMeasure {φ | P.run φ = tpjEval hk0 φ}).toReal =
        (#(Finset.univ.filter fun φ : TPJInput k t => P.run φ = tpjEval hk0 φ) : ℝ) /
          Fintype.card (TPJInput k t) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, unifTPJ_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [hunif]; dsimp only [rectAcc]
    have hR : rectFinset 0 base st.X = Finset.univ := by ext ψ; simp [rectFinset, rectFactors, st]
    rw [hR, Finset.card_univ, Fintype.card_congr (tpjInputEquiv k t)]; congr 2
    refine Finset.card_bij (fun φ _ => tpjInputEquiv k t φ) ?_
      (fun _ _ _ _ h => (tpjInputEquiv k t).injective h) ?_
    · intro φ hφ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [P.run_mapInput, tpjEvalVec_equiv]
      have hback : (fun i => (tpjLevelEquiv k t i).symm (tpjInputEquiv k t φ i)) = φ := by
        ext i; exact (tpjLevelEquiv k t i).symm_apply_apply (φ i)
      rw [hback]; exact (Finset.mem_filter.mp hφ).2
    · intro ψ hψ
      refine ⟨(tpjInputEquiv k t).symm ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (tpjInputEquiv k t).apply_symm_apply ψ⟩
      rw [← tpjEvalVec_equiv, (tpjInputEquiv k t).apply_symm_apply ψ,
        ← (Finset.mem_filter.mp hψ).2, P.run_mapInput]; rfl
  have hpot0 : st.pot 0 = 0 := Finset.sum_eq_zero fun i _ => by
    dsimp only [levelPot, st]
    rw [minEntropyDeficiency_flatProjPMF_of_fixed_compl _ Finset.univ_nonempty (by simp)]
    have hcX : #(Finset.univ : Finset (TPJVecLevel k t i)) =
      (tpjValCard k t i) ^ (tpjDomCard t i.1) := by
      simp [TPJVecLevel]
    rw [hcX, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]; ring
  have hbud_le : totalBudget Pvec ≤ k * P.rmax := by
    dsimp only [totalBudget]; rw [rrt_rmax_eq, P.costPair_mapInput,
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    have := P.costPair_fst_le_snd; have : (k - 1 - 1) + 1 = k - 1 := by omega
    have : k - 1 ≤ k := Nat.sub_le k 1; nlinarith
  have hmaster := master_tpj_bound hk ht hk0 Pvec le_rfl base st (fun _ => Finset.mem_univ _)
  rw [hrev0, hpot0, zero_add] at hmaster; rw [hacc_eq]
  have h2pow := two_rpow_neg_three_fourths_le
  have hbud_r : (totalBudget Pvec : ℝ) ≤ (k : ℝ) * (P.rmax : ℝ) := by exact_mod_cast hbud_le
  calc rectAcc hk0 Pvec 0 base st.X
      ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (20 / (t : ℝ)) * (3 * (totalBudget Pvec : ℝ)) := hmaster
    _ ≤ (3 / 5 : ℝ) + (20 / (t : ℝ)) * (3 * ((k : ℝ) * (P.rmax : ℝ))) := by gcongr
    _ = (3 / 5 : ℝ) + 60 * (k : ℝ) * (P.rmax : ℝ) / (t : ℝ) := by ring

/-- **Theorem 5** (`paper.md` §1.1.2, line 109): every deterministic `(k - 1)`-round reverse-order
protocol `P` computing `TPJ_{k,t}` (`k ≥ 2`, `t ≥ 2`) with accuracy at least `2 / 3` under
`Unif(TPJInput k t)` satisfies `R_max(P) ≥ (1 / 900) * t / k`. -/
theorem theorem_5_tpj_lower_bound {k t : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 2 ≤ t)
    (P : ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1))
    (hacc : (2 / 3 : ℝ) ≤ tpjAcc (by omega : 0 < k) P) :
    (1 / 900 : ℝ) * (t : ℝ) / (k : ℝ) ≤ (P.rmax : ℝ) :=
  lower_of_acc_le hk ht hacc (tpjAcc_le_bound hk ht P)

/-- **Theorem 5 (public-coin randomized version)** (`paper.md` §1.1.2, line 109): every
public-coin randomized `(k - 1)`-round reverse-order protocol `μ` with per-round cost at most `R`
on its support and accuracy at least `2 / 3` under `Unif(TPJInput k t)` satisfies
`R ≥ (1 / 900) * t / k`. -/
theorem theorem_5_tpj_lower_bound_randomized {k t R : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 2 ≤ t)
    (μ : PMF (ReverseRoundTree k (TPJLevelType k t) Bool (k - 1) (k - 1)))
    (hR : ∀ P ∈ μ.support, P.rmax ≤ R) (hacc : (2 / 3 : ℝ) ≤ randTpjAcc (by omega : 0 < k) μ) :
    (1 / 900 : ℝ) * (t : ℝ) / (k : ℝ) ≤ (R : ℝ) := by
  let hk0 : 0 < k := by omega
  let B : ℝ := (3 / 5 : ℝ) + 60 * (k : ℝ) * (R : ℝ) / (t : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hrand_le : randTpjAcc hk0 μ ≤ B := by
    rw [randTpjAcc_eq]
    have hmeas_eq :
        ((unifTPJ k t).bind fun φ => μ.map fun P => (φ, P.run φ)).toOuterMeasure
          {p | p.2 = tpjEval hk0 p.1} =
        ∑' P, μ P * (unifTPJ k t).toOuterMeasure {φ | P.run φ = tpjEval hk0 φ} := by
      rw [PMF.toOuterMeasure_bind_apply]
      simp_rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]; refine tsum_congr fun P => ?_; refine tsum_congr fun φ => ?_
      by_cases h : P.run φ = tpjEval hk0 φ
      · simp [Set.indicator_of_mem, h]; ring
      · simp [Set.indicator_of_notMem, h]
    have hmeas_le :
        ∑' P, μ P * (unifTPJ k t).toOuterMeasure {φ | P.run φ = tpjEval hk0 φ} ≤
          ENNReal.ofReal B := by
      calc _ ≤ ∑' P, μ P * ENNReal.ofReal B := by
            refine tsum_le_tsum fun P => ?_
            by_cases hP : μ P = 0
            · simp [hP]
            · gcongr
              have hPR : (P.rmax : ℝ) ≤ R := by
                exact_mod_cast hR P ((PMF.mem_support_iff μ P).mpr hP)
              have hP_le : tpjAcc hk0 P ≤ B := by
                have hb := tpjAcc_le_bound hk ht P
                have : 60 * (k : ℝ) * (P.rmax : ℝ) / (t : ℝ) ≤
                    60 * (k : ℝ) * (R : ℝ) / (t : ℝ) := by gcongr
                dsimp only [B]; linarith
              have hle1 : (unifTPJ k t).toOuterMeasure {φ | P.run φ = tpjEval hk0 φ} ≤ 1 := by
                calc _ ≤ (unifTPJ k t).toOuterMeasure Set.univ :=
                      (unifTPJ k t).toOuterMeasure.mono (Set.subset_univ _)
                  _ = 1 := by
                      rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
                      exact (unifTPJ k t).tsum_coe
              rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
              exact ENNReal.ofReal_le_ofReal hP_le
        _ = (∑' P, μ P) * ENNReal.ofReal B := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal B := by rw [μ.tsum_coe, one_mul]
    rw [hmeas_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans
      (by rw [ENNReal.toReal_ofReal hB_nn])
  exact lower_of_acc_le hk ht hacc hrand_le

/-! ### 6. Unconditional Non-Degenerate Witness -/

/-- Unconditional non-degenerate witness for `TPJ_{2,2}`: there exists a 1-round reverse-order
protocol `P` with `P.rmax = 2` computing `TPJ_{2,2}` with exact accuracy `1 ≥ 2 / 3`. -/
theorem tpj_nondegenerate_witness :
    ∃ P : ReverseRoundTree 2 (TPJLevelType 2 2) Bool 1 1,
      P.rmax = 2 ∧
      (∀ φ : TPJInput 2 2, P.run φ = tpjEval (by decide : 0 < 2) φ) ∧
      (2 / 3 : ℝ) ≤ tpjAcc (by decide : 0 < 2) P := by
  let bit0 : TPJLevelType 2 2 ⟨1, by decide⟩ → Bool := fun f =>
    (cast (tpjLevelType_ge (i := ⟨1, by decide⟩) (by decide)) f) (fun _ => 0)
  let bit1 : TPJLevelType 2 2 ⟨1, by decide⟩ → Bool := fun f =>
    (cast (tpjLevelType_ge (i := ⟨1, by decide⟩) (by decide)) f) (fun _ => 1)
  let mkLeaf (b0 b1 : Bool) : ReverseRoundTree 2 (TPJLevelType 2 2) Bool 1 1 :=
    .nextPlayer (.nextRound (by decide) (.output (by decide) fun root =>
      if (cast (tpjLevelType_lt (i := ⟨0, by decide⟩) (by decide)) root) Fin.elim0 = 0
      then b0 else b1))
  let P : ReverseRoundTree 2 (TPJLevelType 2 2) Bool 1 1 :=
    .send (by decide) bit0
      (.send (by decide) bit1 (mkLeaf false false) (mkLeaf false true))
      (.send (by decide) bit1 (mkLeaf true false) (mkLeaf true true))
  have hrun : ∀ φ : TPJInput 2 2, P.run φ = tpjEval (by decide : 0 < 2) φ := by
    intro φ; rw [tpjEval_eq]
    dsimp only [P, mkLeaf]
    rw [rrt_run_send, rrt_run_send, rrt_run_send, rrt_run_nextPlayer, rrt_run_nextRound,
      rrt_run_output, rrt_run_nextPlayer, rrt_run_nextRound, rrt_run_output,
      rrt_run_nextPlayer, rrt_run_nextRound, rrt_run_output, rrt_run_nextPlayer, rrt_run_nextRound,
      rrt_run_output]
    dsimp only [bit0, bit1]
    have hnode : tpjNode (by decide : 0 < 2) φ 1 (by decide) =
        fun _ => (cast (tpjLevelType_lt (i := ⟨0, by decide⟩) (by decide))
          (φ ⟨0, by decide⟩)) Fin.elim0 := by
      funext i; fin_cases i; rw [tpjNode_succ]; exact Fin.snoc_last (α := fun _ => Fin 2) _ _
    rw [hnode]
    set a :=
      (cast (tpjLevelType_lt (i := ⟨0, by decide⟩) (by decide)) (φ ⟨0, by decide⟩)) Fin.elim0
    set f : (Fin 1 → Fin 2) → Bool :=
      cast (tpjLevelType_ge (i := ⟨1, by decide⟩) (by decide)) (φ ⟨1, by decide⟩)
    have hf_eq : (cast (tpjLevelType_ge (i := ⟨2 - 1, by decide⟩) (by decide))
        (φ ⟨2 - 1, by decide⟩) : (Fin (2 - 1) → Fin 2) → Bool) (fun _ => a) =
        f (fun _ => a) := rfl
    rw [hf_eq]
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with ha0 | ha1
    · rw [ha0]; cases h0 : f (fun _ => 0) <;> cases h1 : f (fun _ => 1) <;> simp_all
    · rw [ha1]; cases h0 : f (fun _ => 0) <;> cases h1 : f (fun _ => 1) <;> simp_all
  have hacc : tpjAcc (by decide : 0 < 2) P = 1 := by
    rw [tpjAcc_eq]
    have hset : {φ : TPJInput 2 2 | P.run φ = tpjEval (by decide : 0 < 2) φ} = Set.univ := by
      ext φ; simp [hrun φ]
    rw [hset, PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, (unifTPJ 2 2).tsum_coe,
      ENNReal.toReal_one]
  refine ⟨P, rfl, hrun, by linarith⟩

end Papers.lipics_ccc_2025_33
