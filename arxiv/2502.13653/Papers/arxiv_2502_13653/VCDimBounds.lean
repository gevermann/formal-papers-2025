module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Fotakis, Andreas Kalavas, Ioannis
   Psarros, "A Query-Driven Approach to Space-Efficient Range Searching", arXiv:2502.13653,
   https://arxiv.org/abs/2502.13653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2502_13653.Defs

import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import CslibFrontier.MachineLearning.PACLearning.Halfspaces
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VC-Dimension Bounds for Boolean Combinations and Euclidean Balls / Annuli

This module establishes the VC-dimension bounds used in Section 3
(`\label{lemma:spanningtreespreserved}`, `main.tex:714-715`) and Section 4
(`\label{lemma:ringsamplesize}`, `main.tex:462-464`):

- **Binary Boolean combinations (`card_le_of_setShatters_binaryOp`)**: combining two VC classes of
  dimensions `≤ d₁, d₂` by any binary Boolean connective `op : Bool → Bool → Bool` yields VC
  dimension at most `8 * (d₁ + d₂)`.
- **Closed and open Euclidean balls (`card_le_of_setShatters_closedBalls`,
  `card_le_of_setShatters_openBalls`)**: VC dimension at most `d + 2` in `ℝ^d`, proved via
  parabolic lifting into `CslibFrontier.MachineLearning.PACLearning.Halfspaces`.
- **Closed Euclidean annuli (`card_le_of_setShatters_closedAnnuli`)**: VC dimension at most
  `16 * (d + 2)` in `ℝ^d`.

## Main results

- `Papers.arxiv_2502_13653.card_le_of_setShatters_binaryOp`
- `Papers.arxiv_2502_13653.card_le_of_setShatters_closedBalls`
- `Papers.arxiv_2502_13653.card_le_of_setShatters_openBalls`
- `Papers.arxiv_2502_13653.card_le_of_setShatters_closedAnnuli`
-/

public section

open Cslib.MachineLearning.PACLearning
open scoped Finset BigOperators

namespace Papers.arxiv_2502_13653

/-- **VC dimension of pointwise binary Boolean combinations**: if every finite set shattered by
`G₁` has size `≤ d₁` and every finite set shattered by `G₂` has size `≤ d₂`, then every finite set
shattered by `{z ↦ op (g₁ z) (g₂ z) | g₁ ∈ G₁, g₂ ∈ G₂}` has size at most `8 * (d₁ + d₂)`. -/
theorem card_le_of_setShatters_binaryOp {α : Type*} {G₁ G₂ : ConceptClass α Bool} {d₁ d₂ : ℕ}
    (hG₁ : ∀ W : Finset α, SetShatters G₁ ↑W → W.card ≤ d₁)
    (hG₂ : ∀ W : Finset α, SetShatters G₂ ↑W → W.card ≤ d₂)
    (op : Bool → Bool → Bool) {W : Finset α}
    (hW : SetShatters {f : α → Bool | ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, ∀ z, f z = op (g₁ z) (g₂ z)} ↑W) :
    W.card ≤ 8 * (d₁ + d₂) := by
  classical
  set H : ConceptClass α Bool :=
    {f : α → Bool | ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, ∀ z, f z = op (g₁ z) (g₂ z)}
  have hgf : ∀ m : ℕ, growthFunction H m ≤ growthFunction G₁ m * growthFunction G₂ m := by
    intro m
    refine growthFunction_le fun x => ?_
    let comb : (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) :=
      fun p i => op (p.1 i) (p.2 i)
    have hsub : restriction H x ⊆ comb '' (restriction G₁ x ×ˢ restriction G₂ x) := by
      intro v hv
      obtain ⟨f, ⟨g₁, hg₁, g₂, hg₂, hf⟩, hfv⟩ := mem_restriction.1 hv
      exact ⟨(fun i => g₁ (x i), fun i => g₂ (x i)),
        ⟨mem_restriction.2 ⟨g₁, hg₁, fun _ => rfl⟩,
         mem_restriction.2 ⟨g₂, hg₂, fun _ => rfl⟩⟩,
        funext fun i => (hf (x i)).symm.trans (hfv i)⟩
    calc (restriction H x).ncard
        ≤ (comb '' (restriction G₁ x ×ˢ restriction G₂ x)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (restriction G₁ x ×ˢ restriction G₂ x).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ = (restriction G₁ x).ncard * (restriction G₂ x).ncard := Set.ncard_prod
      _ ≤ growthFunction G₁ m * growthFunction G₂ m :=
          Nat.mul_le_mul (ncard_restriction_le_growthFunction G₁ x)
            (ncard_restriction_le_growthFunction G₂ x)
  have h2pow : (2 : ℝ) ^ W.card ≤ Real.exp ((W.card : ℝ) / 2) * (4 : ℝ) ^ (d₁ + d₂) := by
    have h1 : (2 : ℝ) ^ W.card = (growthFunction H W.card : ℝ) := by
      exact_mod_cast (growthFunction_eq_two_pow_of_setShatters hW).symm
    have h2 : (growthFunction H W.card : ℝ) ≤
        (growthFunction G₁ W.card : ℝ) * (growthFunction G₂ W.card : ℝ) := by
      exact_mod_cast hgf W.card
    have hg1 := growthFunction_le_exp_mul_pow hG₁ W.card (T := 4) (by norm_num)
    have hg2 := growthFunction_le_exp_mul_pow hG₂ W.card (T := 4) (by norm_num)
    have hexp : Real.exp ((W.card : ℝ) / 4) * Real.exp ((W.card : ℝ) / 4) =
        Real.exp ((W.card : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 : ℝ) ^ W.card
        ≤ (Real.exp ((W.card : ℝ) / 4) * 4 ^ d₁) *
            (Real.exp ((W.card : ℝ) / 4) * 4 ^ d₂) := h1.le.trans (h2.trans (by gcongr))
      _ = (Real.exp ((W.card : ℝ) / 4) * Real.exp ((W.card : ℝ) / 4)) *
            ((4 : ℝ) ^ d₁ * (4 : ℝ) ^ d₂) := by ring
      _ = Real.exp ((W.card : ℝ) / 2) * (4 : ℝ) ^ (d₁ + d₂) := by rw [hexp, pow_add]
  have hlog := Real.log_le_log (by positivity) h2pow
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  have hbound : (W.card : ℝ) ≤ 8 * ((d₁ : ℝ) + d₂) := by
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  exact_mod_cast hbound

/-- Negating every concept preserves shattered sets. -/
private lemma setShatters_not_iff {α : Type*} {G : ConceptClass α Bool} {S : Set α} :
    SetShatters ((fun g z => !(g z)) '' G) S ↔ SetShatters G S := by
  constructor
  · intro h V hV
    obtain ⟨_, ⟨g, hg, rfl⟩, hEq⟩ := h (S \ V) Set.sdiff_subset
    refine ⟨g, hg, Set.ext fun x => ?_⟩
    have hx := Set.ext_iff.1 hEq x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Bool.not_eq_true',
      Set.mem_sdiff] at hx ⊢
    constructor
    · rintro ⟨hgx, hxS⟩
      by_contra hxV
      have := hx.2 ⟨hxS, hxV⟩
      rw [hgx] at this
      exact Bool.noConfusion this.1
    · intro hxV
      have hxS : x ∈ S := hV hxV
      refine ⟨?_, hxS⟩
      by_contra hgx
      have hfalse : g x = false := Bool.eq_false_iff.2 hgx
      exact (hx.1 ⟨hfalse, hxS⟩).2 hxV
  · intro h V hV
    obtain ⟨g, hg, hEq⟩ := h (S \ V) Set.sdiff_subset
    refine ⟨fun z => !(g z), ⟨g, hg, rfl⟩, Set.ext fun x => ?_⟩
    have hx := Set.ext_iff.1 hEq x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Bool.not_eq_true',
      Set.mem_sdiff] at hx ⊢
    constructor
    · rintro ⟨hgx, hxS⟩
      by_contra hxV
      have := hx.2 ⟨hxS, hxV⟩
      rw [hgx] at this
      exact Bool.noConfusion this.1
    · intro hxV
      have hxS : x ∈ S := hV hxV
      refine ⟨?_, hxS⟩
      by_contra hgx
      have htrue : g x = true := Bool.eq_true_of_not_eq_false hgx
      exact (hx.1 ⟨htrue, hxS⟩).2 hxV

/-- The linear family of quadratic-ball functionals on `EuclideanSpace ℝ (Fin d)` parameterized by
`((Fin d → ℝ) × ℝ) × ℝ` of dimension `d + 2`. -/
private noncomputable def ballQuadraticForm (d : ℕ) :
    (((Fin d → ℝ) × ℝ) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) → ℝ where
  toFun v x := (∑ i : Fin d, v.1.1 i * x i) + v.1.2 * ‖x‖ ^ 2 + v.2
  map_add' u v := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]
    ring

/-- The concept class of closed Euclidean balls in `ℝ^d`. -/
noncomputable def closedBallClass (d : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin d)) Bool := by
  classical
  exact {f | ∃ (p : EuclideanSpace ℝ (Fin d)) (r : ℝ), f = fun x => decide (dist x p ≤ r)}

/-- The concept class of open Euclidean balls in `ℝ^d`. -/
noncomputable def openBallClass (d : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin d)) Bool := by
  classical
  exact {f | ∃ (p : EuclideanSpace ℝ (Fin d)) (r : ℝ), f = fun x => decide (dist x p < r)}

/-- The concept class of closed Euclidean annuli `{x | r₁ ≤ ‖x - p‖ ≤ r₂}` in `ℝ^d`. -/
noncomputable def closedAnnulusClass (d : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin d)) Bool := by
  classical
  exact {f | ∃ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
    f = fun x => decide (x ∈ closedRing p r₁ r₂)}

/-- Boolean membership indicator of a closed Euclidean annulus. -/
noncomputable def closedRingInd {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    EuclideanSpace ℝ (Fin d) → Bool := by
  classical
  exact fun x => decide (x ∈ closedRing p r₁ r₂)

/-- `closedRingInd p r₁ r₂ x = true` iff `x ∈ closedRing p r₁ r₂`. -/
lemma closedRingInd_eq_true {d : ℕ} {p x : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} :
    closedRingInd p r₁ r₂ x = true ↔ x ∈ closedRing p r₁ r₂ := by
  classical
  simp [closedRingInd]

/-- Every `closedRingInd p r₁ r₂` belongs to `closedAnnulusClass d`. -/
lemma closedRingInd_mem_closedAnnulusClass {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    closedRingInd p r₁ r₂ ∈ closedAnnulusClass d := by
  classical
  exact ⟨p, r₁, r₂, by funext x; simp [closedRingInd]⟩

/-- Helper identity expressing squared Euclidean distance as a linear combination of coordinates
and `‖x‖ ^ 2`. -/
private lemma dist_sq_eq_linear {d : ℕ} (x p : EuclideanSpace ℝ (Fin d)) :
    dist x p ^ 2 = (∑ i : Fin d, (-2 * p i) * x i) + 1 * ‖x‖ ^ 2 + ‖p‖ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, one_mul]
  have hcross : ∑ i : Fin d, 2 * x i * p i = -(∑ i : Fin d, (-2 * p i) * x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **VC dimension of closed Euclidean balls in `ℝ^d` is at most `d + 2`**, proved via parabolic
lifting into `CslibFrontier.MachineLearning.PACLearning.Halfspaces`. -/
theorem card_le_of_setShatters_closedBalls (d : ℕ) {W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW : SetShatters (closedBallClass d) ↑W) : W.card ≤ d + 2 := by
  classical
  have hsub : closedBallClass d ⊆ (fun g z => !(g z)) '' positivityClass (ballQuadraticForm d) := by
    rintro f ⟨p, r, rfl⟩
    by_cases hr : r < 0
    · refine ⟨fun x => decide (0 < ballQuadraticForm d ((0, 0), 1) x),
        mem_positivityClass.2 ⟨((0, 0), 1), rfl⟩, funext fun x => ?_⟩
      have hneg : ¬ dist x p ≤ r := not_le.2 (hr.trans_le dist_nonneg)
      simp [ballQuadraticForm, hneg]
    · push Not at hr
      refine ⟨fun x => decide (0 < ballQuadraticForm d ((fun i => -2 * p i, 1), ‖p‖ ^ 2 - r ^ 2) x),
        mem_positivityClass.2 ⟨((fun i => -2 * p i, 1), ‖p‖ ^ 2 - r ^ 2), rfl⟩, funext fun x => ?_⟩
      have heval : ballQuadraticForm d ((fun i => -2 * p i, 1), ‖p‖ ^ 2 - r ^ 2) x =
          dist x p ^ 2 - r ^ 2 := by
        simp only [ballQuadraticForm, LinearMap.coe_mk, AddHom.coe_mk]
        linarith [dist_sq_eq_linear x p]
      dsimp only
      rw [heval]
      have hiff : dist x p ≤ r ↔ ¬ (0 < dist x p ^ 2 - r ^ 2) := by
        rw [not_lt, sub_nonpos]
        exact ⟨fun h => sq_le_sq' (by linarith [dist_nonneg (x := x) (y := p)]) h,
          fun h => le_of_sq_le_sq h hr⟩
      by_cases h : dist x p ≤ r
      · simp [h, hiff.1 h]
      · have hpos : 0 < dist x p ^ 2 - r ^ 2 := by
          by_contra hle; exact h (hiff.2 hle)
        simp [h, hpos]
  have hsh : SetShatters (positivityClass (ballQuadraticForm d)) ↑W :=
    setShatters_not_iff.1 (hW.superset hsub)
  have hfin := card_le_finrank_of_setShatters_positivityClass (ballQuadraticForm d) hsh
  have hrk : Module.finrank ℝ (((Fin d → ℝ) × ℝ) × ℝ) = d + 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  omega

/-- **VC dimension of open Euclidean balls in `ℝ^d` is at most `d + 2`**. -/
theorem card_le_of_setShatters_openBalls (d : ℕ) {W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW : SetShatters (openBallClass d) ↑W) : W.card ≤ d + 2 := by
  classical
  have hsub : openBallClass d ⊆ positivityClass (ballQuadraticForm d) := by
    rintro f ⟨p, r, rfl⟩
    rw [mem_positivityClass]
    by_cases hr : r ≤ 0
    · refine ⟨((0, 0), -1), funext fun x => ?_⟩
      have hneg : ¬ dist x p < r := not_lt.2 (hr.trans dist_nonneg)
      simp [ballQuadraticForm, hneg]
    · push Not at hr
      refine ⟨((fun i => 2 * p i, -1), r ^ 2 - ‖p‖ ^ 2), funext fun x => ?_⟩
      have heval : ballQuadraticForm d ((fun i => 2 * p i, -1), r ^ 2 - ‖p‖ ^ 2) x =
          r ^ 2 - dist x p ^ 2 := by
        simp only [ballQuadraticForm, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum : ∑ i : Fin d, (2 * p i) * x i = -(∑ i : Fin d, (-2 * p i) * x i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith [dist_sq_eq_linear x p]
      rw [heval]
      have hiff : dist x p < r ↔ 0 < r ^ 2 - dist x p ^ 2 := by
        rw [sub_pos]
        exact ⟨fun h => sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := p)]) h,
          fun h => by nlinarith [dist_nonneg (x := x) (y := p)]⟩
      by_cases h : dist x p < r
      · simp [h, hiff.1 h]
      · have hle : ¬ 0 < r ^ 2 - dist x p ^ 2 := fun hp => h (hiff.2 hp)
        simp [h, hle]
  have hfin := card_le_finrank_of_setShatters_positivityClass (ballQuadraticForm d)
    (hW.superset hsub)
  have hrk : Module.finrank ℝ (((Fin d → ℝ) × ℝ) × ℝ) = d + 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  omega

/-- **VC dimension of closed Euclidean annuli in `ℝ^d` is at most `16 * (d + 2)`**
(used in Lemma 4.3, `main.tex:463`). -/
theorem card_le_of_setShatters_closedAnnuli (d : ℕ) {W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW : SetShatters (closedAnnulusClass d) ↑W) : W.card ≤ 16 * (d + 2) := by
  classical
  have hsub : closedAnnulusClass d ⊆
      {f | ∃ g₁ ∈ closedBallClass d, ∃ g₂ ∈ openBallClass d,
        ∀ x, f x = (g₁ x && !(g₂ x))} := by
    rintro f ⟨p, r₁, r₂, rfl⟩
    refine ⟨fun x => decide (dist x p ≤ r₂), ⟨p, r₂, rfl⟩,
      fun x => decide (dist x p < r₁), ⟨p, r₁, rfl⟩, fun x => ?_⟩
    by_cases h1 : dist x p ≤ r₂ <;> by_cases h2 : dist x p < r₁
    · simp [mem_closedRing, h1, h2, not_le.2 h2]
    · simp [mem_closedRing, h1, h2, not_lt.1 h2]
    · simp [mem_closedRing, h1, h2]
    · simp [mem_closedRing, h1, h2]
  have h := card_le_of_setShatters_binaryOp
    (fun _ => card_le_of_setShatters_closedBalls d)
    (fun _ => card_le_of_setShatters_openBalls d)
    (fun a b => a && !b) (hW.superset hsub)
  omega

end Papers.arxiv_2502_13653
