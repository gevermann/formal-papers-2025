module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21988.StabilizerTesting
public import Papers.arxiv_2506_21988.TwoColorableVerification
public import Papers.arxiv_2506_21988.RemoteStatePrep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `CPTPMap` Realizations and Non-Vacuity Witnesses for AC Reductions

This module provides:

1. **Unconditional `CPTPMap` realization of Protocol 3 (`RM_RSP`) / Simulator 2 (`sim:sigDS`)**
   for a dishonest server (`rmRSPDishonestServerChannel`,
   `rmRSP_dishonestServer_ac_channel_secure`), giving an `ε = 0` Abstract Cryptography
   (`SecureConstruction`) theorem directly on constructed Kraus-complete CPTP channels without
   taking external `chReal`/`chSim` hypotheses.
2. **Concrete non-degenerate joint non-vacuity witnesses** on `2`-qubit / `Bool`-sized spaces
   (`V = Fin 2`, `G = K₂`, `n = 2`, `In = Bool`, `E = Bool`) for all four AC reduction theorems:
   `stabPS_ac_secure_reduction_nonvacuity`, `hm15PS_ac_secure_reduction_nonvacuity`,
   `rmRSP_ac_secure_honestServer_nonvacuity`, and `rmRSP_ac_secure_dishonestServer_nonvacuity`.

## Main definitions

* `Papers.arxiv_2506_21988.rmRSPDishonestServerChannel`: Kraus-complete `CPTPMap` implementing
  Protocol 3 (`RM_RSP`) and repaired Simulator 2 (`sim:sigDS`) for a dishonest server.

## Main results

* `Papers.arxiv_2506_21988.rmRSPDishonestServerChannel_apply_real`,
  `rmRSPDishonestServerChannel_apply_sim`: exact match with `rmRSPDishonestServerRealMap` and
  `rmRSPDishonestServerSimMap` (`flipBit = false`).
* `Papers.arxiv_2506_21988.rmRSP_dishonestServer_ac_channel_secure`: hypothesis-free `ε = 0`
  AC secure construction on constructed CPTP channels.
* `Papers.arxiv_2506_21988.stabPS_ac_secure_reduction_nonvacuity`,
  `hm15PS_ac_secure_reduction_nonvacuity`, `rmRSP_ac_secure_honestServer_nonvacuity`,
  `rmRSP_ac_secure_dishonestServer_nonvacuity`: non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Unconditional `CPTPMap` realization of dishonest-server `RM_RSP` / Simulator 2 -/

section DishonestServerCPTP

private theorem ketPlus_mul_star_eq_ketPlusProj (θ : ℝ) (a b : Bool) :
    (ketPlus θ).ofLp a * star ((ketPlus θ).ofLp b) = ketPlusProj θ a b := by
  rw [ketPlus_apply, ketPlus_apply, ketPlusProj_apply, star_mul']
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hst : star (if b then Complex.exp (Complex.I * ↑θ) else (1 : ℂ)) =
      if b then Complex.exp (-(Complex.I * ↑θ)) else 1 := by
    cases b
    · simp
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul]
  rw [hst]
  linear_combination
    ((if a then Complex.exp (Complex.I * ↑θ) else (1 : ℂ)) *
      (if b then Complex.exp (-(Complex.I * ↑θ)) else 1)) * hsq

private theorem ketPlusProj_neg_add_pi_add_self (a : ℝ) :
    ketPlusProj (-(a + Real.pi)) + ketPlusProj (-a) = 1 := by
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hnpi : Complex.exp (-(Complex.I * ↑Real.pi)) = -1 := by
    rw [Complex.exp_neg, hpi, inv_neg, inv_one]
  ext u v
  simp only [Matrix.add_apply, ketPlusProj_apply, Matrix.one_apply]
  cases u <;> cases v
  · simp; norm_num
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Complex.ofReal_neg,
      Complex.ofReal_add, mul_neg, neg_neg, mul_add, Complex.exp_add, hpi]
    ring
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, Complex.ofReal_neg,
      Complex.ofReal_add, mul_neg, mul_add, neg_add, Complex.exp_add, hnpi]
    ring
  · simp only [↓reduceIte, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    norm_num

private theorem inv_sqrt_mul_self_real {r : ℝ} (hr : 0 < r) :
    (((Real.sqrt r : ℝ) : ℂ)⁻¹) * (((Real.sqrt r : ℝ) : ℂ)⁻¹) = (r : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]

private noncomputable def rmRSPKraus {n : ℕ} {E : Type*} [DecidableEq E]
    (ℋ : Finset (Fin n)) (t δD : Fin 16)
    (p : Bool × (ℋ → Fin 8) × (ℋ → Bool)) :
    Matrix ((Fin 16 × Bool) × E) ((ℋ → Bool) × E) ℂ :=
  let b := p.1
  let θH := p.2.1
  let rH := p.2.2
  let δOut : Fin 16 := (if b then -t else t) -
    (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - δD
  let c : ℂ := ((Real.sqrt (2 * (8 : ℝ) ^ ℋ.card) : ℝ) : ℂ)⁻¹
  Matrix.of fun ⟨⟨δ, b'⟩, e'⟩ ⟨x, e⟩ =>
    if δ = δOut ∧ b' = b ∧ e' = e then
      c * ∏ j : ℋ, star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
    else 0

/-- Kraus-complete `CPTPMap` implementing the dishonest-server Protocol 3 (`RM_RSP`) channel
(`rmRSPDishonestServerRealMap ℋ t δD`) for arbitrary honest subset `ℋ`, discrete target angle `t`,
dishonest aggregate `δD`, and arbitrary finite environment register `E`. -/
noncomputable def rmRSPDishonestServerChannel {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (t δD : Fin 16) :
    CPTPMap ((ℋ → Bool) × E) ((Fin 16 × Bool) × E) := by
  classical
  let α := Bool × (ℋ → Fin 8) × (ℋ → Bool)
  let eIdx := Fintype.equivFin α
  let r : ℝ := 2 * (8 : ℝ) ^ ℋ.card
  have hr : 0 < r := by positivity
  let c : ℂ := ((Real.sqrt r : ℝ) : ℂ)⁻¹
  refine CPTPMap.ofKraus (fun i => rmRSPKraus (E := E) ℋ t δD (eIdx.symm i)) ?_
  rw [Equiv.sum_comp eIdx.symm
    (fun p => (rmRSPKraus (E := E) ℋ t δD p)ᴴ * rmRSPKraus (E := E) ℋ t δD p)]
  ext ⟨x, e⟩ ⟨y, e'⟩
  rw [Matrix.sum_apply]
  simp only [α, Fintype.sum_prod_type]
  have hterm (b : Bool) (θH : ℋ → Fin 8) (rH : ℋ → Bool) :
      ((rmRSPKraus (E := E) ℋ t δD (b, θH, rH))ᴴ *
          rmRSPKraus (E := E) ℋ t δD (b, θH, rH)) (x, e) (y, e') =
        if e = e' then
          (r : ℂ)⁻¹ * ∏ j : ℋ,
            ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (x j) (y j)
        else 0 := by
    let δOut : Fin 16 := (if b then -t else t) -
      (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - δD
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, rmRSPKraus,
      Matrix.of_apply]
    change (∑ δ : Fin 16, ∑ b' : Bool, ∑ e1 : E,
        star (if δ = δOut ∧ b' = b ∧ e1 = e then
            c * ∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
          else 0) *
        (if δ = δOut ∧ b' = b ∧ e1 = e' then
            c * ∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))
          else 0)) = _
    rw [Finset.sum_eq_single δOut (fun δ _ hδ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hδ]) (by simp)]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun _ _ => by
      simp [hb']) (by simp)]
    rw [Finset.sum_eq_single e (fun e1 _ he1 => by simp [he1]) (by simp)]
    by_cases hee : e = e'
    · subst hee
      simp only [↓reduceIte, and_self, star_mul']
      have hsc : star c = c := by simp [c]
      have hprod :
          star (∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) *
            (∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))) =
          ∏ j : ℋ,
            ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (x j) (y j) := by
        have hst :
            star (∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) =
            ∏ j : ℋ, (ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j) := by
          simp
        rw [hst, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => ketPlus_mul_star_eq_ketPlusProj _ (x j) (y j)
      calc star c *
            star (∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) *
            (c * ∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j)))
          = (c * c) *
              (star (∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) *
                ∏ j : ℋ, star
                  ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))) := by
            rw [hsc]; ring
        _ = (r : ℂ)⁻¹ *
              ∏ j : ℋ,
                ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (x j) (y j) := by
            rw [inv_sqrt_mul_self_real hr, hprod]
    · simp [hee]
  simp_rw [hterm]
  by_cases hee : e = e'
  · subst hee
    simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
    have hsumR (θH : ℋ → Fin 8) :
        (∑ rH : ℋ → Bool,
          (r : ℂ)⁻¹ * ∏ j : ℋ,
            ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (x j) (y j)) =
        (r : ℂ)⁻¹ * if x = y then 1 else 0 := by
      rw [← Finset.mul_sum]
      congr 1
      have hf := (Fintype.prod_sum fun (j : ℋ) (b : Bool) =>
        ketPlusProj (-(halfAngle (θH j) + if b then Real.pi else 0)) (x j) (y j)).symm
      rw [hf]
      have h1 (j : ℋ) :
          (∑ b : Bool,
            ketPlusProj (-(halfAngle (θH j) + if b then Real.pi else 0)) (x j) (y j)) =
          (1 : Matrix Bool Bool ℂ) (x j) (y j) := by
        rw [Fintype.sum_bool]
        have := congrArg (fun M : Matrix Bool Bool ℂ => M (x j) (y j))
          (ketPlusProj_neg_add_pi_add_self (halfAngle (θH j)))
        simpa using this
      simp_rw [h1]
      by_cases hxy : x = y
      · subst hxy
        simp
      · rw [ite_eq_right hxy]
        have hex : ∃ j : ℋ, x j ≠ y j := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp_rw [hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul]
    have hrC : (r : ℂ) = 2 * 8 ^ ℋ.card := by simp [r]
    rw [hrC]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 : ℂ) * 8 ^ ℋ.card ≠ 0 := by positivity
      field_simp [hne]
    · simp [hxy]
  · simp [hee]

/-- The constructed `CPTPMap` `rmRSPDishonestServerChannel` implements
`rmRSPDishonestServerRealMap` identically on every matrix `ρ`. -/
theorem rmRSPDishonestServerChannel_apply_real {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (t δD : Fin 16)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    (rmRSPDishonestServerChannel ℋ t δD).apply ρ = rmRSPDishonestServerRealMap ℋ t δD ρ := by
  classical
  unfold rmRSPDishonestServerChannel
  simp only [CPTPMap.ofKraus_apply]
  let α := Bool × (ℋ → Fin 8) × (ℋ → Bool)
  let eIdx := Fintype.equivFin α
  let r : ℝ := 2 * (8 : ℝ) ^ ℋ.card
  have hr : 0 < r := by positivity
  let c : ℂ := ((Real.sqrt r : ℝ) : ℂ)⁻¹
  rw [Equiv.sum_comp eIdx.symm (fun p => rmRSPKraus ℋ t δD p * ρ * (rmRSPKraus ℋ t δD p)ᴴ),
    rmRSPDishonestServerRealMap_eq_sum]
  ext ⟨⟨δ₁, b₁⟩, e₁⟩ ⟨⟨δ₂, b₂⟩, e₂⟩
  rw [Matrix.sum_apply]
  simp only [α, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun θH _ =>
    Finset.sum_congr rfl fun rH _ => ?_
  let δOut : Fin 16 := (if b then -t else t) -
    (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - δD
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, rmRSPKraus,
    Matrix.of_apply, kroneckerMap_apply, pureState_apply, ket_apply, Prod.mk.injEq,
    partialTraceLeft_apply, Matrix.one_apply, tensorOp_apply]
  change (∑ y : ℋ → Bool, ∑ e3 : E,
      (∑ x : ℋ → Bool, ∑ e4 : E,
        (if δ₁ = δOut ∧ b₁ = b ∧ e₁ = e4 then
            c * ∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
          else 0) * ρ (x, e4) (y, e3)) *
      star (if δ₂ = δOut ∧ b₂ = b ∧ e₂ = e3 then
          c * ∏ j : ℋ,
            star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))
        else 0)) =
    ((2 * 8 ^ ℋ.card : ℂ)⁻¹) *
      (((if δ₁ = δOut ∧ b₁ = b then (1 : ℂ) else 0) *
          star (if δ₂ = δOut ∧ b₂ = b then (1 : ℂ) else 0)) *
        ∑ y : ℋ → Bool, ∑ x : ℋ → Bool, ∑ e3 : E,
          (∏ j : ℋ,
            ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (y j) (x j)) *
            (if e₁ = e3 then 1 else 0) * ρ (x, e3) (y, e₂))
  by_cases h1 : δ₁ = δOut ∧ b₁ = b
  · obtain ⟨hδ1, hb1⟩ := h1
    rw [hδ1, hb1]
    by_cases h2 : δ₂ = δOut ∧ b₂ = b
    · obtain ⟨hδ2, hb2⟩ := h2
      rw [hδ2, hb2]
      simp only [↓reduceIte, and_self, true_and, one_mul]
      have hLHS :
          (∑ y : ℋ → Bool, ∑ e3 : E,
            (∑ x : ℋ → Bool, ∑ e4 : E,
              (if e₁ = e4 then
                c * ∏ j : ℋ,
                  star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
                else 0) * ρ (x, e4) (y, e3)) *
            star (if e₂ = e3 then
              c * ∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))
              else 0)) =
          (r : ℂ)⁻¹ * ∑ y : ℋ → Bool, ∑ x : ℋ → Bool,
            (∏ j : ℋ,
              ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (y j) (x j)) *
              ρ (x, e₁) (y, e₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single e₂ (fun e3 _ he3 => by simp [Ne.symm he3]) (by simp)]
        simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single e₁ (fun e4 _ he4 => by simp [Ne.symm he4]) (by simp)]
        simp only [↓reduceIte, star_mul']
        have hsc : star c = c := by simp [c]
        have hprod :
            (∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) *
            star (∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))) =
            ∏ j : ℋ,
              ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (y j) (x j) := by
          have hst :
              star (∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))) =
              ∏ j : ℋ,
                (ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j) := by
            simp
          rw [hst, mul_comm, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => ketPlus_mul_star_eq_ketPlusProj _ (y j) (x j)
        calc c * (∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) *
              ρ (x, e₁) (y, e₂) *
              (star c * star (∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))))
            = (c * c) *
                ((∏ j : ℋ, star
                  ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))) *
                  star (∏ j : ℋ, star
                    ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j)))) *
                ρ (x, e₁) (y, e₂) := by
              rw [hsc]; ring
          _ = (r : ℂ)⁻¹ *
                (∏ j : ℋ,
                  ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (y j) (x j)) *
                ρ (x, e₁) (y, e₂) := by
              rw [inv_sqrt_mul_self_real hr, hprod]
          _ = _ := by ring
      have hRHS :
          (∑ y : ℋ → Bool, ∑ x : ℋ → Bool, ∑ e3 : E,
            (∏ j : ℋ,
              ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (y j) (x j)) *
              (if e₁ = e3 then 1 else 0) * ρ (x, e3) (y, e₂)) =
          ∑ y : ℋ → Bool, ∑ x : ℋ → Bool,
            (∏ j : ℋ,
              ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) (y j) (x j)) *
              ρ (x, e₁) (y, e₂) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single e₁ (fun e3 _ he3 => by simp [Ne.symm he3]) (by simp)]
        simp
      have hrC : (r : ℂ) = 2 * 8 ^ ℋ.card := by simp [r]
      rw [hLHS, hRHS, hrC, star_one, one_mul]
    · have hL0 :
          (∑ y : ℋ → Bool, ∑ e3 : E,
            (∑ x : ℋ → Bool, ∑ e4 : E,
              (if δOut = δOut ∧ b = b ∧ e₁ = e4 then
                c * ∏ j : ℋ,
                  star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
                else 0) * ρ (x, e4) (y, e3)) *
            star (if δ₂ = δOut ∧ b₂ = b ∧ e₂ = e3 then
              c * ∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))
              else 0)) = 0 := by
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun e3 _ => ?_
        have hfalse : ¬ (δ₂ = δOut ∧ b₂ = b ∧ e₂ = e3) := fun ⟨a, c, _⟩ => h2 ⟨a, c⟩
        simp [hfalse]
      rw [hL0]
      simp [h2]
  · have hL0 :
        (∑ y : ℋ → Bool, ∑ e3 : E,
          (∑ x : ℋ → Bool, ∑ e4 : E,
            (if δ₁ = δOut ∧ b₁ = b ∧ e₁ = e4 then
              c * ∏ j : ℋ,
                star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
              else 0) * ρ (x, e4) (y, e3)) *
          star (if δ₂ = δOut ∧ b₂ = b ∧ e₂ = e3 then
            c * ∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (y j))
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun e3 _ => ?_
      have hzero : (∑ x : ℋ → Bool, ∑ e4 : E,
          (if δ₁ = δOut ∧ b₁ = b ∧ e₁ = e4 then
            c * ∏ j : ℋ,
              star ((ketPlus (-(halfAngle (θH j) + if rH j then Real.pi else 0))).ofLp (x j))
            else 0) * ρ (x, e4) (y, e3)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e4 _ => ?_
        have hfalse : ¬ (δ₁ = δOut ∧ b₁ = b ∧ e₁ = e4) := fun ⟨a, c, _⟩ => h1 ⟨a, c⟩
        simp [hfalse]
      rw [hzero, zero_mul]
    rw [hL0]
    simp [h1]

/-- By `rmRSP_dishonestServer_eq_sim`, `rmRSPDishonestServerChannel` also implements repaired
Simulator 2 (`rmRSPDishonestServerSimMap ℋ hk t δD false`) identically. -/
theorem rmRSPDishonestServerChannel_apply_sim {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {k : Fin n} (ℋ : Finset (Fin n)) (hk : k ∈ ℋ) (t δD : Fin 16)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    (rmRSPDishonestServerChannel ℋ t δD).apply ρ =
      rmRSPDishonestServerSimMap ℋ hk t δD false ρ := by
  rw [rmRSPDishonestServerChannel_apply_real, rmRSP_dishonestServer_eq_sim]

/-- **Unconditional Dishonest-Server AC `ε = 0` Secure Construction** (`main.tex:628-632`):
directly constructs the Kraus-complete `CPTPMap` realizing Protocol 3 (`RM_RSP`) and repaired
Simulator 2 (`sim:sigDS`) and proves `SecureConstruction` with `ε = 0` with zero abstract channel
hypotheses. -/
theorem rmRSP_dishonestServer_ac_channel_secure {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {k : Fin n} (ℋ : Finset (Fin n)) (hk : k ∈ ℋ) (t δD : Fin 16) :
    let ch := rmRSPDishonestServerChannel (E := E) ℋ t δD
    let A := quantumChannelACSystem (Fin n ⊕ Unit) ((ℋ → Bool) × E) ((Fin 16 × Bool) × E)
    let R_real : FilteredResource A := ⟨ch, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨ch, fun S => A.idConv S⟩
    (∀ ρ, ch.apply ρ = rmRSPDishonestServerRealMap ℋ t δD ρ) ∧
    (∀ ρ, ch.apply ρ = rmRSPDishonestServerSimMap ℋ hk t δD false ρ) ∧
    SecureConstruction A R_real S_ideal (Sum.inl '' (ℋ : Set (Fin n))) (Protocol.id A) 0 :=
  ⟨rmRSPDishonestServerChannel_apply_real ℋ t δD,
   rmRSPDishonestServerChannel_apply_sim ℋ hk t δD,
   rmRSP_ac_secure_dishonestServer ℋ hk t δD _ _
     (rmRSPDishonestServerChannel_apply_real ℋ t δD)
     (rmRSPDishonestServerChannel_apply_sim ℋ hk t δD)⟩

end DishonestServerCPTP

/-! ### Non-degenerate joint non-vacuity witnesses for all four AC reduction theorems -/

section NonVacuityWitnesses

private noncomputable def mixUnitaryKraus {α : Type*} [Fintype α]
    (acc : α → Bool) (U : α → Matrix Bool Bool ℂ) (a : α) :
    Matrix (Bool × Bool) Bool ℂ :=
  let c : ℂ := ((Real.sqrt (Fintype.card α : ℝ) : ℝ) : ℂ)⁻¹
  Matrix.of fun ⟨b, e⟩ i => if b = acc a then c * U a e i else 0

/-- Uniform classical-output plus unitary-on-qubit `CPTPMap Bool (Bool × Bool)` sending `ρ` to
`|α|⁻¹ ∑ a : α, |acc a⟩⟨acc a| ⊗ (U a · ρ · (U a)ᴴ)`. -/
private noncomputable def classicalMixUnitaryChannel {α : Type*} [Fintype α] [Nonempty α]
    (acc : α → Bool) (U : α → Matrix Bool Bool ℂ)
    (hU : ∀ a, U a ∈ unitaryGroup Bool ℂ) : CPTPMap Bool (Bool × Bool) := by
  classical
  let eIdx := Fintype.equivFin α
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := ((Real.sqrt (Fintype.card α : ℝ) : ℝ) : ℂ)⁻¹
  refine CPTPMap.ofKraus (fun j => mixUnitaryKraus acc U (eIdx.symm j)) ?_
  rw [Equiv.sum_comp eIdx.symm (fun a => (mixUnitaryKraus acc U a)ᴴ * mixUnitaryKraus acc U a)]
  ext i k
  rw [Matrix.sum_apply]
  have hterm (a : α) :
      ((mixUnitaryKraus acc U a)ᴴ * mixUnitaryKraus acc U a) i k =
        ((Fintype.card α : ℂ)⁻¹) * (1 : Matrix Bool Bool ℂ) i k := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, mixUnitaryKraus,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (acc a) (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb])
      (by simp)]
    simp only [↓reduceIte, star_mul']
    have hsc : star c = c := by simp [c]
    have hunit : (∑ e : Bool, star (U a e i) * U a e k) = (1 : Matrix Bool Bool ℂ) i k := by
      have h := congrArg (fun M : Matrix Bool Bool ℂ => M i k)
        ((Matrix.mem_unitaryGroup_iff').mp (hU a))
      simpa [Matrix.mul_apply, conjTranspose_apply] using h
    calc (∑ e : Bool, star c * star (U a e i) * (c * U a e k))
        = (c * c) * (∑ e : Bool, star (U a e i) * U a e k) := by
          rw [hsc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ = ((Fintype.card α : ℂ)⁻¹) * (1 : Matrix Bool Bool ℂ) i k := by
          rw [inv_sqrt_mul_self_real hcard, hunit]
          simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ hne, one_mul]

private theorem classicalMixUnitaryChannel_apply {α : Type*} [Fintype α] [Nonempty α]
    (acc : α → Bool) (U : α → Matrix Bool Bool ℂ)
    (hU : ∀ a, U a ∈ unitaryGroup Bool ℂ) (ρ : Matrix Bool Bool ℂ) :
    (classicalMixUnitaryChannel acc U hU).apply ρ =
      ((Fintype.card α : ℂ)⁻¹) •
        ∑ a : α, pureState (ket (acc a)) ⊗ₖ (U a * ρ * (U a)ᴴ) := by
  classical
  unfold classicalMixUnitaryChannel
  simp only [CPTPMap.ofKraus_apply]
  let eIdx := Fintype.equivFin α
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := ((Real.sqrt (Fintype.card α : ℝ) : ℝ) : ℂ)⁻¹
  rw [Equiv.sum_comp eIdx.symm (fun a => mixUnitaryKraus acc U a * ρ * (mixUnitaryKraus acc U a)ᴴ)]
  ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, mixUnitaryKraus, Matrix.of_apply,
    kroneckerMap_apply, pureState_apply, ket_apply]
  by_cases h1 : b₁ = acc a
  · subst h1
    by_cases h2 : b₂ = acc a
    · subst h2
      simp only [↓reduceIte, star_one, mul_one, one_mul, star_mul']
      have hsc : star c = c := by simp [c]
      calc (∑ j : Bool, (∑ i : Bool, c * U a e₁ i * ρ i j) * (star c * star (U a e₂ j)))
          = (c * c) * ∑ j : Bool, (∑ i : Bool, U a e₁ i * ρ i j) * star (U a e₂ j) := by
            rw [hsc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ((Fintype.card α : ℂ)⁻¹) *
              ∑ j : Bool, (∑ i : Bool, U a e₁ i * ρ i j) * star (U a e₂ j) := by
            rw [inv_sqrt_mul_self_real hcard]; simp
    · simp [h2]
  · simp [h1]

/-- **Non-vacuity witness for `stabPS_ac_secure_reduction`**: concrete 2-qubit graph `K₂` with
stabilizer generator `X ⊗ Z`, `In = Bool`, `E = Bool`, and a genuine Kraus-complete `CPTPMap`. -/
theorem stabPS_ac_secure_reduction_nonvacuity :
    let G : SimpleGraph (Fin 2) := ⊤
    let σ : Fin 2 → SinglePauli := fun v => if v = 0 then .X else .Z
    let 𝒜 : (Fin 2 → Fin 8) → (Fin 2 → Bool) → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ →ₗ[ℂ]
        (Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :=
      fun _ s' =>
        { toFun := fun ρV =>
            { toFun := fun ρIn =>
                ((4 : ℂ)⁻¹ * ρV.trace) •
                  (pauliXBit (∑ v : Fin 2, s' v) * ρIn * (pauliXBit (∑ v : Fin 2, s' v))ᴴ)
              map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
              map_smul' := fun c X => by
                simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_smul]
                rw [mul_comm] }
          map_add' := fun X Y => by
            ext ρIn i j
            simp [trace_add, add_mul, mul_add]
          map_smul' := fun c X => by
            ext ρIn i j
            simp [trace_smul, smul_eq_mul]; ring }
    (tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp = (graphState G).ofLp) ∧
      ∃ chPS chRMSim : CPTPMap Bool (Bool × Bool),
        (∀ ρ, chPS.apply ρ = stabPSJointState σ (fun δ s' => (𝒜 δ s').flip ρ)) ∧
        (∀ ρ, chRMSim.apply ρ = stabRMSimPrimeJointState σ (fun δ s' => (𝒜 δ s').flip ρ)) ∧
        let A := quantumChannelACSystem Bool Bool (Bool × Bool)
        let R_real : FilteredResource A := ⟨chPS, fun S => A.idConv S⟩
        let S_ideal : FilteredResource A := ⟨chRMSim, fun S => A.idConv S⟩
        SecureConstruction A R_real S_ideal {true} (Protocol.id A) 0 := by
  intro G σ 𝒜
  have hstab :
      tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp = (graphState G).ofLp := by
    have hgen : tensorOp (fun n => singlePauliMat (σ n)) = graphStabilizerGen G 0 := by
      rw [graphStabilizerGen_eq_pauliString, pauliString, ← tensorOp_pauliXBit,
        ← tensorOp_pauliZBit, tensorOp_mul]
      congr 1; funext v; fin_cases v
      · simp [σ, G]
      · simp [σ, G, show (0 : Bool) = false from rfl]
    rw [hgen]
    exact graphStabilizerGen_mulVec_graphState G 0
  refine ⟨hstab, ?_⟩
  let α := (Fin 2 → Fin 8) × (Fin 2 → Bool) × (Fin 2 → Bool) × (Fin 2 → Bool)
  let acc (p : α) : Bool :=
    !(∑ n ∈ stabSupp σ, if σ n = .Z then p.2.2.1 n else p.2.2.2 n ^^ p.2.1 n)
  let U (p : α) : Matrix Bool Bool ℂ := pauliXBit (∑ v : Fin 2, p.2.2.2 v)
  let ch : CPTPMap Bool (Bool × Bool) :=
    classicalMixUnitaryChannel acc U (fun p => pauliXBit_mem_unitaryGroup _)
  have hPS : ∀ ρ, ch.apply ρ = stabPSJointState σ (fun δ s' => (𝒜 δ s').flip ρ) := by
    intro ρ
    rw [classicalMixUnitaryChannel_apply, stabPSJointState_eq_sum]
    have hcard : (Fintype.card α : ℂ) = 32 ^ 2 * 4 := by
      simp only [α, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      norm_num
    rw [hcard, mul_inv]
    simp only [𝒜, LinearMap.flip_apply, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_fin]
    have htr (θ : Fin 2 → Fin 8) (rZ : Fin 2 → Bool) :
        (tensorOp fun n : Fin 2 => stabPSPrepQubit (σ n) (θ n) (rZ n)).trace = 1 := by
      rw [tensorOp_trace]
      exact Finset.prod_eq_one fun n _ => trace_stabPSPrepQubit (σ n) (θ n) (rZ n)
    simp_rw [htr, mul_one, kronecker_smul, ← Finset.smul_sum, smul_smul]
    simp only [α, Fintype.sum_prod_type, acc, U]
  have hRMSim : ∀ ρ, ch.apply ρ = stabRMSimPrimeJointState σ (fun δ s' => (𝒜 δ s').flip ρ) := by
    intro ρ
    rw [hPS ρ, stabPSJointState_eq_stabRMPrimeSimJointState σ
        (even_card_pauliY_of_stabilizer G σ hstab),
      stabRMPrimeSimJointState_eq_stabRMSimPrimeJointState]
  exact ⟨ch, ch, hPS, hRMSim, stabPS_ac_secure_reduction G σ hstab 𝒜 ch ch hPS hRMSim⟩

/-- **Non-vacuity witness for `hm15PS_ac_secure_reduction`**: concrete complete 2-vertex graph `K₂`
with proper 2-coloring, `In = Bool`, `E = Bool`, and a genuine Kraus-complete `CPTPMap`. -/
theorem hm15PS_ac_secure_reduction_nonvacuity :
    let G : SimpleGraph (Fin 2) := ⊤
    let col : Fin 2 → Bool := fun i => decide (i = 1)
    let 𝒜 : (Fin 2 → Fin 8) → (Fin 2 → Bool) → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ →ₗ[ℂ]
        (Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :=
      fun _ s' =>
        { toFun := fun ρV =>
            { toFun := fun ρIn =>
                ((4 : ℂ)⁻¹ * ρV.trace) •
                  (pauliXBit (∑ v : Fin 2, s' v) * ρIn * (pauliXBit (∑ v : Fin 2, s' v))ᴴ)
              map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
              map_smul' := fun c X => by
                simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_smul]
                rw [mul_comm] }
          map_add' := fun X Y => by ext ρIn i j; simp [trace_add, add_mul, mul_add]
          map_smul' := fun c X => by ext ρIn i j; simp [trace_smul, smul_eq_mul]; ring }
    IsProperTwoColoring G col ∧
      ∃ chPS chRMSim : CPTPMap Bool (Bool × Bool),
        (∀ ρ, chPS.apply ρ = hm15PSJointState G col false (fun δ s' => (𝒜 δ s').flip ρ)) ∧
        (∀ ρ, chRMSim.apply ρ = hm15RMSimJointState G col false (fun δ s' => (𝒜 δ s').flip ρ)) ∧
        let A := quantumChannelACSystem Bool Bool (Bool × Bool)
        let R_real : FilteredResource A := ⟨chPS, fun S => A.idConv S⟩
        let S_ideal : FilteredResource A := ⟨chRMSim, fun S => A.idConv S⟩
        SecureConstruction A R_real S_ideal {true} (Protocol.id A) 0 := by
  intro G col 𝒜
  have hcol : IsProperTwoColoring G col := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [G, col]
  refine ⟨hcol, ?_⟩
  let α := (Fin 2 → Fin 8) × (Fin 2 → Bool) × (Fin 2 → Bool) × (Fin 2 → Bool)
  let acc (p : α) : Bool :=
    hm15AcceptCheck G col false fun n =>
      if col n = false then p.2.2.1 n else p.2.2.2 n ^^ p.2.1 n
  let U (p : α) : Matrix Bool Bool ℂ := pauliXBit (∑ v : Fin 2, p.2.2.2 v)
  let ch : CPTPMap Bool (Bool × Bool) :=
    classicalMixUnitaryChannel acc U (fun p => pauliXBit_mem_unitaryGroup _)
  have hPS : ∀ ρ, ch.apply ρ = hm15PSJointState G col false (fun δ s' => (𝒜 δ s').flip ρ) := by
    intro ρ
    rw [classicalMixUnitaryChannel_apply, hm15PSJointState_eq_sum]
    have hcard : (Fintype.card α : ℂ) = 32 ^ 2 * 4 := by
      simp only [α, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      norm_num
    rw [hcard, mul_inv]
    simp only [𝒜, LinearMap.flip_apply, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_fin]
    have htr (θ : Fin 2 → Fin 8) (rZ : Fin 2 → Bool) :
        (tensorOp fun n : Fin 2 =>
          stabPSPrepQubit (hm15Pattern col false n) (θ n) (rZ n)).trace = 1 := by
      rw [tensorOp_trace]
      exact Finset.prod_eq_one fun n _ => trace_stabPSPrepQubit _ (θ n) (rZ n)
    simp_rw [htr, mul_one, kronecker_smul, ← Finset.smul_sum, smul_smul]
    simp only [α, Fintype.sum_prod_type, acc, U]
  have hRMSim : ∀ ρ, ch.apply ρ =
      hm15RMSimJointState G col false (fun δ s' => (𝒜 δ s').flip ρ) := by
    intro ρ
    rw [hPS ρ, hm15PSJointState_eq_hm15RMSimJointState]
  exact ⟨ch, ch, hPS, hRMSim, hm15PS_ac_secure_reduction G col false 𝒜 ch ch hPS hRMSim⟩

/-- **Non-vacuity witness for `rmRSP_ac_secure_honestServer`**: concrete 2-client instance
`ℋ = {0}`, `𝒟 = {1}`, `θ = π/4`, `In = Bool`, `E = Bool`, and a genuine Kraus-complete `CPTPMap`. -/
theorem rmRSP_ac_secure_honestServer_nonvacuity :
    let ℋ : Finset (Fin 2) := {0}
    let θ : ℝ := Real.pi / 4
    let θH : ℋ → ℝ := fun _ => Real.pi / 8
    let θD : ↥(ℋᶜ) → ℝ := fun _ => 0
    let rD : ↥(ℋᶜ) → Bool := fun _ => false
    let 𝒜 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ →ₗ[ℂ]
        (Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) :=
      { toFun := fun ρD =>
          { toFun := fun ρIn => ρD.trace • (pauliX * ρIn * pauliXᴴ)
            map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
            map_smul' := fun c X => by
              simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_smul]
              rw [mul_comm] }
        map_add' := fun X Y => by ext ρIn i j; simp [trace_add, add_mul]
        map_smul' := fun c X => by ext ρIn i j; simp [trace_smul, smul_eq_mul]; ring }
    ∃ chReal chSim : CPTPMap Bool (Bool × Bool),
      (∀ ρ, chReal.apply ρ = rmRSPHonestServerRealState ℋ θ θH θD rD false (𝒜.flip ρ)) ∧
      (∀ ρ, chSim.apply ρ = rmRSPHonestServerSimState ℋ θ θD rD false (𝒜.flip ρ)) ∧
      let A := quantumChannelACSystem (Fin 2 ⊕ Unit) Bool (Bool × Bool)
      let R_real : FilteredResource A := ⟨chReal, fun S => A.idConv S⟩
      let S_ideal : FilteredResource A := ⟨chSim, fun S => A.idConv S⟩
      SecureConstruction A R_real S_ideal (Sum.inl '' (ℋ : Set (Fin 2)) ∪ {Sum.inr ()})
        (Protocol.id A) 0 := by
  intro ℋ θ θH θD rD 𝒜
  let ch : CPTPMap Bool (Bool × Bool) :=
    classicalMixUnitaryChannel (α := Bool) id (fun _ => pauliX) (fun _ => pauliX_mem_unitaryGroup)
  have h1mem : (1 : Fin 2) ∈ ℋᶜ := by decide
  have hSim : ∀ ρ, ch.apply ρ = rmRSPHonestServerSimState ℋ θ θD rD false (𝒜.flip ρ) := by
    intro ρ
    rw [classicalMixUnitaryChannel_apply, rmRSPHonestServerSimState_eq_sum]
    simp only [Fintype.card_bool, Nat.cast_ofNat, id_eq, 𝒜, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    have htr_slice (s s' : Bool) :
        (Matrix.of fun x y : ↥(ℋᶜ) → Bool =>
          pureState (rspSubsetGHZKet ℋᶜ) (s, x) (s', y)).trace =
        if s = s' then (2⁻¹ : ℂ) else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, pureState_apply,
        rspSubsetGHZKet_apply]
      by_cases hss : s = s'
      · subst hss
        rw [ite_eq_left rfl, Finset.sum_eq_single (fun _ : ↥(ℋᶜ) => s)
          (fun x _ hx => by simp [hx]) (by simp)]
        simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · rw [ite_eq_right hss]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = fun _ => s
        · have hx' : x ≠ fun _ => s' := by
            intro h'
            have h1 := congr_fun (hx.symm.trans h') ⟨1, h1mem⟩
            exact hss h1
          simp [hx']
        · simp [hx]
    have hδ0 : -(∑ j : ↥(ℋᶜ), θD j) - (if (∑ j : ↥(ℋᶜ), rD j) then Real.pi else 0) = 0 := by
      have hr0 : (∑ j : ↥(ℋᶜ), rD j) = false := by
        change (∑ _j : ↥(ℋᶜ), (0 : Bool)) = 0
        exact Finset.sum_const_zero
      rw [hr0]
      simp [θD]
    simp_rw [hδ0, pauliXBit_false, zRot_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
      htr_slice]
    have hRHS_simp :
        (zRot θ ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
            (∑ s : Bool, ∑ s' : Bool,
              Matrix.single s s' (1 : ℂ) ⊗ₖ
                ((if s = s' then (2⁻¹ : ℂ) else 0) • (pauliX * ρ * pauliXᴴ))) *
            (zRot θ ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ =
          (2⁻¹ : ℂ) • ∑ s : Bool, pureState (ket s) ⊗ₖ (pauliX * ρ * pauliXᴴ) := by
      have hsum_diag :
          (∑ s : Bool, ∑ s' : Bool,
            Matrix.single s s' (1 : ℂ) ⊗ₖ
              ((if s = s' then (2⁻¹ : ℂ) else 0) • (pauliX * ρ * pauliXᴴ))) =
          (2⁻¹ : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * ρ * pauliXᴴ)) := by
        ext ⟨a, e⟩ ⟨b, e'⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.single, Matrix.one_apply, Fintype.sum_bool]
        cases a <;> cases b <;> simp
      have hz : zRot θ * (zRot θ)ᴴ = 1 := by
        rw [zRot_conjTranspose, ← zRot_add, add_neg_cancel, zRot_zero]
      rw [hsum_diag, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hz]
      ext ⟨a, e⟩ ⟨b, e'⟩
      simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, pureState_apply, ket_apply,
        Fintype.sum_bool]
      cases a <;> cases b <;> simp
    exact hRHS_simp.symm
  have hReal : ∀ ρ, ch.apply ρ = rmRSPHonestServerRealState ℋ θ θH θD rD false (𝒜.flip ρ) := by
    intro ρ
    rw [hSim ρ, rmRSP_honestServer_eq_sim]
  exact ⟨ch, ch, hReal, hSim,
    rmRSP_ac_secure_honestServer ℋ θ θH θD rD false 𝒜 ch ch hReal hSim⟩

/-- **Non-vacuity witness for `rmRSP_ac_secure_dishonestServer`**: concrete 2-client instance
`n = 2, k = 0, ℋ = {0}, t = 2 (θ = π/4), δD = 0, E = Bool`. -/
theorem rmRSP_ac_secure_dishonestServer_nonvacuity :
    let ℋ : Finset (Fin 2) := {0}
    let hk : (0 : Fin 2) ∈ ℋ := by decide
    let ch := rmRSPDishonestServerChannel (E := Bool) ℋ 2 0
    let A := quantumChannelACSystem (Fin 2 ⊕ Unit) ((ℋ → Bool) × Bool) ((Fin 16 × Bool) × Bool)
    let R_real : FilteredResource A := ⟨ch, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨ch, fun S => A.idConv S⟩
    (∀ ρ, ch.apply ρ = rmRSPDishonestServerRealMap ℋ 2 0 ρ) ∧
    (∀ ρ, ch.apply ρ = rmRSPDishonestServerSimMap ℋ hk 2 0 false ρ) ∧
    SecureConstruction A R_real S_ideal (Sum.inl '' (ℋ : Set (Fin 2))) (Protocol.id A) 0 :=
  rmRSP_dishonestServer_ac_channel_secure {0} (by decide) 2 0

end NonVacuityWitnesses

end Papers.arxiv_2506_21988
