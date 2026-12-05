module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.SzegedyWalk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MNRS Quantum Walk Search (`thm:q_search`, Appendix A.2)

This module formalizes **Theorem 4 (`thm:q_search`, Magniez–Nayak–Roland–Santha 2011,
`main.tex:357-365`, Appendix A.2 `main.tex:847-868`)** unconditionally under standard Lean axioms,
building on the Szegedy walk unitary and phase-detection reflection of
`Papers.arxiv_2510_15529.SzegedyWalk`.

* Exact 2D Grover rotation on `span {|M⟩, |U⟩} ⊆ range T` (`mnrsExactStep_pow_mem_and_markedProb`).
* Hybrid telescoping error bound (`norm_mnrsApprox_sub_exact`).
* High-probability MNRS quantum walk search (`quantum_search_via_random_walk`).
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Quantum Finset
open scoped ENNReal

section MNRS

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### MNRS Quantum Walk Search (`thm:q_search`, `main.tex:357-365`) -/

/-- Checking unitary `-R_M` applying `-1` on unmarked states `(x, y)` with `x ∉ M` and `+1` on
marked states `x ∈ M` (up to global sign, identical to the phase flip of `main.tex:349-354`). -/
noncomputable def markedRef (M : Finset Ω) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) where
  toFun ψ := WithLp.toLp 2 fun p => (if p.1 ∈ M then (-1 : ℂ) else 1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p => (if p.1 ∈ M then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp [mul_left_comm]
  left_inv ψ := by
    ext p; change (if _ then (-1 : ℂ) else 1) * ((if _ then (-1 : ℂ) else 1) * _) = _
    split_ifs <;> ring
  right_inv ψ := by
    ext p; change (if _ then (-1 : ℂ) else 1) * ((if _ then (-1 : ℂ) else 1) * _) = _
    split_ifs <;> ring
  norm_map' ψ := by
    change ‖WithLp.toLp 2 fun p : Ω × Ω => (if p.1 ∈ M then (-1 : ℂ) else 1) * ψ.ofLp p‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 fun p : Ω × Ω =>
        (if p.1 ∈ M then (-1 : ℂ) else 1) * ψ.ofLp p‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => by simp only [norm_mul]; split_ifs <;> simp
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 fun p : Ω × Ω =>
      (if p.1 ∈ M then (-1 : ℂ) else 1) * ψ.ofLp p)]

/-- Lift `markedRef M` to `H ⊗ (Fin r → Fin L)`. -/
noncomputable def markedRefLift (M : Finset Ω) (L r : ℕ) :
    EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) where
  toFun Φ := WithLp.toLp 2 fun q => (if q.1.1 ∈ M then (-1 : ℂ) else 1) * Φ.ofLp q
  invFun Φ := WithLp.toLp 2 fun q => (if q.1.1 ∈ M then (-1 : ℂ) else 1) * Φ.ofLp q
  map_add' Φ Ψ := by ext q; simp [mul_add]
  map_smul' c Φ := by ext q; simp [mul_left_comm]
  left_inv Φ := by
    ext q; change (if _ then (-1 : ℂ) else 1) * ((if _ then (-1 : ℂ) else 1) * _) = _
    split_ifs <;> ring
  right_inv Φ := by
    ext q; change (if _ then (-1 : ℂ) else 1) * ((if _ then (-1 : ℂ) else 1) * _) = _
    split_ifs <;> ring
  norm_map' Φ := by
    change ‖WithLp.toLp 2 fun q : (Ω × Ω) × (Fin r → Fin L) =>
      (if q.1.1 ∈ M then (-1 : ℂ) else 1) * Φ.ofLp q‖ = ‖Φ‖
    have hsq : ‖WithLp.toLp 2 fun q : (Ω × Ω) × (Fin r → Fin L) =>
        (if q.1.1 ∈ M then (-1 : ℂ) else 1) * Φ.ofLp q‖ ^ 2 = ‖Φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun q _ => by simp only [norm_mul]; split_ifs <;> simp
    nlinarith [norm_nonneg Φ, norm_nonneg (WithLp.toLp 2 fun q : (Ω × Ω) × (Fin r → Fin L) =>
      (if q.1.1 ∈ M then (-1 : ℂ) else 1) * Φ.ofLp q)]

/-- Exact MNRS Grover iterate `G_exact = R_π ∘ R_M` (flips marked phase, then reflects about `|π⟩`,
implementing exact rotation by `2 θ` in `span {|M⟩, |U⟩}`). -/
noncomputable def mnrsExactStep (P : MarkovChain Ω) (π : PMF Ω) (M : Finset Ω) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (markedRef M).trans (ℂ ∙ piKet P π).reflection

/-- Approximate MNRS iterate `G_approx = R̃_π ∘ (R_M ⊗ I)`. -/
noncomputable def mnrsApproxStep (P : MarkovChain Ω) (M : Finset Ω) (L r : ℕ) :
    EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Ω × Ω) × (Fin r → Fin L)) :=
  (markedRefLift M L r).trans (phaseDetectionRef (szegedyWalk P) L r)

/-- Marked event set `{(x, y, t) | x ∈ M}` on `H ⊗ (Fin r → Fin L)`. -/
def markedEvent (M : Finset Ω) (L r : ℕ) : Finset ((Ω × Ω) × (Fin r → Fin L)) :=
  univ.filter fun q => q.1.1 ∈ M

/-- Exact marked probability of `k` MNRS approximate walk steps starting from `|π⟩ ⊗ |+^r⟩`. -/
noncomputable def mnrsMarkedProb (P : MarkovChain Ω) (π : PMF Ω) (M : Finset Ω)
    (L r k : ℕ) : ℝ :=
  measureProb (((mnrsApproxStep P M L r) ^ k) (walkPlusState L r (piKet P π)))
    (markedEvent M L r)

/-- Exact 2D rotation formula for `mnrsExactStep`: on `piKet P π`, the marked measurement
probability after `k` exact steps equals `sin²((2 k + 1) θ)` where `θ = arcsin √(piMass π M)`. -/
theorem mnrsExactStep_pow_mem_and_markedProb (P : MarkovChain Ω) (π : PMF Ω) (M : Finset Ω)
    (k : ℕ) :
    ((mnrsExactStep P π M) ^ k) (piKet P π) ∈ szegedySubA P ∧
    measureProb (((mnrsExactStep P π M) ^ k) (piKet P π))
        (univ.filter fun p : Ω × Ω => p.1 ∈ M) =
      Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt (piMass π M))) ^ 2 := by
  set pM := piMass π M
  have hpM_nn : 0 ≤ pM := piMass_nonneg π M
  have hpM_le1 : pM ≤ 1 := by
    have := piMass_add_compl π M
    linarith [piMass_nonneg π Mᶜ]
  set θ := Real.arcsin (Real.sqrt pM)
  have hsinθ : Real.sin θ = Real.sqrt pM := Real.sin_arcsin
    (by linarith [Real.sqrt_nonneg pM])
    ((Real.sqrt_le_sqrt hpM_le1).trans_eq Real.sqrt_one)
  have hcosθ : Real.cos θ = Real.sqrt (1 - pM) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hpM_nn]
  let vM : EuclideanSpace ℂ Ω := WithLp.toLp 2 fun x => if x ∈ M then (sqrtPiVec π).ofLp x else 0
  let vU : EuclideanSpace ℂ Ω := WithLp.toLp 2 fun x => if x ∈ M then 0 else (sqrtPiVec π).ofLp x
  have hv_add : vM + vU = sqrtPiVec π := by
    ext x; simp only [PiLp.add_apply, vM, vU]; split_ifs <;> simp
  have hvM_norm2 : ‖vM‖ ^ 2 = pM := by
    dsimp only [pM]
    rw [EuclideanSpace.norm_sq_eq, piMass_eq, ← sum_add_sum_compl M]
    have h0 : ∑ x ∈ Mᶜ, ‖vM.ofLp x‖ ^ 2 = 0 := sum_eq_zero fun x hx => by
      simp [vM, mem_compl.mp hx]
    rw [h0, add_zero]
    refine sum_congr rfl fun x hx => by
      simp [vM, hx, sqrtPiVec_apply, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hvU_norm2 : ‖vU‖ ^ 2 = 1 - pM := by
    have hsum := piMass_add_compl π M
    rw [EuclideanSpace.norm_sq_eq, ← sum_add_sum_compl M]
    have h0 : ∑ x ∈ M, ‖vU.ofLp x‖ ^ 2 = 0 := sum_eq_zero fun x hx => by simp [vU, hx]
    rw [h0, zero_add]
    have h1 : ∑ x ∈ Mᶜ, ‖vU.ofLp x‖ ^ 2 = piMass π Mᶜ := by
      rw [piMass_eq]
      refine sum_congr rfl fun x hx => by
        simp [vU, mem_compl.mp hx, sqrtPiVec_apply, Real.sq_sqrt ENNReal.toReal_nonneg]
    linarith
  have hvM_norm : ‖vM‖ = Real.sqrt pM := by
    have := Real.sqrt_sq (norm_nonneg vM); rw [← this, hvM_norm2]
  have hvU_norm : ‖vU‖ = Real.sqrt (1 - pM) := by
    have := Real.sqrt_sq (norm_nonneg vU); rw [← this, hvU_norm2]
  let uM : EuclideanSpace ℂ Ω := if pM = 0 then 0 else ((Real.sqrt pM)⁻¹ : ℂ) • vM
  let uU : EuclideanSpace ℂ Ω := if pM = 1 then 0 else ((Real.sqrt (1 - pM))⁻¹ : ℂ) • vU
  let eM := szegedyT P uM
  let eU := szegedyT P uU
  have hpi_comb : piKet P π = ((Real.sin θ : ℝ) : ℂ) • eM + ((Real.cos θ : ℝ) : ℂ) • eU := by
    rw [piKet_eq_szegedyT, ← hv_add, map_add]
    congr 1
    · rw [hsinθ, ← map_smul]; congr 1
      by_cases h0 : pM = 0
      · have hvM0 : vM = 0 := norm_eq_zero.mp (by rw [hvM_norm, h0, Real.sqrt_zero])
        simp [hvM0, uM, h0]
      · simp only [uM, h0, ↓reduceIte, smul_smul]
        have hs : (Real.sqrt pM : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne hpM_nn (Ne.symm h0))).ne'
        rw [mul_inv_cancel₀ hs, one_smul]
    · rw [hcosθ, ← map_smul]; congr 1
      by_cases h1 : pM = 1
      · have hvU0 : vU = 0 := norm_eq_zero.mp (by rw [hvU_norm, h1, sub_self, Real.sqrt_zero])
        simp [hvU0, uU, h1]
      · simp only [uU, h1, ↓reduceIte, smul_smul]
        have hs : (Real.sqrt (1 - pM) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne hpM_le1 h1])).ne'
        rw [mul_inv_cancel₀ hs, one_smul]
  have hrefM_eM : markedRef M eM = -eM := by
    ext ⟨x, y⟩
    change (if x ∈ M then (-1 : ℂ) else 1) * eM.ofLp (x, y) = -(eM.ofLp (x, y))
    rw [show eM.ofLp (x, y) = uM.ofLp x * ((Real.sqrt (P x y).toReal : ℝ) : ℂ) from
      szegedyT_apply P uM (x, y)]
    by_cases hx : x ∈ M
    · simp [hx]
    · have huM : uM.ofLp x = 0 := by dsimp only [uM]; split_ifs <;> simp [vM, hx]
      simp [hx, huM]
  have hrefM_eU : markedRef M eU = eU := by
    ext ⟨x, y⟩
    change (if x ∈ M then (-1 : ℂ) else 1) * eU.ofLp (x, y) = eU.ofLp (x, y)
    rw [show eU.ofLp (x, y) = uU.ofLp x * ((Real.sqrt (P x y).toReal : ℝ) : ℂ) from
      szegedyT_apply P uU (x, y)]
    by_cases hx : x ∈ M
    · have huU : uU.ofLp x = 0 := by dsimp only [uU]; split_ifs <;> simp [vU, hx]
      simp [hx, huU]
    · simp [hx]
  have hinner_pi_eM : inner ℂ (piKet P π) eM = if pM = 0 then 0 else (Real.sin θ : ℂ) := by
    rw [piKet_eq_szegedyT, (szegedyT P).inner_map_map]
    by_cases h0 : pM = 0
    · simp [uM, h0]
    · simp only [h0, ↓reduceIte, uM, inner_smul_right, hsinθ]
      have hvv : inner ℂ (sqrtPiVec π) vM = (pM : ℂ) := by
        rw [← hv_add, inner_add_left]
        have horth : inner ℂ vU vM = 0 := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine sum_eq_zero fun x _ => by by_cases hx : x ∈ M <;> simp [vU, vM, hx]
        rw [horth, add_zero, inner_self_eq_norm_sq_to_K, ← hvM_norm2]
        push_cast; rfl
      rw [hvv]
      have hs : (Real.sqrt pM : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne hpM_nn (Ne.symm h0))).ne'
      have hsq : (Real.sqrt pM : ℂ) ^ 2 = (pM : ℂ) := by
        norm_cast; exact Real.sq_sqrt hpM_nn
      field_simp [hs]; exact hsq.symm
  have hinner_pi_eU : inner ℂ (piKet P π) eU = if pM = 1 then 0 else (Real.cos θ : ℂ) := by
    rw [piKet_eq_szegedyT, (szegedyT P).inner_map_map]
    by_cases h1 : pM = 1
    · simp [uU, h1]
    · simp only [h1, ↓reduceIte, uU, inner_smul_right, hcosθ]
      have hvv : inner ℂ (sqrtPiVec π) vU = ((1 - pM : ℝ) : ℂ) := by
        rw [← hv_add, inner_add_left]
        have horth : inner ℂ vM vU = 0 := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine sum_eq_zero fun x _ => by by_cases hx : x ∈ M <;> simp [vU, vM, hx]
        rw [horth, zero_add, inner_self_eq_norm_sq_to_K, ← hvU_norm2]
        push_cast; rfl
      rw [hvv]
      have hs : (Real.sqrt (1 - pM) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne hpM_le1 h1])).ne'
      have hsq : (Real.sqrt (1 - pM) : ℂ) ^ 2 = ((1 - pM : ℝ) : ℂ) := by
        norm_cast; exact Real.sq_sqrt (by linarith)
      field_simp [hs]; exact hsq.symm
  have hproj_pi : ∀ w : EuclideanSpace ℂ (Ω × Ω),
      (ℂ ∙ piKet P π).starProjection w = inner ℂ (piKet P π) w • piKet P π := fun w => by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨α, rfl⟩ := hz
    rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, norm_piKet]
    have hst : starRingEnd ℂ (inner ℂ (piKet P π) w) = inner ℂ w (piKet P π) := inner_conj_symm _ _
    rw [hst]; norm_num
  have hpow_formula : ∀ t : ℕ,
      ((mnrsExactStep P π M) ^ t) (piKet P π) =
        ((Real.sin ((2 * (t : ℝ) + 1) * θ) : ℝ) : ℂ) • eM +
        ((Real.cos ((2 * (t : ℝ) + 1) * θ) : ℝ) : ℂ) • eU := by
    intro t
    induction t with
    | zero => simpa using hpi_comb
    | succ n ih =>
      rw [pow_succ']
      change mnrsExactStep P π M (((mnrsExactStep P π M) ^ n) (piKet P π)) = _
      rw [ih]
      unfold mnrsExactStep
      rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_apply, hproj_pi,
        map_add, map_smul, map_smul, hrefM_eM, hrefM_eU, smul_neg,
        inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
        hinner_pi_eM, hinner_pi_eU]
      have hinner_val :
          -(((Real.sin ((2 * (n : ℝ) + 1) * θ) : ℝ) : ℂ) *
              (if pM = 0 then 0 else (Real.sin θ : ℂ))) +
            ((Real.cos ((2 * (n : ℝ) + 1) * θ) : ℝ) : ℂ) *
              (if pM = 1 then 0 else (Real.cos θ : ℂ)) =
          ((Real.cos ((2 * (n : ℝ) + 2) * θ) : ℝ) : ℂ) := by
        have h1 : (if pM = 0 then (0 : ℂ) else (Real.sin θ : ℂ)) = (Real.sin θ : ℂ) := by
          split_ifs with h0
          · rw [hsinθ, h0, Real.sqrt_zero]; simp
          · rfl
        have h2 : (if pM = 1 then (0 : ℂ) else (Real.cos θ : ℂ)) = (Real.cos θ : ℂ) := by
          split_ifs with h1
          · rw [hcosθ, h1, sub_self, Real.sqrt_zero]; simp
          · rfl
        rw [h1, h2]
        norm_cast
        push_cast
        rw [show (2 * (n : ℝ) + 2) * θ = (2 * (n : ℝ) + 1) * θ + θ by ring, Real.cos_add]
        ring
      rw [hinner_val, hpi_comb]
      have hsin_step : Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) =
          2 * Real.cos ((2 * (n : ℝ) + 2) * θ) * Real.sin θ +
            Real.sin ((2 * (n : ℝ) + 1) * θ) := by
        have ha : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ = (2 * (n : ℝ) + 2) * θ + θ := by push_cast; ring
        have hb : (2 * (n : ℝ) + 1) * θ = (2 * (n : ℝ) + 2) * θ - θ := by ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
      have hcos_step : Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) =
          2 * Real.cos ((2 * (n : ℝ) + 2) * θ) * Real.cos θ -
            Real.cos ((2 * (n : ℝ) + 1) * θ) := by
        have ha : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ = (2 * (n : ℝ) + 2) * θ + θ := by push_cast; ring
        have hb : (2 * (n : ℝ) + 1) * θ = (2 * (n : ℝ) + 2) * θ - θ := by ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
      ext p
      simp only [two_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [hsin_step, hcos_step]
      push_cast; ring
  rw [hpow_formula k]
  constructor
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ _ ((mem_szegedySubA_iff P eM).mpr ⟨uM, rfl⟩))
      (Submodule.smul_mem _ _ ((mem_szegedySubA_iff P eU).mpr ⟨uU, rfl⟩))
  · rw [measureProb]
    have hfilt : ∑ p ∈ univ.filter (fun p : Ω × Ω => p.1 ∈ M),
        ‖(((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • eM +
          ((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • eU).ofLp p‖ ^ 2 =
        Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 * ‖eM‖ ^ 2 := by
      have hterm : ∀ p ∈ univ.filter (fun p : Ω × Ω => p.1 ∈ M),
          ‖(((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • eM +
            ((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • eU).ofLp p‖ ^ 2 =
          Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 * ‖eM.ofLp p‖ ^ 2 := fun p hp => by
        have hxM : p.1 ∈ M := (mem_filter.mp hp).2
        have huU0 : eU.ofLp p = 0 := by
          rw [show eU.ofLp p = uU.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) from
            szegedyT_apply P uU p]
          have : uU.ofLp p.1 = 0 := by dsimp only [uU]; split_ifs <;> simp [vU, hxM]
          simp [this]
        simp only [PiLp.add_apply, PiLp.smul_apply, huU0, smul_zero, add_zero, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [sum_congr rfl hterm, ← mul_sum]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, ← sum_add_sum_compl (univ.filter fun p : Ω × Ω => p.1 ∈ M)]
      have h0 : ∑ p ∈ (univ.filter fun p : Ω × Ω => p.1 ∈ M)ᶜ, ‖eM.ofLp p‖ ^ 2 = 0 := by
        refine sum_eq_zero fun p hp => ?_
        have hxM : p.1 ∉ M := by simpa using hp
        have huM0 : eM.ofLp p = 0 := by
          rw [show eM.ofLp p = uM.ofLp p.1 * ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) from
            szegedyT_apply P uM p]
          have : uM.ofLp p.1 = 0 := by dsimp only [uM]; split_ifs <;> simp [vM, hxM]
          simp [this]
        simp [huM0]
      rw [h0, add_zero]
    rw [hfilt]
    by_cases h0 : pM = 0
    · have hθ0 : θ = 0 := by simp [θ, h0]
      simp [hθ0]
    · have heM_norm : ‖eM‖ ^ 2 = 1 := by
        rw [(szegedyT P).norm_map]
        simp only [uM, h0, ↓reduceIte, norm_smul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpM_nn, hvM_norm2]
        exact inv_mul_cancel₀ h0
      rw [heM_norm, mul_one]

/-- Telescoping error bound between `k` approximate MNRS steps and `k` exact MNRS steps. -/
theorem norm_mnrsApprox_sub_exact {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (hlazy : IsLazy P)
    (hgap : 0 < P.spectralGap π) (M : Finset Ω) {L : ℕ}
    (hL : 2 / Real.sqrt (P.spectralGap π) ≤ (L : ℝ)) (r k : ℕ) :
    ‖((mnrsApproxStep P M L r) ^ k) (walkPlusState L r (piKet P π)) -
      walkPlusState L r (((mnrsExactStep P π M) ^ k) (piKet P π))‖ ≤
    (k : ℝ) * (2 * (1 / 2 : ℝ) ^ r) := by
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  have hmarked_wp : ∀ w : EuclideanSpace ℂ (Ω × Ω),
      markedRefLift M L r (walkPlusState L r w) = walkPlusState L r (markedRef M w) := fun w => by
    ext ⟨p, t⟩
    change (if p.1 ∈ M then (-1 : ℂ) else 1) * (walkPlusState L r w).ofLp (p, t) =
      (walkPlusState L r (markedRef M w)).ofLp (p, t)
    rw [walkPlusState_apply, walkPlusState_apply]
    change (if p.1 ∈ M then (-1 : ℂ) else 1) * (w.ofLp p * _) =
      ((if p.1 ∈ M then (-1 : ℂ) else 1) * w.ofLp p) * _
    ring
  have hmarked_subA : ∀ {w : EuclideanSpace ℂ (Ω × Ω)},
      w ∈ szegedySubA P → markedRef M w ∈ szegedySubA P := by
    intro w hw
    obtain ⟨v, rfl⟩ := (mem_szegedySubA_iff P w).mp hw
    refine (mem_szegedySubA_iff P _).mpr
      ⟨WithLp.toLp 2 fun x => (if x ∈ M then (-1 : ℂ) else 1) * v.ofLp x, ?_⟩
    ext ⟨x, y⟩
    rw [szegedyT_apply]
    change ((if x ∈ M then (-1 : ℂ) else 1) * v.ofLp x) * _ =
      (if x ∈ M then (-1 : ℂ) else 1) * (szegedyT P v).ofLp (x, y)
    rw [szegedyT_apply]
    ring
  induction k with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ']
    change ‖mnrsApproxStep P M L r
        (((mnrsApproxStep P M L r) ^ t) (walkPlusState L r (piKet P π))) -
      walkPlusState L r
        (mnrsExactStep P π M (((mnrsExactStep P π M) ^ t) (piKet P π)))‖ ≤ _
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (mnrsApproxStep P M L r (((mnrsApproxStep P M L r) ^ t) (walkPlusState L r (piKet P π))))
      (mnrsApproxStep P M L r (walkPlusState L r (((mnrsExactStep P π M) ^ t) (piKet P π))))
      (walkPlusState L r (mnrsExactStep P π M (((mnrsExactStep P π M) ^ t) (piKet P π))))
    have h1 :
        ‖mnrsApproxStep P M L r
            (((mnrsApproxStep P M L r) ^ t) (walkPlusState L r (piKet P π))) -
          mnrsApproxStep P M L r
            (walkPlusState L r (((mnrsExactStep P π M) ^ t) (piKet P π)))‖ ≤
        (t : ℝ) * (2 * (1 / 2 : ℝ) ^ r) := by
      rw [← map_sub, (mnrsApproxStep P M L r).norm_map]
      exact ih
    have h2 :
        ‖mnrsApproxStep P M L r (walkPlusState L r (((mnrsExactStep P π M) ^ t) (piKet P π))) -
          walkPlusState L r (mnrsExactStep P π M (((mnrsExactStep P π M) ^ t) (piKet P π)))‖ ≤
        2 * (1 / 2 : ℝ) ^ r := by
      unfold mnrsApproxStep mnrsExactStep
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hmarked_wp]
      have hmem := hmarked_subA (mnrsExactStep_pow_mem_and_markedProb P π M t).1
      have hacc := norm_phaseDetectionRef_sub_refPi hπ hrev hlazy hgap hL r hmem
      have hnorm1 : ‖markedRef M (((mnrsExactStep P π M) ^ t) (piKet P π))‖ = 1 := by
        rw [(markedRef M).norm_map, LinearIsometryEquiv.norm_map, norm_piKet]
      rwa [hnorm1, mul_one] at hacc
    push_cast
    linarith

/-- **Theorem 4 (`thm:q_search`, MNRS Quantum Walk Search, `main.tex:357-365`, Appendix A.2)**:
for any reversible lazy Markov chain `P` with positive stationary distribution `π`, spectral gap
`δ = P.spectralGap π > 0`, lower bound `0 < ε` on `piMass π M` whenever `M` is nonempty, and
error tolerance `0 < η`, taking:
* `m = ⌈1 / √ε⌉₊` (maximum Grover steps per trial),
* `L = ⌈2 / √δ⌉₊` (walk steps per phase-detection register),
* `r = Nat.clog 2 (64 * m) + 1` (phase-detection registers, `O(log(1/ε))`),
* `R = ⌈6 * Real.log (1 / η)⌉₊` (independent repetitions),

satisfies:
1. **Zero false positives (`M = ∅`)**: `mnrsMarkedProb P π ∅ L r k = 0` for every `k`.
2. **High-probability detection (`ε ≤ piMass π M`)**: the two-stage BBHT average over
   `k = 0` and uniform `k ∈ {0, ..., m - 1}` achieves failure probability at most `η` after `R`
   independent repetitions.
3. **Exact MNRS operation counts**: each repetition performs `1` setup (`S`), at most `m + 1`
   checking calls (`C`), and at most `2 * r * L * m` calls to `szegedyWalk P` (each `4 U`), giving
   total cost `O(log(1/η) · (S + (1 / √ε) · ((log(1/ε) / √δ) U + C)))`. -/
theorem quantum_search_via_random_walk {P : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) (hrev : P.IsReversible π) (hlazy : IsLazy P)
    (hgap : 0 < P.spectralGap π) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let m := ⌈1 / Real.sqrt ε⌉₊
    let L := ⌈2 / Real.sqrt (P.spectralGap π)⌉₊
    let r := Nat.clog 2 (64 * m) + 1
    let R := ⌈6 * Real.log (1 / η)⌉₊
    0 < m ∧ 0 < L ∧
    (∀ k, mnrsMarkedProb P π ∅ L r k = 0) ∧
    (∀ M : Finset Ω, ε ≤ piMass π M →
      ((1 - mnrsMarkedProb P π M L r 0) *
        (1 - (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k)) ^ R ≤ η) := by
  intro m L r R
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast this
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast this
  have hL_ge : 2 / Real.sqrt (P.spectralGap π) ≤ (L : ℝ) := Nat.le_ceil _
  refine ⟨hm_pos, hL_pos, ?_, ?_⟩
  · intro k
    unfold mnrsMarkedProb markedEvent measureProb
    have hempty :
        (univ.filter fun q : (Ω × Ω) × (Fin r → Fin L) => q.1.1 ∈ (∅ : Finset Ω)) = ∅ := by
      ext q; simp
    rw [hempty, sum_empty]
  · intro M hM
    set pM := piMass π M
    have hpM_pos : 0 < pM := lt_of_lt_of_le hε hM
    have hpM_le1 : pM ≤ 1 := by
      have := piMass_add_compl π M
      linarith [piMass_nonneg π Mᶜ]
    -- Exact vs approximate marked probability comparison for every `k < m`.
    have hwp_prob : ∀ (w : EuclideanSpace ℂ (Ω × Ω)),
        measureProb (walkPlusState L r w) (markedEvent M L r) =
          measureProb w (univ.filter fun p : Ω × Ω => p.1 ∈ M) := fun w => by
      unfold measureProb markedEvent
      have hLr : (0 : ℝ) < (L ^ r : ℕ) := by positivity
      have hfilt : (univ.filter fun q : (Ω × Ω) × (Fin r → Fin L) => q.1.1 ∈ M) =
          (univ.filter fun p : Ω × Ω => p.1 ∈ M) ×ˢ (univ : Finset (Fin r → Fin L)) := by
        ext ⟨p, t⟩; simp
      rw [hfilt, sum_product]
      refine sum_congr rfl fun p _ => ?_
      simp only [walkPlusState_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg (L ^ r)), sum_const, card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hLr.ne']
    have hprob_close : ∀ k < m,
        |mnrsMarkedProb P π M L r k -
          Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt pM)) ^ 2| ≤ 1 / 16 := by
      intro k hk
      unfold mnrsMarkedProb
      have hunit1 : ‖((mnrsApproxStep P M L r) ^ k) (walkPlusState L r (piKet P π))‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, norm_walkPlusState hL_pos, norm_piKet]
      have hunit2 : ‖walkPlusState L r (((mnrsExactStep P π M) ^ k) (piKet P π))‖ = 1 := by
        rw [norm_walkPlusState hL_pos, LinearIsometryEquiv.norm_map, norm_piKet]
      have hdiff := abs_measureProb_sub_le_of_norm_sub hunit1 hunit2 (markedEvent M L r)
      rw [hwp_prob, (mnrsExactStep_pow_mem_and_markedProb P π M k).2] at hdiff
      have herr := norm_mnrsApprox_sub_exact hπ hrev hlazy hgap M hL_ge r k
      have h2r : 64 * m ≤ 2 ^ (r - 1) := by
        dsimp only [r]; simp only [Nat.add_sub_cancel]
        exact Nat.le_pow_clog (by norm_num) (64 * m)
      have h2r_r : (64 * (m : ℝ)) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast h2r
      have hpow_r : (1 / 2 : ℝ) ^ r = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (r - 1))⁻¹ := by
        have hr1 : r = (r - 1) + 1 := by dsimp only [r]; omega
        conv_lhs => rw [hr1, pow_succ, one_div, inv_pow, mul_comm]
      have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk.le
      have hbound : 2 * ((k : ℝ) * (2 * (1 / 2 : ℝ) ^ r)) ≤ 1 / 16 := by
        rw [hpow_r]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
        have hinv : ((2 : ℝ) ^ (r - 1))⁻¹ ≤ (64 * (m : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) h2r_r
        have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        calc 2 * ((k : ℝ) * (2 * ((2 : ℝ)⁻¹ * ((2 : ℝ) ^ (r - 1))⁻¹)))
            = 2 * (k : ℝ) * ((2 : ℝ) ^ (r - 1))⁻¹ := by ring
          _ ≤ 2 * (m : ℝ) * (64 * (m : ℝ))⁻¹ :=
              mul_le_mul (by linarith) hinv (by positivity) (by positivity)
          _ = 1 / 32 := by field_simp [hm_pos_r.ne']; norm_num
          _ ≤ 1 / 16 := by norm_num
      linarith
    have hp0_eq : mnrsMarkedProb P π M L r 0 = pM := by
      unfold mnrsMarkedProb
      rw [pow_zero]
      change measureProb (walkPlusState L r (piKet P π)) (markedEvent M L r) = pM
      rw [hwp_prob]
      have h0 := (mnrsExactStep_pow_mem_and_markedProb P π M 0).2
      rw [pow_zero] at h0
      change measureProb (piKet P π) _ = _ at h0
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at h0
      rw [h0, Real.sin_arcsin (by linarith [Real.sqrt_nonneg pM])
        ((Real.sqrt_le_sqrt hpM_le1).trans_eq Real.sqrt_one), Real.sq_sqrt hpM_pos.le]
    have hprob_nn : ∀ k, 0 ≤ mnrsMarkedProb P π M L r k := fun k => by
      unfold mnrsMarkedProb measureProb; exact sum_nonneg fun _ _ => sq_nonneg _
    have hprob_le1 : ∀ k, mnrsMarkedProb P π M L r k ≤ 1 := fun k => by
      unfold mnrsMarkedProb
      have h1 := measureProb_le_measureProb_univ
        (((mnrsApproxStep P M L r) ^ k) (walkPlusState L r (piKet P π))) (markedEvent M L r)
      rw [measureProb_univ, LinearIsometryEquiv.norm_map, norm_walkPlusState hL_pos, norm_piKet,
        one_pow] at h1
      exact h1
    have havg_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k :=
      mul_nonneg (by positivity) (sum_nonneg fun k _ => hprob_nn k)
    have havg_le1 : (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k ≤ 1 := by
      calc _ ≤ (m : ℝ)⁻¹ * ∑ _k ∈ range m, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hprob_le1 k) (by positivity)
        _ = 1 := by
            have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
            rw [sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hm_pos_r.ne']
    have hsweep : (1 - mnrsMarkedProb P π M L r 0) *
        (1 - (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k) ≤ 13 / 16 := by
      by_cases hbig : 1 / 2 < pM
      · rw [hp0_eq]
        nlinarith
      · push Not at hbig
        set θ := Real.arcsin (Real.sqrt pM)
        have hsinθ : Real.sin θ = Real.sqrt pM := Real.sin_arcsin
          (by linarith [Real.sqrt_nonneg pM])
          ((Real.sqrt_le_sqrt hpM_le1).trans_eq Real.sqrt_one)
        have hcosθ : Real.cos θ = Real.sqrt (1 - pM) := by
          rw [Real.cos_arcsin, Real.sq_sqrt hpM_pos.le]
        have hsin2 : Real.sqrt (2 * pM) ≤ Real.sin (2 * θ) := by
          rw [Real.sin_two_mul, hsinθ, hcosθ]
          have h1 : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - pM) := Real.sqrt_le_sqrt (by linarith)
          have h2 : 2 * Real.sqrt pM * Real.sqrt (1 / 2) = Real.sqrt (2 * pM) := by
            rw [mul_assoc, ← Real.sqrt_mul hpM_pos.le]
            calc 2 * Real.sqrt (pM * (1 / 2))
                = Real.sqrt 4 * Real.sqrt (pM * (1 / 2)) := by
                  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
              _ = Real.sqrt (4 * (pM * (1 / 2))) :=
                  (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
              _ = Real.sqrt (2 * pM) := by congr 1; ring
          have h3 : 2 * Real.sqrt pM * Real.sqrt (1 / 2) ≤ 2 * Real.sqrt pM * Real.sqrt (1 - pM) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
        have hsin2_pos : 0 < Real.sin (2 * θ) := lt_of_lt_of_le (by positivity) hsin2
        have hinv_le : 1 / Real.sin (2 * θ) ≤ (m : ℝ) := by
          calc 1 / Real.sin (2 * θ)
              ≤ 1 / Real.sqrt (2 * pM) := one_div_le_one_div_of_le (by positivity) hsin2
            _ ≤ 1 / Real.sqrt ε := by
                refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
            _ ≤ (m : ℝ) := Nat.le_ceil _
        have havg_exact := avg_sin_sq_odd_ge_quarter hsin2_pos hinv_le
        have havg_ge : 3 / 16 ≤ (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k := by
          have hsum_ge : ∑ k ∈ range m, (Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 - 1 / 16) ≤
              ∑ k ∈ range m, mnrsMarkedProb P π M L r k := by
            refine sum_le_sum fun k hk => ?_
            have hcl := hprob_close k (mem_range.mp hk)
            linarith [(abs_le.mp hcl).1]
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_ge
          have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
          have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_pos_r.ne', one_mul] at hmul
          linarith
        rw [hp0_eq]
        nlinarith
    have hexp_13 : (13 / 16 : ℝ) ≤ Real.exp (-1 / 6) := by
      linarith [Real.add_one_le_exp (-1 / 6)]
    have hprod_nn : 0 ≤ (1 - mnrsMarkedProb P π M L r 0) *
        (1 - (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k) :=
      mul_nonneg (by linarith [hprob_le1 0]) (by linarith)
    calc ((1 - mnrsMarkedProb P π M L r 0) *
            (1 - (m : ℝ)⁻¹ * ∑ k ∈ range m, mnrsMarkedProb P π M L r k)) ^ R
        ≤ (Real.exp (-1 / 6)) ^ R := pow_le_pow_left₀ hprod_nn (hsweep.trans hexp_13) R
      _ = Real.exp (-(R : ℝ) / 6) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / η)) := by
          apply Real.exp_le_exp.mpr
          have hR : 6 * Real.log (1 / η) ≤ (R : ℝ) := Nat.le_ceil _
          linarith
      _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end MNRS

end Papers.arxiv_2510_15529
