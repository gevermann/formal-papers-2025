module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.ExponentialPrecision
public import Papers.arxiv_2501_18928.ImpossibilityTwoParty
public import Papers.arxiv_2501_18928.LagrangeExtrapolation
public import Papers.arxiv_2501_18928.NoGo
public import Papers.arxiv_2501_18928.ProductTVD
public import Papers.arxiv_2501_18928.QFSSScheme

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2501.18928`)

This module constructs explicit, non-degenerate intended-domain witnesses jointly inhabiting all
hypotheses of the main theorems formalized for `arXiv:2501.18928`:

* `witness_theorem1_one_secret_sharing`: nontrivial 2-qubit, 2-gate, 9-party Cayley-path QFSS
  scheme with exponentially small `Δ`, exponentially large denominator cutoff `B`, and
  super-polynomially large measurement count `ℓ`, satisfying `QFSSScheme.IsStatQFSS S 1 (1 / 10)`.
* `witness_theorem2_and_lemma5`: distinct 2-qubit, 2-gate circuits `B ≠ C` instantiating
  `prop2_statistical_distance`, `theorem2_no_go_repaired`, and `lemma5_tvd_joint_eq_one`.
* `witness_corollaries_1_2_3`: concrete instantiations of `corollary1_not_qfss_of_inv_poly_delta`,
  `lemma3_exponential_precision`, `corollary2_not_qfss_of_poly_ell`, and
  `corollary3_impossibility_two_party`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

section Witnesses

/-- **Joint non-vacuity witness for Theorem 1 (`theorem1_one_secret_sharing`)**:
a concrete 2-qubit, 2-gate, 9-party Cayley-path QFSS scheme (with `polyDegree = 8`, `p = 9`,
`η = 1 / 10`, `Δ(λ) = (1 / 20) * (1 / 2)^λ`, `B(λ) = 2^(4 λ)`, and `ℓ(λ)` chosen to drive the
Hoeffding error below `18 * exp (-λ)`) satisfies all hypotheses of Theorem 1 and hence
`IsStatQFSS S 1 (1 / 10)`. -/
theorem witness_theorem1_one_secret_sharing :
    ∃ (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
      (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
      (Δ : ℕ → ℝ) (ℓ : ℕ → ℕ),
      (∀ lam, n lam = 2 ∧ m lam = 2 ∧ p lam = 9 ∧ 0 < Δ lam ∧ 0 < ℓ lam) ∧
      (cayleyQFSSScheme n m p k hk A Δ ℓ).IsStatQFSS 1 (1 / 10) := by
  let n : ℕ → ℕ := fun _ ↦ 2
  let m : ℕ → ℕ := fun _ ↦ 2
  let p : ℕ → ℕ := fun _ ↦ 9
  let A : ∀ lam, CircuitArchitecture (n lam) (m lam) := fun _ ↦ oneQubitLayerArch 2
  have hdeg : ∀ lam, ArchCircuit.polyDegree (A lam) = 8 := fun _ ↦ by
    simp [ArchCircuit.polyDegree_eq_two_mul_sum, A, m, oneQubitLayerArch_arity]
  have hp : ∀ lam, ArchCircuit.polyDegree (A lam) + 1 ≤ p lam := fun lam ↦ by
    rw [hdeg lam]
  let Δ : ℕ → ℝ≥0 := fun lam ↦ (1 / 20 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ lam
  let B : ℕ → ℝ := fun lam ↦ (2 : ℝ) ^ (4 * lam)
  let α : ℕ → ℝ := fun lam ↦
    (1 / 10 : ℝ) * ((ArchCircuit.polyDegree (A lam)).factorial : ℝ) *
      (Δ lam : ℝ) ^ ArchCircuit.polyDegree (A lam) /
      ((2 : ℝ) ^ ArchCircuit.polyDegree (A lam) * (B lam) ^ m lam)
  let ℓ : ℕ → ℕ := fun lam ↦ Nat.ceil ((lam : ℝ) / (2 * (α lam) ^ 2)) + 1
  have hΔ_pos : ∀ lam, 0 < (Δ lam : ℝ) := fun lam ↦ by
    dsimp [Δ]; positivity
  have hB_ge : ∀ lam, 1 ≤ B lam := fun lam ↦ by
    dsimp [B]; exact one_le_pow₀ (by norm_num)
  have hα_pos : ∀ lam, 0 < α lam := fun lam ↦ by
    dsimp [α]
    have hfac : (0 : ℝ) < ((ArchCircuit.polyDegree (A lam)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hΔp : 0 < (Δ lam : ℝ) ^ ArchCircuit.polyDegree (A lam) := pow_pos (hΔ_pos lam) _
    have hBp : 0 < (B lam) ^ m lam := pow_pos (lt_of_lt_of_le zero_lt_one (hB_ge lam)) _
    positivity
  have hℓ_pos : ∀ lam, 0 < ℓ lam := fun lam ↦ Nat.succ_pos _
  have hm_poly : Cslib.PolynomiallyBounded m :=
    ⟨1, Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ by simpa [m] using hk⟩⟩
  have hp_poly : Cslib.PolynomiallyBounded p :=
    ⟨1, Filter.eventually_atTop.mpr ⟨9, fun k hk ↦ by simpa [p] using hk⟩⟩
  have hgeom2 : Cslib.Crypto.Negligible (fun lam ↦ (1 / 2 : ℝ≥0) ^ lam) :=
    Cslib.Crypto.negligible_geometric (by norm_num)
  have hΔ_negl : Cslib.Crypto.Negligible Δ := negligible_const_mul hgeom2
  have hΔ_half : ∀ lam, (p lam : ℝ) * (Δ lam : ℝ) ≤ 1 / 2 := fun lam ↦ by
    dsimp [p, Δ]
    have hpow : ((1 / 2 : ℝ) ^ lam) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hB_tail : Cslib.Crypto.Negligible fun lam ↦
      Real.toNNReal ((m lam : ℝ) * (2 ^ 1 : ℝ) / (B lam) ^ (1 / (2 * (2 ^ 1 : ℝ)))) := by
    have hle : ∀ lam, Real.toNNReal ((m lam : ℝ) * (2 ^ 1 : ℝ) /
          (B lam) ^ (1 / (2 * (2 ^ 1 : ℝ)))) ≤ (4 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ lam) := by
      intro lam
      rw [← NNReal.coe_le_coe]
      have hBrpow : (B lam) ^ (1 / (2 * (2 ^ 1 : ℝ))) = (2 : ℝ) ^ lam := by
        dsimp [B]
        rw [← Real.rpow_natCast (2 : ℝ) (4 * lam), ← Real.rpow_mul (by norm_num)]
        have hexp : ((4 * lam : ℕ) : ℝ) * (1 / (2 * (2 ^ 1 : ℝ))) = (lam : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [hBrpow]
      have hnonneg : 0 ≤ (m lam : ℝ) * (2 ^ 1 : ℝ) / (2 : ℝ) ^ lam := by positivity
      rw [Real.coe_toNNReal _ hnonneg]
      dsimp [m]
      rw [one_div, inv_pow, div_eq_mul_inv]
      ring_nf
      exact le_rfl
    exact Cslib.Crypto.negligible_of_le (negligible_const_mul hgeom2) hle
  have hHoeff_tail : Cslib.Crypto.Negligible fun lam ↦
      Real.toNNReal (2 * (p lam : ℝ) * Real.exp
        (-2 * (ℓ lam : ℝ) *
          ((1 / 10 : ℝ) * ((ArchCircuit.polyDegree (A lam)).factorial : ℝ) *
            (Δ lam : ℝ) ^ ArchCircuit.polyDegree (A lam) /
            ((2 : ℝ) ^ ArchCircuit.polyDegree (A lam) * (B lam) ^ m lam)) ^ 2)) := by
    let eInv : ℝ≥0 := ⟨Real.exp (-1), (Real.exp_pos _).le⟩
    have heInv_lt : eInv < 1 := by
      change Real.exp (-1) < 1; exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom_e : Cslib.Crypto.Negligible (fun lam ↦ eInv ^ lam) :=
      Cslib.Crypto.negligible_geometric heInv_lt
    have hle : ∀ lam, Real.toNNReal (2 * (p lam : ℝ) * Real.exp
          (-2 * (ℓ lam : ℝ) * (α lam) ^ 2)) ≤ (18 : ℝ≥0) * eInv ^ lam := by
      intro lam
      rw [← NNReal.coe_le_coe]
      rw [Real.coe_toNNReal _ (by positivity)]
      have hℓ_ge : (lam : ℝ) / (2 * (α lam) ^ 2) ≤ (ℓ lam : ℝ) := by
        dsimp [ℓ]; push_cast; linarith [Nat.le_ceil ((lam : ℝ) / (2 * (α lam) ^ 2))]
      have hexp_le : -2 * (ℓ lam : ℝ) * (α lam) ^ 2 ≤ -(lam : ℝ) := by
        have hpos : 0 < 2 * (α lam) ^ 2 := by positivity [hα_pos lam]
        have hmul := mul_le_mul_of_nonneg_right hℓ_ge hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
      have hpow_e : (eInv : ℝ) ^ lam = Real.exp (-(lam : ℝ)) := by
        change (Real.exp (-1)) ^ lam = Real.exp (-(lam : ℝ))
        rw [← Real.exp_nat_mul]
        congr 1; ring
      push_cast
      rw [hpow_e]
      dsimp [p]
      have hexp_mono := Real.exp_le_exp.mpr hexp_le
      nlinarith
    exact Cslib.Crypto.negligible_of_le (negligible_const_mul hgeom_e) hle
  refine ⟨n, m, p, fun lam ↦ ArchCircuit.polyDegree (A lam) + 1, hp, A,
    fun lam ↦ (Δ lam : ℝ), ℓ, fun lam ↦ ⟨rfl, rfl, rfl, hΔ_pos lam, hℓ_pos lam⟩, ?_⟩
  exact theorem1_one_secret_sharing n m p 1 A (fun _ _ ↦ le_rfl) hm_poly hp_poly hp
    Δ hΔ_pos hΔ_negl hΔ_half B hB_ge ℓ hℓ_pos (by norm_num) hB_tail hHoeff_tail

/-- **Joint non-vacuity witness for Proposition 2, Theorem 2 (repair), and Lemma 5**:
on the concrete 2-qubit, 2-gate architecture `oneQubitLayerArch 2`, two distinct circuits
`B ≠ C` satisfy Proposition 2, the repaired Theorem 2 bounds (`O(m δ)`, `O(√m δ)`, `Ω(δ)`),
and exact unit statistical distance `statDist (B.jointCayleyLaw θs) (C.jointCayleyLaw θs) = 1`
on 3 distinct positive nodes. -/
theorem witness_theorem2_and_lemma5 :
    ∃ (A : CircuitArchitecture 2 2) (B C : ArchCircuit A) (c δ₀ : ℝ),
      B ≠ C ∧ 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      (∀ δ, 0 < δ → δ ≤ δ₀ → c * δ ≤ statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ))) ∧
      statDist (B.jointCayleyLaw ![1 / 2, 1 / 3, 1 / 4])
        (C.jointCayleyLaw ![1 / 2, 1 / 3, 1 / 4]) = 1 := by
  let A : CircuitArchitecture 2 2 := oneQubitLayerArch 2
  let negOne : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
    ⟨-(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
        Matrix.one_mul]⟩
  let B : ArchCircuit A := fun _ ↦ 1
  let C : ArchCircuit A := fun j ↦ if j.1 = 0 then negOne else 1
  have hBC : B ≠ C := by
    intro h
    have h0 : (1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) = negOne := congrFun h 0
    have h1 := congrArg (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
      U.val (fun _ ↦ false) (fun _ ↦ false)) h0
    simp only [OneMemClass.coe_one, Matrix.one_apply_eq, negOne, Matrix.neg_apply] at h1
    norm_num at h1
  obtain ⟨_, _, c, hc, δ₀, hδ₀, hδ₀_half, hlb⟩ :=
    theorem2_no_go_repaired (r := 1) (fun _ ↦ le_rfl) hBC
  have hlem5 : statDist (B.jointCayleyLaw ![1 / 2, 1 / 3, 1 / 4])
      (C.jointCayleyLaw ![1 / 2, 1 / 3, 1 / 4]) = 1 :=
    lemma5_tvd_joint_eq_one hBC ![1 / 2, 1 / 3, 1 / 4] 0 1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨A, B, C, c, δ₀, hBC, hc, hδ₀, hδ₀_half, hlb, hlem5⟩

/-- **Joint non-vacuity witness for Corollaries 1, 2, 3 and Lemma 3**:
explicit concrete parameters demonstrating non-vacuity of all four negative results. -/
theorem witness_corollaries_1_2_3 :
    let p : ℕ → ℕ := fun _ ↦ 2
    let hk : ∀ lam, p lam ≤ p lam := fun _ ↦ le_rfl
    let ℓ : ℕ → ℕ := fun lam ↦ lam + 1
    let Δ_poly : ℕ → ℝ≥0 := fun lam ↦ (1 / 4 : ℝ≥0) * ((lam + 1 : ℕ) : ℝ≥0)⁻¹
    let Δ_const : ℕ → ℝ := fun _ ↦ 1 / 10
    (¬ (cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p p hk oneQubitLayerArch
        (fun lam ↦ (Δ_poly lam : ℝ)) ℓ).StatisticallySecure 1) ∧
    (¬ (cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p p hk oneQubitLayerArch
        (fun lam ↦ (Δ_poly lam : ℝ)) ℓ).IsStatQFSS 1 (1 / 2)) ∧
    (¬ (cayleyQFSSScheme (fun _ ↦ 2) (fun _ ↦ 2) p p hk (fun _ ↦ oneQubitLayerArch 2)
        Δ_const ℓ).StatisticallySecure 2) := by
  intro p hk ℓ Δ_poly Δ_const
  have hp_pos : ∀ lam, 0 < p lam := fun _ ↦ by norm_num [p]
  have hp_poly : Cslib.PolynomiallyBounded p :=
    ⟨1, Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ by simpa [p] using hk⟩⟩
  have hℓ_poly : Cslib.PolynomiallyBounded ℓ :=
    ⟨2, Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ by dsimp [ℓ]; nlinarith⟩⟩
  have hΔ_half : ∀ lam, (p lam : ℝ) * (Δ_poly lam : ℝ) ≤ 1 / 2 := fun lam ↦ by
    dsimp [p, Δ_poly]
    push_cast
    have h1 : (1 : ℝ) ≤ (lam : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) lam]
    have hinv : ((lam : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    nlinarith
  have hΔ_le : ∀ lam, (Δ_poly lam : ℝ) ≤ 1 / 2 := fun lam ↦ by
    have := hΔ_half lam; dsimp [p] at this; linarith
  have hΔ_not_negl : ¬ Cslib.Crypto.Negligible Δ_poly := by
    intro hnegl
    have hlin : Cslib.PolynomiallyBounded (fun lam ↦ 4 * (lam + 1)) :=
      ⟨2, Filter.eventually_atTop.mpr ⟨5, fun k hk ↦ by nlinarith⟩⟩
    have h1_negl : Cslib.Crypto.Negligible (fun _ : ℕ ↦ (1 : ℝ≥0)) := by
      refine Cslib.Crypto.negligible_of_le (hnegl.polynomiallyBounded_mul hlin) fun lam ↦ ?_
      rw [← NNReal.coe_le_coe]
      dsimp [Δ_poly]
      push_cast
      have hpos : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
      exact le_rfl
    exact Cslib.Crypto.not_negligible_const one_ne_zero h1_negl
  refine ⟨?_, ?_, ?_⟩
  · exact corollary1_not_qfss_of_inv_poly_delta (fun lam ↦ lam) (fun lam ↦ lam) p p hk 1
      oneQubitLayerArch ⟨1, fun lam hlam ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one hlam⟩
      (fun _ _ ↦ le_rfl) hp_pos Δ_poly hΔ_le hΔ_not_negl ℓ
  · exact corollary2_not_qfss_of_poly_ell p p hk hp_pos hp_poly ℓ hℓ_poly Δ_poly hΔ_half
      (by norm_num)
  · exact corollary3_impossibility_two_party (fun _ ↦ 2) (fun _ ↦ 2) p p hk
      (fun _ ↦ oneQubitLayerArch 2) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
      Δ_const (fun _ ↦ by norm_num [Δ_const]) (fun _ ↦ by norm_num [Δ_const]) ℓ

end Witnesses

end Papers.arxiv_2501_18928
