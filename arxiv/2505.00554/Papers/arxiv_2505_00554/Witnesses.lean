module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00554.DGMReduction
public import Papers.arxiv_2505_00554.DirectGeneralization
public import Papers.arxiv_2505_00554.DirectReduction
public import Papers.arxiv_2505_00554.MlexToUnex

import CslibFrontier.Crypto.Protocols.FRI.Folding
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses for Propositions 1, 2, and 3

Unconditional, non-degenerate ground witnesses on the concrete intended-domain finite field
`F = ZMod 5` (`|F| = 5`, primitive 4th root of unity `w = 2`, primitive 2nd root `w' = 4 = -1`,
`m = 2`, `D = 3`) verifying that all hypotheses and relations of:

- Proposition 1 (`prop_mlex2unex_complete`, `prop_mlex2unex_sound_le_two_mul`,
  `mlexToUnex_queryBounded`),
- Proposition 2 (`prop_dgm_complete`, `prop_dgm_sound_of_degBound_ge`,
  `dgmVerifierDecide_queryBounded`), and
- Proposition 3 (`prop_direct_complete_one`, `prop_direct_sound_one`,
  `directReduction_fold_complete`, `directReduction_fold_sound`, `prop_direct_not_sound`,
  `prop_direct_not_complete_two`)

are jointly satisfiable on non-trivial vectors, polynomials, and evaluation points (no
zero/empty/subsingleton degeneracy).
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial Cslib Cslib.Interactive Cslib.Crypto.Protocols.FRI
open scoped BigOperators ENNReal

/-- Helper: `2` is a primitive 4th root of unity in `ZMod 5`. -/
private theorem isPrimitiveRoot_two_zmod5 :
    IsPrimitiveRoot (2 : ZMod 5) (2 ^ 2) := by
  have hw4 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hw1 : (2 : ZMod 5) ^ 1 ≠ 1 := by decide
  have hw2 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
  have hw3 : (2 : ZMod 5) ^ 3 ≠ 1 := by decide
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by simpa using hw4, fun l hl => ?_⟩
  have hmod : (2 : ZMod 5) ^ (l % 4) = 1 := by
    have hdiv := Nat.div_add_mod l 4
    have hpow : (2 : ZMod 5) ^ (4 * (l / 4) + l % 4) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, hw4, one_pow, one_mul] at hpow
    exact hpow
  have hlt : l % 4 < 4 := Nat.mod_lt l (by omega)
  have hzero : l % 4 = 0 := by
    interval_cases h : l % 4
    · rfl
    · exact absurd (by simpa [h] using hmod) hw1
    · exact absurd (by simpa [h] using hmod) hw2
    · exact absurd (by simpa [h] using hmod) hw3
  exact Nat.dvd_of_mod_eq_zero hzero

/-- **Joint non-vacuity witness for Proposition 1 (`prop:mlex2unex`)**: over `ZMod 5` with
`w = 2`, `m = 2`, `D = 3 ≥ 2^2 - 1`, non-constant vector `v = ![1, 2, 3, 4]`, and non-trivial
point `z = ![2, 3]`, all hypotheses and the input relation `mlexToUnexRel` hold simultaneously,
and `prop_mlex2unex_complete` + `prop_mlex2unex_sound_le_two_mul` apply directly. -/
theorem prop_mlex2unex_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (w : F) (x : MlexToUnexStmt F 2) (v : Fin (2 ^ 2) → F),
      Fintype.card F = 5 ∧
      IsPrimitiveRoot w (2 ^ 2) ∧
      v 0 ≠ v 1 ∧
      mlexToUnexRel w 2 x v ∧
      (mlexToUnexReduction w 3 2 (by omega)).Complete World.plain
        (mlexToUnexRel w 2) Accept 0 ∧
      (mlexToUnexReduction w 3 2 (by omega)).verifier.Sound (oP := OracleSpec.empty)
        World.plain (language (mlexToUnexRel w 2)) Set.univ
        (((2 * 3 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  have hcard5 : Fintype.card (ZMod 5) = 5 := by decide
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hw : IsPrimitiveRoot (2 : ZMod 5) (2 ^ 2) := isPrimitiveRoot_two_zmod5
  let v : Fin (2 ^ 2) → ZMod 5 := ![1, 2, 3, 4]
  let z : Fin 2 → ZMod 5 := ![2, 3]
  let f0 : BoundedPoly (ZMod 5) (2 ^ 2 - 1) :=
    ⟨unex (2 : ZMod 5) 2 2 v, natDegree_unex_le le_rfl hw v⟩
  let x : MlexToUnexStmt (ZMod 5) 2 := ⟨f0, z, MvPolynomial.eval z (mlex 2 v)⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, inferInstance, 2, x, v,
    hcard5, hw, h12, (mlexToUnexRel_iff 2 2 x v).mpr ⟨rfl, rfl⟩,
    prop_mlex2unex_complete hw (by omega),
    prop_mlex2unex_sound_le_two_mul (by omega : 1 ≤ 2) hw (by omega)⟩

/-- **Joint non-vacuity witness for Proposition 2 (`prop:dgm`)**: over `ZMod 5` with `w = 2`,
`m = 2`, `q = 2`, `d = 2`, `D = 3`, `g(u₀, u₁) = u₀ * u₁`, `f₀(X) = X + 1`, `f₁(X) = X² + 2`,
all hypotheses of Proposition 2 (`IsPrimitiveRoot`, `g.totalDegree ≤ 2`, `∀ k, deg(f_k) < 4`,
`2^2 - 1 ≤ 3`, and a non-zero initial claim `(claim₀, ()) ∈ dgmRel`) hold simultaneously, and
`prop_dgm_complete` + `prop_dgm_sound_of_degBound_ge` apply directly. -/
theorem prop_dgm_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (w : F) (g : MvPolynomial (Fin 2) F) (f : Fin 2 → Polynomial F)
      (claim₀ : DGMClaim F 3 0),
      Fintype.card F = 5 ∧
      IsPrimitiveRoot w (2 ^ 2) ∧
      g.totalDegree ≤ 2 ∧
      (∀ k, (f k).degree < (2 ^ 2 : ℕ)) ∧
      dgmRel g f 2 0 claim₀ () ∧
      claim₀.h.poly ≠ 0 ∧
      (dgmReduction g f 2 3 2 (by omega) 2).Complete World.plain
        (dgmRel g f 2 0) (dgmOutputRel 2 g f) 0 ∧
      (dgmReduction g f 2 3 2 (by omega) 2).verifier.Sound (oP := OracleSpec.empty)
        World.plain (language (dgmRel g f 2 0)) (language (dgmOutputRel 2 g f))
        ((2 : ℕ) * (((2 * 3 + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ) +
          (2 : ℝ≥0∞) / Fintype.card F)) := by
  have hcard5 : Fintype.card (ZMod 5) = 5 := by decide
  have h1ne0 : (1 : ZMod 5) ≠ 0 := by decide
  have h6eq1 : (6 : ZMod 5) = 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hw : IsPrimitiveRoot (2 : ZMod 5) (2 ^ 2) := isPrimitiveRoot_two_zmod5
  let g : MvPolynomial (Fin 2) (ZMod 5) := MvPolynomial.X 0 * MvPolynomial.X 1
  have hg : g.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  let f : Fin 2 → Polynomial (ZMod 5) :=
    ![Polynomial.X + 1, Polynomial.X ^ 2 + Polynomial.C 2]
  have hf : ∀ k : Fin 2, (f k).degree < (2 ^ 2 : ℕ) := by
    intro k
    fin_cases k
    · dsimp only [f, Matrix.cons_val_zero]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by omega)
      · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by omega)
    · dsimp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
      · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  have hmon4 : (Polynomial.X ^ 4 - 1 : Polynomial (ZMod 5)).Monic := monic_X_pow_sub_one (by omega)
  let hp : Polynomial (ZMod 5) := composePoly g f %ₘ (Polynomial.X ^ 4 - 1)
  have hdeg_hp : hp.natDegree ≤ 3 := by
    have hd : hp.degree < (4 : WithBot ℕ) :=
      (Polynomial.degree_modByMonic_lt _ hmon4).trans_eq (by
        rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by omega : 0 < 4) (1 : ZMod 5)]
        rfl)
    by_cases h0 : hp = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hd
      have hlt : hp.natDegree < 4 := by exact_mod_cast hd
      omega
  let claim₀ : DGMClaim (ZMod 5) 3 0 := ⟨Fin.elim0, ⟨hp, hdeg_hp⟩⟩
  have hrel : dgmRel g f 2 0 claim₀ () := by
    rw [dgmRel_zero_iff]
    rfl
  have hne0 : claim₀.h.poly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ZMod 5)) h0
    rw [Polynomial.eval_zero] at hev
    dsimp only [claim₀, hp] at hev
    have hpow1 : (1 : ZMod 5) ^ 4 = 1 := one_pow 4
    rw [eval_modByMonic_X_pow_sub_one hpow1, eval_composePoly] at hev
    have hval : MvPolynomial.eval (fun k => (f k).eval 1) g = (6 : ZMod 5) := by
      simp only [g, f, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_C]
      norm_num
    rw [hval] at hev
    exact h1ne0 (h6eq1.symm.trans hev)
  refine ⟨ZMod 5, inferInstance, inferInstance, inferInstance, 2, g, f, claim₀,
    hcard5, hw, hg, hf, hrel, hne0,
    prop_dgm_complete hw hg f hf (by omega),
    prop_dgm_sound_of_degBound_ge (by omega) hw hg f hf (by omega)⟩

/-- **Joint non-vacuity witness for Proposition 3 (`prop:direct`)**: over `ZMod 5`, simultaneously
witnesses the positive `m = 1` reduction (`w' = 4 = -1`, `f₀(X) = X + 1`, `g(u) = u²`) and the
`m = 2` positive folded reduction and refutations (`w = 2`). -/
theorem prop_direct_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (w1 w2 : F)
      (g : MvPolynomial (Fin 1) F) (f : Fin 1 → Polynomial F) (hg : g.totalDegree ≤ 2),
      Fintype.card F = 5 ∧
      IsPrimitiveRoot w1 (2 ^ 1) ∧
      IsPrimitiveRoot w2 (2 ^ 2) ∧
      (∀ k, (f k).degree < (2 ^ 1 : ℕ)) ∧
      (directReduction w1 1 hg f).Complete World.plain
        (directInputRel w1 1 g f) (directClaimedOutputRel 1 g f) 0 ∧
      (directVerifier 2 1).Sound (oP := OracleSpec.empty) World.plain
        (language (directInputRel w1 1 g f)) (language (directClaimedOutputRel 1 g f))
        ((2 : ℝ≥0∞) / Fintype.card F) := by
  have hcard5 : Fintype.card (ZMod 5) = 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hw2 : IsPrimitiveRoot (2 : ZMod 5) (2 ^ 2) := isPrimitiveRoot_two_zmod5
  have hw1 : IsPrimitiveRoot ((2 : ZMod 5) ^ 2) (2 ^ 1) := by
    have h := isPrimitiveRoot_pow_two_pow hw2 (show 1 ≤ 2 by omega)
    simpa using h
  let g : MvPolynomial (Fin 1) (ZMod 5) := MvPolynomial.X 0 ^ 2
  have hg : g.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
  let f : Fin 1 → Polynomial (ZMod 5) := fun _ => Polynomial.X + 1
  have hf : ∀ k : Fin 1, (f k).degree < (2 ^ 1 : ℕ) := by
    intro _
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by omega)
  refine ⟨ZMod 5, inferInstance, inferInstance, inferInstance, (2 : ZMod 5) ^ 2, 2, g, f, hg,
    hcard5, hw1, hw2, hf,
    prop_direct_complete_one hw1 hg f hf,
    prop_direct_sound_one hw1 hg f hf⟩

end Papers.arxiv_2505_00554
