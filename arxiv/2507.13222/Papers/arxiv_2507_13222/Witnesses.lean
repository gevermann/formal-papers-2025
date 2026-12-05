module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.NPHardness
public import Papers.arxiv_2507_13222.OnlineLearning
public import Papers.arxiv_2507_13222.UniformDistribution

import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Concrete intended-domain witnesses confirming non-vacuity of the main definitions, structures, and
headline theorems of `arXiv:2507.13222`:

* `witness_justesenECC_nontrivial`: `justesenECC` (`EfficientBinaryECC`) encodes a non-constant
  4-bit message into a 128-bit codeword containing `true` and uniquely decodes it back.
* `witness_thm_NP_formal_quadratic`: instantiates `thm_NP_formal` and `thm_NP_formal_collapse`'s
  padding hypotheses on the superlinear polynomial growth function `quadGrowth n = n ^ 2 + n` at
  `n = 2` (`quadGrowth 2 = 6`), exhibiting at least two distinct concepts, `vcDim = 1`,
  `NTIME`-enumerability, small-sample and large-sample PAC learners, and decision-tree bounds.
* `witness_thm_uniform_quadratic`: instantiates `thm_uniform` on `quadGrowth` at `n = 2`.
* `witness_thm_online_quadratic`: instantiates `thm_online` on `quadGrowth` at `n = 2`, witnessing
  `optimalMistakeBound = littlestoneDim = 1` together with 1-mistake, sorted binary-search, and
  `MultiTapeTM` sparse online learners.
* `witness_taggedSAT_nontrivial`: exhibits a concrete 2-variable, 2-clause satisfiable CNF formula
  in `Cslib.Complexity.SAT` whose tagged encoding belongs to `taggedSAT`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.MachineLearning
open Cslib.MachineLearning.OnlineLearning.MistakeBound
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Superlinear polynomial `p(X) = X ^ 2 + X`. -/
@[expose] noncomputable def quadPoly : Polynomial ℕ :=
  Polynomial.X ^ 2 + Polynomial.X

/-- Concrete superlinear polynomial growth function `p(n) = n ^ 2 + n` (`p 2 = 6`, `p 3 = 12`). -/
@[expose] def quadGrowth (n : ℕ) : ℕ := n ^ 2 + n

theorem quadGrowth_eq_eval (n : ℕ) : quadGrowth n = quadPoly.eval n := by
  simp [quadGrowth, quadPoly]

theorem le_quadGrowth (n : ℕ) : n ≤ quadGrowth n := by
  unfold quadGrowth; omega

theorem monotone_quadGrowth : Monotone quadGrowth := fun a b h => by
  unfold quadGrowth
  exact Nat.add_le_add (Nat.pow_le_pow_left h 2) h

theorem timeConstructible_quadGrowth : TimeConstructible quadGrowth := by
  have h := timeConstructible_polynomial_eval (q := quadPoly) fun n => by
    rw [← quadGrowth_eq_eval]; exact le_quadGrowth n
  have heq : quadPoly.eval = quadGrowth := funext fun n => (quadGrowth_eq_eval n).symm
  rwa [heq] at h

theorem pad_quadGrowth :
    ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (quadGrowth n + 1) ≤ quadGrowth (c * n + c) := by
  have h := (polynomial_pad_and_stretch (q := quadPoly) fun n => by
    rw [← quadGrowth_eq_eval]; exact le_quadGrowth n).1
  simpa only [← quadGrowth_eq_eval] using h

/-- Non-degenerate witness for `EfficientBinaryECC` (`justesenECC`): encodes a non-constant 4-bit
message `[true, false, true, false]` to a codeword of length `justesenECC.rateConst * 4` containing
`true` and uniquely decodes it back to the original message. -/
theorem witness_justesenECC_nontrivial :
    let msg : List Bool := [true, false, true, false]
    0 < justesenECC.rateConst ∧
    0 < justesenECC.errFrac ∧
    (justesenECC.enc msg).length = justesenECC.rateConst * 4 ∧
    true ∈ justesenECC.enc msg ∧
    justesenECC.dec (justesenECC.enc msg) = msg := by
  intro msg
  refine ⟨justesenECC.rateConst_pos, justesenECC.errFrac_pos, ?_, ?_, ?_⟩
  · exact justesenECC.enc_length msg
  · exact justesenECC.exists_true_enc msg (by decide)
  · refine justesenECC.dec_correct msg (justesenECC.enc msg) (justesenECC.enc_length msg) ?_
    rw [hammingDistList_self, Nat.cast_zero]
    exact mul_nonneg justesenECC.errFrac_pos.le (by positivity)

/-- Non-degenerate joint-hypothesis witness for `thm_NP_formal` and `IsBoundedCertVerifier` on the
superlinear polynomial growth function `quadGrowth n = n ^ 2 + n` at `n = 2` (`quadGrowth 2 = 6`).
Exhibits `vcDim = 1`, two distinct concepts in `npHardClass quadGrowth 2`, `NTIME`-enumerability,
concrete `ε = 1/4, δ = 1/4` small- and large-sample `CompPACLearner`s, and decision-tree size
bounds. -/
theorem witness_thm_NP_formal_quadratic :
    let E := justesenECC
    let C := npHardClass quadGrowth
    let tU : ℕ → ℕ := fun n => (quadGrowth n + 1) * (Nat.log 2 (quadGrowth n + 1) + 1)
    IsBoundedCertVerifier encBits tU quadGrowth quadGrowth
      (taggedUniversalVerifier quadGrowth) (taggedUniversalNTIME quadGrowth) ∧
    [false, false] ∈ taggedUniversalNTIME quadGrowth ∧
    PACLearning.vcDim (C 2) = 1 ∧
    (∃ f₁ ∈ C 2, ∃ f₂ ∈ C 2, f₁ ≠ f₂) ∧
    IsNTIMEEnumerable tU quadGrowth C ∧
    (∃ (alg : CompPACLearner (certDim E quadGrowth)) (c : ℕ),
      (∀ n, alg.samples n = ⌈Real.log (1 / 4 : ℝ)⁻¹ / (1 / 4 : ℝ)⌉₊) ∧
      alg.RunsInTime (fun n => (tU n + 1) * 2 ^ (c * quadGrowth n + c)) ∧
      alg.LearnsPAC C (1 / 4) (1 / 4)) ∧
    (∃ (alg : CompPACLearner (certDim E quadGrowth)) (c : ℕ),
      (∀ n, alg.samples n ≤
        c * ⌈((quadGrowth n + 1) * Real.log 2 + Real.log (1 / 4 : ℝ)⁻¹) / (1 / 4 : ℝ)⌉₊ + c) ∧
      alg.RunsInTime (fun n =>
        (certDim E quadGrowth n + 1) *
          (⌈((quadGrowth n + 1) * Real.log 2 + Real.log (1 / 4 : ℝ)⁻¹) / (1 / 4 : ℝ)⌉₊ + 1)) ∧
      alg.LearnsPAC C (1 / 4) (1 / 4)) ∧
    (∀ f ∈ C 2, ∃ dt : DecisionTree (Fin (certDim E quadGrowth 2)) Bool,
      (∀ x, dt.eval x = f x) ∧ dt.nodeCount ≤ 2 + 2 * E.rateConst * quadGrowth 2) := by
  intro E C tU
  have hMain := thm_NP_formal timeConstructible_quadGrowth le_quadGrowth monotone_quadGrowth
  have hvc2 : PACLearning.vcDim (C 2) = 1 := hMain.1 2 (by decide)
  have htwo : ∃ f₁ ∈ C 2, ∃ f₂ ∈ C 2, f₁ ≠ f₂ := by
    have hfin : (C 2).Finite := Set.toFinite (C 2)
    have hne : (C 2).Nonempty := ⟨certConcept E (taggedUniversalVerifier quadGrowth) quadGrowth 2
      (fun _ => false), ⟨fun _ => false, rfl⟩⟩
    have hcard := (two_pow_vcDim_le_card hfin hne).2
    rw [hvc2, pow_one] at hcard
    obtain ⟨f₁, hf₁, f₂, hf₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < hfin.toFinset.card)
    exact ⟨f₁, hfin.mem_toFinset.mp hf₁, f₂, hfin.mem_toFinset.mp hf₂, hne12⟩
  have hmem2 : [false, false] ∈ taggedUniversalNTIME quadGrowth := by
    refine ⟨List.replicate (quadGrowth 2) false, by simp, ?_⟩
    exact taggedUniversalVerifier_cons_false quadGrowth [false] _
  exact ⟨taggedUniversalNTIME_mem_NTIMEWithCert timeConstructible_quadGrowth le_quadGrowth,
    hmem2, hvc2, htwo, hMain.2.1, hMain.2.2.1 (by norm_num) (by norm_num),
    hMain.2.2.2.2.2.1 (by norm_num) (by norm_num), hMain.2.2.2.2.2.2 2⟩

/-- Non-degenerate joint-hypothesis witness for `thm_uniform` on `quadGrowth n = n ^ 2 + n` at
`n = 2`, exhibiting finite `vcDim ≤ 2`, `NTIME`-enumerability, and concrete `ε = 1/4, δ = 1/4`
small-sample and linear-time large-sample PAC learners. -/
theorem witness_thm_uniform_quadratic :
    let E := justesenECC
    let U := unifHardClass quadGrowth
    let tU : ℕ → ℕ := fun n => (quadGrowth n + 1) * (Nat.log 2 (quadGrowth n + 1) + 1)
    (PACLearning.HasFiniteVCDim (U 2) ∧ PACLearning.vcDim (U 2) ≤ 2) ∧
    IsNTIMEEnumerable tU quadGrowth U ∧
    (∃ (alg : CompPACLearner (unifDim E quadGrowth)) (c : ℕ),
      (∀ n, alg.samples n = ⌈(n * Real.log 2 + Real.log (1 / 4 : ℝ)⁻¹) / (1 / 4 : ℝ)⌉₊) ∧
      alg.RunsInTime (fun n => (tU n + 1) * 2 ^ (c * quadGrowth n + c)) ∧
      alg.LearnsPAC U (1 / 4) (1 / 4)) ∧
    (∃ (alg : CompPACLearner (unifDim E quadGrowth)) (c : ℕ),
      (∀ n, alg.samples n ≤
        c * ⌈((quadGrowth n + 1) * Real.log 2 + Real.log (1 / 4 : ℝ)⁻¹) / (1 / 4 : ℝ)⌉₊ + c) ∧
      alg.RunsInTime (fun n =>
        (unifDim E quadGrowth n + 1) *
          (⌈((quadGrowth n + 1) * Real.log 2 + Real.log (1 / 4 : ℝ)⁻¹) / (1 / 4 : ℝ)⌉₊ + 1)) ∧
      alg.LearnsPAC U (1 / 4) (1 / 4)) := by
  intro E U tU
  have hUnif := thm_uniform timeConstructible_quadGrowth le_quadGrowth monotone_quadGrowth
  exact ⟨hUnif.1 2, hUnif.2.1, hUnif.2.2.1 (by norm_num) (by norm_num),
    hUnif.2.2.2.2 (by norm_num) (by norm_num)⟩

/-- Non-degenerate joint-hypothesis witness for `thm_online` on `quadGrowth n = n ^ 2 + n` at
`n = 2`, exhibiting `optimalMistakeBound = littlestoneDim = 1`, a 1-mistake `CompOnlineLearner`,
the sorted binary-search sparse online learner, and the `MultiTapeTM` sparse online learner. -/
theorem witness_thm_online_quadratic :
    let E := justesenECC
    let C := npHardClass quadGrowth
    let tU : ℕ → ℕ := fun n => (quadGrowth n + 1) * (Nat.log 2 (quadGrowth n + 1) + 1)
    (optimalMistakeBound (C 2) = 1 ∧ littlestoneDim (C 2) = 1) ∧
    (∃ (L : CompOnlineLearner (certDim E quadGrowth)) (c : ℕ),
      L.LearnsOnline C (fun _ => 1) ∧
      L.RunsInTimePerRound (fun n => (tU n + 1) * 2 ^ (c * quadGrowth n + c))) ∧
    (∃ c C_cmp : ℕ,
      mistakeBound (sortedSparseOnlineLearner (certDim E quadGrowth 2)) (C 2) ≤
        ((c * quadGrowth 2 + c : ℕ) : ℕ∞) ∧
      ∀ (h : List ((Fin (certDim E quadGrowth 2) → Bool) × Bool))
          (x : Fin (certDim E quadGrowth 2) → Bool),
        OnlineLearning.MistakeBound.Realizable (C 2) h →
        certDim E quadGrowth 2 * sortedSparseQueryComparisons (certDim E quadGrowth 2) h x ≤
          C_cmp * (2 * (Nat.log 2 (quadGrowth 2 + 1) + 1) +
            (Nat.log 2 (quadGrowth 2 + 1) + 1) ^ 2 + 1)) ∧
    (∃ L : CompOnlineLearner (certDim E quadGrowth),
      L.LearnsOnline C (fun n => E.rateConst * quadGrowth n) ∧
      L.RunsInTimePerRound (fun n => n + (certDim E quadGrowth n + 1) * (quadGrowth n + 1))) := by
  intro E C tU
  have hOn := thm_online timeConstructible_quadGrowth le_quadGrowth monotone_quadGrowth
  obtain ⟨c, C_cmp, hsort⟩ := hOn.2.2.2.2.1
  exact ⟨hOn.1 2 (by decide), hOn.2.2.1, ⟨c, C_cmp, hsort 2⟩, hOn.2.2.2.2.2⟩

/-- Non-degenerate witness for `Cslib.Complexity.SAT` and `taggedSAT`: the 2-variable, 2-clause
CNF formula `(x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)` is satisfiable and its tagged encoding lies in `taggedSAT`. -/
theorem witness_taggedSAT_nontrivial :
    let φ₀ : CNF ℕ := [[(0, true), (1, false)], [(0, false), (1, true)]]
    φ₀ ∈ Cslib.Complexity.SAT ∧ true :: encCNF φ₀ ∈ taggedSAT := by
  intro φ₀
  have hsat : φ₀ ∈ Cslib.Complexity.SAT := by
    rw [mem_SAT]
    refine ⟨fun _ => true, ?_⟩
    decide
  refine ⟨hsat, ?_⟩
  have hlen := SAT.length_vars_le φ₀
  refine ⟨false :: (φ₀.vars.map (fun _ => true) ++
      List.replicate ((encCNF φ₀).length - φ₀.vars.length) false), by simp [hlen], ?_⟩
  rw [taggedSATVerifier_cons_true]
  simp only [cnfDecoder.decode_enc, decide_true, Bool.true_and, List.tail_cons, SAT.verifier]
  have hev : φ₀.eval (fun _ => true) = true := by decide
  exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ₀ (fun _ => true) _ hv).trans
    hev

end Papers.arxiv_2507_13222
