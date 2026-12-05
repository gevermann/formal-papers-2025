module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame.MagicSquare
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2505_16457.Models
public import Papers.arxiv_2505_16457.Prelims
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.Naimark
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical and Unentangled Quantum Lower Bounds, Main Separation, and Functions (`2505.16457`)

This module formalizes Theorems 7, 8, 1, and 2 of
*Maximum Separation of Quantum Communication Complexity With and Without Shared Entanglement*
(`arXiv:2505.16457`):

## Main results

* `Papers.arxiv_2505_16457.PublicCoinTwoParty.gameWinProb_le_two_pow_mul_value`:
  transcript-guessing reduction bounding a `d`-bit public-coin classical protocol by
  `2^d · ω(G)`.
* `theorem_classical_lower_bound`: Theorem 7 (`body.tex:126-149`), `Ω(n)` classical public-coin
  lower bound for
  `magicSquare.pow n` even at success probability `2^{-o(n)}`.
* `Papers.arxiv_2505_16457.QuantumProtocol.gameWinProb_le_two_pow_two_mul_value` and
  `Papers.arxiv_2505_16457.PublicCoinQuantumProtocol.gameWinProb_le_two_pow_two_mul_value`:
  unentangled `q`-qubit interactive quantum communication reduction bounding any unentangled
  (or public-coin unentangled) protocol on a two-prover game `G` by `2^{2q} · ω(G)` (hence also
  `2^{4q} · ω(G)`).
* `theorem_lower_bound`: Theorem 8 (`body.tex:153-183`), `Ω(n)` unentangled public-coin quantum
  lower bound for
  `magicSquare.pow n` even at success probability `2^{-o(n)}`.
* `theorem_main`: Theorem 1 (`main.tex:117-119`, `body.tex:187-191`), maximum separation
  `Q^*(R_n) = 0` vs. `Q_2^{pub}(R_n) = Θ(n)`.
* `Papers.arxiv_2505_16457.theorem_function`: Theorem 2 (`main.tex:144-146`,
  `body.tex:195-213`), if a function (total or partial) has `Q^*(F) = 0`
  at error `< 1/2`, then `Q_2(F) = 0` with zero error.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset Filter
open scoped Kronecker Topology

/-! ### Convexity of game winning probability under public randomness -/

/-! ### Classical transcript-guessing reduction & Theorem 7 (`thm:classical_lower_bound`) -/

/-- A deterministic two-way protocol of depth `d` wins a two-prover game `G` with probability at
most `2^d · G.value`. -/
theorem TwoPartyProtocol.gameWinProb_le_two_pow_depth_mul_value {X Y A B : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (p : TwoPartyProtocol X Y A B) :
    G.answersWinProb (fun x y => PMF.pure (p.run x y)) ≤ (2 : ℝ) ^ p.depth * G.value := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  induction p with
  | output f g =>
    simp only [TwoPartyProtocol.run_output, TwoPartyProtocol.depth_output, pow_zero, one_mul]
    rw [TwoProverGame.answersWinProb_pure]
    exact G.winProb_le_value f g
  | alice s p₀ p₁ ih₀ ih₁ =>
    have hsplit :
        G.answersWinProb (fun x y => PMF.pure ((TwoPartyProtocol.alice s p₀ p₁).run x y)) ≤
        G.answersWinProb (fun x y => PMF.pure (p₀.run x y)) +
          G.answersWinProb (fun x y => PMF.pure (p₁.run x y)) := by
      simp only [TwoProverGame.answersWinProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simp only [TwoPartyProtocol.run_alice]
      cases s x
      · simp only [Bool.cond_false, le_add_iff_nonneg_right]
        exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs <;> positivity
      · simp only [Bool.cond_true, le_add_iff_nonneg_left]
        exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs <;> positivity
    have hv : 0 ≤ G.value := G.value_nonneg
    have h0 : (2 : ℝ) ^ p₀.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h1 : (2 : ℝ) ^ p₁.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    calc G.answersWinProb (fun x y => PMF.pure ((TwoPartyProtocol.alice s p₀ p₁).run x y))
        ≤ (2 : ℝ) ^ p₀.depth * G.value + (2 : ℝ) ^ p₁.depth * G.value :=
          hsplit.trans (add_le_add ih₀ ih₁)
      _ ≤ (2 : ℝ) ^ max p₀.depth p₁.depth * G.value +
            (2 : ℝ) ^ max p₀.depth p₁.depth * G.value :=
          add_le_add (mul_le_mul_of_nonneg_right h0 hv) (mul_le_mul_of_nonneg_right h1 hv)
      _ = (2 : ℝ) ^ (TwoPartyProtocol.alice s p₀ p₁).depth * G.value := by
          simp only [TwoPartyProtocol.depth_alice, pow_succ]; ring
  | bob s p₀ p₁ ih₀ ih₁ =>
    have hsplit : G.answersWinProb (fun x y => PMF.pure ((TwoPartyProtocol.bob s p₀ p₁).run x y)) ≤
        G.answersWinProb (fun x y => PMF.pure (p₀.run x y)) +
          G.answersWinProb (fun x y => PMF.pure (p₁.run x y)) := by
      simp only [TwoProverGame.answersWinProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simp only [TwoPartyProtocol.run_bob]
      cases s y
      · simp only [Bool.cond_false, le_add_iff_nonneg_right]
        exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs <;> positivity
      · simp only [Bool.cond_true, le_add_iff_nonneg_left]
        exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs <;> positivity
    have hv : 0 ≤ G.value := G.value_nonneg
    have h0 : (2 : ℝ) ^ p₀.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h1 : (2 : ℝ) ^ p₁.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    calc G.answersWinProb (fun x y => PMF.pure ((TwoPartyProtocol.bob s p₀ p₁).run x y))
        ≤ (2 : ℝ) ^ p₀.depth * G.value + (2 : ℝ) ^ p₁.depth * G.value :=
          hsplit.trans (add_le_add ih₀ ih₁)
      _ ≤ (2 : ℝ) ^ max p₀.depth p₁.depth * G.value +
            (2 : ℝ) ^ max p₀.depth p₁.depth * G.value :=
          add_le_add (mul_le_mul_of_nonneg_right h0 hv) (mul_le_mul_of_nonneg_right h1 hv)
      _ = (2 : ℝ) ^ (TwoPartyProtocol.bob s p₀ p₁).depth * G.value := by
          simp only [TwoPartyProtocol.depth_bob, pow_succ]; ring

/-- Any public-coin classical two-way protocol of depth at most `d` wins a two-prover game `G`
with probability at most `2^d · G.value` (`body.tex:130-149`). -/
theorem PublicCoinTwoParty.gameWinProb_le_two_pow_mul_value {X Y A B : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) {μ : PublicCoinTwoParty X Y A B} {d : ℕ}
    (hd : μ.depth ≤ d) : μ.gameWinProb G ≤ (2 : ℝ) ^ d * G.value := by
  refine PublicCoinTwoParty.gameWinProb_le_of_forall
    (mul_nonneg (by positivity) G.value_nonneg) fun p hp => ?_
  have hpd : p.depth ≤ d := Nat.cast_le.mp ((PublicCoinTwoParty.depth_le_depth hp).trans hd)
  exact (p.gameWinProb_le_two_pow_depth_mul_value G).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpd) G.value_nonneg)

/-- **Theorem 7** (quantitative decay, `body.tex:126-149`):
any public-coin classical two-way protocol for `magicSquare.pow n` communicating at most `d` bits
has winning probability at most `2^{d - c n}` where `c = magicSquareDecayConst > 0`. -/
theorem theorem_classical_lower_bound_decay (n d : ℕ)
    (μ : PublicCoinTwoParty (Fin n → Fin 3) (Fin n → Fin 3)
      (Fin n → Bool × Bool × Bool) (Fin n → Bool × Bool × Bool))
    (hd : μ.depth ≤ d) :
    μ.gameWinProb (TwoProverGame.magicSquare.pow n) ≤
      (2 : ℝ) ^ ((d : ℝ) - magicSquareDecayConst * n) := by
  calc μ.gameWinProb (TwoProverGame.magicSquare.pow n)
      ≤ (2 : ℝ) ^ d * (TwoProverGame.magicSquare.pow n).value :=
        μ.gameWinProb_le_two_pow_mul_value _ hd
    _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (-magicSquareDecayConst * n) :=
        mul_le_mul_of_nonneg_left (lemma_parallel_repetition_magic_explicit n) (by positivity)
    _ = (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-magicSquareDecayConst * n) := by
        rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((d : ℝ) - magicSquareDecayConst * n) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring

/-- **Theorem 7** (subexponential-success form, `body.tex:126-149`): if a family of public-coin
classical protocols `μ_n`
achieves winning probability `≥ 2^{-f(n)}` with `f(n) = o(n)` on `magicSquare.pow n`, then its
communication cost is `Ω(n)`. -/
theorem theorem_classical_lower_bound
    (μ : (n : ℕ) → PublicCoinTwoParty (Fin n → Fin 3) (Fin n → Fin 3)
      (Fin n → Bool × Bool × Bool) (Fin n → Bool × Bool × Bool))
    (f : ℕ → ℝ) (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0))
    (hwin : ∀ᶠ n in atTop, (2 : ℝ) ^ (-f n) ≤ (μ n).gameWinProb (TwoProverGame.magicSquare.pow n)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop, (Nat.floor (c' * n) : ℕ∞) ≤ (μ n).depth := by
  refine ⟨magicSquareDecayConst / 2, half_pos magicSquareDecayConst_pos, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, f n / n < magicSquareDecayConst / 2 :=
    hf.eventually (Iio_mem_nhds (half_pos magicSquareDecayConst_pos))
  filter_upwards [hwin, hsmall, eventually_gt_atTop 0] with n hwn hfn hn0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hfn' : f n < (magicSquareDecayConst / 2) * n := (div_lt_iff₀ hnR).mp hfn
  cases hd : (μ n).depth using ENat.recTopCoe with
  | top => exact le_top
  | coe d =>
    have hdec := theorem_classical_lower_bound_decay n d (μ n) hd.le
    have hpow : (2 : ℝ) ^ (-f n) ≤ (2 : ℝ) ^ ((d : ℝ) - magicSquareDecayConst * n) :=
      hwn.trans hdec
    have hexp : -f n ≤ (d : ℝ) - magicSquareDecayConst * n :=
      (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow
    have hd_ge : (magicSquareDecayConst / 2) * n ≤ d := by linarith
    exact_mod_cast Nat.floor_le_of_le hd_ge

/-- **Theorem 7** (bounded-error complexity form, `body.tex:127`):
`C_2^{pub}(magicSquare^{\otimes n}) = Ω(n)` for every error `ε < 1`. -/
theorem theorem_classical_lower_bound_complexity {ε : ℝ} (hε : ε < 1) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.floor (c' * n) : ℕ∞) ≤
        PublicCoinTwoParty.ecomplexity ε (TwoProverGame.magicSquare.pow n).accepts := by
  refine ⟨magicSquareDecayConst / 2, half_pos magicSquareDecayConst_pos, ?_⟩
  have hpos : 0 < 1 - ε := sub_pos.mpr hε
  have hbound : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (magicSquareDecayConst / 2) * n ≤ magicSquareDecayConst * n + Real.logb 2 (1 - ε) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-Real.logb 2 (1 - ε) / (magicSquareDecayConst / 2))
    refine ⟨N₀, fun n hn => ?_⟩
    have hn' : -Real.logb 2 (1 - ε) / (magicSquareDecayConst / 2) < n :=
      hN₀.trans_le (Nat.cast_le.mpr hn)
    have hmul := (div_lt_iff₀ (half_pos magicSquareDecayConst_pos)).mp hn'
    linarith
  obtain ⟨N₀, hN₀⟩ := hbound
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine PublicCoinTwoParty.le_ecomplexity_iff.mpr fun μ hμ => ?_
  cases hd : μ.depth using ENat.recTopCoe with
  | top => exact le_top
  | coe d =>
    have h1 : 1 - ε ≤ μ.gameWinProb (TwoProverGame.magicSquare.pow n) :=
      μ.one_sub_le_gameWinProb_of_solves hμ
    have h2 := theorem_classical_lower_bound_decay n d μ hd.le
    have h3 : (2 : ℝ) ^ Real.logb 2 (1 - ε) ≤
        (2 : ℝ) ^ ((d : ℝ) - magicSquareDecayConst * n) := by
      rw [Real.rpow_logb zero_lt_two (by norm_num) hpos]
      exact h1.trans h2
    have h4 : Real.logb 2 (1 - ε) ≤ (d : ℝ) - magicSquareDecayConst * n :=
      (Real.rpow_le_rpow_left_iff one_lt_two).mp h3
    have hd_ge : (magicSquareDecayConst / 2) * n ≤ d := by linarith [hN₀ n hn]
    exact_mod_cast Nat.floor_le_of_le hd_ge

/-! ### Unentangled quantum communication reduction & Theorem 8 (`thm:lower_bound`) -/

private theorem card_bitString (q : ℕ) : (Fintype.card (BitString q) : ℝ) = (2 : ℝ) ^ q := by
  rw [show Fintype.card (BitString q) = Fintype.card (Fin q → Bool) from rfl,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

/-- Product-distribution local randomized strategies win a two-prover game `G` with probability at
most `G.value`. -/
theorem answersWinProb_prod_le_value {X Y A B : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (qA : X → PMF A) (qB : Y → PMF B) :
    G.answersWinProb (fun x y => (qA x).bind fun a => (qB y).map fun b => (a, b)) ≤ G.value := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  let μA : PMF (X → A) := Probability.PMF.pi qA
  let μB : PMF (Y → B) := Probability.PMF.pi qB
  let μ : PMF ((X → A) × (Y → B)) := μA.bind fun f => μB.map fun g => (f, g)
  have hprod : ∀ x y a b,
      ((qA x).bind fun a' => (qB y).map fun b' => (a', b')) (a, b) =
        (μ.map fun fg => (fg.1 x, fg.2 y)) (a, b) := by
    intro x y a b
    have h1 : (μ.map fun fg => (fg.1 x, fg.2 y)) =
        (μA.map (fun f => f x)).bind fun a' => (μB.map (fun g => g y)).map fun b' => (a', b') := by
      simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_map]
      rfl
    rw [h1, Probability.PMF.pi_map_eval qA x, Probability.PMF.pi_map_eval qB y]
  have heq : (fun x y => (qA x).bind fun a => (qB y).map fun b => (a, b)) =
      (fun x y => μ.bind fun fg => PMF.pure (fg.1 x, fg.2 y)) := by
    funext x y; ext ⟨a, b⟩
    exact hprod x y a b
  rw [heq]
  refine answersWinProb_bind_le G μ (fun fg x y => PMF.pure (fg.1 x, fg.2 y)) G.value_nonneg
    fun fg _ => ?_
  rw [TwoProverGame.answersWinProb_pure]
  exact G.winProb_le_value fg.1 fg.2

/-- Local-branch decomposition of an unentangled `QuantumProtocol`: at step `t ≤ P.qubits`,
`branchPair` produces Alice and Bob vectors indexed by `m : Fin t → Bool` whose tensor-product
sum equals `splitEquiv P.dir t ιA ιB` applied to `P.stateAt x y t`. -/
private noncomputable def branchPair {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (ψA : EuclideanSpace ℂ ιA) (ψB : EuclideanSpace ℂ ιB)
    (x : X) (y : Y) :
    (t : ℕ) → t ≤ P.qubits →
      ((Fin t → Bool) → EuclideanSpace ℂ (AliceReg P.dir t ιA)) ×
      ((Fin t → Bool) → EuclideanSpace ℂ (BobReg P.dir t ιB))
  | 0, _ =>
    (fun _ => prodState ψA (ket (fun _ => false)),
     fun _ => prodState ψB (ket (fun _ => false)))
  | t + 1, ht =>
    let ht' : t < P.qubits := Nat.lt_of_succ_le ht
    let prev := branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)
    let uA (m : Fin t → Bool) : EuclideanSpace ℂ (AliceReg P.dir t ιA) :=
      unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x) (prev.1 m)
    let uB (m : Fin t → Bool) : EuclideanSpace ℂ (BobReg P.dir t ιB) :=
      unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y) (prev.2 m)
    if hdir : P.dir ⟨t, ht'⟩ = false then
      (fun m => WithLp.toLp 2 fun ⟨a, mA⟩ =>
          (uA (Fin.init m)).ofLp (a, fun j =>
            if hj : j.1.1 = t then m (Fin.last t)
            else mA ⟨j.1, by rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩),
       fun m => WithLp.toLp 2 fun ⟨b, mB⟩ =>
          if mB ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdir]⟩ = m (Fin.last t) then
            (uB (Fin.init m)).ofLp (b, fun j =>
              mB ⟨j.1, by
                have hj : j.1.1 ≠ t := by
                  intro heq
                  have h1 : j.1 = ⟨t, ht'⟩ := Fin.ext heq
                  have h2 := j.2
                  rw [h1, aliceOwns_self P.dir ht', hdir] at h2
                  simp at h2
                rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
          else 0)
    else
      have hdirT : P.dir ⟨t, ht'⟩ = true := Bool.eq_true_of_not_eq_false hdir
      (fun m => WithLp.toLp 2 fun ⟨a, mA⟩ =>
          if mA ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdirT]⟩ = m (Fin.last t) then
            (uA (Fin.init m)).ofLp (a, fun j =>
              mA ⟨j.1, by
                have hj : j.1.1 ≠ t := by
                  intro heq
                  have h1 : j.1 = ⟨t, ht'⟩ := Fin.ext heq
                  have h2 := j.2
                  rw [h1, aliceOwns_self P.dir ht', hdirT] at h2
                  simp at h2
                rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
          else 0,
       fun m => WithLp.toLp 2 fun ⟨b, mB⟩ =>
          (uB (Fin.init m)).ofLp (b, fun j =>
            if hj : j.1.1 = t then m (Fin.last t)
            else mB ⟨j.1, by rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩))

private theorem ofLp_sum {α β : Type*}
    (s : Finset β) (f : β → EuclideanSpace ℂ α) (i : α) :
    (∑ m ∈ s, f m).ofLp i = ∑ m ∈ s, (f m).ofLp i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp

private theorem sum_prodState_branchPair {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (ψA : EuclideanSpace ℂ ιA) (ψB : EuclideanSpace ℂ ιB)
    (hinit : P.initState = prodState ψA ψB) (x : X) (y : Y)
    (t : ℕ) (ht : t ≤ P.qubits) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir t ιA ιB)
        (P.stateAt x y t (Nat.le_succ_of_le ht)) =
      ∑ m : Fin t → Bool,
        prodState ((branchPair P ψA ψB x y t ht).1 m) ((branchPair P ψA ψB x y t ht).2 m) := by
  induction t with
  | zero =>
    ext ⟨⟨a, mA⟩, ⟨b, mB⟩⟩
    change (prodState P.initState (ket (fun _ : Fin P.qubits => false))).ofLp
      ((splitEquiv P.dir 0 ιA ιB).symm ((a, mA), (b, mB))) = _
    rw [Fintype.sum_unique]
    simp only [branchPair, prodState_apply, hinit, ket_apply, splitEquiv_symm_fst]
    have hiff : ((splitEquiv P.dir 0 ιA ιB).symm ((a, mA), (b, mB))).2 = (fun _ => false) ↔
        mA = (fun _ => false) ∧ mB = (fun _ => false) := by
      constructor
      · intro h
        refine ⟨funext fun ⟨j, hj⟩ => ?_, funext fun ⟨j, hj⟩ => ?_⟩
        · have := congrFun h j
          rwa [splitEquiv_symm_snd_of_true P.dir 0 a mA b mB hj] at this
        · have := congrFun h j
          rwa [splitEquiv_symm_snd_of_false P.dir 0 a mA b mB hj] at this
      · rintro ⟨rfl, rfl⟩
        funext j
        cases hj : aliceOwns P.dir 0 j
        · exact splitEquiv_symm_snd_of_false P.dir 0 a _ b _ hj
        · exact splitEquiv_symm_snd_of_true P.dir 0 a _ b _ hj
    rw [if_congr hiff rfl rfl]
    by_cases h1 : mA = fun _ => false <;> by_cases h2 : mB = fun _ => false <;> simp [h1, h2]
  | succ t ih =>
    have ht' : t < P.qubits := Nat.lt_of_succ_le ht
    have hstep_t : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir t ιA ιB)
        (P.stateAt x y (t + 1) (Nat.le_succ_of_le ht)) =
        ∑ m : Fin t → Bool,
          prodState
            (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m))
            (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)) := by
      let e := splitEquiv P.dir t ιA ιB
      let U := P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x
      let V := P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y
      have hcomm : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
          (unitaryEquiv (liftBipartiteUnitary e U V)
            (P.stateAt x y t (Nat.le_succ_of_le (Nat.le_of_succ_le ht)))) =
          WithLp.toLp 2 (((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) *ᵥ
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
              (P.stateAt x y t (Nat.le_succ_of_le (Nat.le_of_succ_le ht)))).ofLp) := by
        ext p
        change ((Matrix.reindex e.symm e.symm ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ))) *ᵥ
          (P.stateAt x y t (Nat.le_succ_of_le (Nat.le_of_succ_le ht))).ofLp) (e.symm p) = _
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, Equiv.apply_symm_apply]
        change ∑ q, ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) p (e q) * _ =
          ∑ q', ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) p q' *
            (P.stateAt x y t (Nat.le_succ_of_le (Nat.le_of_succ_le ht))).ofLp (e.symm q')
        simpa [Function.comp_apply, Equiv.symm_apply_apply] using
          e.sum_comp fun q' => ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) p q' *
            (P.stateAt x y t (Nat.le_succ_of_le (Nat.le_of_succ_le ht))).ofLp (e.symm q')
      change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
          (unitaryEquiv (liftBipartiteUnitary e U V)
            (P.stateAt x y t (Nat.le_succ_of_le (Nat.le_of_succ_le ht)))) = _
      rw [hcomm, ih (Nat.le_of_succ_le ht)]
      ext p
      have hof : (∑ m : Fin t → Bool,
          prodState ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)
            ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp =
          ∑ m : Fin t → Bool,
            (prodState ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp := by
        funext q; simp
      change (((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) *ᵥ
        (∑ m : Fin t → Bool,
          prodState ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)
            ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp) p = _
      rw [hof, Matrix.mulVec_sum, Finset.sum_apply, ofLp_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [kronecker_mulVec_prodState, prodState_apply, unitaryEquiv_apply, unitaryEquiv_apply]
    ext ⟨⟨a, mA⟩, ⟨b, mB⟩⟩
    let p_t := splitEquiv P.dir t ιA ιB
      ((splitEquiv P.dir (t + 1) ιA ιB).symm ((a, mA), (b, mB)))
    have hlhs : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir (t + 1) ιA ιB)
        (P.stateAt x y (t + 1) (Nat.le_succ_of_le ht))).ofLp ((a, mA), (b, mB)) =
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir t ιA ιB)
          (P.stateAt x y (t + 1) (Nat.le_succ_of_le ht))).ofLp p_t := by
      change (P.stateAt x y (t + 1) (Nat.le_succ_of_le ht)).ofLp
          ((splitEquiv P.dir (t + 1) ιA ιB).symm ((a, mA), (b, mB))) =
        (P.stateAt x y (t + 1) (Nat.le_succ_of_le ht)).ofLp ((splitEquiv P.dir t ιA ιB).symm p_t)
      simp [p_t]
    rw [hlhs, hstep_t, ofLp_sum, ofLp_sum]
    rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [prodState_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [branchPair]
    by_cases hdir : P.dir ⟨t, ht'⟩ = false
    · simp only [hdir, ↓reduceDIte, Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
      set bit := mB ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdir]⟩
      rw [Finset.sum_eq_single bit]
      · simp only [↓reduceIte]
        congr 1
        · refine congrArg (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)).ofLp ?_
          refine Prod.ext rfl (funext fun j => ?_)
          change ((splitEquiv P.dir (t + 1) ιA ιB).symm ((a, mA), (b, mB))).2 j.1 = _
          by_cases hj : j.1.1 = t
          · have hjeq : j.1 = ⟨t, ht'⟩ := Fin.ext hj
            have hown : aliceOwns P.dir (t + 1) j.1 = false := by
              rw [hjeq, aliceOwns_succ_self P.dir ht', hdir]
            rw [splitEquiv_symm_snd_of_false P.dir (t + 1) a mA b mB hown]
            simp only [hj, ↓reduceDIte, bit]
            exact congrArg mB (Subtype.ext hjeq)
          · have hown : aliceOwns P.dir (t + 1) j.1 = true := by
              rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2
            rw [splitEquiv_symm_snd_of_true P.dir (t + 1) a mA b mB hown]
            simp only [hj, ↓reduceDIte]
        · refine congrArg (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp ?_
          refine Prod.ext rfl (funext fun j => ?_)
          change ((splitEquiv P.dir (t + 1) ιA ιB).symm ((a, mA), (b, mB))).2 j.1 = _
          have hj : j.1.1 ≠ t := by
            intro heq
            have h1 : j.1 = ⟨t, ht'⟩ := Fin.ext heq
            have h2 := j.2
            rw [h1, aliceOwns_self P.dir ht', hdir] at h2
            simp at h2
          have hown : aliceOwns P.dir (t + 1) j.1 = false := by
            rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2
          exact splitEquiv_symm_snd_of_false P.dir (t + 1) a mA b mB hown
      · intro c _ hc
        simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hdirT : P.dir ⟨t, ht'⟩ = true := Bool.eq_true_of_not_eq_false hdir
      rw [dite_eq_right (fun h => absurd h hdir)]
      simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
      set bit := mA ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdirT]⟩
      rw [Finset.sum_eq_single bit]
      · simp only [↓reduceIte]
        congr 1
        · refine congrArg (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)).ofLp ?_
          refine Prod.ext rfl (funext fun j => ?_)
          change ((splitEquiv P.dir (t + 1) ιA ιB).symm ((a, mA), (b, mB))).2 j.1 = _
          have hj : j.1.1 ≠ t := by
            intro heq
            have h1 : j.1 = ⟨t, ht'⟩ := Fin.ext heq
            have h2 := j.2
            rw [h1, aliceOwns_self P.dir ht', hdirT] at h2
            simp at h2
          have hown : aliceOwns P.dir (t + 1) j.1 = true := by
            rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2
          exact splitEquiv_symm_snd_of_true P.dir (t + 1) a mA b mB hown
        · refine congrArg (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp ?_
          refine Prod.ext rfl (funext fun j => ?_)
          change ((splitEquiv P.dir (t + 1) ιA ιB).symm ((a, mA), (b, mB))).2 j.1 = _
          by_cases hj : j.1.1 = t
          · have hjeq : j.1 = ⟨t, ht'⟩ := Fin.ext hj
            have hown : aliceOwns P.dir (t + 1) j.1 = true := by
              rw [hjeq, aliceOwns_succ_self P.dir ht', hdirT]
            rw [splitEquiv_symm_snd_of_true P.dir (t + 1) a mA b mB hown]
            simp only [hj, ↓reduceDIte, bit]
            exact congrArg mA (Subtype.ext hjeq)
          · have hown : aliceOwns P.dir (t + 1) j.1 = false := by
              rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2
            rw [splitEquiv_symm_snd_of_false P.dir (t + 1) a mA b mB hown]
            simp only [hj, ↓reduceDIte]
      · intro c _ hc
        simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: splitting a `Fintype` of bitstrings on `{j // P j}` by fixing one coordinate preserves
total `‖·‖²`. -/
private theorem sum_norm_sq_project {ι : Type*} [Fintype ι] {q : ℕ}
    {P₁ P₂ : Fin q → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (t₀ : Fin q) (h1 : P₁ t₀) (h2 : ¬ P₂ t₀) (heq : ∀ j, j ≠ t₀ → (P₁ j ↔ P₂ j))
    (u : EuclideanSpace ℂ (ι × ({j : Fin q // P₁ j} → Bool))) :
    ∑ b : Bool,
      ‖WithLp.toLp 2 (fun p : ι × ({j : Fin q // P₂ j} → Bool) =>
        u.ofLp (p.1, fun j =>
          if hj : j.1 = t₀ then b
          else p.2 ⟨j.1, (heq j.1 hj).mp j.2⟩))‖ ^ 2 = ‖u‖ ^ 2 := by
  let e : Bool × (ι × ({j : Fin q // P₂ j} → Bool)) ≃ ι × ({j : Fin q // P₁ j} → Bool) :=
    { toFun := fun ⟨b, a, m⟩ =>
        (a, fun j => if hj : j.1 = t₀ then b else m ⟨j.1, (heq j.1 hj).mp j.2⟩)
      invFun := fun ⟨a, m⟩ =>
        (m ⟨t₀, h1⟩, a, fun j =>
          m ⟨j.1, (heq j.1 (fun h => h2 (h ▸ j.2))).mpr j.2⟩)
      left_inv := fun ⟨b, a, m⟩ => by
        refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
        have hj : j.1 ≠ t₀ := fun h => h2 (h ▸ j.2)
        simp [hj]
      right_inv := fun ⟨a, m⟩ => by
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j.1 = t₀
        · subst hj; simp
        · simp [hj] }
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_prod_type']
  exact e.sum_comp (fun p => ‖u.ofLp p‖ ^ 2)

/-- Helper: inserting a single basis bit `|b⟩` preserves `‖·‖²` for each `b : Bool`. -/
private theorem norm_sq_insert {ι : Type*} [Fintype ι] {q : ℕ}
    {P₁ P₂ : Fin q → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (t₀ : Fin q) (h1 : ¬ P₁ t₀) (h2 : P₂ t₀) (heq : ∀ j, j ≠ t₀ → (P₁ j ↔ P₂ j))
    (u : EuclideanSpace ℂ (ι × ({j : Fin q // P₁ j} → Bool))) (b : Bool) :
    ‖WithLp.toLp 2 (fun p : ι × ({j : Fin q // P₂ j} → Bool) =>
        if p.2 ⟨t₀, h2⟩ = b then
          u.ofLp (p.1, fun j => p.2 ⟨j.1, (heq j.1 (fun h => h1 (h ▸ j.2))).mp j.2⟩)
        else 0)‖ ^ 2 = ‖u‖ ^ 2 := by
  let e : Bool × (ι × ({j : Fin q // P₁ j} → Bool)) ≃ ι × ({j : Fin q // P₂ j} → Bool) :=
    { toFun := fun ⟨c, a, m⟩ =>
        (a, fun j => if hj : j.1 = t₀ then c else m ⟨j.1, (heq j.1 hj).mpr j.2⟩)
      invFun := fun ⟨a, m⟩ =>
        (m ⟨t₀, h2⟩, a, fun j =>
          m ⟨j.1, (heq j.1 (fun h => h1 (h ▸ j.2))).mp j.2⟩)
      left_inv := fun ⟨c, a, m⟩ => by
        refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
        have hj : j.1 ≠ t₀ := fun h => h1 (h ▸ j.2)
        simp [hj]
      right_inv := fun ⟨a, m⟩ => by
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j.1 = t₀
        · subst hj; simp
        · simp [hj] }
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun ⟨a, m⟩ _ => ?_
    simp only [e, Equiv.coe_fn_mk, ↓reduceDIte, ↓reduceIte]
    have hm : (fun j : {j : Fin q // P₁ j} =>
        if hj : j.1 = t₀ then b
        else m ⟨j.1, (heq j.1 hj).mpr ((heq j.1 (fun h => h1 (h ▸ j.2))).mp j.2)⟩) = m := by
      funext j
      have hj : j.1 ≠ t₀ := fun h => h1 (h ▸ j.2)
      simp [hj]
    rw [hm]
  · intro c _ hc
    refine Finset.sum_eq_zero fun ⟨a, m⟩ _ => ?_
    simp [e, hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Product of the total squared norms of Alice's and Bob's local branches at step `t` equals `2^t`.
-/
private theorem norm_sq_sum_branchPair_mul {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (ψA : EuclideanSpace ℂ ιA) (ψB : EuclideanSpace ℂ ιB)
    (hψA : ‖ψA‖ = 1) (hψB : ‖ψB‖ = 1) (x : X) (y : Y)
    (t : ℕ) (ht : t ≤ P.qubits) :
    (∑ m : Fin t → Bool, ‖(branchPair P ψA ψB x y t ht).1 m‖ ^ 2) *
      (∑ m : Fin t → Bool, ‖(branchPair P ψA ψB x y t ht).2 m‖ ^ 2) = (2 : ℝ) ^ t := by
  induction t with
  | zero =>
    simp [branchPair, norm_prodState, norm_ket, hψA, hψB]
  | succ t ih =>
    have ht' : t < P.qubits := Nat.lt_of_succ_le ht
    have hprev := ih (Nat.le_of_succ_le ht)
    have hsplitA : (∑ m : Fin (t + 1) → Bool, ‖(branchPair P ψA ψB x y (t + 1) ht).1 m‖ ^ 2) =
        ∑ m : Fin t → Bool, ∑ b : Bool,
          ‖(branchPair P ψA ψB x y (t + 1) ht).1 (Fin.snoc m b)‖ ^ 2 := by
      rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      rfl
    have hsplitB : (∑ m : Fin (t + 1) → Bool, ‖(branchPair P ψA ψB x y (t + 1) ht).2 m‖ ^ 2) =
        ∑ m : Fin t → Bool, ∑ b : Bool,
          ‖(branchPair P ψA ψB x y (t + 1) ht).2 (Fin.snoc m b)‖ ^ 2 := by
      rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      rfl
    rw [hsplitA, hsplitB]
    by_cases hdir : P.dir ⟨t, ht'⟩ = false
    · have hA : ∀ m : Fin t → Bool,
          ∑ b : Bool, ‖(branchPair P ψA ψB x y (t + 1) ht).1 (Fin.snoc m b)‖ ^ 2 =
            ‖(branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m‖ ^ 2 := by
        intro m
        simp only [branchPair, hdir, ↓reduceDIte, Fin.init_snoc, Fin.snoc_last]
        have heq : ∀ j : Fin P.qubits, j ≠ ⟨t, ht'⟩ →
            (aliceOwns P.dir t j = true ↔ aliceOwns P.dir (t + 1) j = true) := fun j hj => by
          rw [aliceOwns_succ_of_ne P.dir (fun h => hj (Fin.ext h))]
        have hsum := sum_norm_sq_project (t₀ := ⟨t, ht'⟩)
          (by rw [aliceOwns_self P.dir ht', hdir]; rfl)
          (by rw [aliceOwns_succ_self P.dir ht', hdir]; decide)
          heq (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
            ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m))
        rw [LinearIsometryEquiv.norm_map] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine congrArg (fun v : EuclideanSpace ℂ (AliceReg P.dir (t + 1) ιA) => ‖v‖ ^ 2) ?_
        ext ⟨a, mA⟩
        refine congrArg (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
          ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)).ofLp ?_
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j.1 = ⟨t, ht'⟩
        · simp [hj]
        · have hj1 : j.1.1 ≠ t := fun h => hj (Fin.ext h)
          simp [hj, hj1]
      have hB : ∀ m : Fin t → Bool,
          ∑ b : Bool, ‖(branchPair P ψA ψB x y (t + 1) ht).2 (Fin.snoc m b)‖ ^ 2 =
            2 * ‖(branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m‖ ^ 2 := by
        intro m
        simp only [branchPair, hdir, ↓reduceDIte, Fin.init_snoc, Fin.snoc_last]
        have heq : ∀ j : Fin P.qubits, j ≠ ⟨t, ht'⟩ →
            (aliceOwns P.dir t j = false ↔ aliceOwns P.dir (t + 1) j = false) := fun j hj => by
          rw [aliceOwns_succ_of_ne P.dir (fun h => hj (Fin.ext h))]
        have hterm : ∀ b : Bool,
            ‖WithLp.toLp 2 fun p : BobReg P.dir (t + 1) ιB =>
              if p.2 ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdir]⟩ = b then
                (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
                  ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp
                  (p.1, fun j => p.2 ⟨j.1, by
                    have hj : j.1.1 ≠ t := by
                      intro h
                      have h1 : j.1 = ⟨t, ht'⟩ := Fin.ext h
                      have h2 := j.2
                      rw [h1, aliceOwns_self P.dir ht', hdir] at h2; simp at h2
                    rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
              else 0‖ ^ 2 =
            ‖(branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m‖ ^ 2 := fun b => by
          have h1 := norm_sq_insert (t₀ := ⟨t, ht'⟩)
            (by rw [aliceOwns_self P.dir ht', hdir]; decide)
            (by rw [aliceOwns_succ_self P.dir ht', hdir])
            heq (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)) b
          rw [LinearIsometryEquiv.norm_map] at h1
          exact h1
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        norm_num
      simp_rw [hA, hB, ← Finset.mul_sum]
      calc (∑ m, ‖(branchPair P ψA ψB x y t _).1 m‖ ^ 2) *
            (2 * ∑ m, ‖(branchPair P ψA ψB x y t _).2 m‖ ^ 2)
          = 2 * ((∑ m, ‖(branchPair P ψA ψB x y t _).1 m‖ ^ 2) *
              (∑ m, ‖(branchPair P ψA ψB x y t _).2 m‖ ^ 2)) := by ring
        _ = (2 : ℝ) ^ (t + 1) := by rw [hprev, pow_succ]; ring
    · have hdirT : P.dir ⟨t, ht'⟩ = true := Bool.eq_true_of_not_eq_false hdir
      have hA : ∀ m : Fin t → Bool,
          ∑ b : Bool, ‖(branchPair P ψA ψB x y (t + 1) ht).1 (Fin.snoc m b)‖ ^ 2 =
            2 * ‖(branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m‖ ^ 2 := by
        intro m
        dsimp only [branchPair]
        rw [dite_eq_right (fun h => absurd h hdir)]
        simp only [Fin.init_snoc, Fin.snoc_last]
        have heq : ∀ j : Fin P.qubits, j ≠ ⟨t, ht'⟩ →
            (aliceOwns P.dir t j = true ↔ aliceOwns P.dir (t + 1) j = true) := fun j hj => by
          rw [aliceOwns_succ_of_ne P.dir (fun h => hj (Fin.ext h))]
        have hterm : ∀ b : Bool,
            ‖WithLp.toLp 2 fun p : AliceReg P.dir (t + 1) ιA =>
              if p.2 ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdirT]⟩ = b then
                (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
                  ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)).ofLp
                  (p.1, fun j => p.2 ⟨j.1, by
                    have hj : j.1.1 ≠ t := by
                      intro h
                      have h1 : j.1 = ⟨t, ht'⟩ := Fin.ext h
                      have h2 := j.2
                      rw [h1, aliceOwns_self P.dir ht', hdirT] at h2; simp at h2
                    rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
              else 0‖ ^ 2 =
            ‖(branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m‖ ^ 2 := fun b => by
          have h1 := norm_sq_insert (t₀ := ⟨t, ht'⟩)
            (by rw [aliceOwns_self P.dir ht', hdirT]; decide)
            (by rw [aliceOwns_succ_self P.dir ht', hdirT])
            heq (unitaryEquiv (P.aliceStep ⟨t, Nat.lt_succ_of_lt ht'⟩ x)
              ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).1 m)) b
          rw [LinearIsometryEquiv.norm_map] at h1
          exact h1
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        norm_num
      have hB : ∀ m : Fin t → Bool,
          ∑ b : Bool, ‖(branchPair P ψA ψB x y (t + 1) ht).2 (Fin.snoc m b)‖ ^ 2 =
            ‖(branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m‖ ^ 2 := by
        intro m
        dsimp only [branchPair]
        rw [dite_eq_right (fun h => absurd h hdir)]
        simp only [Fin.init_snoc, Fin.snoc_last]
        have heq : ∀ j : Fin P.qubits, j ≠ ⟨t, ht'⟩ →
            (aliceOwns P.dir t j = false ↔ aliceOwns P.dir (t + 1) j = false) := fun j hj => by
          rw [aliceOwns_succ_of_ne P.dir (fun h => hj (Fin.ext h))]
        have hsum := sum_norm_sq_project (t₀ := ⟨t, ht'⟩)
          (by rw [aliceOwns_self P.dir ht', hdirT]; rfl)
          (by rw [aliceOwns_succ_self P.dir ht', hdirT]; decide)
          heq (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
            ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m))
        rw [LinearIsometryEquiv.norm_map] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine congrArg (fun v : EuclideanSpace ℂ (BobReg P.dir (t + 1) ιB) => ‖v‖ ^ 2) ?_
        ext ⟨b', mB⟩
        refine congrArg (unitaryEquiv (P.bobStep ⟨t, Nat.lt_succ_of_lt ht'⟩ y)
          ((branchPair P ψA ψB x y t (Nat.le_of_succ_le ht)).2 m)).ofLp ?_
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j.1 = ⟨t, ht'⟩
        · simp [hj]
        · have hj1 : j.1.1 ≠ t := fun h => hj (Fin.ext h)
          simp [hj, hj1]
      simp_rw [hA, hB, ← Finset.mul_sum]
      calc (2 * ∑ m, ‖(branchPair P ψA ψB x y t _).1 m‖ ^ 2) *
            (∑ m, ‖(branchPair P ψA ψB x y t _).2 m‖ ^ 2)
          = 2 * ((∑ m, ‖(branchPair P ψA ψB x y t _).1 m‖ ^ 2) *
              (∑ m, ‖(branchPair P ψA ψB x y t _).2 m‖ ^ 2)) := by ring
        _ = (2 : ℝ) ^ (t + 1) := by rw [hprev, pow_succ]; ring

/-- Cauchy–Schwarz bound for a product POVM effect on a finite sum of product vectors. -/
private theorem kronecker_povm_prob_sum_prodState_le {A B ι κ γ : Type*}
    [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    (MA : POVM A ι) (MB : POVM B κ) (a : A) (b : B)
    (u : γ → EuclideanSpace ℂ ι) (v : γ → EuclideanSpace ℂ κ) :
    (MA.kronecker MB).prob (∑ m, prodState (u m) (v m)) (a, b) ≤
      (Fintype.card γ : ℝ) * ∑ m, MA.prob (u m) a * MB.prob (v m) b := by
  classical
  let RA : Matrix (ι × A) ι ℂ := ancillaProj a * MA.naimarkIsometry
  let RB : Matrix (κ × B) κ ℂ := ancillaProj b * MB.naimarkIsometry
  have hRA : RAᴴ * RA = MA.effect a := by
    dsimp only [RA]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ancillaProj a)ᴴ,
      (isHermitian_ancillaProj a).eq, ancillaProj_mul_self, ← Matrix.mul_assoc,
      POVM.naimarkIsometry_compress]
  have hRB : RBᴴ * RB = MB.effect b := by
    dsimp only [RB]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ancillaProj b)ᴴ,
      (isHermitian_ancillaProj b).eq, ancillaProj_mul_self, ← Matrix.mul_assoc,
      POVM.naimarkIsometry_compress]
  let R : Matrix ((ι × A) × (κ × B)) (ι × κ) ℂ := RA ⊗ₖ RB
  have hR : Rᴴ * R = MA.effect a ⊗ₖ MB.effect b := by
    dsimp only [R]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRA, hRB]
  have hnorm_eq : ∀ w : EuclideanSpace ℂ (ι × κ),
      (MA.kronecker MB).prob w (a, b) = ‖WithLp.toLp 2 (R *ᵥ w.ofLp)‖ ^ 2 := by
    intro w
    dsimp only [POVM.prob, POVM.kronecker]
    rw [← hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hnorm_prod : ∀ m, ‖WithLp.toLp 2 (R *ᵥ (prodState (u m) (v m)).ofLp)‖ ^ 2 =
      MA.prob (u m) a * MB.prob (v m) b := by
    intro m
    rw [← hnorm_eq, POVM.prob, POVM.kronecker, kronecker_mulVec_prodState]
    have hdot : star (prodState (u m) (v m)).ofLp ⬝ᵥ
        (fun p => ((MA.effect a *ᵥ (u m).ofLp) p.1 * (MB.effect b *ᵥ (v m).ofLp) p.2)) =
        (star (u m).ofLp ⬝ᵥ (MA.effect a *ᵥ (u m).ofLp)) *
        (star (v m).ofLp ⬝ᵥ (MB.effect b *ᵥ (v m).ofLp)) := by
      simp only [dotProduct, Pi.star_apply, prodState_apply, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hdot, ← POVM.ofReal_prob, ← POVM.ofReal_prob, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hnorm_eq]
  have hlin : WithLp.toLp 2 (R *ᵥ (∑ m, prodState (u m) (v m)).ofLp) =
      ∑ m, WithLp.toLp 2 (R *ᵥ (prodState (u m) (v m)).ofLp) := by
    ext i
    have hof : (∑ m, prodState (u m) (v m)).ofLp = ∑ m, (prodState (u m) (v m)).ofLp := by
      funext j; simp
    change (R *ᵥ (∑ m, prodState (u m) (v m)).ofLp) i = _
    rw [hof, Matrix.mulVec_sum, Finset.sum_apply]
    simp
  rw [hlin]
  calc ‖∑ m, WithLp.toLp 2 (R *ᵥ (prodState (u m) (v m)).ofLp)‖ ^ 2
      ≤ (∑ m, ‖WithLp.toLp 2 (R *ᵥ (prodState (u m) (v m)).ofLp)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Fintype.card γ : ℝ) *
          ∑ m, ‖WithLp.toLp 2 (R *ᵥ (prodState (u m) (v m)).ofLp)‖ ^ 2 := by
        simpa [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset γ))
            (f := fun m => ‖WithLp.toLp 2 (R *ᵥ (prodState (u m) (v m)).ofLp)‖)
    _ = (Fintype.card γ : ℝ) * ∑ m, MA.prob (u m) a * MB.prob (v m) b := by
        simp_rw [hnorm_prod]

/-- **Unentangled Quantum Communication Reduction** (sharp `2^{2q}` form):
any unentangled `q`-qubit interactive two-way quantum protocol `P` wins a two-prover game `G`
with probability at most `2^{2q} · G.value` (in particular, also at most `2^{4q} · G.value`). -/
theorem QuantumProtocol.gameWinProb_le_two_pow_two_mul_value {X Y A B ιA ιB : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (G : TwoProverGame X Y A B) (P : QuantumProtocol X Y A B ιA ιB) (hU : P.IsUnentangled) :
    P.gameWinProb G ≤ (2 : ℝ) ^ (2 * P.qubits) * G.value := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨ψA, ψB, hψA, hψB, hinit⟩ := hU
  by_cases hneX : Nonempty X
  · by_cases hneY : Nonempty Y
    · obtain ⟨x₀⟩ := hneX
      obtain ⟨y₀⟩ := hneY
      have hindep : ∀ (t : ℕ) (ht : t ≤ P.qubits) (x : X) (y : Y),
          (branchPair P ψA ψB x y t ht).1 = (branchPair P ψA ψB x y₀ t ht).1 ∧
          (branchPair P ψA ψB x y t ht).2 = (branchPair P ψA ψB x₀ y t ht).2 := by
        intro t ht x y
        induction t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t ih =>
          obtain ⟨ihA, ihB⟩ := ih (Nat.le_of_succ_le ht)
          have ht' : t < P.qubits := Nat.lt_of_succ_le ht
          constructor
          · funext m
            simp only [branchPair]
            by_cases hdir : P.dir ⟨t, ht'⟩ = false <;> simp [hdir, ihA]
          · funext m
            simp only [branchPair]
            by_cases hdir : P.dir ⟨t, ht'⟩ = false <;> simp [hdir, ihB]
      let α (x : X) (m : BitString P.qubits) : EuclideanSpace ℂ (AliceReg P.dir P.qubits ιA) :=
        unitaryEquiv (P.aliceStep ⟨P.qubits, Nat.lt_succ_self _⟩ x)
          ((branchPair P ψA ψB x y₀ P.qubits le_rfl).1 m)
      let β (y : Y) (m : BitString P.qubits) : EuclideanSpace ℂ (BobReg P.dir P.qubits ιB) :=
        unitaryEquiv (P.bobStep ⟨P.qubits, Nat.lt_succ_self _⟩ y)
          ((branchPair P ψA ψB x₀ y P.qubits le_rfl).2 m)
      have hfin : ∀ x y, P.finalBipartiteState x y =
          ∑ m : BitString P.qubits, prodState (α x m) (β y m) := by
        intro x y
        let e := splitEquiv P.dir P.qubits ιA ιB
        let U := P.aliceStep ⟨P.qubits, Nat.lt_succ_self _⟩ x
        let V := P.bobStep ⟨P.qubits, Nat.lt_succ_self _⟩ y
        have hcomm : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
            (unitaryEquiv (liftBipartiteUnitary e U V)
              (P.stateAt x y P.qubits (Nat.le_succ P.qubits))) =
            WithLp.toLp 2 (((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) *ᵥ
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
                (P.stateAt x y P.qubits (Nat.le_succ P.qubits))).ofLp) := by
          ext p
          change ((Matrix.reindex e.symm e.symm ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ))) *ᵥ
            (P.stateAt x y P.qubits (Nat.le_succ P.qubits)).ofLp) (e.symm p) = _
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.apply_symm_apply]
          change ∑ q, ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) p (e q) * _ =
            ∑ q', ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) p q' *
              (P.stateAt x y P.qubits (Nat.le_succ P.qubits)).ofLp (e.symm q')
          simpa [Function.comp_apply, Equiv.symm_apply_apply] using
            e.sum_comp fun q' => ((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) p q' *
              (P.stateAt x y P.qubits (Nat.le_succ P.qubits)).ofLp (e.symm q')
        change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
            (unitaryEquiv (liftBipartiteUnitary e U V)
              (P.stateAt x y P.qubits (Nat.le_succ P.qubits))) = _
        rw [hcomm, sum_prodState_branchPair P ψA ψB hinit x y P.qubits le_rfl]
        obtain ⟨hAeq, hBeq⟩ := hindep P.qubits le_rfl x y
        rw [hAeq, hBeq]
        ext p
        have hof : (∑ m : BitString P.qubits,
            prodState ((branchPair P ψA ψB x y₀ P.qubits le_rfl).1 m)
              ((branchPair P ψA ψB x₀ y P.qubits le_rfl).2 m)).ofLp =
            ∑ m : BitString P.qubits,
              (prodState ((branchPair P ψA ψB x y₀ P.qubits le_rfl).1 m)
                ((branchPair P ψA ψB x₀ y P.qubits le_rfl).2 m)).ofLp := by
          funext q; simp
        change (((U : Matrix _ _ ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) *ᵥ
          (∑ m : BitString P.qubits,
            prodState ((branchPair P ψA ψB x y₀ P.qubits le_rfl).1 m)
              ((branchPair P ψA ψB x₀ y P.qubits le_rfl).2 m)).ofLp) p = _
        rw [hof, Matrix.mulVec_sum, Finset.sum_apply, ofLp_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [kronecker_mulVec_prodState, prodState_apply]
        simp only [α, β, U, V, unitaryEquiv_apply]
      let SA (x : X) : ℝ := ∑ m : BitString P.qubits, ‖α x m‖ ^ 2
      let SB (y : Y) : ℝ := ∑ m : BitString P.qubits, ‖β y m‖ ^ 2
      have hSAB : ∀ x y, SA x * SB y = (2 : ℝ) ^ P.qubits := fun x y => by
        have h1 : SA x = ∑ m : BitString P.qubits,
            ‖(branchPair P ψA ψB x y P.qubits le_rfl).1 m‖ ^ 2 := by
          obtain ⟨hAeq, _⟩ := hindep P.qubits le_rfl x y
          simp only [SA, α, LinearIsometryEquiv.norm_map, hAeq]
        have h2 : SB y = ∑ m : BitString P.qubits,
            ‖(branchPair P ψA ψB x y P.qubits le_rfl).2 m‖ ^ 2 := by
          obtain ⟨_, hBeq⟩ := hindep P.qubits le_rfl x y
          simp only [SB, β, LinearIsometryEquiv.norm_map, hBeq]
        rw [h1, h2]
        exact norm_sq_sum_branchPair_mul P ψA ψB hψA hψB x y P.qubits le_rfl
      have hSA_pos : ∀ x, 0 < SA x := fun x => by
        have hmul := hSAB x y₀
        have hpos : (0 : ℝ) < (2 : ℝ) ^ P.qubits := by positivity
        have hBnn : 0 ≤ SB y₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hAnn : 0 ≤ SA x := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases hAnn.eq_or_lt with h0 | hlt
        · rw [← h0, zero_mul] at hmul; linarith
        · exact hlt
      have hSB_pos : ∀ y, 0 < SB y := fun y => by
        have hmul := hSAB x₀ y
        have hpos : (0 : ℝ) < (2 : ℝ) ^ P.qubits := by positivity
        have hAnn : 0 ≤ SA x₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hBnn : 0 ≤ SB y := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases hBnn.eq_or_lt with h0 | hlt
        · rw [← h0, mul_zero] at hmul; linarith
        · exact hlt
      let pA (x : X) (a : A) : ℝ :=
        (SA x)⁻¹ * ∑ m : BitString P.qubits, (P.alicePOVM x).prob (α x m) a
      let pB (y : Y) (b : B) : ℝ :=
        (SB y)⁻¹ * ∑ m : BitString P.qubits, (P.bobPOVM y).prob (β y m) b
      have hpA_nonneg : ∀ x a, 0 ≤ pA x a := fun x a =>
        mul_nonneg (inv_nonneg.mpr (hSA_pos x).le)
          (Finset.sum_nonneg fun m _ => POVM.prob_nonneg _ _ _)
      have hpB_nonneg : ∀ y b, 0 ≤ pB y b := fun y b =>
        mul_nonneg (inv_nonneg.mpr (hSB_pos y).le)
          (Finset.sum_nonneg fun m _ => POVM.prob_nonneg _ _ _)
      have hpA_sum : ∀ x, ∑ a, pA x a = 1 := fun x => by
        simp only [pA, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsum : ∀ m, ∑ a, (P.alicePOVM x).prob (α x m) a = ‖α x m‖ ^ 2 := fun m => by
          rw [POVM.sum_prob]
        simp_rw [hsum]
        exact inv_mul_cancel₀ (hSA_pos x).ne'
      have hpB_sum : ∀ y, ∑ b, pB y b = 1 := fun y => by
        simp only [pB, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsum : ∀ m, ∑ b, (P.bobPOVM y).prob (β y m) b = ‖β y m‖ ^ 2 := fun m => by
          rw [POVM.sum_prob]
        simp_rw [hsum]
        exact inv_mul_cancel₀ (hSB_pos y).ne'
      let qA (x : X) : PMF A :=
        PMF.ofFintype (fun a => ENNReal.ofReal (pA x a)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hpA_nonneg x a), hpA_sum x,
            ENNReal.ofReal_one])
      let qB (y : Y) : PMF B :=
        PMF.ofFintype (fun b => ENNReal.ofReal (pB y b)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hpB_nonneg y b), hpB_sum y,
            ENNReal.ofReal_one])
      have hpt : ∀ x y a b,
          (P.answers x y (a, b)).toReal ≤ (2 : ℝ) ^ (2 * P.qubits) * (pA x a * pB y b) := by
        intro x y a b
        rw [P.answers_apply_toReal x y a b, hfin x y]
        have hcs := kronecker_povm_prob_sum_prodState_le (P.alicePOVM x) (P.bobPOVM y) a b
          (α x) (β y)
        rw [card_bitString] at hcs
        have hdiag : ∑ m : BitString P.qubits,
            (P.alicePOVM x).prob (α x m) a * (P.bobPOVM y).prob (β y m) b ≤
            (∑ m : BitString P.qubits, (P.alicePOVM x).prob (α x m) a) *
              (∑ m : BitString P.qubits, (P.bobPOVM y).prob (β y m) b) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_le_sum fun m₁ _ => ?_
          exact Finset.single_le_sum (f := fun m₂ =>
              (P.alicePOVM x).prob (α x m₁) a * (P.bobPOVM y).prob (β y m₂) b)
            (fun m₂ _ => mul_nonneg (POVM.prob_nonneg _ _ _) (POVM.prob_nonneg _ _ _))
            (Finset.mem_univ m₁)
        calc ((P.alicePOVM x).kronecker (P.bobPOVM y)).prob
              (∑ m, prodState (α x m) (β y m)) (a, b)
            ≤ (2 : ℝ) ^ P.qubits *
                ∑ m, (P.alicePOVM x).prob (α x m) a * (P.bobPOVM y).prob (β y m) b := hcs
          _ ≤ (2 : ℝ) ^ P.qubits *
                ((∑ m, (P.alicePOVM x).prob (α x m) a) *
                  (∑ m, (P.bobPOVM y).prob (β y m) b)) :=
              mul_le_mul_of_nonneg_left hdiag (by positivity)
          _ = (2 : ℝ) ^ (2 * P.qubits) * (pA x a * pB y b) := by
              dsimp only [pA, pB]
              calc (2 : ℝ) ^ P.qubits *
                    ((∑ m, (P.alicePOVM x).prob (α x m) a) *
                      (∑ m, (P.bobPOVM y).prob (β y m) b))
                  = (2 : ℝ) ^ P.qubits * (SA x * SB y) *
                      (((SA x)⁻¹ * ∑ m, (P.alicePOVM x).prob (α x m) a) *
                        ((SB y)⁻¹ * ∑ m, (P.bobPOVM y).prob (β y m) b)) := by
                    have hneA := (hSA_pos x).ne'
                    have hneB := (hSB_pos y).ne'
                    field_simp [hneA, hneB]
                _ = (2 : ℝ) ^ (2 * P.qubits) *
                      (((SA x)⁻¹ * ∑ m, (P.alicePOVM x).prob (α x m) a) *
                        ((SB y)⁻¹ * ∑ m, (P.bobPOVM y).prob (β y m) b)) := by
                    rw [hSAB x y, ← pow_add, two_mul]
      have hwin_le : P.gameWinProb G ≤
          (2 : ℝ) ^ (2 * P.qubits) *
            G.answersWinProb (fun x y => (qA x).bind fun a => (qB y).map fun b => (a, b)) := by
        rw [P.gameWinProb_eq_sum G, TwoProverGame.answersWinProb_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (2 * P.qubits)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hqab : (((qA x).bind fun a' => (qB y).map fun b' => (a', b')) (a, b)).toReal =
            pA x a * pB y b := by
          rw [Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
          simp [qA, qB, ENNReal.toReal_ofReal (hpA_nonneg x a),
            ENNReal.toReal_ofReal (hpB_nonneg y b)]
        rw [hqab]
        split_ifs
        · exact hpt x y a b
        · simp
      exact hwin_le.trans
        (mul_le_mul_of_nonneg_left (answersWinProb_prod_le_value G qA qB) (by positivity))
    · have : IsEmpty Y := not_nonempty_iff.mp hneY
      have h0 : P.gameWinProb G = 0 := by
        rw [P.gameWinProb_eq_sum G]
        simp
      rw [h0]; exact mul_nonneg (by positivity) G.value_nonneg
  · have : IsEmpty X := not_nonempty_iff.mp hneX
    have h0 : P.gameWinProb G = 0 := by
      rw [P.gameWinProb_eq_sum G]
      simp
    rw [h0]; exact mul_nonneg (by positivity) G.value_nonneg

/-- Any public-coin unentangled quantum protocol communicating at most `q` qubits wins a two-prover
game `G` with probability at most `2^{2q} · G.value` (and hence also `≤ 2^{4q} · G.value`). -/
theorem PublicCoinQuantumProtocol.gameWinProb_le_two_pow_two_mul_value {X Y A B : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (P : PublicCoinQuantumProtocol X Y A B) :
    P.gameWinProb G ≤ (2 : ℝ) ^ (2 * P.qubits) * G.value := by
  refine P.gameWinProb_le_of_forall (mul_nonneg (by positivity) G.value_nonneg) fun r _ => ?_
  calc (P.proto r).gameWinProb G
      ≤ (2 : ℝ) ^ (2 * (P.proto r).qubits) * G.value :=
        (P.proto r).gameWinProb_le_two_pow_two_mul_value G (P.unentangled r)
    _ ≤ (2 : ℝ) ^ (2 * P.qubits) * G.value :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 (P.qubits_le r))) G.value_nonneg

/-- Paper-stated `2^{4q}` corollary (`body.tex:181`): `P.gameWinProb G ≤ 2^{4q} · G.value`. -/
theorem PublicCoinQuantumProtocol.gameWinProb_le_two_pow_four_mul_value {X Y A B : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) (P : PublicCoinQuantumProtocol X Y A B) :
    P.gameWinProb G ≤ (2 : ℝ) ^ (4 * P.qubits) * G.value :=
  (P.gameWinProb_le_two_pow_two_mul_value G).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) G.value_nonneg)

/-- **Theorem 8** (quantitative decay, `body.tex:153-183`):
any public-coin unentangled quantum protocol for `magicSquare.pow n` communicating at most `q`
qubits wins with probability at most `2^{2q - c n}` (where `c = magicSquareDecayConst > 0`). -/
theorem theorem_lower_bound_decay (n : ℕ)
    (P : PublicCoinQuantumProtocol (Fin n → Fin 3) (Fin n → Fin 3)
      (Fin n → Bool × Bool × Bool) (Fin n → Bool × Bool × Bool)) :
    P.gameWinProb (TwoProverGame.magicSquare.pow n) ≤
      (2 : ℝ) ^ ((2 * P.qubits : ℝ) - magicSquareDecayConst * n) := by
  calc P.gameWinProb (TwoProverGame.magicSquare.pow n)
      ≤ (2 : ℝ) ^ (2 * P.qubits) * (TwoProverGame.magicSquare.pow n).value :=
        P.gameWinProb_le_two_pow_two_mul_value _
    _ ≤ (2 : ℝ) ^ (2 * P.qubits) * (2 : ℝ) ^ (-magicSquareDecayConst * n) :=
        mul_le_mul_of_nonneg_left (lemma_parallel_repetition_magic_explicit n) (by positivity)
    _ = (2 : ℝ) ^ ((2 * P.qubits : ℕ) : ℝ) * (2 : ℝ) ^ (-magicSquareDecayConst * n) := by
        rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((2 * P.qubits : ℝ) - magicSquareDecayConst * n) := by
        rw [← Real.rpow_add zero_lt_two]; push_cast; congr 1; ring

/-- **Theorem 8** (subexponential-success form, `body.tex:153-183`):
if a family of public-coin unentangled quantum protocols `P_n` wins `magicSquare.pow n` with
probability `≥ 2^{-f(n)}` where `f(n) = o(n)`, then `P_n.qubits = Ω(n)`. -/
theorem theorem_lower_bound
    (P : (n : ℕ) → PublicCoinQuantumProtocol (Fin n → Fin 3) (Fin n → Fin 3)
      (Fin n → Bool × Bool × Bool) (Fin n → Bool × Bool × Bool))
    (f : ℕ → ℝ) (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0))
    (hwin : ∀ᶠ n in atTop,
      (2 : ℝ) ^ (-f n) ≤ (P n).gameWinProb (TwoProverGame.magicSquare.pow n)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, c' * n ≤ ((P n).qubits : ℝ) := by
  refine ⟨magicSquareDecayConst / 4, by linarith [magicSquareDecayConst_pos], ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, f n / n < magicSquareDecayConst / 2 :=
    hf.eventually (Iio_mem_nhds (half_pos magicSquareDecayConst_pos))
  filter_upwards [hwin, hsmall, eventually_gt_atTop 0] with n hwn hfn hn0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hfn' : f n < (magicSquareDecayConst / 2) * n := (div_lt_iff₀ hnR).mp hfn
  have hdec := theorem_lower_bound_decay n (P n)
  have hpow : (2 : ℝ) ^ (-f n) ≤ (2 : ℝ) ^ ((2 * (P n).qubits : ℝ) - magicSquareDecayConst * n) :=
    hwn.trans hdec
  have hexp : -f n ≤ (2 * (P n).qubits : ℝ) - magicSquareDecayConst * n :=
    (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow
  linarith

/-- **Theorem 8** (bounded-error complexity form): `Q_2^{pub}(magicSquare^{\otimes n}) = Ω(n)`
for every error parameter `ε < 1`. -/
theorem theorem_lower_bound_complexity {ε : ℝ} (hε : ε < 1) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.floor (c' * n) : ℕ∞) ≤
        quantumPubComplexity ε (TwoProverGame.magicSquare.pow n).accepts := by
  refine ⟨magicSquareDecayConst / 4, by linarith [magicSquareDecayConst_pos], ?_⟩
  have hpos : 0 < 1 - ε := sub_pos.mpr hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-Real.logb 2 (1 - ε) / (magicSquareDecayConst / 2))
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine le_quantumPubComplexity_iff.mpr fun P hP => ?_
  have h1 : 1 - ε ≤ P.gameWinProb (TwoProverGame.magicSquare.pow n) :=
    P.one_sub_le_gameWinProb_of_solves hP
  have h2 := theorem_lower_bound_decay n P
  have h3 : (2 : ℝ) ^ Real.logb 2 (1 - ε) ≤
      (2 : ℝ) ^ ((2 * P.qubits : ℝ) - magicSquareDecayConst * n) := by
    rw [Real.rpow_logb zero_lt_two (by norm_num) hpos]
    exact h1.trans h2
  have h4 : Real.logb 2 (1 - ε) ≤ (2 * P.qubits : ℝ) - magicSquareDecayConst * n :=
    (Real.rpow_le_rpow_left_iff one_lt_two).mp h3
  have hn' : -Real.logb 2 (1 - ε) / (magicSquareDecayConst / 2) < n :=
    hN₀.trans_le (Nat.cast_le.mpr hn)
  have hmul := (div_lt_iff₀ (half_pos magicSquareDecayConst_pos)).mp hn'
  have hq : (magicSquareDecayConst / 4) * n ≤ P.qubits := by linarith
  exact_mod_cast Nat.floor_le_of_le hq

/-! ### Theorem 1 (`thm:main`): Maximum separation with vs. without shared entanglement -/

/-- **Theorem 1** (`main.tex:117-119`, `body.tex:187-191`):
there exists a family of total relations `R_n` on `O(n)`-bit inputs (namely the `n`-fold parallel
repetition of the magic square game) such that:
1. `Q^*(R_n) = 0` with zero error for every `n`;
2. `Q_2^{pub}(R_n) ≤ 2 n` with zero error for every `n`;
3. `Q_2^{pub}(R_n) = Ω(n)` for every bounded error `ε < 1` (and even for `2^{-o(n)}` success). -/
theorem theorem_main {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∀ n : ℕ, entangledComplexity 0 (TwoProverGame.magicSquare.pow n).accepts = 0) ∧
    (∀ n : ℕ, quantumPubComplexity ε (TwoProverGame.magicSquare.pow n).accepts ≤ 2 * n) ∧
    (∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.floor (c' * n) : ℕ∞) ≤
        quantumPubComplexity ε (TwoProverGame.magicSquare.pow n).accepts) :=
  ⟨fun n => entangledComplexity_magicSquarePow_eq_zero n le_rfl,
   fun n => quantumPubComplexity_magicSquarePow_le n hε0,
   theorem_lower_bound_complexity hε1⟩

/-! ### Theorem 2 (`thm:function`): No zero-vs-nonzero separation for functions -/

/-- The relation corresponding to computing a (possibly partial) function `F : X → Y → Z` on
promised inputs `S : X → Y → Prop`, where both Alice and Bob must output `F x y`. -/
@[expose] def promiseFuncRel {X Y Z : Type*} (S : X → Y → Prop) (F : X → Y → Z) :
    X → Y → Z → Z → Prop :=
  fun x y a b => S x y → a = F x y ∧ b = F x y

/-- The relation corresponding to computing a total function `F : X → Y → Z`, where both Alice and
Bob must output `F x y`. -/
@[expose] def funcRel {X Y Z : Type*} (F : X → Y → Z) : X → Y → Z → Z → Prop :=
  fun x y a b => a = F x y ∧ b = F x y

/-- Any zero-communication `QuantumStrategy` is non-signaling: Alice's marginal depends only on
`x` and Bob's marginal depends only on `y`. -/
noncomputable def QuantumStrategy.toNonSignaling {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) : NonSignalingStrategy X Y A B where
  answers := S.answers
  alice_marginal_eq x y₁ y₂ := by
    classical
    have hmarg : ∀ y a, ((S.answers x y).map Prod.fst) a =
        ENNReal.ofReal
          (star S.state.ofLp ⬝ᵥ
            (((S.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ S.state.ofLp)).re := by
      intro y a
      rw [PMF.map_apply]
      have htsum : (∑' p : A × B, if a = p.1 then S.answers x y p else 0) =
          ∑ b : B, S.answers x y (a, b) := by
        rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htsum]
      have hprob : ∀ b, S.answers x y (a, b) = ENNReal.ofReal (S.prob x y a b) := fun b => by
        rw [QuantumStrategy.answers, POVM.measure_apply, QuantumStrategy.prob]
      simp_rw [hprob]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => S.prob_nonneg x y a b)]
      congr 1
      have hsum : ∑ b : B, S.prob x y a b =
          (star S.state.ofLp ⬝ᵥ
            (((S.alice x).effect a ⊗ₖ ∑ b : B, (S.bob y).effect b) *ᵥ S.state.ofLp)).re := by
        have hkron : ∑ b : B, ((S.alice x).effect a ⊗ₖ (S.bob y).effect b) =
            (S.alice x).effect a ⊗ₖ ∑ b : B, (S.bob y).effect b := by
          ext ⟨i, k⟩ ⟨i', k'⟩
          simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
        simp only [QuantumStrategy.prob_eq, ← Complex.re_sum, ← dotProduct_sum,
          ← Matrix.sum_mulVec, hkron]
      rw [hsum, (S.bob y).sum_effect]
    ext a
    rw [hmarg y₁ a, hmarg y₂ a]
  bob_marginal_eq x₁ x₂ y := by
    classical
    have hmarg : ∀ x b, ((S.answers x y).map Prod.snd) b =
        ENNReal.ofReal
          (star S.state.ofLp ⬝ᵥ
            (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re := by
      intro x b
      rw [PMF.map_apply]
      have htsum : (∑' p : A × B, if b = p.2 then S.answers x y p else 0) =
          ∑ a : A, S.answers x y (a, b) := by
        rw [tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htsum]
      have hprob : ∀ a, S.answers x y (a, b) = ENNReal.ofReal (S.prob x y a b) := fun a => by
        rw [QuantumStrategy.answers, POVM.measure_apply, QuantumStrategy.prob]
      simp_rw [hprob]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => S.prob_nonneg x y a b)]
      congr 1
      have hsum : ∑ a : A, S.prob x y a b =
          (star S.state.ofLp ⬝ᵥ
            (((∑ a : A, (S.alice x).effect a) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re := by
        have hkron : ∑ a : A, ((S.alice x).effect a ⊗ₖ (S.bob y).effect b) =
            (∑ a : A, (S.alice x).effect a) ⊗ₖ (S.bob y).effect b := by
          ext ⟨i, k⟩ ⟨i', k'⟩
          simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
        simp only [QuantumStrategy.prob_eq, ← Complex.re_sum, ← dotProduct_sum,
          ← Matrix.sum_mulVec, hkron]
      rw [hsum, (S.alice x).sum_effect]
    ext b
    rw [hmarg x₁ b, hmarg x₂ b]

/-- A probability distribution on a finite type has at most one outcome with mass strictly greater
than `1 / 2`. -/
private theorem eq_of_pmf_gt_half {α : Type*} [Finite α] {p : PMF α} {a b : α}
    (ha : (1 / 2 : ℝ) < (p a).toReal) (hb : (1 / 2 : ℝ) < (p b).toReal) : a = b := by
  classical
  have := Fintype.ofFinite α
  by_contra hne
  have hsum : ∑ c : α, (p c).toReal = 1 := Probability.PMF.sum_toReal p
  have h2 : (p a).toReal + (p b).toReal ≤ ∑ c : α, (p c).toReal := by
    have hsub : ({a, b} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c => (p c).toReal) hsub
      fun c _ _ => ENNReal.toReal_nonneg
    simpa [Finset.sum_pair hne] using hle
  linarith

/-- If a non-signaling correlation solves a (possibly partial) function `F` on promise `S` with
error `ε < 1/2`, then there exist deterministic local functions `f : X → Z` and `g : Y → Z`
(Carol and Dave outputting the unique mode of each marginal) computing `F` with zero error. -/
theorem exists_deterministic_of_nonSignaling_promiseFunc {X Y Z : Type*} [Finite Z] [Nonempty Z]
    {S : X → Y → Prop} {F : X → Y → Z} {ε : ℝ} (hε : ε < 1 / 2)
    (N : NonSignalingStrategy X Y Z Z) (hN : N.Solves ε (promiseFuncRel S F)) :
    ∃ (f : X → Z) (g : Y → Z), ∀ x y, S x y → f x = F x y ∧ g y = F x y := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hmarg_gt : ∀ x y, S x y →
      (1 / 2 : ℝ) < (((N.answers x y).map Prod.fst) (F x y)).toReal ∧
      (1 / 2 : ℝ) < (((N.answers x y).map Prod.snd) (F x y)).toReal := by
    intro x y hS
    have herr := hN x y
    have hgood : 1 - ε ≤ ((N.answers x y).toOuterMeasure
        {ab | ab.1 = F x y ∧ ab.2 = F x y}).toReal := by
      have htot := Probability.PMF.toOuterMeasure_toReal_add_compl (N.answers x y)
        {ab | ab.1 = F x y ∧ ab.2 = F x y}
      have hsub : ({ab : Z × Z | ab.1 = F x y ∧ ab.2 = F x y})ᶜ ⊆
          {ab | ¬ promiseFuncRel S F x y ab.1 ab.2} := by
        intro ab hab hrel
        exact hab (hrel hS)
      have hle : ((N.answers x y).toOuterMeasure
          ({ab : Z × Z | ab.1 = F x y ∧ ab.2 = F x y})ᶜ).toReal ≤ ε :=
        (Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans herr
      linarith
    have hgt : (1 / 2 : ℝ) < ((N.answers x y).toOuterMeasure
        {ab | ab.1 = F x y ∧ ab.2 = F x y}).toReal := by linarith
    constructor
    · refine hgt.trans_le ?_
      have hsub : {ab : Z × Z | ab.1 = F x y ∧ ab.2 = F x y} ⊆ {ab | ab.1 = F x y} :=
        fun _ h => h.1
      have hle := Probability.PMF.toOuterMeasure_toReal_mono (N.answers x y) hsub
      refine hle.trans_eq ?_
      have heq : (N.answers x y).toOuterMeasure {ab | ab.1 = F x y} =
          ((N.answers x y).map Prod.fst) (F x y) := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        rfl
      rw [heq]
    · refine hgt.trans_le ?_
      have hsub : {ab : Z × Z | ab.1 = F x y ∧ ab.2 = F x y} ⊆ {ab | ab.2 = F x y} :=
        fun _ h => h.2
      have hle := Probability.PMF.toOuterMeasure_toReal_mono (N.answers x y) hsub
      refine hle.trans_eq ?_
      have heq : (N.answers x y).toOuterMeasure {ab | ab.2 = F x y} =
          ((N.answers x y).map Prod.snd) (F x y) := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        rfl
      rw [heq]
  let f (x : X) : Z :=
    if h : ∃ y, S x y then F x h.choose else z₀
  let g (y : Y) : Z :=
    if h : ∃ x, S x y then F h.choose y else z₀
  refine ⟨f, g, fun x y hS => ?_⟩
  have hexY : ∃ y', S x y' := ⟨y, hS⟩
  have hexX : ∃ x', S x' y := ⟨x, hS⟩
  constructor
  · simp only [f, hexY, ↓reduceDIte]
    have h1 := (hmarg_gt x hexY.choose hexY.choose_spec).1
    have h2 := (hmarg_gt x y hS).1
    rw [N.alice_marginal_eq x hexY.choose y] at h1
    exact eq_of_pmf_gt_half h1 h2
  · simp only [g, hexX, ↓reduceDIte]
    have h1 := (hmarg_gt hexX.choose y hexX.choose_spec).2
    have h2 := (hmarg_gt x y hS).2
    rw [N.bob_marginal_eq hexX.choose x y] at h1
    exact eq_of_pmf_gt_half h1 h2

/-- **Theorem 2** (general partial/promise function form, `main.tex:144-146`,
`body.tex:195-213`): for any partial function `F : X → Y → Z` on promise `S`, if
`Q^*_ε(F) = 0` for some `ε < 1/2`, then `Q_2(F) = 0` with zero error (and no entanglement). -/
theorem theorem_function_promise {X Y Z : Type*} [Fintype Z] [Nonempty Z]
    (S : X → Y → Prop) (F : X → Y → Z) {ε : ℝ} (hε : ε < 1 / 2)
    (hQ : entangledComplexity ε (promiseFuncRel S F) = 0) :
    quantumComplexity 0 (promiseFuncRel S F) = 0 := by
  classical
  obtain ⟨dA, dB, P, hP, hq⟩ := entangledComplexity_eq_zero_iff.mp hQ
  let N := QuantumStrategy.toNonSignaling (P.toQuantumStrategy hq)
  have hN : N.Solves ε (promiseFuncRel S F) := fun x y => by
    change (((P.toQuantumStrategy hq).answers x y).toOuterMeasure _).toReal ≤ ε
    rw [P.answers_eq_toQuantumStrategy hq x y]
    exact hP x y
  obtain ⟨f, g, hfg⟩ := exists_deterministic_of_nonSignaling_promiseFunc hε N hN
  refine le_antisymm ?_ bot_le
  let P₀ : QuantumProtocol X Y Z Z (Fin 1) (Fin 1) :=
    QuantumProtocol.ofQuantumStrategy (QuantumStrategy.ofDeterministic f g)
  have hU₀ : P₀.IsUnentangled := by
    refine ⟨ket (0 : Fin 1), ket (0 : Fin 1), norm_ket 0, norm_ket 0, ?_⟩
    rw [prodState_ket]
    rfl
  have hsol : P₀.Solves 0 (promiseFuncRel S F) := by
    intro x y
    rw [P₀.errorProb_eq_zero_of_answers_pure
      (by rw [QuantumProtocol.answers_ofQuantumStrategy, QuantumStrategy.answers_ofDeterministic])
      (hfg x y)]
  simpa [P₀, QuantumProtocol.qubits_ofQuantumStrategy] using quantumComplexity_le P₀ hU₀ hsol

/-- **Theorem 2** (`main.tex:144-146`, `body.tex:195-213`):
for any total function `F : X → Y → Z`, if `Q^*_ε(F) = 0` for some `ε < 1/2`, then
`Q_2(F) = 0` (even with zero error). -/
theorem theorem_function {X Y Z : Type*} [Fintype Z] [Nonempty Z]
    (F : X → Y → Z) {ε : ℝ} (hε : ε < 1 / 2)
    (hQ : entangledComplexity ε (funcRel F) = 0) :
    quantumComplexity 0 (funcRel F) = 0 := by
  have heq : funcRel F = promiseFuncRel (fun _ _ => True) F := by
    funext x y a b; simp [funcRel, promiseFuncRel]
  rw [heq] at hQ ⊢
  exact theorem_function_promise (fun _ _ => True) F hε hQ

end Papers.arxiv_2505_16457
