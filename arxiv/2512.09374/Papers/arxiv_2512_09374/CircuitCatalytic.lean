module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticHashCompressWitness
public import Papers.arxiv_2512_09374.CircuitCatalyticOracle
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Catalytic Derandomization of `SAC^1` / `LogCFL` Isolation (`circuit.tex`)

This module combines the compiled unambiguous `AuxPDA` oracle `circuitOracle_spec`
(`CircuitCatalyticOracle.lean`), the catalytic hash-compression engine
`CatalyticHashCompressCompile` / `CatalyticHashCompressWitness`, and `filter_range_bad_circuit_le`
(`CircuitCatalyticCore.lean`) to prove all main results of `circuit.tex`:

* **`lemma_sac1_of_constructible` / `lemma_sac1`** (`Lemma \ref{lemma:sac1}`,
  `circuit.tex:88-175`):
  native `CatalyticOracleTM` in
  `CTISP[poly(n), log n, log^{2-α} n]^{UAuxPDA-TISP[poly(n), log^{1+α} n]}` computing `⌈ℓ/Δ⌉` hash
  seeds whose `circuitWeight` is min-isolating for the normal-form layered `SAC^1` circuit
  `auxPDACircuit` with weights bounded by `poly(2^{log^{1+α} n})`, together with the proof-tree
  existence decision bit.
* **`thm_cir_of_constructible` / `thm_cir`** (`Theorem \ref{thm:cir}`, `circuit.tex:177-183`):
  `LogCFL ⊆ CTISP[poly(n), log n, log^{2-α} n]^{UAuxPDA-TISP[poly(n), log^{1+α} n]}` for all
  `α ∈ [0, 1/2]`.
* **`cor_cir`** (`Corollary`, `circuit.tex:184-191`):
  1. `LogCFL ⊆ CTISP[poly(n), log n, log² n] ↔ UAuxPDA ⊆ CTISP[poly(n), log n, log² n]`.
  2. `LogCFL ⊆ CSPACE[log n, log² n] ↔ UAuxPDA ⊆ CSPACE[log n, log² n]`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

/-! ### 1. Monotonicity, Seed-Space Density, Depth Bounds, and Weight Bounds -/

section CircuitHelpers

private theorem isMinIsolatingUpto_mono {G : Type*} {C : LayeredSemiUnboundedCircuit G}
    {w : G → ℕ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : IsMinIsolatingUpto C w k₂) :
    IsMinIsolatingUpto C w k₁ :=
  fun g hgl hev => h g (by omega) hev

private theorem circuit_cwSeedSpace_and_ratio (k mStack mState cSpace At Dt n Δ : ℕ) :
    let L0 := Nat.log2 n + 1
    let C_B := circLogCB k mStack mState cSpace At Dt
    let cHash := 2 * C_B + 20
    let b := cHash * L0
    let s := cSpace * L0
    let tVal := At * (n + 1) ^ Dt
    let R := compiledRounds tVal
    let ℓ := R + 2
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let r := (N + 1) ^ 5
    Δ ≤ ℓ →
    cwSeedSpace N r ≤ 2 ^ b ∧ 2 * (Δ * N ^ 2) * 2 ^ L0 ≤ r := by
  intro L0 C_B cHash b s tVal R ℓ S N r hΔℓ
  have hEst := circuit_poly_estimates k mStack mState cSpace At Dt n
  set Bmax := circuitBmax k mStack mState cSpace At Dt n
  have hPB : 2 * cwPrimeBase N r ≤ Bmax := (hEst.1 n le_rfl).1
  have hp_le : cwPrime N r ≤ Bmax := ((cwPrime_spec N r).2.2).trans hPB
  have hLogB : Nat.log2 Bmax + 1 ≤ C_B * L0 := hEst.2.2.2.2
  have hM_le : cwSeedSpace N r ≤ 2 ^ b := by
    have h1 : cwSeedSpace N r ≤ (cwPrime N r) ^ 2 := by
      dsimp only [cwSeedSpace_eq]; rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have h2 : (cwPrime N r) ^ 2 ≤ Bmax ^ 2 := Nat.pow_le_pow_left hp_le 2
    have h3 : Bmax ≤ 2 ^ (Nat.log2 Bmax + 1) := (Nat.lt_log2_self (n := Bmax)).le
    have h4 : Bmax ^ 2 ≤ 2 ^ (2 * (Nat.log2 Bmax + 1)) := by
      calc Bmax ^ 2 ≤ (2 ^ (Nat.log2 Bmax + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = 2 ^ (2 * (Nat.log2 Bmax + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have h5 : 2 * (Nat.log2 Bmax + 1) ≤ b := by
      have hm : 2 * (Nat.log2 Bmax + 1) ≤ 2 * (C_B * L0) := Nat.mul_le_mul_left 2 hLogB
      have hb : b = 2 * (C_B * L0) + 20 * L0 := by dsimp only [b, cHash]; ring
      omega
    exact h1.trans (h2.trans (h4.trans (Nat.pow_le_pow_right two_pos h5)))
  refine ⟨hM_le, ?_⟩
  have hnS : n + 2 ≤ S := n_add_two_le_surfCard mStack mState k n s
  have hSN : S + 3 ≤ N := le_balancedGateCount S R
  have hN4 : 4 ≤ N := by omega
  have hR_le_N : 2 * R + 4 ≤ N := by
    have hS2 : 4 ≤ S * S := by nlinarith
    have h1 : 2 + (R + 1) * (S * S) ≤ N := by dsimp only [N]; unfold balancedGateCount; omega
    have h2 : (R + 1) * 4 ≤ (R + 1) * (S * S) := Nat.mul_le_mul_left _ hS2
    omega
  have hΔ_N : Δ ≤ N := hΔℓ.trans (by dsimp only [ℓ]; omega)
  have h2L0_le : 2 ^ L0 ≤ 2 * N := by
    have h0 : 2 ^ Nat.log2 n ≤ n + 1 := by
      by_cases hn0 : n = 0
      · simp [hn0]
      · exact (Nat.log2_self_le hn0).trans (Nat.le_succ n)
    have h1 : 2 ^ L0 ≤ 2 * (n + 1) := by dsimp only [L0]; rw [pow_succ']; omega
    omega
  calc 2 * (Δ * N ^ 2) * 2 ^ L0
      ≤ 2 * (N * N ^ 2) * (2 * N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hΔ_N)) h2L0_le
    _ = 4 * N ^ 4 := by ring
    _ ≤ N * N ^ 4 := Nat.mul_le_mul_right _ hN4
    _ = N ^ 5 := by ring
    _ ≤ (N + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ N) 5

private theorem circuit_ellFn_bounds (At Dt : ℕ) :
    let dL := 6 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
    let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
    (∀ n, 1 ≤ ℓFn n) ∧
    (∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1)) ∧
    ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1) := by
  intro dL ℓFn
  refine ⟨fun _ => by dsimp only [ℓFn]; omega, fun n => ?_, ?_⟩
  · set L0 := Nat.log2 n + 1
    have hL0 : 1 ≤ L0 := Nat.succ_pos _
    have hn1 : n + 1 ≤ 2 ^ L0 := Nat.lt_log2_self
    have hpow : (n + 1) ^ Dt ≤ 2 ^ (Dt * L0) := by
      calc (n + 1) ^ Dt ≤ (2 ^ L0) ^ Dt := Nat.pow_le_pow_left hn1 Dt
        _ = 2 ^ (Dt * L0) := by rw [← pow_mul, Nat.mul_comm]
    have h1 : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have harg : 4 * (At * (n + 1) ^ Dt) + 3 ≤ (4 * At + 4) * (n + 1) ^ Dt := by
      have : (4 * At + 4) * (n + 1) ^ Dt = 4 * (At * (n + 1) ^ Dt) + 4 * (n + 1) ^ Dt := by ring
      omega
    have hAtLt : 4 * At + 4 < 2 ^ (Nat.log2 (4 * At + 4) + 1) := Nat.lt_log2_self
    have hlt : 4 * (At * (n + 1) ^ Dt) + 3 < 2 ^ (Nat.log2 (4 * At + 4) + 1 + Dt * L0) := by
      calc 4 * (At * (n + 1) ^ Dt) + 3
          ≤ (4 * At + 4) * (n + 1) ^ Dt := harg
        _ < 2 ^ (Nat.log2 (4 * At + 4) + 1) * (n + 1) ^ Dt :=
            Nat.mul_lt_mul_of_pos_right hAtLt (by omega)
        _ ≤ 2 ^ (Nat.log2 (4 * At + 4) + 1) * 2 ^ (Dt * L0) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ (Nat.log2 (4 * At + 4) + 1 + Dt * L0) := (pow_add 2 _ _).symm
    have hlg : Nat.log2 (4 * (At * (n + 1) ^ Dt) + 3) + 1 ≤
        Nat.log2 (4 * At + 4) + 1 + Dt * L0 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow (by omega) hlt
    have hA_mul : Nat.log2 (4 * At + 4) + 1 ≤ (Nat.log2 (4 * At + 4) + 4) * L0 :=
      (by omega : Nat.log2 (4 * At + 4) + 1 ≤ Nat.log2 (4 * At + 4) + 4).trans
        (Nat.le_mul_of_pos_right _ hL0)
    have hdL_exp : dL * L0 =
        6 * ((Nat.log2 (4 * At + 4) + 4) * L0 + Dt * L0) + 10 * L0 := by
      dsimp only [dL]; ring
    dsimp only [ℓFn]; unfold compiledRounds roundsForSize
    omega
  · open Turing.MultiTapeTM.ComputableInSpace in
    obtain ⟨_, hidO⟩ := PolyTimeLinSpace.id (encA := encNat)
    have hid : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length + 1) :=
      ComputableInSpace.of_inO hidO
    have hadd1 := budget_natAdd hid (budget_const 1)
    have hpow := budget_natPow hadd1 Dt
    have hmulAt := budget_natMul (budget_const At) hpow
    have harg := budget_natAdd (budget_natMul (budget_const 4) hmulAt) (budget_const 3)
    have hlog := budget_natSucc (Papers.arxiv_2512_09374.ComputableInSpace.budget_natLog2 harg)
    have hfull := budget_natAdd (budget_natMul (budget_const 6) hlog) (budget_const 2)
    exact hfull.of_enc_eq fun n => by
      dsimp only [ℓFn, id]; unfold compiledRounds roundsForSize; rfl

private theorem circuit_weight_le_pow_log1PlusAlpha (k mStack mState cSpace At Dt cf : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (n Δ : ℕ)
    (hΔ : Δ ≤ cf * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊) :
    let L0 := Nat.log2 n + 1
    let C_B := circLogCB k mStack mState cSpace At Dt
    let Cw := (2 * cf + 2) * (C_B + 4)
    let s := cSpace * L0
    let tVal := At * (n + 1) ^ Dt
    let R := compiledRounds tVal
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let r := (N + 1) ^ 5
    r * (circuitGamma r) ^ Δ ≤ 2 ^ (Cw * (log1PlusAlpha α n + 1)) := by
  intro L0 C_B Cw s tVal R S N r
  have hEst := circuit_poly_estimates k mStack mState cSpace At Dt n
  set Bmax := circuitBmax k mStack mState cSpace At Dt n
  have hr_B : r ≤ Bmax := (hEst.1 n le_rfl).2.2.2.2.2.2.2.1
  have hB4 : 4 ≤ Bmax := hEst.2.1
  have hLogB : Nat.log2 Bmax + 1 ≤ C_B * L0 := hEst.2.2.2.2
  have hL0 : 1 ≤ L0 := Nat.succ_pos _
  have hgamma : circuitGamma r ≤ 2 ^ (4 + C_B * L0) := by
    rw [circuitGamma_eq]
    have h1 : 8 * r + 1 ≤ 16 * Bmax := by omega
    have h2 : Bmax ≤ 2 ^ (C_B * L0) :=
      (Nat.lt_log2_self (n := Bmax)).le.trans (Nat.pow_le_pow_right two_pos hLogB)
    have h3 : 16 * 2 ^ (C_B * L0) = 2 ^ (4 + C_B * L0) := by rw [pow_add]; norm_num
    omega
  have hr_le_g : r ≤ circuitGamma r := by rw [circuitGamma_eq]; omega
  have hpow : r * (circuitGamma r) ^ Δ ≤ 2 ^ ((4 + C_B * L0) * (Δ + 1)) := by
    calc r * (circuitGamma r) ^ Δ
        ≤ circuitGamma r * (circuitGamma r) ^ Δ := Nat.mul_le_mul_right _ hr_le_g
      _ = (circuitGamma r) ^ (Δ + 1) := (pow_succ' _ Δ).symm
      _ ≤ (2 ^ (4 + C_B * L0)) ^ (Δ + 1) := Nat.pow_le_pow_left hgamma _
      _ = 2 ^ ((4 + C_B * L0) * (Δ + 1)) := (pow_mul 2 _ _).symm
  refine hpow.trans (Nat.pow_le_pow_right two_pos ?_)
  have h4CB : 4 + C_B * L0 ≤ (C_B + 4) * L0 := by
    have : (C_B + 4) * L0 = C_B * L0 + 4 * L0 := by ring
    omega
  have hceilL : ⌈(L0 : ℝ) ^ α⌉₊ * L0 ≤ 2 * log1PlusAlpha α n :=
    ceil_rpow_mul_le_log1PlusAlpha hα0 n
  have hL_le : L0 ≤ log1PlusAlpha α n := le_log1PlusAlpha hα0 n
  have hmul1 : (4 + C_B * L0) * Δ ≤ 2 * cf * (C_B + 4) * log1PlusAlpha α n := by
    calc (4 + C_B * L0) * Δ
        ≤ ((C_B + 4) * L0) * (cf * ⌈(L0 : ℝ) ^ α⌉₊) := Nat.mul_le_mul h4CB hΔ
      _ = cf * (C_B + 4) * (⌈(L0 : ℝ) ^ α⌉₊ * L0) := by ring
      _ ≤ cf * (C_B + 4) * (2 * log1PlusAlpha α n) := Nat.mul_le_mul_left _ hceilL
      _ = 2 * cf * (C_B + 4) * log1PlusAlpha α n := by ring
  have hmul2 : (4 + C_B * L0) * 1 ≤ (C_B + 4) * log1PlusAlpha α n := by
    rw [mul_one]; exact h4CB.trans (Nat.mul_le_mul_left _ hL_le)
  have hexp : Cw * (log1PlusAlpha α n + 1) =
      2 * cf * (C_B + 4) * (log1PlusAlpha α n + 1) +
        2 * (C_B + 4) * (log1PlusAlpha α n + 1) := by
    dsimp only [Cw]; ring
  have hA : 2 * cf * (C_B + 4) * log1PlusAlpha α n ≤
      2 * cf * (C_B + 4) * (log1PlusAlpha α n + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hB : (C_B + 4) * log1PlusAlpha α n ≤ 2 * (C_B + 4) * (log1PlusAlpha α n + 1) := by
    have : 2 * (C_B + 4) * (log1PlusAlpha α n + 1) =
        (C_B + 4) * log1PlusAlpha α n + (C_B + 4) * log1PlusAlpha α n + 2 * (C_B + 4) := by ring
    omega
  rw [Nat.mul_add, hexp]; omega

private theorem poly_eval_le_mul_pow_add (p : Polynomial ℕ) :
    ∃ C d, ∀ m, p.eval m ≤ C * m ^ d + C := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun m => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * m ^ i ≤ p.coeff i * (m ^ p.natDegree + 1) := by
    intro i hi
    have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Nat.mul_le_mul_left _ ?_
    by_cases hm : m = 0
    · subst hm; cases i <;> simp
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hi_le).trans (Nat.le_succ _)
  calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * m ^ i
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (m ^ p.natDegree + 1) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (m ^ p.natDegree + 1) :=
        (Finset.sum_mul ..).symm
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * m ^ p.natDegree +
          ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i := by ring

/-- Unified setup connecting `circuitOracle_spec` to `CatalyticHashCompressCompile` and
`CatalyticHashCompressWitness` for any `AuxPDA` circuit family. -/
private theorem circuit_hashComp_setup {β : Type} {enc : β ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn) :
    let C_B := circLogCB k mStack mState cSpace At Dt
    let cHash := 2 * C_B + 20
    let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
    ∃ (A : Set (List Bool)) (pA : Polynomial ℕ)
      (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha α) (fun m => pA.eval m) ∧
      (∀ a hs cand,
        hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 (enc a).length + 1))) →
        (hashCompQuery false (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
          (cHash * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔ good a hs cand = true)) ∧
      (∀ a hs,
        hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 (enc a).length + 1))) →
        (hashCompQuery true (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
          (cHash * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔ eval a hs = true)) ∧
      (∀ a hs,
        hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 (enc a).length + 1)) hs →
        let n := (enc a).length
        let s := cSpace * (Nat.log2 n + 1)
        let tVal := At * (n + 1) ^ Dt
        let C := auxPDACircuit M eStack eState (enc a) s tVal
        let Δ := min (ℓFn n) (ΔFn n)
        let r := (balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal) + 1) ^ 5
        IsMinIsolatingUpto C (circuitWeight C Δ r hs) (ℓFn n) ∧
        (eval a hs = true ↔ C.Eval (auxPDAOutputGate mStack mState k n s tVal))) ∧
      (∀ a hs,
        hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 (enc a).length + 1)) hs →
        ((List.range (2 ^ (cHash * (Nat.log2 (enc a).length + 1)))).filter
          fun h => !good a hs h).length ≤
          2 ^ (cHash * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1))) := by
  classical
  intro C_B cHash ℓFn
  let dL := 6 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
  let cCap := cHash + dL + 10
  obtain ⟨A, pA, hAUA, hAspec⟩ :=
    circuitOracle_spec M eStack eState cSpace At Dt cHash cCap (by dsimp only [cCap]; omega)
      hα0 hα1 ΔFn hΔ
  obtain ⟨hℓ1, hℓle, _⟩ := circuit_ellFn_bounds At Dt
  have hΔ1 : ∀ n, 1 ≤ ΔFn n := hΔ.1
  let good : β → List ℕ → ℕ → Bool := fun a hs cand =>
    decide (hashCompQuery false (enc a)
      (min (ℓFn (enc a).length) (ΔFn (enc a).length))
      (cHash * (Nat.log2 (enc a).length + 1)) hs cand ∈ A)
  let eval : β → List ℕ → Bool := fun a hs =>
    decide (hashCompQuery true (enc a)
      (min (ℓFn (enc a).length) (ΔFn (enc a).length))
      (cHash * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A)
  have hQuerySpec : ∀ (isEval : Bool) (a : β) (hs : List ℕ) (cand : ℕ),
      let n := (enc a).length
      let L0 := Nat.log2 n + 1
      let b := cHash * L0
      let Δ := min (ℓFn n) (ΔFn n)
      let q := (ℓFn n + Δ - 1) / Δ
      let s := cSpace * L0
      let tVal := At * (n + 1) ^ Dt
      let C := auxPDACircuit M eStack eState (enc a) s tVal
      let r := (balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal) + 1) ^ 5
      let mEff := if isEval then hs.length else hs.length + 1
      (∀ h ∈ hs, h < 2 ^ b) → cand < 2 ^ b →
      mEff ≤ q → (isEval = true → hs.length = q) →
      (isEval = false →
        (hashCompQuery false (enc a) Δ b hs cand ∈ A ↔
          IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [cand])) ((hs.length + 1) * Δ))) ∧
      (isEval = true →
        (hashCompQuery true (enc a) Δ b hs cand ∈ A ↔
          IsMinIsolatingUpto C (circuitWeight C Δ r hs) (ℓFn n) ∧
          C.Eval (auxPDAOutputGate mStack mState k n s tVal))) := by
    intro isEval a hs cand n L0 b Δ q s tVal C r mEff hhsLt hcandLt hmEff hEvEq
    set input := hashCompQuery isEval (enc a) Δ b hs cand
    have hInGe : n ≤ input.length := by
      simp only [input, hashCompQuery_eq, encPair_apply, encBits_apply, List.length_append]
      omega
    have hL0_le : L0 ≤ Nat.log2 input.length + 1 := Nat.succ_le_succ (nat_log2_mono hInGe)
    set L := Nat.log2 input.length + 1
    set cap := cCap * L + 20
    have hΔpos : 1 ≤ Δ := le_min (hℓ1 n) (hΔ1 n)
    have hΔle : Δ ≤ ΔFn n := min_le_right ..
    have hb1 : 1 ≤ b := by
      have : 1 ≤ L0 := Nat.succ_pos _
      have : 1 ≤ cHash := by dsimp only [cHash]; omega
      exact Nat.mul_pos (by omega) (by omega)
    have hbLe : b ≤ cHash * L := Nat.mul_le_mul_left cHash hL0_le
    have hq_le_ℓ : q ≤ ℓFn n := by
      have hlt : ℓFn n + Δ - 1 < (ℓFn n + 1) * Δ := by
        rw [Nat.add_mul, one_mul]
        have : ℓFn n ≤ ℓFn n * Δ := Nat.le_mul_of_pos_right _ hΔpos
        omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
    have hL0_cap : L0 ≤ cap := by
      have : 1 ≤ cCap := by dsimp only [cCap]; omega
      calc L0 ≤ L := hL0_le
        _ ≤ cCap * L := Nat.le_mul_of_pos_left L (by omega)
        _ ≤ cap := Nat.le_add_right _ 20
    have hLenN : (encNat n).length ≤ cap := by
      have h1 : (encNat n).length ≤ L0 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_log2_self
      exact h1.trans hL0_cap
    have hLenΔ : (encNat Δ).length ≤ cap := by
      have h1 : (encNat Δ).length ≤ Δ := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : Δ ≤ dL * L0 := (min_le_left ..).trans (hℓle n)
      have h3 : dL * L0 ≤ cCap * L := Nat.mul_le_mul (by dsimp only [cCap]; omega) hL0_le
      exact (h1.trans h2).trans (h3.trans (Nat.le_add_right _ 20))
    have hLenB : (encNat b).length ≤ cap := by
      have h1 : (encNat b).length ≤ b := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : b ≤ cCap * L := hbLe.trans (Nat.mul_le_mul_right L (by dsimp only [cCap]; omega))
      exact h1.trans (h2.trans (Nat.le_add_right _ 20))
    have hLenM : (encNat hs.length).length ≤ cap := by
      have h1 : (encNat hs.length).length ≤ hs.length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : hs.length ≤ dL * L0 := by
        have hm' : hs.length ≤ mEff := by dsimp only [mEff]; split_ifs <;> omega
        exact (hm'.trans (hmEff.trans hq_le_ℓ)).trans (hℓle n)
      have h3 : dL * L0 ≤ cCap * L := Nat.mul_le_mul (by dsimp only [cCap]; omega) hL0_le
      exact (h1.trans h2).trans (h3.trans (Nat.le_add_right _ 20))
    have hLenC : (encNat cand).length ≤ cap := by
      have h1 : (encNat cand).length ≤ b := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hcandLt
      have h2 : b ≤ cCap * L := hbLe.trans (Nat.mul_le_mul_right L (by dsimp only [cCap]; omega))
      exact h1.trans (h2.trans (Nat.le_add_right _ 20))
    have hEvLe : isEval = true → ℓFn n ≤ hs.length * Δ := by
      intro ht
      rw [hEvEq ht]
      have hdiv := Nat.div_add_mod (ℓFn n + Δ - 1) Δ
      have hmod := Nat.mod_lt (ℓFn n + Δ - 1) hΔpos
      rw [Nat.mul_comm] at hdiv; dsimp only [q]; omega
    have hSpec := hAspec isEval (enc a) Δ b hs cand hΔpos hΔle hb1 hbLe hhsLt hLenN hLenΔ hLenB
      hLenM hLenC (hmEff.trans hq_le_ℓ) hEvLe
    exact ⟨fun hf => by subst hf; exact hSpec.1 rfl,
      fun ht => by subst ht; exact hSpec.2 rfl⟩
  have hGoodIso : ∀ (a : β) (hs : List ℕ),
      let n := (enc a).length
      let b := cHash * (Nat.log2 n + 1)
      let Δ := min (ℓFn n) (ΔFn n)
      let q := (ℓFn n + Δ - 1) / Δ
      let s := cSpace * (Nat.log2 n + 1)
      let tVal := At * (n + 1) ^ Dt
      let C := auxPDACircuit M eStack eState (enc a) s tVal
      let r := (balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal) + 1) ^ 5
      hs.length ≤ q → IsGoodHashPrefix (good a) b hs →
      IsMinIsolatingUpto C (circuitWeight C Δ r hs) (hs.length * Δ) := by
    intro a hs n b Δ q s tVal C r hlen hpref
    cases hs using List.reverseRecOn with
    | nil =>
      simp only [List.length_nil, zero_mul]
      exact isMinIsolatingUpto_zero C (auxPDACircuit_inNormalForm M eStack eState (enc a) s tVal) _
    | append_singleton init last =>
      have hlen' : init.length + 1 ≤ q := by simpa using hlen
      have hlast_idx : init.length < (init ++ [last]).length := by simp
      have hpref' : ∀ j (hj : j < (init ++ [last]).length),
          (init ++ [last])[j] < 2 ^ b ∧
            good a ((init ++ [last]).take j) (init ++ [last])[j] = true := by
        cases init <;> exact hpref
      have hspec := hpref' init.length hlast_idx
      have htake : (init ++ [last]).take init.length = init := by simp
      have hget : (init ++ [last])[init.length] = last := by simp
      rw [htake, hget] at hspec
      have hinitLt : ∀ h ∈ init, h < 2 ^ b := fun h hh =>
        isGoodHashPrefix_mem_lt hpref h (List.mem_append_left [last] hh)
      have hqs := (hQuerySpec false a init last hinitLt hspec.1 hlen' (fun h => by cases h)).1 rfl
      have hmem : hashCompQuery false (enc a) Δ b init last ∈ A :=
        of_decide_eq_true hspec.2
      simpa only [List.length_append, List.length_singleton] using hqs.mp hmem
  refine ⟨A, pA, good, eval, hAUA,
    fun _ _ _ _ _ => by simp [good],
    fun _ _ _ _ => by simp [eval], ?_, ?_⟩
  · intro a hs hlen hpref
    set n := (enc a).length
    set b := cHash * (Nat.log2 n + 1)
    set Δ := min (ℓFn n) (ΔFn n)
    set q := (ℓFn n + Δ - 1) / Δ
    set s := cSpace * (Nat.log2 n + 1)
    set tVal := At * (n + 1) ^ Dt
    set C := auxPDACircuit M eStack eState (enc a) s tVal
    set r := (balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal) + 1) ^ 5
    have hΔpos : 1 ≤ Δ := le_min (hℓ1 n) (hΔ1 n)
    have hqΔ : ℓFn n ≤ q * Δ := by
      have hdiv := Nat.div_add_mod (ℓFn n + Δ - 1) Δ
      have hmod := Nat.mod_lt (ℓFn n + Δ - 1) hΔpos
      rw [Nat.mul_comm] at hdiv; dsimp only [q]; omega
    have hiso : IsMinIsolatingUpto C (circuitWeight C Δ r hs) (ℓFn n) :=
      isMinIsolatingUpto_mono (hlen ▸ hqΔ) (hGoodIso a hs hlen.le hpref)
    have hqs := (hQuerySpec true a hs 0 (isGoodHashPrefix_mem_lt hpref) (Nat.pow_pos two_pos)
      hlen.le (fun _ => hlen)).2 rfl
    refine ⟨hiso, ?_⟩
    change decide (hashCompQuery true (enc a) Δ b hs 0 ∈ A) = true ↔ _
    rw [decide_eq_true_eq, hqs]
    exact ⟨fun h => h.2, fun h => ⟨hiso, h⟩⟩
  · intro a hs hlen hpref
    let n := (enc a).length
    let L0 := Nat.log2 n + 1
    let b := cHash * L0
    let Δ := min (ℓFn n) (ΔFn n)
    let s := cSpace * L0
    let tVal := At * (n + 1) ^ Dt
    let C := auxPDACircuit M eStack eState (enc a) s tVal
    let N := balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal)
    let r := (N + 1) ^ 5
    have hΔpos : 1 ≤ Δ := le_min (hℓ1 n) (hΔ1 n)
    have hΔℓ : Δ ≤ ℓFn n := min_le_left ..
    have hrPos : 1 ≤ r := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hisoPrev : IsMinIsolatingUpto C (circuitWeight C Δ r hs) (hs.length * Δ) :=
      hGoodIso a hs hlen.le hpref
    obtain ⟨hM_le, hRatio⟩ := circuit_cwSeedSpace_and_ratio k mStack mState cSpace At Dt n Δ hΔℓ
    have hsb : L0 ≤ b := Nat.le_mul_of_pos_left L0 (by dsimp only [cHash]; omega)
    refine filter_range_bad_circuit_le C (auxPDACircuit_inNormalForm M eStack eState (enc a) s tVal)
      hΔpos hrPos hsb hM_le hRatio hs hisoPrev (good a hs) fun h hh => ?_
    have hqs := (hQuerySpec false a hs h (isGoodHashPrefix_mem_lt hpref) hh hlen
      (fun hc => by cases hc)).1 rfl
    change decide (hashCompQuery false (enc a) Δ b hs h ∈ A) = true ↔ _
    rw [decide_eq_true_eq]
    exact hqs

end CircuitHelpers

/-! ### 2. `Lemma \ref{lemma:sac1}`, `Theorem \ref{thm:cir}`, and `Corollary` (`circuit.tex`) -/

section MainResults

/-- The `Lemma \ref{lemma:sac1}` catalytic-logspace isolation relation for an `AuxPDA`
circuit family. -/
abbrev circuitIsolationRel {β : Type} (enc : β ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ) (α : ℝ)
    (ΔFn : ℕ → ℕ) (Cw : ℕ) (a : β) (w : List Bool) : Prop :=
  let C_B := circLogCB k mStack mState cSpace At Dt
  let cHash := 2 * C_B + 20
  let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
  let n := (enc a).length
  let L0 := Nat.log2 n + 1
  let b := cHash * L0
  let Δ := min (ℓFn n) (ΔFn n)
  let q := (ℓFn n + Δ - 1) / Δ
  let s := cSpace * L0
  let tVal := At * (n + 1) ^ Dt
  let C := auxPDACircuit M eStack eState (enc a) s tVal
  let N := balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal)
  let r := (N + 1) ^ 5
  let out := auxPDAOutputGate mStack mState k n s tVal
  ∃ (hs : List ℕ) (hasTree : Bool),
    hs.length = q ∧ (∀ h ∈ hs, h < 2 ^ b) ∧
    w = encodeHashList b hs ++ [hasTree] ∧
    C.IsMinIsolating (circuitWeight C Δ r hs) ∧
    (∀ g, circuitWeight C Δ r hs g ≤ r * (8 * r + 1) ^ Δ) ∧
    (∀ g, circuitWeight C Δ r hs g ≤ 2 ^ (Cw * (log1PlusAlpha α n + 1))) ∧
    (hasTree = true ↔ Nonempty (C.ProofTree out))

/-- **`Lemma \ref{lemma:sac1}` (`circuit.tex:88-175`, constructible real `α ∈ [0, 1/2]`)**: for any
`AuxPDA` normal-form layered `SAC^1` circuit family `C(a) = auxPDACircuit M eStack eState (enc a)`
and constructible `ΔFn = Θ(log^α n)`, there exist an oracle
`A ∈ UAuxPDATimeSpace[log^{1+α} n, poly(n)]` and a native `CatalyticOracleTM` in
`CTISP[poly(n), log n, log^{2-α} n]^A` outputting both `⌈ℓ/Δ⌉` hash seeds defining a
`poly(2^{log^{1+α} n})`-bounded min-isolating weight assignment for `C(a)` and the proof-tree
existence bit for `(C(a), auxPDAOutputGate)`. -/
theorem lemma_sac1_of_constructible {β : Type} {enc : β ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn) :
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ) (Cw : ℕ),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha α) (fun m => pA.eval m) ∧
      CTISPRelWithOracle A
        (circuitIsolationRel enc M eStack eState cSpace At Dt α ΔFn Cw)
        enc encBits (fun n => p.eval n) Nat.log2 (log2MinusAlpha α) := by
  let C_B := circLogCB k mStack mState cSpace At Dt
  let cHash := 2 * C_B + 20
  let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
  let dL := 6 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
  have ⟨_, ⟨cf, _, hcf⟩, _⟩ := hΔ
  let Cw := (2 * cf + 2) * (C_B + 4)
  obtain ⟨hℓ1, hℓle, hℓS⟩ := circuit_ellFn_bounds At Dt
  obtain ⟨A, pA, good, eval, hAUA, hA_good, hA_eval, hIsoEval, hdens⟩ :=
    circuit_hashComp_setup (enc := enc) M eStack eState cSpace At Dt hα0 hα1 ΔFn hΔ
  obtain ⟨p, hrel⟩ := hashComp_witness_CTISPRelWithOracle_of_constructible true hα0 hα1
    cHash dL (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
    ℓFn ΔFn hℓ1 hℓle hℓS hΔ good eval A hA_good hA_eval hdens
  refine ⟨A, pA, p, Cw, hAUA, ?_⟩
  obtain ⟨kM, StM, hFinM, M0, ct1, ct2, cs1, cs2, cc1, cc2, hM⟩ := hrel
  refine ⟨kM, StM, hFinM, M0, ct1, ct2, cs1, cs2, cc1, cc2, fun a τ => ?_⟩
  obtain ⟨hh, hcat, hws, w, ⟨hsGood, hlenG, hprefG, hwEq⟩, hout⟩ := hM a τ
  refine ⟨hh, hcat, hws, w, ?_, hout⟩
  obtain ⟨hisoUpto, hevIff⟩ := hIsoEval a hsGood hlenG hprefG
  let n := (enc a).length
  let s := cSpace * (Nat.log2 n + 1)
  let tVal := At * (n + 1) ^ Dt
  let C := auxPDACircuit M eStack eState (enc a) s tVal
  let Δ := min (ℓFn n) (ΔFn n)
  let N := balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal)
  let r := (N + 1) ^ 5
  have hr1 : 1 ≤ r := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have hmax : ∀ g : Fin N, C.layer g ≤ 2 * ℓFn n := fun g => by
    have h := auxPDACircuit_layer_le M eStack eState (enc a) s tVal g
    dsimp only [ℓFn]; omega
  have hΔcf : Δ ≤ cf * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊ :=
    (min_le_right ..).trans (hcf n).2
  have hWpow := circuit_weight_le_pow_log1PlusAlpha k mStack mState cSpace At Dt cf hα0 n Δ hΔcf
  refine ⟨hsGood, eval a hsGood, hlenG, isGoodHashPrefix_mem_lt hprefG,
    by simpa using hwEq, isMinIsolating_of_upto C _ hmax hisoUpto,
    fun g => circuitWeight_le_bound C hr1 hsGood g,
    fun g => (circuitWeight_le_bound C hr1 hsGood g).trans hWpow,
    hevIff.trans (C.eval_iff_nonempty_proofTree _)⟩

/-- **`Lemma \ref{lemma:sac1}` (`circuit.tex:88-175`, unconditional for every rational
`α ∈ [0, 1/2]`)**. -/
theorem lemma_sac1 {β : Type} {enc : β ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ)
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ) (Cw : ℕ),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha (α : ℝ)) (fun m => pA.eval m) ∧
      CTISPRelWithOracle A
        (circuitIsolationRel enc M eStack eState cSpace At Dt (α : ℝ)
          (ratLogAlpha α.num.toNat α.den) Cw)
        enc encBits (fun n => p.eval n) Nat.log2 (log2MinusAlpha (α : ℝ)) :=
  lemma_sac1_of_constructible M eStack eState cSpace At Dt (by exact_mod_cast hα0)
    (by
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; rfl
      rw [← hhalf]; exact_mod_cast hα1)
    (ratLogAlpha α.num.toNat α.den) (isConstructibleLogAlpha_of_rat hα0 hα1)

/-- **`Theorem \ref{thm:cir}` (`circuit.tex:177-183`, constructible real `α ∈ [0, 1/2]`)**:
`LogCFL ⊆ CTISP[poly(n), log n, log^{2-α} n]^{UAuxPDA-TISP[poly(n), log^{1+α} n]}`. -/
theorem thm_cir_of_constructible {β : Type} {enc : β ↪ List Bool}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn)
    {L : Set β} (hL : L ∈ LogCFL enc) :
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha α) (fun m => pA.eval m) ∧
      L ∈ CTISPWithOracle A enc (fun n => p.eval n) Nat.log2 (log2MinusAlpha α) := by
  classical
  obtain ⟨k, StackSym, State, hFinSt, hFinQ, M, cSpace, t, hPoly, hDec⟩ := hL
  cases nonempty_fintype StackSym
  cases nonempty_fintype State
  let eStack := Fintype.equivFin StackSym
  let eState := Fintype.equivFin State
  obtain ⟨At, Dt, hAt⟩ := hPoly.exists_le
  let C_B := circLogCB k (Fintype.card StackSym) (Fintype.card State) cSpace At Dt
  let cHash := 2 * C_B + 20
  let dL := 6 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
  let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
  obtain ⟨hℓ1, hℓle, hℓS⟩ := circuit_ellFn_bounds At Dt
  obtain ⟨A, pA, good, eval, hAUA, hA_good, hA_eval, hIsoEval, hdens⟩ :=
    circuit_hashComp_setup (enc := enc) M eStack eState cSpace At Dt hα0 hα1 ΔFn hΔ
  let dec : β → Bool := fun a => decide (a ∈ L)
  have hdec : ∀ a, a ∈ L ↔ dec a = true := fun _ => by simp [dec]
  have heval_sound : ∀ a hs,
      hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      IsGoodHashPrefix (good a) (cHash * (Nat.log2 (enc a).length + 1)) hs →
      eval a hs = dec a := by
    intro a hs hlen hpref
    have hev := (hIsoEval a hs hlen hpref).2
    obtain ⟨hSp, hTm, hAcc⟩ := hDec a
    have hTm' : M.RunsInTime (enc a) (At * ((enc a).length + 1) ^ Dt) := hTm.mono (hAt a)
    have hCir := auxPDACircuit_eval_iff M eStack eState (enc a) hSp hTm'
    have hiff : eval a hs = true ↔ a ∈ L := (hev.trans hCir).trans hAcc.symm
    cases h1 : eval a hs <;> cases h2 : dec a <;> simp_all [dec]
  obtain ⟨p, hmem⟩ := hashComp_mem_CTISPWithOracle_of_constructible dec hdec hα0 hα1
    cHash dL (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
    ℓFn ΔFn hℓ1 hℓle hℓS hΔ good eval A hA_good hA_eval heval_sound hdens
  exact ⟨A, pA, p, hAUA, hmem⟩

/-- **`Theorem \ref{thm:cir}` (`circuit.tex:177-183`, unconditional for rational `α ∈ [0, 1/2]`)**:
`LogCFL ⊆ CTISP[poly(n), log n, log^{2-α} n]^{UAuxPDA-TISP[poly(n), log^{1+α} n]}`. -/
theorem thm_cir {β : Type} {enc : β ↪ List Bool}
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {L : Set β} (hL : L ∈ LogCFL enc) :
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha (α : ℝ)) (fun m => pA.eval m) ∧
      L ∈ CTISPWithOracle A enc (fun n => p.eval n) Nat.log2 (log2MinusAlpha (α : ℝ)) :=
  thm_cir_of_constructible (by exact_mod_cast hα0)
    (by
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; rfl
      rw [← hhalf]; exact_mod_cast hα1)
    (ratLogAlpha α.num.toNat α.den) (isConstructibleLogAlpha_of_rat hα0 hα1) hL

private theorem circuit_UAuxPDA_oracle_setup {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ) :
    let C_B := circLogCB k mStack mState cSpace At Dt
    let cHash := 2 * C_B + 20
    let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
    ∃ (A : Set (List Bool)) (good : List Bool → List ℕ → ℕ → Bool)
      (eval : List Bool → List ℕ → Bool),
      A ∈ UAuxPDA encBits ∧
      (∀ a hs cand, hs.length < ℓFn a.length →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 a.length + 1))) →
        (hashCompQuery false a 1 (cHash * (Nat.log2 a.length + 1)) hs cand ∈ A ↔
          good a hs cand = true)) ∧
      (∀ a hs, hs.length = ℓFn a.length →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 a.length + 1))) →
        (hashCompQuery true a 1 (cHash * (Nat.log2 a.length + 1)) hs 0 ∈ A ↔
          eval a hs = true)) ∧
      (∀ a hs, hs.length = ℓFn a.length →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs →
        (eval a hs = true ↔
          (auxPDACircuit M eStack eState a (cSpace * (Nat.log2 a.length + 1))
            (At * (a.length + 1) ^ Dt)).Eval
            (auxPDAOutputGate mStack mState k a.length (cSpace * (Nat.log2 a.length + 1))
              (At * (a.length + 1) ^ Dt)))) ∧
      (∀ a hs, hs.length < ℓFn a.length →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs →
        ((List.range (2 ^ (cHash * (Nat.log2 a.length + 1)))).filter
          fun h => !good a hs h).length ≤
          2 ^ (cHash * (Nat.log2 a.length + 1) - (Nat.log2 a.length + 1))) := by
  intro C_B cHash ℓFn
  obtain ⟨hℓ1, _, _⟩ := circuit_ellFn_bounds At Dt
  obtain ⟨A, pA, good, eval, hAUA, hA_good, hA_eval, hIsoEval, hdens⟩ :=
    circuit_hashComp_setup (enc := encBits) M eStack eState cSpace At Dt le_rfl (by norm_num)
      (fun _ => 1) isConstructibleLogAlpha_zero
  obtain ⟨Cp, d, hpLe⟩ := poly_eval_le_mul_pow_add pA
  have hA_UAux : A ∈ UAuxPDA encBits := by
    rw [mem_UAuxPDA_iff_exists_mem_UAuxPDATimeSpace]
    refine ⟨d, UAuxPDATimeSpace_mono_of_le_mul_add (Cs := 1) (Ct := Cp)
      (fun m => by rw [log1PlusAlpha_zero]; omega) hpLe hAUA⟩
  have hmin1 : ∀ n, min (ℓFn n) 1 = 1 := fun n => min_eq_right (hℓ1 n)
  have hq1 : ∀ n, (ℓFn n + min (ℓFn n) 1 - 1) / min (ℓFn n) 1 = ℓFn n := fun n => by
    rw [hmin1 n]; omega
  refine ⟨A, good, eval, hA_UAux,
    fun a hs cand hlen hlt => by
      have h := hA_good a hs cand (by rw [encBits_apply, hq1]; exact hlen) hlt
      rw [encBits_apply, hmin1] at h; exact h,
    fun a hs hlen hlt => by
      have h := hA_eval a hs (by rw [encBits_apply, hq1]; exact hlen) hlt
      rw [encBits_apply, hmin1] at h; exact h,
    fun a hs hlen hpref =>
      (hIsoEval a hs (by rw [encBits_apply, hq1]; exact hlen) hpref).2,
    fun a hs hlen hpref => by
      have h := hdens a hs (by rw [encBits_apply, hq1]; exact hlen) hpref
      rw [encBits_apply] at h; exact h⟩

/-- **`Corollary` (`circuit.tex:184-191`)**:
1. `LogCFL ⊆ CTISP[poly(n), log n, log² n] ↔ UAuxPDA ⊆ CTISP[poly(n), log n, log² n]`.
2. `LogCFL ⊆ CSPACE[log n, log² n] ↔ UAuxPDA ⊆ CSPACE[log n, log² n]`. -/
theorem cor_cir :
    ((∀ L : Set (List Bool), L ∈ LogCFL encBits →
        ∃ p : Polynomial ℕ,
          L ∈ CTISP encBits (fun n => p.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) ↔
      (∀ A : Set (List Bool), A ∈ UAuxPDA encBits →
        ∃ p : Polynomial ℕ,
          A ∈ CTISP encBits (fun n => p.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2))) ∧
    ((∀ L : Set (List Bool), L ∈ LogCFL encBits →
        L ∈ CSPACE encBits Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) ↔
      (∀ A : Set (List Bool), A ∈ UAuxPDA encBits →
        A ∈ CSPACE encBits Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2))) := by
  classical
  constructor
  · constructor
    · exact fun hLC A hA => hLC A (UAuxPDA_subset_LogCFL hA)
    · intro hUA L hL
      obtain ⟨k, StackSym, State, hFinSt, hFinQ, M, cSpace, t, hPoly, hDec⟩ := hL
      cases nonempty_fintype StackSym
      cases nonempty_fintype State
      let eStack := Fintype.equivFin StackSym
      let eState := Fintype.equivFin State
      obtain ⟨At, Dt, hAt⟩ := hPoly.exists_le
      let C_B := circLogCB k (Fintype.card StackSym) (Fintype.card State) cSpace At Dt
      let cHash := 2 * C_B + 20
      let dL := 6 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
      let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
      obtain ⟨hℓ1, hℓle, hℓS⟩ := circuit_ellFn_bounds At Dt
      obtain ⟨A, good, eval, hA_UAux, hA_good, hA_eval, hEval, hdens⟩ :=
        circuit_UAuxPDA_oracle_setup M eStack eState cSpace At Dt
      let dec : List Bool → Bool := fun a => decide (a ∈ L)
      have hdec : ∀ a, a ∈ L ↔ dec a = true := fun _ => by simp [dec]
      have heval_sound : ∀ a hs, hs.length = ℓFn a.length →
          IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs → eval a hs = dec a := by
        intro a hs hlen hpref
        have hev := hEval a hs hlen hpref
        obtain ⟨hSp, hTm, hAcc⟩ := hDec a
        have hTm' : M.RunsInTime a (At * (a.length + 1) ^ Dt) := hTm.mono (hAt a)
        have hCir := auxPDACircuit_eval_iff M eStack eState a hSp hTm'
        exact Bool.eq_iff_iff.mpr (((hev.trans hCir).trans hAcc.symm).trans (hdec a))
      exact hashComp_elim_CTISP_log2_sq (enc := encBits) dec hdec cHash dL
        (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
        ℓFn hℓ1 hℓle hℓS good eval A hA_good hA_eval heval_sound hdens (hUA A hA_UAux)
  · constructor
    · exact fun hLC A hA => hLC A (UAuxPDA_subset_LogCFL hA)
    · intro hUA L hL
      obtain ⟨k, StackSym, State, hFinSt, hFinQ, M, cSpace, t, hPoly, hDec⟩ := hL
      cases nonempty_fintype StackSym
      cases nonempty_fintype State
      let eStack := Fintype.equivFin StackSym
      let eState := Fintype.equivFin State
      obtain ⟨At, Dt, hAt⟩ := hPoly.exists_le
      let C_B := circLogCB k (Fintype.card StackSym) (Fintype.card State) cSpace At Dt
      let cHash := 2 * C_B + 20
      let dL := 6 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
      let ℓFn : ℕ → ℕ := fun n => compiledRounds (At * (n + 1) ^ Dt) + 2
      obtain ⟨hℓ1, hℓle, hℓS⟩ := circuit_ellFn_bounds At Dt
      obtain ⟨A, good, eval, hA_UAux, hA_good, hA_eval, hEval, hdens⟩ :=
        circuit_UAuxPDA_oracle_setup M eStack eState cSpace At Dt
      let dec : List Bool → Bool := fun a => decide (a ∈ L)
      have hdec : ∀ a, a ∈ L ↔ dec a = true := fun _ => by simp [dec]
      have heval_sound : ∀ a hs, hs.length = ℓFn a.length →
          IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs → eval a hs = dec a := by
        intro a hs hlen hpref
        have hev := hEval a hs hlen hpref
        obtain ⟨hSp, hTm, hAcc⟩ := hDec a
        have hTm' : M.RunsInTime a (At * (a.length + 1) ^ Dt) := hTm.mono (hAt a)
        have hCir := auxPDACircuit_eval_iff M eStack eState a hSp hTm'
        exact Bool.eq_iff_iff.mpr (((hev.trans hCir).trans hAcc.symm).trans (hdec a))
      exact hashComp_elim_CSPACE_log2_sq (enc := encBits) dec hdec cHash dL
        (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
        ℓFn hℓ1 hℓle hℓS good eval A hA_good hA_eval heval_sound hdens (hUA A hA_UAux)

end MainResults

end Papers.arxiv_2512_09374
