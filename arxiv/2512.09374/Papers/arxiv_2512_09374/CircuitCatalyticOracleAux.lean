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

public import Papers.arxiv_2512_09374.CircuitCatalyticBackend
public import Papers.arxiv_2512_09374.ReachabilityCatalyticOracleAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Polynomial, Space, and Fuel Bounds for `A_sac` (`circuit.tex`)

Provides flat-parameter polynomial size bounds (`circuitBmax`), `log^{1+α}` state-size bounds
(`circuit_cdc_space_bound`, `circuit_logValMax_le_M0`), default-state encoding bounds
(`circuit_def_sz_bounds`), and polynomial fuel bounds (`circuit_init_fuel_le_T`,
`circuit_fuel_le_T`) for compiling `circuitDCQM (circuitBackend …)` via
`StackNondetQM.compile_UAuxPDATimeSpace`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

section CircuitOracleAux

/-! ### 1. Uniform Polynomial Bound `circuitBmax` -/

/-- Exponent `eP3` for `3 ^ (2 * s + 1) ≤ 3 * (2 * (n + 1)) ^ eP3`. -/
@[expose] def circEP3 (cSpace : ℕ) : ℕ := 4 * cSpace + 2

/-- Coefficient `cS` for `surfCard ≤ cS * (n + 1) ^ circDS`. -/
@[expose] def circCS (k mStack mState cSpace : ℕ) : ℕ :=
  3 * (mStack + 1) * (mState + 2) * 2 * (3 * 2 ^ circEP3 cSpace) ^ (2 * k)

/-- Exponent `dS` for `surfCard ≤ circCS * (n + 1) ^ dS`. -/
@[expose] def circDS (k cSpace : ℕ) : ℕ := 1 + 2 * k * circEP3 cSpace

/-- Coefficient `cN` for `balancedGateCount S R + 1 ≤ cN * (n + 1) ^ circDN`. -/
@[expose] def circCN (k mStack mState cSpace At : ℕ) : ℕ :=
  6 * (24 * At + 40) * (circCS k mStack mState cSpace + 1) ^ 6 + 1

/-- Exponent `dN` for `balancedGateCount S R + 1 ≤ circCN * (n + 1) ^ dN`. -/
@[expose] def circDN (k cSpace Dt : ℕ) : ℕ := 6 * circDS k cSpace + Dt

/-- Uniform polynomial coefficient `C_max` for `circuitBmax`. -/
@[expose] def circBMaxC (k mStack mState cSpace At : ℕ) : ℕ :=
  4 * (circCN k mStack mState cSpace At) ^ 10 + (3 * 2 ^ circEP3 cSpace) ^ k +
    3 * 2 ^ circEP3 cSpace + 4 * At + 1536 * (4 * At + 4) ^ 6 + k + 200

theorem circBMaxC_eq (k mStack mState cSpace At : ℕ) :
    circBMaxC k mStack mState cSpace At =
      4 * (circCN k mStack mState cSpace At) ^ 10 + (3 * 2 ^ circEP3 cSpace) ^ k +
        3 * 2 ^ circEP3 cSpace + 4 * At + 1536 * (4 * At + 4) ^ 6 + k + 200 := rfl

/-- Uniform polynomial exponent `E_max` for `circuitBmax`. -/
@[expose] def circBMaxE (k cSpace Dt : ℕ) : ℕ :=
  10 * circDN k cSpace Dt + (k + 1) * circEP3 cSpace + 6 * Dt + 2

/-- Uniform polynomial upper bound `Bmax(mLen)` bounding `2 * cwPrimeBase N r`, `N`, `r`, `P3^k`,
`4 * tVal + 3`, `nodeBudget (2 * R + 4)`, `k`, and `mLen + 2`. -/
@[expose] def circuitBmax (k mStack mState cSpace At Dt mLen : ℕ) : ℕ :=
  circBMaxC k mStack mState cSpace At * (mLen + 2) ^ circBMaxE k cSpace Dt

theorem circuitBmax_eq (k mStack mState cSpace At Dt mLen : ℕ) :
    circuitBmax k mStack mState cSpace At Dt mLen =
      circBMaxC k mStack mState cSpace At * (mLen + 2) ^ circBMaxE k cSpace Dt := rfl

/-- Log-factor constant `C_B` with `Nat.log2 (circuitBmax … mLen) + 1 ≤ C_B * (log2 mLen + 1)`. -/
@[expose] def circLogCB (k mStack mState cSpace At Dt : ℕ) : ℕ :=
  2 * circBMaxE k cSpace Dt + Nat.log2 (circBMaxC k mStack mState cSpace At) + 6

theorem circLogCB_eq (k mStack mState cSpace At Dt : ℕ) :
    circLogCB k mStack mState cSpace At Dt =
      2 * circBMaxE k cSpace Dt + Nat.log2 (circBMaxC k mStack mState cSpace At) + 6 := rfl

private theorem circP3_poly (cSpace n : ℕ) :
    3 ^ (2 * (cSpace * (Nat.log2 n + 1)) + 1) ≤
      3 * 2 ^ circEP3 cSpace * (n + 1) ^ circEP3 cSpace := by
  have h34 : (3 : ℕ) ≤ 4 := by decide
  have h2L : 2 ^ (Nat.log2 n + 1) ≤ 2 * (n + 1) := by
    rw [pow_succ']
    by_cases h0 : n = 0
    · simp [h0]
    · have := Nat.log2_self_le h0; omega
  have h1 : 3 ^ (2 * (cSpace * (Nat.log2 n + 1)) + 1) ≤ 3 * (2 * (n + 1)) ^ circEP3 cSpace :=
    calc 3 ^ (2 * (cSpace * (Nat.log2 n + 1)) + 1)
        = 3 * 3 ^ (2 * cSpace * (Nat.log2 n + 1)) := by
            rw [pow_succ', show 2 * (cSpace * (Nat.log2 n + 1)) =
              2 * cSpace * (Nat.log2 n + 1) by ring]
      _ ≤ 3 * 4 ^ (2 * cSpace * (Nat.log2 n + 1)) :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h34 _)
      _ = 3 * (2 ^ (Nat.log2 n + 1)) ^ (4 * cSpace) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 2; ring
      _ ≤ 3 * (2 * (n + 1)) ^ (4 * cSpace) :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2L _)
      _ ≤ 3 * (2 * (n + 1)) ^ circEP3 cSpace :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by unfold circEP3; omega))
  rw [mul_pow] at h1
  exact h1.trans_eq (mul_assoc 3 _ _).symm

private theorem circS_poly (k mStack mState cSpace n : ℕ) :
    surfCard mStack mState k n (cSpace * (Nat.log2 n + 1)) ≤
      circCS k mStack mState cSpace * (n + 1) ^ circDS k cSpace := by
  set s := cSpace * (Nat.log2 n + 1)
  set P3 := 3 ^ (2 * s + 1)
  set e := circEP3 cSpace
  have hWle : 2 * s + 1 ≤ P3 :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
  have hP3' : P3 ≤ 3 * 2 ^ e * (n + 1) ^ e := circP3_poly cSpace n
  have hWkPk : (2 * s + 1) ^ k * P3 ^ k ≤ (3 * 2 ^ e) ^ (2 * k) * (n + 1) ^ (2 * k * e) := by
    calc (2 * s + 1) ^ k * P3 ^ k ≤ P3 ^ k * P3 ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hWle k)
      _ = P3 ^ (2 * k) := by rw [two_mul, pow_add]
      _ ≤ (3 * 2 ^ e * (n + 1) ^ e) ^ (2 * k) := Nat.pow_le_pow_left hP3' _
      _ = (3 * 2 ^ e) ^ (2 * k) * (n + 1) ^ (2 * k * e) := by
          rw [mul_pow, ← pow_mul, mul_comm e (2 * k)]
  have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
  rw [surfCard_eq]
  calc 3 * ((mStack + 1) * ((mState + 2) * ((n + 2) * ((2 * s + 1) ^ k * P3 ^ k))))
      ≤ 3 * ((mStack + 1) * ((mState + 2) * ((2 * (n + 1)) *
          ((3 * 2 ^ e) ^ (2 * k) * (n + 1) ^ (2 * k * e))))) := by gcongr
    _ = circCS k mStack mState cSpace * (n + 1) ^ circDS k cSpace := by
        have hd : (n + 1) ^ circDS k cSpace = (n + 1) * (n + 1) ^ (2 * k * e) := by
          unfold circDS; rw [pow_add, pow_one]
        rw [hd]; unfold circCS; ring

private theorem circN_poly (k mStack mState cSpace At Dt n : ℕ) :
    balancedGateCount (surfCard mStack mState k n (cSpace * (Nat.log2 n + 1)))
        (compiledRounds (At * (n + 1) ^ Dt)) + 1 ≤
      circCN k mStack mState cSpace At * (n + 1) ^ circDN k cSpace Dt := by
  set s := cSpace * (Nat.log2 n + 1)
  set tVal := At * (n + 1) ^ Dt
  set R := compiledRounds tVal
  set S := surfCard mStack mState k n s
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hS1 : S + 1 ≤ (circCS k mStack mState cSpace + 1) * (n + 1) ^ circDS k cSpace := by
    have h1 := circS_poly k mStack mState cSpace n
    have h2 : 1 ≤ (n + 1) ^ circDS k cSpace := Nat.one_le_pow _ _ hn1
    dsimp only [S, s]
    rw [Nat.add_mul, one_mul]; omega
  have hR1 : R + 1 ≤ (24 * At + 40) * (n + 1) ^ Dt := by
    dsimp only [R]; unfold compiledRounds roundsForSize
    have hlg : Nat.log2 (4 * tVal + 3) ≤ 4 * tVal + 3 := Nat.log2_le_self _
    have hpow : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ hn1
    have ht : 4 * tVal = 4 * At * (n + 1) ^ Dt := by dsimp only [tVal]; ring
    rw [Nat.add_mul]; linarith only [hlg, hpow, ht]
  have hN : balancedGateCount S R ≤
      6 * (24 * At + 40) * (circCS k mStack mState cSpace + 1) ^ 6 *
        (n + 1) ^ circDN k cSpace Dt := by
    calc balancedGateCount S R ≤ 6 * (R + 1) * (S + 1) ^ 6 := balancedGateCount_le S R
      _ ≤ 6 * ((24 * At + 40) * (n + 1) ^ Dt) *
            ((circCS k mStack mState cSpace + 1) * (n + 1) ^ circDS k cSpace) ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hR1) (Nat.pow_le_pow_left hS1 6)
      _ = 6 * (24 * At + 40) * (circCS k mStack mState cSpace + 1) ^ 6 *
            (n + 1) ^ circDN k cSpace Dt := by
          unfold circDN; rw [mul_pow, ← pow_mul, pow_add]; ring
  have h1p : 1 ≤ (n + 1) ^ circDN k cSpace Dt := Nat.one_le_pow _ _ hn1
  unfold circCN
  rw [Nat.add_mul, one_mul]
  omega

private theorem nodeBudget_compiledRounds_le (At Dt n : ℕ) :
    nodeBudget (2 * compiledRounds (At * (n + 1) ^ Dt) + 4) ≤
      1536 * (4 * At + 4) ^ 6 * (n + 1) ^ (6 * Dt) := by
  set tVal := At * (n + 1) ^ Dt
  set R := compiledRounds tVal
  have hnb := nodeBudget_le (2 * R + 4)
  have hdiv : (2 * R + 4) / 2 = R + 2 := by omega
  rw [hdiv, pow_add, show (2 ^ 2 : ℕ) = 4 by decide] at hnb
  have h2R : 2 ^ R ≤ 64 * (4 * tVal + 4) ^ 6 := by
    dsimp only [R]; unfold compiledRounds roundsForSize
    rw [mul_comm 6 _, pow_mul]
    have h1 : 2 ^ (Nat.log2 (4 * tVal + 3) + 1) ≤ 2 * (4 * tVal + 4) := by
      rw [pow_succ']
      have := Nat.log2_self_le (by omega : 4 * tVal + 3 ≠ 0)
      omega
    calc (2 ^ (Nat.log2 (4 * tVal + 3) + 1)) ^ 6
        ≤ (2 * (4 * tVal + 4)) ^ 6 := Nat.pow_le_pow_left h1 6
      _ = 64 * (4 * tVal + 4) ^ 6 := by rw [mul_pow]; norm_num
  have h4t : 4 * tVal + 4 ≤ (4 * At + 4) * (n + 1) ^ Dt := by
    have h1 : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have ht : 4 * tVal = 4 * At * (n + 1) ^ Dt := by dsimp only [tVal]; ring
    rw [Nat.add_mul]; nlinarith
  have hpow6 : (4 * tVal + 4) ^ 6 ≤ (4 * At + 4) ^ 6 * (n + 1) ^ (6 * Dt) := by
    calc (4 * tVal + 4) ^ 6
        ≤ ((4 * At + 4) * (n + 1) ^ Dt) ^ 6 := Nat.pow_le_pow_left h4t 6
      _ = (4 * At + 4) ^ 6 * (n + 1) ^ (6 * Dt) := by
          rw [mul_pow, ← pow_mul, mul_comm Dt 6]
  calc nodeBudget (2 * R + 4) ≤ 6 * (2 ^ R * 4) := hnb
    _ = 24 * 2 ^ R := by ring
    _ ≤ 24 * (64 * (4 * tVal + 4) ^ 6) := Nat.mul_le_mul_left 24 h2R
    _ = 1536 * (4 * tVal + 4) ^ 6 := by ring
    _ ≤ 1536 * ((4 * At + 4) ^ 6 * (n + 1) ^ (6 * Dt)) := Nat.mul_le_mul_left 1536 hpow6
    _ = 1536 * (4 * At + 4) ^ 6 * (n + 1) ^ (6 * Dt) := by ring

private theorem log2_mul_pow_le_circ (C E mLen : ℕ) (hC1 : 1 ≤ C) :
    Nat.log2 (C * (mLen + 2) ^ E) + 1 ≤
      (2 * E + Nat.log2 C + 6) * (Nat.log2 mLen + 1) := by
  set L := Nat.log2 mLen + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hm2 : mLen + 2 ≤ 2 ^ (2 * L) := by
    have h0 : mLen < 2 ^ L := Nat.lt_log2_self
    have h1 : 2 ≤ 2 ^ L := Nat.pow_le_pow_right two_pos hL1
    rw [two_mul, pow_add]; nlinarith
  have hC : C < 2 ^ (Nat.log2 C + 1) := Nat.lt_log2_self
  have hlt : C * (mLen + 2) ^ E < 2 ^ (Nat.log2 C + 1 + 2 * E * L) := by
    calc C * (mLen + 2) ^ E
        ≤ C * (2 ^ (2 * L)) ^ E := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm2 E)
      _ = C * 2 ^ (2 * E * L) := by rw [← pow_mul]; congr 2; ring
      _ < 2 ^ (Nat.log2 C + 1) * 2 ^ (2 * E * L) := Nat.mul_lt_mul_of_pos_right hC (by positivity)
      _ = 2 ^ (Nat.log2 C + 1 + 2 * E * L) := (pow_add ..).symm
  have hlg : Nat.log2 (C * (mLen + 2) ^ E) ≤ Nat.log2 C + 2 * E * L := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) (by
      have : Nat.log2 C + 1 + 2 * E * L = Nat.log2 C + 2 * E * L + 1 := by omega
      rwa [this] at hlt))
  have hmul : (2 * E + Nat.log2 C + 6) * L = 2 * E * L + (Nat.log2 C + 6) * L := by ring
  have h2 : Nat.log2 C + 1 ≤ (Nat.log2 C + 6) * L := by nlinarith
  omega

/-- Master uniform polynomial estimate for `circuitBmax`. -/
theorem circuit_poly_estimates (k mStack mState cSpace At Dt mLen : ℕ) :
    let Bmax := circuitBmax k mStack mState cSpace At Dt mLen
    (∀ n ≤ mLen,
      let s := cSpace * (Nat.log2 n + 1)
      let P3 := 3 ^ (2 * s + 1)
      let tVal := At * (n + 1) ^ Dt
      let R := compiledRounds tVal
      let S := surfCard mStack mState k n s
      let N := balancedGateCount S R
      let r := (N + 1) ^ 5
      2 * cwPrimeBase N r ≤ Bmax ∧ 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ 4 * Bmax ^ 2 + 4 ∧
      4 ≤ Bmax ∧ 4 * tVal + 3 ≤ Bmax ∧ P3 ≤ Bmax ∧ P3 ^ k ≤ Bmax ∧ N ≤ Bmax ∧ r ≤ Bmax ∧
      nodeBudget (2 * R + 4) ≤ Bmax) ∧
    4 ≤ Bmax ∧ mLen + 2 ≤ Bmax ∧ k ≤ Bmax ∧
    Nat.log2 Bmax + 1 ≤ circLogCB k mStack mState cSpace At Dt * (Nat.log2 mLen + 1) := by
  set C := circBMaxC k mStack mState cSpace At
  set E := circBMaxE k cSpace Dt
  set Bmax := circuitBmax k mStack mState cSpace At Dt mLen
  set P := (mLen + 2) ^ E
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hC200 : 200 ≤ C := by dsimp only [C]; unfold circBMaxC; omega
  have hB4 : 4 ≤ Bmax := by
    have : 200 ≤ C * P := (by omega : 200 ≤ C).trans (Nat.le_mul_of_pos_right C hP1)
    change 4 ≤ C * P; omega
  have hm2Le : mLen + 2 ≤ Bmax := by
    have hE1 : 1 ≤ E := by dsimp only [E]; unfold circBMaxE; omega
    have hmP : mLen + 2 ≤ P :=
      (pow_one (mLen + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hE1)
    exact hmP.trans (Nat.le_mul_of_pos_left P (by omega))
  have hkLe : k ≤ Bmax := by
    have hkC : k ≤ C := by dsimp only [C]; unfold circBMaxC; omega
    exact hkC.trans (Nat.le_mul_of_pos_right C hP1)
  have hLogB : Nat.log2 Bmax + 1 ≤
      circLogCB k mStack mState cSpace At Dt * (Nat.log2 mLen + 1) :=
    log2_mul_pow_le_circ C E mLen (by omega)
  refine ⟨fun n hn => ?_, hB4, hm2Le, hkLe, hLogB⟩
  set s := cSpace * (Nat.log2 n + 1)
  set P3 := 3 ^ (2 * s + 1)
  set tVal := At * (n + 1) ^ Dt
  set R := compiledRounds tVal
  set S := surfCard mStack mState k n s
  set N := balancedGateCount S R
  set r := (N + 1) ^ 5
  have hnm : n + 1 ≤ mLen + 2 := by omega
  have hpowE : ∀ e ≤ E, (n + 1) ^ e ≤ P := fun e he =>
    (Nat.pow_le_pow_left hnm e).trans (Nat.pow_le_pow_right (by omega) he)
  have hN1 := circN_poly k mStack mState cSpace At Dt n
  have hN1_pow : (N + 1) ^ 10 ≤ (circCN k mStack mState cSpace At) ^ 10 * P := by
    calc (N + 1) ^ 10
        ≤ (circCN k mStack mState cSpace At * (n + 1) ^ circDN k cSpace Dt) ^ 10 :=
          Nat.pow_le_pow_left hN1 10
      _ = (circCN k mStack mState cSpace At) ^ 10 * (n + 1) ^ (10 * circDN k cSpace Dt) := by
          rw [mul_pow, ← pow_mul, mul_comm (circDN k cSpace Dt) 10]
      _ ≤ (circCN k mStack mState cSpace At) ^ 10 * P :=
          Nat.mul_le_mul_left _ (hpowE _ (by dsimp only [E]; unfold circBMaxE; omega))
  have hr2 : r ^ 2 = (N + 1) ^ 10 := by dsimp only [r]; rw [← pow_mul]
  have hN_le_r : N ≤ r := (Nat.le_succ N).trans (Nat.le_self_pow (by decide) (N + 1))
  have hr_le_r2 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
  have hPB : 2 * cwPrimeBase N r ≤ 4 * (circCN k mStack mState cSpace At) ^ 10 * P + 4 := by
    have h1 : cwPrimeBase N r ≤ r ^ 2 + N + 2 := by dsimp only [cwPrimeBase_eq]; omega
    have h2 : 2 * cwPrimeBase N r ≤ 4 * (N + 1) ^ 10 + 4 := by omega
    linarith only [h2, hN1_pow]
  have h4PB : 4 * (circCN k mStack mState cSpace At) ^ 10 * P + 4 ≤ Bmax := by
    have hC1 : 4 * (circCN k mStack mState cSpace At) ^ 10 + 4 ≤ C := by
      dsimp only [C]; unfold circBMaxC; omega
    have h4P : 4 ≤ 4 * P := Nat.le_mul_of_pos_right 4 hP1
    calc 4 * (circCN k mStack mState cSpace At) ^ 10 * P + 4
        ≤ 4 * (circCN k mStack mState cSpace At) ^ 10 * P + 4 * P := Nat.add_le_add_left h4P _
      _ = (4 * (circCN k mStack mState cSpace At) ^ 10 + 4) * P := (Nat.add_mul ..).symm
      _ ≤ C * P := Nat.mul_le_mul_right P hC1
  have h2PB : 2 * cwPrimeBase N r ≤ Bmax := hPB.trans h4PB
  have htPB : 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ 4 * Bmax ^ 2 + 4 := by
    have hle : cwPrimeBase N r ≤ Bmax := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)) 4
  have h4t : 4 * tVal + 3 ≤ Bmax := by
    have h1 : 4 * tVal ≤ 4 * At * P := by
      have : 4 * tVal = 4 * At * (n + 1) ^ Dt := by dsimp only [tVal]; ring
      rw [this]; exact Nat.mul_le_mul_left _ (hpowE Dt (by dsimp only [E]; unfold circBMaxE; omega))
    have hC1 : 4 * At + 3 ≤ C := by dsimp only [C]; unfold circBMaxC; omega
    have h3P : 3 ≤ 3 * P := Nat.le_mul_of_pos_right 3 hP1
    calc 4 * tVal + 3 ≤ 4 * At * P + 3 * P := Nat.add_le_add h1 h3P
      _ = (4 * At + 3) * P := (Nat.add_mul ..).symm
      _ ≤ C * P := Nat.mul_le_mul_right P hC1
  have hP3' := circP3_poly cSpace n
  have hP3B : P3 ≤ Bmax := by
    have hE_ep : circEP3 cSpace ≤ E := by
      dsimp only [E]; unfold circBMaxE; rw [Nat.add_mul, one_mul]; omega
    have h1 : P3 ≤ 3 * 2 ^ circEP3 cSpace * P :=
      hP3'.trans (Nat.mul_le_mul_left _ (hpowE _ hE_ep))
    have hC1 : 3 * 2 ^ circEP3 cSpace ≤ C := by dsimp only [C]; unfold circBMaxC; omega
    exact h1.trans (Nat.mul_le_mul_right P hC1)
  have hP3kB : P3 ^ k ≤ Bmax := by
    have hE_kep : k * circEP3 cSpace ≤ E := by
      dsimp only [E]; unfold circBMaxE; rw [Nat.add_mul, one_mul]; omega
    have h1 : P3 ^ k ≤ (3 * 2 ^ circEP3 cSpace) ^ k * P := by
      calc P3 ^ k ≤ (3 * 2 ^ circEP3 cSpace * (n + 1) ^ circEP3 cSpace) ^ k :=
            Nat.pow_le_pow_left hP3' k
        _ = (3 * 2 ^ circEP3 cSpace) ^ k * (n + 1) ^ (k * circEP3 cSpace) := by
            rw [mul_pow, ← pow_mul, mul_comm (circEP3 cSpace) k]
        _ ≤ (3 * 2 ^ circEP3 cSpace) ^ k * P := Nat.mul_le_mul_left _ (hpowE _ hE_kep)
    have hC1 : (3 * 2 ^ circEP3 cSpace) ^ k ≤ C := by dsimp only [C]; unfold circBMaxC; omega
    exact h1.trans (Nat.mul_le_mul_right P hC1)
  have hrB : r ≤ Bmax := by
    have h1 : r ≤ cwPrimeBase N r := by dsimp only [cwPrimeBase_eq]; omega
    omega
  have hNB : N ≤ Bmax := hN_le_r.trans hrB
  have hnbB : nodeBudget (2 * R + 4) ≤ Bmax := by
    have h1 := (nodeBudget_compiledRounds_le At Dt n).trans
      (Nat.mul_le_mul_left _ (hpowE (6 * Dt) (by dsimp only [E]; unfold circBMaxE; omega)))
    have hC1 : 1536 * (4 * At + 4) ^ 6 ≤ C := by dsimp only [C]; unfold circBMaxC; omega
    exact h1.trans (Nat.mul_le_mul_right P hC1)
  exact ⟨h2PB, htPB, hB4, h4t, hP3B, hP3kB, hNB, hrB, hnbB⟩

/-! ### 2. `log^{1+α}` State-Size, `ValMax`, and Polynomial Fuel Bounds -/

theorem circuit_cdc_space_bound (cHash cCap cf C_B L log1A logPos logB : ℕ)
    (hCB1 : 1 ≤ C_B) (hL1 : 1 ≤ L) (hL : L ≤ log1A)
    (hPosLog : logPos ≤ 2 * (cCap + 20) * L)
    (hLogB : logB ≤ C_B * L) :
    let C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
    let M0 := C_m * (log1A + 1)
    let Emax := 64 * M0 + 64
    let P3max := 32 * M0 + 32
    let WrMax := 16 * M0 + 16
    let Hmax := 64 * logPos + 64 * (cCap * L + 22) + 128
    let Pmax := 8 * logB + 8
    let subIMax := 64 * logB + 4 * Hmax + 4 * Pmax + 64
    let subGMax := 16 * M0 + 16
    let subOMax := 32 * M0 + 4 * Emax + 4 * P3max + 64
    let subWMax := 32 * M0 + 4 * Emax + 4 * WrMax + 32
    let cs := 20000 * C_m + 100000 * (cCap + cHash + 2) + 100000
    800 * (M0 + 1) + 16 * Emax + 16 * subIMax + 16 * subGMax + 16 * subOMax + 16 * subWMax + 600 ≤
      cs * (log1A + 1) ∧ logB ≤ M0 := by
  have hHmax : 64 * logPos + 64 * (cCap * L + 22) + 128 ≤ (200 * cCap + 4000) * (log1A + 1) := by
    have h1 : 64 * logPos ≤ (128 * cCap + 2560) * L :=
      (Nat.mul_le_mul_left 64 hPosLog).trans (le_of_eq (by ring))
    have h2 : 64 * (cCap * L + 22) + 128 = 64 * cCap * L + 1536 := by ring
    have hA : (128 * cCap + 2560) * L + 64 * cCap * L = (192 * cCap + 2560) * L := by ring
    have hB : (192 * cCap + 2560) * L ≤ (192 * cCap + 2560) * (log1A + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hC : 1536 ≤ 1440 * (log1A + 1) := by
      have : 2 ≤ log1A + 1 := by omega
      exact (by decide : 1536 ≤ 1440 * 2).trans (Nat.mul_le_mul_left 1440 this)
    rw [Nat.add_assoc, h2, ← Nat.add_assoc]
    calc 64 * logPos + 64 * cCap * L + 1536
        ≤ (128 * cCap + 2560) * L + 64 * cCap * L + 1536 :=
          Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
      _ = (192 * cCap + 2560) * L + 1536 := by rw [hA]
      _ ≤ (192 * cCap + 2560) * (log1A + 1) + 1440 * (log1A + 1) := Nat.add_le_add hB hC
      _ = (192 * cCap + 4000) * (log1A + 1) := by ring
      _ ≤ (200 * cCap + 4000) * (log1A + 1) := Nat.mul_le_mul_right _ (by omega)
  have hPmax : 8 * logB + 8 ≤ 16 * C_B * (log1A + 1) := by
    have h1 : 8 * logB ≤ 8 * C_B * (log1A + 1) := by
      calc 8 * logB ≤ 8 * (C_B * L) := Nat.mul_le_mul_left 8 hLogB
        _ = 8 * C_B * L := (Nat.mul_assoc ..).symm
        _ ≤ 8 * C_B * (log1A + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 8 ≤ 8 * C_B * (log1A + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right 8 (Nat.mul_pos hCB1 (Nat.succ_pos _))
    rw [show 16 * C_B * (log1A + 1) = 8 * C_B * (log1A + 1) + 8 * C_B * (log1A + 1) by ring]
    exact Nat.add_le_add h1 h2
  have hSubI : 64 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
      4 * (8 * logB + 8) + 64 ≤ (150 * C_B + 800 * cCap + 20000) * (log1A + 1) := by
    have h1 : 64 * logB ≤ 64 * C_B * (log1A + 1) := by
      calc 64 * logB ≤ 64 * (C_B * L) := Nat.mul_le_mul_left 64 hLogB
        _ = 64 * C_B * L := (Nat.mul_assoc ..).symm
        _ ≤ 64 * C_B * (log1A + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) ≤ (800 * cCap + 16000) * (log1A + 1) :=
      (Nat.mul_le_mul_left 4 hHmax).trans (le_of_eq (by ring))
    have h3 : 4 * (8 * logB + 8) ≤ 64 * C_B * (log1A + 1) :=
      (Nat.mul_le_mul_left 4 hPmax).trans (le_of_eq (by ring))
    have h4 : 64 ≤ 4000 * (log1A + 1) :=
      (by decide : 64 ≤ 4000).trans (Nat.le_mul_of_pos_right 4000 (Nat.succ_pos _))
    have h5 : 64 * C_B * (log1A + 1) + (800 * cCap + 16000) * (log1A + 1) +
        64 * C_B * (log1A + 1) + 4000 * (log1A + 1) ≤
        (150 * C_B + 800 * cCap + 20000) * (log1A + 1) := by
      rw [show 64 * C_B * (log1A + 1) + (800 * cCap + 16000) * (log1A + 1) +
          64 * C_B * (log1A + 1) + 4000 * (log1A + 1) =
          (128 * C_B + 800 * cCap + 20000) * (log1A + 1) by ring]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (by decide)) _) _)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4).trans h5
  set C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
  have hCB_Cm : C_B ≤ C_m := by
    have : 4 * (cf + 1) * (C_B + 4) = 4 * cf * C_B + 4 * C_B + 16 * cf + 16 := by ring
    dsimp only [C_m]; omega
  refine ⟨?_, hLogB.trans ((Nat.mul_le_mul_right L hCB_Cm).trans
    (Nat.mul_le_mul_left C_m (by omega)))⟩
  set M0 := C_m * (log1A + 1)
  have h1 : 14368 * M0 = 14368 * C_m * (log1A + 1) := by dsimp only [M0]; ring
  have h2 : 15480 ≤ 20000 * (log1A + 1) :=
    (by decide : 15480 ≤ 20000).trans (Nat.le_mul_of_pos_right 20000 (Nat.succ_pos _))
  have h3 : 16 * (64 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
      4 * (8 * logB + 8) + 64) ≤ (2400 * C_m + 12800 * cCap + 320000) * (log1A + 1) := by
    have h3a := (Nat.mul_le_mul_left 16 hSubI).trans (le_of_eq (by ring :
      16 * ((150 * C_B + 800 * cCap + 20000) * (log1A + 1)) =
        (2400 * C_B + 12800 * cCap + 320000) * (log1A + 1)))
    exact h3a.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2400 hCB_Cm) _) _))
  have h4 : 14368 * C_m + 20000 + (2400 * C_m + 12800 * cCap + 320000) ≤
      20000 * C_m + 100000 * (cCap + cHash + 2) + 100000 := by
    have hC200 : 200 ≤ C_m := Nat.le_add_left 200 _
    linarith
  have hEq : 800 * (M0 + 1) + 16 * (64 * M0 + 64) +
      16 * (64 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
        4 * (8 * logB + 8) + 64) +
      16 * (16 * M0 + 16) +
      16 * (32 * M0 + 4 * (64 * M0 + 64) + 4 * (32 * M0 + 32) + 64) +
      16 * (32 * M0 + 4 * (64 * M0 + 64) + 4 * (16 * M0 + 16) + 32) + 600 =
      14368 * M0 + 15480 +
        16 * (64 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
          4 * (8 * logB + 8) + 64) := by
    ring
  rw [hEq, h1]
  calc 14368 * C_m * (log1A + 1) + 15480 + _
      ≤ 14368 * C_m * (log1A + 1) + 20000 * (log1A + 1) +
          (2400 * C_m + 12800 * cCap + 320000) * (log1A + 1) :=
        Nat.add_le_add (Nat.add_le_add_left h2 _) h3
    _ = (14368 * C_m + 20000 + (2400 * C_m + 12800 * cCap + 320000)) * (log1A + 1) := by ring
    _ ≤ (20000 * C_m + 100000 * (cCap + cHash + 2) + 100000) * (log1A + 1) :=
        Nat.mul_le_mul_right _ h4

theorem circuit_def_sz_bounds {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt cHash cCap : ℕ) (ΔFn : ℕ → ℕ)
    (Bmax M0 Hmax Pmax subIMax Emax P3max WrMax subGMax subOMax subWMax : ℕ)
    (hB4 : 4 ≤ Bmax) (_hH128 : 128 ≤ Hmax)
    (_hPmax : 8 * (Nat.log2 Bmax + 1) + 8 ≤ Pmax)
    (_hSubI : 64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64 ≤ subIMax)
    (hLogB : Nat.log2 Bmax + 1 ≤ M0)
    (hEmax : 64 * M0 + 64 ≤ Emax) (hP3max : 32 * M0 + 32 ≤ P3max)
    (hWrmax : 16 * M0 + 16 ≤ WrMax) (hGmax : 16 * M0 + 16 ≤ subGMax)
    (hOmax : 32 * M0 + 4 * Emax + 4 * P3max + 64 ≤ subOMax)
    (hWmax : 32 * M0 + 4 * Emax + 4 * WrMax + 32 ≤ subWMax) :
    let B := circuitBackend M eStack eState cSpace At Dt cHash cCap ΔFn
    (encCircuitEnv B.defaultEnv).length ≤ Emax ∧
    (encCircuitGateState B.defaultGate).length ≤ subGMax ∧
    (encCircuitOrState B.defaultOr).length ≤ subOMax ∧
    (encWordReadState wordReadDefault).length ≤ WrMax ∧
    (encCircuitWeightState B.defaultWeight).length ≤ subWMax := by
  intro B
  have hEncB : ∀ z ≤ Bmax, (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_of_le hz).trans ((length_encNat_le_log2_succ Bmax).trans hLogB)
  have h0 := hEncB 0 (Nat.zero_le _); have h1 := hEncB 1 (by omega)
  have h2 := hEncB 2 (by omega); have h3 := hEncB 3 (by omega)
  have h7 : (encNat 7).length ≤ M0 := by
    have h4 : 3 ≤ Nat.log2 Bmax + 1 := by
      have : 2 ≤ Nat.log2 Bmax := by
        rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by omega)
      omega
    have h7len : (encNat 7).length = 3 := by decide
    omega
  have hDefEnv : (encCircuitEnv B.defaultEnv).length ≤ Emax :=
    (length_encCircuitEnv_le h0 h0 h0 h0 h0 h0 h0 h1 h0 h0 h0 h0 h2 h1).trans hEmax
  have hDefG : (encCircuitGateState B.defaultGate).length ≤ subGMax :=
    (length_encCircuitGateState_le h0 h0 h0 h0).trans hGmax
  have hP30 : (encPow3VecState (pow3VecStart 1 1 0)).length ≤ P3max := by
    simp only [pow3VecStart_eq, encPow3VecState_apply, length_encPair, Nat.zero_mod]; omega
  have hDefO : (encCircuitOrState B.defaultOr).length ≤ subOMax :=
    (length_encCircuitOrState_le h7 h0 h0 h0 h0 hDefEnv hP30).trans hOmax
  have hDefWr : (encWordReadState wordReadDefault).length ≤ WrMax := by
    simp only [wordReadDefault_eq, encWordReadState_eq, length_encPair]; omega
  have hDefW : (encCircuitWeightState B.defaultWeight).length ≤ subWMax :=
    (length_encCircuitWeightState_le h3 h0 h0 h0 hDefEnv hDefWr).trans hWmax
  exact ⟨hDefEnv, hDefG, hDefO, hDefWr, hDefW⟩

theorem circuit_logValMax_le_M0 {α : ℝ} (hα0 : 0 ≤ α)
    (N nb r Δ Bmax cf C_B mLen M0 : ℕ)
    (hr1 : 1 ≤ r) (hNB : N ≤ Bmax) (hnbB : nb ≤ Bmax) (hRB : r ≤ Bmax) (hB4 : 4 ≤ Bmax)
    (hLogB : Nat.log2 Bmax + 1 ≤ C_B * (Nat.log2 mLen + 1))
    (hΔ : Δ ≤ cf * ⌈((Nat.log2 mLen + 1 : ℕ) : ℝ) ^ α⌉₊)
    (hM0 : ((2 * cf + 3) * (C_B + 4) + 10) * (log1PlusAlpha α mLen + 1) ≤ M0) :
    Nat.log2 ((N + 1) * (nb + 1) * (r * (8 * r + 1) ^ Δ + 1) + 2 * (N + 1) + 40) + 1 ≤ M0 := by
  set L := Nat.log2 mLen + 1
  set Wmax := r * (8 * r + 1) ^ Δ
  have hL_le : L ≤ log1PlusAlpha α mLen := le_log1PlusAlpha hα0 mLen
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h8r : 8 * r + 1 ≤ 16 * Bmax := by omega
  have h16B : 16 * Bmax < 2 ^ (Nat.log2 Bmax + 5) := by
    have h0 : Bmax < 2 ^ (Nat.log2 Bmax + 1) := Nat.lt_log2_self
    have h1 : 2 ^ (Nat.log2 Bmax + 5) = 16 * 2 ^ (Nat.log2 Bmax + 1) := by
      rw [pow_add]; norm_num; ring
    omega
  have hWlt : Wmax + 1 < 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5) + 1) := by
    have h1 : Wmax ≤ (16 * Bmax) ^ (Δ + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h8r Δ)
    have h2 : (16 * Bmax) ^ (Δ + 1) < (2 ^ (Nat.log2 Bmax + 5)) ^ (Δ + 1) :=
      Nat.pow_lt_pow_left h16B (Nat.succ_ne_zero Δ)
    have h3 : (2 ^ (Nat.log2 Bmax + 5)) ^ (Δ + 1) = 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5)) := by
      rw [← pow_mul, Nat.mul_comm]
    have h4 : 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5)) <
        2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5) + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    omega
  have hProd : (N + 1) * (nb + 1) ≤ (16 * Bmax) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hTot : (N + 1) * (nb + 1) * (Wmax + 1) + 2 * (N + 1) + 40 <
      2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 3) := by
    have h1 : (16 * Bmax) ^ 2 < 2 ^ (2 * (Nat.log2 Bmax + 5)) := by
      calc (16 * Bmax) ^ 2 < (2 ^ (Nat.log2 Bmax + 5)) ^ 2 := Nat.pow_lt_pow_left h16B two_ne_zero
        _ = 2 ^ (2 * (Nat.log2 Bmax + 5)) := by rw [← pow_mul, Nat.mul_comm]
    have h2 : (N + 1) * (nb + 1) * (Wmax + 1) <
        2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by
      calc (N + 1) * (nb + 1) * (Wmax + 1)
          ≤ (16 * Bmax) ^ 2 * (Wmax + 1) := Nat.mul_le_mul_right _ hProd
        _ < 2 ^ (2 * (Nat.log2 Bmax + 5)) * 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5) + 1) :=
            Nat.mul_lt_mul'' h1 hWlt
        _ = 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by rw [← pow_add]; congr 1; ring
    have h3 : 2 * (N + 1) + 40 < 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by
      have hlin : 2 * (N + 1) + 40 < 16 * Bmax := by omega
      have hexp : Nat.log2 Bmax + 5 ≤ (Δ + 3) * (Nat.log2 Bmax + 5) + 1 := by
        have : 1 * (Nat.log2 Bmax + 5) ≤ (Δ + 3) * (Nat.log2 Bmax + 5) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact (hlin.trans h16B).trans_le (Nat.pow_le_pow_right two_pos hexp)
    have h4 : 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 3) =
        4 * 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by rw [pow_add]; norm_num; ring
    omega
  have hlg : Nat.log2 ((N + 1) * (nb + 1) * (Wmax + 1) + 2 * (N + 1) + 40) ≤
      (Δ + 3) * (Nat.log2 Bmax + 5) + 2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hTot)
  have hmul1 : (Δ + 3) * (Nat.log2 Bmax + 5) ≤ (cf * ⌈(L : ℝ) ^ α⌉₊ + 3) * ((C_B + 4) * L) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [show (C_B + 4) * L = C_B * L + 4 * L by ring]; omega
  have hceilL : ⌈(L : ℝ) ^ α⌉₊ * L ≤ 2 * log1PlusAlpha α mLen :=
    ceil_rpow_mul_le_log1PlusAlpha hα0 mLen
  have hmul2 : (cf * ⌈(L : ℝ) ^ α⌉₊ + 3) * ((C_B + 4) * L) ≤
      (2 * cf + 3) * (C_B + 4) * (log1PlusAlpha α mLen + 1) := by
    have hexp : (cf * ⌈(L : ℝ) ^ α⌉₊ + 3) * ((C_B + 4) * L) =
        cf * (C_B + 4) * (⌈(L : ℝ) ^ α⌉₊ * L) + 3 * (C_B + 4) * L := by ring
    have hA : cf * (C_B + 4) * (⌈(L : ℝ) ^ α⌉₊ * L) ≤
        2 * cf * (C_B + 4) * (log1PlusAlpha α mLen + 1) := by
      calc cf * (C_B + 4) * (⌈(L : ℝ) ^ α⌉₊ * L)
          ≤ cf * (C_B + 4) * (2 * log1PlusAlpha α mLen) := Nat.mul_le_mul_left _ hceilL
        _ = 2 * cf * (C_B + 4) * log1PlusAlpha α mLen := by ring
        _ ≤ 2 * cf * (C_B + 4) * (log1PlusAlpha α mLen + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hB' : 3 * (C_B + 4) * L ≤ 3 * (C_B + 4) * (log1PlusAlpha α mLen + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsum : 2 * cf * (C_B + 4) * (log1PlusAlpha α mLen + 1) +
        3 * (C_B + 4) * (log1PlusAlpha α mLen + 1) =
        (2 * cf + 3) * (C_B + 4) * (log1PlusAlpha α mLen + 1) := by ring
    rw [hexp, ← hsum]; exact Nat.add_le_add hA hB'
  have h10 : 10 ≤ 10 * (log1PlusAlpha α mLen + 1) := Nat.le_mul_of_pos_right 10 (Nat.succ_pos _)
  have hfin : (2 * cf + 3) * (C_B + 4) * (log1PlusAlpha α mLen + 1) + 10 ≤ M0 := by
    rw [Nat.add_mul] at hM0; exact (Nat.add_le_add_left h10 _).trans hM0
  exact (Nat.add_le_add_right (hlg.trans (Nat.add_le_add_right (hmul1.trans hmul2) 2)) 1).trans
    (by omega)

theorem circuit_cdcBodyFuel_le_poly {N bitsN targetLayer tOr tWeight K C0 : ℕ}
    (hK : 10 ≤ K) (_hC0 : 1 ≤ C0)
    (hN : N ≤ K) (hL : targetLayer ≤ K) (hB : bitsN ≤ K)
    (hnb : nodeBudget targetLayer ≤ K) (htO : tOr ≤ C0 * K) (htW : tWeight ≤ C0 * K) :
    cdcBodyFuel N bitsN targetLayer 0 tOr tWeight ≤ (12 * C0 + 40) * K ^ 6 := by
  have hK1 : 1 ≤ K := by omega
  have hK2 : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have hK3 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by decide)
  have hK4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by decide)
  have hK5 : K ^ 4 ≤ K ^ 5 := Nat.pow_le_pow_right hK1 (by decide)
  have hK6 : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right hK1 (by decide)
  have hdfs : dfsStepUnit bitsN 0 tOr tWeight ≤ (2 * C0 + 4) * K := by
    rw [dfsStepUnit_eq]
    rw [show (2 * C0 + 4) * K = C0 * K + C0 * K + 4 * K by ring]
    omega
  have hchk : chkStepUnit targetLayer bitsN 0 tOr tWeight ≤ (2 * C0 + 5) * K ^ 2 := by
    rw [chkStepUnit_eq]
    have h1 : nodeBudget targetLayer * dfsStepUnit bitsN 0 tOr tWeight ≤
        K * ((2 * C0 + 4) * K) := Nat.mul_le_mul hnb hdfs
    have h2 : K * ((2 * C0 + 4) * K) = (2 * C0 + 4) * K ^ 2 := by ring
    have h3 : 10 ≤ K ^ 2 := by nlinarith
    rw [show (2 * C0 + 5) * K ^ 2 = (2 * C0 + 4) * K ^ 2 + K ^ 2 by ring]
    omega
  have hors : orScanStepUnit N targetLayer bitsN 0 tOr tWeight ≤ (3 * C0 + 6) * K ^ 3 := by
    rw [orScanStepUnit_eq]
    have h1 : N * chkStepUnit targetLayer bitsN 0 tOr tWeight ≤ K * ((2 * C0 + 5) * K ^ 2) :=
      Nat.mul_le_mul hN hchk
    have h2 : K * ((2 * C0 + 5) * K ^ 2) = (2 * C0 + 5) * K ^ 3 := by ring
    have h3 : C0 * K ≤ C0 * K ^ 3 := Nat.mul_le_mul_left C0 (hK2.trans hK3)
    have h4 : 10 ≤ K ^ 3 := by nlinarith
    rw [show (3 * C0 + 6) * K ^ 3 = (2 * C0 + 5) * K ^ 3 + C0 * K ^ 3 + K ^ 3 by ring]
    omega
  have hnxt : nextLayerStepUnit N targetLayer bitsN 0 tOr tWeight ≤ (8 * C0 + 20) * K ^ 4 := by
    rw [nextLayerStepUnit_eq]
    have h1 : N * orScanStepUnit N targetLayer bitsN 0 tOr tWeight ≤ K * ((3 * C0 + 6) * K ^ 3) :=
      Nat.mul_le_mul hN hors
    have h2 : K * ((3 * C0 + 6) * K ^ 3) = (3 * C0 + 6) * K ^ 4 := by ring
    have h3 : 2 * (N * chkStepUnit targetLayer bitsN 0 tOr tWeight + 2) ≤
        (4 * C0 + 11) * K ^ 4 := by
      have ha : N * chkStepUnit targetLayer bitsN 0 tOr tWeight ≤ (2 * C0 + 5) * K ^ 3 :=
        (Nat.mul_le_mul hN hchk).trans (le_of_eq (by ring))
      have hb : (2 * C0 + 5) * K ^ 3 ≤ (2 * C0 + 5) * K ^ 4 := Nat.mul_le_mul_left _ hK4
      have hc : 4 ≤ K ^ 4 := by nlinarith
      rw [show (4 * C0 + 11) * K ^ 4 = 2 * ((2 * C0 + 5) * K ^ 4) + K ^ 4 by ring]
      omega
    have h4 : C0 * K ≤ C0 * K ^ 4 := Nat.mul_le_mul_left C0 ((hK2.trans hK3).trans hK4)
    have h5 : 20 ≤ 3 * K ^ 4 := by nlinarith
    rw [show (8 * C0 + 20) * K ^ 4 =
      (3 * C0 + 6) * K ^ 4 + (4 * C0 + 11) * K ^ 4 + C0 * K ^ 4 + 3 * K ^ 4 by ring]
    omega
  have hloop : layerLoopStepUnit N targetLayer bitsN 0 tOr tWeight ≤ (10 * C0 + 28) * K ^ 5 := by
    rw [layerLoopStepUnit_eq]
    have h1 : N * nextLayerStepUnit N targetLayer bitsN 0 tOr tWeight ≤
        (8 * C0 + 20) * K ^ 5 := (Nat.mul_le_mul hN hnxt).trans (le_of_eq (by ring))
    have h2 : N * chkStepUnit targetLayer bitsN 0 tOr tWeight ≤ (2 * C0 + 5) * K ^ 5 :=
      ((Nat.mul_le_mul hN hchk).trans (le_of_eq (by ring))).trans
        (Nat.mul_le_mul_left _ (hK4.trans hK5))
    have h3 : 30 ≤ 3 * K ^ 5 := by nlinarith
    rw [show (10 * C0 + 28) * K ^ 5 =
      (8 * C0 + 20) * K ^ 5 + (2 * C0 + 5) * K ^ 5 + 3 * K ^ 5 by ring]
    omega
  rw [cdcBodyFuel_eq]
  have htl : targetLayer + 1 ≤ K + 1 := by omega
  have hA : (targetLayer + 1) * layerLoopStepUnit N targetLayer bitsN 0 tOr tWeight ≤
      (11 * C0 + 31) * K ^ 6 := by
    have h1 : (targetLayer + 1) * layerLoopStepUnit N targetLayer bitsN 0 tOr tWeight ≤
        (K + 1) * ((10 * C0 + 28) * K ^ 5) := Nat.mul_le_mul htl hloop
    have h2 : (K + 1) * ((10 * C0 + 28) * K ^ 5) =
        (10 * C0 + 28) * K ^ 6 + (10 * C0 + 28) * K ^ 5 := by ring
    have h3 : (10 * C0 + 28) * K ^ 5 ≤ (C0 + 3) * K ^ 6 := by
      have h10 : 10 * C0 + 28 ≤ (C0 + 3) * K := by nlinarith
      calc (10 * C0 + 28) * K ^ 5 ≤ ((C0 + 3) * K) * K ^ 5 := Nat.mul_le_mul_right _ h10
        _ = (C0 + 3) * K ^ 6 := by ring
    rw [show (11 * C0 + 31) * K ^ 6 = (10 * C0 + 28) * K ^ 6 + (C0 + 3) * K ^ 6 by ring]
    omega
  have hB' : N * (0 + tWeight + 10) ≤ (C0 + 1) * K ^ 6 := by
    rw [Nat.zero_add]
    have h1 : N * (tWeight + 10) ≤ K * ((C0 + 1) * K) := by
      refine Nat.mul_le_mul hN ?_; rw [Nat.add_mul, one_mul]; omega
    have h2 : K * ((C0 + 1) * K) = (C0 + 1) * K ^ 2 := by ring
    have h3 : (C0 + 1) * K ^ 2 ≤ (C0 + 1) * K ^ 6 :=
      Nat.mul_le_mul_left _ (((hK3.trans hK4).trans hK5).trans hK6)
    omega
  have hC' : 30 ≤ 8 * K ^ 6 := by nlinarith
  rw [show (12 * C0 + 40) * K ^ 6 =
    (11 * C0 + 31) * K ^ 6 + (C0 + 1) * K ^ 6 + 8 * K ^ 6 by ring]
  omega

theorem circuit_init_fuel_le_T (cHash cCap cf C_m k cSpace mLen Bmax : ℕ) (hB4 : 4 ≤ Bmax) :
    let L := Nat.log2 mLen + 1
    let cap := cCap * L + 20
    let tPrime := 4 * Bmax ^ 2 + 4
    let tI := (mLen + L + 24 * cap + 30) + 4 * Bmax + tPrime + 20
    tI + 3 ≤ 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6 := by
  have hLleM : Nat.log2 mLen + 1 ≤ mLen + 1 := by have := Nat.log2_le_self mLen; omega
  have h1 : mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 ≤
      (25 * cCap + 600) * (mLen + 4) := by
    have h24 : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 24 * cCap * (mLen + 4) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have hB : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 25 * cCap * (mLen + 4) :=
      h24.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 =
        24 * (cCap * (Nat.log2 mLen + 1)) + (mLen + (Nat.log2 mLen + 1) + 510) by ring,
      show (25 * cCap + 600) * (mLen + 4) = 25 * cCap * (mLen + 4) + 600 * (mLen + 4) by ring]
    exact Nat.add_le_add hB (by omega)
  have h2 : (25 * cCap + 600) * (mLen + 4) ≤ 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 :=
    Nat.mul_le_mul (by linarith) (Nat.le_self_pow two_ne_zero _)
  have h3 : 4 * Bmax + (4 * Bmax ^ 2 + 4) + 23 ≤ 10 * (Bmax + 10) ^ 6 := by
    have hsq : (Bmax + 10) ^ 2 ≤ (Bmax + 10) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlin : Bmax + 10 ≤ (Bmax + 10) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hexp : 4 * Bmax ^ 2 ≤ 4 * (Bmax + 10) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have h10 : 10 ≤ (Bmax + 10) ^ 2 := (by omega : 10 ≤ Bmax + 10).trans hlin
    exact (by omega : 4 * Bmax + (4 * Bmax ^ 2 + 4) + 23 ≤ 10 * (Bmax + 10) ^ 2).trans
      (Nat.mul_le_mul_left 10 hsq)
  have h5 : 10 * (Bmax + 10) ^ 6 ≤
      4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6 :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only
  rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 +
      4 * Bmax + (4 * Bmax ^ 2 + 4) + 20 + 3 =
      (mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30) +
        (4 * Bmax + (4 * Bmax ^ 2 + 4) + 23) by ring]
  exact Nat.add_le_add (h1.trans h2) (h3.trans h5)

theorem circuit_fuel_le_T (cHash cCap cf C_m k cSpace mLen Bmax N bitsN targetLayer s b Δ : ℕ)
    (hB4 : 4 ≤ Bmax) (hmB : mLen + 2 ≤ Bmax) (hkB : k ≤ Bmax)
    (hNB : N ≤ Bmax) (hLB : targetLayer ≤ Bmax) (hbitsB : bitsN ≤ Bmax)
    (hnbB : nodeBudget targetLayer ≤ Bmax)
    (hsLe : s ≤ cSpace * (Nat.log2 mLen + 1))
    (hbLe : b ≤ cHash * (Nat.log2 mLen + 1))
    (hΔLe : Δ ≤ cf * (Nat.log2 mLen + 1)) :
    let L := Nat.log2 mLen + 1
    let cap := cCap * L + 20
    let tPrime := 4 * Bmax ^ 2 + 4
    let tI := (mLen + L + 24 * cap + 30) + 4 * Bmax + tPrime + 20
    let tOr := 2 * k * (2 * s + 1) + 6
    let tW := b + Δ + 4
    tI + 1 + cdcBodyFuel N bitsN targetLayer 0 tOr tW ≤
      2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6 := by
  have hLleB : Nat.log2 mLen + 1 ≤ Bmax + 10 := by have := Nat.log2_le_self mLen; omega
  set C0 := C_m + cf + cHash + 4 * k * cSpace + 20
  have htOr_le : 2 * k * (2 * s + 1) + 6 ≤ C0 * (Bmax + 10) := by
    have h1 : 4 * k * s ≤ 4 * k * cSpace * (Bmax + 10) := by
      calc 4 * k * s ≤ 4 * k * (cSpace * (Nat.log2 mLen + 1)) := Nat.mul_le_mul_left _ hsLe
        _ = 4 * k * cSpace * (Nat.log2 mLen + 1) := by ring
        _ ≤ 4 * k * cSpace * (Bmax + 10) := Nat.mul_le_mul_left _ hLleB
    have h2 : 2 * k * (2 * s + 1) + 6 = 4 * k * s + 2 * k + 6 := by ring
    rw [h2, show C0 * (Bmax + 10) = (C_m + cf + cHash) * (Bmax + 10) +
      4 * k * cSpace * (Bmax + 10) + 20 * (Bmax + 10) by dsimp only [C0]; ring]
    omega
  have htW_le : b + Δ + 4 ≤ C0 * (Bmax + 10) := by
    have hbB : b ≤ cHash * (Bmax + 10) := hbLe.trans (Nat.mul_le_mul_left _ hLleB)
    have hΔB : Δ ≤ cf * (Bmax + 10) := hΔLe.trans (Nat.mul_le_mul_left _ hLleB)
    rw [show C0 * (Bmax + 10) = C_m * (Bmax + 10) + cf * (Bmax + 10) + cHash * (Bmax + 10) +
      4 * k * cSpace * (Bmax + 10) + 20 * (Bmax + 10) by dsimp only [C0]; ring]
    omega
  have hBody := circuit_cdcBodyFuel_le_poly (N := N) (bitsN := bitsN) (targetLayer := targetLayer)
    (K := Bmax + 10) (C0 := C0) (by omega)
    (by dsimp only [C0]; omega) (by omega) (by omega) (by omega) (by omega) htOr_le htW_le
  have hLleM : Nat.log2 mLen + 1 ≤ mLen + 1 := by have := Nat.log2_le_self mLen; omega
  have h1 : mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 ≤
      (25 * cCap + 600) * (mLen + 4) := by
    have h24 : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 24 * cCap * (mLen + 4) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have hB : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 25 * cCap * (mLen + 4) :=
      h24.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 =
        24 * (cCap * (Nat.log2 mLen + 1)) + (mLen + (Nat.log2 mLen + 1) + 510) by ring,
      show (25 * cCap + 600) * (mLen + 4) = 25 * cCap * (mLen + 4) + 600 * (mLen + 4) by ring]
    exact Nat.add_le_add hB (by omega)
  have h2 : (25 * cCap + 600) * (mLen + 4) ≤ 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 :=
    Nat.mul_le_mul (by linarith) (Nat.le_self_pow two_ne_zero _)
  have h3 : 4 * Bmax + (4 * Bmax ^ 2 + 4) + 21 ≤ 10 * (Bmax + 10) ^ 6 := by
    have hsq : (Bmax + 10) ^ 2 ≤ (Bmax + 10) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlin : Bmax + 10 ≤ (Bmax + 10) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hexp : 4 * Bmax ^ 2 ≤ 4 * (Bmax + 10) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have h10 : 10 ≤ (Bmax + 10) ^ 2 := (by omega : 10 ≤ Bmax + 10).trans hlin
    exact (by omega : 4 * Bmax + (4 * Bmax ^ 2 + 4) + 21 ≤ 10 * (Bmax + 10) ^ 2).trans
      (Nat.mul_le_mul_left 10 hsq)
  have h4 : 10 + (12 * C0 + 40) ≤ 4000 * (C_m + cf + cHash + k * cSpace + 20) :=
    Nat.le.intro (show 10 + (12 * C0 + 40) +
      (3988 * C_m + 3988 * cf + 3988 * cHash + 3952 * k * cSpace + 79710) =
      4000 * (C_m + cf + cHash + k * cSpace + 20) by dsimp only [C0]; ring)
  have h5 : 10 * (Bmax + 10) ^ 6 + (12 * C0 + 40) * (Bmax + 10) ^ 6 ≤
      4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h4
  dsimp only
  rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 +
      4 * Bmax + (4 * Bmax ^ 2 + 4) + 20 + 1 + _ =
      (mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30) +
        ((4 * Bmax + (4 * Bmax ^ 2 + 4) + 21) +
          cdcBodyFuel N bitsN targetLayer 0 (2 * k * (2 * s + 1) + 6) (b + Δ + 4)) by ring]
  exact Nat.add_le_add (h1.trans h2) ((Nat.add_le_add h3 hBody).trans h5)

end CircuitOracleAux

end Papers.arxiv_2512_09374
