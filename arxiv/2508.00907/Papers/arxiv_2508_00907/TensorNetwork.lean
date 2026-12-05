module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2508_00907.BinaryCircuit

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2508_00907.Background

/-!
# Tensor-Network Factorization Equation and Iterative Half Partial Trace

Formalization of Section 3.2 ("Tensor Network equation") of Mata Ali et al.,
*Prime Factorization Equation from a Tensor Network Perspective* (`arXiv:2508.00907`), under
standard Lean axioms:

1. **Circuit tensorization**: `gateIndicator`, `prod_gateIndicator_eq_ite`,
   `contractedCircuitTensor`, `contractedCircuitTensor_eq_ite`, `contractedAllWiresTensor`,
   `contractedAllWiresTensor_eq_ite`, `circuit_tensorization_eq_mul`, `mulNetworkTensor`, and
   `mulNetworkTensor_eq_indicator` (contracting internal wires yields $\mathbf{1}[y = pq]$).
2. **Output projection and reduced $q$-register**: `targetOutputTensor`,
   `targetOutputTensor_eq_indicator_mod`, `targetOutputTensor_eq_indicator`, `exposedMarginal`,
   `mem_support_exposedMarginal_iff`, `basicCompositeSelector`, `basicOddSelector`,
   `orderedCompositeSelector`, `reduced_q_register_support_nonempty`,
   `reduced_q_register_support_nonempty_odd`, `isNontrivialDivisor_of_mem_support_exposedMarginal`,
   and `semiprime_orientation_mem_support`.
3. **Iterative Half Partial Trace and recursive factorization**: `heavisidePos`, `bitMarginal`,
   `singletonSignDiff`, `singleton_recovery`, `projectBit`, `adaptiveHPT`,
   `adaptiveHPT_mem_support`, `adaptiveHPT_nontrivial_divisor`,
   `adaptiveHPT_odd_nontrivial_divisor`, `adaptiveHPT_semiprime_factors`, `factorizeList`,
   `prod_factorizeList`, `forall_prime_factorizeList`, and concrete witnesses ($N = 15, 33$).

## Main declarations

- `Papers.arxiv_2508_00907.gateIndicator`, `Papers.arxiv_2508_00907.prod_gateIndicator_eq_ite`,
  `Papers.arxiv_2508_00907.contractedCircuitTensor`,
  `Papers.arxiv_2508_00907.contractedCircuitTensor_eq_ite`,
  `Papers.arxiv_2508_00907.contractedAllWiresTensor`,
  `Papers.arxiv_2508_00907.circuit_tensorization_eq_mul`,
  `Papers.arxiv_2508_00907.mulNetworkTensor`,
  `Papers.arxiv_2508_00907.mulNetworkTensor_eq_indicator`.
- `Papers.arxiv_2508_00907.targetOutputTensor`,
  `Papers.arxiv_2508_00907.targetOutputTensor_eq_indicator`,
  `Papers.arxiv_2508_00907.exposedMarginal`,
  `Papers.arxiv_2508_00907.mem_support_exposedMarginal_iff`,
  `Papers.arxiv_2508_00907.basicCompositeSelector`, `Papers.arxiv_2508_00907.basicOddSelector`,
  `Papers.arxiv_2508_00907.orderedCompositeSelector`,
  `Papers.arxiv_2508_00907.reduced_q_register_support_nonempty`,
  `Papers.arxiv_2508_00907.reduced_q_register_support_nonempty_odd`,
  `Papers.arxiv_2508_00907.isNontrivialDivisor_of_mem_support_exposedMarginal`.
- `Papers.arxiv_2508_00907.heavisidePos`, `Papers.arxiv_2508_00907.bitMarginal`,
  `Papers.arxiv_2508_00907.singletonSignDiff`, `Papers.arxiv_2508_00907.singleton_recovery`,
  `Papers.arxiv_2508_00907.projectBit`, `Papers.arxiv_2508_00907.adaptiveHPT`,
  `Papers.arxiv_2508_00907.adaptiveHPT_mem_support`,
  `Papers.arxiv_2508_00907.adaptiveHPT_nontrivial_divisor`,
  `Papers.arxiv_2508_00907.adaptiveHPT_semiprime_factors`,
  `Papers.arxiv_2508_00907.factorizeList`, `Papers.arxiv_2508_00907.prod_factorizeList`,
  `Papers.arxiv_2508_00907.forall_prime_factorizeList`.

## Source correspondence

From `templateArxiv.tex` (`arXiv:2508.00907`, Sec. 3.2 ("Tensor Network equation"),
lines 188--275):

- Theorem 3.1 (`[Circuit tensorization]`, Eq. (5)): `gateIndicator`, `prod_gateIndicator_eq_ite`,
  `contractedCircuitTensor`, `contractedCircuitTensor_eq_ite`, `contractedAllWiresTensor`,
  `contractedAllWiresTensor_eq_ite`, `circuit_tensorization_eq_mul`, `mulNetworkTensor`,
  `mulNetworkTensor_eq_indicator`.
- Eqs. (6)--(8) & Theorem 3.2 (`[Reduced q-register and support]`): `targetOutputTensor`,
  `targetOutputTensor_eq_indicator_mod`, `targetOutputTensor_eq_indicator`, `exposedMarginal`,
  `mem_support_exposedMarginal_iff`, `basicCompositeSelector`, `basicOddSelector`,
  `orderedCompositeSelector`, `reduced_q_register_support_nonempty`,
  `reduced_q_register_support_nonempty_odd`, `isNontrivialDivisor_of_mem_support_exposedMarginal`,
  `semiprime_orientation_mem_support`.
- Eqs. (9)--(14) & recursive factorization: `heavisidePos`, `bitMarginal`, `singletonSignDiff`,
  `singleton_bitMarginal_eq`, `singleton_signDiff_mem`, `singleton_signDiff_ne_zero`,
  `singleton_recovery`, `projectBit`, `bitMarginal_true_add_false`,
  `exists_bitMarginal_pos_of_nonempty`, `projectBit_nonneg`,
  `projectBit_support_nonempty_of_bitMarginal_pos`, `adaptiveState`, `adaptiveHPT`,
  `adaptiveHPT_mem_support`, `adaptiveHPT_nontrivial_divisor`, `adaptiveHPT_odd_nontrivial_divisor`,
  `adaptiveHPT_semiprime_factors`, `factorizeList`, `prod_factorizeList`,
  `forall_prime_factorizeList`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00907

/-! ### Circuit Tensorization -/

/-- Indicator tensor of gate `k` in deterministic circuit `C`: equals `1` when the local gate
output values `gAssign ⟨k, ·⟩` agree with `C.gates k` on inputs `(x, gAssign)`, and `0`
otherwise. -/
noncomputable def gateIndicator (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2))
    (k : Fin C.numGates) : ℝ :=
  if (C.gates k).Compatible (fun w ↦ C.extendAssign x gAssign w.toTotalWire)
      (fun s ↦ gAssign ⟨k, s⟩) then
    1
  else
    0

/-- Definitional expansion of `gateIndicator`. -/
lemma gateIndicator_def (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) (k : Fin C.numGates) :
    gateIndicator C x gAssign k =
      if (C.gates k).Compatible (fun w ↦ C.extendAssign x gAssign w.toTotalWire)
          (fun s ↦ gAssign ⟨k, s⟩) then
        1
      else
        0 := rfl

/-- Product of all gate indicator tensors in `C` equals `1` if `gAssign` is globally compatible
with `x`, and `0` otherwise. -/
theorem prod_gateIndicator_eq_ite (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) :
    (∏ k : Fin C.numGates, gateIndicator C x gAssign k) =
      if C.IsCompatible x gAssign then 1 else 0 := by
  by_cases hcomp : C.IsCompatible x gAssign
  · simp only [hcomp, ↓reduceIte]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp [gateIndicator_def, hcomp k]
  · simp only [hcomp, ↓reduceIte]
    have hnot : ∃ k : Fin C.numGates,
        ¬ (C.gates k).Compatible (fun w ↦ C.extendAssign x gAssign w.toTotalWire)
          (fun s ↦ gAssign ⟨k, s⟩) := by
      rw [DetCircuit.isCompatible_def] at hcomp
      push Not at hcomp
      exact hcomp
    obtain ⟨k₀, hk₀⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [gateIndicator_def, hk₀]

/-- Tensor contraction of all non-output internal gate wires of `C` with primary inputs fixed to
`x` and designated outputs fixed to `y`. -/
noncomputable def contractedCircuitTensor (C : DetCircuit)
    (houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (_hinj : Function.Injective C.outWire)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) : ℝ :=
  ∑ u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2),
    ∏ k : Fin C.numGates, gateIndicator C x (C.spliceInternalOutput houtGate y u) k

/-- Definitional expansion of `contractedCircuitTensor`. -/
lemma contractedCircuitTensor_def (C : DetCircuit)
    (houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (hinj : Function.Injective C.outWire)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    contractedCircuitTensor C houtGate hinj x y =
      ∑ u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2),
        ∏ k : Fin C.numGates, gateIndicator C x (C.spliceInternalOutput houtGate y u) k := rfl

/-- Contracting all internal wires of a deterministic circuit `C` whose outputs map injectively
into gate outputs produces `1` if `C.eval x = y` and `0` otherwise. -/
theorem contractedCircuitTensor_eq_ite (C : DetCircuit)
    (houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (hinj : Function.Injective C.outWire)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    contractedCircuitTensor C houtGate hinj x y = if C.eval x = y then 1 else 0 := by
  rw [contractedCircuitTensor_def]
  have hsum : (∑ u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2),
      ∏ k : Fin C.numGates, gateIndicator C x (C.spliceInternalOutput houtGate y u) k) =
      ((∑ u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2),
        if C.IsCompatible x (C.spliceInternalOutput houtGate y u) then (1 : ℕ) else 0 : ℕ) :
        ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [prod_gateIndicator_eq_ite]
  rw [hsum, C.card_compatible_internal_eq_ite houtGate hinj x y]
  split_ifs <;> simp

/-- Contraction over all gate-wire assignments of `C` satisfying the output projection `y`. -/
noncomputable def contractedAllWiresTensor (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) : ℝ :=
  ∑ gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2),
    (∏ k : Fin C.numGates, gateIndicator C x gAssign k) *
      (∏ r : Fin C.numOut, if C.extendAssign x gAssign (C.outWire r) = y r then 1 else 0)

/-- Definitional expansion of `contractedAllWiresTensor`. -/
lemma contractedAllWiresTensor_def (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    contractedAllWiresTensor C x y =
      ∑ gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2),
        (∏ k : Fin C.numGates, gateIndicator C x gAssign k) *
          (∏ r : Fin C.numOut,
            if C.extendAssign x gAssign (C.outWire r) = y r then 1 else 0) := rfl

/-- Contracting all gate wires of `C` projected onto `y` yields `1` if `C.eval x = y` and `0`
otherwise. -/
theorem contractedAllWiresTensor_eq_ite (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    contractedAllWiresTensor C x y = if C.eval x = y then 1 else 0 := by
  rw [contractedAllWiresTensor_def]
  have hsum : (∑ gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2),
      (∏ k : Fin C.numGates, gateIndicator C x gAssign k) *
        (∏ r : Fin C.numOut, if C.extendAssign x gAssign (C.outWire r) = y r then 1 else 0)) =
      ((∑ gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2),
        if C.IsCompatible x gAssign ∧ ∀ r, C.extendAssign x gAssign (C.outWire r) = y r
        then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun gAssign _ ↦ ?_
    rw [prod_gateIndicator_eq_ite]
    have hprod : (∏ r : Fin C.numOut,
        if C.extendAssign x gAssign (C.outWire r) = y r then (1 : ℝ) else 0) =
        if ∀ r, C.extendAssign x gAssign (C.outWire r) = y r then 1 else 0 := by
      split_ifs with hr
      · exact Finset.prod_eq_one fun r _ ↦ by simp [hr r]
      · push Not at hr
        obtain ⟨r₀, hr₀⟩ := hr
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [hprod]
    by_cases h1 : C.IsCompatible x gAssign <;>
      by_cases h2 : ∀ r, C.extendAssign x gAssign (C.outWire r) = y r <;>
      simp [h1, h2]
  rw [hsum, C.card_compatible_eq_ite x y]
  split_ifs <;> simp

/-- Encode `n`-bit `p` and `m`-bit `q` into primary input assignments of a circuit `C` having
`n + m` binary inputs. -/
def circuitMulInputAssign (C : DetCircuit) {n m : ℕ} (hIn : C.numIn = n + m)
    (hinDim : ∀ i : Fin C.numIn, C.inDim i = 2) (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) :
    (i : Fin C.numIn) → Fin (C.inDim i) :=
  fun i ↦ Fin.cast (hinDim i).symm
    (boolToFin2 (concatBits (natToBits n p.1) (natToBits m q.1) (Fin.cast hIn i)))

/-- Encode a `W`-bit integer `y` into output-wire assignments of a circuit `C` whose output wires
are all binary. -/
def circuitMulOutputAssign (C : DetCircuit) {W : ℕ}
    (houtDim : ∀ r : Fin C.numOut, C.outDim r = 2) (y : Fin (2 ^ W)) :
    (r : Fin C.numOut) → Fin (C.outDim r) :=
  fun r ↦ Fin.cast (houtDim r).symm (boolToFin2 (y.1.testBit r.1))

/-- Decode an output-wire assignment vector of a circuit `C` with `W` binary outputs into a `W`-bit
Boolean vector. -/
def circuitMulOutputBits (C : DetCircuit) {W : ℕ} (hOut : C.numOut = W)
    (houtDim : ∀ r : Fin C.numOut, C.outDim r = 2)
    (z : (r : Fin C.numOut) → Fin (C.outDim r)) : Fin W → Bool :=
  fun r ↦ fin2ToBool (Fin.cast (houtDim ⟨r.1, hOut ▸ r.isLt⟩) (z ⟨r.1, hOut ▸ r.isLt⟩))

private lemma circuit_eval_eq_outputAssign_iff (C : DetCircuit) {n m W : ℕ}
    (hIn : C.numIn = n + m) (hinDim : ∀ i : Fin C.numIn, C.inDim i = 2)
    (hOut : C.numOut = W) (houtDim : ∀ r : Fin C.numOut, C.outDim r = 2)
    (hMul : ∀ (pBits : Fin n → Bool) (qBits : Fin m → Bool),
      bitsToNat (circuitMulOutputBits C hOut houtDim
        (C.eval (fun i ↦ Fin.cast (hinDim i).symm
          (boolToFin2 (concatBits pBits qBits (Fin.cast hIn i)))))) =
      bitsToNat pBits * bitsToNat qBits)
    (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) (y : Fin (2 ^ W)) :
    C.eval (circuitMulInputAssign C hIn hinDim p q) = circuitMulOutputAssign C houtDim y ↔
      y.1 = p.1 * q.1 := by
  have hevalMul : bitsToNat (circuitMulOutputBits C hOut houtDim
      (C.eval (circuitMulInputAssign C hIn hinDim p q))) = p.1 * q.1 := by
    have hm := hMul (natToBits n p.1) (natToBits m q.1)
    rw [bitsToNat_natToBits_of_lt p.isLt, bitsToNat_natToBits_of_lt q.isLt] at hm
    exact hm
  constructor
  · intro heq
    have hbits : circuitMulOutputBits C hOut houtDim
        (C.eval (circuitMulInputAssign C hIn hinDim p q)) = natToBits W y.1 := by
      funext r
      rw [circuitMulOutputBits, heq, circuitMulOutputAssign]
      simp [fin2ToBool_boolToFin2, natToBits_apply]
    have hnat := congrArg bitsToNat hbits
    rw [hevalMul, bitsToNat_natToBits_of_lt y.isLt] at hnat
    exact hnat.symm
  · intro hy
    have hbits : circuitMulOutputBits C hOut houtDim
        (C.eval (circuitMulInputAssign C hIn hinDim p q)) = natToBits W y.1 := by
      apply bitsToNat_injective
      rw [hevalMul, bitsToNat_natToBits_of_lt y.isLt, hy]
    funext r
    have hr := congrFun hbits ⟨r.1, hOut ▸ r.isLt⟩
    simp only [circuitMulOutputBits, natToBits_apply] at hr
    have hfin : Fin.cast (houtDim r) (C.eval (circuitMulInputAssign C hIn hinDim p q) r) =
        boolToFin2 (y.1.testBit r.1) := by
      rw [← hr, boolToFin2_fin2ToBool]
    apply Fin.ext
    simpa [circuitMulOutputAssign] using congrArg Fin.val hfin

/-- General circuit tensorization: for any deterministic Boolean circuit `C` computing the exact
`W`-bit product of `n`-bit `p` and `m`-bit `q`, contracting all internal wires yields `1` if
`y = p * q` and `0` otherwise. -/
theorem circuit_tensorization_eq_mul (C : DetCircuit) {n m W : ℕ}
    (hIn : C.numIn = n + m) (hinDim : ∀ i : Fin C.numIn, C.inDim i = 2)
    (hOut : C.numOut = W) (houtDim : ∀ r : Fin C.numOut, C.outDim r = 2)
    (houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (hinj : Function.Injective C.outWire)
    (hMul : ∀ (pBits : Fin n → Bool) (qBits : Fin m → Bool),
      bitsToNat (circuitMulOutputBits C hOut houtDim
        (C.eval (fun i ↦ Fin.cast (hinDim i).symm
          (boolToFin2 (concatBits pBits qBits (Fin.cast hIn i)))))) =
      bitsToNat pBits * bitsToNat qBits)
    (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) (y : Fin (2 ^ W)) :
    contractedCircuitTensor C houtGate hinj (circuitMulInputAssign C hIn hinDim p q)
        (circuitMulOutputAssign C houtDim y) =
      if y.1 = p.1 * q.1 then 1 else 0 := by
  rw [contractedCircuitTensor_eq_ite]
  congr 1
  exact propext (circuit_eval_eq_outputAssign_iff C hIn hinDim hOut houtDim hMul p q y)

/-- General all-wire circuit tensorization for any deterministic Boolean circuit `C` computing the
exact `W`-bit product `p * q`. -/
theorem circuit_allWires_tensorization_eq_mul (C : DetCircuit) {n m W : ℕ}
    (hIn : C.numIn = n + m) (hinDim : ∀ i : Fin C.numIn, C.inDim i = 2)
    (hOut : C.numOut = W) (houtDim : ∀ r : Fin C.numOut, C.outDim r = 2)
    (hMul : ∀ (pBits : Fin n → Bool) (qBits : Fin m → Bool),
      bitsToNat (circuitMulOutputBits C hOut houtDim
        (C.eval (fun i ↦ Fin.cast (hinDim i).symm
          (boolToFin2 (concatBits pBits qBits (Fin.cast hIn i)))))) =
      bitsToNat pBits * bitsToNat qBits)
    (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) (y : Fin (2 ^ W)) :
    contractedAllWiresTensor C (circuitMulInputAssign C hIn hinDim p q)
        (circuitMulOutputAssign C houtDim y) =
      if y.1 = p.1 * q.1 then 1 else 0 := by
  rw [contractedAllWiresTensor_eq_ite]
  congr 1
  exact propext (circuit_eval_eq_outputAssign_iff C hIn hinDim hOut houtDim hMul p q y)

/-- Primary input assignment encoding `n`-bit `p` and `m`-bit `q` for `mulCircuit n m`. -/
def mulInputAssign (n m : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) :
    (i : Fin (mulCircuit n m).numIn) → Fin ((mulCircuit n m).inDim i) :=
  fun i ↦ boolToFin2 (concatBits (natToBits n p.1) (natToBits m q.1) i)

/-- Output-wire assignment encoding an `(n + m)`-bit value `y` for `mulCircuit n m`. -/
def mulOutputAssign (n m : ℕ) (y : Fin (2 ^ (n + m))) :
    (r : Fin (mulCircuit n m).numOut) → Fin ((mulCircuit n m).outDim r) :=
  fun r ↦ boolToFin2 (y.1.testBit r.1)

/-- Tensor network `T(p, q, y)` obtained by tensorizing `mulCircuit n m` and contracting all
internal wires. -/
noncomputable def mulNetworkTensor (n m : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m))
    (y : Fin (2 ^ (n + m))) : ℝ :=
  contractedCircuitTensor (mulCircuit n m) (mulCircuit_outWire_isGate n m)
    (mulCircuit_outWire_injective n m) (mulInputAssign n m p q) (mulOutputAssign n m y)

/-- Definitional expansion of `mulNetworkTensor`. -/
lemma mulNetworkTensor_def (n m : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m))
    (y : Fin (2 ^ (n + m))) :
    mulNetworkTensor n m p q y =
      contractedCircuitTensor (mulCircuit n m) (mulCircuit_outWire_isGate n m)
        (mulCircuit_outWire_injective n m) (mulInputAssign n m p q)
        (mulOutputAssign n m y) := rfl

/-- Tensorization of the binary multiplication circuit `mulCircuit n m`: contracting all internal
wires yields `1` if `y = p * q` and `0` otherwise. -/
theorem mulNetworkTensor_eq_indicator (n m : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m))
    (y : Fin (2 ^ (n + m))) :
    mulNetworkTensor n m p q y = if y.1 = p.1 * q.1 then 1 else 0 := by
  rw [mulNetworkTensor_def]
  have houtDim : ∀ r : Fin (mulCircuit n m).numOut, (mulCircuit n m).outDim r = 2 :=
    fun _ ↦ rfl
  have hgen := circuit_tensorization_eq_mul (mulCircuit n m) (n := n) (m := m) (W := n + m)
    rfl (fun _ ↦ rfl) rfl houtDim (mulCircuit_outWire_isGate n m)
    (mulCircuit_outWire_injective n m) (fun pBits qBits ↦ by
      change bitsToNat (fun r : Fin (n + m) ↦
          fin2ToBool ((mulCircuit n m).eval
            (fun i ↦ boolToFin2 (concatBits pBits qBits i)) r)) =
        bitsToNat pBits * bitsToNat qBits
      exact mulCircuit_eval_eq_mul n m pBits qBits)
    p q y
  have hin : circuitMulInputAssign (mulCircuit n m) rfl (fun _ ↦ rfl) p q =
      mulInputAssign n m p q := rfl
  have hout : circuitMulOutputAssign (mulCircuit n m) houtDim y = mulOutputAssign n m y := rfl
  simpa [hin, hout] using hgen

/-! ### Output Projection and Reduced Auxiliary Register -/

/-- Output-projected tensor `M_N(p, q)` obtained by contracting `mulNetworkTensor` with
Kronecker-delta projections onto the `(n + m)`-bit zero-padded binary expansion of `N`. -/
noncomputable def targetOutputTensor (n m N : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) : ℝ :=
  ∑ y : Fin (2 ^ (n + m)),
    mulNetworkTensor n m p q y *
      (∏ i : Fin (n + m), if y.1.testBit i = N.testBit i then (1 : ℝ) else 0)

/-- Definitional expansion of `targetOutputTensor`. -/
lemma targetOutputTensor_def (n m N : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) :
    targetOutputTensor n m N p q =
      ∑ y : Fin (2 ^ (n + m)),
        mulNetworkTensor n m p q y *
          (∏ i : Fin (n + m), if y.1.testBit i = N.testBit i then (1 : ℝ) else 0) := rfl

private lemma prod_bitEq_eq_ite_mod {W : ℕ} (y : Fin (2 ^ W)) (N : ℕ) :
    (∏ i : Fin W, if y.1.testBit (i : ℕ) = N.testBit (i : ℕ) then (1 : ℝ) else 0) =
      if y.1 = N % 2 ^ W then 1 else 0 := by
  by_cases hy : y.1 = N % 2 ^ W
  · simp only [hy, ↓reduceIte]
    exact Finset.prod_eq_one fun i _ ↦ by simp [Nat.testBit_mod_two_pow, i.isLt]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : Fin W, y.1.testBit (i : ℕ) ≠ N.testBit (i : ℕ) := by
      by_contra hall
      push Not at hall
      have hnat := congrArg bitsToNat (funext hall : natToBits W y.1 = natToBits W N)
      rw [bitsToNat_natToBits_of_lt y.isLt, bitsToNat_natToBits] at hnat
      exact hy hnat
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma mul_lt_two_pow_add {n m : ℕ} (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) :
    p.1 * q.1 < 2 ^ (n + m) := by
  rcases Nat.eq_zero_or_pos q.1 with hq0 | hqpos
  · rw [hq0, Nat.mul_zero]; exact Nat.two_pow_pos (n + m)
  · calc p.1 * q.1 < 2 ^ n * q.1 := Nat.mul_lt_mul_of_pos_right p.isLt hqpos
      _ < 2 ^ n * 2 ^ m := Nat.mul_lt_mul_of_pos_left q.isLt (Nat.two_pow_pos n)
      _ = 2 ^ (n + m) := (pow_add 2 n m).symm

/-- Output projection over `(n + m)` bits tests exact congruence modulo `2 ^ (n + m)`. -/
theorem targetOutputTensor_eq_indicator_mod (n m N : ℕ) (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) :
    targetOutputTensor n m N p q = if p.1 * q.1 = N % 2 ^ (n + m) then 1 else 0 := by
  rw [targetOutputTensor_def]
  simp_rw [mulNetworkTensor_eq_indicator, prod_bitEq_eq_ite_mod]
  let y₀ : Fin (2 ^ (n + m)) := ⟨p.1 * q.1, mul_lt_two_pow_add p q⟩
  rw [Finset.sum_eq_single y₀]
  · simp [y₀]
  · intro y _ hne; simp [show y.1 ≠ p.1 * q.1 from fun h ↦ hne (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ y₀) hmem

/-- When `N < 2 ^ (n + m)`, padding `N` with leading zeros enforces exact integer equality
`p * q = N`. -/
theorem targetOutputTensor_eq_indicator {n m N : ℕ} (hN : N < 2 ^ (n + m))
    (p : Fin (2 ^ n)) (q : Fin (2 ^ m)) :
    targetOutputTensor n m N p q = if p.1 * q.1 = N then 1 else 0 := by
  rw [targetOutputTensor_eq_indicator_mod, Nat.mod_eq_of_lt hN]

/-- Exposed `p`-register marginal `S_N(p)` obtained by summing `targetOutputTensor` against an
admissibility selector `B(p, q)` over the auxiliary `q`-register. -/
noncomputable def exposedMarginal (N pBits qBits : ℕ)
    (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool) (p : Fin (2 ^ pBits)) : ℝ :=
  ∑ q : Fin (2 ^ qBits), targetOutputTensor pBits qBits N p q * (if B p q then 1 else 0)

/-- Definitional expansion of `exposedMarginal`. -/
lemma exposedMarginal_def (N pBits qBits : ℕ)
    (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool) (p : Fin (2 ^ pBits)) :
    exposedMarginal N pBits qBits B p =
      ∑ q : Fin (2 ^ qBits), targetOutputTensor pBits qBits N p q * (if B p q then 1 else 0) :=
  rfl

/-- Every value of `exposedMarginal` is nonnegative. -/
theorem exposedMarginal_nonneg (N pBits qBits : ℕ)
    (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool) (p : Fin (2 ^ pBits)) :
    0 ≤ exposedMarginal N pBits qBits B p := by
  rw [exposedMarginal_def]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  rw [targetOutputTensor_eq_indicator_mod]
  split_ifs <;> norm_num

/-- When `N < 2 ^ (pBits + qBits)`, `exposedMarginal` counts the admissible `q` with `p * q = N`.
-/
theorem exposedMarginal_eq_sum_ite {N pBits qBits : ℕ} (hN : N < 2 ^ (pBits + qBits))
    (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool) (p : Fin (2 ^ pBits)) :
    exposedMarginal N pBits qBits B p =
      ∑ q : Fin (2 ^ qBits), if p.1 * q.1 = N ∧ B p q = true then (1 : ℝ) else 0 := by
  rw [exposedMarginal_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [targetOutputTensor_eq_indicator hN]
  by_cases hpq : p.1 * q.1 = N <;> by_cases hB : B p q = true <;> simp [hpq, hB]

/-- When `0 < N < 2 ^ (pBits + qBits)`, `exposedMarginal` is `{0, 1}`-valued because at most one
`q` can satisfy `p * q = N`. -/
theorem exposedMarginal_eq_indicator_of_pos {N pBits qBits : ℕ} (hN0 : 0 < N)
    (hN : N < 2 ^ (pBits + qBits)) (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool)
    (p : Fin (2 ^ pBits)) :
    exposedMarginal N pBits qBits B p =
      if ∃ q : Fin (2 ^ qBits), p.1 * q.1 = N ∧ B p q = true then 1 else 0 := by
  rw [exposedMarginal_eq_sum_ite hN]
  by_cases hex : ∃ q : Fin (2 ^ qBits), p.1 * q.1 = N ∧ B p q = true
  · simp only [hex, ↓reduceIte]
    obtain ⟨q₀, hq₀_mul, hq₀_B⟩ := hex
    have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun hp0 ↦ by rw [hp0, zero_mul] at hq₀_mul; omega
    rw [Finset.sum_eq_single q₀]
    · simp [hq₀_mul, hq₀_B]
    · intro q _ hne
      have hnot : ¬ (p.1 * q.1 = N ∧ B p q = true) := fun ⟨hq_mul, _⟩ ↦
        hne (Fin.ext (Nat.eq_of_mul_eq_mul_left hp_pos (hq_mul.trans hq₀_mul.symm)))
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨q, h⟩ hex

/-- Support characterization for `exposedMarginal` when `N < 2 ^ (pBits + qBits)`: `p` lies in the
support iff there exists `q < 2 ^ qBits` with `p * q = N` and `B p q = true`. -/
theorem mem_support_exposedMarginal_iff {N pBits qBits : ℕ} (hN : N < 2 ^ (pBits + qBits))
    (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool) (p : Fin (2 ^ pBits)) :
    0 < exposedMarginal N pBits qBits B p ↔
      ∃ q : Fin (2 ^ qBits), p.1 * q.1 = N ∧ B p q = true := by
  rw [exposedMarginal_eq_sum_ite hN]
  constructor
  · intro hpos
    by_contra hnot
    have hzero : (∑ q : Fin (2 ^ qBits),
        if p.1 * q.1 = N ∧ B p q = true then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨q, h⟩ hnot
    linarith
  · rintro ⟨q₀, hq₀⟩
    have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin (2 ^ qBits))),
        0 ≤ if p.1 * q.1 = N ∧ B p q = true then (1 : ℝ) else 0 := fun q _ ↦ by
      split_ifs <;> norm_num
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ q₀)
    simp only [hq₀, and_self, ↓reduceIte] at hle
    linarith

/-- Basic admissibility selector for composite factorization, enforcing `1 < p < N` and `1 < q`.
-/
def basicCompositeSelector (N pBits qBits : ℕ) (p : Fin (2 ^ pBits)) (q : Fin (2 ^ qBits)) :
    Bool :=
  decide (1 < p.1 ∧ p.1 < N ∧ 1 < q.1)

/-- Definitional expansion of `basicCompositeSelector`. -/
@[simp, grind =]
lemma basicCompositeSelector_apply (N pBits qBits : ℕ) (p : Fin (2 ^ pBits))
    (q : Fin (2 ^ qBits)) :
    basicCompositeSelector N pBits qBits p q = decide (1 < p.1 ∧ p.1 < N ∧ 1 < q.1) := rfl

/-- Odd-instance admissibility selector, combining `basicCompositeSelector` with odd parity
constraints on `p` and `q`. -/
def basicOddSelector (N pBits qBits : ℕ) (p : Fin (2 ^ pBits)) (q : Fin (2 ^ qBits)) : Bool :=
  basicCompositeSelector N pBits qBits p q && decide (p.1 % 2 = 1 ∧ q.1 % 2 = 1)

/-- Definitional expansion of `basicOddSelector`. -/
@[simp, grind =]
lemma basicOddSelector_apply (N pBits qBits : ℕ) (p : Fin (2 ^ pBits)) (q : Fin (2 ^ qBits)) :
    basicOddSelector N pBits qBits p q =
      (basicCompositeSelector N pBits qBits p q && decide (p.1 % 2 = 1 ∧ q.1 % 2 = 1)) := rfl

/-- Ordered admissibility selector enforcing `q ≤ p` (including the square case `q = p`) in
addition to `basicCompositeSelector`. -/
def orderedCompositeSelector (N pBits qBits : ℕ) (p : Fin (2 ^ pBits)) (q : Fin (2 ^ qBits)) :
    Bool :=
  basicCompositeSelector N pBits qBits p q && decide (q.1 ≤ p.1)

/-- Definitional expansion of `orderedCompositeSelector`. -/
@[simp, grind =]
lemma orderedCompositeSelector_apply (N pBits qBits : ℕ) (p : Fin (2 ^ pBits))
    (q : Fin (2 ^ qBits)) :
    orderedCompositeSelector N pBits qBits p q =
      (basicCompositeSelector N pBits qBits p q && decide (q.1 ≤ p.1)) := rfl

private lemma composite_lt_two_pow_reduced_sum {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) : N < 2 ^ (n - 1 + (n + 1) / 2) := by
  have hn3 : 3 ≤ n := three_le_of_composite_lt_two_pow h1 hcomp hN
  exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))

private lemma divisor_lt_two_pow_ceil_half_of_sq_le {d N n : ℕ} (hN : N < 2 ^ n)
    (hsq : d * d ≤ N) : d < 2 ^ ((n + 1) / 2) := by
  have hpow : 2 ^ n ≤ 2 ^ (2 * ((n + 1) / 2)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : d * d < 2 ^ ((n + 1) / 2) * 2 ^ ((n + 1) / 2) := by
    calc d * d ≤ N := hsq
      _ < 2 ^ n := hN
      _ ≤ 2 ^ (2 * ((n + 1) / 2)) := hpow
      _ = 2 ^ ((n + 1) / 2) * 2 ^ ((n + 1) / 2) := by rw [mul_comm, pow_mul, sq]
  by_contra hge
  have hmul : 2 ^ ((n + 1) / 2) * 2 ^ ((n + 1) / 2) ≤ d * d :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma prod_not_prime {N a b : ℕ} (hprod : N = a * b) (ha : 1 < a) (hb : 1 < b) :
    ¬ Nat.Prime N := by
  intro hpr
  have ha_lt : a < N := by
    calc a = a * 1 := (mul_one a).symm
      _ < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
      _ = N := hprod.symm
  rcases hpr.eq_one_or_self_of_dvd a ⟨b, hprod⟩ with h | h
  · omega
  · exact absurd h ha_lt.ne

private lemma exists_ordered_divisor_lt_two_pow_ceil_half {N n : ℕ} (h1 : 1 < N)
    (hcomp : ¬ Nat.Prime N) (hN : N < 2 ^ n) :
    ∃ d, 1 < d ∧ d < N ∧ d ∣ N ∧ d ≤ N / d ∧ d < 2 ^ ((n + 1) / 2) ∧ N / d < 2 ^ (n - 1) := by
  obtain ⟨d, hd1, hdN, hdvd, hdsq⟩ := exists_nontrivial_divisor_le_sqrt h1 hcomp
  have hle_div : d ≤ N / d :=
    Nat.le_of_mul_le_mul_left (hdsq.trans_eq (Nat.mul_div_cancel' hdvd).symm) (by omega)
  have hd_half : d < 2 ^ ((n + 1) / 2) := divisor_lt_two_pow_ceil_half_of_sq_le hN hdsq
  have hq1 : 1 < N / d := by
    have hmul := Nat.mul_div_cancel' hdvd
    by_contra hle1
    have hq_le : N / d ≤ 1 := by omega
    interval_cases hq : N / d <;> omega
  exact ⟨d, hd1, hdN, hdvd, hle_div, hd_half, nontrivial_divisor_lt_two_pow_sub_one hN hq1
    (Nat.div_lt_self (by omega) hd1) (Nat.div_dvd_of_dvd hdvd)⟩

/-- Reduced `q`-register nonemptiness for any composite `n`-bit integer `N < 2 ^ n`: for every
selector `B` admitting oriented nontrivial factorizations `(p, q)` with `q ≤ p` and `p * q = N`,
the exposed marginal on `(n - 1)` bits has nonempty support. -/
theorem reduced_q_register_support_nonempty {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) (B : Fin (2 ^ (n - 1)) → Fin (2 ^ ((n + 1) / 2)) → Bool)
    (hB : ∀ (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))),
      1 < p.1 → p.1 < N → 1 < q.1 → q.1 ≤ p.1 → p.1 * q.1 = N → B p q = true) :
    ∃ p : Fin (2 ^ (n - 1)), 0 < exposedMarginal N (n - 1) ((n + 1) / 2) B p := by
  obtain ⟨d, hd1, _hdN, hdvd, hle_div, hd_half, hq_lt⟩ :=
    exists_ordered_divisor_lt_two_pow_ceil_half h1 hcomp hN
  have hN_red : N < 2 ^ (n - 1 + (n + 1) / 2) := composite_lt_two_pow_reduced_sum h1 hcomp hN
  let p : Fin (2 ^ (n - 1)) := ⟨N / d, hq_lt⟩
  let q : Fin (2 ^ ((n + 1) / 2)) := ⟨d, hd_half⟩
  have hp_gt1 : 1 < p.1 := by
    have hmul := Nat.mul_div_cancel' hdvd
    change 1 < N / d
    by_contra hle
    have hle1 : N / d ≤ 1 := by omega
    interval_cases hdiv : N / d <;> omega
  have hp_ltN : p.1 < N := Nat.div_lt_self (by omega) hd1
  have hmul : p.1 * q.1 = N := by
    change (N / d) * d = N
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hdvd
  exact ⟨p, (mem_support_exposedMarginal_iff hN_red B p).mpr
    ⟨q, hmul, hB p q hp_gt1 hp_ltN hd1 hle_div hmul⟩⟩

/-- Odd-instance reduced `q`-register nonemptiness: for an odd composite `n`-bit integer
`N < 2 ^ n` and any odd-admissible selector `B`, the exposed marginal on `(n - 1)` bits has
nonempty support. -/
theorem reduced_q_register_support_nonempty_odd {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hodd : Odd N) (hN : N < 2 ^ n)
    (B : Fin (2 ^ (n - 1)) → Fin (2 ^ ((n + 1) / 2)) → Bool)
    (hB : ∀ (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))),
      1 < p.1 → p.1 < N → 1 < q.1 → q.1 ≤ p.1 → Odd p.1 → Odd q.1 → p.1 * q.1 = N →
        B p q = true) :
    ∃ p : Fin (2 ^ (n - 1)), 0 < exposedMarginal N (n - 1) ((n + 1) / 2) B p := by
  refine reduced_q_register_support_nonempty h1 hcomp hN B fun p q hp1 hpN hq1 hqp hmul ↦ ?_
  have hprod_odd : Odd (p.1 * q.1) := hmul ▸ hodd
  rw [Nat.odd_mul] at hprod_odd
  exact hB p q hp1 hpN hq1 hqp hprod_odd.1 hprod_odd.2 hmul

/-- Every `p` in the support of `exposedMarginal` is a nontrivial divisor of `N`, provided
`N < 2 ^ (pBits + qBits)` and `B` excludes `p = 1`, `p = N`, `q = 0`, and `q = 1`. -/
theorem isNontrivialDivisor_of_mem_support_exposedMarginal {N pBits qBits : ℕ}
    (hN : N < 2 ^ (pBits + qBits)) (B : Fin (2 ^ pBits) → Fin (2 ^ qBits) → Bool)
    (hB : ∀ (p : Fin (2 ^ pBits)) (q : Fin (2 ^ qBits)),
      B p q = true → p.1 ≠ 1 ∧ p.1 ≠ N ∧ q.1 ≠ 0 ∧ q.1 ≠ 1)
    {p : Fin (2 ^ pBits)} (hp : 0 < exposedMarginal N pBits qBits B p) :
    1 < p.1 ∧ p.1 < N ∧ p.1 ∣ N := by
  obtain ⟨q, hmul, hBq⟩ := (mem_support_exposedMarginal_iff hN B p).mp hp
  obtain ⟨hp1, hpN, hq0, hq1⟩ := hB p q hBq
  have hp0 : p.1 ≠ 0 := fun h0 ↦ hpN (by rw [h0, zero_mul] at hmul; exact h0.trans hmul)
  have hp_gt1 : 1 < p.1 := by omega
  have hq_gt1 : 1 < q.1 := by omega
  have hp_ltN : p.1 < N := by nlinarith
  exact ⟨hp_gt1, hp_ltN, ⟨q.1, hmul.symm⟩⟩

/-- Concrete instantiation of reduced `q`-register nonemptiness for `basicCompositeSelector`. -/
theorem reduced_q_register_support_nonempty_basic {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) :
    ∃ p : Fin (2 ^ (n - 1)),
      0 < exposedMarginal N (n - 1) ((n + 1) / 2) (basicCompositeSelector N _ _) p :=
  reduced_q_register_support_nonempty h1 hcomp hN (basicCompositeSelector N _ _)
    fun p q hp1 hpN hq1 _ _ ↦ by simp [hp1, hpN, hq1]

/-- Concrete instantiation of reduced `q`-register nonemptiness for `orderedCompositeSelector`. -/
theorem reduced_q_register_support_nonempty_ordered {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) :
    ∃ p : Fin (2 ^ (n - 1)),
      0 < exposedMarginal N (n - 1) ((n + 1) / 2) (orderedCompositeSelector N _ _) p :=
  reduced_q_register_support_nonempty h1 hcomp hN (orderedCompositeSelector N _ _)
    fun p q hp1 hpN hq1 hqp _ ↦ by simp [hp1, hpN, hq1, hqp]

/-- Concrete instantiation of reduced `q`-register nonemptiness for `basicOddSelector`. -/
theorem reduced_q_register_support_nonempty_odd_basic {N n : ℕ} (h1 : 1 < N)
    (hcomp : ¬ Nat.Prime N) (hodd : Odd N) (hN : N < 2 ^ n) :
    ∃ p : Fin (2 ^ (n - 1)),
      0 < exposedMarginal N (n - 1) ((n + 1) / 2) (basicOddSelector N _ _) p :=
  reduced_q_register_support_nonempty_odd h1 hcomp hodd hN (basicOddSelector N _ _)
    fun p q hp1 hpN hq1 _ hpOdd hqOdd _ ↦ by
      simp [hp1, hpN, hq1, Nat.odd_iff.mp hpOdd, Nat.odd_iff.mp hqOdd]

/-- For a factorization `N = a * b` with `1 < a ≤ b` and `N < 2 ^ n` (in particular for a
semiprime `N = a * b`), the smaller factor `a` fits in the reduced `q`-register of width
`⌈n / 2⌉ = (n + 1) / 2`, so the complementary factor `b` lies in the support of
`exposedMarginal` on `(n - 1)` bits. -/
theorem semiprime_orientation_mem_support {N n a b : ℕ} (hN : N < 2 ^ n) (hprod : N = a * b)
    (ha : 1 < a) (hab : a ≤ b) :
    ∃ (hb_lt : b < 2 ^ (n - 1)),
      0 < exposedMarginal N (n - 1) ((n + 1) / 2) (basicCompositeSelector N _ _) ⟨b, hb_lt⟩ := by
  have hb_gt1 : 1 < b := lt_of_lt_of_le ha hab
  have hb_ltN : b < N := by nlinarith
  have hb_lt : b < 2 ^ (n - 1) :=
    nontrivial_divisor_lt_two_pow_sub_one hN hb_gt1 hb_ltN ⟨a, by rw [hprod, mul_comm]⟩
  have ha_half : a < 2 ^ ((n + 1) / 2) :=
    divisor_lt_two_pow_ceil_half_of_sq_le hN (by nlinarith)
  have hcomp : ¬ Nat.Prime N := prod_not_prime hprod ha hb_gt1
  have hN_red : N < 2 ^ (n - 1 + (n + 1) / 2) :=
    composite_lt_two_pow_reduced_sum (by nlinarith) hcomp hN
  refine ⟨hb_lt, (mem_support_exposedMarginal_iff hN_red _ _).mpr
    ⟨⟨a, ha_half⟩, by rw [mul_comm, hprod], ?_⟩⟩
  simp [hb_gt1, hb_ltN, ha]

/-- When the larger factor `b` in `N = a * b` (`1 < a ≤ b`) also fits in the reduced `q`-register
`b < 2 ^ ((n + 1) / 2)`, the reverse orientation `p = a, q = b` also survives in the support. -/
theorem semiprime_reverse_orientation_mem_support {N n a b : ℕ} (hN : N < 2 ^ n)
    (hprod : N = a * b) (ha : 1 < a) (hab : a ≤ b) (hb_half : b < 2 ^ ((n + 1) / 2)) :
    ∃ (ha_lt : a < 2 ^ (n - 1)),
      0 < exposedMarginal N (n - 1) ((n + 1) / 2) (basicCompositeSelector N _ _) ⟨a, ha_lt⟩ := by
  have hb_gt1 : 1 < b := lt_of_lt_of_le ha hab
  have ha_ltN : a < N := by nlinarith
  have ha_lt : a < 2 ^ (n - 1) := nontrivial_divisor_lt_two_pow_sub_one hN ha ha_ltN ⟨b, hprod⟩
  have hcomp : ¬ Nat.Prime N := prod_not_prime hprod ha hb_gt1
  have hN_red : N < 2 ^ (n - 1 + (n + 1) / 2) :=
    composite_lt_two_pow_reduced_sum (by nlinarith) hcomp hN
  refine ⟨ha_lt, (mem_support_exposedMarginal_iff hN_red _ _).mpr ⟨⟨b, hb_half⟩, hprod.symm, ?_⟩⟩
  simp [ha, ha_ltN, hb_gt1]

/-! ### Iterative Half Partial Trace and End-to-End Factorization -/

/-- Strict Heaviside step function `H_+(t)`, returning `1` for `0 < t` and `0` otherwise. -/
noncomputable def heavisidePos (t : ℝ) : Fin 2 := by
  classical
  exact if 0 < t then 1 else 0

/-- Definitional expansion of `heavisidePos`. -/
lemma heavisidePos_def (t : ℝ) :
    heavisidePos t = by classical exact if 0 < t then (1 : Fin 2) else 0 := rfl

/-- On strictly positive inputs, `heavisidePos t = 1`. -/
@[simp]
theorem heavisidePos_pos {t : ℝ} (ht : 0 < t) : heavisidePos t = 1 := by
  rw [heavisidePos_def]
  simp [ht]

/-- On nonpositive inputs, `heavisidePos t = 0`. -/
@[simp]
theorem heavisidePos_nonpos {t : ℝ} (ht : t ≤ 0) : heavisidePos t = 0 := by
  rw [heavisidePos_def]
  simp [not_lt.mpr ht]

/-- On strictly negative inputs, `heavisidePos t = 0`. -/
theorem heavisidePos_neg {t : ℝ} (ht : t < 0) : heavisidePos t = 0 :=
  heavisidePos_nonpos ht.le

/-- Two-component bit marginal `V_b^{(k)} = ∑ p, δ_{b, p_k} S(p)` over `w`-bit strings. -/
noncomputable def bitMarginal {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) (b : Bool) : ℝ :=
  ∑ p : Fin (2 ^ w), (if p.1.testBit k = b then 1 else 0) * S p

/-- Definitional expansion of `bitMarginal`. -/
lemma bitMarginal_def {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) (b : Bool) :
    bitMarginal S k b = ∑ p : Fin (2 ^ w), (if p.1.testBit k = b then 1 else 0) * S p := rfl

/-- Sign-difference scalar `Ω_k = V_1^{(k)} - V_0^{(k)}` for bit `k`. -/
noncomputable def singletonSignDiff {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) : ℝ :=
  bitMarginal S k true - bitMarginal S k false

/-- Definitional expansion of `singletonSignDiff`. -/
lemma singletonSignDiff_def {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) :
    singletonSignDiff S k = bitMarginal S k true - bitMarginal S k false := rfl

/-- Under normalized singleton support `S(p) = δ_{p, pStar}`, the bit marginal satisfies
`V_b^{(k)} = δ_{b, pStar_k}`. -/
theorem singleton_bitMarginal_eq {w : ℕ} (S : Fin (2 ^ w) → ℝ) (pStar : Fin (2 ^ w))
    (hS : ∀ p : Fin (2 ^ w), S p = if p = pStar then 1 else 0) (k : Fin w) (b : Bool) :
    bitMarginal S k b = if pStar.1.testBit k = b then 1 else 0 := by
  rw [bitMarginal_def, Finset.sum_eq_single pStar]
  · simp [hS pStar]
  · intro p _ hne; simp [hS p, hne]
  · intro hmem; exact absurd (Finset.mem_univ pStar) hmem

/-- Under normalized singleton support `S(p) = δ_{p, pStar}`, the sign difference `Ω_k` lies in
`{-1, 1}`. -/
theorem singleton_signDiff_mem {w : ℕ} (S : Fin (2 ^ w) → ℝ) (pStar : Fin (2 ^ w))
    (hS : ∀ p : Fin (2 ^ w), S p = if p = pStar then 1 else 0) (k : Fin w) :
    singletonSignDiff S k = -1 ∨ singletonSignDiff S k = 1 := by
  rw [singletonSignDiff_def, singleton_bitMarginal_eq S pStar hS k true,
    singleton_bitMarginal_eq S pStar hS k false]
  cases pStar.1.testBit k <;> norm_num

/-- Under normalized singleton support `S(p) = δ_{p, pStar}`, the sign difference `Ω_k` is never
zero. -/
theorem singleton_signDiff_ne_zero {w : ℕ} (S : Fin (2 ^ w) → ℝ) (pStar : Fin (2 ^ w))
    (hS : ∀ p : Fin (2 ^ w), S p = if p = pStar then 1 else 0) (k : Fin w) :
    singletonSignDiff S k ≠ 0 := by
  rcases singleton_signDiff_mem S pStar hS k with h | h <;> rw [h] <;> norm_num

/-- Under normalized singleton support `S(p) = δ_{p, pStar}`, `heavisidePos (singletonSignDiff S k)`
recovers the exact `k`-th bit of `pStar`. -/
theorem singleton_recovery {w : ℕ} (S : Fin (2 ^ w) → ℝ) (pStar : Fin (2 ^ w))
    (hS : ∀ p : Fin (2 ^ w), S p = if p = pStar then 1 else 0) (k : Fin w) :
    heavisidePos (singletonSignDiff S k) = boolToFin2 (pStar.1.testBit k) := by
  rw [singletonSignDiff_def, singleton_bitMarginal_eq S pStar hS k true,
    singleton_bitMarginal_eq S pStar hS k false]
  cases pStar.1.testBit k <;> simp

/-- Project `S` onto the subspace where bit `k` equals `b`. -/
def projectBit {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) (b : Bool) (p : Fin (2 ^ w)) : ℝ :=
  if p.1.testBit k = b then S p else 0

/-- Definitional expansion of `projectBit`. -/
lemma projectBit_def {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) (b : Bool) (p : Fin (2 ^ w)) :
    projectBit S k b p = if p.1.testBit k = b then S p else 0 := rfl

private lemma bitMarginal_eq_sum_projectBit {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) (b : Bool) :
    bitMarginal S k b = ∑ p : Fin (2 ^ w), projectBit S k b p := by
  rw [bitMarginal_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [projectBit_def]; split_ifs <;> simp

/-- Summing the two bit marginals for bit `k` recovers the total mass `∑ p, S p`. -/
theorem bitMarginal_true_add_false {w : ℕ} (S : Fin (2 ^ w) → ℝ) (k : Fin w) :
    bitMarginal S k true + bitMarginal S k false = ∑ p : Fin (2 ^ w), S p := by
  rw [bitMarginal_eq_sum_projectBit, bitMarginal_eq_sum_projectBit, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [projectBit_def, projectBit_def]; cases p.1.testBit k <;> simp

/-- If `S` is nonnegative with nonempty support, then for every bit `k` at least one branch
`b ∈ {true, false}` has strictly positive marginal `bitMarginal S k b`. -/
theorem exists_bitMarginal_pos_of_nonempty {w : ℕ} {S : Fin (2 ^ w) → ℝ}
    (hnn : ∀ p, 0 ≤ S p) (hsup : ∃ p, 0 < S p) (k : Fin w) :
    0 < bitMarginal S k true ∨ 0 < bitMarginal S k false := by
  obtain ⟨p₀, hp₀⟩ := hsup
  have hsum : 0 < ∑ p : Fin (2 ^ w), S p :=
    Finset.sum_pos' (fun p _ ↦ hnn p) ⟨p₀, Finset.mem_univ p₀, hp₀⟩
  rw [← bitMarginal_true_add_false S k] at hsum
  by_contra hnot; push Not at hnot; linarith

/-- Bit projection preserves nonnegativity. -/
theorem projectBit_nonneg {w : ℕ} {S : Fin (2 ^ w) → ℝ} (hnn : ∀ p, 0 ≤ S p)
    (k : Fin w) (b : Bool) (p : Fin (2 ^ w)) : 0 ≤ projectBit S k b p := by
  rw [projectBit_def]; split_ifs <;> [exact hnn p; exact le_rfl]

/-- Selecting a branch `b` with `0 < bitMarginal S k b` guarantees nonempty support after
projection. -/
theorem projectBit_support_nonempty_of_bitMarginal_pos {w : ℕ} {S : Fin (2 ^ w) → ℝ}
    {k : Fin w} {b : Bool} (hpos : 0 < bitMarginal S k b) :
    ∃ p : Fin (2 ^ w), 0 < projectBit S k b p := by
  rw [bitMarginal_eq_sum_projectBit] at hpos
  by_contra hnot; push Not at hnot
  have hle : ∑ p : Fin (2 ^ w), projectBit S k b p ≤ 0 := Finset.sum_nonpos fun p _ ↦ hnot p
  linarith

/-- State-and-bit pair computed during `r` steps of adaptive Half Partial Trace starting from
`S₀`. -/
noncomputable def adaptiveStateBits {w : ℕ} (S₀ : Fin (2 ^ w) → ℝ) :
    ℕ → (Fin (2 ^ w) → ℝ) × (Fin w → Bool)
  | 0 => (S₀, fun _ ↦ false)
  | r + 1 =>
    let prev := adaptiveStateBits S₀ r
    if hr : r < w then
      let k : Fin w := ⟨r, hr⟩
      let b : Bool := by
        classical
        exact decide (0 < bitMarginal prev.1 k true)
      (projectBit prev.1 k b, fun j ↦ if j.1 = r then b else prev.2 j)
    else
      prev

/-- Projected tensor state after `r` steps of adaptive Half Partial Trace. -/
noncomputable def adaptiveState {w : ℕ} (S₀ : Fin (2 ^ w) → ℝ) (r : ℕ) : Fin (2 ^ w) → ℝ :=
  (adaptiveStateBits S₀ r).1

/-- Bit assignments chosen during the first `r` steps of adaptive Half Partial Trace. -/
noncomputable def adaptiveBits {w : ℕ} (S₀ : Fin (2 ^ w) → ℝ) (r : ℕ) : Fin w → Bool :=
  (adaptiveStateBits S₀ r).2

/-- Candidate `w`-bit integer reconstructed by running `w` adaptive Half Partial Trace steps on
`S₀`. -/
noncomputable def adaptiveHPT {w : ℕ} (S₀ : Fin (2 ^ w) → ℝ) : Fin (2 ^ w) :=
  ⟨bitsToNat (adaptiveBits S₀ w), bitsToNat_lt _⟩

private lemma adaptiveState_succ_of_lt {w : ℕ} (S₀ : Fin (2 ^ w) → ℝ) {r : ℕ} (hr : r < w) :
    ∃ b : Bool, (b = true ↔ 0 < bitMarginal (adaptiveState S₀ r) ⟨r, hr⟩ true) ∧
      adaptiveState S₀ (r + 1) = projectBit (adaptiveState S₀ r) ⟨r, hr⟩ b ∧
      adaptiveBits S₀ (r + 1) = fun j ↦ if j.1 = r then b else adaptiveBits S₀ r j := by
  simp only [adaptiveState, adaptiveBits, adaptiveStateBits, hr, ↓reduceDIte]
  exact ⟨_, decide_eq_true_iff, rfl, rfl⟩

private lemma adaptiveState_invariant {w : ℕ} {S₀ : Fin (2 ^ w) → ℝ} (hnn : ∀ p, 0 ≤ S₀ p)
    (hsup : ∃ p, 0 < S₀ p) :
    ∀ r : ℕ, r ≤ w →
      (∀ p, 0 ≤ adaptiveState S₀ r p) ∧
      (∃ p, 0 < adaptiveState S₀ r p) ∧
      (∀ p : Fin (2 ^ w), adaptiveState S₀ r p =
        if ∀ j : Fin w, j.1 < r → p.1.testBit j.1 = adaptiveBits S₀ r j then S₀ p else 0) := by
  intro r
  induction r with
  | zero => intro _; exact ⟨hnn, hsup, fun p ↦ by simp [adaptiveState, adaptiveStateBits]⟩
  | succ r ih =>
    intro hr_le
    have hr : r < w := hr_le
    obtain ⟨ih_nn, ih_sup, ih_eq⟩ := ih (Nat.le_of_lt hr)
    obtain ⟨b, hb, hstate, hbits⟩ := adaptiveState_succ_of_lt S₀ hr
    have hnn' : ∀ p, 0 ≤ adaptiveState S₀ (r + 1) p := fun p ↦
      hstate ▸ projectBit_nonneg ih_nn ⟨r, hr⟩ b p
    have hpos_marg : 0 < bitMarginal (adaptiveState S₀ r) ⟨r, hr⟩ b := by
      by_cases ht : 0 < bitMarginal (adaptiveState S₀ r) ⟨r, hr⟩ true
      · exact (hb.mpr ht) ▸ ht
      · have hbf : b = false := by
          cases hb_val : b <;> [rfl; exact absurd (hb.mp hb_val) ht]
        rcases exists_bitMarginal_pos_of_nonempty ih_nn ih_sup ⟨r, hr⟩ with ht' | hf
        · exact absurd ht' ht
        · exact hbf ▸ hf
    have hsup' : ∃ p, 0 < adaptiveState S₀ (r + 1) p :=
      hstate ▸ projectBit_support_nonempty_of_bitMarginal_pos hpos_marg
    have heq' : ∀ p : Fin (2 ^ w), adaptiveState S₀ (r + 1) p =
        if ∀ j : Fin w, j.1 < r + 1 → p.1.testBit j.1 = adaptiveBits S₀ (r + 1) j then S₀ p
        else 0 := by
      intro p
      rw [hstate, projectBit_def, ih_eq p, hbits]
      have hiff : (∀ j : Fin w, j.1 < r + 1 →
          p.1.testBit j.1 = if j.1 = r then b else adaptiveBits S₀ r j) ↔
          (p.1.testBit r = b ∧ ∀ j : Fin w, j.1 < r → p.1.testBit j.1 = adaptiveBits S₀ r j) := by
        refine ⟨fun h ↦ ⟨by simpa using h ⟨r, hr⟩ (Nat.lt_succ_self r), fun j hj ↦ ?_⟩, ?_⟩
        · simpa [Nat.ne_of_lt hj] using h j (Nat.lt_succ_of_lt hj)
        · rintro ⟨hbit, hprev⟩ j hj
          by_cases hjr : j.1 = r
          · simpa [hjr] using hbit
          · simpa [hjr] using hprev j (by omega)
      have hite : (if p.1.testBit r = b then
          if ∀ j : Fin w, j.1 < r → p.1.testBit j.1 = adaptiveBits S₀ r j then S₀ p else 0
          else 0) =
          if p.1.testBit r = b ∧
              ∀ j : Fin w, j.1 < r → p.1.testBit j.1 = adaptiveBits S₀ r j then S₀ p
          else 0 := by split_ifs <;> simp_all
      rw [hite]
      congr 1
      exact propext hiff.symm
    exact ⟨hnn', hsup', heq'⟩

/-- Soundness of adaptive Half Partial Trace: for any nonnegative tensor `S₀` with nonempty
support, the candidate `adaptiveHPT S₀` belongs to the support of `S₀`. -/
theorem adaptiveHPT_mem_support {w : ℕ} {S₀ : Fin (2 ^ w) → ℝ} (hnn : ∀ p, 0 ≤ S₀ p)
    (hsup : ∃ p, 0 < S₀ p) : 0 < S₀ (adaptiveHPT S₀) := by
  obtain ⟨_, ⟨p, hp_pos⟩, heq⟩ := adaptiveState_invariant hnn hsup w le_rfl
  have hp_eq := heq p
  have hcond : ∀ j : Fin w, j.1 < w → p.1.testBit j.1 = adaptiveBits S₀ w j := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hp_eq
    linarith
  have hp_star : p = adaptiveHPT S₀ := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < w
    · have hk1 := hcond ⟨k, hk⟩ hk
      have hk2 : (adaptiveHPT S₀).1.testBit k = adaptiveBits S₀ w ⟨k, hk⟩ := by
        change (bitsToNat (adaptiveBits S₀ w)).testBit k = _
        rw [testBit_bitsToNat]
        simp [hk]
      exact hk1.trans hk2.symm
    · have hp1 : p.1.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hp2 : (adaptiveHPT S₀).1.testBit k = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (adaptiveHPT S₀).isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      exact hp1.trans hp2.symm
  rw [hp_eq] at hp_pos
  split_ifs at hp_pos
  rwa [← hp_star]

private lemma div_gt_one_of_lt {p N : ℕ} (hp1 : 1 < p) (hpN : p < N) (hdvd : p ∣ N) :
    1 < N / p ∧ N / p < N ∧ p * (N / p) = N := by
  have hmul : p * (N / p) = N := Nat.mul_div_cancel' hdvd
  have hq1 : 1 < N / p := by
    by_contra hle
    have hle1 : N / p ≤ 1 := by omega
    interval_cases hq : N / p <;> omega
  exact ⟨hq1, Nat.div_lt_self (by omega) hp1, hmul⟩

/-- End-to-end nontrivial divisor recovery for any composite `n`-bit integer `1 < N < 2 ^ n` via
adaptive Half Partial Trace on the reduced `(n - 1, ⌈n / 2⌉)` tensor network. -/
theorem adaptiveHPT_nontrivial_divisor {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) :
    let S₀ := exposedMarginal N (n - 1) ((n + 1) / 2) (basicCompositeSelector N _ _)
    let pStar := adaptiveHPT S₀
    1 < pStar.1 ∧ pStar.1 < N ∧ pStar.1 ∣ N ∧
      1 < N / pStar.1 ∧ N / pStar.1 < N ∧ pStar.1 * (N / pStar.1) = N := by
  intro S₀ pStar
  have hmem : 0 < S₀ pStar :=
    adaptiveHPT_mem_support (exposedMarginal_nonneg N _ _ _)
      (reduced_q_register_support_nonempty_basic h1 hcomp hN)
  have hN_red : N < 2 ^ (n - 1 + (n + 1) / 2) := composite_lt_two_pow_reduced_sum h1 hcomp hN
  obtain ⟨hp1, hpN, hdvd⟩ := isNontrivialDivisor_of_mem_support_exposedMarginal hN_red
    (basicCompositeSelector N _ _) (fun p q hB ↦ by
      simp only [basicCompositeSelector_apply, decide_eq_true_eq] at hB
      exact ⟨by omega, by omega, by omega, by omega⟩) hmem
  obtain ⟨hq1, hqN, hmul⟩ := div_gt_one_of_lt hp1 hpN hdvd
  exact ⟨hp1, hpN, hdvd, hq1, hqN, hmul⟩

/-- End-to-end nontrivial divisor recovery for odd composite `n`-bit integers via
`basicOddSelector`. -/
theorem adaptiveHPT_odd_nontrivial_divisor {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hodd : Odd N) (hN : N < 2 ^ n) :
    let S₀ := exposedMarginal N (n - 1) ((n + 1) / 2) (basicOddSelector N _ _)
    let pStar := adaptiveHPT S₀
    1 < pStar.1 ∧ pStar.1 < N ∧ pStar.1 ∣ N ∧ Odd pStar.1 ∧ Odd (N / pStar.1) ∧
      1 < N / pStar.1 ∧ N / pStar.1 < N ∧ pStar.1 * (N / pStar.1) = N := by
  intro S₀ pStar
  have hmem : 0 < S₀ pStar :=
    adaptiveHPT_mem_support (exposedMarginal_nonneg N _ _ _)
      (reduced_q_register_support_nonempty_odd_basic h1 hcomp hodd hN)
  have hN_red : N < 2 ^ (n - 1 + (n + 1) / 2) := composite_lt_two_pow_reduced_sum h1 hcomp hN
  obtain ⟨hp1, hpN, hdvd⟩ := isNontrivialDivisor_of_mem_support_exposedMarginal hN_red
    (basicOddSelector N _ _) (fun p q hB ↦ by
      simp only [basicOddSelector_apply, basicCompositeSelector_apply, Bool.and_eq_true,
        decide_eq_true_eq] at hB
      exact ⟨by omega, by omega, by omega, by omega⟩) hmem
  obtain ⟨hq1, hqN, hmul⟩ := div_gt_one_of_lt hp1 hpN hdvd
  have hprod_odd : Odd (pStar.1 * (N / pStar.1)) := hmul.symm ▸ hodd
  rw [Nat.odd_mul] at hprod_odd
  exact ⟨hp1, hpN, hdvd, hprod_odd.1, hprod_odd.2, hq1, hqN, hmul⟩

private lemma dvd_prime_mul_eq {p a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hp_lt : p < a * b) (hdvd : p ∣ a * b) (hmin : p.minFac ∣ a) (hp_ne1 : p ≠ 1) :
    p = a := by
  have h_eq : p.minFac = a :=
    (ha.eq_one_or_self_of_dvd _ hmin).resolve_left (Nat.minFac_prime hp_ne1).ne_one
  obtain ⟨k, hk⟩ := h_eq ▸ Nat.minFac_dvd p
  have hk_dvd : k ∣ b := (Nat.mul_dvd_mul_iff_left ha.pos).mp (hk ▸ hdvd)
  rcases hb.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
  · exact hk.trans (mul_one a)
  · exact absurd hk hp_lt.ne

/-- Under a semiprime promise `N = a * b` with primes `a` and `b`, adaptive Half Partial Trace
recovers one of `{a, b}` together with its complementary prime factor `N / pStar = b` or `a`. -/
theorem adaptiveHPT_semiprime_factors {N n a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hprod : N = a * b) (hN : N < 2 ^ n) :
    let S₀ := exposedMarginal N (n - 1) ((n + 1) / 2) (basicCompositeSelector N _ _)
    let pStar := adaptiveHPT S₀
    ((pStar.1 = a ∧ N / pStar.1 = b) ∨ (pStar.1 = b ∧ N / pStar.1 = a)) ∧
      Nat.Prime pStar.1 ∧ Nat.Prime (N / pStar.1) ∧ pStar.1 * (N / pStar.1) = N := by
  intro S₀ pStar
  have h1 : 1 < N := by nlinarith [ha.one_lt, hb.one_lt]
  have hcomp : ¬ Nat.Prime N := prod_not_prime hprod ha.one_lt hb.one_lt
  obtain ⟨hp1, hpN, hdvd, _, _, hmul⟩ := adaptiveHPT_nontrivial_divisor h1 hcomp hN
  have hp_dvd : pStar.1 ∣ a * b := hprod ▸ hdvd
  have hmin_prime : Nat.Prime pStar.1.minFac := Nat.minFac_prime hp1.ne'
  rcases hmin_prime.dvd_mul.mp ((Nat.minFac_dvd pStar.1).trans hp_dvd) with hpa | hpb
  · have hp_eq : pStar.1 = a := dvd_prime_mul_eq ha hb (hprod ▸ hpN) hp_dvd hpa hp1.ne'
    have hq_eq : N / pStar.1 = b := by rw [hp_eq, hprod, Nat.mul_div_right b ha.pos]
    exact ⟨Or.inl ⟨hp_eq, hq_eq⟩, hp_eq ▸ ha, hq_eq ▸ hb, hmul⟩
  · have hp_eq : pStar.1 = b := dvd_prime_mul_eq hb ha (mul_comm a b ▸ hprod ▸ hpN)
      (mul_comm a b ▸ hp_dvd) hpb hp1.ne'
    have hq_eq : N / pStar.1 = a := by
      rw [hp_eq, hprod, Nat.mul_comm a b, Nat.mul_div_right a hb.pos]
    exact ⟨Or.inr ⟨hp_eq, hq_eq⟩, hp_eq ▸ hb, hq_eq ▸ ha, hmul⟩

private lemma lt_two_pow_log2_add_one (N : ℕ) : N < 2 ^ (N.log2 + 1) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rw [Nat.log2_def]
    split_ifs with hge
    · have ih' := ih (N / 2) (Nat.div_lt_self (by omega) (by omega))
      rw [pow_succ']
      omega
    · rw [zero_add, pow_one]
      omega

/-- Recursive prime factorization of `N` using `adaptiveHPT` on the reduced `(n - 1, ⌈n / 2⌉)`
tensor network to split composite integers into nontrivial factors, returning `[N]` when `N` is
prime and `[]` when `N ≤ 1`. -/
noncomputable def factorizeList (N : ℕ) : List ℕ := by
  classical
  exact if h1 : 1 < N then
    if hpr : Nat.Prime N then
      [N]
    else
      let n := N.log2 + 1
      let S₀ := exposedMarginal N (n - 1) ((n + 1) / 2) (basicCompositeSelector N _ _)
      let pStar := (adaptiveHPT S₀).1
      factorizeList pStar ++ factorizeList (N / pStar)
  else
    []
termination_by N
decreasing_by
  · exact (adaptiveHPT_nontrivial_divisor h1 hpr (lt_two_pow_log2_add_one N)).2.1
  · exact (adaptiveHPT_nontrivial_divisor h1 hpr (lt_two_pow_log2_add_one N)).2.2.2.2.1

/-- For every positive integer `N`, the product of `factorizeList N` equals `N`. -/
theorem prod_factorizeList (N : ℕ) (hN : 0 < N) : (factorizeList N).prod = N := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rw [factorizeList]
    split_ifs with h1 hpr
    · simp
    · rcases adaptiveHPT_nontrivial_divisor h1 hpr (lt_two_pow_log2_add_one N) with
        ⟨hp1, hpN, _hdvd, hq1, hqN, hmul⟩
      rw [List.prod_append, ih _ hpN (Nat.zero_lt_of_lt hp1), ih _ hqN (Nat.zero_lt_of_lt hq1),
        hmul]
    · have hN1 : N = 1 := by omega
      simp [hN1]

/-- Every element in `factorizeList N` is prime. -/
theorem forall_prime_factorizeList (N : ℕ) : ∀ q ∈ factorizeList N, Nat.Prime q := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro q hq
    rw [factorizeList] at hq
    split_ifs at hq with h1 hpr
    · simp only [List.mem_singleton] at hq
      rwa [hq]
    · rcases adaptiveHPT_nontrivial_divisor h1 hpr (lt_two_pow_log2_add_one N) with
        ⟨_hp1, hpN, _hdvd, _hq1, hqN, _hmul⟩
      rw [List.mem_append] at hq
      rcases hq with hq1 | hq2
      · exact ih _ hpN q hq1
      · exact ih _ hqN q hq2
    · simp at hq

/-! ### Concrete Factorization Witnesses (`N = 15` and `N = 33`) -/

/-- Concrete multi-support witness for `N = 15` (`n = 4`) with `3`-bit `p` and `q` registers:
both `3` and `5` lie in the support of `exposedMarginal`, and `adaptiveHPT` recovers one of
`{3, 5}`. -/
theorem witness_15_multisupport :
    let S₁₅ := exposedMarginal 15 3 3 (basicCompositeSelector 15 3 3)
    0 < S₁₅ ⟨3, by omega⟩ ∧ 0 < S₁₅ ⟨5, by omega⟩ ∧
      ((adaptiveHPT S₁₅).1 = 3 ∨ (adaptiveHPT S₁₅).1 = 5) ∧
      (adaptiveHPT S₁₅).1 ∣ 15 := by
  intro S₁₅
  have h15 : 15 < 2 ^ (3 + 3) := by norm_num
  have h3 : 0 < S₁₅ ⟨3, by omega⟩ :=
    (mem_support_exposedMarginal_iff h15 _ _).mpr ⟨⟨5, by omega⟩, by norm_num, by decide⟩
  have h5 : 0 < S₁₅ ⟨5, by omega⟩ :=
    (mem_support_exposedMarginal_iff h15 _ _).mpr ⟨⟨3, by omega⟩, by norm_num, by decide⟩
  have hmem : 0 < S₁₅ (adaptiveHPT S₁₅) :=
    adaptiveHPT_mem_support (exposedMarginal_nonneg _ _ _ _) ⟨⟨3, by omega⟩, h3⟩
  obtain ⟨q, hmul, hB⟩ := (mem_support_exposedMarginal_iff h15 _ _).mp hmem
  simp only [basicCompositeSelector_apply, decide_eq_true_eq] at hB
  have hq_lt : q.1 < 8 := q.isLt
  have hq_gt : 1 < q.1 := hB.2.2
  exact ⟨h3, h5, by interval_cases hq : q.1 <;> omega, ⟨q.1, hmul.symm⟩⟩

/-- Concrete reduced-register witness for `N = 15, n = 4` (`n - 1 = 3`, `⌈n / 2⌉ = 2`):
`adaptiveHPT` recovers the nontrivial factor `5` with cofactor `15 / 5 = 3`. -/
theorem witness_15_reduced_adaptiveHPT :
    let S₁₅ := exposedMarginal 15 3 2 (basicCompositeSelector 15 3 2)
    (adaptiveHPT S₁₅).1 = 5 ∧ 15 / (adaptiveHPT S₁₅).1 = 3 := by
  intro S₁₅
  have h15 : 15 < 2 ^ (3 + 2) := by norm_num
  have h5 : 0 < S₁₅ ⟨5, by omega⟩ :=
    (mem_support_exposedMarginal_iff h15 _ _).mpr ⟨⟨3, by omega⟩, by norm_num, by decide⟩
  have hmem : 0 < S₁₅ (adaptiveHPT S₁₅) :=
    adaptiveHPT_mem_support (exposedMarginal_nonneg _ _ _ _) ⟨⟨5, by omega⟩, h5⟩
  obtain ⟨q, hmul, hB⟩ := (mem_support_exposedMarginal_iff h15 _ _).mp hmem
  simp only [basicCompositeSelector_apply, decide_eq_true_eq] at hB
  have hq_lt : q.1 < 4 := q.isLt
  have hq_gt : 1 < q.1 := hB.2.2
  have hp5 : (adaptiveHPT S₁₅).1 = 5 := by interval_cases hq : q.1 <;> omega
  exact ⟨hp5, by rw [hp5]⟩

/-- Concrete singleton-support witness for `N = 33, n = 6` (`n - 1 = 5`, `⌈n / 2⌉ = 3`):
`exposedMarginal` has singleton support `{11}`, and both `singleton_recovery` and `adaptiveHPT`
recover `11` with cofactor `33 / 11 = 3`. -/
theorem witness_33_singleton :
    let S₃₃ := exposedMarginal 33 5 3 (basicCompositeSelector 33 5 3)
    (∀ p : Fin (2 ^ 5), S₃₃ p = if p = ⟨11, by omega⟩ then 1 else 0) ∧
      (∀ k : Fin 5, heavisidePos (singletonSignDiff S₃₃ k) = boolToFin2 ((11 : ℕ).testBit k)) ∧
      (adaptiveHPT S₃₃).1 = 11 ∧ 33 / (adaptiveHPT S₃₃).1 = 3 := by
  intro S₃₃
  have h33 : 33 < 2 ^ (5 + 3) := by norm_num
  have hS : ∀ p : Fin (2 ^ 5), S₃₃ p = if p = ⟨11, by omega⟩ then 1 else 0 := by
    intro p
    dsimp only [S₃₃]
    rw [exposedMarginal_eq_indicator_of_pos (by omega) h33]
    congr 1
    refine propext ⟨?_, fun hp ↦ by subst hp; exact ⟨⟨3, by omega⟩, by norm_num, by decide⟩⟩
    rintro ⟨q, hmul, hB⟩
    simp only [basicCompositeSelector_apply, decide_eq_true_eq] at hB
    have hq_lt : q.1 < 8 := q.isLt
    have hq_gt : 1 < q.1 := hB.2.2
    exact Fin.ext (by change p.1 = 11; interval_cases hq : q.1 <;> omega)
  have hrec := fun k : Fin 5 ↦ singleton_recovery S₃₃ ⟨11, by omega⟩ hS k
  have hmem : 0 < S₃₃ (adaptiveHPT S₃₃) :=
    adaptiveHPT_mem_support (exposedMarginal_nonneg _ _ _ _) ⟨⟨11, by omega⟩, by rw [hS]; simp⟩
  rw [hS] at hmem
  have hadapt : adaptiveHPT S₃₃ = ⟨11, by omega⟩ := by
    split_ifs at hmem with h <;> [exact h; linarith]
  exact ⟨hS, hrec, by rw [hadapt], by rw [hadapt]; norm_num⟩

end Papers.arxiv_2508_00907
