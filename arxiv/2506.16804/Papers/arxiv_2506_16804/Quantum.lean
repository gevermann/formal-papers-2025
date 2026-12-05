module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Quantum
   versus Classical Separation in Simultaneous Number-on-Forehead Communication",
   arXiv:2506.16804, https://arxiv.org/abs/2506.16804. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.POVM
public import Papers.arxiv_2506_16804.Defs
public import Papers.arxiv_2506_16804.LowerBound
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Simultaneous Quantum Protocol, Exponential Separation, Open Conjectures, and Witnesses

This module formalizes:

* **Zero-error `O(log n)`-qubit simultaneous quantum NOF protocol** (`Introduction.tex` §1.1,
  `appendix.tex` lines 5–28, after Bar-Yossef, Jayram, and Kerenidis 2004): Alice sends the
  uniform phase state `|ψ_z⟩ = (1 / √n) ∑_i (-1)^{z_i} |i⟩` embedded in `⌈log₂ n⌉` qubits
  (`ghmAliceState`, `ghmQubitAliceState`), Bob sends `0` qubits, and Charlie measures in the
  matching Bell-type orthonormal basis (`ghmMatchingPOVM`, `ghmQubitPOVM`) to output a valid
  solution to `GHM ∘ g` with probability `1` (`ghm_quantum_protocol_zero_error`,
  `ghm_qubit_protocol_zero_error`).
* **Exponential quantum-vs-classical separation** (`Abstract`, `Introduction.tex` §1.1):
  `quantum_vs_classical_sim_nof_separation`.
* **Open conjectures** (`Discussion.tex` lines 5–13): `SimultaneousNOFGHMSqrtConjecture` and
  `OneWayNOFGHMPolyConjecture` (stated strictly as `Prop` definitions, zero axioms).
* **Intended-domain non-vacuity witnesses**: concrete non-degenerate witnesses verifying that
  the definitions and theorem hypotheses are jointly inhabited.
-/

public section

namespace Papers.arxiv_2506_16804

open Cslib Cslib.Quantum Finset Matrix
open scoped BigOperators ENNReal ComplexOrder

/-! ### Quantum Protocol on the `2m`-Dimensional Space (`appendix.tex`) -/

/-- Sign factor `(-1)^b ∈ {1, -1}` in `ℂ`. -/
def bitSign (b : Bool) : ℂ :=
  if b then -1 else 1

@[simp] theorem bitSign_false : bitSign false = 1 := by rfl
@[simp] theorem bitSign_true : bitSign true = -1 := by rfl

/-- `‖bitSign b‖ = 1` for every `b : Bool`. -/
theorem norm_bitSign (b : Bool) : ‖bitSign b‖ = 1 := by
  cases b <;> simp [bitSign]

/-- `star (bitSign b) = bitSign b` since `bitSign b` is real. -/
theorem star_bitSign (b : Bool) : star (bitSign b) = bitSign b := by
  cases b <;> simp [bitSign]

/-- `bitSign b * bitSign b = 1`. -/
theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

/-- Alice's uniform phase state `|ψ_z⟩ = (1 / √(2m)) ∑_{i ∈ [2m]} (-1)^{z_i} |i⟩`
(`appendix.tex` line 9). -/
noncomputable def ghmAliceState (m : ℕ) (z : BitString (2 * m)) :
    EuclideanSpace ℂ (Fin (2 * m)) :=
  WithLp.toLp 2 fun i ↦ bitSign (z i) / (Real.sqrt (2 * m : ℝ) : ℂ)

/-- Alice's state `|ψ_z⟩` is a unit vector whenever `0 < m`. -/
theorem norm_ghmAliceState {m : ℕ} (hm : 0 < m) (z : BitString (2 * m)) :
    ‖ghmAliceState m z‖ = 1 := by
  have h2m : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hsq : ‖ghmAliceState m z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin (2 * m)) :
        ‖(ghmAliceState m z).ofLp i‖ ^ 2 = (2 * (m : ℝ))⁻¹ := by
      simp only [ghmAliceState, WithLp.ofLp_toLp, norm_div, norm_bitSign, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt h2m.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    exact mul_inv_cancel₀ h2m.ne'
  nlinarith [norm_nonneg (ghmAliceState m z)]

/-- Orthonormal matching basis vector `|e_{ℓ, b}⟩ = (|ℓ⟩ + (-1)^b |r(ℓ)⟩) / √2` for the `i`-th
perfect matching `M_i` (`appendix.tex` line 13). -/
noncomputable def ghmMatchingBasisVec {m : ℕ} (i ℓ : Fin m) (b : Bool) :
    EuclideanSpace ℂ (Fin (2 * m)) :=
  WithLp.toLp 2 fun k ↦
    ((if k = matchingLeft ℓ then (1 : ℂ) else 0) +
      (if k = matchingRight i ℓ then bitSign b else 0)) / (Real.sqrt 2 : ℂ)

/-- Every right index `k ≥ m` in `Fin (2 * m)` has a unique preimage under `matchingRight i`. -/
private theorem existsUnique_matchingRight_eq {m : ℕ} (i : Fin m) (k : Fin (2 * m))
    (hk : m ≤ k.val) : ∃! ℓ : Fin m, matchingRight i ℓ = k := by
  have hm : 0 < m := Fin.pos i
  let r : Fin m := ⟨k.val - m, by omega⟩
  let ℓ : Fin m := ⟨(r.val + (m - i.val)) % m, Nat.mod_lt _ hm⟩
  refine ⟨ℓ, ?_, fun ℓ' hℓ' ↦ matchingRight_injective i (hℓ'.trans ?_.symm)⟩
  · ext
    simp only [val_matchingRight]
    have hZ : ((i.val + ℓ.val : ℕ) : ZMod m) = (r.val : ZMod m) := by
      change ((i.val + (r.val + (m - i.val)) % m : ℕ) : ZMod m) = _
      rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add]
      have hsub : ((m - i.val : ℕ) : ZMod m) = -(i.val : ZMod m) := by
        have hadd : ((m - i.val : ℕ) : ZMod m) + (i.val : ZMod m) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel i.isLt.le, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left hadd
      rw [hsub]
      ring
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt r.isLt] at hval
    dsimp [r] at hval
    omega
  · ext
    simp only [val_matchingRight]
    have hZ : ((i.val + ℓ.val : ℕ) : ZMod m) = (r.val : ZMod m) := by
      change ((i.val + (r.val + (m - i.val)) % m : ℕ) : ZMod m) = _
      rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add]
      have hsub : ((m - i.val : ℕ) : ZMod m) = -(i.val : ZMod m) := by
        have hadd : ((m - i.val : ℕ) : ZMod m) + (i.val : ZMod m) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel i.isLt.le, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left hadd
      rw [hsub]
      ring
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt r.isLt] at hval
    dsimp [r] at hval
    omega

/-- Each coordinate of `ghmMatchingBasisVec` is real, hence fixed by `star`. -/
private theorem star_ghmMatchingBasisVec {m : ℕ} (i ℓ : Fin m) (b : Bool) (k : Fin (2 * m)) :
    star ((ghmMatchingBasisVec i ℓ b).ofLp k) = (ghmMatchingBasisVec i ℓ b).ofLp k := by
  simp only [ghmMatchingBasisVec, WithLp.ofLp_toLp, star_div₀, star_add, apply_ite star,
    star_one, star_zero, star_bitSign, Complex.star_def, Complex.conj_ofReal]

/-- Rank-one projector `|v⟩⟨v|` is positive semidefinite. -/
private theorem posSemidef_vecMulVec_star {ι : Type*} [Finite ι] [Nonempty ι]
    (v : ι → ℂ) : (Matrix.vecMulVec v (star v)).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let r₀ : ι := Classical.arbitrary ι
  let M : Matrix ι ι ℂ := Matrix.of fun r c ↦ if r = r₀ then star (v c) else 0
  have heq : Matrix.vecMulVec v (star v) = Mᴴ * M := by
    ext j k
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
      Matrix.of_apply, Pi.star_apply]
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Charlie's orthonormal-basis projective measurement (`Cslib.Quantum.POVM`) for matching `M_i`
(`appendix.tex` lines 11–14): outcome `(ℓ, b)` corresponds to basis vector `|e_{ℓ, b}⟩`. -/
noncomputable def ghmMatchingPOVM {m : ℕ} (hm : 0 < m) (i : Fin m) :
    POVM (Fin m × Bool) (Fin (2 * m)) where
  effect p := Matrix.vecMulVec (ghmMatchingBasisVec i p.1 p.2).ofLp
    (star (ghmMatchingBasisVec i p.1 p.2).ofLp)
  posSemidef p := by
    have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    exact posSemidef_vecMulVec_star _
  sum_effect := by
    ext j k
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply, star_ghmMatchingBasisVec]
    simp only [ghmMatchingBasisVec, WithLp.ofLp_toLp]
    have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hpair (ℓ : Fin m) :
        (((if j = matchingLeft ℓ then (1 : ℂ) else 0) +
            if j = matchingRight i ℓ then bitSign true else 0) / (Real.sqrt 2 : ℂ)) *
          (((if k = matchingLeft ℓ then (1 : ℂ) else 0) +
            if k = matchingRight i ℓ then bitSign true else 0) / (Real.sqrt 2 : ℂ)) +
        (((if j = matchingLeft ℓ then (1 : ℂ) else 0) +
            if j = matchingRight i ℓ then bitSign false else 0) / (Real.sqrt 2 : ℂ)) *
          (((if k = matchingLeft ℓ then (1 : ℂ) else 0) +
            if k = matchingRight i ℓ then bitSign false else 0) / (Real.sqrt 2 : ℂ)) =
        (if j = matchingLeft ℓ ∧ k = matchingLeft ℓ then (1 : ℂ) else 0) +
          (if j = matchingRight i ℓ ∧ k = matchingRight i ℓ then (1 : ℂ) else 0) := by
      have hneLR : matchingLeft ℓ ≠ matchingRight i ℓ := matchingLeft_ne_matchingRight i ℓ ℓ
      simp only [bitSign_true, bitSign_false]
      rw [div_mul_div_comm, div_mul_div_comm, hsqrt2, ← add_div]
      by_cases h1 : j = matchingLeft ℓ <;> by_cases h2 : j = matchingRight i ℓ <;>
        by_cases h3 : k = matchingLeft ℓ <;> by_cases h4 : k = matchingRight i ℓ <;>
        simp [h1, h2, h3, h4, hneLR, hneLR.symm]
    simp_rw [hpair, Finset.sum_add_distrib]
    by_cases hj : j.val < m
    · let ℓ₀ : Fin m := ⟨j.val, hj⟩
      have hL_eq : matchingLeft ℓ₀ = j := Fin.ext (val_matchingLeft ℓ₀)
      have hsumL : (∑ ℓ : Fin m, if j = matchingLeft ℓ ∧ k = matchingLeft ℓ then (1 : ℂ) else 0) =
          if j = k then 1 else 0 := by
        rw [Finset.sum_eq_single ℓ₀]
        · by_cases hjk : j = k <;> simp [hL_eq, hjk, eq_comm]
        · intro ℓ _ hℓ
          have hne : j ≠ matchingLeft ℓ :=
            fun h ↦ hℓ (matchingLeft_injective (h.symm.trans hL_eq.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ ℓ₀) h
      have hsumR : (∑ ℓ : Fin m,
          if j = matchingRight i ℓ ∧ k = matchingRight i ℓ then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hne : j ≠ matchingRight i ℓ := by
          rw [← hL_eq]; exact matchingLeft_ne_matchingRight i ℓ₀ ℓ
        simp [hne]
      rw [hsumL, hsumR, add_zero]
    · push Not at hj
      obtain ⟨ℓ₀, hR_eq, hR_uniq⟩ := existsUnique_matchingRight_eq i j hj
      have hsumL : (∑ ℓ : Fin m,
          if j = matchingLeft ℓ ∧ k = matchingLeft ℓ then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hne : j ≠ matchingLeft ℓ := by
          rw [← hR_eq]; exact (matchingLeft_ne_matchingRight i ℓ ℓ₀).symm
        simp [hne]
      have hsumR : (∑ ℓ : Fin m,
          if j = matchingRight i ℓ ∧ k = matchingRight i ℓ then (1 : ℂ) else 0) =
          if j = k then 1 else 0 := by
        rw [Finset.sum_eq_single ℓ₀]
        · by_cases hjk : j = k <;> simp [hR_eq, hjk, eq_comm]
        · intro ℓ _ hℓ
          have hne : j ≠ matchingRight i ℓ := fun h ↦ hℓ (hR_uniq ℓ h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ ℓ₀) h
      rw [hsumL, hsumR, zero_add]

/-- Exact measurement probability formula (`appendix.tex` lines 19–24):
measuring `|ψ_z⟩` with `ghmMatchingPOVM hm i` gives outcome `(ℓ, b)` with probability `1 / m`
(`= 2 / n`) if `b = z_ℓ ⊕ z_{r(ℓ)}`, and `0` otherwise. -/
theorem ghmMatchingPOVM_prob_eq {m : ℕ} (hm : 0 < m) (i : Fin m)
    (z : BitString (2 * m)) (ℓ : Fin m) (b : Bool) :
    (ghmMatchingPOVM hm i).prob (ghmAliceState m z) (ℓ, b) =
      if b = xor (z (matchingLeft ℓ)) (z (matchingRight i ℓ)) then (m : ℝ)⁻¹ else 0 := by
  have hdot :
      star (ghmMatchingBasisVec i ℓ b).ofLp ⬝ᵥ (ghmAliceState m z).ofLp =
        (bitSign (z (matchingLeft ℓ)) + bitSign b * bitSign (z (matchingRight i ℓ))) /
          ((Real.sqrt 2 : ℂ) * (Real.sqrt (2 * m : ℝ) : ℂ)) := by
    simp only [dotProduct, Pi.star_apply, star_ghmMatchingBasisVec]
    simp only [ghmMatchingBasisVec, ghmAliceState, WithLp.ofLp_toLp]
    have hneLR : matchingLeft ℓ ≠ matchingRight i ℓ := matchingLeft_ne_matchingRight i ℓ ℓ
    have hsplit : ∀ k : Fin (2 * m),
        (((if k = matchingLeft ℓ then (1 : ℂ) else 0) +
            if k = matchingRight i ℓ then bitSign b else 0) / (Real.sqrt 2 : ℂ)) *
          (bitSign (z k) / (Real.sqrt (2 * m : ℝ) : ℂ)) =
        (if k = matchingLeft ℓ then
            bitSign (z k) / ((Real.sqrt 2 : ℂ) * (Real.sqrt (2 * m : ℝ) : ℂ)) else 0) +
        (if k = matchingRight i ℓ then
            (bitSign b * bitSign (z k)) / ((Real.sqrt 2 : ℂ) * (Real.sqrt (2 * m : ℝ) : ℂ))
          else 0) := by
      intro k
      by_cases h1 : k = matchingLeft ℓ <;> by_cases h2 : k = matchingRight i ℓ <;>
        simp [h1, h2, hneLR, hneLR.symm] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hprob_norm :
      (ghmMatchingPOVM hm i).prob (ghmAliceState m z) (ℓ, b) =
        ‖star (ghmMatchingBasisVec i ℓ b).ofLp ⬝ᵥ (ghmAliceState m z).ofLp‖ ^ 2 := by
    simp only [POVM.prob, ghmMatchingPOVM, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    have hvec :
        star (ghmAliceState m z).ofLp ⬝ᵥ
          ((star (ghmMatchingBasisVec i ℓ b).ofLp ⬝ᵥ (ghmAliceState m z).ofLp) •
            (ghmMatchingBasisVec i ℓ b).ofLp) =
        star (star (ghmMatchingBasisVec i ℓ b).ofLp ⬝ᵥ (ghmAliceState m z).ofLp) *
          (star (ghmMatchingBasisVec i ℓ b).ofLp ⬝ᵥ (ghmAliceState m z).ofLp) := by
      rw [dotProduct_smul, smul_eq_mul, mul_comm]
      congr 1
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hvec, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hprob_norm, hdot, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  cases h1 : z (matchingLeft ℓ) <;> cases h2 : z (matchingRight i ℓ) <;> cases b <;>
    simp only [bitSign_true, bitSign_false, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, ite_true, ite_false, reduceCtorEq]
  all_goals norm_num
  all_goals field_simp [hm_pos.ne']; norm_num

/-- **Zero-error correctness of the `2m`-dimensional quantum protocol** (`appendix.tex`
lines 17–28): mapping measurement outcome `(ℓ, b)` to `(matchingLeft ℓ, matchingRight (g x y) ℓ, b)`
produces a valid `GHM g` solution with probability `1` on every input `(x, y, z)`. -/
theorem ghm_quantum_protocol_zero_error {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (x y z : BitString (2 * m)) :
    let M := ghmMatchingPOVM hm (g x y)
    let outPMF := (M.measure (ghmAliceState m z) (norm_ghmAliceState hm z)).map
      fun p : Fin m × Bool ↦ (matchingLeft p.1, matchingRight (g x y) p.1, p.2)
    (outPMF.toOuterMeasure {out | GHM g (x, y, z) out}).toReal = 1 := by
  classical
  dsimp only
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ p : Fin m × Bool, (ghmMatchingPOVM hm (g x y)).prob (ghmAliceState m z) p)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ghm_iff, inMatching_matchingLeft_right,
      true_and, POVM.measure_apply, ghmMatchingPOVM_prob_eq hm (g x y) z p.1 p.2]
    split_ifs
    · exact ENNReal.toReal_ofReal (by positivity)
    · rfl
  · rw [POVM.sum_prob, norm_ghmAliceState hm z, one_pow]

/-! ### `O(log n)`-Qubit Register Realization (`Introduction.tex` §1.1, `appendix.tex`) -/

/-- Number of qubits transmitted by Alice: `⌈log₂(2m)⌉ = O(log n)`. -/
def ghmQubitCount (m : ℕ) : ℕ :=
  Nat.clog 2 (2 * m)

/-- The qubit count `⌈log₂(2m)⌉` is at most `⌊log₂(2m)⌋ + 1`. -/
theorem ghmQubitCount_le_log_add_one (m : ℕ) :
    ghmQubitCount m ≤ Nat.log 2 (2 * m) + 1 := by
  rw [ghmQubitCount, Nat.clog_le_iff_le_pow one_lt_two]
  exact (Nat.lt_pow_succ_log_self one_lt_two (2 * m)).le

/-- Embedding `Fin (2 * m) ↪ BitString (ghmQubitCount m)` into `⌈log₂(2m)⌉` qubits. -/
def ghmQubitEmbed (m : ℕ) : Fin (2 * m) ↪ BitString (ghmQubitCount m) where
  toFun k := (BitString.equivFin (ghmQubitCount m)).symm
    ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_pow_clog one_lt_two (2 * m))⟩
  inj' k₁ k₂ h := by
    have hf := (BitString.equivFin (ghmQubitCount m)).symm.injective h
    have hv := congrArg Fin.val hf
    exact Fin.ext hv

/-- `ghmQubitEmbed` preserves numerical index under `BitString.equivFin`. -/
theorem val_equivFin_ghmQubitEmbed (m : ℕ) (k : Fin (2 * m)) :
    (BitString.equivFin (ghmQubitCount m) (ghmQubitEmbed m k)).val = k.val := by
  change (BitString.equivFin (ghmQubitCount m)
    ((BitString.equivFin (ghmQubitCount m)).symm _)).val = k.val
  simp

/-- Alice's `⌈log₂(2m)⌉`-qubit state embedding `|ψ_z⟩` isometrically into `ℂ^{2^{⌈log₂(2m)⌉}}`. -/
noncomputable def ghmQubitAliceState (m : ℕ) (z : BitString (2 * m)) :
    EuclideanSpace ℂ (BitString (ghmQubitCount m)) :=
  WithLp.toLp 2 fun w ↦
    if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
      (ghmAliceState m z).ofLp ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩
    else 0

/-- Alice's `⌈log₂(2m)⌉`-qubit state is a unit vector whenever `0 < m`. -/
theorem norm_ghmQubitAliceState {m : ℕ} (hm : 0 < m) (z : BitString (2 * m)) :
    ‖ghmQubitAliceState m z‖ = 1 := by
  have hsq : ‖ghmQubitAliceState m z‖ ^ 2 = ‖ghmAliceState m z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let valid : Finset (BitString (ghmQubitCount m)) :=
      Finset.univ.filter fun w ↦ (BitString.equivFin (ghmQubitCount m) w).val < 2 * m
    rw [← Finset.sum_subset (Finset.subset_univ valid)]
    · refine Finset.sum_bij (fun w hw ↦ ⟨(BitString.equivFin (ghmQubitCount m) w).val,
          (Finset.mem_filter.mp hw).2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ _ w₂ _ h
        have hv := congrArg Fin.val h
        exact (BitString.equivFin (ghmQubitCount m)).injective (Fin.ext hv)
      · intro k _
        refine ⟨ghmQubitEmbed m k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [val_equivFin_ghmQubitEmbed]; exact k.isLt
        · ext; exact val_equivFin_ghmQubitEmbed m k
      · intro w hw
        have hlt := (Finset.mem_filter.mp hw).2
        simp [ghmQubitAliceState, hlt]
    · intro w _ hw
      have hnot : ¬ (BitString.equivFin (ghmQubitCount m) w).val < 2 * m := by
        simpa [valid] using hw
      simp [ghmQubitAliceState, hnot]
  rw [norm_ghmAliceState hm z, one_pow] at hsq
  nlinarith [norm_nonneg (ghmQubitAliceState m z)]

/-- Charlie's lifted `⌈log₂(2m)⌉`-qubit POVM: measures the embedded `2m`-dimensional subspace with
`ghmMatchingPOVM hm i`, assigning the orthogonal complement projector to outcome `none`. -/
noncomputable def ghmQubitPOVM {m : ℕ} (hm : 0 < m) (i : Fin m) :
    POVM (Option (Fin m × Bool)) (BitString (ghmQubitCount m)) where
  effect opt :=
    match opt with
    | some p =>
      let v : BitString (ghmQubitCount m) → ℂ := fun w ↦
        if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
          (ghmMatchingBasisVec i p.1 p.2).ofLp
            ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩
        else 0
      Matrix.vecMulVec v (star v)
    | none =>
      Matrix.diagonal fun w ↦
        if (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then 0 else (1 : ℂ)
  posSemidef opt := by
    cases opt with
    | some p =>
      exact posSemidef_vecMulVec_star _
    | none =>
      rw [Matrix.posSemidef_diagonal_iff]
      intro w
      split_ifs <;> simp
  sum_effect := by
    ext w₁ w₂
    rw [Matrix.sum_apply, Fintype.sum_option]
    dsimp only
    by_cases h1 : (BitString.equivFin (ghmQubitCount m) w₁).val < 2 * m <;>
      by_cases h2 : (BitString.equivFin (ghmQubitCount m) w₂).val < 2 * m
    · let k₁ : Fin (2 * m) := ⟨(BitString.equivFin (ghmQubitCount m) w₁).val, h1⟩
      let k₂ : Fin (2 * m) := ⟨(BitString.equivFin (ghmQubitCount m) w₂).val, h2⟩
      have hdiag : (Matrix.diagonal (fun w : BitString (ghmQubitCount m) ↦
          if (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then 0 else (1 : ℂ))) w₁ w₂ =
          0 := by
        simp [Matrix.diagonal_apply, h1]
      rw [hdiag, zero_add]
      have hsum : (∑ p : Fin m × Bool, ((ghmMatchingPOVM hm i).effect p) k₁ k₂) =
          (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) k₁ k₂ := by
        rw [← Matrix.sum_apply, (ghmMatchingPOVM hm i).sum_effect]
      have heq_sum :
          (∑ p : Fin m × Bool,
            Matrix.vecMulVec
              (fun w ↦ if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
                (ghmMatchingBasisVec i p.1 p.2).ofLp
                  ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0)
              (star fun w ↦ if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
                (ghmMatchingBasisVec i p.1 p.2).ofLp
                  ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0) w₁ w₂) =
          ∑ p : Fin m × Bool, ((ghmMatchingPOVM hm i).effect p) k₁ k₂ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [ghmMatchingPOVM, Matrix.vecMulVec_apply, h1, h2, k₁, k₂]
      rw [heq_sum, hsum, Matrix.one_apply, Matrix.one_apply]
      have hiff : k₁ = k₂ ↔ w₁ = w₂ := by
        constructor
        · intro h
          have hv := congrArg Fin.val h
          exact (BitString.equivFin (ghmQubitCount m)).injective (Fin.ext hv)
        · intro h; subst h; rfl
      simp [hiff]
    · have hdiag : (Matrix.diagonal (fun w : BitString (ghmQubitCount m) ↦
          if (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then 0 else (1 : ℂ))) w₁ w₂ =
          0 := by
        simp [Matrix.diagonal_apply, h1]
      have hne : w₁ ≠ w₂ := fun h ↦ h2 (h ▸ h1)
      rw [hdiag, zero_add, Matrix.one_apply_ne hne]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [Matrix.vecMulVec_apply, h2]
    · have hdiag : (Matrix.diagonal (fun w : BitString (ghmQubitCount m) ↦
          if (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then 0 else (1 : ℂ))) w₁ w₂ =
          0 := by
        have hne : w₁ ≠ w₂ := fun h ↦ h1 (h ▸ h2)
        simp [hne]
      have hne : w₁ ≠ w₂ := fun h ↦ h1 (h ▸ h2)
      rw [hdiag, zero_add, Matrix.one_apply_ne hne]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [Matrix.vecMulVec_apply, h1]
    · have hsum0 : (∑ p : Fin m × Bool,
          Matrix.vecMulVec
            (fun w ↦ if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
              (ghmMatchingBasisVec i p.1 p.2).ofLp
                ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0)
            (star fun w ↦ if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
              (ghmMatchingBasisVec i p.1 p.2).ofLp
                ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0) w₁ w₂) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [Matrix.vecMulVec_apply, h1]
      rw [hsum0, add_zero, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases heq : w₁ = w₂
      · subst heq; simp [h1]
      · simp [heq]

/-- **Zero-error `⌈log₂(2m)⌉`-qubit simultaneous quantum NOF protocol for `GHM ∘ g`**
(`Introduction.tex` §1.1, `appendix.tex` lines 5–28): Alice sends `⌈log₂(2m)⌉` qubits
(`ghmQubitAliceState m z`), Bob sends `0` qubits, and Charlie measures with `ghmQubitPOVM` to
obtain a valid `GHM g` solution with probability `1` on every input `(x, y, z)`. -/
theorem ghm_qubit_protocol_zero_error {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (x y z : BitString (2 * m)) :
    let M := ghmQubitPOVM hm (g x y)
    let decode : Option (Fin m × Bool) → GHMOutput m := fun opt ↦
      match opt with
      | some p => (matchingLeft p.1, matchingRight (g x y) p.1, p.2)
      | none => (matchingLeft ⟨0, hm⟩, matchingRight (g x y) ⟨0, hm⟩, false)
    let outPMF := (M.measure (ghmQubitAliceState m z) (norm_ghmQubitAliceState hm z)).map decode
    (outPMF.toOuterMeasure {out | GHM g (x, y, z) out}).toReal = 1 := by
  classical
  dsimp only
  have hprob_none : (ghmQubitPOVM hm (g x y)).prob (ghmQubitAliceState m z) none = 0 := by
    simp only [POVM.prob, ghmQubitPOVM, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply,
      ghmQubitAliceState, WithLp.ofLp_toLp]
    suffices h : (∑ w : BitString (ghmQubitCount m),
        star (if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
          (ghmAliceState m z).ofLp ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0) *
        ((if (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then 0 else (1 : ℂ)) *
          if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
            (ghmAliceState m z).ofLp ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0)) =
        0 by rw [h, Complex.zero_re]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m <;> simp [hw]
  have hprob_some (p : Fin m × Bool) :
      (ghmQubitPOVM hm (g x y)).prob (ghmQubitAliceState m z) (some p) =
        (ghmMatchingPOVM hm (g x y)).prob (ghmAliceState m z) p := by
    simp only [POVM.prob, ghmQubitPOVM, ghmMatchingPOVM, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_smul]
    congr 1
    let valid : Finset (BitString (ghmQubitCount m)) :=
      Finset.univ.filter fun w ↦ (BitString.equivFin (ghmQubitCount m) w).val < 2 * m
    have hdot_eq (f g' : Fin (2 * m) → ℂ) :
        (∑ w : BitString (ghmQubitCount m),
          (if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
            f ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0) *
          (if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
            g' ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0)) =
        ∑ k : Fin (2 * m), f k * g' k := by
      rw [← Finset.sum_subset (Finset.subset_univ valid)]
      · refine Finset.sum_bij (fun w hw ↦ ⟨(BitString.equivFin (ghmQubitCount m) w).val,
            (Finset.mem_filter.mp hw).2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro w₁ _ w₂ _ h
          have hv := congrArg Fin.val h
          exact (BitString.equivFin (ghmQubitCount m)).injective (Fin.ext hv)
        · intro k _
          refine ⟨ghmQubitEmbed m k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [val_equivFin_ghmQubitEmbed]; exact k.isLt
          · ext; exact val_equivFin_ghmQubitEmbed m k
        · intro w hw
          have hlt := (Finset.mem_filter.mp hw).2
          simp [hlt]
      · intro w _ hw
        have hnot : ¬ (BitString.equivFin (ghmQubitCount m) w).val < 2 * m := by
          simpa [valid] using hw
        simp [hnot]
    have h1 :
        (star fun w : BitString (ghmQubitCount m) ↦
            if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
              (ghmMatchingBasisVec (g x y) p.1 p.2).ofLp
                ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0) ⬝ᵥ
          (ghmQubitAliceState m z).ofLp =
        star (ghmMatchingBasisVec (g x y) p.1 p.2).ofLp ⬝ᵥ (ghmAliceState m z).ofLp := by
      simp only [dotProduct, Pi.star_apply, ghmQubitAliceState, WithLp.ofLp_toLp]
      simpa [apply_dite star] using hdot_eq
        (fun k ↦ star ((ghmMatchingBasisVec (g x y) p.1 p.2).ofLp k))
        (fun k ↦ (ghmAliceState m z).ofLp k)
    have h2 :
        star (ghmQubitAliceState m z).ofLp ⬝ᵥ
          (fun w : BitString (ghmQubitCount m) ↦
            if hw : (BitString.equivFin (ghmQubitCount m) w).val < 2 * m then
              (ghmMatchingBasisVec (g x y) p.1 p.2).ofLp
                ⟨(BitString.equivFin (ghmQubitCount m) w).val, hw⟩ else 0) =
        star (ghmAliceState m z).ofLp ⬝ᵥ (ghmMatchingBasisVec (g x y) p.1 p.2).ofLp := by
      simp only [dotProduct, Pi.star_apply, ghmQubitAliceState, WithLp.ofLp_toLp]
      simpa [apply_dite star] using hdot_eq
        (fun k ↦ star ((ghmAliceState m z).ofLp k))
        (fun k ↦ (ghmMatchingBasisVec (g x y) p.1 p.2).ofLp k)
    rw [h1, h2]
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_option]
  have hzero : ∀ (P : Prop) [Decidable P],
      (if P then (((ghmQubitPOVM hm (g x y)).measure (ghmQubitAliceState m z)
        (norm_ghmQubitAliceState hm z)) none).toReal else 0) = 0 := by
    intro P _
    simp [POVM.measure_apply, hprob_none]
  rw [hzero, zero_add]
  trans (∑ p : Fin m × Bool, (ghmMatchingPOVM hm (g x y)).prob (ghmAliceState m z) p)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ghm_iff, inMatching_matchingLeft_right,
      true_and, POVM.measure_apply, hprob_some, ghmMatchingPOVM_prob_eq hm (g x y) z p.1 p.2]
    split_ifs
    · exact ENNReal.toReal_ofReal (by positivity)
    · rfl
  · rw [POVM.sum_prob, norm_ghmAliceState hm z, one_pow]

/-- **Exponential separation between quantum and randomized simultaneous NOF communication**
(`Abstract`, `Introduction.tex` §1.1, `Theorem \ref{main_theorem}`, `appendix.tex`):
there exists a universal constant `c > 0` such that for every `m ≥ 1` (with `n = 2m`) and the
explicit gadget `g = explicitRichGadget m (gadgetSide m)`,
1. `GHM ∘ g` is solved with `0` error by a simultaneous quantum NOF protocol using
   `ghmQubitCount m ≤ Nat.log 2 (2 * m) + 1` qubits from Alice and `0` qubits from Bob, and
2. any public-coin randomized simultaneous NOF protocol solving `GHM ∘ g` with error at most
   `1 / 8` requires at least `c * (2m)^{1/16}` bits of communication. -/
theorem quantum_vs_classical_sim_nof_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (hm : 1 ≤ m),
      let g := explicitRichGadget m (gadgetSide m) (by omega)
      ghmQubitCount m ≤ Nat.log 2 (2 * m) + 1 ∧
      (∀ x y z : BitString (2 * m),
        let M := ghmQubitPOVM (by omega : 0 < m) (g x y)
        let decode : Option (Fin m × Bool) → GHMOutput m := fun opt ↦
          match opt with
          | some p => (matchingLeft p.1, matchingRight (g x y) p.1, p.2)
          | none => (matchingLeft ⟨0, by omega⟩, matchingRight (g x y) ⟨0, by omega⟩, false)
        (((M.measure (ghmQubitAliceState m z)
          (norm_ghmQubitAliceState (by omega : 0 < m) z)).map decode).toOuterMeasure
          {out | GHM g (x, y, z) out}).toReal = 1) ∧
      ((Nat.ceil (c * ((2 * m : ℕ) : ℝ) ^ (1 / 16 : ℝ)) : ℕ) : ℕ∞) ≤
        simNOFecomplexity (1 / 8) (GHM g) := by
  obtain ⟨c, hc_pos, hmain⟩ := theorem_main_ecomplexity_lower_bound
  refine ⟨c, hc_pos, fun {m} hm ↦ ⟨ghmQubitCount_le_log_add_one m,
    fun x y z ↦ ghm_qubit_protocol_zero_error (by omega) _ x y z, hmain hm⟩⟩

/-! ### Open Conjectures (`Discussion.tex` lines 5–13) -/

/-- **Open Conjecture 1** (`Discussion.tex` lines 5–7): there exists a family of gadgets `g_m`
such that the randomized simultaneous NOF communication complexity of `GHM ∘ g_m` is
`Ω(√n)`. -/
def SimultaneousNOFGHMSqrtConjecture : Prop :=
  ∃ (c : ℝ) (g : (m : ℕ) → BitString (2 * m) → BitString (2 * m) → Fin m),
    0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      ((Nat.ceil (c * Real.sqrt (2 * m : ℝ)) : ℕ) : ℕ∞) ≤
        simNOFecomplexity (1 / 8) (GHM (g m))

/-- **Open Conjecture 2** (`Discussion.tex` lines 11–13): there exists a family of gadgets `g_m`
and an exponent `γ > 0` such that the randomized one-way NOF communication complexity of
`GHM ∘ g_m` is `Ω(n^γ)`. -/
def OneWayNOFGHMPolyConjecture : Prop :=
  ∃ (c γ : ℝ) (g : (m : ℕ) → BitString (2 * m) → BitString (2 * m) → Fin m),
    0 < c ∧ 0 < γ ∧ ∀ m : ℕ, 1 ≤ m →
      ((Nat.ceil (c * ((2 * m : ℕ) : ℝ) ^ γ) : ℕ) : ℕ∞) ≤
        oneWayNOFecomplexity (1 / 8) (GHM (g m))

/-! ### Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness: for `m = 4` (`n = 8`, `s = 2`, `α = 4`), `explicitRichGadget` is
`4`-rich, there is a `1`-error-free `8`-bit deterministic simultaneous NOF protocol (Alice sends
all `8` bits of `z`), and `GHM` is nontrivially inhabited with `ghmQubitCount 4 = 3`. -/
theorem witness_nonvacuity_ghm :
    let g := explicitRichGadget 4 2 (by norm_num)
    IsRichGadget g 2 ∧
    ghmQubitCount 4 = 3 ∧
    ∃ P : DetSimNOFProtocol (BitString 8) (BitString 8) (BitString 8) (GHMOutput 4),
      P.commCost = 8 ∧
      (DetSimNOFProtocol.randomizedCost _ _ _ _).Solves (PMF.pure P) (1 / 8) (GHM g) Set.univ := by
  let g := explicitRichGadget 4 2 (by norm_num)
  refine ⟨isRichGadget_explicitRichGadget (by norm_num) (by norm_num), by decide, ?_⟩
  let P : DetSimNOFProtocol (BitString 8) (BitString 8) (BitString 8) (GHMOutput 4) := {
    aliceBits := 8
    bobBits := 0
    alice := fun _ z ↦ z
    bob := fun _ _ ↦ fun _ ↦ false
    charlie := fun mA _ x y ↦
      let ℓ := matchingLeft (⟨0, by norm_num⟩ : Fin 4)
      let r := matchingRight (g x y) ⟨0, by norm_num⟩
      (ℓ, r, xor (mA ℓ) (mA r))
  }
  refine ⟨P, by simp [DetSimNOFProtocol.commCost_eq, P], ?_⟩
  refine RandomizedCost.solves_pure (fun xyz _ ↦ ?_) (by norm_num)
  rw [DetSimNOFProtocol.randomizedCost_eval, DetSimNOFProtocol.run_eq, ghm_iff]
  exact ⟨inMatching_matchingLeft_right (g xyz.1 xyz.2.1) ⟨0, by norm_num⟩, rfl⟩

end Papers.arxiv_2506_16804
