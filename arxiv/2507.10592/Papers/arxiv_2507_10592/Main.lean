module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Tippeconnic, "Breaking a 5-Bit
   Elliptic Curve Key using a 133-Qubit Quantum Computer", arXiv:2507.10592,
   https://arxiv.org/abs/2507.10592. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10592.Circuit
public import Papers.arxiv_2507_10592.GroupEncoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Shor ECDLP Recovery, 5-Bit Elliptic Curve Witness, and Formalization Notes

Connects the elliptic curve cyclic-subgroup encoding (`GroupEncoding`), the register-level
Fourier interference and key-recovery analysis (`ShorCore`), and the gate-level `3n`-qubit
quantum circuit (`Circuit`) for Steve Tippeconnic,
*Breaking a 5-Bit Elliptic Curve Key using a 133-Qubit Quantum Computer* (`arXiv:2507.10592`).

## Main definitions

* `Papers.arxiv_2507_10592.publicKeyIndex`: extracts the `ZMod N` subgroup index of a public
  key `Q ∈ ⟨P⟩` from the elliptic curve group encoding without taking the secret scalar `k` as
  an oracle parameter (`paper.md:31, 74`).

## Main results

* `Papers.arxiv_2507_10592.shor_ecdlp_end_to_end`: end-to-end `n`-bit (`3n`-qubit, `n ≥ 1`)
  Shor ECDLP correctness and exact single-shot recovery probability `1 / 2` on any pointed
  elliptic curve `X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F (2 ^ n)`.
* `Papers.arxiv_2507_10592.shor_ecdlp_5bit_concrete_witness`: unconditional intended-domain
  `5`-bit (`15`-qubit, `N = 32`, `k = 7`) instantiation on `y² = x³ + x` over `𝔽₃₁` with
  `P = (6, 6)` and `Q = 7 • P = (12, 29)`.
* `Papers.arxiv_2507_10592.paper_interference_identity_false`,
  `paper_interference_rescaled_ridge_false`, `paper_reported_pairs_zero_prob_under_spec`, and
  `paper_code_qIdx_23_ridge_and_zero_prob`: public standard-Lean-axioms counterexamples
  documenting the normalization, ridge-duality, and `Q_IDX = 23` discrepancies in
  `paper.md:46, 99, 105, 166-174, 297`.
* `Papers.arxiv_2507_10592.paper_swapped_oracle_matches_step10`: proves that the swapped-sign
  oracle `f(a, b) = k * a - b mod N` produces the literal Step 9/10 ridge `u + k * v = 0`
  and recovery formula `(-u) * v⁻¹ = k`.
-/

public section

namespace Papers.arxiv_2507_10592

open Matrix Finset ZMod Cslib.Quantum

section EndToEnd

/-- Subgroup index `qIdx ∈ ZMod N` of a public key point `Q ∈ AddSubgroup.zmultiples X.point`
determined purely from the public point `Q` via `ellipticSubgroupEncoding` (`paper.md:31, 74`). -/
noncomputable def publicKeyIndex {F : Type*} [Field F] [DecidableEq F] {N : ℕ} [NeZero N]
    (X : TauCeti.PointedWeierstrassCurve F)
    (hX : X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F N)
    (Q : X.curve.toAffine.Point) (hQ : Q ∈ AddSubgroup.zmultiples X.point) : ZMod N :=
  (ellipticSubgroupEncoding X hX).symm ⟨Q, hQ⟩

theorem publicKeyIndex_eq_of_smul {F : Type*} [Field F] [DecidableEq F] {N : ℕ} [NeZero N]
    (X : TauCeti.PointedWeierstrassCurve F)
    (hX : X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F N)
    (k : ZMod N) (Q : X.curve.toAffine.Point) (hQ : Q = k.val • X.point) :
    publicKeyIndex X hX Q (hQ ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) k.val) =
      k := by
  apply (ellipticSubgroupEncoding X hX).injective
  rw [publicKeyIndex, AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_ellipticSubgroupEncoding]
  exact hQ

/-- **End-to-end `n`-bit (`3n`-qubit) Shor ECDLP theorem** (`paper.md:34-122`):
given any elliptic curve over a field `F` with a generator `P` of exact order `2 ^ n` (`n ≥ 1`)
and public key `Q = k • P`, let `qIdx` be the subgroup index of `Q`. Then:
1. the encoded linear combination `(a + qIdx * b) mod 2^n` matches `a • P + b • Q` on `E(F)`;
2. both the standard `3n`-qubit circuit `shorEcdlpCirc n 1 qIdx` and the Qiskit `do_swaps=False`
   circuit `shorEcdlpNoSwapsCirc n 1 qIdx` (parsed with endian reversal `parseNoSwapsAB n`) yield
   the uniform distribution over the `2 ^ n`-element constructive ridge `{(u, k * u)}`;
3. a single measurement yields an invertible `u` recovering `k` via `v * u⁻¹` with exact
   probability `1 / 2`. -/
theorem shor_ecdlp_end_to_end {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n)
    (X : TauCeti.PointedWeierstrassCurve F)
    (hX : X ∈ TauCeti.PointedWeierstrassCurve.exactOrder F (2 ^ n))
    (k : ZMod (2 ^ n)) (Q : X.curve.toAffine.Point) (hQ : Q = k.val • X.point) :
    let hQmem : Q ∈ AddSubgroup.zmultiples X.point :=
      hQ ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) k.val
    let qIdx : ZMod (2 ^ n) := publicKeyIndex X hX Q hQmem
    (∀ a b : ZMod (2 ^ n),
        a.val • X.point + b.val • Q = (a + qIdx * b).val • X.point) ∧
    (Circuit.measure (shorEcdlpCirc n 1 qIdx) (fun _ ↦ false)).map
        (fun x ↦ (threeRegEquiv n x).1) =
      Cslib.Probability.PMF.uniformOfFinset (ridgeFinset (2 ^ n) k) (ridgeFinset_nonempty _ k) ∧
    (Circuit.measure (shorEcdlpNoSwapsCirc n 1 qIdx) (fun _ ↦ false)).map (parseNoSwapsAB n) =
      Cslib.Probability.PMF.uniformOfFinset (ridgeFinset (2 ^ n) k) (ridgeFinset_nonempty _ k) ∧
    ((Circuit.measure (shorEcdlpCirc n 1 qIdx) (fun _ ↦ false)).map
        (fun x ↦ (threeRegEquiv n x).1)).toOuterMeasure
        {p | Nat.Coprime p.1.val (2 ^ n) ∧ recoverKey (2 ^ n) p.1 p.2 = k} =
      (2 : ENNReal)⁻¹ ∧
    ((Circuit.measure (shorEcdlpNoSwapsCirc n 1 qIdx) (fun _ ↦ false)).map
        (parseNoSwapsAB n)).toOuterMeasure
        {p | Nat.Coprime p.1.val (2 ^ n) ∧ recoverKey (2 ^ n) p.1 p.2 = k} =
      (2 : ENNReal)⁻¹ := by
  intro hQmem qIdx
  have hqk : qIdx = k := publicKeyIndex_eq_of_smul X hX k Q hQ
  have hord : addOrderOf X.point = 2 ^ n :=
    ((TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff X).mp hX).2
  have hprob :
      (shorOutcome (2 ^ n) 1 k).toOuterMeasure
          {p | Nat.Coprime p.1.val (2 ^ n) ∧ recoverKey (2 ^ n) p.1 p.2 = k} =
        (2 : ENNReal)⁻¹ := by
    have h := shorOutcome_recover_prob_pow_two hn 1 k
    simpa only [Units.val_one, mul_one] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hqk, hQ]
    exact linearComb_eq_zmod_smul X.point hord k a b
  · rw [hqk, shorEcdlpCirc_measure_eq_shorOutcome, shorOutcome_eq_uniformOfFinset]
  · rw [hqk, shorEcdlpNoSwapsCirc_bitRev_measure_eq, shorOutcome_eq_uniformOfFinset]
  · rw [hqk, shorEcdlpCirc_measure_eq_shorOutcome]
    exact hprob
  · rw [hqk, shorEcdlpNoSwapsCirc_bitRev_measure_eq]
    exact hprob

local instance instFactPrime31Main : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- **Concrete 5-bit (`15`-qubit) elliptic-curve instantiation and non-vacuity witness**
(`paper.md:31, 36-122`): instantiates `shor_ecdlp_end_to_end` unconditionally on
`ellipticCurve31 : y² = x³ + x` over `𝔽₃₁` with generator `P = (6, 6)` of order `32` and
public key `Q = 7 • P = (12, 29)`, together with the explicit ridge sample `(1, 7)`. -/
theorem shor_ecdlp_5bit_concrete_witness :
    pointedCurve31 ∈ TauCeti.PointedWeierstrassCurve.exactOrder (ZMod 31) 32 ∧
    publicKeyQ31 = (7 : ZMod 32).val • pointedCurve31.point ∧
    (ridgeFinset 32 7).card = 32 ∧
    (Circuit.measure (shorEcdlpCirc 5 1 7) (fun _ ↦ false)).map
        (fun x ↦ (threeRegEquiv 5 x).1) =
      Cslib.Probability.PMF.uniformOfFinset (ridgeFinset 32 7) (ridgeFinset_nonempty 32 7) ∧
    ((Circuit.measure (shorEcdlpCirc 5 1 7) (fun _ ↦ false)).map
        (fun x ↦ (threeRegEquiv 5 x).1)).toOuterMeasure
        {p | Nat.Coprime p.1.val 32 ∧ recoverKey 32 p.1 p.2 = 7} =
      (2 : ENNReal)⁻¹ ∧
    ((Circuit.measure (shorEcdlpCirc 5 1 7) (fun _ ↦ false)).map
        (fun x ↦ (threeRegEquiv 5 x).1)) (1, 7) = (32 : ENNReal)⁻¹ ∧
    Nat.Coprime (1 : ZMod 32).val 32 ∧
    recoverKey 32 1 7 = 7 := by
  have hQ : publicKeyQ31 = (7 : ZMod 32).val • pointedCurve31.point := by
    rw [pointedCurve31_point]
    exact seven_smul_generatorP31.symm
  have hend := shor_ecdlp_end_to_end (n := 5) (by omega) pointedCurve31
    pointedCurve31_mem_exactOrder 7 publicKeyQ31 hQ
  have hqk :
      publicKeyIndex pointedCurve31 pointedCurve31_mem_exactOrder publicKeyQ31
          (hQ ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) (7 : ZMod 32).val) =
        7 :=
    publicKeyIndex_eq_of_smul pointedCurve31 pointedCurve31_mem_exactOrder 7 publicKeyQ31 hQ
  refine ⟨pointedCurve31_mem_exactOrder, hQ, card_ridgeFinset 32 7, ?_, ?_, ?_, by decide,
    recoverKey_eq_of_ridge 32 (by decide) (by decide)⟩
  · have h1 := hend.2.1
    rw [hqk] at h1
    exact h1
  · have h2 := hend.2.2.2.1
    rw [hqk] at h2
    exact h2
  · rw [shorEcdlpCirc_measure_eq_shorOutcome, shorOutcome_apply_of_one]
    simp

end EndToEnd

section FormalizationNotesCounterexamples

/-- **Discrepancy 1a (`paper.md:99`)**: the literal Step 8 interference equation
`(1 / 32) * ∑_{a, b : a + 7b = 0} e^{2πi(au+bv)/32} = (1 / 32) * δ_{u + 7v = 0}` is false at
both `(u, v) = (1, 9)` (LHS `= 0`, RHS `= 1/32`) and `(u, v) = (1, 7)` (LHS `= 1`, RHS `= 0`). -/
theorem paper_interference_identity_false :
    ¬ (∀ u v : ZMod 32,
        ((32 : ℂ)⁻¹ *
            ∑ a : ZMod 32, ∑ b : ZMod 32,
              if a + 7 * b = 0 then (stdAddChar (a * u + b * v) : ℂ) else 0) =
          if u + 7 * v = 0 then (32 : ℂ)⁻¹ else 0) := by
  intro h
  have h19 := h 1 9
  have hsum := interference_char_sum_zero 32 7 1 9
  push_cast at hsum
  rw [hsum] at h19
  have hne : (9 : ZMod 32) ≠ 7 * 1 := by decide
  have heq : (1 : ZMod 32) + 7 * 9 = 0 := by decide
  rw [ite_eq_right hne, ite_eq_left heq] at h19
  norm_num at h19

/-- Concrete values of the Step 8 character sum at `(1, 9)` and `(1, 7)` for `N = 32, k = 7`. -/
theorem paper_interference_witness_values :
    ((32 : ℂ)⁻¹ *
        ∑ a : ZMod 32, ∑ b : ZMod 32,
          if a + 7 * b = 0 then (stdAddChar (a * (1 : ZMod 32) + b * 9) : ℂ) else 0) = 0 ∧
    ((32 : ℂ)⁻¹ *
        ∑ a : ZMod 32, ∑ b : ZMod 32,
          if a + 7 * b = 0 then (stdAddChar (a * (1 : ZMod 32) + b * 7) : ℂ) else 0) = 1 ∧
    (1 : ZMod 32) + 7 * 9 = 0 ∧ (1 : ZMod 32) + 7 * 7 ≠ 0 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · have hsum := interference_char_sum_zero 32 7 1 9
    push_cast at hsum
    rw [hsum, ite_eq_right (by decide : (9 : ZMod 32) ≠ 7 * 1)]
  · have hsum := interference_char_sum_zero 32 7 1 7
    push_cast at hsum
    rw [hsum, ite_eq_left (by decide : (7 : ZMod 32) = 7 * 1)]

/-- **Discrepancy 1b (`paper.md:99, 105`)**: even after correcting the LHS normalization from
`1 / 32` to the true post-QFT amplitude prefactor `1 / 32²`, the claimed ridge equation
`u + 7v ≡ 0 (mod 32)` is still false for `f(a, b) = a + 7b mod 32`. -/
theorem paper_interference_rescaled_ridge_false :
    ¬ (∀ u v : ZMod 32,
        (shorFinalState 32 1 7).ofLp ((u, v), 0) =
          if u + 7 * v = 0 then (32 : ℂ)⁻¹ else 0) := by
  intro h
  have h19 := h 1 9
  rw [shorFinalState_apply_of_one] at h19
  have hne : (9 : ZMod 32) ≠ 7 * 1 := by decide
  have heq : (1 : ZMod 32) + 7 * 9 = 0 := by decide
  rw [ite_eq_right hne, ite_eq_left heq] at h19
  norm_num at h19

/-- **Discrepancy 1c (`paper.md:151, 161, 163, 166-174`)**: under the stated oracle
`f(a, b) = a + 7b mod 32`, all three pairs reported in the paper as recovering `k = 7`
— namely `(1, 9)`, `(11, 3)`, and `(25, 1)` — have exact ideal measurement probability `0`. -/
theorem paper_reported_pairs_zero_prob_under_spec :
    shorOutcome 32 1 7 (1, 9) = 0 ∧
    shorOutcome 32 1 7 (11, 3) = 0 ∧
    shorOutcome 32 1 7 (25, 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [shorOutcome_apply_of_one, ite_eq_right (by decide)]

/-- **Discrepancy 2 (`paper.md:46, 297, 337`)**: for the Python script's actual parameters
`P_IDX = 1, Q_IDX = 23` (`f(a, b) = a + 23b mod 32`):
1. `23 = 7⁻¹ ≠ 7` in `ZMod 32`;
2. the ideal marginal distribution is `1 / 32` iff `u = 7 * v` (i.e., `u - 7v = 0`), and `0`
   otherwise;
3. on every invertible outcome `(u, v)` of that ridge, `u * v⁻¹ = 7`, whereas the script's
   recovery formula `paperRecoverKey 32 u v = (-u) * v⁻¹` returns `25 = -7 ≠ 7`;
4. all three reported pairs `(1, 9)`, `(11, 3)`, and `(25, 1)` still have exact ideal
   measurement probability `0`. -/
theorem paper_code_qIdx_23_ridge_and_zero_prob :
    ((7 : ZMod 32) ≠ 23 ∧ (7 : ZMod 32) * 23 = 1) ∧
    (∀ u v : ZMod 32,
        shorOutcome 32 1 23 (u, v) = if u = 7 * v then (32 : ENNReal)⁻¹ else 0) ∧
    (∀ u v : ZMod 32, u = 7 * v → Nat.Coprime v.val 32 →
        u * v⁻¹ = 7 ∧ paperRecoverKey 32 u v = 25 ∧ paperRecoverKey 32 u v ≠ 7) ∧
    shorOutcome 32 1 23 (1, 9) = 0 ∧
    shorOutcome 32 1 23 (11, 3) = 0 ∧
    shorOutcome 32 1 23 (25, 1) = 0 := by
  have hiff : ∀ u v : ZMod 32, v = 23 * u ↔ u = 7 * v := fun u v ↦ by
    have h723 : (7 : ZMod 32) * 23 = 1 := by decide
    have h237 : (23 : ZMod 32) * 7 = 1 := by decide
    constructor <;> intro h
    · rw [h, ← mul_assoc, h723, one_mul]
    · rw [h, ← mul_assoc, h237, one_mul]
  have hout : ∀ u v : ZMod 32,
      shorOutcome 32 1 23 (u, v) = if u = 7 * v then (32 : ENNReal)⁻¹ else 0 := fun u v ↦ by
    rw [shorOutcome_apply_of_one, if_congr (hiff u v) rfl rfl]
    norm_num
  refine ⟨⟨by decide, by decide⟩, hout, ?_, ?_, ?_, ?_⟩
  · intro u v huv hv
    have huv_inv : u * v⁻¹ = 7 := by
      rw [huv, mul_assoc, ZMod.mul_inv_eq_gcd, hv.gcd_eq_one, Nat.cast_one, mul_one]
    have hpaper : paperRecoverKey 32 u v = 25 := by
      rw [paperRecoverKey_eq_neg_mul, huv_inv]
      decide
    exact ⟨huv_inv, hpaper, by rw [hpaper]; decide⟩
  · rw [hout, ite_eq_right (by decide)]
  · rw [hout, ite_eq_right (by decide)]
  · rw [hout, ite_eq_right (by decide)]

/-- **Companion oracle matching Step 9 & Step 10 (`paper.md:105-112`)**:
for the swapped-sign oracle `f_swap(a, b) = k * a - b mod N` (`pIdx = k, qIdx = -1`), the ideal
marginal distribution is `1 / N` precisely on `u + k * v = 0`, where `paperRecoverKey N u v`
equals `k` for every invertible `v`; for `N = 32, k = 7`, the three pairs `(1, 9)`, `(11, 3)`,
and `(25, 1)` each have exact probability `1 / 32`. -/
theorem paper_swapped_oracle_matches_step10 {N : ℕ} [NeZero N] (k : ZMod N) :
    (∀ u v : ZMod N,
        shorOutcome N k (-1) (u, v) = if u + k * v = 0 then (N : ENNReal)⁻¹ else 0) ∧
    (∀ u v : ZMod N, shorOutcome N k (-1) (u, v) ≠ 0 → Nat.Coprime v.val N →
        paperRecoverKey N u v = k) := by
  have hout : ∀ u v : ZMod N,
      shorOutcome N k (-1) (u, v) = if u + k * v = 0 then (N : ENNReal)⁻¹ else 0 := fun u v ↦ by
    rw [shorOutcome_apply_eq_sum_norm_sq]
    simp only [shorFinalState_apply_swap_neg]
    have hsq : ∀ p : ZMod N,
        ‖(if u + k * v = 0 then (N : ℂ)⁻¹ * stdAddChar ((-p) * v) else 0)‖ ^ 2 =
          if u + k * v = 0 then ((N : ℝ) ^ 2)⁻¹ else 0 := fun p ↦ by
      split_ifs
      · rw [norm_mul, stdAddChar_apply, Circle.norm_coe, mul_one, norm_inv, Complex.norm_natCast,
          inv_pow]
      · simp
    simp_rw [hsq]
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hNpos : 0 < N := NeZero.pos N
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    split_ifs
    · rw [show (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ by field_simp,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hNpos), ENNReal.ofReal_natCast]
    · simp
  refine ⟨hout, fun u v hne hv ↦ ?_⟩
  rw [hout] at hne
  have heq : u + k * v = 0 := by
    by_contra hnot
    exact hne (ite_eq_right hnot)
  exact paperRecoverKey_eq_of_add_mul_eq_zero N heq hv

/-- Specialization of `paper_swapped_oracle_matches_step10` at `N = 32, k = 7`:
`(1, 9)`, `(11, 3)`, and `(25, 1)` each occur with probability `1 / 32` and decode to `7`. -/
theorem paper_swapped_oracle_32_examples :
    shorOutcome 32 7 (-1) (1, 9) = (32 : ENNReal)⁻¹ ∧
    shorOutcome 32 7 (-1) (11, 3) = (32 : ENNReal)⁻¹ ∧
    shorOutcome 32 7 (-1) (25, 1) = (32 : ENNReal)⁻¹ := by
  have hout := (paper_swapped_oracle_matches_step10 (N := 32) 7).1
  refine ⟨?_, ?_, ?_⟩ <;> (rw [hout, ite_eq_left (by decide)]; norm_num)

end FormalizationNotesCounterexamples

end Papers.arxiv_2507_10592
