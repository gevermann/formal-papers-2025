module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Salleras, "Homomorphic
   Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains", arXiv:2511.17842,
   https://arxiv.org/abs/2511.17842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17842.Security
import Mathlib.Tactic.FinCases

/-!
# Concrete Elliptic Curve Witnesses and Sharpness Counterexample

Constructs unconditional, non-degenerate intended-domain witnesses for the Hault protocol
(`arXiv:2511.17842`) on genuine elliptic curves over finite prime fields:

1. **Positive full-lifecycle witness** on the prime-order elliptic curve `E_7 / F_7 : y^2 = x^3 + 3`
   (`q = 7`, prime subgroup order `r = 13`, bit-width `b = 2`, satisfying `2^(b+1) - 1 = 7 ≤ 13`),
   with explicit `RecoverableMap` covering all `2^2 = 4` residues modulo `4`, cyclic `r`-torsion
   (`HasUniquePrimeSubgroup`), sound and complete `ZKVerifier`, and a 3-party
   `addUser → deposit → transfer → forceTransfer → withdraw` execution trace jointly inhabiting all
   hypotheses of the main protocol and security theorems.
2. **Sharpness counterexample** on the prime-order elliptic curve
   `E_5 / F_5 : y^2 = x^3 + 3x + 3` (`q = 5`, `r = 5`, `b = 2`, where `2^b = 4 ≤ 5 < 7`),
   demonstrating an end-to-end `TransferCircuitSatisfies` witness that spends `w = 3` from a
   `v^old = 0` balance and produces a new balance `v^new = 2` (creating `5` units out of thin air
   via modular underflow when `r < 2^(b+1) - 1`).

## Main definitions

* `Papers.arxiv_2511_17842.witnessCurve`: elliptic curve `y^2 = x^3 + 3` over `ZMod 7`.
* `Papers.arxiv_2511_17842.counterexampleCurve`: elliptic curve `y^2 = x^3 + 3x + 3` over
  `ZMod 5`.

## Main results

* `Papers.arxiv_2511_17842.witness_full_lifecycle`: unconditional 3-party full-lifecycle
  non-vacuity theorem jointly inhabiting all protocol and security theorems on `E_7 / F_7`.
* `Papers.arxiv_2511_17842.underflow_circuit_counterexample`: unconditional elliptic-curve
  circuit counterexample on `E_5 / F_5` showing necessity of `2 ^ (b + 1) - 1 ≤ r`.
* `Papers.arxiv_2511_17842.zero_amount_replay_counterexample`: unconditional concrete replay
  counterexample on `E_7 / F_7` when `w = 0` and `rWHomA = 0`.
-/

public section

namespace Papers.arxiv_2511_17842

/-- The elliptic curve `E_7 : y^2 = x^3 + 3` over `F_7` (of prime order `13`). -/
def witnessCurve : WeierstrassCurve (ZMod 7) :=
  ⟨0, 0, 0, 0, 3⟩

/-- The elliptic curve `E_5 : y^2 = x^3 + 3x + 3` over `F_5` (of prime order `5`). -/
def counterexampleCurve : WeierstrassCurve (ZMod 5) :=
  ⟨0, 0, 0, 3, 3⟩

section ConcreteWitnesses

private theorem instPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem instPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem instPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

attribute [local instance] instPrime7 instPrime13 instPrime5

private lemma witnessCurve_isElliptic : witnessCurve.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  decide

attribute [local instance] witnessCurve_isElliptic

private def mkPt7 (x y : ZMod 7) (h : y ^ 2 = x ^ 3 + 3) : witnessCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk ((witnessCurve.toAffine.equation_iff x y).mpr (by
    simpa only [witnessCurve, zero_mul, add_zero] using h))

private lemma mkPt7_ne_zero {x y : ZMod 7} (h : y ^ 2 = x ^ 3 + 3) : mkPt7 x y h ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma lsb_mkPt7 (b : ℕ) {x y : ZMod 7} (h : y ^ 2 = x ^ 3 + 3) :
    lsb b (mkPt7 x y h) = y.val % 2 ^ b := by
  unfold mkPt7 WeierstrassCurve.Affine.Point.mk
  exact lsb_some b _

private lemma mkPt7_add_of_slope {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : ZMod 7}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + 3) (h₂ : y₂ ^ 2 = x₂ ^ 3 + 3) (h₃ : y₃ ^ 2 = x₃ ^ 3 + 3)
    (hne : ¬(x₁ = x₂ ∧ y₁ = -y₂))
    (hslope : witnessCurve.toAffine.slope x₁ x₂ y₁ y₂ = ℓ)
    (hx : ℓ ^ 2 - x₁ - x₂ = x₃)
    (hy : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    mkPt7 x₁ y₁ h₁ + mkPt7 x₂ y₂ h₂ = mkPt7 x₃ y₃ h₃ := by
  have hne' : ¬(x₁ = x₂ ∧ y₁ = witnessCurve.toAffine.negY x₂ y₂) := by
    simpa only [WeierstrassCurve.Affine.negY, witnessCurve, zero_mul, sub_zero] using hne
  unfold mkPt7 WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.add_some hne']
  simp only [WeierstrassCurve.Affine.Point.some.injEq, hslope]
  have hx' : witnessCurve.toAffine.addX x₁ x₂ ℓ = x₃ := by
    simpa only [WeierstrassCurve.Affine.addX, witnessCurve, zero_mul, add_zero, sub_zero] using hx
  refine ⟨hx', ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx']
  simpa only [WeierstrassCurve.Affine.negY, witnessCurve, zero_mul, sub_zero] using hy

private lemma mkPt7_add_of_X_ne {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : ZMod 7}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + 3) (h₂ : y₂ ^ 2 = x₂ ^ 3 + 3) (h₃ : y₃ ^ 2 = x₃ ^ 3 + 3)
    (hxne : x₁ ≠ x₂) (hdenom : x₁ - x₂ ≠ 0) (hnum : y₁ - y₂ = ℓ * (x₁ - x₂))
    (hx : ℓ ^ 2 - x₁ - x₂ = x₃) (hy : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    mkPt7 x₁ y₁ h₁ + mkPt7 x₂ y₂ h₂ = mkPt7 x₃ y₃ h₃ := by
  refine mkPt7_add_of_slope h₁ h₂ h₃ (fun h ↦ hxne h.1) ?_ hx hy
  rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, div_eq_iff hdenom]
  exact hnum

private lemma mkPt7_double {x₁ y₁ x₃ y₃ ℓ : ZMod 7}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + 3) (h₃ : y₃ ^ 2 = x₃ ^ 3 + 3)
    (hyne : y₁ ≠ -y₁) (hdenom : y₁ - (-y₁) ≠ 0) (hnum : 3 * x₁ ^ 2 = ℓ * (y₁ - (-y₁)))
    (hx : ℓ ^ 2 - x₁ - x₁ = x₃) (hy : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    mkPt7 x₁ y₁ h₁ + mkPt7 x₁ y₁ h₁ = mkPt7 x₃ y₃ h₃ := by
  refine mkPt7_add_of_slope h₁ h₁ h₃ (fun h ↦ hyne h.2) ?_ hx hy
  have hyne' : y₁ ≠ witnessCurve.toAffine.negY x₁ y₁ := by
    simpa only [WeierstrassCurve.Affine.negY, witnessCurve, zero_mul, sub_zero] using hyne
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne']
  simp only [WeierstrassCurve.Affine.negY, witnessCurve, mul_zero, zero_mul, add_zero, sub_zero]
  rw [div_eq_iff hdenom]
  exact hnum

private lemma mkPt7_neg {x y : ZMod 7}
    (h₁ : y ^ 2 = x ^ 3 + 3) (h₂ : (-y) ^ 2 = x ^ 3 + 3) :
    -mkPt7 x y h₁ = mkPt7 x (-y) h₂ := by
  unfold mkPt7 WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
  change -y - 0 * x - 0 = -y
  ring

private def g7 : witnessCurve.toAffine.Point := mkPt7 1 2 (by decide)
private def g7_2 : witnessCurve.toAffine.Point := mkPt7 6 3 (by decide)
private def g7_3 : witnessCurve.toAffine.Point := mkPt7 2 2 (by decide)
private def g7_4 : witnessCurve.toAffine.Point := mkPt7 4 5 (by decide)
private def g7_5 : witnessCurve.toAffine.Point := mkPt7 3 3 (by decide)
private def g7_6 : witnessCurve.toAffine.Point := mkPt7 5 3 (by decide)
private def g7_7 : witnessCurve.toAffine.Point := mkPt7 5 4 (by decide)

private lemma two_smul_g7 : (2 : ℕ) • g7 = g7_2 := by
  rw [two_nsmul]
  exact mkPt7_double (ℓ := 6) _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma three_smul_g7 : (3 : ℕ) • g7 = g7_3 := by
  have h : (3 : ℕ) • g7 = (2 : ℕ) • g7 + g7 := by rw [succ_nsmul]
  rw [h, two_smul_g7]
  exact mkPt7_add_of_X_ne (ℓ := 3) _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma four_smul_g7 : (4 : ℕ) • g7 = g7_4 := by
  have h : (4 : ℕ) • g7 = (3 : ℕ) • g7 + g7 := by rw [succ_nsmul]
  rw [h, three_smul_g7]
  exact mkPt7_add_of_X_ne (ℓ := 0) _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma five_smul_g7 : (5 : ℕ) • g7 = g7_5 := by
  have h : (5 : ℕ) • g7 = (4 : ℕ) • g7 + g7 := by rw [succ_nsmul]
  rw [h, four_smul_g7]
  exact mkPt7_add_of_X_ne (ℓ := 1) _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma six_smul_g7 : (6 : ℕ) • g7 = g7_6 := by
  have h : (6 : ℕ) • g7 = (3 : ℕ) • g7 + (3 : ℕ) • g7 := by rw [← add_nsmul]
  rw [h, three_smul_g7]
  exact mkPt7_double (ℓ := 3) _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma seven_smul_g7 : (7 : ℕ) • g7 = g7_7 := by
  have h : (7 : ℕ) • g7 = (6 : ℕ) • g7 + g7 := by rw [succ_nsmul]
  rw [h, six_smul_g7]
  exact mkPt7_add_of_X_ne (ℓ := 2) _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g7_7_eq_neg_g7_6 : g7_7 = -g7_6 :=
  (mkPt7_neg (x := (5 : ZMod 7)) (y := (3 : ZMod 7)) (by decide) (by decide)).symm

private lemma thirteen_smul_g7 : (13 : ℕ) • g7 = 0 := by
  have h : (13 : ℕ) • g7 = (7 : ℕ) • g7 + (6 : ℕ) • g7 := by rw [← add_nsmul]
  rw [h, seven_smul_g7, six_smul_g7, g7_7_eq_neg_g7_6, neg_add_cancel]

private def witnessSubgroup : EllipticSubgroup 7 13 where
  curve := witnessCurve
  isElliptic := witnessCurve_isElliptic
  gen := g7
  gen_ne_zero := mkPt7_ne_zero _
  order_smul_gen := thirteen_smul_g7

private lemma witnessSubgroup_hasUniquePrimeSubgroup :
    witnessSubgroup.HasUniquePrimeSubgroup := by
  rw [EllipticSubgroup.hasUniquePrimeSubgroup_iff]
  intro P _
  cases P with
  | zero => exact witnessSubgroup.subgroup.zero_mem
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + 3 := by
      have h1 := (witnessCurve.toAffine.equation_iff x y).mp h.1
      simpa only [witnessCurve, zero_mul, add_zero] using h1
    have hmem_of_eq : ∀ k : ℤ,
        k • g7 = WeierstrassCurve.Affine.Point.some x y h →
        WeierstrassCurve.Affine.Point.some x y h ∈ witnessSubgroup.subgroup := fun k hk ↦
      (witnessSubgroup.mem_subgroup_iff _).mpr ⟨k, hk⟩
    fin_cases x <;> fin_cases y
    all_goals first
      | (exfalso; revert heq; decide)
      | (exact hmem_of_eq 1 (by rw [one_zsmul]; rfl))
      | (exact hmem_of_eq (-1) (by
          rw [neg_one_zsmul]; exact mkPt7_neg (x := (1 : ZMod 7)) (y := (2 : ZMod 7))
            (by decide) (by decide)))
      | (exact hmem_of_eq 2 (by
          have h2 : (2 : ℤ) • g7 = (2 : ℕ) • g7 := natCast_zsmul g7 2
          rw [h2, two_smul_g7]; rfl))
      | (exact hmem_of_eq (-2) (by
          have h2 : (-2 : ℤ) • g7 = -((2 : ℕ) • g7) := by
            rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, neg_zsmul, natCast_zsmul]
          rw [h2, two_smul_g7]
          exact mkPt7_neg (x := (6 : ZMod 7)) (y := (3 : ZMod 7)) (by decide) (by decide)))
      | (exact hmem_of_eq 3 (by
          have h3 : (3 : ℤ) • g7 = (3 : ℕ) • g7 := natCast_zsmul g7 3
          rw [h3, three_smul_g7]; rfl))
      | (exact hmem_of_eq (-3) (by
          have h3 : (-3 : ℤ) • g7 = -((3 : ℕ) • g7) := by
            rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, neg_zsmul, natCast_zsmul]
          rw [h3, three_smul_g7]
          exact mkPt7_neg (x := (2 : ZMod 7)) (y := (2 : ZMod 7)) (by decide) (by decide)))
      | (exact hmem_of_eq 4 (by
          have h4 : (4 : ℤ) • g7 = (4 : ℕ) • g7 := natCast_zsmul g7 4
          rw [h4, four_smul_g7]; rfl))
      | (exact hmem_of_eq (-4) (by
          have h4 : (-4 : ℤ) • g7 = -((4 : ℕ) • g7) := by
            rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, neg_zsmul, natCast_zsmul]
          rw [h4, four_smul_g7]
          exact mkPt7_neg (x := (4 : ZMod 7)) (y := (5 : ZMod 7)) (by decide) (by decide)))
      | (exact hmem_of_eq 5 (by
          have h5 : (5 : ℤ) • g7 = (5 : ℕ) • g7 := natCast_zsmul g7 5
          rw [h5, five_smul_g7]; rfl))
      | (exact hmem_of_eq (-5) (by
          have h5 : (-5 : ℤ) • g7 = -((5 : ℕ) • g7) := by
            rw [show (-5 : ℤ) = -(5 : ℕ) from rfl, neg_zsmul, natCast_zsmul]
          rw [h5, five_smul_g7]
          exact mkPt7_neg (x := (3 : ZMod 7)) (y := (3 : ZMod 7)) (by decide) (by decide)))
      | (exact hmem_of_eq 6 (by
          have h6 : (6 : ℤ) • g7 = (6 : ℕ) • g7 := natCast_zsmul g7 6
          rw [h6, six_smul_g7]; rfl))
      | (exact hmem_of_eq (-6) (by
          have h6 : (-6 : ℤ) • g7 = -((6 : ℕ) • g7) := by
            rw [show (-6 : ℤ) = -(6 : ℕ) from rfl, neg_zsmul, natCast_zsmul]
          rw [h6, six_smul_g7]
          exact mkPt7_neg (x := (5 : ZMod 7)) (y := (3 : ZMod 7)) (by decide) (by decide)))

private def witnessRecoverableMap : RecoverableMap witnessSubgroup 2 :=
  let G := witnessSubgroup.genPoint
  { toFun := fun v ↦ match v.val with
      | 0 => -((2 : ℕ) • G)
      | 1 => -G
      | 2 => G
      | _ => (2 : ℕ) • G
    ne_zero := by
      intro v
      fin_cases v
      · intro h
        have hval := congrArg SubgroupPoint.val h
        simp only [G, SubgroupPoint.neg_val, SubgroupPoint.nsmul_val, EllipticSubgroup.genPoint_val,
          SubgroupPoint.zero_val] at hval
        change -((2 : ℕ) • g7) = 0 at hval
        rw [two_smul_g7, g7_2, mkPt7_neg (x := (6 : ZMod 7)) (y := (3 : ZMod 7))
          (by decide) (by decide)] at hval
        exact mkPt7_ne_zero _ hval
      · intro h
        have hval := congrArg SubgroupPoint.val h
        simp only [G, SubgroupPoint.neg_val, EllipticSubgroup.genPoint_val,
          SubgroupPoint.zero_val] at hval
        change -g7 = 0 at hval
        rw [g7, mkPt7_neg (x := (1 : ZMod 7)) (y := (2 : ZMod 7)) (by decide) (by decide)] at hval
        exact mkPt7_ne_zero _ hval
      · exact witnessSubgroup.genPoint_ne_zero
      · intro h
        have hval := congrArg SubgroupPoint.val h
        simp only [G, SubgroupPoint.nsmul_val, EllipticSubgroup.genPoint_val,
          SubgroupPoint.zero_val] at hval
        change (2 : ℕ) • g7 = 0 at hval
        rw [two_smul_g7, g7_2] at hval
        exact mkPt7_ne_zero _ hval
    lsb_eq := by
      intro v
      fin_cases v
      · change lsb 2 (-((2 : ℕ) • G)).val = 0
        have hv : (-((2 : ℕ) • G)).val = -((2 : ℕ) • g7) := by
          rw [SubgroupPoint.neg_val, SubgroupPoint.nsmul_val, EllipticSubgroup.genPoint_val]; rfl
        rw [hv, two_smul_g7, g7_2, mkPt7_neg (x := (6 : ZMod 7)) (y := (3 : ZMod 7))
          (by decide) (by decide)]
        change lsb 2 (mkPt7 6 (-3) _) = 0
        rw [lsb_mkPt7]
        decide
      · change lsb 2 (-G).val = 1
        have hv : (-G).val = -g7 := by
          rw [SubgroupPoint.neg_val, EllipticSubgroup.genPoint_val]; rfl
        rw [hv, g7, mkPt7_neg (x := (1 : ZMod 7)) (y := (2 : ZMod 7)) (by decide) (by decide)]
        change lsb 2 (mkPt7 1 (-2) _) = 1
        rw [lsb_mkPt7]
        decide
      · change lsb 2 G.val = 2
        have hv : G.val = g7 := by rw [EllipticSubgroup.genPoint_val]; rfl
        rw [hv, g7]
        change lsb 2 (mkPt7 1 2 _) = 2
        rw [lsb_mkPt7]
        decide
      · change lsb 2 ((2 : ℕ) • G).val = 3
        have hv : ((2 : ℕ) • G).val = (2 : ℕ) • g7 := by
          rw [SubgroupPoint.nsmul_val, EllipticSubgroup.genPoint_val]; rfl
        rw [hv, two_smul_g7, g7_2]
        change lsb 2 (mkPt7 6 3 _) = 3
        rw [lsb_mkPt7]
        decide }

private def witnessVerifier : ZKVerifier witnessSubgroup (PrivateInputs witnessSubgroup) where
  accepted := { p | TransferCircuitSatisfies witnessSubgroup 2 p.1 p.2 }

private lemma witnessVerifier_verify_iff (pi : PublicInputs witnessSubgroup)
    (wit : PrivateInputs witnessSubgroup) :
    witnessVerifier.verify pi wit ↔ TransferCircuitSatisfies witnessSubgroup 2 pi wit :=
  ZKVerifier.verify_iff witnessVerifier pi wit

private lemma witnessVerifier_isSound : witnessVerifier.IsSound 2 :=
  (ZKVerifier.isSound_iff ..).mpr fun pi wit h ↦
    ⟨wit, (witnessVerifier_verify_iff pi wit).mp h⟩

private lemma witnessVerifier_isComplete : witnessVerifier.IsComplete 2 (fun _ wit ↦ wit) :=
  (ZKVerifier.isComplete_iff ..).mpr fun pi wit h ↦
    (witnessVerifier_verify_iff pi wit).mpr h

/-- **Unconditional Joint Non-Vacuity Theorem (Full 3-Party Lifecycle on `E_7 / F_7`)**:
inhabits all hypotheses of `initialState_valid`, `addUser_preserves_valid`,
`deposit_preserves_valid`, `transfer_preserves_valid`, `forceTransfer_preserves_valid`,
`withdraw_preserves_valid`, `trace_preserves_valid`, `trace_native_backed`,
`security_double_spend_replay_rejected`, and `security_non_malleability_WEncB` simultaneously on
the concrete prime-order elliptic curve `y^2 = x^3 + 3` over `F_7` (`r = 13`, `b = 2`), with
three distinct participants (`0` = Owner/Alice, `1` = Bob, `2` = Auditor) and distinct nonzero
secret keys (`3`, `5`, `7 : ZMod 13`), executing
`addUser → deposit(3) → transfer(2) → forceTransfer(2) → withdraw(1)`. -/
theorem witness_full_lifecycle :
    ∃ (hp7 : Fact (Nat.Prime 7)) (hp13 : Fact (Nat.Prime 13))
      (S : @EllipticSubgroup 7 13 hp7 hp13),
      S.curve = witnessCurve ∧
      S.HasUniquePrimeSubgroup ∧
      2 ^ (2 + 1) - 1 ≤ 13 ∧
      ∃ (V : @ZKVerifier 7 13 hp7 hp13 S (PrivateInputs S))
        (rm : @RecoverableMap 7 13 hp7 hp13 S 2)
        (acts : List (@VaultAction 7 13 hp7 hp13 S (Fin 3) (PrivateInputs S)))
        (stFinal : @VaultState 7 13 hp7 hp13 S (Fin 3)),
        let keys : Fin 3 → ZMod 13 := ![3, 5, 7]
        let skD : ZMod 13 := 7
        let st0 := @initialState 7 13 hp7 hp13 S (Fin 3) _ 0 2
          (@publicKey 7 13 hp7 hp13 S (keys 0)) (@publicKey 7 13 hp7 hp13 S skD)
        V.IsSound 2 ∧
        V.IsComplete 2 (fun _ wit ↦ wit) ∧
        acts.length = 5 ∧
        @VaultTrace 7 13 hp7 hp13 S (Fin 3) _ (PrivateInputs S) V 2 keys st0 acts stFinal ∧
        stFinal.Valid 2 keys skD ∧
        stFinal.NativeBacked ∧
        stFinal.totalSupply = 2 ∧
        stFinal.lockedNative = 2 ∧
        stFinal.userBalance 2 keys 0 = 2 ∧
        stFinal.userBalance 2 keys 1 = 0 ∧
        stFinal.auditBalance 2 skD 0 = 2 ∧
        stFinal.auditBalance 2 skD 1 = 0 ∧
        rm.apply 0 (by decide) ≠ rm.apply 1 (by decide) := by
  refine ⟨instPrime7, instPrime13, witnessSubgroup, rfl, witnessSubgroup_hasUniquePrimeSubgroup,
    by decide, witnessVerifier, witnessRecoverableMap, ?_⟩
  let keys : Fin 3 → ZMod 13 := ![3, 5, 7]
  let skD : ZMod 13 := 7
  let st0 : VaultState witnessSubgroup (Fin 3) :=
    initialState (0 : Fin 3) (2 : Fin 3) (publicKey witnessSubgroup (keys 0))
      (publicKey witnessSubgroup skD)
  have hr : 2 ^ (2 + 1) - 1 ≤ 13 := by decide
  have hsound := witnessVerifier_isSound
  have hcomp := witnessVerifier_isComplete
  have hinit := initialState_valid (S := witnessSubgroup) 2 keys skD (0 : Fin 3) (2 : Fin 3)
  -- Step 1: Owner (0) adds Bob (1) to the allowlist.
  have haddG : AddUserGuard st0 0 1 :=
    (addUserGuard_iff ..).mpr
      ⟨(initialState_owner ..).symm, initialState_allowlist_of_ne _ _ _ _ (by decide)⟩
  let st1 := addUserNext st0 1 (publicKey witnessSubgroup (keys 1))
  have hown1_eq : st1.owner = 0 := by rw [addUserNext_owner, initialState_owner]
  have haddStep : VaultStep witnessVerifier 2 keys st0
      (.addUser 0 1 (publicKey witnessSubgroup (keys 1))) st1 := .addUser haddG
  have hval1 := (addUser_preserves_valid hinit.1 haddG).1
  have hback1 := (addUser_preserves_valid hinit.1 haddG).2 hinit.2
  -- Step 2: Owner (0) deposits 3 native units to Alice (0).
  let randDep : EncryptionRandomness 13 := ⟨0, 2, 3, 4, 5, 6, 7, 8⟩
  have hallowA0 : st0.IsAllowed 0 (publicKey witnessSubgroup (keys 0)) :=
    (VaultState.isAllowed_iff ..).mpr (initialState_allowlist_self ..)
  have hallowA1 : st1.IsAllowed 0 (publicKey witnessSubgroup (keys 0)) :=
    addUserNext_isAllowed_of_ne st0 _ _ (by decide) hallowA0
  have howner1 : st1.HasKey st1.owner (publicKey witnessSubgroup (keys st1.owner)) := by
    rw [hown1_eq]
    exact hallowA1.hasKey
  have hallowB1 : st1.IsAllowed 1 (publicKey witnessSubgroup (keys 1)) :=
    addUserNext_isAllowed_self st0 1 (publicKey witnessSubgroup (keys 1))
  let VOldDep := enc witnessSubgroup (publicKey witnessSubgroup (keys st1.owner))
    (mapHomomorphic witnessSubgroup (3 : ZMod 13)) 1
  let piDep := honestTransferPublicInputs witnessRecoverableMap (keys st1.owner)
    (publicKey witnessSubgroup (keys 0)) st1.auditorPK VOldDep 3 3 (by decide) le_rfl randDep
  let witDep := honestTransferPrivateInputs witnessRecoverableMap (keys st1.owner) 3 3
    (by decide) le_rfl randDep
  have hdepG : DepositGuard witnessVerifier 2 st1 0 0 3 piDep witDep := by
    have h := deposit_completeness hcomp witnessRecoverableMap howner1 hallowA1 (w := 3) (by decide)
      1 randDep rfl
    exact depositGuard_iff.mpr ⟨{ h.mintGuard with caller_owner := hown1_eq.symm }, h.msgValue_eq⟩
  let st2 := depositNext 2 st1 0 3 piDep
  have hcapDep : st1.totalSupply + 3 < 13 := by
    rw [addUserNext_totalSupply, initialState_totalSupply]
    decide
  have hdepStep : VaultStep witnessVerifier 2 keys st1 (.deposit 0 0 3 piDep witDep) st2 :=
    .deposit hdepG hcapDep
  have hdepRes := deposit_preserves_valid hsound hval1 hdepG hcapDep
  have hval2 := hdepRes.1
  have hback2 := hdepRes.2.1 hback1
  have hbalA2 : st2.userBalance 2 keys 0 = 3 := by
    have hmint := mint_preserves_valid hsound hval1 hdepG.mintGuard (hdepG.msgValue_eq ▸ hcapDep)
    have hbal0 : st1.userBalance 2 keys 0 = 0 := by
      rw [VaultState.userBalance_eq, addUserNext_notes, initialState_notes, aggregatePlaintext_nil]
    rw [depositNext_userBalance, hmint.2.2.1, hbal0, zero_add, ← hdepG.msgValue_eq]
  have hbalB2 : st2.userBalance 2 keys 1 = 0 := by
    have hmint := mint_preserves_valid hsound hval1 hdepG.mintGuard (hdepG.msgValue_eq ▸ hcapDep)
    rw [depositNext_userBalance, hmint.2.2.2 1 (by decide), VaultState.userBalance_eq,
      addUserNext_notes, initialState_notes, aggregatePlaintext_nil]
  -- Step 3: Alice (0) transfers 2 units to Bob (1) via Protocol 1.
  let randTr : EncryptionRandomness 13 := ⟨1, 2, 3, 4, 5, 6, 7, 8⟩
  have hallowA2 : st2.IsAllowed 0 (publicKey witnessSubgroup (keys 0)) :=
    (depositNext_isAllowed ..).mpr hallowA1
  have hallowB2 : st2.IsAllowed 1 (publicKey witnessSubgroup (keys 1)) :=
    (depositNext_isAllowed ..).mpr hallowB1
  have hvOldA2 : st2.userBalance 2 keys 0 < 2 ^ 2 := by rw [hbalA2]; decide
  have hw2 : 2 ≤ st2.userBalance 2 keys 0 := by rw [hbalA2]; decide
  let VOldTr := aggregateHomomorphic witnessSubgroup (st2.notes 0)
  let piTr := honestTransferPublicInputs witnessRecoverableMap (keys 0)
    (publicKey witnessSubgroup (keys 1)) st2.auditorPK VOldTr (st2.userBalance 2 keys 0) 2
    hvOldA2 hw2 randTr
  let witTr := honestTransferPrivateInputs witnessRecoverableMap (keys 0)
    (st2.userBalance 2 keys 0) 2 hvOldA2 hw2 randTr
  have htrG : TransferGuard witnessVerifier st2 0 1 piTr witTr :=
    transfer_completeness hcomp hval2 witnessRecoverableMap hallowA2 hallowB2 hvOldA2 hw2 randTr
  let st3 := transferNext st2 0 1 piTr
  have htrStep : VaultStep witnessVerifier 2 keys st2 (.transfer 0 1 piTr witTr) st3 :=
    .transfer htrG
  have htrRes := transfer_preserves_valid hsound hr hval2 htrG
  have hval3 := htrRes.1
  have hback3 := htrRes.2.1 hback2
  have htr_w : TransferCircuitSatisfies.transferAmount witTr 2 = 2 := by
    rw [TransferCircuitSatisfies.transferAmount_eq, honestTransferPrivateInputs_wRec]
    exact witnessRecoverableMap.lsb_apply 2 _
  have htrSat : TransferCircuitSatisfies witnessSubgroup 2 piTr witTr :=
    (witnessVerifier_verify_iff piTr witTr).mp htrG.proof_valid
  have hbalA3 : st3.userBalance 2 keys 0 = 1 := by
    have hnoteA : piTr.senderNewNote.IsConsistent witnessSubgroup 2 (keys 0)
        (TransferCircuitSatisfies.newBalance witTr 2) := by
      have h := htrSat.senderNewNote_isConsistent
      rwa [honestTransferPrivateInputs_skA] at h
    have hnew : TransferCircuitSatisfies.newBalance witTr 2 = 1 := by
      rw [TransferCircuitSatisfies.newBalance_eq, honestTransferPrivateInputs_vRecNew,
        witnessRecoverableMap.lsb_apply, hbalA2]
    rw [VaultState.userBalance_eq, transferNext_notes_sender_of_ne st2 piTr (by decide),
      aggregatePlaintext_singleton, hnoteA.plaintextValue_eq, hnew]
  have hbalB3 : st3.userBalance 2 keys 1 = 2 := by
    have hnoteB : piTr.recipientNote.IsConsistent witnessSubgroup 2 (keys 1) 2 := by
      have h := htrSat.recipientNote_isConsistent (honestTransferPublicInputs_pkB ..)
      rwa [htr_w] at h
    rw [VaultState.userBalance_eq, transferNext_notes_recipient_of_ne st2 piTr (by decide),
      aggregatePlaintext_append, aggregatePlaintext_singleton, hnoteB.plaintextValue_eq,
      ← VaultState.userBalance_eq, hbalB2, zero_add]
  have _hNoReplay : ¬ TransferGuard witnessVerifier st3 0 1 piTr witTr :=
    security_double_spend_replay_rejected hr (by decide) htrSat
      (Or.inl (by rw [htr_w]; decide))
  let shiftedWEncB :=
    piTr.WEncB + enc witnessSubgroup piTr.pkB (mapHomomorphic witnessSubgroup (1 : ZMod 13)) 4
  have _hNoMall : ¬ witnessVerifier.verify { piTr with WEncB := shiftedWEncB } witTr :=
    security_non_malleability_WEncB hsound htrSat (honestTransferPublicInputs_pkB ..)
      (by decide) witTr
  -- Step 4: Auditor (2) force-transfers Bob's full balance (2) back to Alice (0).
  let randFT : EncryptionRandomness 13 := ⟨1, 2, 3, 4, 0, 6, 7, 8⟩
  have hallowA3 : st3.IsAllowed 0 (publicKey witnessSubgroup (keys 0)) :=
    (transferNext_isAllowed ..).mpr hallowA2
  have hallowB3 : st3.IsAllowed 1 (publicKey witnessSubgroup (keys 1)) :=
    (transferNext_isAllowed ..).mpr hallowB2
  have hregB3 : (1 : Fin 3) ∈ st3.registered :=
    (hval3.registered_and_key_of_hasKey hallowB3.hasKey).1
  have hvOldB3 : st3.userBalance 2 keys 1 < 2 ^ 2 := by rw [hbalB3]; decide
  let VOldFT := aggregateHomomorphic witnessSubgroup (st3.auditNotes 1)
  let piFT := honestTransferPublicInputs witnessRecoverableMap skD
    (publicKey witnessSubgroup (keys 0)) (publicKey witnessSubgroup skD) VOldFT
    (st3.userBalance 2 keys 1) (st3.userBalance 2 keys 1) hvOldB3 le_rfl randFT
  let witFT := honestTransferPrivateInputs witnessRecoverableMap skD
    (st3.userBalance 2 keys 1) (st3.userBalance 2 keys 1) hvOldB3 le_rfl randFT
  have haud3 : st3.auditor = 2 := by
    rw [transferNext_auditor, depositNext_auditor, addUserNext_auditor, initialState_auditor]
  have hftG : ForceTransferGuard witnessVerifier 2 st3 2 1 0 piFT witFT := by
    have h := forceTransfer_completeness hcomp hval3 witnessRecoverableMap hregB3 hallowA3 hvOldB3
      randFT rfl
    rwa [haud3] at h
  let st4 := forceTransferNext st3 1 0 piFT
  have hftStep : VaultStep witnessVerifier 2 keys st3 (.forceTransfer 2 1 0 piFT witFT) st4 :=
    .forceTransfer hftG
  have hftRes := forceTransfer_preserves_valid hsound hr hval3 hftG
  have hval4 := hftRes.1
  have hback4 := hftRes.2.1 hback3
  have hbalB4 : st4.userBalance 2 keys 1 = 0 := (hftRes.2.2.1 (by decide)).1
  have hbalA4 : st4.userBalance 2 keys 0 = 3 := by
    rw [(hftRes.2.2.1 (by decide)).2, hbalA3, hbalB3]
  -- Step 5: Owner (0) withdraws 1 native unit.
  let randW : EncryptionRandomness 13 := ⟨0, 2, 3, 4, 5, 6, 7, 8⟩
  have hown4_eq : st4.owner = 0 := by
    rw [forceTransferNext_owner, transferNext_owner, depositNext_owner, addUserNext_owner,
      initialState_owner]
  have howner4 : st4.HasKey st4.owner (publicKey witnessSubgroup (keys st4.owner)) := by
    rw [hown4_eq]
    exact (forceTransferNext_hasKey ..).mpr ((transferNext_hasKey ..).mpr
      ((depositNext_hasKey ..).mpr hallowA1.hasKey))
  have hvOldA4 : st4.userBalance 2 keys st4.owner < 2 ^ 2 := by rw [hown4_eq, hbalA4]; decide
  have hw4 : 1 ≤ st4.userBalance 2 keys st4.owner := by rw [hown4_eq, hbalA4]; decide
  have hsup4 : st4.totalSupply = 3 := by
    rw [forceTransferNext_totalSupply, transferNext_totalSupply, hdepRes.2.2.1,
      addUserNext_totalSupply, initialState_totalSupply]
  have hlock4 : st4.lockedNative = 3 := by
    rw [forceTransferNext_lockedNative, transferNext_lockedNative, hdepRes.2.2.2,
      addUserNext_lockedNative, initialState_lockedNative]
  let VOldW := aggregateHomomorphic witnessSubgroup (st4.notes st4.owner)
  let piW := honestTransferPublicInputs witnessRecoverableMap (keys st4.owner)
    (publicKey witnessSubgroup (keys 1)) st4.auditorPK VOldW
    (st4.userBalance 2 keys st4.owner) 1 hvOldA4 hw4 randW
  let witW := honestTransferPrivateInputs witnessRecoverableMap (keys st4.owner)
    (st4.userBalance 2 keys st4.owner) 1 hvOldA4 hw4 randW
  have hwG := withdraw_completeness hcomp hval4 witnessRecoverableMap
    (publicKey witnessSubgroup (keys 1)) howner4 hvOldA4 hw4
    (by rw [hlock4]; decide) randW rfl
  have hwG' : WithdrawGuard witnessVerifier 2 st4 0 piW witW ∧ lsb 2 piW.wEncB.2.val = 1 :=
    ⟨{ hwG.1 with caller_owner := hown4_eq.symm }, hwG.2⟩
  let st5 := withdrawNext 2 st4 piW
  have hwStep : VaultStep witnessVerifier 2 keys st4 (.withdraw 0 piW witW) st5 :=
    .withdraw hwG'.1
  have hwRes := withdraw_preserves_valid hsound hr hval4 hwG'.1
  have hval5 := hwRes.1
  have hback5 := hwRes.2.1 hback4
  have hbalA5 : st5.userBalance 2 keys 0 = 2 := by
    have h := hwRes.2.2.2.1
    rw [hown4_eq, hwG'.2, hbalA4] at h
    exact h
  have hbalB5 : st5.userBalance 2 keys 1 = 0 := by
    rw [VaultState.userBalance_eq, withdrawNext_notes_of_ne 2 st4 piW (by rw [hown4_eq]; decide),
      ← VaultState.userBalance_eq]
    exact hbalB4
  have hsup5 : st5.totalSupply = 2 := by rw [hwRes.2.2.2.2.1, hwG'.2, hsup4]
  have hlock5 : st5.lockedNative = 2 := by rw [hwRes.2.2.2.2.2, hwG'.2, hlock4]
  have hrmNe : witnessRecoverableMap.apply 0 (by decide) ≠
      witnessRecoverableMap.apply 1 (by decide) := by
    intro h
    have hlsb := congrArg (fun p : SubgroupPoint witnessSubgroup ↦ lsb 2 p.val) h
    rw [witnessRecoverableMap.lsb_apply, witnessRecoverableMap.lsb_apply] at hlsb
    exact absurd hlsb (by decide)
  refine ⟨[ .addUser 0 1 (publicKey witnessSubgroup (keys 1)),
            .deposit 0 0 3 piDep witDep,
            .transfer 0 1 piTr witTr,
            .forceTransfer 2 1 0 piFT witFT,
            .withdraw 0 piW witW ], st5, hsound, hcomp, rfl, ?_, hval5, hback5, hsup5, hlock5,
          hbalA5, hbalB5, by rw [hval5.audit_eq_user 0, hbalA5],
          by rw [hval5.audit_eq_user 1, hbalB5], hrmNe⟩
  exact .cons haddStep (.cons hdepStep (.cons htrStep (.cons hftStep (.cons hwStep (.nil st5)))))

/-! ### Sharpness Counterexample on `E_5 / F_5 : y^2 = x^3 + 3x + 3` (`r = 5`, `b = 2`) -/

private lemma counterexampleCurve_isElliptic : counterexampleCurve.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  decide

attribute [local instance] counterexampleCurve_isElliptic

private def mkPt5 (x y : ZMod 5) (h : y ^ 2 = x ^ 3 + 3 * x + 3) :
    counterexampleCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk ((counterexampleCurve.toAffine.equation_iff x y).mpr (by
    simpa only [counterexampleCurve, zero_mul, add_zero] using h))

private lemma mkPt5_ne_zero {x y : ZMod 5} (h : y ^ 2 = x ^ 3 + 3 * x + 3) :
    mkPt5 x y h ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma lsb_mkPt5 (b : ℕ) {x y : ZMod 5} (h : y ^ 2 = x ^ 3 + 3 * x + 3) :
    lsb b (mkPt5 x y h) = y.val % 2 ^ b := by
  unfold mkPt5 WeierstrassCurve.Affine.Point.mk
  exact lsb_some b _

private lemma mkPt5_add_of_slope {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : ZMod 5}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + 3 * x₁ + 3) (h₂ : y₂ ^ 2 = x₂ ^ 3 + 3 * x₂ + 3)
    (h₃ : y₃ ^ 2 = x₃ ^ 3 + 3 * x₃ + 3)
    (hne : ¬(x₁ = x₂ ∧ y₁ = -y₂))
    (hslope : counterexampleCurve.toAffine.slope x₁ x₂ y₁ y₂ = ℓ)
    (hx : ℓ ^ 2 - x₁ - x₂ = x₃)
    (hy : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    mkPt5 x₁ y₁ h₁ + mkPt5 x₂ y₂ h₂ = mkPt5 x₃ y₃ h₃ := by
  have hne' : ¬(x₁ = x₂ ∧ y₁ = counterexampleCurve.toAffine.negY x₂ y₂) := by
    simpa only [WeierstrassCurve.Affine.negY, counterexampleCurve, zero_mul, sub_zero] using hne
  unfold mkPt5 WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.add_some hne']
  simp only [WeierstrassCurve.Affine.Point.some.injEq, hslope]
  have hx' : counterexampleCurve.toAffine.addX x₁ x₂ ℓ = x₃ := by
    simpa only [WeierstrassCurve.Affine.addX, counterexampleCurve, zero_mul, add_zero,
      sub_zero] using hx
  refine ⟨hx', ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx']
  simpa only [WeierstrassCurve.Affine.negY, counterexampleCurve, zero_mul, sub_zero] using hy

private lemma mkPt5_add_of_X_ne {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : ZMod 5}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + 3 * x₁ + 3) (h₂ : y₂ ^ 2 = x₂ ^ 3 + 3 * x₂ + 3)
    (h₃ : y₃ ^ 2 = x₃ ^ 3 + 3 * x₃ + 3)
    (hxne : x₁ ≠ x₂) (hdenom : x₁ - x₂ ≠ 0) (hnum : y₁ - y₂ = ℓ * (x₁ - x₂))
    (hx : ℓ ^ 2 - x₁ - x₂ = x₃) (hy : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    mkPt5 x₁ y₁ h₁ + mkPt5 x₂ y₂ h₂ = mkPt5 x₃ y₃ h₃ := by
  refine mkPt5_add_of_slope h₁ h₂ h₃ (fun h ↦ hxne h.1) ?_ hx hy
  rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, div_eq_iff hdenom]
  exact hnum

private lemma mkPt5_double {x₁ y₁ x₃ y₃ ℓ : ZMod 5}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + 3 * x₁ + 3) (h₃ : y₃ ^ 2 = x₃ ^ 3 + 3 * x₃ + 3)
    (hyne : y₁ ≠ -y₁) (hdenom : y₁ - (-y₁) ≠ 0)
    (hnum : 3 * x₁ ^ 2 + 3 = ℓ * (y₁ - (-y₁)))
    (hx : ℓ ^ 2 - x₁ - x₁ = x₃) (hy : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    mkPt5 x₁ y₁ h₁ + mkPt5 x₁ y₁ h₁ = mkPt5 x₃ y₃ h₃ := by
  refine mkPt5_add_of_slope h₁ h₁ h₃ (fun h ↦ hyne h.2) ?_ hx hy
  have hyne' : y₁ ≠ counterexampleCurve.toAffine.negY x₁ y₁ := by
    simpa only [WeierstrassCurve.Affine.negY, counterexampleCurve, zero_mul, sub_zero] using hyne
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne']
  simp only [WeierstrassCurve.Affine.negY, counterexampleCurve, mul_zero, zero_mul, add_zero,
    sub_zero]
  rw [div_eq_iff hdenom]
  exact hnum

private lemma mkPt5_neg {x y : ZMod 5}
    (h₁ : y ^ 2 = x ^ 3 + 3 * x + 3) (h₂ : (-y) ^ 2 = x ^ 3 + 3 * x + 3) :
    -mkPt5 x y h₁ = mkPt5 x (-y) h₂ := by
  unfold mkPt5 WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
  change -y - 0 * x - 0 = -y
  ring

private def g5 : counterexampleCurve.toAffine.Point := mkPt5 3 2 (by decide)
private def g5_2 : counterexampleCurve.toAffine.Point := mkPt5 4 3 (by decide)
private def g5_3 : counterexampleCurve.toAffine.Point := mkPt5 4 2 (by decide)

private lemma two_smul_g5 : (2 : ℕ) • g5 = g5_2 := by
  rw [two_nsmul]
  exact mkPt5_double (ℓ := 0) _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma three_smul_g5 : (3 : ℕ) • g5 = g5_3 := by
  have h : (3 : ℕ) • g5 = (2 : ℕ) • g5 + g5 := by rw [succ_nsmul]
  rw [h, two_smul_g5]
  exact mkPt5_add_of_X_ne (ℓ := 1) _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma five_smul_g5 : (5 : ℕ) • g5 = 0 := by
  have hneg : g5_3 = -g5_2 :=
    (mkPt5_neg (x := (4 : ZMod 5)) (y := (3 : ZMod 5)) (by decide) (by decide)).symm
  have h : (5 : ℕ) • g5 = (3 : ℕ) • g5 + (2 : ℕ) • g5 := by rw [← add_nsmul]
  rw [h, three_smul_g5, two_smul_g5, hneg, neg_add_cancel]

private def counterexampleSubgroup : EllipticSubgroup 5 5 where
  curve := counterexampleCurve
  isElliptic := counterexampleCurve_isElliptic
  gen := g5
  gen_ne_zero := mkPt5_ne_zero _
  order_smul_gen := five_smul_g5

/-- **End-to-End Elliptic-Curve Modular-Underflow Counterexample**: on `E_5 / F_5` with prime
order `r = 5` and bit-width `b = 2` (`2^b = 4 ≤ 5 < 7 = 2^(b+1) - 1`), all 14 constraints of
`TransferCircuitSatisfies` accept a transfer with `v^old = 0`, transferred amount `w = 3`, and
new balance `v^new = 2` (`2 + 3 = 5 ≠ 0`), proving that the parameter condition
`2 ^ (b + 1) - 1 ≤ r` is strictly required for balance integrity and no-inflation. -/
theorem underflow_circuit_counterexample :
    ∃ (hp5 : Fact (Nat.Prime 5))
      (S : @EllipticSubgroup 5 5 hp5 hp5)
      (pi : @PublicInputs 5 5 hp5 hp5 S)
      (wit : @PrivateInputs 5 5 hp5 hp5 S),
      S.curve = counterexampleCurve ∧
      @TransferCircuitSatisfies 5 5 hp5 hp5 S 2 pi wit ∧
      wit.vOld = 0 ∧
      @TransferCircuitSatisfies.transferAmount 5 5 hp5 hp5 S wit 2 = 3 ∧
      @TransferCircuitSatisfies.newBalance 5 5 hp5 hp5 S wit 2 = 2 ∧
      @TransferCircuitSatisfies.newBalance 5 5 hp5 hp5 S wit 2 +
        @TransferCircuitSatisfies.transferAmount 5 5 hp5 hp5 S wit 2 ≠ wit.vOld := by
  let G := counterexampleSubgroup.genPoint
  let wRec : SubgroupPoint counterexampleSubgroup := -G
  let vRecNew : SubgroupPoint counterexampleSubgroup := G
  have hlsbW : lsb 2 wRec.val = 3 := by
    have hv : wRec.val = -g5 := by
      rw [SubgroupPoint.neg_val, EllipticSubgroup.genPoint_val]; rfl
    rw [hv, g5, mkPt5_neg (x := (3 : ZMod 5)) (y := (2 : ZMod 5)) (by decide) (by decide)]
    change lsb 2 (mkPt5 3 (-2) _) = 3
    rw [lsb_mkPt5]
    decide
  have hlsbV : lsb 2 vRecNew.val = 2 := by
    have hv : vRecNew.val = g5 := by rw [EllipticSubgroup.genPoint_val]; rfl
    rw [hv, g5]
    change lsb 2 (mkPt5 3 2 _) = 2
    rw [lsb_mkPt5]
    decide
  have hwNe : wRec ≠ 0 := by
    intro h
    have hval := congrArg SubgroupPoint.val h
    simp only [wRec, G, SubgroupPoint.neg_val, EllipticSubgroup.genPoint_val,
      SubgroupPoint.zero_val] at hval
    change -g5 = 0 at hval
    rw [g5, mkPt5_neg (x := (3 : ZMod 5)) (y := (2 : ZMod 5)) (by decide) (by decide)] at hval
    exact mkPt5_ne_zero _ hval
  have hvNe : vRecNew ≠ 0 := counterexampleSubgroup.genPoint_ne_zero
  let skA : ZMod 5 := 1
  let pkA := publicKey counterexampleSubgroup skA
  let pkB := publicKey counterexampleSubgroup (2 : ZMod 5)
  let pkD := publicKey counterexampleSubgroup (3 : ZMod 5)
  let rand : EncryptionRandomness 5 := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let pi : PublicInputs counterexampleSubgroup :=
    { pkA := pkA
      pkB := pkB
      pkD := pkD
      vEncANew := enc counterexampleSubgroup pkA vRecNew rand.rVEncANew
      VEncANew := 0 - enc counterexampleSubgroup pkA
        (mapHomomorphic counterexampleSubgroup (3 : ZMod 5)) rand.rWHomA
      wEncB := enc counterexampleSubgroup pkB wRec rand.rWEncB
      WEncB := enc counterexampleSubgroup pkB
        (mapHomomorphic counterexampleSubgroup (3 : ZMod 5)) rand.rWHomB
      vEncDNew := enc counterexampleSubgroup pkD vRecNew rand.rVEncDNew
      VEncDNew := enc counterexampleSubgroup pkD
        (mapHomomorphic counterexampleSubgroup (2 : ZMod 5)) rand.rVHomDNew
      wEncD := enc counterexampleSubgroup pkD wRec rand.rWEncD
      WEncD := enc counterexampleSubgroup pkD
        (mapHomomorphic counterexampleSubgroup (3 : ZMod 5)) rand.rWHomD
      VEncAOld := 0 }
  let wit : PrivateInputs counterexampleSubgroup :=
    { skA := skA, wRec := wRec, vRecNew := vRecNew, vOld := 0, rand := rand }
  refine ⟨instPrime5, counterexampleSubgroup, pi, wit, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · exact
      { wRec_valid := checkPoint_of_subgroupPoint_ne_zero counterexampleSubgroup hwNe
        wEncB_eq := rfl
        WEncB_eq := by simp only [pi, wit, hlsbW]; rfl
        vOld_lt := by change 0 < 2 ^ 2; decide
        pkA_eq := rfl
        dec_VEncAOld := by simp only [pi, wit, Nat.cast_zero, map_zero]
        vRecNew_valid := checkPoint_of_subgroupPoint_ne_zero counterexampleSubgroup hvNe
        vNew_mod := by
          change (lsb 2 vRecNew.val : ZMod 5) = (0 : ZMod 5) - (lsb 2 wRec.val : ZMod 5)
          rw [hlsbV, hlsbW]
          decide
        VEncANew_eq := by simp only [pi, wit, hlsbW]; rfl
        vEncANew_eq := rfl
        vEncDNew_eq := rfl
        VEncDNew_eq := by simp only [pi, wit, hlsbV]; rfl
        wEncD_eq := rfl
        WEncD_eq := by simp only [pi, wit, hlsbW]; rfl }
  · rw [TransferCircuitSatisfies.transferAmount_eq]
    exact hlsbW
  · rw [TransferCircuitSatisfies.newBalance_eq]
    exact hlsbV
  · rw [TransferCircuitSatisfies.newBalance_eq, TransferCircuitSatisfies.transferAmount_eq]
    change lsb 2 vRecNew.val + lsb 2 wRec.val ≠ 0
    rw [hlsbV, hlsbW]
    decide

/-- **Concrete Zero-Amount / Zero-Randomness Replay Counterexample (`main.tex:535`)**: on the
valid prime-order curve `E_7 / F_7` (`r = 13`, `b = 2`, satisfying `2^(b+1) - 1 ≤ r`) and a valid
state with two distinct allowlisted users `0 ≠ 1`, a transfer with `w = 0` and `rWHomA = 0` passes
`TransferGuard` both before and immediately after `transferNext`. -/
theorem zero_amount_replay_counterexample :
    ∃ (hp7 : Fact (Nat.Prime 7)) (hp13 : Fact (Nat.Prime 13))
      (S : @EllipticSubgroup 7 13 hp7 hp13)
      (V : @ZKVerifier 7 13 hp7 hp13 S (PrivateInputs S))
      (st : @VaultState 7 13 hp7 hp13 S (Fin 3))
      (pi : @PublicInputs 7 13 hp7 hp13 S)
      (wit : @PrivateInputs 7 13 hp7 hp13 S),
      let keys : Fin 3 → ZMod 13 := ![3, 5, 7]
      let skD : ZMod 13 := 7
      S.curve = witnessCurve ∧
      S.HasUniquePrimeSubgroup ∧
      2 ^ (2 + 1) - 1 ≤ 13 ∧
      V.IsSound 2 ∧
      st.Valid 2 keys skD ∧
      @TransferGuard 7 13 hp7 hp13 S (Fin 3) (PrivateInputs S) V st 0 1 pi wit ∧
      @TransferGuard 7 13 hp7 hp13 S (Fin 3) (PrivateInputs S) V
        (@transferNext 7 13 hp7 hp13 S (Fin 3) _ st 0 1 pi) 0 1 pi wit := by
  let keys : Fin 3 → ZMod 13 := ![3, 5, 7]
  let skD : ZMod 13 := 7
  let st0 : VaultState witnessSubgroup (Fin 3) :=
    initialState (0 : Fin 3) (2 : Fin 3) (publicKey witnessSubgroup (keys 0))
      (publicKey witnessSubgroup skD)
  have hinit := initialState_valid (S := witnessSubgroup) 2 keys skD (0 : Fin 3) (2 : Fin 3)
  have haddG : AddUserGuard st0 0 1 :=
    (addUserGuard_iff ..).mpr
      ⟨(initialState_owner ..).symm, initialState_allowlist_of_ne _ _ _ _ (by decide)⟩
  let st1 := addUserNext st0 1 (publicKey witnessSubgroup (keys 1))
  have hval1 := (addUser_preserves_valid hinit.1 haddG).1
  have hallowA0 : st0.IsAllowed 0 (publicKey witnessSubgroup (keys 0)) :=
    (VaultState.isAllowed_iff ..).mpr (initialState_allowlist_self ..)
  have hallowA1 : st1.IsAllowed 0 (publicKey witnessSubgroup (keys 0)) :=
    addUserNext_isAllowed_of_ne st0 _ _ (by decide) hallowA0
  have hallowB1 : st1.IsAllowed 1 (publicKey witnessSubgroup (keys 1)) :=
    addUserNext_isAllowed_self st0 1 (publicKey witnessSubgroup (keys 1))
  have hbal0 : st1.userBalance 2 keys 0 = 0 := by
    rw [VaultState.userBalance_eq, addUserNext_notes, initialState_notes, aggregatePlaintext_nil]
  have hvOld : st1.userBalance 2 keys 0 < 2 ^ 2 := by rw [hbal0]; decide
  have hw0 : 0 ≤ st1.userBalance 2 keys 0 := Nat.zero_le _
  let rand0 : EncryptionRandomness 13 := ⟨1, 2, 0, 4, 5, 6, 7, 8⟩
  let VOld := aggregateHomomorphic witnessSubgroup (st1.notes 0)
  let pi := honestTransferPublicInputs witnessRecoverableMap (keys 0)
    (publicKey witnessSubgroup (keys 1)) st1.auditorPK VOld (st1.userBalance 2 keys 0) 0
    hvOld hw0 rand0
  let wit := honestTransferPrivateInputs witnessRecoverableMap (keys 0)
    (st1.userBalance 2 keys 0) 0 hvOld hw0 rand0
  have hguard : TransferGuard witnessVerifier st1 0 1 pi wit :=
    transfer_completeness witnessVerifier_isComplete hval1 witnessRecoverableMap
      hallowA1 hallowB1 hvOld hw0 rand0
  have hw_eq : TransferCircuitSatisfies.transferAmount wit 2 = 0 := by
    rw [TransferCircuitSatisfies.transferAmount_eq, honestTransferPrivateInputs_wRec]
    exact witnessRecoverableMap.lsb_apply 0 _
  have hreplay : TransferGuard witnessVerifier (transferNext st1 0 1 pi) 0 1 pi wit :=
    replay_accepted_of_zero_amount_zero_rand (by decide) hguard
      ((witnessVerifier_verify_iff pi wit).mp hguard.proof_valid) hw_eq
      (by rw [honestTransferPrivateInputs_rand])
  exact ⟨instPrime7, instPrime13, witnessSubgroup, witnessVerifier, st1, pi, wit, rfl,
    witnessSubgroup_hasUniquePrimeSubgroup, by decide, witnessVerifier_isSound, hval1, hguard,
    hreplay⟩

end ConcreteWitnesses

end Papers.arxiv_2511_17842
