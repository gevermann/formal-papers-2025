module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.OrganicNumbers
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.NNRat.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Higher Organic Numbers, Hypercomplex Algebras, and Rationals

This module formalizes Section 10.3 (*`is a b c d...`*, Figure 5 Rows 6–9) and Section 11
(*Rationals*) of Saul Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Section 10.3 (`is a b c d...` and Figure 5 Rows 6–9)**:
  `AddMonoid.End (Fin n → ℕ) ≃+* Matrix (Fin n) (Fin n) ℕ` (`natPiAddMonoidEndMatrixEquiv`),
  `AddMonoid.End (Fin k → ℤ) ≃+* Matrix (Fin k) (Fin k) ℤ` (`intPiAddMonoidEndMatrixEquiv`),
  `complexMatrixJ` (`intMatrix2_comm_complexMatrixJ_iff`),
  `GaussianInt ≃+* gaussianMatrixSubring` (`gaussianIntMatrixEquiv`), integer quaternions
  `Quaternion ℤ` (`quaternionIntEquivTuple`, `quaternionIntMulLeftHom`, `quaternionIntMatrixHom`,
  `quaternionIntMatrixHom_range_iff`), integer octonions `OctonionZ` (`octonionZEquivTuple`,
  `octonionZMulLeftHom`, `octonionZMatrixMap`, `octonionZ_non_associative`), and integer sedenions
  `SedenionZ` (`sedenionZEquivTuple`, `sedenionZMulLeftHom`, `sedenionZMatrixMap`,
  `sedenionZ_non_associative_and_zero_divisors`).
- **Section 11 (Rationals `ℚ≥0`)**: `qReduce`, `qAddOp`, `qNormOp`, `qNorm0Op`, soundness on
  `ℚ≥0` (`qToNNRat_add_and_norm`), refutation of the literal §11(a) rewrite rules
  (`literalQRule_not_preserve_value_counterexample`), the sequence-space construction on
  `QSeq = FreeMonoid QAtom` (`qSeqAddOp`, `qSeqNormOp`, `qSeqNorm0Op`, `qRationalSpaceOp`,
  `isSpace_qSeqAddOp`, `isSpace_qSeqNormOp`, `isSpace_qSeqNorm0Op`, `qSeqOps_comm`,
  `isSpace_qRationalSpaceOp`, `qRationalSpaceCarrierEquiv`), `AddMonoid.End ℚ≥0 ≃+* ℚ≥0`
  (`nnratAddMonoidEndEquiv`), unit characterization (`nnratMulHom_isUnit_iff`), non-fieldness of
  higher organic numbers `N_n` (`not_isFieldSpace_piNat`), idempotent endomorphisms of `ℚ≥0`
  (`nnrat_no_nontrivial_hom_subspace`), and refutation of the Section 6.6 converse in `Endo` terms
  (`nnrat_not_field_all_hom_unit`, `theorem6_1_converse_counterexample`).

## Formalization notes

- In Section 11(a) (`space.tex`, lines 729–730), the literal Euclidean rewrite rules
  `(q A B : B) ↦ (q A : B)` and `(q A : A B) ↦ (q A : B)` preserve `gcd(A, B)`
  (`qReduce_step_gcd_and_coprime`) but alter the rational value `A / B`
  (`literalQRule_not_preserve_value_counterexample`); the value-preserving reduction to coprime
  form is `qReduce a b = (a / gcd a b, b / gcd a b)`.
- In Section 11 (`space.tex`, lines 734–755), the commuting sequence-space operators `qSeqAddOp`,
  `qSeqNormOp`, and `qSeqNorm0Op` on `QSeq = FreeMonoid QAtom` compose to a space
  `qRationalSpaceOp` whose carrier monoid is isomorphic to `Multiplicative ℚ≥0`
  (`qRationalSpaceCarrierEquiv`). On `ℚ≥0`, every non-constant homomorphism in `Endo DataOp.pass`
  is a unit (`theorem6_1_converse_counterexample`, `nnratMulHom_isUnit_iff`) and there are no
  nontrivial homomorphic subspaces (`nnrat_no_nontrivial_hom_subspace`), yet the non-homomorphic
  sign operator `nnratSignEndo` is a proper non-constant subspace so `¬ IsFieldSpace`
  (`nnrat_not_field_all_hom_unit`, `theorem6_1_converse_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

open scoped BigOperators Matrix

private lemma sum_fin2' {R : Type*} [AddCommMonoid R] (f : Fin 2 → R) :
    (∑ j : Fin 2, f j) = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = f 0 + f 1
  rw [add_zero]

private lemma if_true_of' {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma if_false_of' {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by split_ifs; rfl

/-! ### Section 10.3: Higher Organic Numbers `N_n` and Hypercomplex Algebras (Figure 5) -/

private lemma pi_eq_sum_single_nat {n : ℕ} (v : Fin n → ℕ) :
    v = ∑ j : Fin n, v j • (Pi.single j 1 : Fin n → ℕ) := by
  ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]; · simp
  · intro m _ hmk; simp [Pi.single_eq_of_ne hmk.symm]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma pi_eq_sum_single_int {k : ℕ} (v : Fin k → ℤ) :
    v = ∑ j : Fin k, v j • (Pi.single j 1 : Fin k → ℤ) := by
  ext m; rw [Finset.sum_apply, Finset.sum_eq_single m]; · simp
  · intro r _ hrm; simp [Pi.single_eq_of_ne hrm.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

/-- Canonical semiring equivalence `AddMonoid.End (Fin n → ℕ) ≃+* Matrix (Fin n) (Fin n) ℕ`
identifying additive endomorphisms of `sort · N_n` with `n × n` natural-number matrices. -/
def natPiAddMonoidEndMatrixEquiv (n : ℕ) :
    AddMonoid.End (Fin n → ℕ) ≃+* Matrix (Fin n) (Fin n) ℕ where
  toFun f i j := f (Pi.single j 1) i
  invFun M :=
    { toFun := fun v i => ∑ j : Fin n, M i j * v j
      map_zero' := by ext i; simp
      map_add' := fun _ _ => by ext i; simp [Nat.mul_add, Finset.sum_add_distrib] }
  left_inv f := AddMonoidHom.ext fun v => funext fun i => by
    change (∑ j : Fin n, f (Pi.single j 1) i * v j) = f v i
    conv_rhs => rw [pi_eq_sum_single_nat v]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_nsmul, Pi.smul_apply, smul_eq_mul, Nat.mul_comm]
  right_inv M := by
    ext i j; change (∑ k : Fin n, M i k * (Pi.single j (1 : ℕ) : Fin n → ℕ) k) = M i j
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Pi.single_eq_of_ne hkj])
      (fun hj => False.elim (hj (Finset.mem_univ j)))]; simp
  map_mul' f g := by
    ext i j; change f (g (Pi.single j 1)) i = ∑ k : Fin n, f (Pi.single k 1) i * g (Pi.single j 1) k
    conv_lhs => rw [pi_eq_sum_single_nat (g (Pi.single j 1))]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_nsmul, Pi.smul_apply, smul_eq_mul, Nat.mul_comm]
  map_add' _ _ := rfl

/-- Canonical ring equivalence `AddMonoid.End (Fin k → ℤ) ≃+* Matrix (Fin k) (Fin k) ℤ`
identifying additive endomorphisms of pair-reduced `N_{2k}` with `k × k` integer matrices. -/
def intPiAddMonoidEndMatrixEquiv (k : ℕ) :
    AddMonoid.End (Fin k → ℤ) ≃+* Matrix (Fin k) (Fin k) ℤ where
  toFun f i j := f (Pi.single j 1) i
  invFun M :=
    { toFun := fun v i => ∑ j : Fin k, M i j * v j
      map_zero' := by ext i; simp
      map_add' := fun _ _ => by ext i; simp [Int.mul_add, Finset.sum_add_distrib] }
  left_inv f := AddMonoidHom.ext fun v => funext fun i => by
    change (∑ j : Fin k, f (Pi.single j 1) i * v j) = f v i
    conv_rhs => rw [pi_eq_sum_single_int v]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.mul_comm]
  right_inv M := by
    ext i j; change (∑ m : Fin k, M i m * (Pi.single j (1 : ℤ) : Fin k → ℤ) m) = M i j
    rw [Finset.sum_eq_single j (fun m _ hmj => by simp [Pi.single_eq_of_ne hmj])
      (fun hj => False.elim (hj (Finset.mem_univ j)))]; simp
  map_mul' f g := by
    ext i j; change f (g (Pi.single j 1)) i = ∑ m : Fin k, f (Pi.single m 1) i * g (Pi.single j 1) m
    conv_lhs => rw [pi_eq_sum_single_int (g (Pi.single j 1))]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by
      rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.mul_comm]
  map_add' _ _ := rfl

/-- The complex-structure generator matrix `J = ![![0, -1], ![1, 0]]` on `Fin 2 → ℤ` (`N₄`
reduced). -/
def complexMatrixJ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 0]]

/-- `complexMatrixJ^2 = -1`, and a `2 × 2` integer matrix `M` commutes with `complexMatrixJ` iff
`M 0 0 = M 1 1` and `M 0 1 = -M 1 0`. -/
theorem intMatrix2_comm_complexMatrixJ_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    complexMatrixJ * complexMatrixJ = -1 ∧
      (M * complexMatrixJ = complexMatrixJ * M ↔ M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ⟨fun h => ?_, ?_⟩⟩
  · have h01 : M 0 0 = -(-M 1 1) := by
      simpa [complexMatrixJ, Matrix.mul_apply, sum_fin2'] using congrFun (congrFun h 0) 1
    have h00 : M 0 1 = -M 1 0 := by
      simpa [complexMatrixJ, Matrix.mul_apply, sum_fin2'] using congrFun (congrFun h 0) 0
    exact ⟨by omega, h00⟩
  · rintro ⟨hdiag, hoff⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [complexMatrixJ, Matrix.mul_apply, hdiag, hoff]

/-- The `2 × 2` integer matrix `![![x, -y], ![y, x]]` representing the Gaussian integer
`x + y i`. -/
def gaussianMatrix (x y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![x, -y], ![y, x]]

/-- The subring of `Matrix (Fin 2) (Fin 2) ℤ` consisting of matrices commuting with
`complexMatrixJ` (equivalently, matrices of the form `![![x, -y], ![y, x]]`). -/
def gaussianMatrixSubring : Subring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA1, hA2⟩; rcases hB with ⟨hB1, hB2⟩
    change (A * B) 0 0 = (A * B) 1 1 ∧ (A * B) 0 1 = -(A * B) 1 0
    simp only [Matrix.mul_apply, sum_fin2']; rw [hA1, hA2, hB1, hB2]; constructor <;> ring
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]; omega⟩
  zero_mem' := ⟨rfl, rfl⟩
  neg_mem' {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩

/-- Explicit ring equivalence between the Gaussian integers `GaussianInt` (`ℤ[i]`) and the central
homomorphism subring `gaussianMatrixSubring` of `2 × 2` integer matrices commuting with `J`. -/
def gaussianIntMatrixEquiv : GaussianInt ≃+* gaussianMatrixSubring where
  toFun z := ⟨gaussianMatrix z.re z.im, ⟨rfl, rfl⟩⟩
  invFun M := ⟨M.1 0 0, M.1 1 0⟩
  left_inv _ := rfl
  right_inv M := by
    ext i j; rcases M.2 with ⟨hdiag, hoff⟩
    fin_cases i <;> fin_cases j <;> simp [gaussianMatrix, hdiag, hoff]
  map_mul' z w := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [gaussianMatrix] <;> ring
  map_add' z w := by
    apply Subtype.ext; ext i j; (fin_cases i <;> fin_cases j <;> simp [gaussianMatrix]); ring

/-- Ring isomorphism `AddMonoid.End A ≃+* AddMonoid.End B` induced by an additive equivalence
`e : A ≃+ B` via conjugation `f ↦ e ∘ f ∘ e⁻¹`. -/
def addEquivEndRingEquiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (e : A ≃+ B) :
    AddMonoid.End A ≃+* AddMonoid.End B where
  toFun f := e.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)
  invFun g := e.symm.toAddMonoidHom.comp (g.comp e.toAddMonoidHom)
  left_inv f := AddMonoidHom.ext fun x => by
    change e.symm (e (f (e.symm (e x)))) = f x; rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv g := AddMonoidHom.ext fun x => by
    change e (e.symm (g (e (e.symm x)))) = g x; rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' f g := AddMonoidHom.ext fun x => by
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply]
  map_add' f g := AddMonoidHom.ext fun x => map_add e (f (e.symm x)) (g (e.symm x))

/-- Additive equivalence `Quaternion ℤ ≃+ (Fin 4 → ℤ)` via `Quaternion.equivTuple ℤ`. -/
def quaternionIntEquivTuple : Quaternion ℤ ≃+ (Fin 4 → ℤ) where
  toEquiv := Quaternion.equivTuple ℤ
  map_add' x y := by ext i; fin_cases i <;> rfl

/-- Left multiplication ring homomorphism `Quaternion ℤ →+* AddMonoid.End (Quaternion ℤ)`. -/
def quaternionIntMulLeftHom : Quaternion ℤ →+* AddMonoid.End (Quaternion ℤ) where
  toFun := AddMonoidHom.mulLeft
  map_one' := AddMonoidHom.ext fun x => one_mul x
  map_mul' p q := AddMonoidHom.ext fun x => mul_assoc p q x
  map_zero' := AddMonoidHom.ext fun x => zero_mul x
  map_add' p q := AddMonoidHom.ext fun x => add_mul p q x

/-- Left multiplication on `Quaternion ℤ` is injective. -/
theorem quaternionIntMulLeftHom_injective : Function.Injective quaternionIntMulLeftHom := by
  intro p q h
  have h1 := congrArg (fun f : AddMonoid.End (Quaternion ℤ) => f 1) h
  change p * 1 = q * 1 at h1; simpa using h1

/-- `4 × 4` integer matrix representing right multiplication by `r : Quaternion ℤ` on
`Fin 4 → ℤ`. -/
def quaternionIntRightMulMatrix (r : Quaternion ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  intPiAddMonoidEndMatrixEquiv 4
    (addEquivEndRingEquiv quaternionIntEquivTuple (AddMonoidHom.mulRight r))

/-- Ring homomorphism embedding `Quaternion ℤ` (`ℍ_ℤ`) into `Matrix (Fin 4) (Fin 4) ℤ` via left
multiplication (Figure 5 Row 7). -/
def quaternionIntMatrixHom : Quaternion ℤ →+* Matrix (Fin 4) (Fin 4) ℤ :=
  (intPiAddMonoidEndMatrixEquiv 4).toRingHom.comp
    ((addEquivEndRingEquiv quaternionIntEquivTuple).toRingHom.comp quaternionIntMulLeftHom)

/-- The matrix representation `quaternionIntMatrixHom` of `ℍ_ℤ` is injective. -/
theorem quaternionIntMatrixHom_injective : Function.Injective quaternionIntMatrixHom :=
  (intPiAddMonoidEndMatrixEquiv 4).injective.comp
    ((addEquivEndRingEquiv quaternionIntEquivTuple).injective.comp
      quaternionIntMulLeftHom_injective)

/-- Characterization of the image of `quaternionIntMatrixHom` (Figure 5 Row 7): a `4 × 4`
integer matrix `M` represents left multiplication by a quaternion `q : Quaternion ℤ` if and only if
`M` commutes with right multiplication by `i`, `j`, and `k`. -/
theorem quaternionIntMatrixHom_range_iff (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (∃ q : Quaternion ℤ, quaternionIntMatrixHom q = M) ↔
      M * quaternionIntRightMulMatrix ⟨0, 1, 0, 0⟩ =
          quaternionIntRightMulMatrix ⟨0, 1, 0, 0⟩ * M ∧
        M * quaternionIntRightMulMatrix ⟨0, 0, 1, 0⟩ =
          quaternionIntRightMulMatrix ⟨0, 0, 1, 0⟩ * M ∧
        M * quaternionIntRightMulMatrix ⟨0, 0, 0, 1⟩ =
          quaternionIntRightMulMatrix ⟨0, 0, 0, 1⟩ * M := by
  let Φ : AddMonoid.End (Quaternion ℤ) ≃+* Matrix (Fin 4) (Fin 4) ℤ :=
    (addEquivEndRingEquiv quaternionIntEquivTuple).trans (intPiAddMonoidEndMatrixEquiv 4)
  let mulR : Quaternion ℤ → AddMonoid.End (Quaternion ℤ) := fun r => AddMonoidHom.mulRight r
  have hcomm_iff : ∀ (f : AddMonoid.End (Quaternion ℤ)) (r : Quaternion ℤ),
      Φ f * quaternionIntRightMulMatrix r = quaternionIntRightMulMatrix r * Φ f ↔
        f * mulR r = mulR r * f := fun f r => by
    change Φ f * Φ (mulR r) = Φ (mulR r) * Φ f ↔ f * mulR r = mulR r * f
    rw [← map_mul Φ, ← map_mul Φ, Φ.injective.eq_iff]
  constructor
  · rintro ⟨q, rfl⟩
    have hq : ∀ r : Quaternion ℤ,
        quaternionIntMulLeftHom q * mulR r = mulR r * quaternionIntMulLeftHom q := fun r =>
      AddMonoidHom.ext fun x => (mul_assoc q x r).symm
    exact ⟨(hcomm_iff _ _).mpr (hq _), (hcomm_iff _ _).mpr (hq _), (hcomm_iff _ _).mpr (hq _)⟩
  · rintro ⟨hi, hj, hk⟩
    let f : AddMonoid.End (Quaternion ℤ) := Φ.symm M
    have hfM : Φ f = M := Φ.apply_symm_apply M
    rw [← hfM] at hi hj hk; rw [hcomm_iff] at hi hj hk
    let q : Quaternion ℤ := f 1
    have hfr : ∀ r : Quaternion ℤ, f * mulR r = mulR r * f → f r = q * r := fun r hr => by
      have h1 := congrArg (fun φ : AddMonoid.End (Quaternion ℤ) => φ 1) hr
      change f (1 * r) = f 1 * r at h1; simpa [q] using h1
    refine ⟨q, ?_⟩
    rw [← hfM]; refine congrArg Φ (AddMonoidHom.ext fun x => ?_)
    have hx : x = x.re • (1 : Quaternion ℤ) + x.imI • ⟨0, 1, 0, 0⟩ +
        x.imJ • ⟨0, 0, 1, 0⟩ + x.imK • ⟨0, 0, 0, 1⟩ := by ext <;> simp
    have hbasis (φ : AddMonoid.End (Quaternion ℤ)) :
        φ x = x.re • φ 1 + x.imI • φ ⟨0, 1, 0, 0⟩ +
          x.imJ • φ ⟨0, 0, 1, 0⟩ + x.imK • φ ⟨0, 0, 0, 1⟩ := by
      conv_lhs => rw [hx]; simp only [map_add, map_zsmul]
    change quaternionIntMulLeftHom q x = f x
    rw [hbasis (quaternionIntMulLeftHom q), hbasis f]
    have hL : ∀ r : Quaternion ℤ, quaternionIntMulLeftHom q r = q * r := fun _ => rfl
    rw [hL, hL, hL, hL, mul_one, ← hfr _ hi, ← hfr _ hj, ← hfr _ hk]

/-- Integer octonions `𝕆_ℤ` defined as the Cayley–Dickson double of `Quaternion ℤ` (Figure 5 Row
8). -/
abbrev OctonionZ : Type := TauCeti.CayleyDickson (Quaternion ℤ)

/-- Additive equivalence `OctonionZ ≃+ (Fin 8 → ℤ)`. -/
def octonionZEquivTuple : OctonionZ ≃+ (Fin 8 → ℤ) where
  toFun x :=
    @Fin.addCases 4 4 (fun _ => ℤ) (quaternionIntEquivTuple x.fst) (quaternionIntEquivTuple x.snd)
  invFun v :=
    ⟨quaternionIntEquivTuple.symm (fun i => v (Fin.castAdd 4 i)),
     quaternionIntEquivTuple.symm (fun i => v (Fin.natAdd 4 i))⟩
  left_inv x := by
    apply TauCeti.CayleyDickson.ext <;> dsimp
    · apply quaternionIntEquivTuple.symm_apply_eq.mpr; ext i; rw [Fin.addCases_left]
    · apply quaternionIntEquivTuple.symm_apply_eq.mpr; ext i; rw [Fin.addCases_right]
  right_inv v := by
    ext i
    refine Fin.addCases (m := 4) (n := 4)
      (fun j => by dsimp; rw [Fin.addCases_left]; simp)
      (fun j => by dsimp; rw [Fin.addCases_right]; simp) i
  map_add' x y := by
    ext i
    refine Fin.addCases (m := 4) (n := 4)
      (fun j => by dsimp; rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]; simp)
      (fun j => by
        dsimp; rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]; simp) i

/-- Left multiplication additive homomorphism `OctonionZ →+ AddMonoid.End OctonionZ`. -/
def octonionZMulLeftHom : OctonionZ →+ AddMonoid.End OctonionZ where
  toFun := AddMonoidHom.mulLeft
  map_zero' := AddMonoidHom.ext fun x => zero_mul x
  map_add' a b := AddMonoidHom.ext fun x => add_mul a b x

/-- `octonionZMulLeftHom` maps `1` to the identity endomorphism. -/
lemma octonionZMulLeftHom_one : octonionZMulLeftHom 1 = 1 :=
  AddMonoidHom.ext fun x => one_mul x

/-- Application formula `octonionZMulLeftHom a b = a * b`. -/
lemma octonionZMulLeftHom_apply (a b : OctonionZ) : octonionZMulLeftHom a b = a * b := rfl

/-- Left multiplication on `OctonionZ` is injective. -/
theorem octonionZMulLeftHom_injective : Function.Injective octonionZMulLeftHom := by
  intro a b h
  have h1 := congrArg (fun f : AddMonoid.End OctonionZ => f 1) h
  change a * 1 = b * 1 at h1; simpa using h1

/-- Additive embedding `OctonionZ →+ Matrix (Fin 8) (Fin 8) ℤ` via left multiplication (Figure 5
Row 8). -/
def octonionZMatrixMap : OctonionZ →+ Matrix (Fin 8) (Fin 8) ℤ :=
  ((intPiAddMonoidEndMatrixEquiv 8).toRingHom.comp
    (addEquivEndRingEquiv octonionZEquivTuple).toRingHom).toAddMonoidHom.comp
    octonionZMulLeftHom

/-- The `8 × 8` matrix representation `octonionZMatrixMap` of `𝕆_ℤ` is injective. -/
theorem octonionZMatrixMap_injective : Function.Injective octonionZMatrixMap :=
  (intPiAddMonoidEndMatrixEquiv 8).injective.comp
    ((addEquivEndRingEquiv octonionZEquivTuple).injective.comp octonionZMulLeftHom_injective)

/-- Integer sedenions `𝕊_ℤ` defined as the Cayley–Dickson double of `OctonionZ` (Figure 5 Row
9). -/
abbrev SedenionZ : Type := TauCeti.CayleyDickson OctonionZ

/-- Additive equivalence `SedenionZ ≃+ (Fin 16 → ℤ)`. -/
def sedenionZEquivTuple : SedenionZ ≃+ (Fin 16 → ℤ) where
  toFun x :=
    @Fin.addCases 8 8 (fun _ => ℤ) (octonionZEquivTuple x.fst) (octonionZEquivTuple x.snd)
  invFun v :=
    ⟨octonionZEquivTuple.symm (fun i => v (Fin.castAdd 8 i)),
     octonionZEquivTuple.symm (fun i => v (Fin.natAdd 8 i))⟩
  left_inv x := by
    apply TauCeti.CayleyDickson.ext <;> dsimp
    · apply octonionZEquivTuple.symm_apply_eq.mpr; ext i; rw [Fin.addCases_left]
    · apply octonionZEquivTuple.symm_apply_eq.mpr; ext i; rw [Fin.addCases_right]
  right_inv v := by
    ext i
    refine Fin.addCases (m := 8) (n := 8)
      (fun j => by dsimp; rw [Fin.addCases_left]; simp)
      (fun j => by dsimp; rw [Fin.addCases_right]; simp) i
  map_add' x y := by
    ext i
    refine Fin.addCases (m := 8) (n := 8)
      (fun j => by dsimp; rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]; simp)
      (fun j => by
        dsimp; rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]; simp) i

/-- Left multiplication additive homomorphism `SedenionZ →+ AddMonoid.End SedenionZ`. -/
def sedenionZMulLeftHom : SedenionZ →+ AddMonoid.End SedenionZ where
  toFun := AddMonoidHom.mulLeft
  map_zero' := AddMonoidHom.ext fun x => zero_mul x
  map_add' a b := AddMonoidHom.ext fun x => add_mul a b x

/-- `sedenionZMulLeftHom` maps `1` to the identity endomorphism. -/
lemma sedenionZMulLeftHom_one : sedenionZMulLeftHom 1 = 1 :=
  AddMonoidHom.ext fun x => one_mul x

/-- Application formula `sedenionZMulLeftHom a b = a * b`. -/
lemma sedenionZMulLeftHom_apply (a b : SedenionZ) : sedenionZMulLeftHom a b = a * b := rfl

/-- Left multiplication on `SedenionZ` is injective. -/
theorem sedenionZMulLeftHom_injective : Function.Injective sedenionZMulLeftHom := by
  intro a b h
  have h1 := congrArg (fun f : AddMonoid.End SedenionZ => f 1) h
  change a * 1 = b * 1 at h1; simpa using h1

/-- Additive embedding `SedenionZ →+ Matrix (Fin 16) (Fin 16) ℤ` via left multiplication
(Figure 5 Row 9). -/
def sedenionZMatrixMap : SedenionZ →+ Matrix (Fin 16) (Fin 16) ℤ :=
  ((intPiAddMonoidEndMatrixEquiv 16).toRingHom.comp
    (addEquivEndRingEquiv sedenionZEquivTuple).toRingHom).toAddMonoidHom.comp
    sedenionZMulLeftHom

/-- The `16 × 16` matrix representation `sedenionZMatrixMap` of `𝕊_ℤ` is injective. -/
theorem sedenionZMatrixMap_injective : Function.Injective sedenionZMatrixMap :=
  (intPiAddMonoidEndMatrixEquiv 16).injective.comp
    ((addEquivEndRingEquiv sedenionZEquivTuple).injective.comp sedenionZMulLeftHom_injective)

section NonAssocWitnesses

@[instance_reducible]
private def decEqQuaternionAlgebra {R : Type*} [DecidableEq R] (a b c : R) :
    DecidableEq (QuaternionAlgebra R a b c) := fun x y =>
  match decEq x.re y.re, decEq x.imI y.imI, decEq x.imJ y.imJ, decEq x.imK y.imK with
  | isTrue h1, isTrue h2, isTrue h3, isTrue h4 => isTrue (by cases x; cases y; simp_all)
  | isFalse h1, _, _, _ => isFalse (fun h => h1 (by rw [h]))
  | _, isFalse h2, _, _ => isFalse (fun h => h2 (by rw [h]))
  | _, _, isFalse h3, _ => isFalse (fun h => h3 (by rw [h]))
  | _, _, _, isFalse h4 => isFalse (fun h => h4 (by rw [h]))

@[instance_reducible]
private def decEqCayleyDickson {A : Type*} [DecidableEq A] :
    DecidableEq (TauCeti.CayleyDickson A) := fun x y =>
  match decEq x.fst y.fst, decEq x.snd y.snd with
  | isTrue h1, isTrue h2 => isTrue (TauCeti.CayleyDickson.ext h1 h2)
  | isFalse h1, _ => isFalse (fun h => h1 (congrArg TauCeti.CayleyDickson.fst h))
  | _, isFalse h2 => isFalse (fun h => h2 (congrArg TauCeti.CayleyDickson.snd h))

attribute [local instance] decEqQuaternionAlgebra decEqCayleyDickson

/-- Multiplication in `OctonionZ` (`𝕆_ℤ`) is non-associative (Figure 5 Row 8). -/
theorem octonionZ_non_associative :
    ∃ x y z : OctonionZ, (x * y) * z ≠ x * (y * z) :=
  ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, ⟨⟨0, 0, 1, 0⟩, 0⟩, ⟨0, 1⟩, by decide⟩

/-- Multiplication in `SedenionZ` (`𝕊_ℤ`) is non-associative and admits nonzero zero divisors
(Figure 5 Row 9). -/
theorem sedenionZ_non_associative_and_zero_divisors :
    (∃ x y z : SedenionZ, (x * y) * z ≠ x * (y * z)) ∧
      (∃ x y : SedenionZ, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨⟨⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩, ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, 0⟩, ⟨⟨0, 1⟩, 0⟩, by decide⟩,
   ⟨⟨⟨⟨0, 1, 0, 0⟩, 0⟩, ⟨0, ⟨0, 0, 1, 0⟩⟩⟩,
    ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, ⟨0, ⟨0, 1, 0, 0⟩⟩⟩, by decide⟩⟩

end NonAssocWitnesses

/-! ### Section 11: Rational Numbers (`ℚ≥0`) -/

/-- Reduction of a `q`-atom pair `(a, b)` to coprime components
`(a / gcd(a, b), b / gcd(a, b))`. -/
def qReduce (a b : ℕ) : ℕ × ℕ :=
  (a / Nat.gcd a b, b / Nat.gcd a b)

/-- Both Euclidean `q`-atom rewrite steps `(a + b, b) ↦ (a, b)` and `(a, a + b) ↦ (a, b)` preserve
the greatest common divisor, and `qReduce a b` has coprime numerator and denominator whenever
`b ≠ 0`. -/
theorem qReduce_step_gcd_and_coprime (a b : ℕ) :
    Nat.gcd (a + b) b = Nat.gcd a b ∧
      Nat.gcd a (a + b) = Nat.gcd a b ∧
      (b ≠ 0 → Nat.Coprime (qReduce a b).1 (qReduce a b).2 ∧ (qReduce a b).2 ≠ 0) := by
  refine ⟨by simp, by simp, fun hb => ⟨gcdReduce_coprime (Or.inr hb), ?_⟩⟩
  dsimp [qReduce]
  have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hle : Nat.gcd a b ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.gcd_dvd_right a b)
  exact Nat.ne_of_gt (Nat.div_pos hle hpos)

/-- The `ADD` operator on unreduced `q`-atom pairs:
`(X₁, Y₁), (X₂, Y₂) ↦ (X₁ * Y₂ + X₂ * Y₁, Y₁ * Y₂)`. -/
def qAddOp (p₁ p₂ : ℕ × ℕ) : ℕ × ℕ :=
  (p₁.1 * p₂.2 + p₂.1 * p₁.2, p₁.2 * p₂.2)

/-- The `NORM` operator on `q`-atom pairs: normalizes `(a, b)` to reduced form via `qReduce`. -/
def qNormOp (p : ℕ × ℕ) : ℕ × ℕ :=
  qReduce p.1 p.2

/-- The `NORM0` operator on `q`-atom pairs: maps zero-numerator pairs `(0, B)` to `none` (the empty
sequence `()` representing `0 : ℚ≥0`) and positive pairs to `some (qNormOp p)`. -/
def qNorm0Op (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.1 = 0 then none else some (qNormOp p)

/-- Evaluation of a `q`-atom pair `(X, Y)` as a nonnegative rational number
`(X : ℚ≥0) / (Y : ℚ≥0)`. -/
def qToNNRat (p : ℕ × ℕ) : ℚ≥0 :=
  (p.1 : ℚ≥0) / (p.2 : ℚ≥0)

/-- `qAddOp`, `qNormOp`, and `qNorm0Op` implement standard nonnegative rational addition and
normalization on `ℚ≥0`. -/
theorem qToNNRat_add_and_norm (p₁ p₂ : ℕ × ℕ) (h₁ : p₁.2 ≠ 0) (h₂ : p₂.2 ≠ 0) :
    qToNNRat (qAddOp p₁ p₂) = qToNNRat p₁ + qToNNRat p₂ ∧
      qToNNRat (qNormOp p₁) = qToNNRat p₁ ∧
      (∀ a : ℕ, a ≠ 0 → qNormOp (a, a) = (1, 1)) ∧
      (∀ b : ℕ, qNorm0Op (0, b) = none) := by
  have h₁' : (p₁.2 : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr h₁
  have h₂' : (p₂.2 : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr h₂
  refine ⟨?_, ?_, ?_, fun _ => rfl⟩
  · dsimp [qToNNRat, qAddOp]; push_cast; rw [div_add_div _ _ h₁' h₂']; ring
  · dsimp [qToNNRat, qNormOp, qReduce]
    set g := Nat.gcd p₁.1 p₁.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p₁.1 (Nat.pos_of_ne_zero h₁)
    have hg0 : (g : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    have hnum : ((p₁.1 / g : ℕ) : ℚ≥0) * (g : ℚ≥0) = (p₁.1 : ℚ≥0) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left p₁.1 p₁.2)
    have hden : ((p₁.2 / g : ℕ) : ℚ≥0) * (g : ℚ≥0) = (p₁.2 : ℚ≥0) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right p₁.1 p₁.2)
    calc
      ((p₁.1 / g : ℕ) : ℚ≥0) / ((p₁.2 / g : ℕ) : ℚ≥0) =
          (((p₁.1 / g : ℕ) : ℚ≥0) * (g : ℚ≥0)) / (((p₁.2 / g : ℕ) : ℚ≥0) * (g : ℚ≥0)) :=
        (mul_div_mul_right _ _ hg0).symm
      _ = (p₁.1 : ℚ≥0) / (p₁.2 : ℚ≥0) := by rw [hnum, hden]
  · intro a ha; dsimp [qNormOp, qReduce]; simp [Nat.gcd_self, Nat.div_self (Nat.pos_of_ne_zero ha)]

/-- Counterexample showing that the literal Section 11(a) rewrite rules `(a, a + b) ↦ (a, b)` and
`(a + b, b) ↦ (a, b)` do not preserve the rational value `qToNNRat` (`2/3 ≠ 2` and `3/1 ≠ 2`). -/
theorem literalQRule_not_preserve_value_counterexample :
    qToNNRat (2, 2 + 1) ≠ qToNNRat (2, 1) ∧
      qToNNRat (2 + 1, 1) ≠ qToNNRat (2, 1) := by
  constructor <;> norm_num [qToNNRat]

/-! #### Section 11 Sequence-Space Construction `Q` -/

/-- A valid `q`-atom `(a, b)` with nonzero denominator `b ≠ 0`. -/
abbrev QAtom : Type := {p : ℕ × ℕ // p.2 ≠ 0}

/-- The base sequence space `Q` of `q`-atoms with nonzero denominators. -/
abbrev QSeq : Type := FreeMonoid QAtom

/-- Normalization of a single `q`-atom `(a, b)` to coprime form `(a / gcd(a, b), b / gcd(a, b))`. -/
def qAtomNorm (a : QAtom) : QAtom :=
  ⟨qReduce a.1.1 a.1.2, ((qReduce_step_gcd_and_coprime a.1.1 a.1.2).2.2 a.2).2⟩

/-- Canonical reduced `q`-atom `(q.num, q.den)` associated to a nonnegative rational `q : ℚ≥0`. -/
def nnratToQAtom (q : ℚ≥0) : QAtom :=
  ⟨(q.num, q.den), NNRat.den_ne_zero q⟩

/-- Sum of rational values of all `q`-atoms in a sequence `X : QSeq`. -/
def qSeqSum (X : QSeq) : ℚ≥0 :=
  (X.toList.map (fun a => qToNNRat a.1)).sum

private lemma qToNNRat_nnratToQAtom (q : ℚ≥0) : qToNNRat (nnratToQAtom q).1 = q := by
  dsimp [qToNNRat, nnratToQAtom]
  rw [← NNRat.den_mul_eq_num q, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NNRat.den_ne_zero q))]

private lemma qAtomNorm_nnratToQAtom (q : ℚ≥0) :
    qAtomNorm (nnratToQAtom q) = nnratToQAtom q := by
  apply Subtype.ext
  dsimp [qAtomNorm, nnratToQAtom, qReduce]
  have hcop : Nat.gcd q.num q.den = 1 := q.val.reduced
  simp [hcop]

private lemma qAtomNorm_idem (a : QAtom) : qAtomNorm (qAtomNorm a) = qAtomNorm a :=
  Subtype.ext (gcdReduce_idempotent a.1.1 a.1.2)

private lemma qAtomNorm_fst_ne_zero_iff (a : QAtom) :
    (qAtomNorm a).1.1 ≠ 0 ↔ a.1.1 ≠ 0 := by
  dsimp [qAtomNorm, qReduce]
  have hgpos : 0 < Nat.gcd a.1.1 a.1.2 :=
    Nat.gcd_pos_of_pos_right a.1.1 (Nat.pos_of_ne_zero a.2)
  constructor
  · intro h h0; rw [h0] at h; simp at h
  · intro h0
    have hle : Nat.gcd a.1.1 a.1.2 ≤ a.1.1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.gcd_dvd_left a.1.1 a.1.2)
    exact Nat.ne_of_gt (Nat.div_pos hle hgpos)

private lemma qSeqSum_one : qSeqSum 1 = 0 := rfl

private lemma qSeqSum_mul (X Y : QSeq) : qSeqSum (X * Y) = qSeqSum X + qSeqSum Y := by
  dsimp [qSeqSum]
  rw [List.map_append, List.sum_append]

private lemma qSeqSum_of (a : QAtom) : qSeqSum (FreeMonoid.of a) = qToNNRat a.1 := by
  dsimp [qSeqSum]; simp

private lemma qToNNRat_eq_zero_iff (a : QAtom) : qToNNRat a.1 = 0 ↔ a.1.1 = 0 := by
  dsimp [qToNNRat]
  have hd : (a.1.2 : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr a.2
  rw [div_eq_zero_iff, or_iff_left hd, Nat.cast_eq_zero]

private lemma qSeqSum_eq_zero_iff (X : QSeq) :
    qSeqSum X = 0 ↔ ∀ a ∈ X.toList, a.1.1 = 0 := by
  dsimp [qSeqSum]
  induction X.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_eq_zero, List.mem_cons, forall_eq_or_imp,
      qToNNRat_eq_zero_iff, ih]

private lemma qSeq_isEmpty_iff (X : QSeq) : X.toList.isEmpty = true ↔ X = 1 := by
  cases h : X.toList with
  | nil => exact ⟨fun _ => FreeMonoid.ext h, fun _ => rfl⟩
  | cons _ _ => exact ⟨by simp, fun h1 => by rw [h1] at h; cases h⟩

/-- The `ADD` operator on `QSeq`: preserves the empty sequence `1` and sums any nonempty sequence
of `q`-atoms into a single reduced `q`-atom representing their rational sum. -/
def qSeqAddOp : DataOp QSeq := fun X =>
  if X.toList.isEmpty then 1 else FreeMonoid.of (nnratToQAtom (qSeqSum X))

/-- The `NORM` operator on `QSeq`: reduces each `q`-atom in a sequence to coprime form. -/
def qSeqNormOp : DataOp QSeq := fun X =>
  FreeMonoid.ofList (X.toList.map qAtomNorm)

/-- The `NORM0` operator on `QSeq`: removes all zero-numerator `q`-atoms from a sequence. -/
def qSeqNorm0Op : DataOp QSeq := fun X =>
  FreeMonoid.ofList (X.toList.filter (fun a => decide (a.1.1 ≠ 0)))

/-- The rational number space `S = ADD · NORM · NORM0` on `QSeq`. -/
def qRationalSpaceOp : DataOp QSeq :=
  qSeqAddOp * qSeqNormOp * qSeqNorm0Op

private lemma qSeqAddOp_of_ne_one {X : QSeq} (hX : X ≠ 1) :
    qSeqAddOp X = FreeMonoid.of (nnratToQAtom (qSeqSum X)) := by
  have hne : ¬ (X.toList.isEmpty = true) := fun h => hX ((qSeq_isEmpty_iff X).mp h)
  dsimp [qSeqAddOp]
  exact if_false_of' hne _ _

private lemma qSeqSum_qSeqAddOp (X : QSeq) : qSeqSum (qSeqAddOp X) = qSeqSum X := by
  by_cases h1 : X = 1
  · subst h1; rfl
  · rw [qSeqAddOp_of_ne_one h1, qSeqSum_of, qToNNRat_nnratToQAtom]

private lemma qSeqSum_qSeqNormOp (X : QSeq) : qSeqSum (qSeqNormOp X) = qSeqSum X := by
  dsimp [qSeqSum, qSeqNormOp]
  induction X.toList with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]; congr 1
    exact (qToNNRat_add_and_norm a.1 a.1 a.2 a.2).2.1

private lemma qSeqSum_qSeqNorm0Op (X : QSeq) : qSeqSum (qSeqNorm0Op X) = qSeqSum X := by
  dsimp [qSeqSum, qSeqNorm0Op]
  induction X.toList with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h0 : a.1.1 = 0
    · simp only [h0, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih, (qToNNRat_eq_zero_iff a).mpr h0, zero_add]
    · simp only [h0, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.sum_cons, ih]

private lemma qSeqAddOp_eq_one_iff (X : QSeq) : qSeqAddOp X = 1 ↔ X = 1 := by
  by_cases h1 : X = 1
  · subst h1; simp [qSeqAddOp]
  · rw [qSeqAddOp_of_ne_one h1]
    refine ⟨fun h => ?_, fun h => absurd h h1⟩
    have hlen := congrArg (fun Z : QSeq => Z.toList.length) h
    simp at hlen

private lemma qSeqNormOp_eq_one_iff (X : QSeq) : qSeqNormOp X = 1 ↔ X = 1 := by
  constructor
  · intro h
    have hl := congrArg FreeMonoid.toList h
    change X.toList.map qAtomNorm = [] at hl
    exact FreeMonoid.ext (List.map_eq_nil_iff.mp hl)
  · rintro rfl; rfl

private lemma qSeqNorm0Op_eq_one_iff (X : QSeq) : qSeqNorm0Op X = 1 ↔ qSeqSum X = 0 := by
  rw [qSeqSum_eq_zero_iff]
  constructor
  · intro h a ha
    have hl := congrArg FreeMonoid.toList h
    change X.toList.filter (fun b => decide (b.1.1 ≠ 0)) = [] at hl
    by_contra hne
    have hmem : a ∈ X.toList.filter (fun b => decide (b.1.1 ≠ 0)) :=
      List.mem_filter.mpr ⟨ha, decide_eq_true hne⟩
    rw [hl] at hmem; cases hmem
  · intro hall
    apply FreeMonoid.ext
    change X.toList.filter (fun b => decide (b.1.1 ≠ 0)) = []
    exact List.filter_eq_nil_iff.mpr fun a ha => by
      simp [hall a ha]

private lemma qSeq_mul_eq_one_iff (X Y : QSeq) : X * Y = 1 ↔ X = 1 ∧ Y = 1 := by
  constructor
  · intro h
    have hl := congrArg FreeMonoid.toList h
    change X.toList ++ Y.toList = [] at hl
    rcases List.append_eq_nil_iff.mp hl with ⟨hX, hY⟩
    exact ⟨FreeMonoid.ext hX, FreeMonoid.ext hY⟩
  · rintro ⟨rfl, rfl⟩; exact one_mul 1

/-- `qSeqAddOp` (`ADD`) is a space on `QSeq`. -/
theorem isSpace_qSeqAddOp : IsSpace qSeqAddOp := by
  rw [isSpace_iff_idempotent_and_eq5]
  refine ⟨DataOp.ext fun X => ?_, fun X Y => ?_⟩
  · change qSeqAddOp (qSeqAddOp X) = qSeqAddOp X
    by_cases hX : X = 1
    · subst hX; rfl
    · have hAX : qSeqAddOp X ≠ 1 := fun h => hX ((qSeqAddOp_eq_one_iff X).mp h)
      rw [qSeqAddOp_of_ne_one hAX, qSeqSum_qSeqAddOp, qSeqAddOp_of_ne_one hX]
  · by_cases hXY : X * Y = 1
    · rcases (qSeq_mul_eq_one_iff X Y).mp hXY with ⟨rfl, rfl⟩; rfl
    · have hAXY : qSeqAddOp X * qSeqAddOp Y ≠ 1 := fun h => by
        rcases (qSeq_mul_eq_one_iff _ _).mp h with ⟨h1, h2⟩
        exact hXY ((qSeq_mul_eq_one_iff X Y).mpr
          ⟨(qSeqAddOp_eq_one_iff X).mp h1, (qSeqAddOp_eq_one_iff Y).mp h2⟩)
      rw [qSeqAddOp_of_ne_one hXY, qSeqAddOp_of_ne_one hAXY,
        qSeqSum_mul, qSeqSum_mul, qSeqSum_qSeqAddOp, qSeqSum_qSeqAddOp]

/-- `qSeqNormOp` (`NORM`) is a space on `QSeq`. -/
theorem isSpace_qSeqNormOp : IsSpace qSeqNormOp := by
  refine isSpace_of_idempotent_of_distributive ?_ ?_
  · refine DataOp.ext fun X => FreeMonoid.ext ?_
    change (X.toList.map qAtomNorm).map qAtomNorm = X.toList.map qAtomNorm
    rw [List.map_map]; exact List.map_congr_left fun a _ => qAtomNorm_idem a
  · intro X Y; apply FreeMonoid.ext
    change (X.toList ++ Y.toList).map qAtomNorm =
      X.toList.map qAtomNorm ++ Y.toList.map qAtomNorm
    exact List.map_append

/-- `qSeqNorm0Op` (`NORM0`) is a space on `QSeq`. -/
theorem isSpace_qSeqNorm0Op : IsSpace qSeqNorm0Op := by
  refine isSpace_of_idempotent_of_distributive ?_ ?_
  · refine DataOp.ext fun X => FreeMonoid.ext ?_
    change (X.toList.filter _).filter _ = X.toList.filter _
    rw [List.filter_filter]; congr 1; ext a; simp
  · intro X Y; apply FreeMonoid.ext
    change (X.toList ++ Y.toList).filter _ = X.toList.filter _ ++ Y.toList.filter _
    exact List.filter_append X.toList Y.toList

/-- Mutual commutativity of `qSeqAddOp`, `qSeqNormOp`, and `qSeqNorm0Op` on `QSeq`. -/
theorem qSeqOps_comm :
    qSeqAddOp * qSeqNormOp = qSeqNormOp * qSeqAddOp ∧
      qSeqAddOp * qSeqNorm0Op = qSeqNorm0Op * qSeqAddOp ∧
      qSeqNormOp * qSeqNorm0Op = qSeqNorm0Op * qSeqNormOp := by
  refine ⟨DataOp.ext fun X => ?_, DataOp.ext fun X => ?_, DataOp.ext fun X => ?_⟩
  · change qSeqAddOp (qSeqNormOp X) = qSeqNormOp (qSeqAddOp X)
    by_cases hX : X = 1
    · subst hX; rfl
    · have hNX : qSeqNormOp X ≠ 1 := fun h => hX ((qSeqNormOp_eq_one_iff X).mp h)
      rw [qSeqAddOp_of_ne_one hNX, qSeqSum_qSeqNormOp, qSeqAddOp_of_ne_one hX]
      apply FreeMonoid.ext
      change [nnratToQAtom (qSeqSum X)] = [qAtomNorm (nnratToQAtom (qSeqSum X))]
      rw [qAtomNorm_nnratToQAtom]
  · change qSeqAddOp (qSeqNorm0Op X) = qSeqNorm0Op (qSeqAddOp X)
    by_cases hsum : qSeqSum X = 0
    · have hN0 : qSeqNorm0Op X = 1 := (qSeqNorm0Op_eq_one_iff X).mpr hsum
      rw [hN0]; change (1 : QSeq) = qSeqNorm0Op (qSeqAddOp X)
      exact ((qSeqNorm0Op_eq_one_iff (qSeqAddOp X)).mpr (by rw [qSeqSum_qSeqAddOp, hsum])).symm
    · have hX : X ≠ 1 := fun h => hsum (by subst h; rfl)
      have hN0 : qSeqNorm0Op X ≠ 1 := fun h => hsum ((qSeqNorm0Op_eq_one_iff X).mp h)
      rw [qSeqAddOp_of_ne_one hN0, qSeqSum_qSeqNorm0Op, qSeqAddOp_of_ne_one hX]
      have hnum : (nnratToQAtom (qSeqSum X)).1.1 ≠ 0 := fun h0 => by
        have hq := qToNNRat_nnratToQAtom (qSeqSum X)
        rw [← hq, (qToNNRat_eq_zero_iff _).mpr h0] at hsum; exact hsum rfl
      apply FreeMonoid.ext
      change [nnratToQAtom (qSeqSum X)] =
        [nnratToQAtom (qSeqSum X)].filter (fun a => decide (a.1.1 ≠ 0))
      simp [hnum]
  · apply FreeMonoid.ext
    change (X.toList.filter (fun a => decide (a.1.1 ≠ 0))).map qAtomNorm =
      (X.toList.map qAtomNorm).filter (fun a => decide (a.1.1 ≠ 0))
    induction X.toList with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons]
      have hiff : decide ((qAtomNorm a).1.1 ≠ 0) = decide (a.1.1 ≠ 0) :=
        Bool.eq_iff_iff.mpr (by simpa using qAtomNorm_fst_ne_zero_iff a)
      rw [hiff]; split_ifs
      · simp only [List.map_cons, ih]
      · exact ih

/-- `qRationalSpaceOp = qSeqAddOp * qSeqNormOp * qSeqNorm0Op` is a space on `QSeq`, proved via
`isSpace_mul_of_comm`. -/
theorem isSpace_qRationalSpaceOp : IsSpace qRationalSpaceOp := by
  have hAN : IsSpace (qSeqAddOp * qSeqNormOp) :=
    isSpace_mul_of_comm isSpace_qSeqAddOp isSpace_qSeqNormOp qSeqOps_comm.1
  have hcomm : (qSeqAddOp * qSeqNormOp) * qSeqNorm0Op =
      qSeqNorm0Op * (qSeqAddOp * qSeqNormOp) := by
    calc
      (qSeqAddOp * qSeqNormOp) * qSeqNorm0Op = qSeqAddOp * (qSeqNormOp * qSeqNorm0Op) :=
        mul_assoc _ _ _
      _ = qSeqAddOp * (qSeqNorm0Op * qSeqNormOp) := by rw [qSeqOps_comm.2.2]
      _ = (qSeqAddOp * qSeqNorm0Op) * qSeqNormOp := (mul_assoc _ _ _).symm
      _ = (qSeqNorm0Op * qSeqAddOp) * qSeqNormOp := by rw [qSeqOps_comm.2.1]
      _ = qSeqNorm0Op * (qSeqAddOp * qSeqNormOp) := mul_assoc _ _ _
  exact isSpace_mul_of_comm hAN isSpace_qSeqNorm0Op hcomm

/-- Explicit monoid structure on `SpaceCarrier qRationalSpaceOp` via `spaceCarrierMonoid`. -/
instance instMonoidQRationalSpaceCarrier : Monoid (SpaceCarrier qRationalSpaceOp) :=
  spaceCarrierMonoid isSpace_qRationalSpaceOp

private lemma qRationalSpaceOp_apply (X : QSeq) :
    qRationalSpaceOp X =
      if qSeqSum X = 0 then 1 else FreeMonoid.of (nnratToQAtom (qSeqSum X)) := by
  change qSeqAddOp (qSeqNormOp (qSeqNorm0Op X)) = _
  split_ifs with h0
  · have hN0 : qSeqNorm0Op X = 1 := (qSeqNorm0Op_eq_one_iff X).mpr h0
    rw [hN0]; rfl
  · have hN0 : qSeqNorm0Op X ≠ 1 := fun h => h0 ((qSeqNorm0Op_eq_one_iff X).mp h)
    have hNN0 : qSeqNormOp (qSeqNorm0Op X) ≠ 1 := fun h =>
      hN0 ((qSeqNormOp_eq_one_iff _).mp h)
    rw [qSeqAddOp_of_ne_one hNN0, qSeqSum_qSeqNormOp, qSeqSum_qSeqNorm0Op]

private lemma qSeqSum_qRationalSpaceOp (X : QSeq) :
    qSeqSum (qRationalSpaceOp X) = qSeqSum X := by
  change qSeqSum (qSeqAddOp (qSeqNormOp (qSeqNorm0Op X))) = qSeqSum X
  rw [qSeqSum_qSeqAddOp, qSeqSum_qSeqNormOp, qSeqSum_qSeqNorm0Op]

/-- Monoid isomorphism identifying the carrier monoid `SpaceCarrier qRationalSpaceOp` (under
`spaceCarrierMonoid isSpace_qRationalSpaceOp`) with `Multiplicative ℚ≥0`. -/
def qRationalSpaceCarrierEquiv : SpaceCarrier qRationalSpaceOp ≃* Multiplicative ℚ≥0 where
  toFun X := Multiplicative.ofAdd (qSeqSum X.1)
  invFun q :=
    if h : Multiplicative.toAdd q = 0 then
      ⟨1, rfl⟩
    else
      ⟨FreeMonoid.of (nnratToQAtom (Multiplicative.toAdd q)), by
        rw [qRationalSpaceOp_apply, qSeqSum_of, qToNNRat_nnratToQAtom]
        exact if_false_of' h _ _⟩
  left_inv X := by
    apply Subtype.ext
    have hX := X.2
    rw [qRationalSpaceOp_apply] at hX
    dsimp only [toAdd_ofAdd]
    by_cases h0 : qSeqSum X.1 = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte] at hX ⊢; exact hX
    · simp only [h0, ↓reduceDIte, ↓reduceIte] at hX ⊢; exact hX
  right_inv q := by
    apply Multiplicative.toAdd.injective
    dsimp only [toAdd_ofAdd]
    by_cases h0 : Multiplicative.toAdd q = 0
    · simp only [h0, ↓reduceDIte, qSeqSum_one]
    · simp only [h0, ↓reduceDIte, qSeqSum_of, qToNNRat_nnratToQAtom]
  map_mul' X Y := by
    apply Multiplicative.toAdd.injective
    change qSeqSum (qRationalSpaceOp (X.1 * Y.1)) = qSeqSum X.1 + qSeqSum Y.1
    rw [qSeqSum_qRationalSpaceOp, qSeqSum_mul]

/-- Scalar multiplication by `r : ℚ≥0` as an additive monoid endomorphism of `ℚ≥0`. -/
def nnratMulHom (r : ℚ≥0) : AddMonoid.End ℚ≥0 :=
  AddMonoidHom.mulLeft r

/-- Every additive monoid endomorphism `f` of `ℚ≥0` satisfies `f q = f 1 * q`. -/
lemma addMonoidEnd_nnrat_apply (f : AddMonoid.End ℚ≥0) (q : ℚ≥0) :
    f q = f 1 * q := by
  have h1 : ∀ n : ℕ, f n = f 1 * n := fun n => by simpa [mul_comm] using map_nsmul f n 1
  have hden : (NNRat.den q : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NNRat.den_ne_zero q)
  have hq : (NNRat.den q : ℚ≥0) * q = (NNRat.num q : ℚ≥0) := NNRat.den_mul_eq_num q
  apply mul_left_cancel₀ hden
  rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, hq, h1, ← hq]; ring

/-- Canonical semiring equivalence `AddMonoid.End ℚ≥0 ≃+* ℚ≥0` identifying additive endomorphisms
of `ℚ≥0` with rational multiplication (`ap product R`). -/
def nnratAddMonoidEndEquiv : AddMonoid.End ℚ≥0 ≃+* ℚ≥0 where
  toFun f := f 1
  invFun := nnratMulHom
  left_inv f := AddMonoidHom.ext fun q => (addMonoidEnd_nnrat_apply f q).symm
  right_inv r := mul_one r
  map_mul' f g := addMonoidEnd_nnrat_apply f (g 1)
  map_add' _ _ := rfl

/-- Scalar multiplication `nnratMulHom r` is an invertible unit in `AddMonoid.End ℚ≥0` if and only
if `r ≠ 0`, making the rational space a central semialgebra whose nonzero homomorphisms are all
units. -/
theorem nnratMulHom_isUnit_iff (r : ℚ≥0) :
    IsUnit (nnratMulHom r) ↔ r ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ rfl
    have h1 := congrArg (fun f : AddMonoid.End ℚ≥0 => f 1) u.val_inv
    rw [hu] at h1; change (0 : ℚ≥0) * u.inv 1 = 1 at h1; rw [zero_mul] at h1
    exact zero_ne_one h1
  · intro hr
    refine ⟨⟨nnratMulHom r, nnratMulHom r⁻¹, ?_, ?_⟩, rfl⟩ <;> apply AddMonoidHom.ext fun q => ?_
    · change r * (r⁻¹ * q) = q; rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
    · change r⁻¹ * (r * q) = q; rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- The indicator/sign subspace endomorphism `0 ↦ 0, q > 0 ↦ 1` on `Multiplicative ℚ≥0`. -/
def nnratSignEndo : Endo (DataOp.pass : DataOp (Multiplicative ℚ≥0)) :=
  ⟨fun x => if x = 1 then 1 else Multiplicative.ofAdd (1 : ℚ≥0), rfl, rfl⟩

/-- On `(ℚ≥0, +)` (`Multiplicative ℚ≥0` with `S = DataOp.pass`), every nonzero additive
homomorphism `f : AddMonoid.End ℚ≥0` is a unit, yet `nnratSignEndo` (`0 ↦ 0, q > 0 ↦ 1`) is a
proper non-constant subspace of `S` (so `¬ IsFieldSpace hS`, separating the Section 11
homomorphism-invertibility condition from the Section 6.6 subspace-based `IsFieldSpace`
definition). -/
theorem nnrat_not_field_all_hom_unit :
    let hS : IsSpace (DataOp.pass : DataOp (Multiplicative ℚ≥0)) := fun _ _ => ⟨rfl, rfl⟩
    (∀ f : AddMonoid.End ℚ≥0, f ≠ 0 → IsUnit f) ∧
      nnratSignEndo.IsSubspace ∧
      nnratSignEndo ≠ Endo.one hS ∧
      ¬ nnratSignEndo.IsConstant hS ∧
      ¬ IsFieldSpace hS := by
  let hS : IsSpace (DataOp.pass : DataOp (Multiplicative ℚ≥0)) := fun _ _ => ⟨rfl, rfl⟩
  have h1ne : (Multiplicative.ofAdd (1 : ℚ≥0)) ≠ 1 :=
    fun h => (by norm_num : (1 : ℚ≥0) ≠ 0) (Multiplicative.toAdd.injective h)
  have h2ne1 : (Multiplicative.ofAdd (2 : ℚ≥0)) ≠ Multiplicative.ofAdd (1 : ℚ≥0) :=
    fun h => (by norm_num : (2 : ℚ≥0) ≠ 1) (Multiplicative.toAdd.injective h)
  have hsub : nnratSignEndo.IsSubspace := by
    change IsSpace nnratSignEndo.op; rw [isSpace_iff_idempotent_and_eq5]
    refine ⟨DataOp.ext fun x => ?_, fun x y => ?_⟩
    · change nnratSignEndo.op (nnratSignEndo.op x) = nnratSignEndo.op x
      dsimp [nnratSignEndo]
      by_cases hx : x = 1
      · subst hx; rfl
      · rw [if_false_of' hx, if_false_of' h1ne]
    · dsimp [nnratSignEndo]
      have hmul1 : ∀ a b : Multiplicative ℚ≥0, a * b = 1 ↔ a = 1 ∧ b = 1 := fun a b => by
        rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_one, add_eq_zero,
          ← toAdd_one, Multiplicative.toAdd.injective.eq_iff,
          Multiplicative.toAdd.injective.eq_iff]
      by_cases hx : x = 1 <;> by_cases hy : y = 1
      · subst hx hy; simp
      · subst hx; rw [one_mul, if_false_of' hy, if_true_of' rfl, one_mul, if_false_of' h1ne]
      · subst hy; rw [mul_one, if_false_of' hx, if_true_of' rfl, mul_one, if_false_of' h1ne]
      · have hxy : x * y ≠ 1 := fun h => hx ((hmul1 x y).mp h).1
        have h11 : Multiplicative.ofAdd (1 : ℚ≥0) * Multiplicative.ofAdd (1 : ℚ≥0) ≠ 1 :=
          fun h => h1ne ((hmul1 _ _).mp h).1
        rw [if_false_of' hx, if_false_of' hy, if_false_of' hxy, if_false_of' h11]
  have hne1 : nnratSignEndo ≠ Endo.one hS := fun h => by
    have h2 := congrFun (congrArg DataOp.eval (congrArg Endo.op h)) (Multiplicative.ofAdd (2 : ℚ≥0))
    change nnratSignEndo.op (Multiplicative.ofAdd (2 : ℚ≥0)) = Multiplicative.ofAdd (2 : ℚ≥0) at h2
    dsimp [nnratSignEndo] at h2; exact h2ne1 h2.symm
  have hnconst : ¬ nnratSignEndo.IsConstant hS := fun hc => by
    have h := congrFun (congrArg DataOp.eval (congrArg Endo.op hc)) (Multiplicative.ofAdd (1 : ℚ≥0))
    change nnratSignEndo.op 1 = nnratSignEndo.op (Multiplicative.ofAdd (1 : ℚ≥0)) at h
    dsimp [nnratSignEndo] at h; exact h1ne h.symm
  refine ⟨fun f hf => ?_, hsub, hne1, hnconst, fun hfield => hnconst (hfield _ hsub hne1)⟩
  have hf1 : f 1 ≠ 0 := fun h0 =>
    hf (nnratAddMonoidEndEquiv.injective (h0.trans (map_zero nnratAddMonoidEndEquiv).symm))
  have hfeq : nnratMulHom (f 1) = f := nnratAddMonoidEndEquiv.left_inv f
  rw [← hfeq]; exact (nnratMulHom_isUnit_iff (f 1)).mpr hf1

/-- Direct refutation of the Section 6.6 converse in `Endo` terms: on `S = DataOp.pass` over
`Multiplicative ℚ≥0`, every non-constant homomorphism `h : Endo S` (`Endo.IsHom hS h`) is a unit
(`Endo.IsUnitEndo hS h`), yet `¬ IsFieldSpace hS`. -/
theorem theorem6_1_converse_counterexample :
    let S : DataOp (Multiplicative ℚ≥0) := DataOp.pass
    let hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative ℚ≥0)).1
    (∀ h : Endo S, Endo.IsHom hS h → ¬ Endo.IsConstant hS h → Endo.IsUnitEndo hS h) ∧
      ¬ IsFieldSpace hS := by
  dsimp
  set S : DataOp (Multiplicative ℚ≥0) := DataOp.pass
  set hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative ℚ≥0)).1
  refine ⟨fun h hh hnc => ?_, nnrat_not_field_all_hom_unit.2.2.2.2⟩
  have hdist : DataOp.IsDistributive h.op :=
    ((distributiveSpace_add_and_hom_iff hS (fun _ _ => rfl)).2 h).mp hh
  let fFun : ℚ≥0 → ℚ≥0 := fun q => Multiplicative.toAdd (h.op (Multiplicative.ofAdd q))
  have hfAdd : ∀ p q : ℚ≥0, fFun (p + q) = fFun p + fFun q := fun p q => by
    simpa [fFun] using congrArg Multiplicative.toAdd
      (hdist (Multiplicative.ofAdd p) (Multiplicative.ofAdd q))
  have hf0 : fFun 0 = 0 := by
    have h00 := hfAdd 0 0
    rw [zero_add] at h00
    exact add_right_cancel (b := fFun 0) (by simpa using h00.symm)
  let f : AddMonoid.End ℚ≥0 := ⟨⟨fFun, hf0⟩, hfAdd⟩
  have hf_apply : ∀ q : ℚ≥0, fFun q = f 1 * q := addMonoidEnd_nnrat_apply f
  have hf1 : f 1 ≠ 0 := fun h0 => hnc <| Endo.ext_apply fun x => by
    simp only [Endo.mul_apply, Endo.zero_apply, DataOp.pass_apply]
    apply Multiplicative.toAdd.injective
    change fFun 0 = fFun (Multiplicative.toAdd x)
    rw [hf0, hf_apply, h0, zero_mul]
  let v : Endo S :=
    ⟨fun x => Multiplicative.ofAdd ((f 1)⁻¹ * Multiplicative.toAdd x), rfl, rfl⟩
  refine ⟨v, Endo.ext_apply fun x => ?_, Endo.ext_apply fun x => ?_⟩
  · apply Multiplicative.toAdd.injective
    change fFun ((f 1)⁻¹ * Multiplicative.toAdd x) = Multiplicative.toAdd x
    rw [hf_apply, ← mul_assoc, mul_inv_cancel₀ hf1, one_mul]
  · apply Multiplicative.toAdd.injective
    change (f 1)⁻¹ * fFun (Multiplicative.toAdd x) = Multiplicative.toAdd x
    rw [hf_apply, ← mul_assoc, inv_mul_cancel₀ hf1, one_mul]

/-- For any `n ≥ 2`, the organic number space `N_n` (`Multiplicative (Fin n → ℕ)` with
`S = DataOp.pass`) is not a field space, since projecting onto coordinate `0` gives a proper
non-constant subspace. -/
theorem not_isFieldSpace_piNat {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsFieldSpace (isSpace_pass_null_const (1 : Multiplicative (Fin n → ℕ))).1 := by
  intro hField; have : NeZero n := ⟨by omega⟩
  set hS := (isSpace_pass_null_const (1 : Multiplicative (Fin n → ℕ))).1
  let proj0 : DataOp (Multiplicative (Fin n → ℕ)) := fun x =>
    Multiplicative.ofAdd (Pi.single (0 : Fin n) (Multiplicative.toAdd x 0))
  have hIdemp : DataOp.IsIdempotent proj0 := DataOp.ext fun x => by
    rw [DataOp.mul_apply]; apply Multiplicative.toAdd.injective; ext i
    rcases eq_or_ne i 0 with rfl | hi <;> simp [proj0, *]
  have hDist : DataOp.IsDistributive proj0 := fun x y => by
    apply Multiplicative.toAdd.injective; ext i
    rcases eq_or_ne i 0 with rfl | hi <;> simp [proj0, *]
  let s : Endo DataOp.pass := passEndo proj0
  have hsSub : Endo.IsSubspace s := isSpace_of_idempotent_of_distributive hIdemp hDist
  let i1 : Fin n := ⟨1, by omega⟩
  have hi10 : i1 ≠ (0 : Fin n) := fun h => by
    have hval := congrArg Fin.val h; change 1 = 0 at hval; omega
  have hsop : s.op = proj0 := rfl
  have hsNe : s ≠ Endo.one hS := fun heq => by
    have h1 := congrFun (congrArg Endo.op heq) (Multiplicative.ofAdd (Pi.single i1 1))
    rw [Endo.one_op, DataOp.pass_apply, hsop] at h1
    have hc := congrArg (fun u : Multiplicative (Fin n → ℕ) => Multiplicative.toAdd u i1) h1
    dsimp [proj0] at hc
    rw [Pi.single_eq_of_ne hi10, Pi.single_eq_same] at hc; exact zero_ne_one hc
  have h0 := congrFun (congrArg Endo.op (hField s hsSub hsNe))
    (Multiplicative.ofAdd (Pi.single (0 : Fin n) 1))
  simp only [Endo.mul_apply, Endo.zero_apply, DataOp.pass_apply] at h0
  rw [hsop] at h0
  have hc := congrArg (fun u : Multiplicative (Fin n → ℕ) => Multiplicative.toAdd u 0) h0
  dsimp [proj0] at hc; simp at hc

/-- The only idempotent additive endomorphisms (`f * f = f`) of `ℚ≥0` are `0` and `1` (so `ℚ≥0`
has no nontrivial homomorphic subspaces). -/
theorem nnrat_no_nontrivial_hom_subspace (f : AddMonoid.End ℚ≥0) (hf : f * f = f) :
    f = 0 ∨ f = 1 := by
  have hmul :
      nnratAddMonoidEndEquiv f * nnratAddMonoidEndEquiv f = nnratAddMonoidEndEquiv f := by
    rw [← map_mul, hf]
  rcases eq_or_ne (nnratAddMonoidEndEquiv f) 0 with h0 | hne
  · exact Or.inl
      (nnratAddMonoidEndEquiv.injective (h0.trans (map_zero nnratAddMonoidEndEquiv).symm))
  · have h1 : nnratAddMonoidEndEquiv f = 1 := mul_left_cancel₀ hne (by simpa using hmul)
    exact Or.inr
      (nnratAddMonoidEndEquiv.injective (h1.trans (map_one nnratAddMonoidEndEquiv).symm))

end Papers.arxiv_2508_14271
