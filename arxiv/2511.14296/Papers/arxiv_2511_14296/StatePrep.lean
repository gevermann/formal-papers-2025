module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_14296.Kernel

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# One-Hot State Preparation, Hardware Alternatives, and Non-Stabilizer Magic

This module formalizes the single-block $W_n$ and multi-block $W_n^{\otimes m}$ state-preparation
protocols, the hardware-friendly $\mathrm{CX} \cdot \mathrm{CRY}$ two-qubit rotation decomposition,
cascade angle discrepancy counterexamples, and non-stabilizer magic properties from Section 2.2 of
`arXiv:2511.14296v1` under standard Lean axioms.

## Main declarations

- **Excitation-preserving rotations**: `xyPairGenMat`, `xyPairRotMat`, `xyPairRotOp`,
  `xyPairRotMat_mem_unitaryGroup`, `xyPairRotUnitary`, `xyPairRotOp_apply`,
  `xyPairRotOp_oneHotKet_left`, `xyPairRotOp_oneHotKet_of_ne`, `norm_xyPairRotOp`,
  `xyPairRotLinearIsometryEquiv`.
- **Hardware-friendly $\mathrm{CX} \cdot \mathrm{CRY}$ alternative**: `cnotOp`, `cryOp`,
  `hwPairRotOp`, `norm_hwPairRotOp`, `hwPairRotLinearIsometryEquiv`, `hwPairRotOp_ket_true_false`,
  `hwPairRotOp_ket_false_false`, `hwPairRotOp_oneHotKet_left`.
- **Single-block $W_n$ cascade**: `wBlockAngle`, `wBlockTheta`, `phasedWState`,
  `xyPairRotOp_cascade_three_ne_smul_wState`, `oneHotBlockPrepareLiteral`,
  `oneHotBlockPrepareLiteral_three_ne_wState`, `oneHotBlockPrepareXY`,
  `oneHotBlockPrepareXY_eq_phasedWState`, `bornProb_oneHotBlockPrepareXY_oneHotBitstring`,
  `bornProb_oneHotBlockPrepareXY_of_ne_oneHotBitstring`, `sitePhaseCorrectionOp`,
  `oneHotBlockPrepareXYPhased`, `oneHotBlockPrepareXYPhased_eq_wState`, `oneHotBlockPrepareHWOp`,
  `oneHotBlockPrepareHW`, `oneHotBlockPrepareHW_eq_wState`.
- **Multi-block $W_n^{\otimes m}$ preparation**: `blockSlice`, `multiBlockTensorState`,
  `multiBlockTensorState_wState_eq_ceQaoaInitState`, `liftBlockOp`,
  `liftBlockOp_multiBlockTensorState`, `oneHotMultiBlockPrepare`,
  `oneHotMultiBlockPrepare_eq_ceQaoaInitState`, `bornProb_oneHotMultiBlockPrepare_three_three`.
- **Non-stabilizer magic**: `wState_not_isStabilizerState`, `wState_not_isCliffordPreparable`,
  `wState_two_isStabilizerState`, `wState_two_isCliffordPreparable`,
  `natCard_pauliStabilizer_ceQaoaInitState_le`, `ceQaoaInitState_not_isStabilizerState`,
  `ceQaoaInitState_not_isCliffordPreparable`, `oneHotMultiBlockPrepare_not_isStabilizerState`.

## Source correspondence and errata

Formalizes Section 2.2 of `main-ce-qaoa.tex` (`arXiv:2511.14296v1`,
lines 425–560). In `main-ce-qaoa.tex:500–510`, the single-block cascade passes the doubled angle
$\theta_k = 2 \arccos(1 / \sqrt{n - k})$ (matched to $\tilde{U}(\theta_k)$ in lines 473–484) into
$U_M^{(k, k+1)}(\theta) = \exp(-i \frac{\theta}{2}(X_k X_{k+1} + Y_k Y_{k+1}))$, rotating
$\{|10\rangle, |01\rangle\}$ by $\theta$ rather than $\theta / 2$ with a $-i$ hop phase
(`oneHotBlockPrepareLiteral_three_ne_wState`, `xyPairRotOp_cascade_three_ne_smul_wState`). Using
$\phi_k = \arccos(1 / \sqrt{n - k})$ prepares `phasedWState n` with uniform one-hot Born
probabilities $1 / n$, $S^k$ phases recover `wState n` (`oneHotBlockPrepareXYPhased_eq_wState`), and
the $\mathrm{CX} \cdot \mathrm{CRY}$ cascade prepares `wState n` (`oneHotBlockPrepareHW_eq_wState`).
-/

@[expose] public section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators InnerProductSpace Matrix MatrixGroups

private lemma ofLp_sum {ι α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι) (x : ι) :
    (∑ a ∈ s, f a).ofLp x = ∑ a ∈ s, (f a).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma bitFlip_pair_involutive {n : ℕ} (j k : Fin n) (x : Fin n → Bool) :
    bitFlip k (bitFlip j (bitFlip k (bitFlip j x))) = x := by
  rw [bitFlip_comm k j (bitFlip j x), bitFlip_bitFlip, bitFlip_bitFlip]
private lemma bitFlip_pair_oneHot {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    bitFlip k (bitFlip j (oneHotBitstring j)) = oneHotBitstring k := by
  ext m; by_cases hmj : m = j
  · subst hmj; simp [bitFlip_eval, hjk]
  · by_cases hmk : m = k
    · subst hmk; simp [bitFlip_eval, hjk.symm]
    · simp [bitFlip_eval, hmj, hmk]

/-! ### 1. Excitation-preserving nearest-neighbor rotations -/
section XYPairRotation

/-- Computational-basis matrix of `xyPairOp j k` on `Fin n → Bool`. -/
noncomputable def xyPairGenMat {n : ℕ} (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ (xyPairOp j k (ket y)).ofLp x

/-- `Matrix.toEuclideanLin (xyPairGenMat j k)` recovers `xyPairOp j k`. -/
theorem toEuclideanLin_xyPairGenMat {n : ℕ} (j k : Fin n) :
    Matrix.toEuclideanLin (xyPairGenMat j k) = xyPairOp j k := by
  ext ψ x
  have hψ : ψ = ∑ y : Fin n → Bool, ψ.ofLp y • ket y := by ext z; simp [ofLp_sum, ket_apply]
  conv_rhs => rw [hψ, map_sum]
  change (xyPairGenMat j k *ᵥ ψ.ofLp) x = _
  simp only [Matrix.mulVec, dotProduct, xyPairGenMat, Matrix.of_apply, map_smul, ofLp_sum,
    PiLp.smul_apply, smul_eq_mul, mul_comm]
private def xySwapMat {n : ℕ} (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x j ≠ x k ∧ y = bitFlip k (bitFlip j x) then 1 else 0
private def xyProjMat {n : ℕ} (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x j ≠ x k ∧ y = x then 1 else 0
private lemma xyPairGenMat_eq_two_smul_xySwapMat {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    xyPairGenMat j k = (2 : ℂ) • xySwapMat j k := by
  ext x y; change (pauliXOp j (pauliXOp k (ket y))).ofLp x +
      (pauliYOp j (pauliYOp k (ket y))).ofLp x =
    2 * if x j ≠ x k ∧ y = bitFlip k (bitFlip j x) then 1 else 0
  rw [pauliXOp_apply, pauliXOp_apply, pauliYOp_apply, pauliYOp_apply, ket_apply,
    bitFlip_ne x hjk.symm]
  by_cases hy : bitFlip k (bitFlip j x) = y
  · subst hy; cases x j <;> cases x k <;> simp <;> norm_num
  · simp [hy, Ne.symm hy]
private lemma xyPairGenMat_isHermitian {n : ℕ} (j k : Fin n) : (xyPairGenMat j k).IsHermitian := by
  by_cases hjk : j = k
  · subst hjk; ext x y
    change star ((pauliXOp j (pauliXOp j (ket x))).ofLp y +
        (pauliYOp j (pauliYOp j (ket x))).ofLp y) =
      (pauliXOp j (pauliXOp j (ket y))).ofLp x + (pauliYOp j (pauliYOp j (ket y))).ofLp x
    simp only [pauliXOp_apply, pauliYOp_apply, bitFlip_bitFlip, bitFlip_same, ket_apply]
    by_cases hxy : y = x
    · subst hxy; cases y j <;>
        simp only [↓reduceIte, bitSpin_false, bitSpin_true, Bool.not_false, Bool.not_true,
          Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, map_add, map_neg, map_mul,
          Complex.star_def, Complex.conj_I, map_one] <;> ring
    · simp [hxy, Ne.symm hxy]
  · rw [xyPairGenMat_eq_two_smul_xySwapMat hjk]; ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, xySwapMat, Matrix.of_apply,
      smul_eq_mul, star_mul', star_ofNat]; congr 1
    by_cases hxy : y = bitFlip k (bitFlip j x)
    · subst hxy; cases h1 : x j <;> cases h2 : x k <;>
        simp_all [bitFlip_pair_involutive j k x, bitFlip_eval, Ne.symm hjk]
    · simp [hxy, show x ≠ bitFlip k (bitFlip j y) from
        fun h ↦ hxy (by rw [h, bitFlip_pair_involutive j k y])]
private lemma xySwapMat_mul_self {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    xySwapMat j k * xySwapMat j k = xyProjMat j k := by
  ext x z; rw [Matrix.mul_apply]; by_cases hne : x j ≠ x k
  · rw [Finset.sum_eq_single (bitFlip k (bitFlip j x))]
    · by_cases hzx : z = x <;> cases h1 : x j <;> cases h2 : x k <;>
        simp_all [xySwapMat, xyProjMat, bitFlip_pair_involutive j k x, bitFlip_eval, hjk.symm]
    · intro y _ hy; simp [xySwapMat, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [xyProjMat, Matrix.of_apply, hne, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun y _ ↦ by simp [xySwapMat, hne]
private lemma xyProjMat_mul_xySwapMat {n : ℕ} (j k : Fin n) :
    xyProjMat j k * xySwapMat j k = xySwapMat j k := by
  ext x z; rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases hne : x j ≠ x k <;> by_cases hz : z = bitFlip k (bitFlip j x) <;>
      simp [xyProjMat, xySwapMat, hne, hz]
  · intro y _ hy; simp [xyProjMat, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix of $U_M^{(j, k)}(\phi) := \exp(-i \frac{\phi}{2}(X_j X_k + Y_j Y_k))$. -/
noncomputable def xyPairRotMat {n : ℕ} (j k : Fin n) (φ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * ((φ : ℂ) / 2)) • xyPairGenMat j k)
@[simp] lemma xyPairRotMat_zero {n : ℕ} (j k : Fin n) : xyPairRotMat j k 0 = 1 := by
  simp [xyPairRotMat]

/-- Linear operator of $U_M^{(j, k)}(\phi)$ on `QubitSpace n`. -/
noncomputable def xyPairRotOp {n : ℕ} (j k : Fin n) (φ : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (xyPairRotMat j k φ)
@[simp] lemma xyPairRotOp_zero {n : ℕ} (j k : Fin n) : xyPairRotOp j k 0 = LinearMap.id := by
  ext ψ x; simp [xyPairRotOp]

/-- Every excitation-preserving rotation matrix `xyPairRotMat j k φ` is unitary. -/
theorem xyPairRotMat_mem_unitaryGroup {n : ℕ} (j k : Fin n) (φ : ℝ) :
    xyPairRotMat j k φ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  set A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (-Complex.I * ((φ : ℂ) / 2)) • xyPairGenMat j k
  have hskew : Aᴴ = -A := by
    ext x y; have hH := congrFun (congrFun (xyPairGenMat_isHermitian j k).eq x) y
    simp only [A, Matrix.conjTranspose_smul, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, hH,
      star_mul, star_neg, Complex.star_def, Complex.conj_I, star_div₀, Complex.conj_ofReal,
      map_ofNat]; ring
  change NormedSpace.exp A * (NormedSpace.exp A)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hskew,
    ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- `xyPairRotMat j k φ` bundled in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def xyPairRotUnitary {n : ℕ} (j k : Fin n) (φ : ℝ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨xyPairRotMat j k φ, xyPairRotMat_mem_unitaryGroup j k φ⟩
private lemma xyPairRotMat_eq_of_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) :
    xyPairRotMat j k φ = (1 - xyProjMat j k) + Complex.cos φ • xyProjMat j k -
      (Complex.I * Complex.sin φ) • xySwapMat j k := by
  set S := xySwapMat j k; set P := xyProjMat j k
  set P0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := 1 - P
  set Ppos : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (2⁻¹ : ℂ) • (P + S)
  set Pneg : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (2⁻¹ : ℂ) • (P - S)
  set z : ℂ := -Complex.I * (φ : ℂ)
  have hgen : (-Complex.I * ((φ : ℂ) / 2)) • xyPairGenMat j k = z • S := by
    rw [xyPairGenMat_eq_two_smul_xySwapMat hjk, smul_smul]; congr 1; simp only [z]; ring
  have hP0S : P0 * S = 0 := by simp [P0, sub_mul, xyProjMat_mul_xySwapMat, S, P]
  have hPpS : Ppos * S = Ppos := by
    simp [Ppos, add_mul, xyProjMat_mul_xySwapMat, xySwapMat_mul_self hjk, add_comm, S, P]
  have hPmS : Pneg * S = -Pneg := by
    ext x y; simp only [Pneg, sub_mul, Matrix.smul_mul, xyProjMat_mul_xySwapMat,
      xySwapMat_mul_self hjk, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul,
      S, P]; ring
  have hpow : ∀ m : ℕ, (z • S) ^ m =
      (if m = 0 then (1 : ℂ) else 0) • P0 + z ^ m • Ppos + (-z) ^ m • Pneg := fun m ↦ by
    induction m with
    | zero =>
      ext x y; simp only [pow_zero, ↓reduceIte, one_smul, P0, Ppos, Pneg, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    | succ m ih =>
      rw [pow_succ, ih, Matrix.mul_smul, add_mul, add_mul, smul_mul_assoc _ P0 S,
        smul_mul_assoc (z ^ m) Ppos S, smul_mul_assoc ((-z) ^ m) Pneg S, hP0S, hPpS, hPmS]
      ext x y; simp only [Nat.succ_ne_zero, ↓reduceIte, zero_smul, smul_zero, zero_add, pow_succ,
        Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hmat_sum : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • (z • S) ^ m)
      (P0 + Complex.exp z • Ppos + Complex.exp (-z) • Pneg) := by
    refine Pi.hasSum.mpr fun r ↦ Pi.hasSum.mpr fun c ↦ ?_
    have hrc : ∀ m : ℕ, (((m.factorial : ℂ)⁻¹) • (z • S) ^ m) r c =
        (if m = 0 then P0 r c else 0) + (z ^ m / (m.factorial : ℂ)) * Ppos r c +
          ((-z) ^ m / (m.factorial : ℂ)) * Pneg r c := fun m ↦ by
      rw [hpow m]; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, div_eq_inv_mul]
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, inv_one]; ring
      · simp only [hm, ↓reduceIte, zero_mul]; ring
    simp_rw [hrc]
    have h2 : HasSum (fun m : ℕ ↦ (z ^ m / (m.factorial : ℂ)) * Ppos r c)
        (Complex.exp z * Ppos r c) := by
      rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp z).mul_right _
    have h3 : HasSum (fun m : ℕ ↦ ((-z) ^ m / (m.factorial : ℂ)) * Pneg r c)
        (Complex.exp (-z) * Pneg r c) := by
      rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp (-z)).mul_right _
    simpa [Matrix.add_apply, Matrix.smul_apply] using ((hasSum_ite_eq 0 (P0 r c)).add h2).add h3
  have hexp : xyPairRotMat j k φ = ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • (z • S) ^ m := by
    rw [xyPairRotMat, hgen]; exact congrFun (NormedSpace.exp_eq_tsum ℂ) (z • S)
  rw [hexp, hmat_sum.tsum_eq]
  have hexp1 : Complex.exp z = Complex.cos φ - Complex.I * Complex.sin φ := by
    have h := Complex.exp_mul_I (-(φ : ℂ)); rw [Complex.cos_neg, Complex.sin_neg] at h
    rw [← show (-(φ : ℂ)) * Complex.I = z by simp only [z]; ring, h]; ring
  have hexp2 : Complex.exp (-z) = Complex.cos φ + Complex.I * Complex.sin φ := by
    rw [← show (φ : ℂ) * Complex.I = -z by simp only [z]; ring, Complex.exp_mul_I]; ring
  ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hexp1,
    hexp2, P0, Ppos, Pneg]; ring

/-- Coordinate evaluation of `xyPairRotOp j k φ` for `j ≠ k`. -/
theorem xyPairRotOp_apply {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (xyPairRotOp j k φ ψ).ofLp x =
      if x j = x k then ψ.ofLp x else Complex.cos φ * ψ.ofLp x -
        Complex.I * Complex.sin φ * ψ.ofLp (bitFlip k (bitFlip j x)) := by
  change (xyPairRotMat j k φ *ᵥ ψ.ofLp) x = _
  rw [xyPairRotMat_eq_of_ne hjk φ, Matrix.mulVec, dotProduct]
  by_cases hxk : x j = x k
  · simp only [hxk, ↓reduceIte]; rw [Finset.sum_eq_single x]
    · simp [xyProjMat, xySwapMat, hxk]
    · intro y _ hy; simp [xyProjMat, xySwapMat, hxk, Matrix.one_apply_ne hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hxk, ↓reduceIte]
    have hswap_ne : bitFlip k (bitFlip j x) ≠ x := fun h ↦ by
      have hj := congrFun h j; simp only [bitFlip_eval, hjk, ↓reduceIte] at hj
      cases x j <;> simp_all
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hswap_ne, Finset.mem_univ (bitFlip k (bitFlip j x))⟩),
      Finset.sum_eq_zero fun y hy ↦ by
        have hy1 : y ≠ bitFlip k (bitFlip j x) := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp [xyProjMat, xySwapMat, hy1, hy2, Matrix.one_apply_ne hy2.symm], add_zero]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne hswap_ne.symm, xyProjMat, xySwapMat, Matrix.of_apply, ne_eq, hxk,
      not_false_eq_true, and_true, true_and, ↓reduceIte, hswap_ne, hswap_ne.symm, smul_eq_mul]; ring

/-- Action of `xyPairRotOp j k φ` on `oneHotKet j` when `j ≠ k`. -/
theorem xyPairRotOp_oneHotKet_left {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) :
    xyPairRotOp j k φ (oneHotKet j) =
      Complex.cos φ • oneHotKet j - (Complex.I * Complex.sin φ) • oneHotKet k := by
  ext x; rw [xyPairRotOp_apply hjk]
  have hiff : bitFlip k (bitFlip j x) = oneHotBitstring j ↔ x = oneHotBitstring k :=
    ⟨fun h ↦ by
      have h1 := congrArg (fun z ↦ bitFlip k (bitFlip j z)) h
      rwa [bitFlip_pair_involutive j k x, bitFlip_pair_oneHot hjk] at h1,
     fun h ↦ by rw [h, bitFlip_comm j k, bitFlip_pair_oneHot hjk.symm]⟩
  by_cases hxj : x = oneHotBitstring j
  · subst hxj
    simp [hjk.symm, hiff, show oneHotBitstring j ≠ oneHotBitstring k from
      fun h ↦ hjk (oneHotBitstring_injective h)]
  · by_cases hxk : x = oneHotBitstring k
    · subst hxk; simp [hjk, hxj, hiff]
    · simp only [oneHotKet_apply, hxj, hxk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, mul_zero, sub_zero, hiff]; split_ifs <;> ring

/-- `xyPairRotOp j k φ` fixes `oneHotKet m` whenever $m \notin \{j, k\}$. -/
theorem xyPairRotOp_oneHotKet_of_ne {n : ℕ} {j k m : Fin n} (hjk : j ≠ k) (hmj : m ≠ j)
    (hmk : m ≠ k) (φ : ℝ) : xyPairRotOp j k φ (oneHotKet m) = oneHotKet m := by
  ext x; rw [xyPairRotOp_apply hjk]
  by_cases hxm : x = oneHotBitstring m
  · subst hxm; simp [hmj.symm, hmk.symm]
  · split_ifs with hxk
    · rfl
    · have hnflip : bitFlip k (bitFlip j x) ≠ oneHotBitstring m := fun h ↦ by
        have hj := congrFun h j; have hk := congrFun h k
        simp only [bitFlip_eval, hjk, hjk.symm, ↓reduceIte, oneHotBitstring_apply, hmj.symm,
          hmk.symm, decide_false, Bool.not_eq_false'] at hj hk; exact hxk (hj.trans hk.symm)
      simp [oneHotKet_apply, hxm, hnflip]

/-- `xyPairRotOp j k φ` preserves the $\ell^2$ norm on `QubitSpace n`. -/
theorem norm_xyPairRotOp {n : ℕ} (j k : Fin n) (φ : ℝ) (ψ : QubitSpace n) :
    ‖xyPairRotOp j k φ ψ‖ = ‖ψ‖ := by
  let U := xyPairRotUnitary j k φ
  have hmul : Matrix.toEuclideanLin U.1ᴴ (Matrix.toEuclideanLin U.1 ψ) = ψ := by
    ext a; exact (congrFun (Matrix.mulVec_mulVec ψ.ofLp U.1ᴴ U.1) a).trans
      (by rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
          exact congrFun (Matrix.one_mulVec ψ.ofLp) a)
  have hinner : ⟪xyPairRotOp j k φ ψ, xyPairRotOp j k φ ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    change ⟪Matrix.toEuclideanLin U.1 ψ, Matrix.toEuclideanLin U.1 ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

lemma xyPairRotOp_neg_comp_self {n : ℕ} (j k : Fin n) (φ : ℝ) :
    xyPairRotOp j k (-φ) ∘ₗ xyPairRotOp j k φ = LinearMap.id := by
  have hexp : xyPairRotMat j k (-φ) * xyPairRotMat j k φ = 1 := by
    rw [xyPairRotMat, xyPairRotMat]
    set A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      (-Complex.I * ((φ : ℂ) / 2)) • xyPairGenMat j k
    have hneg : (-Complex.I * (((-φ : ℝ) : ℂ) / 2)) • xyPairGenMat j k = -A := by
      rw [Complex.ofReal_neg, neg_div, mul_neg, neg_smul]
    rw [hneg, ← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  ext ψ x; exact (congrFun (Matrix.mulVec_mulVec ψ.ofLp (xyPairRotMat j k (-φ))
    (xyPairRotMat j k φ)) x).trans (by rw [hexp]; exact congrFun (Matrix.one_mulVec ψ.ofLp) x)

/-- Excitation-preserving rotation `xyPairRotOp j k φ` bundled as a `LinearIsometryEquiv`. -/
noncomputable def xyPairRotLinearIsometryEquiv {n : ℕ} (j k : Fin n) (φ : ℝ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofLinearMap (xyPairRotOp j k φ) (xyPairRotOp j k (-φ))
    (by simpa using xyPairRotOp_neg_comp_self j k (-φ)) (xyPairRotOp_neg_comp_self j k φ)
  norm_map' := norm_xyPairRotOp j k φ

@[simp] lemma xyPairRotLinearIsometryEquiv_apply {n : ℕ} (j k : Fin n) (φ : ℝ)
    (ψ : QubitSpace n) : xyPairRotLinearIsometryEquiv j k φ ψ = xyPairRotOp j k φ ψ := rfl

end XYPairRotation

/-! ### 2. Hardware-friendly CX · CRY alternative -/

section HardwareAlternative

/-- Controlled-$X$ (`CNOT`) linear operator $\mathrm{CX}_{\mathrm{ctrl} \to \mathrm{targ}}$ on
`QubitSpace n`. -/
def cnotOp {n : ℕ} (ctrl targ : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (if x ctrl then bitFlip targ x else x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma cnotOp_apply {n : ℕ} (ctrl targ : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (cnotOp ctrl targ ψ).ofLp x = ψ.ofLp (if x ctrl then bitFlip targ x else x) := rfl

lemma cnotBit_involutive {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ) :
    Function.Involutive (fun x : Fin n → Bool ↦ if x ctrl then bitFlip targ x else x) := fun x ↦ by
  by_cases hx : x ctrl <;> simp [hx, bitFlip_ne _ hne, bitFlip_bitFlip]

private lemma cnotOp_ket {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ) (z : Fin n → Bool) :
    cnotOp ctrl targ (ket z) = ket (if z ctrl then bitFlip targ z else z) := by
  ext y; rw [cnotOp_apply, ket_apply, ket_apply]
  congr 1; exact propext ⟨fun h ↦ h ▸ (cnotBit_involutive hne y).symm,
    fun h ↦ h ▸ cnotBit_involutive hne z⟩

/-- Controlled-$R_Y(\theta)$ operator $\mathrm{CRY}_{\mathrm{ctrl} \to \mathrm{targ}}(\theta)$. -/
noncomputable def cryOp {n : ℕ} (ctrl targ : Fin n) (θ : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if x ctrl then (Real.cos (θ / 2) : ℂ) * ψ.ofLp x -
      (Real.sin (θ / 2) : ℂ) * (bitSpin (x targ) : ℂ) * ψ.ofLp (bitFlip targ x) else ψ.ofLp x
  map_add' _ _ := by ext x; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> ring

@[simp] lemma cryOp_apply {n : ℕ} (ctrl targ : Fin n) (θ : ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (cryOp ctrl targ θ ψ).ofLp x = if x ctrl then (Real.cos (θ / 2) : ℂ) * ψ.ofLp x -
      (Real.sin (θ / 2) : ℂ) * (bitSpin (x targ) : ℂ) * ψ.ofLp (bitFlip targ x) else ψ.ofLp x := rfl

private lemma cryOp_ket_of_false {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) {x : Fin n → Bool}
    (hxj : x j = false) : cryOp j k θ (ket x) = ket x := by
  ext y; rw [cryOp_apply]; by_cases hyj : y j
  · have h1 : y ≠ x := fun h ↦ by subst h; simp [hxj] at hyj
    have h2 : bitFlip k y ≠ x := fun h ↦ by
      have := congrFun h j; rw [bitFlip_ne _ hjk, hyj, hxj] at this; cases this
    simp [hyj, ket_apply, h1, h2]
  · simp [hyj]

private lemma cryOp_ket_of_true_false {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ)
    {x : Fin n → Bool} (hxj : x j = true) (hxk : x k = false) :
    cryOp j k θ (ket x) =
      (Real.cos (θ / 2) : ℂ) • ket x + (Real.sin (θ / 2) : ℂ) • ket (bitFlip k x) := by
  ext y; rw [cryOp_apply]; simp only [ket_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hiff : bitFlip k y = x ↔ y = bitFlip k x :=
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  by_cases hyj : y j
  · rcases eq_or_ne y x with rfl | hyx
    · simp [hyj, hiff, show y ≠ bitFlip k y from fun h ↦ by
        have := congrFun h k; simp [hxk] at this]
    · rcases eq_or_ne y (bitFlip k x) with rfl | hyf
      · simp [bitFlip_ne _ hjk, hxj, hyx, hxk]
      · simp [hyj, hyx, hyf, hiff]
  · simp [hyj, show y ≠ x from fun h ↦ hyj (h ▸ hxj),
      show y ≠ bitFlip k x from fun h ↦ hyj (by rw [h, bitFlip_ne _ hjk, hxj])]

/-- Two-qubit primitive $\tilde{U}^{(j, k)}(\theta) := \mathrm{CX}_{k \to j} \circ
\mathrm{CRY}_{j \to k}(\theta)$. -/
noncomputable def hwPairRotOp {n : ℕ} (j k : Fin n) (θ : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  cnotOp k j ∘ₗ cryOp j k θ

lemma cryOp_neg_comp_self {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) :
    cryOp j k (-θ) ∘ₗ cryOp j k θ = LinearMap.id := by
  ext ψ x; simp only [LinearMap.comp_apply, LinearMap.id_apply, cryOp_apply]
  by_cases hxj : x j
  · have hfj : bitFlip k x j = true := by rw [bitFlip_ne _ hjk]; exact hxj
    have hsf : (bitSpin (bitFlip k x k) : ℂ) = -(bitSpin (x k) : ℂ) := by
      rw [bitFlip_same]; cases x k <;> simp
    have htr : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    simp only [hxj, hfj, ↓reduceIte, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      bitFlip_bitFlip, hsf]
    cases x k <;>
      simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg] <;>
      linear_combination ψ.ofLp x * htr
  · simp [hxj]

/-- For distinct wires `j ≠ k`, `hwPairRotOp j k θ` preserves the $\ell^2$ norm. -/
theorem norm_hwPairRotOp {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) (ψ : QubitSpace n) :
    ‖hwPairRotOp j k θ ψ‖ = ‖ψ‖ := by
  have hcnot : ∀ φ : QubitSpace n, ‖cnotOp k j φ‖ = ‖φ‖ := fun φ ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (cnotBit_involutive hjk.symm).toPerm (fun x ↦ ‖φ.ofLp x‖ ^ 2))
  have hadj : ∀ φ η : QubitSpace n, ⟪cryOp j k θ φ, η⟫_ℂ = ⟪φ, cryOp j k (-θ) η⟫_ℂ := fun φ η ↦ by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0); rw [PiLp.inner_apply, PiLp.inner_apply]
    have hdouble : ∀ f : (Fin n → Bool) → ℂ, (2 : ℂ) * ∑ x, f x = ∑ x, (f x + f (bitFlip k x)) :=
      fun f ↦ by rw [two_mul, Finset.sum_add_distrib, ← Equiv.sum_comp (bitFlipEquiv k)]; rfl
    rw [hdouble, hdouble]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, cryOp_apply, bitFlip_ne x hjk, bitFlip_bitFlip, bitFlip_same,
      neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    cases x j <;> cases x k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, bitSpin_false,
        bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, map_sub, map_mul, map_one, map_neg,
        Complex.conj_ofReal] <;> ring
  have hcry : ∀ φ : QubitSpace n, ‖cryOp j k θ φ‖ = ‖φ‖ := fun φ ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        hadj, ← LinearMap.comp_apply, cryOp_neg_comp_self hjk, LinearMap.id_apply])
  rw [hwPairRotOp, LinearMap.comp_apply, hcnot, hcry]

/-- Hardware-friendly two-qubit gate `hwPairRotOp j k θ` (`j ≠ k`) as a `LinearIsometryEquiv`. -/
noncomputable def hwPairRotLinearIsometryEquiv {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    have hcnot : cnotOp k j ∘ₗ cnotOp k j = LinearMap.id := by
      ext ψ x; exact congrArg ψ.ofLp (cnotBit_involutive hjk.symm x)
    LinearEquiv.ofLinearMap (hwPairRotOp j k θ) (cryOp j k (-θ) ∘ₗ cnotOp k j)
      (by ext1 ψ; dsimp [hwPairRotOp]
          have hcry : cryOp j k θ ∘ₗ cryOp j k (-θ) = LinearMap.id := by
            simpa using cryOp_neg_comp_self hjk (-θ)
          rw [← LinearMap.comp_apply (cryOp j k θ), hcry, LinearMap.id_apply,
            ← LinearMap.comp_apply (cnotOp k j), hcnot, LinearMap.id_apply])
      (by ext1 ψ; dsimp [hwPairRotOp]
          rw [← LinearMap.comp_apply (cnotOp k j), hcnot, LinearMap.id_apply,
            ← LinearMap.comp_apply (cryOp j k (-θ)), cryOp_neg_comp_self hjk, LinearMap.id_apply])
  norm_map' := norm_hwPairRotOp hjk θ

@[simp] lemma hwPairRotLinearIsometryEquiv_apply {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ)
    (ψ : QubitSpace n) : hwPairRotLinearIsometryEquiv hjk θ ψ = hwPairRotOp j k θ ψ := rfl

/-- Action of `hwPairRotOp j k θ` (`j ≠ k`) on computational basis kets with $x_j = 1, x_k = 0$. -/
theorem hwPairRotOp_ket_true_false {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ)
    {x : Fin n → Bool} (hxj : x j = true) (hxk : x k = false) :
    hwPairRotOp j k θ (ket x) = (Real.cos (θ / 2) : ℂ) • ket x +
      (Real.sin (θ / 2) : ℂ) • ket (bitFlip k (bitFlip j x)) := by
  rw [hwPairRotOp, LinearMap.comp_apply, cryOp_ket_of_true_false hjk θ hxj hxk,
    map_add, map_smul, map_smul, cnotOp_ket hjk.symm, cnotOp_ket hjk.symm]
  simp [hxk, bitFlip_same, bitFlip_comm k j x]

/-- For `j ≠ k`, `hwPairRotOp j k θ` fixes any computational basis ket with $x_j = 0, x_k = 0$. -/
theorem hwPairRotOp_ket_false_false {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ)
    {x : Fin n → Bool} (hxj : x j = false) (hxk : x k = false) :
    hwPairRotOp j k θ (ket x) = ket x := by
  rw [hwPairRotOp, LinearMap.comp_apply, cryOp_ket_of_false hjk θ hxj, cnotOp_ket hjk.symm]
  simp [hxk]

/-- With $\theta = 2\phi$ and `j ≠ k`, `hwPairRotOp j k (2 * φ)` maps `oneHotKet j` to
$\cos\phi\,|e_j\rangle + \sin\phi\,|e_k\rangle$. -/
theorem hwPairRotOp_oneHotKet_left {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) :
    hwPairRotOp j k (2 * φ) (oneHotKet j) =
      (Real.cos φ : ℂ) • oneHotKet j + (Real.sin φ : ℂ) • oneHotKet k := by
  have hhalf : (2 * φ) / 2 = φ := by ring
  simpa [oneHotKet_def, bitFlip_pair_oneHot hjk, hhalf] using
    hwPairRotOp_ket_true_false hjk (2 * φ) (x := oneHotBitstring j) (by simp) (by simp [hjk.symm])
end HardwareAlternative

/-! ### 3. Single-block W-state preparation and cascade angle analysis -/
section SingleBlockWPrep

/-- Excitation-preserving cascade angle $\phi_k = \arccos(1 / \sqrt{n - k})$. -/
noncomputable def wBlockAngle (n k : ℕ) : ℝ := Real.arccos ((Real.sqrt (n - k : ℕ))⁻¹)
/-- Doubled cascade angle $\theta_k = 2 \arccos(1 / \sqrt{n - k})$. -/
noncomputable def wBlockTheta (n k : ℕ) : ℝ := 2 * wBlockAngle n k
/-- Phased $W_n$ state $\frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} (-i)^k |e_k\rangle$. -/
noncomputable def phasedWState (n : ℕ) : QubitSpace n :=
  ((Real.sqrt n : ℝ) : ℂ)⁻¹ • ∑ k : Fin n, (-Complex.I) ^ k.1 • oneHotKet k
@[simp] lemma phasedWState_mem_oneHotSubspace (n : ℕ) : phasedWState n ∈ oneHotSubspace n :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (oneHotKet_mem_oneHotSubspace k))

/-- Sequential composition of `m` linear cascade steps `step k` whenever $k + 1 < n$. -/
def cascadeLinearOp {V : Type*} [AddCommMonoid V] [Module ℂ V] (n : ℕ)
    (step : (k : ℕ) → k + 1 < n → V →ₗ[ℂ] V) : ℕ → (V →ₗ[ℂ] V)
  | 0 => LinearMap.id
  | m + 1 =>
      let prev := cascadeLinearOp n step m; if hm : m + 1 < n then step m hm ∘ₗ prev else prev
@[simp] lemma cascadeLinearOp_zero {V : Type*} [AddCommMonoid V] [Module ℂ V] (n : ℕ)
    (step : (k : ℕ) → k + 1 < n → V →ₗ[ℂ] V) : cascadeLinearOp n step 0 = LinearMap.id := rfl
@[simp] lemma cascadeLinearOp_succ {V : Type*} [AddCommMonoid V] [Module ℂ V] (n : ℕ)
    (step : (k : ℕ) → k + 1 < n → V →ₗ[ℂ] V) (m : ℕ) :
    cascadeLinearOp n step (m + 1) =
      if hm : m + 1 < n then step m hm ∘ₗ cascadeLinearOp n step m else
        cascadeLinearOp n step m := rfl

private lemma pauliXOp_zero_ket_false {n : ℕ} (hn : 1 ≤ n) :
    pauliXOp ⟨0, hn⟩ (ket (fun _ : Fin n ↦ false)) = oneHotKet ⟨0, hn⟩ := by
  ext x; rw [pauliXOp_apply, ket_apply, oneHotKet_apply]
  congr 1; refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext j; have hj0 := congrFun h j; by_cases hj : j = ⟨0, hn⟩
    · subst hj; rw [bitFlip_same] at hj0; simpa using Bool.eq_true_of_not_eq_false' hj0
    · rw [bitFlip_ne _ hj] at hj0; simp [hj, hj0]
  · subst h; ext j; by_cases hj : j = ⟨0, hn⟩ <;> simp [hj, bitFlip_eval]

/-- Literal $U_M^{(k, k+1)}(\theta_k)$ cascade state using $\theta_k = 2 \arccos(1 / \sqrt{n - k})$
from $X_0 |0\rangle^{\otimes n}$. -/
noncomputable def oneHotBlockPrepareLiteral (n : ℕ) : QubitSpace n :=
  if hn : 1 ≤ n then
    cascadeLinearOp n (fun k hk ↦ xyPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockTheta n k))
      (n - 1) (pauliXOp ⟨0, hn⟩ (ket (fun _ ↦ false))) else 0

/-- On `QubitSpace 3`, no real-angle cascade
$U_M^{(1, 2)}(\phi_1) U_M^{(0, 1)}(\phi_0) X_0 |000\rangle$ equals $c \cdot |W_3\rangle$. -/
theorem xyPairRotOp_cascade_three_ne_smul_wState (φ₀ φ₁ : ℝ) (c : ℂ) :
    xyPairRotOp (1 : Fin 3) (2 : Fin 3) φ₁ (xyPairRotOp (0 : Fin 3) (1 : Fin 3) φ₀
      (pauliXOp (0 : Fin 3) (ket (fun _ : Fin 3 ↦ false)))) ≠ c • wState 3 := by
  intro h
  have hx0 : pauliXOp (0 : Fin 3) (ket (fun _ : Fin 3 ↦ false)) = oneHotKet (0 : Fin 3) :=
    pauliXOp_zero_ket_false (by omega : 1 ≤ 3)
  have hnormL : ‖xyPairRotOp (1 : Fin 3) (2 : Fin 3) φ₁ (xyPairRotOp (0 : Fin 3) (1 : Fin 3) φ₀
      (pauliXOp (0 : Fin 3) (ket (fun _ : Fin 3 ↦ false))))‖ = 1 := by
    rw [norm_xyPairRotOp, norm_xyPairRotOp, hx0,
      (isNormalizedState_oneHotKet (0 : Fin 3)).norm_eq_one]
  have hc_norm : ‖c‖ = 1 := by
    rw [← show ‖c • wState 3‖ = ‖c‖ by
      rw [norm_smul, (isNormalizedState_wState (by omega : 0 < 3)).norm_eq_one, mul_one], ← h,
      hnormL]
  rw [hx0, xyPairRotOp_oneHotKet_left (by decide), map_sub, map_smul, map_smul,
    xyPairRotOp_oneHotKet_of_ne (by decide) (by decide) (by decide),
    xyPairRotOp_oneHotKet_left (by decide)] at h
  have he0 := congrArg (fun ψ : QubitSpace 3 ↦ ψ.ofLp (oneHotBitstring 0)) h
  have he1 := congrArg (fun ψ : QubitSpace 3 ↦ ψ.ofLp (oneHotBitstring 1)) h
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, oneHotKet_apply, oneHotBitstring_inj,
    Fin.isValue, ↓reduceIte, wState_apply, Fin.sum_univ_three, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at he0 he1
  have heq : (Real.cos φ₀ : ℂ) = -Complex.I * (Real.sin φ₀ : ℂ) * (Real.cos φ₁ : ℂ) := by
    linear_combination he0 - he1
  have hcos0 : Real.cos φ₀ = 0 := by simpa [← Complex.ofReal_cos] using congrArg Complex.re heq
  rw [hcos0] at he0; push_cast at he0
  have hinv_ne : (((Real.sqrt (3 : ℕ) : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hc0 : c = 0 := (mul_eq_zero.mp (show c * ((Real.sqrt (3 : ℕ) : ℝ) : ℂ)⁻¹ = 0 by
    linear_combination -he0)).resolve_right hinv_ne
  rw [hc0, norm_zero] at hc_norm; norm_num at hc_norm

/-- For $n = 3$, `oneHotBlockPrepareLiteral 3` does not equal `c • wState 3` for any $c \in ℂ$. -/
theorem oneHotBlockPrepareLiteral_three_ne_smul_wState (c : ℂ) :
    oneHotBlockPrepareLiteral 3 ≠ c • wState 3 := by
  rw [show oneHotBlockPrepareLiteral 3 = xyPairRotOp (1 : Fin 3) (2 : Fin 3) (wBlockTheta 3 1)
      (xyPairRotOp (0 : Fin 3) (1 : Fin 3) (wBlockTheta 3 0)
        (pauliXOp (0 : Fin 3) (ket (fun _ : Fin 3 ↦ false)))) by
    simp [oneHotBlockPrepareLiteral, cascadeLinearOp]]
  exact xyPairRotOp_cascade_three_ne_smul_wState (wBlockTheta 3 0) (wBlockTheta 3 1) c

/-- For $n = 3$, the literal doubled-angle $U_M$ cascade does not prepare `wState 3`. -/
theorem oneHotBlockPrepareLiteral_three_ne_wState : oneHotBlockPrepareLiteral 3 ≠ wState 3 := by
  simpa using oneHotBlockPrepareLiteral_three_ne_smul_wState 1

private lemma cascade_angle_identities {n m : ℕ} (hm : m + 1 < n) :
    ((Real.sqrt (((n - m : ℕ) : ℝ) / n) : ℝ) : ℂ) * (Real.cos (wBlockAngle n m) : ℂ) =
        ((Real.sqrt n : ℝ) : ℂ)⁻¹ ∧
      ((Real.sqrt (((n - m : ℕ) : ℝ) / n) : ℝ) : ℂ) * (Real.sin (wBlockAngle n m) : ℂ) =
        ((Real.sqrt (((n - (m + 1) : ℕ) : ℝ) / n) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast (by omega : 0 < n - m)
  have hsne : ((Real.sqrt (n - m : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hcos : Real.cos (wBlockAngle n m) = (Real.sqrt (n - m : ℕ))⁻¹ :=
    Real.cos_arccos (le_trans (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n - m))))
  have hsin : Real.sin (wBlockAngle n m) =
      Real.sqrt (n - (m + 1) : ℕ) / Real.sqrt (n - m : ℕ) := by
    rw [wBlockAngle, Real.sin_arccos]
    have hsq : 1 - ((Real.sqrt (n - m : ℕ))⁻¹) ^ 2 =
        ((n - (m + 1) : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) := by
      rw [inv_pow, Real.sq_sqrt hpos.le, show (n - m : ℕ) = (n - (m + 1)) + 1 by omega]
      push_cast; field_simp [hpos.ne']; ring
    rw [hsq, Real.sqrt_div (Nat.cast_nonneg _)]
  rw [hcos, hsin, Complex.ofReal_inv, Complex.ofReal_div]; refine ⟨?_, ?_⟩
  · rw [Real.sqrt_div hpos.le, Complex.ofReal_div]; field_simp [hsne]
  · rw [Real.sqrt_div hpos.le, Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div,
      Complex.ofReal_div]; field_simp [hsne]

/-- Single-block operator applying $X_0$ followed by $U_M^{(k, k+1)}(\phi_k)$. -/
noncomputable def oneHotBlockPrepareXYOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if hn : 1 ≤ n then
    cascadeLinearOp n (fun k hk ↦ xyPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockAngle n k))
      (n - 1) ∘ₗ pauliXOp ⟨0, hn⟩ else 0
@[simp] lemma oneHotBlockPrepareXYOp_def {n : ℕ} (hn : 1 ≤ n) : oneHotBlockPrepareXYOp n =
    cascadeLinearOp n (fun k hk ↦ xyPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockAngle n k))
      (n - 1) ∘ₗ pauliXOp ⟨0, hn⟩ := by simp [oneHotBlockPrepareXYOp, hn]

/-- State prepared by `oneHotBlockPrepareXYOp n` acting on $|0\rangle^{\otimes n}$. -/
noncomputable def oneHotBlockPrepareXY (n : ℕ) : QubitSpace n :=
  oneHotBlockPrepareXYOp n (ket (fun _ ↦ false))

/-- For every $n \ge 1$, `oneHotBlockPrepareXY n` prepares `phasedWState n`. -/
theorem oneHotBlockPrepareXY_eq_phasedWState {n : ℕ} (hn : 1 ≤ n) :
    oneHotBlockPrepareXY n = phasedWState n := by
  have hind : ∀ (m : ℕ) (hm : m < n),
      cascadeLinearOp n (fun k hk ↦ xyPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockAngle n k))
        m (pauliXOp ⟨0, hn⟩ (ket (fun _ ↦ false))) =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ •
        (∑ j : Fin m, (-Complex.I) ^ j.1 • oneHotKet ⟨j.1, j.2.trans hm⟩) +
      (((Real.sqrt (((n - m : ℕ) : ℝ) / n) : ℝ) : ℂ) * (-Complex.I) ^ m) • oneHotKet ⟨m, hm⟩ := by
    intro m; induction m with
    | zero =>
      intro hm; simp [cascadeLinearOp, pauliXOp_zero_ket_false,
        div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))]
    | succ m ih =>
      intro hm; simp only [cascadeLinearOp, hm, ↓reduceDIte, LinearMap.comp_apply]
      rw [ih (by omega), map_add, map_smul, map_sum]
      simp_rw [show ∀ j : Fin m, xyPairRotOp ⟨m, by omega⟩ ⟨m + 1, hm⟩ (wBlockAngle n m)
          ((-Complex.I) ^ j.1 • oneHotKet ⟨j.1, by omega⟩) =
          (-Complex.I) ^ j.1 • oneHotKet ⟨j.1, by omega⟩ from fun j ↦ by
        rw [map_smul, xyPairRotOp_oneHotKet_of_ne (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff, j.2.ne]) (by simp [Fin.ext_iff]; omega)]]
      rw [map_smul, xyPairRotOp_oneHotKet_left (by simp [Fin.ext_iff]), ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Fin.sum_univ_castSucc]
      obtain ⟨hc1, hc2⟩ := cascade_angle_identities hm; ext x
      simp only [Fin.val_castSucc, Fin.val_last, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, pow_succ]
      linear_combination ((-Complex.I) ^ m * (oneHotKet ⟨m, by omega⟩).ofLp x) * hc1 +
        (-((-Complex.I) ^ m * Complex.I * (oneHotKet ⟨m + 1, hm⟩).ofLp x)) * hc2
  rcases n with _ | m
  · omega
  · simp only [oneHotBlockPrepareXY, oneHotBlockPrepareXYOp, hn, ↓reduceDIte, LinearMap.comp_apply,
      Nat.add_sub_cancel]; rw [hind m (by omega), phasedWState]
    rw [show ((Real.sqrt (((m + 1 - m : ℕ) : ℝ) / (m + 1 : ℕ)) : ℝ) : ℂ) =
        ((Real.sqrt (m + 1 : ℕ) : ℝ) : ℂ)⁻¹ by
      rw [Nat.add_sub_cancel_left, Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div,
        Complex.ofReal_inv], Fin.sum_univ_castSucc, smul_add, mul_smul]; rfl

/-- For every $n \ge 1$ and $k : \mathrm{Fin}\,n$, `oneHotBlockPrepareXY n` has uniform one-hot Born
probability $n^{-1}$. -/
theorem bornProb_oneHotBlockPrepareXY_oneHotBitstring {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    bornProb (oneHotBlockPrepareXY n) (oneHotBitstring k) = (n : ℝ)⁻¹ := by
  rw [oneHotBlockPrepareXY_eq_phasedWState hn, bornProb_apply, phasedWState, PiLp.smul_apply,
    ofLp_sum, smul_eq_mul, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [PiLp.smul_apply, smul_eq_mul, oneHotKet_apply, ↓reduceIte, mul_one, norm_mul,
    norm_pow, norm_neg, Complex.norm_I, one_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg n), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- For every $n \ge 1$, `oneHotBlockPrepareXY n` has zero Born probability outside one-hot
bitstrings. -/
theorem bornProb_oneHotBlockPrepareXY_of_ne_oneHotBitstring {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Bool} (hx : ∀ k : Fin n, x ≠ oneHotBitstring k) :
    bornProb (oneHotBlockPrepareXY n) x = 0 := by
  rw [oneHotBlockPrepareXY_eq_phasedWState hn, bornProb_apply,
    (mem_oneHotSubspace_iff _).mp (phasedWState_mem_oneHotSubspace n) x hx, norm_zero, sq, zero_mul]

/-- Single-qubit $Z$-phase correction operator $\prod_{j=0}^{n-1} S_j^j$ removing $(-i)^k$ phases.
-/
noncomputable def sitePhaseCorrectionOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦ (∏ j : Fin n, if x j then Complex.I ^ j.1 else 1) * ψ.ofLp x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

/-- Phase-corrected single-block $U_M^{(k, k+1)}(\phi_k)$ encoder operator. -/
noncomputable def oneHotBlockPrepareXYPhasedOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  sitePhaseCorrectionOp n ∘ₗ oneHotBlockPrepareXYOp n
@[simp] lemma oneHotBlockPrepareXYPhasedOp_apply (n : ℕ) (ψ : QubitSpace n) :
    oneHotBlockPrepareXYPhasedOp n ψ = sitePhaseCorrectionOp n (oneHotBlockPrepareXYOp n ψ) := rfl

/-- State prepared by `oneHotBlockPrepareXYPhasedOp n` acting on $|0\rangle^{\otimes n}$. -/
noncomputable def oneHotBlockPrepareXYPhased (n : ℕ) : QubitSpace n :=
  oneHotBlockPrepareXYPhasedOp n (ket (fun _ ↦ false))
@[simp] lemma oneHotBlockPrepareXYPhased_def (n : ℕ) :
    oneHotBlockPrepareXYPhased n = oneHotBlockPrepareXYPhasedOp n (ket (fun _ ↦ false)) := rfl

/-- For every $n \ge 1$, `oneHotBlockPrepareXYPhased n` prepares exact `wState n`. -/
theorem oneHotBlockPrepareXYPhased_eq_wState {n : ℕ} (hn : 1 ≤ n) :
    oneHotBlockPrepareXYPhased n = wState n := by
  change sitePhaseCorrectionOp n (oneHotBlockPrepareXY n) = wState n
  rw [oneHotBlockPrepareXY_eq_phasedWState hn, phasedWState, map_smul, map_sum, wState_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]; ext x
  change (-Complex.I) ^ k.1 * ((∏ j : Fin n, if x j then Complex.I ^ j.1 else 1) *
      (oneHotKet k).ofLp x) = (oneHotKet k).ofLp x
  by_cases hx : x = oneHotBitstring k
  · subst hx; rw [oneHotKet_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]]
    simp only [oneHotBitstring_apply, decide_true, ↓reduceIte, mul_one, ← mul_pow, neg_mul,
      Complex.I_mul_I, neg_neg, one_pow]
  · simp [oneHotKet_apply, hx]

/-- Hardware-friendly single-block $W_n$ encoder operator applying $X_0$ followed by
$\tilde{U}^{(k, k+1)}(\theta_k)$. -/
noncomputable def oneHotBlockPrepareHWOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if hn : 1 ≤ n then
    cascadeLinearOp n (fun k hk ↦ hwPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockTheta n k))
      (n - 1) ∘ₗ pauliXOp ⟨0, hn⟩ else 0

/-- State prepared by `oneHotBlockPrepareHWOp n` acting on $|0\rangle^{\otimes n}$. -/
noncomputable def oneHotBlockPrepareHW (n : ℕ) : QubitSpace n :=
  oneHotBlockPrepareHWOp n (ket (fun _ ↦ false))

/-- For every $n \ge 1$, `oneHotBlockPrepareHW n` prepares exact `wState n` directly. -/
theorem oneHotBlockPrepareHW_eq_wState {n : ℕ} (hn : 1 ≤ n) :
    oneHotBlockPrepareHW n = wState n := by
  have hind : ∀ (m : ℕ) (hm : m < n),
      cascadeLinearOp n (fun k hk ↦ hwPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockTheta n k))
        m (pauliXOp ⟨0, hn⟩ (ket (fun _ ↦ false))) =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ • (∑ j : Fin m, oneHotKet ⟨j.1, j.2.trans hm⟩) +
      ((Real.sqrt (((n - m : ℕ) : ℝ) / n) : ℝ) : ℂ) • oneHotKet ⟨m, hm⟩ := by
    intro m; induction m with
    | zero =>
      intro hm; simp [cascadeLinearOp, pauliXOp_zero_ket_false,
        div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))]
    | succ m ih =>
      intro hm; simp only [cascadeLinearOp, hm, ↓reduceDIte, LinearMap.comp_apply]
      rw [ih (by omega), map_add, map_smul, map_sum]
      simp_rw [show ∀ j : Fin m,
          hwPairRotOp ⟨m, by omega⟩ ⟨m + 1, hm⟩ (wBlockTheta n m) (oneHotKet ⟨j.1, by omega⟩) =
            oneHotKet ⟨j.1, by omega⟩ from fun j ↦ by
        simpa [oneHotKet_def] using hwPairRotOp_ket_false_false (j := ⟨m, by omega⟩)
          (k := ⟨m + 1, hm⟩) (by simp [Fin.ext_iff]) (wBlockTheta n m)
          (x := oneHotBitstring ⟨j.1, by omega⟩) (by simp [Fin.ext_iff, j.2.ne.symm])
          (by simp [Fin.ext_iff]; omega)]
      rw [map_smul, wBlockTheta,
        hwPairRotOp_oneHotKet_left (j := ⟨m, by omega⟩) (k := ⟨m + 1, hm⟩) (by simp [Fin.ext_iff]),
        Fin.sum_univ_castSucc]
      obtain ⟨hc1, hc2⟩ := cascade_angle_identities hm; ext x
      simp only [Fin.val_castSucc, Fin.val_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        ((oneHotKet ⟨m, by omega⟩).ofLp x) * hc1 + ((oneHotKet ⟨m + 1, hm⟩).ofLp x) * hc2
  rcases n with _ | m
  · omega
  · simp only [oneHotBlockPrepareHW, oneHotBlockPrepareHWOp, hn, ↓reduceDIte, LinearMap.comp_apply,
      Nat.add_sub_cancel]; rw [hind m (by omega), wState_def]
    rw [show ((Real.sqrt (((m + 1 - m : ℕ) : ℝ) / (m + 1 : ℕ)) : ℝ) : ℂ) =
        ((Real.sqrt (m + 1 : ℕ) : ℝ) : ℂ)⁻¹ by
      rw [Nat.add_sub_cancel_left, Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div,
        Complex.ofReal_inv], Fin.sum_univ_castSucc, smul_add]; rfl
end SingleBlockWPrep

/-! ### 4. Multi-block W-state preparation -/
section MultiBlockWPrep

/-- Restriction of $x : \mathrm{Fin}\,(m \cdot n) \to \mathrm{Bool}$ to block $b$. -/
def blockSlice {m n : ℕ} (b : Fin m) (x : Fin (m * n) → Bool) : Fin n → Bool :=
  fun j ↦ x (blockWireEquiv m n (b, j))
lemma blockSlice_apply {m n : ℕ} (b : Fin m) (x : Fin (m * n) → Bool) (j : Fin n) :
    blockSlice b x j = x (blockWireEquiv m n (b, j)) := rfl

@[simp] lemma blockSlice_blockOneHotBitstring {m n : ℕ} (z : Fin m → Fin n) (b : Fin m) :
    blockSlice b (blockOneHotBitstring z) = oneHotBitstring (z b) :=
  blockOneHotBitstring_comp_blockWireEquiv z b
private lemma eq_blockOneHotBitstring_iff {m n : ℕ} (x : Fin (m * n) → Bool) (z : Fin m → Fin n) :
    x = blockOneHotBitstring z ↔ ∀ b : Fin m, blockSlice b x = oneHotBitstring (z b) :=
  ⟨fun h b ↦ h ▸ blockSlice_blockOneHotBitstring z b, fun h ↦ by
    ext w; obtain ⟨⟨b, j⟩, rfl⟩ := (blockWireEquiv m n).surjective w
    exact (congrFun (h b) j).trans (congrFun (blockSlice_blockOneHotBitstring z b) j).symm⟩

/-- Blockwise tensor-product state $\bigotimes_{b=0}^{m-1} \psi_b$ in `QubitSpace (m * n)`. -/
noncomputable def multiBlockTensorState {m n : ℕ} (ψ : Fin m → QubitSpace n) : QubitSpace (m * n) :=
  WithLp.toLp 2 fun x ↦ ∏ b : Fin m, (ψ b).ofLp (blockSlice b x)
@[simp] lemma multiBlockTensorState_ket_false (m n : ℕ) :
    multiBlockTensorState (fun _ : Fin m ↦ ket (fun _ : Fin n ↦ false)) =
      ket (fun _ : Fin (m * n) ↦ false) := by
  ext x; simp only [multiBlockTensorState, WithLp.ofLp_toLp, ket_apply]
  by_cases hx : x = fun _ ↦ false
  · subst hx; simp only [↓reduceIte]; exact Finset.prod_eq_one fun _ _ ↦ by simp; rfl
  · simp only [hx, ↓reduceIte]
    have hne : ∃ b : Fin m, blockSlice b x ≠ fun _ ↦ false := by
      by_contra hno; push Not at hno; apply hx; ext w
      obtain ⟨⟨b, j⟩, rfl⟩ := (blockWireEquiv m n).surjective w; exact congrFun (hno b) j
    obtain ⟨b, hb⟩ := hne; exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

/-- The $m$-fold blockwise tensor product $\bigotimes_{b=0}^{m-1} |W_n\rangle$ coincides with
`ceQaoaInitState m n`. -/
theorem multiBlockTensorState_wState_eq_ceQaoaInitState (m n : ℕ) :
    multiBlockTensorState (fun _ : Fin m ↦ wState n) = ceQaoaInitState m n := by
  have hsqrt : (Real.sqrt n) ^ m = Real.sqrt ((n : ℝ) ^ m) := by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg n) m), ih]
  ext x; simp only [multiBlockTensorState, WithLp.ofLp_toLp, wState_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ceQaoaInitState_def, PiLp.smul_apply, ofLp_sum, smul_eq_mul, blockOneHotKet_apply]
  rw [inv_pow, ← Complex.ofReal_pow, hsqrt, Fintype.prod_sum]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hx : x = blockOneHotBitstring z
  · subst hx; simp
  · obtain ⟨b, hb⟩ := not_forall.mp ((eq_blockOneHotBitstring_iff x z).not.mp hx)
    simp only [hx, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

/-- Replacement of block `b` in bitstring `x` with a local bitstring `y : Fin n → Bool`. -/
def blockReplaceBitstring {m n : ℕ} (b : Fin m) (x : Fin (m * n) → Bool)
    (y : Fin n → Bool) : Fin (m * n) → Bool :=
  fun w ↦ let p := (blockWireEquiv m n).symm w; if p.1 = b then y p.2 else x w
lemma blockReplaceBitstring_apply {m n : ℕ} (b : Fin m) (x : Fin (m * n) → Bool)
    (y : Fin n → Bool) (w : Fin (m * n)) : blockReplaceBitstring b x y w =
      let p := (blockWireEquiv m n).symm w; if p.1 = b then y p.2 else x w := rfl

/-- Linear restriction of `QubitSpace (m * n)` onto block `b` with off-block wires fixed to `x`. -/
noncomputable def blockSliceLinearMap {m n : ℕ} (b : Fin m) (x : Fin (m * n) → Bool) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace n :=
  { toFun := fun Ψ ↦ WithLp.toLp 2 fun y ↦ Ψ.ofLp (blockReplaceBitstring b x y)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Lift of $T : \mathrm{QubitSpace}(n) \to \mathrm{QubitSpace}(n)$ to block $b$ of
`QubitSpace (m * n)`, acting as the identity on all other blocks. -/
noncomputable def liftBlockOp {m n : ℕ} (b : Fin m) (T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) where
  toFun Ψ := WithLp.toLp 2 fun x ↦ (T (blockSliceLinearMap b x Ψ)).ofLp (blockSlice b x)
  map_add' _ _ := by ext x; simp [map_add]
  map_smul' _ _ := by ext x; simp [map_smul]

/-- `liftBlockOp b T` acts on `multiBlockTensorState ψ` by applying `T` to block `b`. -/
theorem liftBlockOp_multiBlockTensorState {m n : ℕ} (b : Fin m)
    (T : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : Fin m → QubitSpace n) :
    liftBlockOp b T (multiBlockTensorState ψ) =
      multiBlockTensorState (Function.update ψ b (T (ψ b))) := by
  ext x; let c : ℂ := ∏ b' ∈ Finset.univ.erase b, (ψ b').ofLp (blockSlice b' x)
  have hslice : blockSliceLinearMap b x (multiBlockTensorState ψ) = c • ψ b := by
    apply PiLp.ext; intro y
    change (∏ b' : Fin m, (ψ b').ofLp (blockSlice b' (blockReplaceBitstring b x y))) =
      c * (ψ b).ofLp y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    have hb : blockSlice b (blockReplaceBitstring b x y) = y := by
      ext j; simp [blockSlice, blockReplaceBitstring]
    have hrest : (∏ b' ∈ Finset.univ.erase b,
        (ψ b').ofLp (blockSlice b' (blockReplaceBitstring b x y))) = c :=
      Finset.prod_congr rfl fun b' hb' ↦ congrArg (ψ b').ofLp (funext fun j ↦ by
        simp [blockSlice, blockReplaceBitstring, (Finset.mem_erase.mp hb').1])
    rw [hb, hrest, mul_comm]
  change (T (blockSliceLinearMap b x (multiBlockTensorState ψ))).ofLp (blockSlice b x) =
    ∏ b' : Fin m, (Function.update ψ b (T (ψ b)) b').ofLp (blockSlice b' x)
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self,
    Finset.prod_congr rfl (fun b' hb' ↦ by simp [(Finset.mem_erase.mp hb').1] :
      ∀ b' ∈ Finset.univ.erase b,
        (Function.update ψ b (T (ψ b)) b').ofLp (blockSlice b' x) = (ψ b').ofLp (blockSlice b' x)),
    mul_comm]

/-- Multi-block linear operator applying `blockOp` sequentially across the first `k` blocks. -/
noncomputable def multiBlockOpSteps (m n : ℕ) (blockOp : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ℕ → (QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n))
  | 0 => LinearMap.id
  | k + 1 =>
      let prev := multiBlockOpSteps m n blockOp k
      if hk : k < m then liftBlockOp ⟨k, hk⟩ blockOp ∘ₗ prev else prev

/-- Multi-block linear operator applying `blockOp` across all $m$ disjoint $n$-qubit blocks. -/
noncomputable def oneHotMultiBlockPrepareOp (m n : ℕ) (blockOp : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) := multiBlockOpSteps m n blockOp m

/-- `oneHotMultiBlockPrepareOp m n blockOp` applies `blockOp` to every block independently. -/
theorem oneHotMultiBlockPrepareOp_multiBlockTensorState (m n : ℕ)
    (blockOp : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : Fin m → QubitSpace n) :
    oneHotMultiBlockPrepareOp m n blockOp (multiBlockTensorState ψ) =
      multiBlockTensorState (fun b ↦ blockOp (ψ b)) := by
  have hstep : ∀ k ≤ m, multiBlockOpSteps m n blockOp k (multiBlockTensorState ψ) =
      multiBlockTensorState (fun b : Fin m ↦ if b.1 < k then blockOp (ψ b) else ψ b) := by
    intro k hk; induction k with
    | zero => simp [multiBlockOpSteps]
    | succ k ih =>
      have hkm : k < m := by omega
      simp only [multiBlockOpSteps, hkm, ↓reduceDIte, LinearMap.comp_apply, ih (by omega),
        liftBlockOp_multiBlockTensorState]; congr 1; ext b
      by_cases hb : b = ⟨k, hkm⟩
      · subst hb; simp
      · rw [Function.update_of_ne hb]; have hne : b.1 ≠ k := fun h ↦ hb (Fin.ext h)
        by_cases hlt : b.1 < k <;> simp [hlt, show (b.1 < k + 1) ↔ b.1 < k by omega]
  simpa [oneHotMultiBlockPrepareOp] using hstep m le_rfl

/-- Multi-block $W_n^{\otimes m}$ state prepared by `oneHotBlockPrepareHWOp n` on each block. -/
noncomputable def oneHotMultiBlockPrepare (m n : ℕ) : QubitSpace (m * n) :=
  oneHotMultiBlockPrepareOp m n (oneHotBlockPrepareHWOp n) (ket (fun _ ↦ false))

/-- Multi-block $W_n^{\otimes m}$ state prepared by `oneHotBlockPrepareXYPhasedOp n` per block. -/
noncomputable def oneHotMultiBlockPrepareXYPhased (m n : ℕ) : QubitSpace (m * n) :=
  oneHotMultiBlockPrepareOp m n (oneHotBlockPrepareXYPhasedOp n) (ket (fun _ ↦ false))

/-- For every $m$ and $n \ge 1$, `oneHotMultiBlockPrepare m n` prepares `ceQaoaInitState m n`. -/
theorem oneHotMultiBlockPrepare_eq_ceQaoaInitState (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    oneHotMultiBlockPrepare m n = ceQaoaInitState m n := by
  rw [oneHotMultiBlockPrepare, ← multiBlockTensorState_ket_false,
    oneHotMultiBlockPrepareOp_multiBlockTensorState,
    show (fun _ : Fin m ↦ oneHotBlockPrepareHWOp n (ket (fun _ ↦ false))) = fun _ ↦ wState n from
      funext fun _ ↦ oneHotBlockPrepareHW_eq_wState hn,
    multiBlockTensorState_wState_eq_ceQaoaInitState]

/-- For every $m$ and $n \ge 1$, `oneHotMultiBlockPrepareXYPhased m n` prepares
`ceQaoaInitState m n`. -/
theorem oneHotMultiBlockPrepareXYPhased_eq_ceQaoaInitState (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    oneHotMultiBlockPrepareXYPhased m n = ceQaoaInitState m n := by
  rw [oneHotMultiBlockPrepareXYPhased, ← multiBlockTensorState_ket_false,
    oneHotMultiBlockPrepareOp_multiBlockTensorState,
    show (fun _ : Fin m ↦ oneHotBlockPrepareXYPhasedOp n (ket (fun _ ↦ false))) = fun _ ↦ wState n
      from funext fun _ ↦ oneHotBlockPrepareXYPhased_eq_wState hn,
    multiBlockTensorState_wState_eq_ceQaoaInitState]

/-- Three-block, three-qubit ($3^3 = 27$) histogram verification: `oneHotMultiBlockPrepare 3 3`
assigns Born probability $1 / 27$ to each block-one-hot bitstring and $0$ elsewhere. -/
theorem bornProb_oneHotMultiBlockPrepare_three_three :
    (∀ z : Fin 3 → Fin 3,
      bornProb (oneHotMultiBlockPrepare 3 3) (blockOneHotBitstring z) = 1 / 27) ∧
    (∀ x : Fin (3 * 3) → Bool, (∀ z : Fin 3 → Fin 3, x ≠ blockOneHotBitstring z) →
      bornProb (oneHotMultiBlockPrepare 3 3) x = 0) := by
  rw [oneHotMultiBlockPrepare_eq_ceQaoaInitState 3 (by omega)]
  refine ⟨fun z ↦ ?_, fun x hx ↦ bornProb_ceQaoaInitState_of_ne_blockOneHotBitstring hx⟩
  rw [bornProb_ceQaoaInitState_blockOneHotBitstring]; norm_num

end MultiBlockWPrep

/-! ### 5. Single-block and multi-block non-stabilizer magic -/
section NonStabilizerMagic
/-- For every $n \ge 3$, `wState n` is not a stabilizer state. -/
theorem wState_not_isStabilizerState {n : ℕ} (hn : 3 ≤ n) : ¬ IsStabilizerState (wState n) :=
  not_isStabilizerState_wState hn
/-- For every $n \ge 3$, `wState n` is not Clifford-preparable from $|0\rangle^{\otimes n}$. -/
theorem wState_not_isCliffordPreparable {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCliffordPreparable (wState n) := not_isCliffordPreparable_wState hn
/-- In the $n = 2$ edge case, `wState 2` is a stabilizer state. -/
theorem wState_two_isStabilizerState : IsStabilizerState (wState 2) := isStabilizerState_wState_two
/-- In the $n = 2$ edge case, `wState 2` is Clifford-preparable. -/
theorem wState_two_isCliffordPreparable : IsCliffordPreparable (wState 2) :=
  isCliffordPreparable_wState_two

/-- For $n \ge 3$, the Pauli stabilizer subgroup of `ceQaoaInitState m n` has cardinality at most
$2^m$. -/
theorem natCard_pauliStabilizer_ceQaoaInitState_le {m n : ℕ} (hn : 3 ≤ n) :
    Nat.card (pauliStabilizer (ceQaoaInitState m n)) ≤ 2 ^ m := by
  have hamp_ne : (((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast (by omega : 0 < n)) m)).ne')
  have hamp_oh : ∀ z : Fin m → Fin n, (ceQaoaInitState m n).ofLp (blockOneHotBitstring z) =
      ((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹ := fun z ↦ by
    rw [← blockEncodingIsometry_uniformBlockState, blockEncodingIsometry_ofLp_blockOneHotBitstring,
      uniformBlockState_apply]
  have hsupp_iff : ∀ a : Fin (m * n) → Bool,
      (ceQaoaInitState m n).ofLp a ≠ 0 ↔ ∃ z : Fin m → Fin n, a = blockOneHotBitstring z :=
    fun a ↦ ⟨fun hne ↦ by
      by_contra hno; push Not at hno; exact hne ((mem_encodedOneHotSubspace_iff _).mp
        (ceQaoaInitState_mem_encodedOneHotSubspace m n) a hno),
      fun ⟨z, hz⟩ ↦ hz ▸ (hamp_oh z).symm ▸ hamp_ne⟩
  let j₀ : Fin n := ⟨0, by omega⟩; let bw := blockWireEquiv m n
  let symmG (g : pauliStabilizer (ceQaoaInitState m n)) := (equivPauliQubitGroup (m * n)).symm g.1
  have hchar : ∀ g : pauliStabilizer (ceQaoaInitState m n), (symmG g).2.1 = (fun _ ↦ false) ∧
      (∀ (b : Fin m) (j : Fin n), (symmG g).2.2 (bw (b, j)) = (symmG g).2.2 (bw (b, j₀))) ∧
      pauliPhase (symmG g).1 * (∏ b : Fin m, (bitSpin ((symmG g).2.2 (bw (b, j₀))) : ℂ)) = 1 :=
    fun g ↦ by
      set p := symmG g
      have hg_eq : g.1.1 = pauliNUnitary p.1 p.2.1 p.2.2 :=
        congrArg Subtype.val ((equivPauliQubitGroup (m * n)).apply_symm_apply g.1).symm
      have hact : ∀ a : Fin (m * n) → Bool, pauliPhase p.1 * (∏ w : Fin (m * n),
            (if p.2.1 w ∧ p.2.2 w then -Complex.I else 1) *
              (if p.2.2 w then (bitSpin (a w) : ℂ) else 1)) *
            (ceQaoaInitState m n).ofLp (fun w ↦ xor (a w) (p.2.1 w)) =
          (ceQaoaInitState m n).ofLp a := fun a ↦ by
        have ha := congrArg (fun Ψ : QubitSpace (m * n) ↦ Ψ.ofLp a) (mem_pauliStabilizer_iff.mp g.2)
        rwa [show g.1.1.1 = pauliNMat p.1 p.2.1 p.2.2 from congrArg Subtype.val hg_eq,
          toEuclideanLin_pauliNMat_apply] at ha
      have hpres : ∀ z : Fin m → Fin n, ∃ z' : Fin m → Fin n,
          (fun w ↦ xor (blockOneHotBitstring z w) (p.2.1 w)) = blockOneHotBitstring z' := fun z ↦
        (hsupp_iff _).mp fun h0 ↦
          (hsupp_iff _).mpr ⟨z, rfl⟩ (by rw [← hact (blockOneHotBitstring z), h0, mul_zero])
      have hx : p.2.1 = fun _ ↦ false := by
        ext w; obtain ⟨⟨b₀, i₀⟩, rfl⟩ := bw.surjective w
        change blockSlice b₀ p.2.1 i₀ = false; by_contra hxi₀
        have ht0 : blockSlice b₀ p.2.1 i₀ = true := by cases h : blockSlice b₀ p.2.1 i₀ <;> simp_all
        have hboh : ∀ r : Fin n, ∃ s : Fin n,
            (fun i : Fin n ↦ xor (oneHotBitstring r i) (blockSlice b₀ p.2.1 i)) =
              oneHotBitstring s := fun r ↦ by
          obtain ⟨z', hz'⟩ := hpres (Function.update (fun _ ↦ j₀) b₀ r); refine ⟨z' b₀, ?_⟩; ext i
          have hi := congrFun (congrArg (blockSlice b₀) hz') i
          have h1 := congrFun (blockSlice_blockOneHotBitstring
            (Function.update (fun _ ↦ j₀) b₀ r) b₀) i
          have h2 := congrFun (blockSlice_blockOneHotBitstring z' b₀) i
          simp only [Function.update_self] at h1
          exact (congrArg (xor · (blockSlice b₀ p.2.1 i)) h1.symm).trans (hi.trans h2)
        obtain ⟨i₁, hi₁⟩ := hboh i₀
        have hi₁_ne : i₁ ≠ i₀ := fun h ↦ by
          have h0 := congrFun hi₁ i₀; rw [h] at h0
          simp only [oneHotBitstring_apply, decide_true, Bool.true_xor, ht0, Bool.not_true] at h0
          exact Bool.false_ne_true h0
        have ht1 : blockSlice b₀ p.2.1 i₁ = true := by
          have := congrFun hi₁ i₁; simpa [hi₁_ne] using this
        obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.erase i₀).erase i₁).card by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
        have hne1 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
        have hne0 : i₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1
        obtain ⟨s, hs⟩ := hboh i₂
        have hs0 : i₀ = s := of_decide_eq_true (by
          have := congrFun hs i₀; simp only [oneHotBitstring_apply, hne0.symm, decide_false,
            Bool.false_xor] at this; rw [← this, ht0])
        have hs1 : i₁ = s := of_decide_eq_true (by
          have := congrFun hs i₁; simp only [oneHotBitstring_apply, hne1.symm, decide_false,
            Bool.false_xor] at this; rw [← this, ht1])
        exact hi₁_ne (hs1.trans hs0.symm)
      have heig : ∀ z : Fin m → Fin n,
          pauliPhase p.1 * (∏ b : Fin m, (bitSpin (p.2.2 (bw (b, z b))) : ℂ)) = 1 := fun z ↦ by
        have ha := hact (blockOneHotBitstring z); rw [hx] at ha
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false,
          hamp_oh] at ha
        have hprod : (∏ w : Fin (m * n),
            if p.2.2 w then (bitSpin (blockOneHotBitstring z w) : ℂ) else 1) =
            ∏ b : Fin m, (bitSpin (p.2.2 (bw (b, z b))) : ℂ) := by
          rw [← Equiv.prod_comp bw, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          simp_rw [show ∀ r : Fin n, blockOneHotBitstring z (bw (b, r)) = oneHotBitstring (z b) r
            from congrFun (blockSlice_blockOneHotBitstring z b)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (z b)),
            Finset.prod_eq_one fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1], mul_one]
          cases p.2.2 (bw (b, z b)) <;> simp
        rw [hprod] at ha; exact mul_right_cancel₀ hamp_ne (ha.trans (one_mul _).symm)
      refine ⟨hx, fun b j ↦ ?_, heig (fun _ ↦ j₀)⟩
      have h1 := heig (Function.update (fun _ ↦ j₀) b j); have h2 := heig (fun _ ↦ j₀)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)] at h1 h2
      rw [Function.update_self, Finset.prod_congr rfl (fun b' hb' ↦ by
        simp [(Finset.mem_erase.mp hb').1] : ∀ b' ∈ Finset.univ.erase b,
          (bitSpin (p.2.2 (bw (b', Function.update (fun _ ↦ j₀) b j b'))) : ℂ) =
            (bitSpin (p.2.2 (bw (b', j₀))) : ℂ))] at h1
      have hrne : pauliPhase p.1 *
          (∏ b' ∈ Finset.univ.erase b, (bitSpin (p.2.2 (bw (b', j₀))) : ℂ)) ≠ 0 :=
        mul_ne_zero (pauliPhase_ne_zero p.1)
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp [bitSpin_ne_zero])
      have hspin_eq : (bitSpin (p.2.2 (bw (b, j))) : ℂ) = (bitSpin (p.2.2 (bw (b, j₀))) : ℂ) :=
        mul_left_cancel₀ hrne (by linear_combination h1 - h2)
      cases hzj : p.2.2 (bw (b, j)) <;> cases hzj0 : p.2.2 (bw (b, j₀)) <;>
        first | rfl | (rw [hzj, hzj0] at hspin_eq; norm_num at hspin_eq)
  let f : pauliStabilizer (ceQaoaInitState m n) → (Fin m → Bool) :=
    fun g b ↦ (symmG g).2.2 (bw (b, j₀))
  have hinj : Function.Injective f := fun g₁ g₂ hf ↦ by
    obtain ⟨hx1, hz1, hk1⟩ := hchar g₁; obtain ⟨hx2, hz2, hk2⟩ := hchar g₂
    apply Subtype.ext; apply (equivPauliQubitGroup (m * n)).symm.injective
    have hz_eq : (symmG g₁).2.2 = (symmG g₂).2.2 := by
      ext w; obtain ⟨⟨b, j⟩, rfl⟩ := bw.surjective w
      exact (hz1 b j).trans ((congrFun hf b).trans (hz2 b j).symm)
    have hk_eq : (symmG g₁).1 = (symmG g₂).1 := by
      have hpne : (∏ b : Fin m, (bitSpin ((symmG g₂).2.2 (bw (b, j₀))) : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp [bitSpin_ne_zero]
      rw [hz_eq] at hk1; exact pauliPhase_injective (mul_right_cancel₀ hpne (hk1.trans hk2.symm))
    exact Prod.ext hk_eq (Prod.ext (hx1.trans hx2.symm) hz_eq)
  calc Nat.card (pauliStabilizer (ceQaoaInitState m n))
      ≤ Nat.card (Fin m → Bool) := Nat.card_le_card_of_injective f hinj
    _ = 2 ^ m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- For every $m \ge 1$ and $n \ge 3$, `ceQaoaInitState m n` is not a stabilizer state. -/
theorem ceQaoaInitState_not_isStabilizerState {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ¬ IsStabilizerState (ceQaoaInitState m n) := fun hstab ↦ by
  have hlo := two_pow_le_natCard_pauliStabilizer_of_isStabilizerState hstab
  have hhi := natCard_pauliStabilizer_ceQaoaInitState_le (m := m) hn
  have hlt : 2 ^ m < 2 ^ (m * n) := Nat.pow_lt_pow_right (by omega)
    (calc m = m * 1 := (Nat.mul_one m).symm
      _ < m * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  omega

/-- For every $m \ge 1$ and $n \ge 3$, `ceQaoaInitState m n` is not Clifford-preparable. -/
theorem ceQaoaInitState_not_isCliffordPreparable {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ¬ IsCliffordPreparable (ceQaoaInitState m n) :=
  fun h ↦ ceQaoaInitState_not_isStabilizerState hm hn h.isStabilizerState

/-- For every $m \ge 1$ and $n \ge 3$, `oneHotMultiBlockPrepare m n` is not a stabilizer state. -/
theorem oneHotMultiBlockPrepare_not_isStabilizerState {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ¬ IsStabilizerState (oneHotMultiBlockPrepare m n) := by
  rw [oneHotMultiBlockPrepare_eq_ceQaoaInitState m (by omega)]
  exact ceQaoaInitState_not_isStabilizerState hm hn
end NonStabilizerMagic
end Papers.arxiv_2511_14296
