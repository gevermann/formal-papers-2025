module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06357.ZornImaginary
public import Papers.arxiv_2511_06357.ZornEnvelope
public import Papers.arxiv_2511_06357.CatalanBCH

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Split-Octonionic (Zorn) Shift Banach–Malcev Algebra and BCH Convergence

Formalization of the infinite-dimensional split-octonionic (Zorn) shift Banach–Malcev algebra
`ZornShiftAlgebra α hα` (`Section 4.1`, `Section 4.3`, and `Section 5`, `main.tex:545–563`,
`748–782`) of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev
Algebras of Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

- **Shift Banach–Malcev algebra `ZornShiftAlgebra α hα`**: weighted `ℓ¹_α` sequences in
  `ZornImaginary` equipped with diamond-free `NormedMalcevRing`, `NormedMalcevAlgebra ℝ`, and
  `CompleteSpace` instances (`norm_zornShiftAlgebra_eq_tsum`).
- **Speciality and non-Lie structure**: isometric `MalcevHom` embedding `zornShiftToAlt` into
  `AltMalcev (ZornEnvelope α hα)` (`isSpecialMalcev_zornShiftAlgebra`) and non-Lie witness
  `exists_malcevJacobian_ne_zero_zornShiftAlgebra` on degree-`0` generators.
- **Sharp bracket continuity constant `B = 2`**: `norm_lie_zornShiftAlgebra_le` and sharp
  attainment `norm_lie_zornShiftGen_zero_one` on `e_0 S^0, e_1 S^0`.
- **Explicit Baker–Campbell–Hausdorff convergence**: `bchRadius_zorn`, absolute norm convergence
  `summable_bchHomogeneous_zornShiftAlgebra`, and homomorphism compatibility
  `map_bchSeries_zornShiftToAlt` for `‖X‖ + ‖Y‖ < 1 / (8 * K)`.

## Main declarations

- `Papers.arxiv_2511_06357.ZornShiftAlgebra`,
  `Papers.arxiv_2511_06357.norm_zornShiftAlgebra_eq_tsum`
- `Papers.arxiv_2511_06357.zornShiftToEnvelope`, `Papers.arxiv_2511_06357.zornShiftToAlt`,
  `Papers.arxiv_2511_06357.isSpecialMalcev_zornShiftAlgebra`
- `Papers.arxiv_2511_06357.zornShiftGen`,
  `Papers.arxiv_2511_06357.exists_malcevJacobian_ne_zero_zornShiftAlgebra`
- `Papers.arxiv_2511_06357.norm_lie_zornShiftAlgebra_le`,
  `Papers.arxiv_2511_06357.norm_lie_zornShiftGen_zero_one`
- `Papers.arxiv_2511_06357.bchRadius_zorn`,
  `Papers.arxiv_2511_06357.summable_bchHomogeneous_zornShiftAlgebra`,
  `Papers.arxiv_2511_06357.map_bchSeries_zornShiftToAlt`
-/

public noncomputable section

open Filter Finset
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2511_06357

/-! ### 1. `ZornShiftAlgebra α hα` and its diamond-free Banach–Malcev structure -/

section ZornShiftAlgebraDef

/-- Infinite-dimensional split-octonionic (Zorn) shift Banach–Malcev algebra
`𝔤 = {X = ∑_{i = 1}^7 ∑_{n ≥ 0} a_{i, n} e_i S^n : ∑_{i, n} |a_{i, n}| α^n < ∞}`
(`main.tex:545–563`, `748–782`), built on `SequenceSpace.WeightedLp 1 (α ^ ·) _ ZornImaginary`. -/
@[ext]
structure ZornShiftAlgebra (α : ℝ) (hα : 0 < α) where
  /-- Underlying weighted `ℓ¹` sequence in `SequenceSpace.WeightedLp`. -/
  toWeightedLp :
    SequenceSpace.WeightedLp 1 (zornExpWeight α) (zornExpWeight_pos hα) ZornImaginary

attribute [nolint defsWithUnderscore] ZornShiftAlgebra.toWeightedLp

@[nolint defsWithUnderscore]
instance instFunLikeZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    FunLike (ZornShiftAlgebra α hα) ℕ ZornImaginary where
  coe X := X.toWeightedLp
  coe_injective _ _ h := ZornShiftAlgebra.ext (DFunLike.coe_injective h)

/-- Sequencewise extensionality on `ZornShiftAlgebra α hα`. -/
theorem ZornShiftAlgebra.ext_apply {α : ℝ} {hα : 0 < α} {X Y : ZornShiftAlgebra α hα}
    (h : ∀ n, X n = Y n) : X = Y :=
  DFunLike.ext X Y h

/-- Function evaluation on `X.toWeightedLp` agrees with `X n`. -/
@[simp, grind =]
theorem ZornShiftAlgebra.coe_toWeightedLp {α : ℝ} {hα : 0 < α} (X : ZornShiftAlgebra α hα)
    (n : ℕ) : X.toWeightedLp n = X n := by rfl

@[nolint defsWithUnderscore]
instance instNormedAddCommGroupZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    NormedAddCommGroup (ZornShiftAlgebra α hα) where
  zero := ⟨0⟩
  add X Y := ⟨X.toWeightedLp + Y.toWeightedLp⟩
  neg X := ⟨-X.toWeightedLp⟩
  sub X Y := ⟨X.toWeightedLp - Y.toWeightedLp⟩
  nsmul n X := ⟨n • X.toWeightedLp⟩
  zsmul n X := ⟨n • X.toWeightedLp⟩
  norm X := ‖X.toWeightedLp‖
  dist X Y := dist X.toWeightedLp Y.toWeightedLp
  edist X Y := edist X.toWeightedLp Y.toWeightedLp
  add_assoc X Y Z := ZornShiftAlgebra.ext (add_assoc X.toWeightedLp Y.toWeightedLp Z.toWeightedLp)
  zero_add X := ZornShiftAlgebra.ext (zero_add X.toWeightedLp)
  add_zero X := ZornShiftAlgebra.ext (add_zero X.toWeightedLp)
  nsmul_zero X := ZornShiftAlgebra.ext (zero_nsmul X.toWeightedLp)
  nsmul_succ n X := ZornShiftAlgebra.ext (succ_nsmul X.toWeightedLp n)
  zsmul_zero' X := ZornShiftAlgebra.ext (zero_zsmul X.toWeightedLp)
  zsmul_succ' n X := ZornShiftAlgebra.ext (SubNegMonoid.zsmul_succ' n X.toWeightedLp)
  zsmul_neg' n X := ZornShiftAlgebra.ext (SubNegMonoid.zsmul_neg' n X.toWeightedLp)
  neg_add_cancel X := ZornShiftAlgebra.ext (neg_add_cancel X.toWeightedLp)
  add_comm X Y := ZornShiftAlgebra.ext (add_comm X.toWeightedLp Y.toWeightedLp)
  sub_eq_add_neg X Y := ZornShiftAlgebra.ext (sub_eq_add_neg X.toWeightedLp Y.toWeightedLp)
  dist_self X := dist_self X.toWeightedLp
  dist_comm X Y := dist_comm X.toWeightedLp Y.toWeightedLp
  dist_triangle X Y Z := dist_triangle X.toWeightedLp Y.toWeightedLp Z.toWeightedLp
  edist_dist X Y := edist_dist X.toWeightedLp Y.toWeightedLp
  eq_of_dist_eq_zero h := ZornShiftAlgebra.ext (eq_of_dist_eq_zero h)
  dist_eq X Y := dist_eq_norm_neg_add X.toWeightedLp Y.toWeightedLp

@[simp, grind =]
theorem ZornShiftAlgebra.zero_apply {α : ℝ} {hα : 0 < α} (n : ℕ) :
    (0 : ZornShiftAlgebra α hα) n = 0 := by rfl

@[simp, grind =]
theorem ZornShiftAlgebra.add_apply {α : ℝ} {hα : 0 < α} (X Y : ZornShiftAlgebra α hα) (n : ℕ) :
    (X + Y) n = X n + Y n := by rfl

@[simp, grind =]
theorem ZornShiftAlgebra.sub_apply {α : ℝ} {hα : 0 < α} (X Y : ZornShiftAlgebra α hα) (n : ℕ) :
    (X - Y) n = X n - Y n := by rfl

@[nolint defsWithUnderscore]
instance instNormedSpaceZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    NormedSpace ℝ (ZornShiftAlgebra α hα) where
  smul r X := ⟨r • X.toWeightedLp⟩
  one_smul X := ZornShiftAlgebra.ext (one_smul ℝ X.toWeightedLp)
  mul_smul r s X := ZornShiftAlgebra.ext (mul_smul r s X.toWeightedLp)
  smul_zero r := ZornShiftAlgebra.ext (smul_zero r)
  smul_add r X Y := ZornShiftAlgebra.ext (smul_add r X.toWeightedLp Y.toWeightedLp)
  add_smul r s X := ZornShiftAlgebra.ext (add_smul r s X.toWeightedLp)
  zero_smul X := ZornShiftAlgebra.ext (zero_smul ℝ X.toWeightedLp)
  norm_smul_le r X := norm_smul_le r X.toWeightedLp

@[simp, grind =]
theorem ZornShiftAlgebra.smul_apply {α : ℝ} {hα : 0 < α} (r : ℝ) (X : ZornShiftAlgebra α hα)
    (n : ℕ) : (r • X) n = r • X n := by rfl

/-- Weighted `ℓ¹` summability of the shift commutator bracket in `ZornShiftAlgebra α hα`. -/
theorem summable_zornShift_lie {α : ℝ} (hα : 0 < α) (X Y : ZornShiftAlgebra α hα) :
    Summable fun n : ℕ ↦
      zornExpWeight α n * ‖∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆‖ := by
  let f : ℕ → ℝ := fun n ↦ zornExpWeight α n * ‖X n‖
  let g : ℕ → ℝ := fun n ↦ zornExpWeight α n * ‖Y n‖
  have hf : Summable f := SequenceSpace.WeightedLp.summable_mul_norm_one X.toWeightedLp
  have hg : Summable g := SequenceSpace.WeightedLp.summable_mul_norm_one Y.toWeightedLp
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    hf.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (zornExpWeight_pos hα n).le
      (norm_nonneg _))).symm
  have hg_norm : Summable fun n ↦ ‖g n‖ :=
    hg.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (zornExpWeight_pos hα n).le
      (norm_nonneg _))).symm
  have hdom : Summable fun n : ℕ ↦ 2 * ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 :=
    (summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf hg_norm hg).mul_left 2
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (zornExpWeight_pos hα n).le (norm_nonneg _)) (fun n ↦ ?_) hdom
  calc zornExpWeight α n * ‖∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆‖
      ≤ zornExpWeight α n * ∑ ij ∈ Finset.antidiagonal n, ‖⁅X ij.1, Y ij.2⁆‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (zornExpWeight_pos hα n).le
    _ = ∑ ij ∈ Finset.antidiagonal n, zornExpWeight α n * ‖⁅X ij.1, Y ij.2⁆‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ ij ∈ Finset.antidiagonal n, 2 * (f ij.1 * g ij.2) := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have hidx : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        calc zornExpWeight α n * ‖⁅X ij.1, Y ij.2⁆‖
            ≤ α ^ (ij.1 + ij.2) * (2 * ‖X ij.1‖ * ‖Y ij.2‖) := by
              rw [zornExpWeight_apply, hidx]
              exact mul_le_mul_of_nonneg_left (norm_lie_zornImaginary_le _ _) (by positivity)
          _ = 2 * (f ij.1 * g ij.2) := by
              simp only [f, g, zornExpWeight_apply, pow_add]
              ring
    _ = 2 * ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 := (Finset.mul_sum _ _ _).symm

@[nolint defsWithUnderscore]
instance instBracketZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    Bracket (ZornShiftAlgebra α hα) (ZornShiftAlgebra α hα) where
  bracket X Y := ⟨SequenceSpace.WeightedLp.ofSummableOne
    (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆)
    (summable_zornShift_lie hα X Y)⟩

/-- Shift commutator evaluation `⁅X, Y⁆ n = ∑ ij ∈ antidiagonal n, ⁅X ij.1, Y ij.2⁆`
(`main.tex:548`, `765–767`). -/
@[simp, grind =]
theorem ZornShiftAlgebra.lie_apply {α : ℝ} {hα : 0 < α}
    (X Y : ZornShiftAlgebra α hα) (n : ℕ) :
    ⁅X, Y⁆ n = ∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆ := by rfl

/-- Coordinatewise inclusion of `ZornShiftAlgebra α hα` into `ZornEnvelope α hα`. -/
@[nolint defsWithUnderscore]
def zornShiftToEnvelope {α : ℝ} (hα : 0 < α) (X : ZornShiftAlgebra α hα) :
    ZornEnvelope α hα :=
  ⟨SequenceSpace.WeightedLp.ofSummableOne (fun n ↦ (⟨(X n).val⟩ : ZornOctonion)) <| by
    simp_rw [norm_zornOctonion_of_zornImaginary, ← ZornShiftAlgebra.coe_toWeightedLp]
    exact SequenceSpace.WeightedLp.summable_mul_norm_one X.toWeightedLp⟩

/-- Sequencewise evaluation formula for `zornShiftToEnvelope`. -/
@[simp, grind =]
theorem zornShiftToEnvelope_apply {α : ℝ} (hα : 0 < α) (X : ZornShiftAlgebra α hα) (n : ℕ) :
    zornShiftToEnvelope hα X n = ⟨(X n).val⟩ := by rfl

/-- Injectivity of the inclusion `zornShiftToEnvelope hα`. -/
theorem zornShiftToEnvelope_injective {α : ℝ} (hα : 0 < α) :
    Function.Injective (zornShiftToEnvelope hα) := fun _ _ h ↦
  ZornShiftAlgebra.ext_apply fun n ↦
    ZornImaginary.ext (congrArg ZornOctonion.val (congrArg (fun F : ZornEnvelope α hα ↦ F n) h))

/-- `zornShiftToEnvelope hα` intertwines the Malcev bracket with the commutator in
`ZornEnvelope`. -/
theorem zornShiftToEnvelope_lie {α : ℝ} (hα : 0 < α) (X Y : ZornShiftAlgebra α hα) :
    zornShiftToEnvelope hα ⁅X, Y⁆ =
      zornShiftToEnvelope hα X * zornShiftToEnvelope hα Y -
        zornShiftToEnvelope hα Y * zornShiftToEnvelope hα X := by
  refine ZornEnvelope.ext_apply fun n ↦ ?_
  rw [zornShiftToEnvelope_apply, ZornShiftAlgebra.lie_apply, ZornEnvelope.sub_apply,
    ZornEnvelope.mul_apply, ZornEnvelope.mul_apply]
  have hswap : (∑ ij ∈ Finset.antidiagonal n,
      zornShiftToEnvelope hα Y ij.1 * zornShiftToEnvelope hα X ij.2) =
      ∑ ij ∈ Finset.antidiagonal n,
        zornShiftToEnvelope hα Y ij.2 * zornShiftToEnvelope hα X ij.1 :=
    (Finset.Nat.sum_antidiagonal_swap
      (f := fun ij : ℕ × ℕ ↦ zornShiftToEnvelope hα Y ij.1 * zornShiftToEnvelope hα X ij.2)).symm
  rw [hswap, ← Finset.sum_sub_distrib]
  ext : 1
  have hval : (⟨(∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆).val⟩ : ZornOctonion).val =
      ∑ ij ∈ Finset.antidiagonal n, ((X ij.1).val * (Y ij.2).val - (Y ij.2).val * (X ij.1).val) :=
    by
    let valAddHom : ZornImaginary →+ TauCeti.Octonion ℝ :=
      { toFun := ZornImaginary.val
        map_zero' := ZornImaginary.val_zero
        map_add' := ZornImaginary.val_add }
    change valAddHom (∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    change (⁅X ij.1, Y ij.2⁆).val = _
    rw [val_lie_zornImaginary]
  have hrhs : (∑ ij ∈ Finset.antidiagonal n,
      (zornShiftToEnvelope hα X ij.1 * zornShiftToEnvelope hα Y ij.2 -
        zornShiftToEnvelope hα Y ij.2 * zornShiftToEnvelope hα X ij.1)).val =
      ∑ ij ∈ Finset.antidiagonal n, ((X ij.1).val * (Y ij.2).val - (Y ij.2).val * (X ij.1).val) :=
    by
    let octAddHom : ZornOctonion →+ TauCeti.Octonion ℝ :=
      { toFun := ZornOctonion.val
        map_zero' := ZornOctonion.val_zero
        map_add' := ZornOctonion.val_add }
    change octAddHom (∑ ij ∈ Finset.antidiagonal n,
      (zornShiftToEnvelope hα X ij.1 * zornShiftToEnvelope hα Y ij.2 -
        zornShiftToEnvelope hα Y ij.2 * zornShiftToEnvelope hα X ij.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    change (zornShiftToEnvelope hα X ij.1 * zornShiftToEnvelope hα Y ij.2 -
      zornShiftToEnvelope hα Y ij.2 * zornShiftToEnvelope hα X ij.1).val = _
    simp only [ZornOctonion.val_sub, ZornOctonion.val_mul, zornShiftToEnvelope_apply]
  exact hval.trans hrhs.symm

/-- Additivity of `zornShiftToEnvelope hα`. -/
theorem zornShiftToEnvelope_add {α : ℝ} (hα : 0 < α) (A B : ZornShiftAlgebra α hα) :
    zornShiftToEnvelope hα (A + B) = zornShiftToEnvelope hα A + zornShiftToEnvelope hα B :=
  ZornEnvelope.ext_apply fun n ↦ ZornOctonion.ext <| by
    simp only [ZornEnvelope.add_apply, ZornOctonion.val_add, zornShiftToEnvelope_apply,
      ZornShiftAlgebra.add_apply, ZornImaginary.val_add]

/-- Zero preservation of `zornShiftToEnvelope hα`. -/
theorem zornShiftToEnvelope_zero {α : ℝ} (hα : 0 < α) :
    zornShiftToEnvelope hα 0 = 0 :=
  ZornEnvelope.ext_apply fun n ↦ ZornOctonion.ext <| by
    simp only [ZornEnvelope.zero_apply, ZornOctonion.val_zero, zornShiftToEnvelope_apply,
      ZornShiftAlgebra.zero_apply, ZornImaginary.val_zero]

/-- Subtraction compatibility of `zornShiftToEnvelope hα`. -/
theorem zornShiftToEnvelope_sub {α : ℝ} (hα : 0 < α) (A B : ZornShiftAlgebra α hα) :
    zornShiftToEnvelope hα (A - B) = zornShiftToEnvelope hα A - zornShiftToEnvelope hα B :=
  ZornEnvelope.ext_apply fun n ↦ ZornOctonion.ext <| by
    simp only [ZornEnvelope.sub_apply, ZornOctonion.val_sub, zornShiftToEnvelope_apply,
      ZornShiftAlgebra.sub_apply, ZornImaginary.val_sub]

/-- Scalar-multiplication compatibility of `zornShiftToEnvelope hα`. -/
theorem zornShiftToEnvelope_smul {α : ℝ} (hα : 0 < α) (r : ℝ) (A : ZornShiftAlgebra α hα) :
    zornShiftToEnvelope hα (r • A) = r • zornShiftToEnvelope hα A :=
  ZornEnvelope.ext_apply fun n ↦ ZornOctonion.ext <| by
    simp only [ZornEnvelope.smul_apply, ZornOctonion.val_smul, zornShiftToEnvelope_apply,
      ZornShiftAlgebra.smul_apply, ZornImaginary.val_smul]

@[nolint defsWithUnderscore]
instance instNormedMalcevRingZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    NormedMalcevRing (ZornShiftAlgebra α hα) :=
  @NormedMalcevRing.mk (ZornShiftAlgebra α hα)
    (instNormedAddCommGroupZornShiftAlgebra hα) (instBracketZornShiftAlgebra hα)
    (fun X Y Z ↦ zornShiftToEnvelope_injective hα <| by
      rw [zornShiftToEnvelope_lie, zornShiftToEnvelope_add, zornShiftToEnvelope_add,
        zornShiftToEnvelope_lie, zornShiftToEnvelope_lie]
      exact congrArg AltMalcev.toRing (MalcevRing.add_lie
        (AltMalcev.of (zornShiftToEnvelope hα X))
        (AltMalcev.of (zornShiftToEnvelope hα Y))
        (AltMalcev.of (zornShiftToEnvelope hα Z))))
    (fun X Y Z ↦ zornShiftToEnvelope_injective hα <| by
      rw [zornShiftToEnvelope_lie, zornShiftToEnvelope_add, zornShiftToEnvelope_add,
        zornShiftToEnvelope_lie, zornShiftToEnvelope_lie]
      exact congrArg AltMalcev.toRing (MalcevRing.lie_add
        (AltMalcev.of (zornShiftToEnvelope hα X))
        (AltMalcev.of (zornShiftToEnvelope hα Y))
        (AltMalcev.of (zornShiftToEnvelope hα Z))))
    (fun X ↦ zornShiftToEnvelope_injective hα <| by
      rw [zornShiftToEnvelope_lie, sub_self, zornShiftToEnvelope_zero])
    (fun X Y Z ↦ by
      refine zornShiftToEnvelope_injective hα ?_
      have hjac : ∀ A B C : ZornShiftAlgebra α hα,
          AltMalcev.of (zornShiftToEnvelope hα (malcevJacobian A B C)) =
            malcevJacobian (AltMalcev.of (zornShiftToEnvelope hα A))
              (AltMalcev.of (zornShiftToEnvelope hα B))
              (AltMalcev.of (zornShiftToEnvelope hα C)) := fun A B C ↦ by
        rw [malcevJacobian_apply, malcevJacobian_apply, zornShiftToEnvelope_add,
          zornShiftToEnvelope_add]
        simp only [zornShiftToEnvelope_lie, AltMalcev.of_add, AltMalcev.lie_def,
          AltMalcev.toRing_of]
      have hm := congrArg AltMalcev.toRing (MalcevRing.malcev_jacobi_eq
        (AltMalcev.of (zornShiftToEnvelope hα X))
        (AltMalcev.of (zornShiftToEnvelope hα Y))
        (AltMalcev.of (zornShiftToEnvelope hα Z)))
      rw [← hjac X Y Z] at hm
      have hlieXZ : AltMalcev.of (zornShiftToEnvelope hα ⁅X, Z⁆) =
          ⁅AltMalcev.of (zornShiftToEnvelope hα X),
            AltMalcev.of (zornShiftToEnvelope hα Z)⁆ := by
        rw [zornShiftToEnvelope_lie, AltMalcev.lie_def, AltMalcev.toRing_of, AltMalcev.toRing_of]
      rw [← hlieXZ, ← hjac X Y ⁅X, Z⁆] at hm
      simpa [AltMalcev.lie_def, zornShiftToEnvelope_lie] using hm)

@[nolint defsWithUnderscore]
instance instNormedMalcevAlgebraZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    NormedMalcevAlgebra ℝ (ZornShiftAlgebra α hα) :=
  @NormedMalcevAlgebra.mk ℝ _ (ZornShiftAlgebra α hα)
    (instNormedMalcevRingZornShiftAlgebra hα) (instNormedSpaceZornShiftAlgebra hα)
    (fun r X Y ↦ ZornShiftAlgebra.ext_apply fun n ↦ by
      change ∑ ij ∈ Finset.antidiagonal n, ⁅(r • X) ij.1, Y ij.2⁆ =
        r • ∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [ZornShiftAlgebra.smul_apply, MalcevAlgebra.smul_lie r])
    (fun r X Y ↦ ZornShiftAlgebra.ext_apply fun n ↦ by
      change ∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, (r • Y) ij.2⁆ =
        r • ∑ ij ∈ Finset.antidiagonal n, ⁅X ij.1, Y ij.2⁆
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [ZornShiftAlgebra.smul_apply, MalcevAlgebra.lie_smul r])

instance instCompleteSpaceZornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    CompleteSpace (ZornShiftAlgebra α hα) :=
  let e : ZornShiftAlgebra α hα ≃ᵢ
      SequenceSpace.WeightedLp 1 (zornExpWeight α) (zornExpWeight_pos hα) ZornImaginary :=
    { toFun := ZornShiftAlgebra.toWeightedLp
      invFun := ZornShiftAlgebra.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.mpr inferInstance

/-- Explicit weighted `ℓ¹` norm formula matching `main.tex:758–760` verbatim:
`‖X‖ = ∑' n : ℕ, α ^ n * ∑ i : Fin 7, |zornImagCoord (X n) i|`. -/
theorem norm_zornShiftAlgebra_eq_tsum {α : ℝ} {hα : 0 < α} (X : ZornShiftAlgebra α hα) :
    ‖X‖ = ∑' n : ℕ, α ^ n * ∑ i : Fin 7, |zornImagCoord (X n) i| := by
  change ‖X.toWeightedLp‖ = _
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  refine tsum_congr fun n ↦ ?_
  rw [zornExpWeight_apply, ZornShiftAlgebra.coe_toWeightedLp, norm_zornImaginary]

end ZornShiftAlgebraDef

/-! ### 2. Speciality, non-Lie witness, sharp bracket bound, and BCH convergence -/

section ZornShiftProperties

/-- Isometric `MalcevHom` embedding of `ZornShiftAlgebra α hα` into the commutator Malcev algebra
`AltMalcev (ZornEnvelope α hα)` (`main.tex:556`, `770`). -/
@[nolint defsWithUnderscore]
def zornShiftToAlt {α : ℝ} (hα : 0 < α) :
    MalcevHom ℝ (ZornShiftAlgebra α hα) (AltMalcev (ZornEnvelope α hα)) where
  toFun X := AltMalcev.of (zornShiftToEnvelope hα X)
  map_add' X Y := by rw [zornShiftToEnvelope_add, AltMalcev.of_add]
  map_smul' r X := by rw [zornShiftToEnvelope_smul, AltMalcev.of_smul, RingHom.id_apply]
  map_lie' X Y := by rw [AltMalcev.lie_def, AltMalcev.toRing_of, AltMalcev.toRing_of,
    zornShiftToEnvelope_lie]

/-- Evaluation formula for `zornShiftToAlt`. -/
@[simp, grind =]
theorem zornShiftToAlt_apply {α : ℝ} (hα : 0 < α) (X : ZornShiftAlgebra α hα) :
    zornShiftToAlt hα X = AltMalcev.of (zornShiftToEnvelope hα X) := by rfl

/-- `zornShiftToAlt hα` preserves norms (`‖zornShiftToAlt hα X‖ = ‖X‖`). -/
theorem norm_zornShiftToAlt {α : ℝ} (hα : 0 < α) (X : ZornShiftAlgebra α hα) :
    ‖zornShiftToAlt hα X‖ = ‖X‖ := by
  rw [zornShiftToAlt_apply, norm_altMalcev_zornEnvelope_of]
  change ‖zornShiftToEnvelope hα X‖ = ‖X.toWeightedLp‖
  rw [norm_zornEnvelope_eq_tsum, SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  refine tsum_congr fun n ↦ ?_
  rw [zornExpWeight_apply, zornShiftToEnvelope_apply, norm_zornOctonion_of_zornImaginary,
    ZornShiftAlgebra.coe_toWeightedLp]

/-- `zornShiftToAlt hα` is an isometry, hence continuous and injective. -/
theorem isometry_zornShiftToAlt {α : ℝ} (hα : 0 < α) :
    Isometry (zornShiftToAlt hα) :=
  AddMonoidHomClass.isometry_of_norm (zornShiftToAlt hα).toLinearMap (norm_zornShiftToAlt hα)

/-- Continuity of `zornShiftToAlt hα`. -/
theorem continuous_zornShiftToAlt {α : ℝ} (hα : 0 < α) :
    Continuous (zornShiftToAlt hα) :=
  (isometry_zornShiftToAlt hα).continuous

/-- Injectivity of `zornShiftToAlt hα`. -/
theorem injective_zornShiftToAlt {α : ℝ} (hα : 0 < α) :
    Function.Injective (zornShiftToAlt hα) :=
  (isometry_zornShiftToAlt hα).injective

/-- **Speciality (`main.tex:556`, `770`)**: `ZornShiftAlgebra α hα` is a special Malcev algebra. -/
theorem isSpecialMalcev_zornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    IsSpecialMalcev ℝ (ZornShiftAlgebra α hα) :=
  IsSpecialMalcev.of_altMalcevEmbedding (zornShiftToAlt hα) (injective_zornShiftToAlt hα)

/-- Basis shift generator `e_i S^n` in `ZornShiftAlgebra α hα` (`main.tex:548`, `558`, `765`). -/
@[nolint defsWithUnderscore]
def zornShiftGen (α : ℝ) (hα : 0 < α) (i : Fin 7) (n : ℕ) : ZornShiftAlgebra α hα :=
  ⟨SequenceSpace.WeightedLp.single 1 n (zornImagUnit i)⟩

@[simp]
theorem zornShiftGen_apply_self (α : ℝ) (hα : 0 < α) (i : Fin 7) (n : ℕ) :
    zornShiftGen α hα i n n = zornImagUnit i :=
  SequenceSpace.WeightedLp.single_apply_self n (zornImagUnit i)

@[simp]
theorem zornShiftGen_apply_ne (α : ℝ) (hα : 0 < α) (i : Fin 7) (n : ℕ) {m : ℕ} (hmn : m ≠ n) :
    zornShiftGen α hα i n m = 0 :=
  SequenceSpace.WeightedLp.single_apply_ne n (zornImagUnit i) hmn

/-- Exact norm `‖e_i S^n‖ = α ^ n` of each shift generator. -/
@[simp]
theorem norm_zornShiftGen (α : ℝ) (hα : 0 < α) (i : Fin 7) (n : ℕ) :
    ‖zornShiftGen α hα i n‖ = α ^ n := by
  change ‖SequenceSpace.WeightedLp.single 1 n (zornImagUnit i)‖ = α ^ n
  rw [SequenceSpace.WeightedLp.norm_single zero_lt_one, zornExpWeight_apply, norm_zornImagUnit,
    mul_one]

/-- Shift bracket of basis generators `[e_i S^m, e_j S^n]` (`main.tex:548`, `765–767`). -/
theorem lie_zornShiftGen (α : ℝ) (hα : 0 < α) (i j : Fin 7) (m n : ℕ) :
    ⁅zornShiftGen α hα i m, zornShiftGen α hα j n⁆ =
      ⟨SequenceSpace.WeightedLp.single 1 (m + n) ⁅zornImagUnit i, zornImagUnit j⁆⟩ := by
  refine ZornShiftAlgebra.ext_apply fun k ↦ ?_
  rw [ZornShiftAlgebra.lie_apply]
  by_cases hk : k = m + n
  · subst hk
    rw [Finset.sum_eq_single (m, n)]
    · rw [zornShiftGen_apply_self, zornShiftGen_apply_self]
      exact (SequenceSpace.WeightedLp.single_apply_self (m + n) _).symm
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = m + n := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 = m
      · exact absurd (Prod.ext h1 (by omega)) hne
      · rw [zornShiftGen_apply_ne α hα i m h1, MalcevRing.zero_lie]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) hnot
  · change _ = SequenceSpace.WeightedLp.single 1 (m + n) _ k
    rw [SequenceSpace.WeightedLp.single_apply_ne (m + n) _ hk]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 = m
    · have h2 : ij.2 ≠ n := by omega
      rw [zornShiftGen_apply_ne α hα j n h2, MalcevRing.lie_zero]
    · rw [zornShiftGen_apply_ne α hα i m h1, MalcevRing.zero_lie]

/-- **Non-Lie property (`main.tex:556`, `770`)**: `ZornShiftAlgebra α hα` violates the Jacobi
identity (`malcevJacobian ≠ 0` on degree-`0` generators). -/
theorem exists_malcevJacobian_ne_zero_zornShiftAlgebra {α : ℝ} (hα : 0 < α) :
    ∃ X Y Z : ZornShiftAlgebra α hα, malcevJacobian X Y Z ≠ 0 := by
  refine ⟨zornShiftGen α hα 0 0, zornShiftGen α hα 1 0, zornShiftGen α hα 2 0, fun h ↦ ?_⟩
  have h0 : malcevJacobian (zornShiftGen α hα 0 0) (zornShiftGen α hα 1 0)
      (zornShiftGen α hα 2 0) 0 = 0 := by
    rw [h, ZornShiftAlgebra.zero_apply]
  have hs : ∀ u v : ZornImaginary,
      ⁅(⟨SequenceSpace.WeightedLp.single 1 0 u⟩ : ZornShiftAlgebra α hα),
        (⟨SequenceSpace.WeightedLp.single 1 0 v⟩ : ZornShiftAlgebra α hα)⁆ =
        (⟨SequenceSpace.WeightedLp.single 1 0 ⁅u, v⁆⟩ : ZornShiftAlgebra α hα) := fun u v ↦ by
    refine ZornShiftAlgebra.ext_apply fun k ↦ ?_
    rw [ZornShiftAlgebra.lie_apply]
    by_cases hk : k = 0
    · subst hk
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      change ⁅SequenceSpace.WeightedLp.single 1 0 u 0,
        SequenceSpace.WeightedLp.single 1 0 v 0⁆ =
        SequenceSpace.WeightedLp.single 1 0 ⁅u, v⁆ 0
      simp
    · change _ = SequenceSpace.WeightedLp.single 1 0 ⁅u, v⁆ k
      rw [SequenceSpace.WeightedLp.single_apply_ne 0 _ hk]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      have hne : ij.1 ≠ 0 ∨ ij.2 ≠ 0 := by omega
      rcases hne with h1 | h2
      · change ⁅SequenceSpace.WeightedLp.single 1 0 u ij.1, _⁆ = 0
        rw [SequenceSpace.WeightedLp.single_apply_ne 0 u h1, MalcevRing.zero_lie]
      · change ⁅_, SequenceSpace.WeightedLp.single 1 0 v ij.2⁆ = 0
        rw [SequenceSpace.WeightedLp.single_apply_ne 0 v h2, MalcevRing.lie_zero]
  have heval : malcevJacobian (zornShiftGen α hα 0 0) (zornShiftGen α hα 1 0)
      (zornShiftGen α hα 2 0) 0 =
      malcevJacobian (zornImagUnit 0) (zornImagUnit 1) (zornImagUnit 2) := by
    rw [malcevJacobian_apply, malcevJacobian_apply]
    rw [show zornShiftGen α hα 0 0 =
          ⟨SequenceSpace.WeightedLp.single 1 0 (zornImagUnit 0)⟩ from rfl,
      show zornShiftGen α hα 1 0 =
          ⟨SequenceSpace.WeightedLp.single 1 0 (zornImagUnit 1)⟩ from rfl,
      show zornShiftGen α hα 2 0 =
          ⟨SequenceSpace.WeightedLp.single 1 0 (zornImagUnit 2)⟩ from rfl]
    simp only [hs, ZornShiftAlgebra.add_apply]
    change SequenceSpace.WeightedLp.single 1 0 _ 0 + SequenceSpace.WeightedLp.single 1 0 _ 0 +
      SequenceSpace.WeightedLp.single 1 0 _ 0 = _
    simp
  rw [heval, malcevJacobian_zornImagUnit_zero_one_two] at h0
  have hnorm : ‖((12 : ℝ) • zornImagUnit 3)‖ = 0 := by rw [h0, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, norm_zornImagUnit] at hnorm
  norm_num at hnorm

/-- **Sharp bracket bound `B = 2` (`main.tex:552–554`, `774–777`)**: for every `X, Y` in
`ZornShiftAlgebra α hα`, `‖⁅X, Y⁆‖ ≤ 2 * ‖X‖ * ‖Y‖`. -/
theorem norm_lie_zornShiftAlgebra_le {α : ℝ} (hα : 0 < α) (X Y : ZornShiftAlgebra α hα) :
    ‖⁅X, Y⁆‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [← norm_zornShiftToAlt hα ⁅X, Y⁆, ← norm_zornShiftToAlt hα X, ← norm_zornShiftToAlt hα Y]
  let FX : ZornEnvelope α hα := zornShiftToEnvelope hα X
  let FY : ZornEnvelope α hα := zornShiftToEnvelope hα Y
  have hcomm : ‖zornShiftToAlt hα ⁅X, Y⁆‖ = ‖FX * FY - FY * FX‖ := by
    rw [zornShiftToAlt_apply, norm_altMalcev_zornEnvelope_of]
    exact congrArg (‖·‖) (zornShiftToEnvelope_lie hα X Y)
  calc ‖zornShiftToAlt hα ⁅X, Y⁆‖
      = ‖FX * FY - FY * FX‖ := hcomm
    _ ≤ ‖FX * FY‖ + ‖FY * FX‖ := norm_sub_le _ _
    _ ≤ ‖FX‖ * ‖FY‖ + ‖FY‖ * ‖FX‖ :=
        add_le_add (norm_mul_zornEnvelope_le FX FY) (norm_mul_zornEnvelope_le FY FX)
    _ = 2 * ‖zornShiftToAlt hα X‖ * ‖zornShiftToAlt hα Y‖ := by
        rw [zornShiftToAlt_apply, zornShiftToAlt_apply, norm_altMalcev_zornEnvelope_of,
          norm_altMalcev_zornEnvelope_of]
        ring

/-- **Sharpness of `B = 2` (`main.tex:558–562`)**: on `x = e_0 S^0` and `y = e_1 S^0`,
`‖x‖ = 1`, `‖y‖ = 1`, `⁅x, y⁆ = 2 • (e_4 S^0)`, and `‖⁅x, y⁆‖ = 2 = 2 * ‖x‖ * ‖y‖`. -/
theorem norm_lie_zornShiftGen_zero_one {α : ℝ} (hα : 0 < α) :
    ‖zornShiftGen α hα 0 0‖ = 1 ∧
    ‖zornShiftGen α hα 1 0‖ = 1 ∧
    ⁅zornShiftGen α hα 0 0, zornShiftGen α hα 1 0⁆ = (2 : ℝ) • zornShiftGen α hα 4 0 ∧
    ‖⁅zornShiftGen α hα 0 0, zornShiftGen α hα 1 0⁆‖ = 2 := by
  have hcomm_unit : ⁅zornImagUnit 0, zornImagUnit 1⁆ = (2 : ℝ) • zornImagUnit 4 := by
    ext : 1
    rw [val_lie_zornImaginary, val_zornImagUnit, val_zornImagUnit, zornImagBasis_comm_zero_one,
      ZornImaginary.val_smul, val_zornImagUnit]
  have hbr : ⁅zornShiftGen α hα 0 0, zornShiftGen α hα 1 0⁆ =
      (2 : ℝ) • zornShiftGen α hα 4 0 := by
    rw [lie_zornShiftGen, zero_add, hcomm_unit]
    refine ZornShiftAlgebra.ext_apply fun k ↦ ?_
    rw [ZornShiftAlgebra.smul_apply]
    change SequenceSpace.WeightedLp.single 1 0 ((2 : ℝ) • zornImagUnit 4) k =
      (2 : ℝ) • zornShiftGen α hα 4 0 k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [SequenceSpace.WeightedLp.single_apply_ne 0 _ hk, zornShiftGen_apply_ne α hα 4 0 hk,
        smul_zero]
  refine ⟨by simp, by simp, hbr, ?_⟩
  rw [hbr, norm_smul, Real.norm_eq_abs, norm_zornShiftGen, pow_zero]
  norm_num

/-- Explicit Zorn BCH radius `bchRadius K 2 = 1 / (8 * K)` (`main.tex:554`, `562`, `779`). -/
theorem bchRadius_zorn (K : ℝ) : bchRadius K 2 = 1 / (8 * K) := by
  rw [bchRadius_apply]
  ring

/-- **Explicit Zorn BCH absolute convergence (`main.tex:554`, `778–781`)**: whenever `1 ≤ K`,
`∀ t w, |α_coeff t w| ≤ K`, and `‖X‖ + ‖Y‖ < 1 / (8 * K)` (`= bchRadius K 2`), the homogeneous
BCH series converges absolutely in norm in `ZornShiftAlgebra α hα` and its partial sums converge
to `bchSeries α_coeff X Y`. -/
theorem summable_bchHomogeneous_zornShiftAlgebra {α : ℝ} (hα : 0 < α) {K : ℝ} (hK : 1 ≤ K)
    {α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hcoeff : ∀ t w, |α_coeff t w| ≤ K) {X Y : ZornShiftAlgebra α hα}
    (hXY : ‖X‖ + ‖Y‖ < 1 / (8 * K)) :
    (Summable fun k : ℕ ↦ ‖bchHomogeneous α_coeff X Y (k + 1)‖) ∧
      Tendsto (fun N : ℕ ↦ bchTrunc α_coeff N X Y) atTop (𝓝 (bchSeries α_coeff X Y)) := by
  have hconv : (2 : ℝ) * (‖X‖ + ‖Y‖) < 1 / (4 * K) := by
    have hKpos : 0 < K := by linarith
    have hrad : (2 : ℝ) * (1 / (8 * K)) = 1 / (4 * K) := by
      field_simp [hKpos.ne']
      ring
    linarith
  exact ⟨summable_norm_bchHomogeneous (norm_lie_zornShiftAlgebra_le hα) hK hcoeff hconv,
    tendsto_bchTrunc_bchSeries (norm_lie_zornShiftAlgebra_le hα) hK hcoeff hconv⟩

/-- **Compatibility of Zorn `bchSeries` with `zornShiftToAlt` (`main.tex:145–152`, `770–781`)**:
for `‖X‖ + ‖Y‖ < 1 / (8 * K)`, `zornShiftToAlt hα` maps `bchSeries α_coeff X Y` to
`bchSeries α_coeff (zornShiftToAlt hα X) (zornShiftToAlt hα Y)` in
`AltMalcev (ZornEnvelope α hα)`. -/
theorem map_bchSeries_zornShiftToAlt {α : ℝ} (hα : 0 < α) {K : ℝ} (hK : 1 ≤ K)
    {α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hcoeff : ∀ t w, |α_coeff t w| ≤ K) {X Y : ZornShiftAlgebra α hα}
    (hXY : ‖X‖ + ‖Y‖ < 1 / (8 * K)) :
    zornShiftToAlt hα (bchSeries α_coeff X Y) =
      bchSeries α_coeff (zornShiftToAlt hα X) (zornShiftToAlt hα Y) := by
  let ι := zornShiftToAlt hα
  have htree : ∀ (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool),
      ι (evalTreeBracket X Y t w) = evalTreeBracket (ι X) (ι Y) t w := by
    intro t
    induction t with
    | nil =>
      intro w
      rw [evalTreeBracket_nil, evalTreeBracket_nil]
      cases w nilLeafIdx <;> rfl
    | node u l r ihl ihr =>
      cases u
      intro w
      rw [evalTreeBracket_node, evalTreeBracket_node, ι.map_lie, ihl, ihr]
  have hhom : ∀ k : ℕ,
      ι (bchHomogeneous α_coeff X Y (k + 1)) =
        bchHomogeneous α_coeff (ι X) (ι Y) (k + 1) := fun k ↦ by
    rw [bchHomogeneous_succ, bchHomogeneous_succ, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, htree]
  have hsum : Summable fun k : ℕ ↦ bchHomogeneous α_coeff X Y (k + 1) :=
    .of_norm (summable_bchHomogeneous_zornShiftAlgebra hα hK hcoeff hXY).1
  have hmap : ∑' k : ℕ, ι (bchHomogeneous α_coeff X Y (k + 1)) =
      ι (∑' k : ℕ, bchHomogeneous α_coeff X Y (k + 1)) :=
    (hsum.hasSum.map ι.toAddMonoidHom (continuous_zornShiftToAlt hα)).tsum_eq
  rw [bchSeries_apply, bchSeries_apply, ← hmap]
  exact tsum_congr hhom

end ZornShiftProperties

end Papers.arxiv_2511_06357
