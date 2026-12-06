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

public import Papers.arxiv_2511_06357.ZornOctonion
public import Papers.arxiv_2511_06357.Defs
public import PaperLib.Analysis.SequenceSpace.WeightedLp

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted Alternative Banach Shift Envelope `ZornEnvelope`

Formalization of the infinite-dimensional weighted `ℓ¹` alternative Cauchy convolution envelope
`ZornEnvelope α hα` (`ℓ¹_α(ℕ, 𝕆_s)`) in Section 4.1, Section 4.3, and Section 5 (`main.tex:548`,
`697`, `758–770`) of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special
Banach–Malcev Algebras of Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

- **Exponential weight and envelope**: `zornExpWeight α n = α ^ n` (`0 < α`) and the Banach space
  `ZornEnvelope α hα` built on `SequenceSpace.WeightedLp 1 (zornExpWeight α) _ ZornOctonion`.
- **Alternative Cauchy shift convolution**: `instNonUnitalNonAssocRingZornEnvelope`,
  `instIsAlternativeZornEnvelope`, and submultiplicativity `norm_mul_zornEnvelope_le`.
- **Non-associativity and non-embeddability**: `not_associative_zornEnvelope` and
  `not_injective_mulHom_zornEnvelope` showing `ZornEnvelope α hα` admits no injective
  multiplicative homomorphism into any associative semigroup / Banach algebra / C*-algebra.
- **Commutator Malcev structure**: diamond-free `NormedMalcevRing` and `NormedMalcevAlgebra ℝ`
  instances on `AltMalcev (ZornEnvelope α hα)`.

## Main declarations

- `Papers.arxiv_2511_06357.zornExpWeight`, `Papers.arxiv_2511_06357.zornExpWeight_pos`
- `Papers.arxiv_2511_06357.ZornEnvelope`, `Papers.arxiv_2511_06357.norm_zornEnvelope_eq_tsum`
- `Papers.arxiv_2511_06357.norm_mul_zornEnvelope_le`,
  `Papers.arxiv_2511_06357.zornEnvelopeSingle`, `Papers.arxiv_2511_06357.zornEnvelopeSingle_mul`
- `Papers.arxiv_2511_06357.not_associative_zornEnvelope`,
  `Papers.arxiv_2511_06357.not_injective_mulHom_zornEnvelope`
- `Papers.arxiv_2511_06357.instNormedMalcevRingAltMalcevZornEnvelope`,
  `Papers.arxiv_2511_06357.instNormedMalcevAlgebraAltMalcevZornEnvelope`
-/

public noncomputable section

open Filter Finset
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2511_06357

/-! ### 1. Exponential weight and `ZornEnvelope α hα` -/

section ZornEnvelopeAlgebra

/-- Exponential shift weight sequence `w_n = α ^ n` (`main.tex:550`, `760`). -/
@[nolint defsWithUnderscore]
def zornExpWeight (α : ℝ) (n : ℕ) : ℝ := α ^ n

/-- Definitional unfolding of `zornExpWeight`. -/
theorem zornExpWeight_def : zornExpWeight = fun (α : ℝ) (n : ℕ) ↦ α ^ n := by rfl

/-- Evaluation of `zornExpWeight`. -/
@[simp, grind =]
theorem zornExpWeight_apply (α : ℝ) (n : ℕ) : zornExpWeight α n = α ^ n := by rfl

/-- Positivity of `zornExpWeight α` when `0 < α`. -/
theorem zornExpWeight_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < zornExpWeight α n := by
  rw [zornExpWeight_apply]
  positivity

/-- Alternative Banach shift envelope `ℓ¹_α(ℕ, 𝕆_s)` on `SequenceSpace.WeightedLp 1` with Cauchy
shift convolution `(F * G) k = ∑ ij ∈ antidiagonal k, F ij.1 * G ij.2` (`main.tex:548`, `758`). -/
@[ext]
structure ZornEnvelope (α : ℝ) (hα : 0 < α) where
  /-- Underlying weighted `ℓ¹` sequence in `SequenceSpace.WeightedLp`. -/
  toWeightedLp :
    SequenceSpace.WeightedLp 1 (zornExpWeight α) (zornExpWeight_pos hα) ZornOctonion

attribute [nolint defsWithUnderscore] ZornEnvelope.toWeightedLp

@[nolint defsWithUnderscore]
instance instFunLikeZornEnvelope {α : ℝ} (hα : 0 < α) :
    FunLike (ZornEnvelope α hα) ℕ ZornOctonion where
  coe F := F.toWeightedLp
  coe_injective _ _ h := ZornEnvelope.ext (DFunLike.coe_injective h)

/-- Sequencewise extensionality on `ZornEnvelope α hα`. -/
theorem ZornEnvelope.ext_apply {α : ℝ} {hα : 0 < α} {F G : ZornEnvelope α hα}
    (h : ∀ n, F n = G n) : F = G :=
  DFunLike.ext F G h

/-- Weighted `ℓ¹` summability of the Cauchy convolution of two elements of `ZornEnvelope α hα`. -/
theorem summable_zornEnvelope_cauchy {α : ℝ} (hα : 0 < α)
    (F G : ZornEnvelope α hα) :
    Summable fun n : ℕ ↦
      zornExpWeight α n * ‖∑ ij ∈ Finset.antidiagonal n, F ij.1 * G ij.2‖ := by
  let f : ℕ → ℝ := fun n ↦ zornExpWeight α n * ‖F n‖
  let g : ℕ → ℝ := fun n ↦ zornExpWeight α n * ‖G n‖
  have hf : Summable f := SequenceSpace.WeightedLp.summable_mul_norm_one F.toWeightedLp
  have hg : Summable g := SequenceSpace.WeightedLp.summable_mul_norm_one G.toWeightedLp
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    hf.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (zornExpWeight_pos hα n).le
      (norm_nonneg _))).symm
  have hg_norm : Summable fun n ↦ ‖g n‖ :=
    hg.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (zornExpWeight_pos hα n).le
      (norm_nonneg _))).symm
  have hdom : Summable fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf hg_norm hg
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (zornExpWeight_pos hα n).le (norm_nonneg _)) (fun n ↦ ?_) hdom
  calc zornExpWeight α n * ‖∑ ij ∈ Finset.antidiagonal n, F ij.1 * G ij.2‖
      ≤ zornExpWeight α n * ∑ ij ∈ Finset.antidiagonal n, ‖F ij.1 * G ij.2‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (zornExpWeight_pos hα n).le
    _ = ∑ ij ∈ Finset.antidiagonal n, zornExpWeight α n * ‖F ij.1 * G ij.2‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have hsum_idx : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        calc zornExpWeight α n * ‖F ij.1 * G ij.2‖
            ≤ α ^ (ij.1 + ij.2) * (‖F ij.1‖ * ‖G ij.2‖) := by
              rw [zornExpWeight_apply, hsum_idx]
              exact mul_le_mul_of_nonneg_left (norm_mul_zornOctonion_le _ _) (by positivity)
          _ = f ij.1 * g ij.2 := by
              simp only [f, g, zornExpWeight_apply, pow_add]
              ring

@[nolint defsWithUnderscore]
instance instNonUnitalNonAssocRingZornEnvelope {α : ℝ} (hα : 0 < α) :
    NonUnitalNonAssocRing (ZornEnvelope α hα) where
  zero := ⟨0⟩
  add F G := ⟨F.toWeightedLp + G.toWeightedLp⟩
  neg F := ⟨-F.toWeightedLp⟩
  sub F G := ⟨F.toWeightedLp - G.toWeightedLp⟩
  nsmul n F := ⟨n • F.toWeightedLp⟩
  zsmul n F := ⟨n • F.toWeightedLp⟩
  mul F G := ⟨SequenceSpace.WeightedLp.ofSummableOne
    (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, F ij.1 * G ij.2)
    (summable_zornEnvelope_cauchy hα F G)⟩
  add_assoc F G H := ZornEnvelope.ext (add_assoc F.toWeightedLp G.toWeightedLp H.toWeightedLp)
  zero_add F := ZornEnvelope.ext (zero_add F.toWeightedLp)
  add_zero F := ZornEnvelope.ext (add_zero F.toWeightedLp)
  nsmul_zero F := ZornEnvelope.ext (zero_nsmul F.toWeightedLp)
  nsmul_succ n F := ZornEnvelope.ext (succ_nsmul F.toWeightedLp n)
  zsmul_zero' F := ZornEnvelope.ext (zero_zsmul F.toWeightedLp)
  zsmul_succ' n F := ZornEnvelope.ext (SubNegMonoid.zsmul_succ' n F.toWeightedLp)
  zsmul_neg' n F := ZornEnvelope.ext (SubNegMonoid.zsmul_neg' n F.toWeightedLp)
  neg_add_cancel F := ZornEnvelope.ext (neg_add_cancel F.toWeightedLp)
  add_comm F G := ZornEnvelope.ext (add_comm F.toWeightedLp G.toWeightedLp)
  sub_eq_add_neg F G := ZornEnvelope.ext (sub_eq_add_neg F.toWeightedLp G.toWeightedLp)
  left_distrib F G H := ZornEnvelope.ext_apply fun n ↦ by
    change ∑ ij ∈ Finset.antidiagonal n, F ij.1 * (G ij.2 + H ij.2) =
      (∑ ij ∈ Finset.antidiagonal n, F ij.1 * G ij.2) +
        ∑ ij ∈ Finset.antidiagonal n, F ij.1 * H ij.2
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ left_distrib _ _ _
  right_distrib F G H := ZornEnvelope.ext_apply fun n ↦ by
    change ∑ ij ∈ Finset.antidiagonal n, (F ij.1 + G ij.1) * H ij.2 =
      (∑ ij ∈ Finset.antidiagonal n, F ij.1 * H ij.2) +
        ∑ ij ∈ Finset.antidiagonal n, G ij.1 * H ij.2
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ right_distrib _ _ _
  zero_mul F := ZornEnvelope.ext_apply fun n ↦ by
    change ∑ ij ∈ Finset.antidiagonal n, (0 : ZornOctonion) * F ij.2 = 0
    simp
  mul_zero F := ZornEnvelope.ext_apply fun n ↦ by
    change ∑ ij ∈ Finset.antidiagonal n, F ij.1 * (0 : ZornOctonion) = 0
    simp

/-- Cauchy convolution formula `(F * G) n = ∑ ij ∈ antidiagonal n, F ij.1 * G ij.2`. -/
@[simp, grind =]
theorem ZornEnvelope.mul_apply {α : ℝ} {hα : 0 < α} (F G : ZornEnvelope α hα) (n : ℕ) :
    (F * G) n = ∑ ij ∈ Finset.antidiagonal n, F ij.1 * G ij.2 := by rfl

@[simp, grind =]
theorem ZornEnvelope.zero_apply {α : ℝ} {hα : 0 < α} (n : ℕ) :
    (0 : ZornEnvelope α hα) n = 0 := by rfl

@[simp, grind =]
theorem ZornEnvelope.add_apply {α : ℝ} {hα : 0 < α} (F G : ZornEnvelope α hα) (n : ℕ) :
    (F + G) n = F n + G n := by rfl

@[simp, grind =]
theorem ZornEnvelope.sub_apply {α : ℝ} {hα : 0 < α} (F G : ZornEnvelope α hα) (n : ℕ) :
    (F - G) n = F n - G n := by rfl

@[nolint defsWithUnderscore]
instance instModuleRealZornEnvelope {α : ℝ} (hα : 0 < α) :
    Module ℝ (ZornEnvelope α hα) where
  smul r F := ⟨r • F.toWeightedLp⟩
  one_smul F := ZornEnvelope.ext (one_smul ℝ F.toWeightedLp)
  mul_smul r s F := ZornEnvelope.ext (mul_smul r s F.toWeightedLp)
  smul_zero r := ZornEnvelope.ext (smul_zero r)
  smul_add r F G := ZornEnvelope.ext (smul_add r F.toWeightedLp G.toWeightedLp)
  add_smul r s F := ZornEnvelope.ext (add_smul r s F.toWeightedLp)
  zero_smul F := ZornEnvelope.ext (zero_smul ℝ F.toWeightedLp)

@[simp, grind =]
theorem ZornEnvelope.smul_apply {α : ℝ} {hα : 0 < α} (r : ℝ) (F : ZornEnvelope α hα) (n : ℕ) :
    (r • F) n = r • F n := by rfl

instance instIsScalarTowerZornEnvelope {α : ℝ} (hα : 0 < α) :
    IsScalarTower ℝ (ZornEnvelope α hα) (ZornEnvelope α hα) where
  smul_assoc r F G := ZornEnvelope.ext_apply fun n ↦ by
    change ((r • F) * G) n = (r • (F * G)) n
    rw [ZornEnvelope.mul_apply, ZornEnvelope.smul_apply, ZornEnvelope.mul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ (smul_mul_assoc r (F ij.1) (G ij.2))

instance instSMulCommClassZornEnvelope {α : ℝ} (hα : 0 < α) :
    SMulCommClass ℝ (ZornEnvelope α hα) (ZornEnvelope α hα) where
  smul_comm r F G := ZornEnvelope.ext_apply fun n ↦ by
    change (r • (F * G)) n = (F * (r • G)) n
    rw [ZornEnvelope.smul_apply, ZornEnvelope.mul_apply, ZornEnvelope.mul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ (mul_smul_comm r (F ij.1) (G ij.2)).symm

private theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (Φ : ℕ → ℕ → ℕ → M)
    (n : ℕ) :
    (∑ pq ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal pq.1, Φ ij.1 ij.2 pq.2) =
      ∑ pq ∈ Finset.antidiagonal n, ∑ jk ∈ Finset.antidiagonal pq.2, Φ pq.1 jk.1 jk.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨⟨p, q⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨p1, q1⟩, ⟨i1, j1⟩⟩ hx ⟨⟨p2, q2⟩, ⟨i2, j2⟩⟩ hy heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
    injection heq with h1 h2
    injection h1 with hi _
    injection h2 with hj hk
    have hq : q1 = q2 := hk
    have hj' : j1 = j2 := hj
    have hi' : i1 = i2 := hi
    have hp : p1 = p2 := by omega
    subst hp hq hi' hj'
    rfl
  · rintro ⟨⟨p, q⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    refine ⟨⟨(p + j, k), (p, j)⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · simp [hy.2]

private theorem eq_zero_of_add_self_zornOctonion {a : ZornOctonion} (h : a + a = 0) : a = 0 := by
  calc a = ((2 : ℝ)⁻¹ * 2) • a := by norm_num
    _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • a) := mul_smul _ _ _
    _ = (2 : ℝ)⁻¹ • (a + a) := by rw [two_smul]
    _ = 0 := by rw [h, smul_zero]

/-- `ZornEnvelope α hα` is an alternative algebra under Cauchy shift convolution. -/
instance instIsAlternativeZornEnvelope {α : ℝ} (hα : 0 < α) :
    IsAlternative (ZornEnvelope α hα) where
  left_alt F G := ZornEnvelope.ext_apply fun n ↦ sub_eq_zero.mp <| by
    rw [← ZornEnvelope.sub_apply]
    have hL : (F * F * G) n =
        ∑ pq ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal pq.1,
          F ij.1 * F ij.2 * G pq.2 := by
      simp_rw [ZornEnvelope.mul_apply, Finset.sum_mul]
    have hR : (F * (F * G)) n =
        ∑ pq ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal pq.1,
          F ij.1 * (F ij.2 * G pq.2) := by
      simp_rw [ZornEnvelope.mul_apply, Finset.mul_sum]
      exact (sum_antidiagonal_assoc (fun i j k ↦ F i * (F j * G k)) n).symm
    rw [ZornEnvelope.sub_apply, hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun pq _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine eq_zero_of_add_self_zornOctonion ?_
    let S := ∑ ij ∈ Finset.antidiagonal pq.1,
      (F ij.1 * F ij.2 * G pq.2 - F ij.1 * (F ij.2 * G pq.2))
    have hswap : S = ∑ ij ∈ Finset.antidiagonal pq.1,
        (F ij.2 * F ij.1 * G pq.2 - F ij.2 * (F ij.1 * G pq.2)) := by
      simpa [S] using (Finset.Nat.sum_antidiagonal_swap
        (f := fun ij : ℕ × ℕ ↦ F ij.1 * F ij.2 * G pq.2 - F ij.1 * (F ij.2 * G pq.2))).symm
    change S + S = 0
    conv_rhs => rw [← Finset.sum_const_zero (s := Finset.antidiagonal pq.1)]
    conv_lhs => arg 1; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simpa only [associator_apply] using associator_add_swap_left (F ij.2) (F ij.1) (G pq.2)
  right_alt F G := ZornEnvelope.ext_apply fun n ↦ sub_eq_zero.mp <| by
    rw [← ZornEnvelope.sub_apply]
    have hL : (F * G * G) n =
        ∑ pq ∈ Finset.antidiagonal n, ∑ jk ∈ Finset.antidiagonal pq.2,
          F pq.1 * G jk.1 * G jk.2 := by
      simp_rw [ZornEnvelope.mul_apply, Finset.sum_mul]
      exact sum_antidiagonal_assoc (fun i j k ↦ F i * G j * G k) n
    have hR : (F * (G * G)) n =
        ∑ pq ∈ Finset.antidiagonal n, ∑ jk ∈ Finset.antidiagonal pq.2,
          F pq.1 * (G jk.1 * G jk.2) := by
      simp_rw [ZornEnvelope.mul_apply, Finset.mul_sum]
    rw [ZornEnvelope.sub_apply, hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun pq _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine eq_zero_of_add_self_zornOctonion ?_
    let S := ∑ jk ∈ Finset.antidiagonal pq.2,
      (F pq.1 * G jk.1 * G jk.2 - F pq.1 * (G jk.1 * G jk.2))
    have hswap : S = ∑ jk ∈ Finset.antidiagonal pq.2,
        (F pq.1 * G jk.2 * G jk.1 - F pq.1 * (G jk.2 * G jk.1)) := by
      simpa [S] using (Finset.Nat.sum_antidiagonal_swap
        (f := fun jk : ℕ × ℕ ↦ F pq.1 * G jk.1 * G jk.2 - F pq.1 * (G jk.1 * G jk.2))).symm
    change S + S = 0
    conv_rhs => rw [← Finset.sum_const_zero (s := Finset.antidiagonal pq.2)]
    conv_lhs => arg 1; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    simpa only [associator_apply] using associator_add_swap_right (F pq.1) (G jk.2) (G jk.1)

@[nolint defsWithUnderscore]
instance instNormZornEnvelope {α : ℝ} (hα : 0 < α) : Norm (ZornEnvelope α hα) where
  norm F := ‖F.toWeightedLp‖

@[nolint defsWithUnderscore]
instance instNormedAddCommGroupZornEnvelope {α : ℝ} (hα : 0 < α) :
    NormedAddCommGroup (ZornEnvelope α hα) where
  dist F G := dist F.toWeightedLp G.toWeightedLp
  edist F G := edist F.toWeightedLp G.toWeightedLp
  dist_self F := dist_self F.toWeightedLp
  dist_comm F G := dist_comm F.toWeightedLp G.toWeightedLp
  dist_triangle F G H := dist_triangle F.toWeightedLp G.toWeightedLp H.toWeightedLp
  edist_dist F G := edist_dist F.toWeightedLp G.toWeightedLp
  eq_of_dist_eq_zero h := ZornEnvelope.ext (eq_of_dist_eq_zero h)
  dist_eq F G := dist_eq_norm_neg_add F.toWeightedLp G.toWeightedLp

@[nolint defsWithUnderscore]
instance instNormedSpaceZornEnvelope {α : ℝ} (hα : 0 < α) :
    NormedSpace ℝ (ZornEnvelope α hα) where
  norm_smul_le r F := norm_smul_le r F.toWeightedLp

instance instCompleteSpaceZornEnvelope {α : ℝ} (hα : 0 < α) :
    CompleteSpace (ZornEnvelope α hα) :=
  let e : ZornEnvelope α hα ≃ᵢ
      SequenceSpace.WeightedLp 1 (zornExpWeight α) (zornExpWeight_pos hα) ZornOctonion :=
    { toFun := ZornEnvelope.toWeightedLp
      invFun := ZornEnvelope.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.mpr inferInstance

/-- Explicit weighted `ℓ¹` norm formula on `ZornEnvelope α hα`. -/
theorem norm_zornEnvelope_eq_tsum {α : ℝ} {hα : 0 < α} (F : ZornEnvelope α hα) :
    ‖F‖ = ∑' n : ℕ, α ^ n * ‖F n‖ := by
  change ‖F.toWeightedLp‖ = _
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  simp_rw [zornExpWeight_apply]
  rfl

/-- Submultiplicativity `‖F * G‖ ≤ ‖F‖ * ‖G‖` of the Cauchy shift product on `ZornEnvelope α hα`.
-/
theorem norm_mul_zornEnvelope_le {α : ℝ} {hα : 0 < α} (F G : ZornEnvelope α hα) :
    ‖F * G‖ ≤ ‖F‖ * ‖G‖ := by
  let f : ℕ → ℝ := fun n ↦ α ^ n * ‖F n‖
  let g : ℕ → ℝ := fun n ↦ α ^ n * ‖G n‖
  have hf : Summable f := SequenceSpace.WeightedLp.summable_mul_norm_one F.toWeightedLp
  have hg : Summable g := SequenceSpace.WeightedLp.summable_mul_norm_one G.toWeightedLp
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    hf.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hg_norm : Summable fun n ↦ ‖g n‖ :=
    hg.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hfg : Summable fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf hg_norm hg
  have hprod_sum : Summable fun n : ℕ ↦ α ^ n * ‖(F * G) n‖ :=
    SequenceSpace.WeightedLp.summable_mul_norm_one (F * G).toWeightedLp
  rw [norm_zornEnvelope_eq_tsum, norm_zornEnvelope_eq_tsum, norm_zornEnvelope_eq_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm]
  refine hprod_sum.tsum_le_tsum (fun n ↦ ?_) hfg
  calc α ^ n * ‖∑ ij ∈ Finset.antidiagonal n, F ij.1 * G ij.2‖
      ≤ α ^ n * ∑ ij ∈ Finset.antidiagonal n, ‖F ij.1 * G ij.2‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ ij ∈ Finset.antidiagonal n, α ^ n * ‖F ij.1 * G ij.2‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have hidx : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        calc α ^ n * ‖F ij.1 * G ij.2‖
            ≤ α ^ (ij.1 + ij.2) * (‖F ij.1‖ * ‖G ij.2‖) := by
              rw [hidx]
              exact mul_le_mul_of_nonneg_left (norm_mul_zornOctonion_le _ _) (by positivity)
          _ = f ij.1 * g ij.2 := by
              simp only [f, g, pow_add]
              ring

/-- Single-mode shift element `a S^n` in `ZornEnvelope α hα`. -/
@[nolint defsWithUnderscore]
def zornEnvelopeSingle {α : ℝ} (hα : 0 < α) (n : ℕ) (a : ZornOctonion) : ZornEnvelope α hα :=
  ⟨SequenceSpace.WeightedLp.single 1 n a⟩

@[simp]
theorem zornEnvelopeSingle_apply_self {α : ℝ} (hα : 0 < α) (n : ℕ) (a : ZornOctonion) :
    zornEnvelopeSingle hα n a n = a :=
  SequenceSpace.WeightedLp.single_apply_self n a

@[simp]
theorem zornEnvelopeSingle_apply_ne {α : ℝ} (hα : 0 < α) (n : ℕ) (a : ZornOctonion)
    {m : ℕ} (hmn : m ≠ n) : zornEnvelopeSingle hα n a m = 0 :=
  SequenceSpace.WeightedLp.single_apply_ne n a hmn

/-- Product of single-mode shift elements `(a S^m) * (b S^n) = (a * b) S^{m + n}`. -/
theorem zornEnvelopeSingle_mul {α : ℝ} (hα : 0 < α) (m n : ℕ) (a b : ZornOctonion) :
    zornEnvelopeSingle hα m a * zornEnvelopeSingle hα n b =
      zornEnvelopeSingle hα (m + n) (a * b) := by
  refine ZornEnvelope.ext_apply fun k ↦ ?_
  rw [ZornEnvelope.mul_apply]
  by_cases hk : k = m + n
  · subst hk
    rw [zornEnvelopeSingle_apply_self, Finset.sum_eq_single (m, n)]
    · rw [zornEnvelopeSingle_apply_self, zornEnvelopeSingle_apply_self]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = m + n := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 = m
      · exact absurd (Prod.ext h1 (by omega)) hne
      · rw [zornEnvelopeSingle_apply_ne hα m a h1, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) hnot
  · rw [zornEnvelopeSingle_apply_ne hα (m + n) (a * b) hk]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 = m
    · have h2 : ij.2 ≠ n := by omega
      rw [zornEnvelopeSingle_apply_ne hα n b h2, mul_zero]
    · rw [zornEnvelopeSingle_apply_ne hα m a h1, zero_mul]

/-- `ZornEnvelope α hα` is not associative (`main.tex:697`). -/
theorem not_associative_zornEnvelope {α : ℝ} (hα : 0 < α) :
    ∃ F G H : ZornEnvelope α hα, F * G * H ≠ F * (G * H) := by
  obtain ⟨x, y, z, hne⟩ := not_associative_zornOctonion
  refine ⟨zornEnvelopeSingle hα 0 x, zornEnvelopeSingle hα 0 y, zornEnvelopeSingle hα 0 z,
    fun heq ↦ hne ?_⟩
  rw [zornEnvelopeSingle_mul, zero_add, zornEnvelopeSingle_mul, zero_add,
    zornEnvelopeSingle_mul, zero_add, zornEnvelopeSingle_mul, zero_add] at heq
  have h0 := congrArg (fun F : ZornEnvelope α hα ↦ F 0) heq
  simpa using h0

/-- **Non-embeddability into associative / C*-algebras (`main.tex:697`)**: `ZornEnvelope α hα`
admits no injective multiplicative homomorphism into any associative semigroup `B` (in particular
into any associative Banach algebra or C*-algebra). -/
theorem not_injective_mulHom_zornEnvelope {α : ℝ} (hα : 0 < α) {B : Type*} [Semigroup B]
    (φ : ZornEnvelope α hα →ₙ* B) : ¬ Function.Injective φ := by
  intro hinj
  obtain ⟨F, G, H, hne⟩ := not_associative_zornEnvelope hα
  refine hne (hinj ?_)
  rw [map_mul, map_mul, mul_assoc, ← map_mul, ← map_mul]

@[nolint defsWithUnderscore]
instance instNormedMalcevRingAltMalcevZornEnvelope {α : ℝ} (hα : 0 < α) :
    NormedMalcevRing (AltMalcev (ZornEnvelope α hα)) :=
  @NormedMalcevRing.mk (AltMalcev (ZornEnvelope α hα))
    (inferInstanceAs (NormedAddCommGroup (ZornEnvelope α hα)))
    AltMalcev.instBracket MalcevRing.add_lie MalcevRing.lie_add MalcevRing.lie_self
    MalcevRing.malcev_jacobi_eq

@[nolint defsWithUnderscore]
instance instNormedMalcevAlgebraAltMalcevZornEnvelope {α : ℝ} (hα : 0 < α) :
    NormedMalcevAlgebra ℝ (AltMalcev (ZornEnvelope α hα)) :=
  @NormedMalcevAlgebra.mk ℝ _ (AltMalcev (ZornEnvelope α hα)) _
    (inferInstanceAs (NormedSpace ℝ (ZornEnvelope α hα)))
    MalcevAlgebra.smul_lie MalcevAlgebra.lie_smul

@[simp]
theorem norm_altMalcev_zornEnvelope_of {α : ℝ} {hα : 0 < α} (F : ZornEnvelope α hα) :
    ‖AltMalcev.of F‖ = ‖F‖ := by rfl

end ZornEnvelopeAlgebra

end Papers.arxiv_2511_06357
