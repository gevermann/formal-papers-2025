module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Bertin, T. Zaïmi, "A
   characterization of the distances between Pisot numbers generating the same number field",
   arXiv:2503.21028, https://arxiv.org/abs/2503.21028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2503_21028.Basic

import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Minkowski Simultaneous Approximation for Real Number Fields

Formalization of Theorem 1 and its explicit geometry-of-numbers proof from Bertin and Zaïmi,
*A characterization of the distances between Pisot numbers generating the same number field*
(`arXiv:2503.21028v1`, Sections 1 and 2), proved under standard Lean axioms.

Given a real number field `K` equipped with a distinguished real embedding `σ₁ : K →+* ℝ`, a
`ℤ`-basis `ω` of `𝓞 K` with fundamental-parallelepiped box bounds `ρ`, and `ε > 0`, we construct
the compact, convex, symmetric box `E = minkowskiCompactBody σ₁ ρ ε` in `mixedSpace K` of volume
`2 ^ d * vol(Λ)`, where `vol(Λ) = √|Δ_K| / 2 ^ t` (`covolume_integerLattice_eq`) and
`c = basisMinkowskiConst K ρ ε` is given by Equation (4). Minkowski's convex body theorem produces
a nonzero algebraic integer `α : 𝓞 K` inside `Λ ∩ E`, and Equation (3)
(`mixedSpace_mem_lattice_add_parallelepipedBox`) decomposes `(x₁ / σ₁ α, x_w / σ_w α)` into an
integer lattice point `σ(β)` plus a bounded remainder `b`, yielding `θ = α * β : 𝓞 K` within `c`
of `x₁` at `σ₁` and within `ε` of `x_w` at all remaining infinite places `w ≠ realPlace σ₁`. We
also define the limiting constant `remarkBound K ρ` (`B_K` at `ε = 1`) used in the concluding
Remark of `arXiv:2503.21028v1`.

## Main declarations

* `Papers.arxiv_2503_21028.covolume_integerLattice_eq`: the covolume of `Λ = σ(𝓞 K)` in
  `mixedSpace K` equals `√|Δ_K| / 2 ^ t`.
* `Papers.arxiv_2503_21028.IsParallelepipedBound`,
  `Papers.arxiv_2503_21028.exists_parallelepipedBound_of_basis`,
  `Papers.arxiv_2503_21028.exists_parallelepipedBound`: fundamental parallelepiped box bounds
  `ρ` for a `ℤ`-basis of `𝓞 K`.
* `Papers.arxiv_2503_21028.mixedSpace_mem_lattice_add_parallelepipedBox`: decomposition
  `V ⊆ Λ + B` (Equation (3)).
* `Papers.arxiv_2503_21028.basisMinkowskiConst`,
  `Papers.arxiv_2503_21028.remarkBound`: explicit Minkowski approximation constant `c`
  (Equation (4)) and its `ε = 1` specialization `B_K`.
* `Papers.arxiv_2503_21028.minkowskiCompactBody`,
  `Papers.arxiv_2503_21028.volume_minkowskiCompactBody_eq`,
  `Papers.arxiv_2503_21028.exists_ne_zero_mem_minkowskiCompactBody`: the compact convex
  symmetric body `E ⊆ mixedSpace K`, the identity `vol(E) = vol(Λ) * 2 ^ d`, and existence of a
  nonzero lattice point `α ∈ 𝓞 K` in `Λ ∩ E`.
* `Papers.arxiv_2503_21028.exists_ringOfIntegers_approx_of_parallelepipedBound`,
  `Papers.arxiv_2503_21028.theorem_one_of_parallelepipedBound`: basis-explicit simultaneous
  Minkowski approximation with constant `basisMinkowskiConst K ρ ε`.
* `Papers.arxiv_2503_21028.exists_ringOfIntegers_approx`,
  `Papers.arxiv_2503_21028.theorem_one`: basis-free uniform simultaneous approximation and
  Theorem 1 of `arXiv:2503.21028v1`.

## Source correspondence

* `main.tex` (`arXiv:2503.21028v1`), Section 1 (Theorem 1) and
  Section 2 (Proof of Theorem 1, Equations (2)–(4), and Remark definition of `B_K`).

## Formalization Notes

None in this module.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_21028

section ParallelepipedBound

/-- Positive placewise bounds `ρ : InfinitePlace K → ℝ` such that the closed fundamental
parallelepiped of a `ℤ`-basis `ω` of `𝓞 K` in `mixedSpace K` is contained in the product of
closed intervals `[-ρ w, ρ w]` at real places and closed discs of radius `√(ρ w)` at complex
places. -/
def IsParallelepipedBound {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι ℤ (𝓞 K)) (ρ : InfinitePlace K → ℝ) : Prop :=
  (∀ w, 0 < ρ w) ∧
    ∀ c : ι → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ w : {w : InfinitePlace K // IsReal w},
        |∑ i, c i * embedding_of_isReal w.prop ((ω i : 𝓞 K) : K)| ≤ ρ w.val) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖∑ i, (c i : ℂ) * w.val.embedding ((ω i : 𝓞 K) : K)‖ ≤ Real.sqrt (ρ w.val))

@[simp, grind =]
theorem isParallelepipedBound_iff {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} :
    IsParallelepipedBound ω ρ ↔
      (∀ w, 0 < ρ w) ∧
        ∀ c : ι → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
          (∀ w : {w : InfinitePlace K // IsReal w},
            |∑ i, c i * embedding_of_isReal w.prop ((ω i : 𝓞 K) : K)| ≤ ρ w.val) ∧
          (∀ w : {w : InfinitePlace K // IsComplex w},
            ‖∑ i, (c i : ℂ) * w.val.embedding ((ω i : 𝓞 K) : K)‖ ≤ Real.sqrt (ρ w.val)) := by
  rfl

/-- Every finite `ℤ`-basis `ω` of `𝓞 K` admits positive fundamental-parallelepiped box bounds
`ρ : InfinitePlace K → ℝ`. -/
theorem exists_parallelepipedBound_of_basis {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι ℤ (𝓞 K)) :
    ∃ ρ : InfinitePlace K → ℝ, IsParallelepipedBound ω ρ := by
  let S : InfinitePlace K → ℝ := fun w ↦ 1 + ∑ i : ι, w ((ω i : 𝓞 K) : K)
  have hS_one : ∀ w, 1 ≤ S w := fun w ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ AbsoluteValue.nonneg w.1 _)
  have hS_pos : ∀ w, 0 < S w := fun w ↦ zero_lt_one.trans_le (hS_one w)
  refine ⟨fun w ↦ S w ^ 2,
    ⟨fun w ↦ sq_pos_of_pos (hS_pos w), fun c hc ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩⟩⟩
  · have hle : |∑ i, c i * embedding_of_isReal w.prop ((ω i : 𝓞 K) : K)| ≤ S w.val := by
      calc |∑ i, c i * embedding_of_isReal w.prop ((ω i : 𝓞 K) : K)|
          ≤ ∑ i, |c i * embedding_of_isReal w.prop ((ω i : 𝓞 K) : K)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, w.val ((ω i : 𝓞 K) : K) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hc i).1, ← Real.norm_eq_abs, ← Complex.norm_real,
              embedding_of_isReal_apply w.prop, norm_embedding_eq]
            exact mul_le_of_le_one_left (AbsoluteValue.nonneg w.val.1 _) (hc i).2
        _ ≤ S w.val := le_add_of_nonneg_left zero_le_one
    have hsq : S w.val ≤ S w.val ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right (hS_pos w.val).le (hS_one w.val)
    exact hle.trans hsq
  · rw [Real.sqrt_sq (hS_pos w.val).le]
    calc ‖∑ i, (c i : ℂ) * w.val.embedding ((ω i : 𝓞 K) : K)‖
        ≤ ∑ i, ‖(c i : ℂ) * w.val.embedding ((ω i : 𝓞 K) : K)‖ := norm_sum_le _ _
      _ ≤ ∑ i, w.val ((ω i : 𝓞 K) : K) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc i).1,
            norm_embedding_eq]
          exact mul_le_of_le_one_left (AbsoluteValue.nonneg w.val.1 _) (hc i).2
      _ ≤ S w.val := le_add_of_nonneg_left zero_le_one

/-- The canonical `ℤ`-basis `NumberField.RingOfIntegers.basis K` of `𝓞 K` admits positive
fundamental-parallelepiped box bounds `ρ : InfinitePlace K → ℝ`. -/
theorem exists_parallelepipedBound (K : Type*) [Field K] [NumberField K] :
    ∃ ρ : InfinitePlace K → ℝ, IsParallelepipedBound (NumberField.RingOfIntegers.basis K) ρ :=
  exists_parallelepipedBound_of_basis (NumberField.RingOfIntegers.basis K)

/-- Every vector `v : mixedSpace K` decomposes as `mixedEmbedding K (β : K) + b` with `β : 𝓞 K`,
`|b.1 w| ≤ ρ w` at all real places `w`, and `‖b.2 w‖ ≤ √(ρ w)` at all complex places `w`. -/
theorem mixedSpace_mem_lattice_add_parallelepipedBox {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ}
    (hρ : IsParallelepipedBound ω ρ) (v : mixedSpace K) :
    ∃ (β : 𝓞 K) (b : mixedSpace K),
      v = mixedEmbedding K (β : K) + b ∧
      (∀ w : {w : InfinitePlace K // IsReal w}, |b.1 w| ≤ ρ w.val) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w}, ‖b.2 w‖ ≤ Real.sqrt (ρ w.val)) := by
  let vω : ι → mixedSpace K := fun i ↦ mixedEmbedding K ((ω i : 𝓞 K) : K)
  have hφ_sum : ∀ f : ι → ℤ,
      mixedEmbedding K (((∑ i : ι, f i • ω i : 𝓞 K) : K)) = ∑ i : ι, (f i : ℝ) • vω i := by
    intro f
    change mixedEmbedding K (algebraMap (𝓞 K) K (∑ i : ι, f i • ω i)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  have hlat : ∀ j, latticeBasis K j =
      ∑ i : ι, (ω.repr (RingOfIntegers.basis K j) i : ℝ) • vω i := by
    intro j
    rw [latticeBasis_apply, integralBasis_apply]
    have hrepr := (RingOfIntegers.basis K j |> ω.sum_repr)
    conv_lhs => rw [← hrepr]
    exact hφ_sum _
  let r : ι → ℝ := fun i ↦
    ∑ j, (latticeBasis K).repr v j * (ω.repr (RingOfIntegers.basis K j) i : ℝ)
  have hv_sum : v = ∑ i : ι, r i • vω i := by
    calc v = ∑ j, (latticeBasis K).repr v j • latticeBasis K j :=
          ((latticeBasis K).sum_repr v).symm
      _ = ∑ j, (latticeBasis K).repr v j •
            ∑ i : ι, (ω.repr (RingOfIntegers.basis K j) i : ℝ) • vω i := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hlat j]
      _ = ∑ j, ∑ i : ι,
            ((latticeBasis K).repr v j * (ω.repr (RingOfIntegers.basis K j) i : ℝ)) • vω i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
      _ = ∑ i : ι, r i • vω i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul.symm
  let β : 𝓞 K := ∑ i : ι, ⌊r i⌋ • ω i
  let c : ι → ℝ := fun i ↦ Int.fract (r i)
  let b : mixedSpace K := ∑ i : ι, c i • vω i
  have hβ : mixedEmbedding K (β : K) = ∑ i : ι, (⌊r i⌋ : ℝ) • vω i := hφ_sum fun i ↦ ⌊r i⌋
  have hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨Int.fract_nonneg (r i), (Int.fract_lt_one (r i)).le⟩
  refine ⟨β, b, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [hβ]
    dsimp only [b, c]
    rw [← Finset.sum_add_distrib]
    rw [hv_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, Int.floor_add_fract]
  · have hb1 : b.1 w = ∑ i : ι, c i * embedding_of_isReal w.prop ((ω i : 𝓞 K) : K) := by
      dsimp only [b, vω]
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        mixedEmbedding_apply_isReal]
    rw [hb1]
    exact (hρ.2 c hc).1 w
  · have hb2 : b.2 w = ∑ i : ι, (c i : ℂ) * w.val.embedding ((ω i : 𝓞 K) : K) := by
      dsimp only [b, vω]
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
        mixedEmbedding_apply_isComplex]
    rw [hb2]
    exact (hρ.2 c hc).2 w

end ParallelepipedBound

section MinkowskiConstants

/-- The explicit Minkowski approximation constant
`c = 2 ^ t * √|Δ_K| * (∏ w, ρ w) / (π ^ t * ε ^ (d - 1))` associated to a number field `K`,
placewise bounds `ρ`, and precision `ε`. -/
noncomputable def basisMinkowskiConst (K : Type*) [Field K] [NumberField K]
    (ρ : InfinitePlace K → ℝ) (ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
    ∏ w : InfinitePlace K, ρ w) /
    (Real.pi ^ nrComplexPlaces K * ε ^ (Module.finrank ℚ K - 1))

theorem basisMinkowskiConst_def (K : Type*) [Field K] [NumberField K]
    (ρ : InfinitePlace K → ℝ) (ε : ℝ) :
    basisMinkowskiConst K ρ ε =
      ((2 : ℝ) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
        ∏ w : InfinitePlace K, ρ w) /
        (Real.pi ^ nrComplexPlaces K * ε ^ (Module.finrank ℚ K - 1)) := by
  rfl

/-- For positive placewise bounds `ρ` and `ε > 0`, `basisMinkowskiConst K ρ ε` is strictly
positive. -/
theorem basisMinkowskiConst_pos {K : Type*} [Field K] [NumberField K]
    {ρ : InfinitePlace K → ℝ} (hρ : ∀ w, 0 < ρ w) {ε : ℝ} (hε : 0 < ε) :
    0 < basisMinkowskiConst K ρ ε := by
  rw [basisMinkowskiConst_def]
  have hdiscr : |(NumberField.discr K : ℝ)| > 0 :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero (K := K)))
  have hsqrt : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := Real.sqrt_pos.mpr hdiscr
  have hprod : 0 < ∏ w : InfinitePlace K, ρ w := Finset.prod_pos fun w _ ↦ hρ w
  have hpi : 0 < Real.pi ^ nrComplexPlaces K := pow_pos Real.pi_pos _
  have hεp : 0 < ε ^ (Module.finrank ℚ K - 1) := pow_pos hε _
  positivity

/-- The limiting constant `B_K = 2 ^ t * √|Δ_K| * (∏ w, ρ w) / π ^ t` obtained from
`basisMinkowskiConst K ρ ε` at `ε = 1`. -/
noncomputable def remarkBound (K : Type*) [Field K] [NumberField K]
    (ρ : InfinitePlace K → ℝ) : ℝ :=
  ((2 : ℝ) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
    ∏ w : InfinitePlace K, ρ w) / Real.pi ^ nrComplexPlaces K

theorem remarkBound_def (K : Type*) [Field K] [NumberField K] (ρ : InfinitePlace K → ℝ) :
    remarkBound K ρ =
      ((2 : ℝ) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
        ∏ w : InfinitePlace K, ρ w) / Real.pi ^ nrComplexPlaces K := by
  rfl

/-- For positive placewise bounds `ρ`, `remarkBound K ρ` is strictly positive. -/
theorem remarkBound_pos {K : Type*} [Field K] [NumberField K]
    {ρ : InfinitePlace K → ℝ} (hρ : ∀ w, 0 < ρ w) :
    0 < remarkBound K ρ := by
  rw [remarkBound_def]
  have hdiscr : |(NumberField.discr K : ℝ)| > 0 :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero (K := K)))
  have hsqrt : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := Real.sqrt_pos.mpr hdiscr
  have hprod : 0 < ∏ w : InfinitePlace K, ρ w := Finset.prod_pos fun w _ ↦ hρ w
  have hpi : 0 < Real.pi ^ nrComplexPlaces K := pow_pos Real.pi_pos _
  positivity

@[simp]
theorem basisMinkowskiConst_one_eq_remarkBound (K : Type*) [Field K] [NumberField K]
    (ρ : InfinitePlace K → ℝ) :
    basisMinkowskiConst K ρ 1 = remarkBound K ρ := by
  simp [basisMinkowskiConst_def, remarkBound_def]

/-- Factorization `basisMinkowskiConst K ρ ε = remarkBound K ρ / ε ^ (d - 1)`. -/
theorem basisMinkowskiConst_eq_remarkBound_div (K : Type*) [Field K] [NumberField K]
    (ρ : InfinitePlace K → ℝ) (ε : ℝ) :
    basisMinkowskiConst K ρ ε = remarkBound K ρ / ε ^ (Module.finrank ℚ K - 1) := by
  rw [basisMinkowskiConst_def, remarkBound_def, div_div]

end MinkowskiConstants

section MinkowskiBody

/-- Local finiteness instance on the real infinite places of `K` for product-measure statements on
`mixedSpace K`. -/
noncomputable local instance instFintypeSubtypeIsReal {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsReal w} :=
  @Subtype.fintype _ _ (fun w ↦ Classical.propDecidable (IsReal w)) inferInstance

/-- Local finiteness instance on the complex infinite places of `K` for product-measure statements
on `mixedSpace K`. -/
noncomputable local instance instFintypeSubtypeIsComplex {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsComplex w} :=
  @Subtype.fintype _ _ (fun w ↦ Classical.propDecidable (IsComplex w)) inferInstance

/-- The Euclidean covolume of `mixedEmbedding.integerLattice K` on its fundamental parallelepiped
`ZSpan.fundamentalDomain (latticeBasis K)` equals `√|Δ_K| / 2 ^ t`. -/
theorem covolume_integerLattice_eq (K : Type*) [Field K] [NumberField K] :
    (MeasureTheory.volume
      (ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K))).toReal =
      Real.sqrt |(NumberField.discr K : ℝ)| /
        (2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
  rw [NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs, inv_pow, div_eq_mul_inv, mul_comm]

/-- Placewise radius of `minkowskiCompactBody` at an infinite place `w`: equal to
`basisMinkowskiConst K ρ ε / ρ (realPlace σ₁)` at `w = realPlace σ₁` and `ε / ρ w` otherwise. -/
noncomputable def minkowskiRealRadius {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) (w : InfinitePlace K) : ℝ := by
  classical
  exact if w = realPlace σ₁ then basisMinkowskiConst K ρ ε / ρ (realPlace σ₁) else ε / ρ w

@[simp]
theorem minkowskiRealRadius_realPlace {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) :
    minkowskiRealRadius σ₁ ρ ε (realPlace σ₁) =
      basisMinkowskiConst K ρ ε / ρ (realPlace σ₁) := by
  classical
  simp [minkowskiRealRadius]

/-- At every infinite place `w ≠ realPlace σ₁`, `minkowskiRealRadius` equals `ε / ρ w`. -/
theorem minkowskiRealRadius_of_ne {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) {w : InfinitePlace K}
    (hw : w ≠ realPlace σ₁) :
    minkowskiRealRadius σ₁ ρ ε w = ε / ρ w := by
  classical
  simp [minkowskiRealRadius, hw]

/-- The compact, convex, origin-symmetric box in `mixedSpace K` with radius `c / ρ w₁` at
`w₁ = realPlace σ₁`, `ε / ρ w` at real places `w ≠ w₁`, and `ε / √(ρ w)` at complex places `w`,
where `c = basisMinkowskiConst K ρ ε`. -/
noncomputable def minkowskiCompactBody {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) : Set (mixedSpace K) :=
  (Set.univ.pi fun w : {w : InfinitePlace K // IsReal w} ↦
    Metric.closedBall (0 : ℝ) (minkowskiRealRadius σ₁ ρ ε w.val)) ×ˢ
  (Set.univ.pi fun w : {w : InfinitePlace K // IsComplex w} ↦
    Metric.closedBall (0 : ℂ) (ε / Real.sqrt (ρ w.val)))

theorem minkowskiCompactBody_def {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) :
    minkowskiCompactBody σ₁ ρ ε =
      (Set.univ.pi fun w : {w : InfinitePlace K // IsReal w} ↦
        Metric.closedBall (0 : ℝ) (minkowskiRealRadius σ₁ ρ ε w.val)) ×ˢ
      (Set.univ.pi fun w : {w : InfinitePlace K // IsComplex w} ↦
        Metric.closedBall (0 : ℂ) (ε / Real.sqrt (ρ w.val))) := by
  rfl

@[simp, grind =]
theorem mem_minkowskiCompactBody_iff {K : Type*} [Field K] [NumberField K]
    {σ₁ : K →+* ℝ} {ρ : InfinitePlace K → ℝ} {ε : ℝ} {x : mixedSpace K} :
    x ∈ minkowskiCompactBody σ₁ ρ ε ↔
      (∀ w : {w : InfinitePlace K // IsReal w},
        |x.1 w| ≤ minkowskiRealRadius σ₁ ρ ε w.val) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖x.2 w‖ ≤ ε / Real.sqrt (ρ w.val)) := by
  rw [minkowskiCompactBody_def]
  simp only [Set.mem_prod, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs]

private lemma minkowskiCompactBody_neg_mem {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ)
    {x : mixedSpace K} (hx : x ∈ minkowskiCompactBody σ₁ ρ ε) :
    -x ∈ minkowskiCompactBody σ₁ ρ ε := by
  rw [minkowskiCompactBody_def] at hx ⊢
  simp only [Set.mem_prod, Set.mem_univ_pi, Prod.fst_neg, Pi.neg_apply, Prod.snd_neg,
    Metric.mem_closedBall, dist_zero_right, norm_neg] at hx ⊢
  exact hx

/-- `minkowskiCompactBody σ₁ ρ ε` is convex over `ℝ`. -/
theorem minkowskiCompactBody_convex {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) :
    Convex ℝ (minkowskiCompactBody σ₁ ρ ε) := by
  rw [minkowskiCompactBody_def]
  exact Convex.prod
    (convex_pi fun _ _ ↦ convex_closedBall _ _)
    (convex_pi fun _ _ ↦ convex_closedBall _ _)

/-- `minkowskiCompactBody σ₁ ρ ε` is compact in `mixedSpace K`. -/
theorem minkowskiCompactBody_isCompact {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (ρ : InfinitePlace K → ℝ) (ε : ℝ) :
    IsCompact (minkowskiCompactBody σ₁ ρ ε) := by
  rw [minkowskiCompactBody_def]
  exact IsCompact.prod
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)

/-- The Lebesgue volume of `minkowskiCompactBody σ₁ ρ ε` equals
`volume (ZSpan.fundamentalDomain (latticeBasis K)) * 2 ^ finrank ℝ (mixedSpace K)`. -/
theorem volume_minkowskiCompactBody_eq {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) {ρ : InfinitePlace K → ℝ} (hρ : ∀ w, 0 < ρ w) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.volume (minkowskiCompactBody σ₁ ρ ε) =
      MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) *
        2 ^ Module.finrank ℝ (mixedSpace K) := by
  classical
  let c : ℝ := basisMinkowskiConst K ρ ε
  have hc : 0 < c := basisMinkowskiConst_pos hρ hε
  let rR : {w : InfinitePlace K // IsReal w} → ℝ := fun w ↦ minkowskiRealRadius σ₁ ρ ε w.val
  let rC : {w : InfinitePlace K // IsComplex w} → ℝ := fun w ↦ ε / Real.sqrt (ρ w.val)
  have hrR_nonneg : ∀ w, 0 ≤ rR w := by
    intro w
    dsimp only [rR]
    by_cases hw : w.val = realPlace σ₁
    · rw [hw, minkowskiRealRadius_realPlace]
      exact div_nonneg hc.le (hρ _).le
    · rw [minkowskiRealRadius_of_ne σ₁ ρ ε hw]
      exact div_nonneg hε.le (hρ _).le
  have hrC_nonneg : ∀ w, 0 ≤ rC w := fun w ↦
    div_nonneg hε.le (Real.sqrt_nonneg _)
  have hlhs : MeasureTheory.volume (minkowskiCompactBody σ₁ ρ ε) =
      ENNReal.ofReal ((∏ w : {w : InfinitePlace K // IsReal w}, (2 * rR w)) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (rC w ^ 2 * Real.pi)) := by
    rw [minkowskiCompactBody_def, Measure.volume_eq_prod, Measure.prod_prod, volume_pi,
      Measure.pi_pi, volume_pi, Measure.pi_pi]
    simp_rw [Real.volume_closedBall, Complex.volume_closedBall]
    have h1 : (∏ w : {w : InfinitePlace K // IsReal w}, ENNReal.ofReal (2 * rR w)) =
        ENNReal.ofReal (∏ w : {w : InfinitePlace K // IsReal w}, (2 * rR w)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun w _ ↦ mul_nonneg zero_le_two (hrR_nonneg w)]
    have h2 : (∏ w : {w : InfinitePlace K // IsComplex w},
          ENNReal.ofReal (rC w) ^ 2 * ↑NNReal.pi) =
        ENNReal.ofReal (∏ w : {w : InfinitePlace K // IsComplex w}, (rC w ^ 2 * Real.pi)) := by
      rw [ENNReal.ofReal_prod_of_nonneg
        fun w _ ↦ mul_nonneg (sq_nonneg _) Real.pi_pos.le]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (hrC_nonneg w),
        ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    change (∏ w : {w : InfinitePlace K // IsReal w}, ENNReal.ofReal (2 * rR w)) *
        (∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (rC w) ^ 2 * ↑NNReal.pi) = _
    rw [h1, h2, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦
      mul_nonneg zero_le_two (hrR_nonneg w))]
  have hrhs : MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) *
        2 ^ Module.finrank ℝ (mixedSpace K) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
        (2 : ℝ) ^ Module.finrank ℚ K) := by
    rw [NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis,
      NumberField.mixedEmbedding.finrank]
    have ha : ((2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K : ℝ≥0∞) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ nrComplexPlaces K) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    have hb : (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
        ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
    have hc2 : ((2 : ℝ≥0∞) ^ Module.finrank ℚ K) =
        ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℚ K) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [ha, hb, hc2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hlhs, hrhs]
  congr 1
  let w₁ : {w : InfinitePlace K // IsReal w} := ⟨realPlace σ₁, realPlace_isReal σ₁⟩
  have hrR_prod : (∏ w : {w : InfinitePlace K // IsReal w}, (2 * rR w)) =
      (2 : ℝ) ^ nrRealPlaces K * (c * ε ^ (nrRealPlaces K - 1)) /
        ∏ w : {w : InfinitePlace K // IsReal w}, ρ w.val := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← nrRealPlaces]
    have hsplit : (∏ w : {w : InfinitePlace K // IsReal w}, rR w) =
        rR w₁ * ∏ w ∈ Finset.univ.erase w₁, rR w :=
      (Finset.mul_prod_erase Finset.univ rR (Finset.mem_univ w₁)).symm
    have hw₁ : rR w₁ = c / ρ w₁.val := by
      dsimp only [rR, w₁]
      exact minkowskiRealRadius_realPlace σ₁ ρ ε
    have herase : (∏ w ∈ Finset.univ.erase w₁, rR w) =
        ε ^ (nrRealPlaces K - 1) / ∏ w ∈ Finset.univ.erase w₁, ρ w.val := by
      have hcongr : (∏ w ∈ Finset.univ.erase w₁, rR w) =
          ∏ w ∈ Finset.univ.erase w₁, (ε / ρ w.val) := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hne : w.val ≠ realPlace σ₁ := by
          intro heq
          exact (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
        exact minkowskiRealRadius_of_ne σ₁ ρ ε hne
      rw [hcongr, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ w₁), Finset.card_univ, ← nrRealPlaces]
    have hρ_split : ρ w₁.val * (∏ w ∈ Finset.univ.erase w₁, ρ w.val) =
        ∏ w : {w : InfinitePlace K // IsReal w}, ρ w.val :=
      Finset.mul_prod_erase Finset.univ (fun w : {w : InfinitePlace K // IsReal w} ↦ ρ w.val)
        (Finset.mem_univ w₁)
    rw [hsplit, hw₁, herase, div_mul_div_comm, hρ_split]
    ring
  have hrC_prod : (∏ w : {w : InfinitePlace K // IsComplex w}, (rC w ^ 2 * Real.pi)) =
      ε ^ (2 * nrComplexPlaces K) * Real.pi ^ nrComplexPlaces K /
        ∏ w : {w : InfinitePlace K // IsComplex w}, ρ w.val := by
    have hsq : ∀ w : {w : InfinitePlace K // IsComplex w},
        rC w ^ 2 * Real.pi = (ε ^ 2 / ρ w.val) * Real.pi := by
      intro w
      dsimp only [rC]
      rw [div_pow, Real.sq_sqrt (hρ w.val).le]
    simp_rw [hsq]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, ← nrComplexPlaces, ← pow_mul, div_mul_eq_mul_div]
  rw [hrR_prod, hrC_prod, div_mul_div_comm]
  have hρ_all : (∏ w : {w : InfinitePlace K // IsReal w}, ρ w.val) *
      (∏ w : {w : InfinitePlace K // IsComplex w}, ρ w.val) =
      ∏ w : InfinitePlace K, ρ w :=
    (NumberField.InfinitePlace.prod_eq_prod_mul_prod ρ).symm
  rw [hρ_all]
  have hs_ge : 1 ≤ nrRealPlaces K := one_le_nrRealPlaces σ₁
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hexp_ε : nrRealPlaces K - 1 + 2 * nrComplexPlaces K = Module.finrank ℚ K - 1 := by
    omega
  have hρ_ne : (∏ w : InfinitePlace K, ρ w) ≠ 0 :=
    (Finset.prod_pos fun w _ ↦ hρ w).ne'
  have hpi_ne : Real.pi ^ nrComplexPlaces K ≠ 0 := (pow_pos Real.pi_pos _).ne'
  have hε_ne : ε ^ (Module.finrank ℚ K - 1) ≠ 0 := (pow_pos hε _).ne'
  have hε_combine : ε ^ (nrRealPlaces K - 1) * ε ^ (2 * nrComplexPlaces K) =
      ε ^ (Module.finrank ℚ K - 1) := by
    rw [← pow_add, hexp_ε]
  have hpow2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
      (2 : ℝ) ^ Module.finrank ℚ K =
      (2 : ℝ) ^ nrRealPlaces K * (2 : ℝ) ^ nrComplexPlaces K *
        Real.sqrt |(NumberField.discr K : ℝ)| := by
    have hd_split : Module.finrank ℚ K =
        nrRealPlaces K + nrComplexPlaces K + nrComplexPlaces K := by omega
    rw [hd_split, pow_add, pow_add]
    have hcancel : (2 : ℝ)⁻¹ ^ nrComplexPlaces K * (2 : ℝ) ^ nrComplexPlaces K = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (by positivity)]
    linear_combination
      (2 : ℝ) ^ nrRealPlaces K * (2 : ℝ) ^ nrComplexPlaces K *
        Real.sqrt |(NumberField.discr K : ℝ)| * hcancel
  rw [hpow2]
  dsimp only [c]
  rw [basisMinkowskiConst_def]
  calc ((2 : ℝ) ^ nrRealPlaces K *
        ((((2 : ℝ) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| *
          ∏ w : InfinitePlace K, ρ w) /
          (Real.pi ^ nrComplexPlaces K * ε ^ (Module.finrank ℚ K - 1))) *
          ε ^ (nrRealPlaces K - 1)) *
        (ε ^ (2 * nrComplexPlaces K) * Real.pi ^ nrComplexPlaces K)) /
        ∏ w : InfinitePlace K, ρ w
      = ((2 : ℝ) ^ nrRealPlaces K * (2 : ℝ) ^ nrComplexPlaces K *
          Real.sqrt |(NumberField.discr K : ℝ)| *
          (∏ w : InfinitePlace K, ρ w) *
          (Real.pi ^ nrComplexPlaces K *
            (ε ^ (nrRealPlaces K - 1) * ε ^ (2 * nrComplexPlaces K)))) /
          ((Real.pi ^ nrComplexPlaces K * ε ^ (Module.finrank ℚ K - 1)) *
            ∏ w : InfinitePlace K, ρ w) := by ring
    _ = ((2 : ℝ) ^ nrRealPlaces K * (2 : ℝ) ^ nrComplexPlaces K *
          Real.sqrt |(NumberField.discr K : ℝ)| *
          ((Real.pi ^ nrComplexPlaces K * ε ^ (Module.finrank ℚ K - 1)) *
            ∏ w : InfinitePlace K, ρ w)) /
          ((Real.pi ^ nrComplexPlaces K * ε ^ (Module.finrank ℚ K - 1)) *
            ∏ w : InfinitePlace K, ρ w) := by
          rw [hε_combine]
          ring
    _ = (2 : ℝ) ^ nrRealPlaces K * (2 : ℝ) ^ nrComplexPlaces K *
          Real.sqrt |(NumberField.discr K : ℝ)| :=
          mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hpi_ne hε_ne) hρ_ne)

/-- Minkowski's convex body theorem applied to `minkowskiCompactBody σ₁ ρ ε` yields a nonzero
algebraic integer `α : 𝓞 K` satisfying `|σ₁ α| ≤ c / ρ (realPlace σ₁)`, `|σ_w α| ≤ ε / ρ w` at
real places `w ≠ realPlace σ₁`, and `‖σ_w α‖ ≤ ε / √(ρ w)` at complex places `w`. -/
theorem exists_ne_zero_mem_minkowskiCompactBody {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) {ρ : InfinitePlace K → ℝ} (hρ : ∀ w, 0 < ρ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : 𝓞 K, α ≠ 0 ∧
      |σ₁ (α : K)| ≤ basisMinkowskiConst K ρ ε / ρ (realPlace σ₁) ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |embedding_of_isReal w.prop.1 (α : K)| ≤ ε / ρ w.val) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖w.val.embedding (α : K)‖ ≤ ε / Real.sqrt (ρ w.val)) := by
  classical
  have hfund := ZSpan.isAddFundamentalDomain' (latticeBasis K) volume
  have hcnt : Countable (Submodule.span ℤ (Set.range (latticeBasis K))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (latticeBasis K)))
    infer_instance
  have hvol_le :
      MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) *
        2 ^ Module.finrank ℝ (mixedSpace K) ≤
      MeasureTheory.volume (minkowskiCompactBody σ₁ ρ ε) :=
    (volume_minkowskiCompactBody_eq σ₁ hρ hε).symm.le
  obtain ⟨⟨x, hx⟩, hnz, hmem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund
      (fun _ hy ↦ minkowskiCompactBody_neg_mem σ₁ ρ ε hy)
      (minkowskiCompactBody_convex σ₁ ρ ε)
      (minkowskiCompactBody_isCompact σ₁ ρ ε) hvol_le
  have hx_mem : x ∈ minkowskiCompactBody σ₁ ρ ε := hmem
  have hx_ne : x ≠ 0 := fun h0 ↦ hnz (Subtype.ext h0)
  rw [Submodule.mem_toAddSubgroup, mem_span_latticeBasis K] at hx
  obtain ⟨α, hα_eq⟩ := hx
  have hα_x : mixedEmbedding K (α : K) = x := hα_eq
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hx_ne
    rw [← hα_x, h0]
    simp
  rw [← hα_x, minkowskiCompactBody_def] at hx_mem
  rcases hx_mem with ⟨hmemR, hmemC⟩
  refine ⟨α, hα_ne, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · have h1 := hmemR ⟨realPlace σ₁, realPlace_isReal σ₁⟩ trivial
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      mixedEmbedding_apply_isReal, embedding_of_isReal_realPlace,
      minkowskiRealRadius_realPlace] using h1
  · have h1 := hmemR ⟨w.val, w.prop.1⟩ trivial
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      mixedEmbedding_apply_isReal, minkowskiRealRadius_of_ne σ₁ ρ ε w.prop.2] using h1
  · have h1 := hmemC w trivial
    simpa only [Metric.mem_closedBall, dist_zero_right, mixedEmbedding_apply_isComplex] using h1

end MinkowskiBody

section SimultaneousApproximation

variable {K : Type*} [Field K] [NumberField K]

/-- Given a `ℤ`-basis `ω` of `𝓞 K` with parallelepiped bounds `IsParallelepipedBound ω ρ` and
`ε > 0`, for every target `(x_real, x_cplx)` at the non-identity places and every `x₁ : ℝ`, there
exists `θ : 𝓞 K` within `basisMinkowskiConst K ρ ε` of `x₁` at `σ₁` and within `ε` at every
`w ≠ realPlace σ₁`. -/
theorem exists_ringOfIntegers_approx_of_parallelepipedBound {ι : Type*} [Fintype ι]
    (σ₁ : K →+* ℝ) {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ}
    (hρ : IsParallelepipedBound ω ρ) {ε : ℝ} (hε : 0 < ε)
    (x_real : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ)
    (x_cplx : {w : InfinitePlace K // IsComplex w} → ℂ)
    (x₁ : ℝ) :
    ∃ θ : 𝓞 K,
      |σ₁ (θ : K) - x₁| ≤ basisMinkowskiConst K ρ ε ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |embedding_of_isReal w.prop.1 (θ : K) - x_real w| ≤ ε) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖w.val.embedding (θ : K) - x_cplx w‖ ≤ ε) := by
  classical
  obtain ⟨α, hα_ne, hα₁, hα_real, hα_cplx⟩ :=
    exists_ne_zero_mem_minkowskiCompactBody σ₁ hρ.1 hε
  have hαK_ne : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα_ne
  let w₁ : InfinitePlace K := realPlace σ₁
  let v : mixedSpace K :=
    (fun w : {w : InfinitePlace K // IsReal w} ↦
      if h : w.val = w₁ then
        x₁ / σ₁ (α : K)
      else
        x_real ⟨w.val, w.prop, h⟩ / embedding_of_isReal w.prop (α : K),
     fun w : {w : InfinitePlace K // IsComplex w} ↦
      x_cplx w / w.val.embedding (α : K))
  obtain ⟨β, b, hv_eq, hb_real, hb_cplx⟩ :=
    mixedSpace_mem_lattice_add_parallelepipedBox hρ v
  let θ : 𝓞 K := α * β
  refine ⟨θ, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hσ₁_ne : σ₁ (α : K) ≠ 0 := (map_ne_zero_iff σ₁ σ₁.injective).mpr hαK_ne
    have hcoord := congrFun (congrArg Prod.fst hv_eq) ⟨w₁, realPlace_isReal σ₁⟩
    simp only [v, ↓reduceDIte, Prod.fst_add, Pi.add_apply, mixedEmbedding_apply_isReal,
      embedding_of_isReal_realPlace] at hcoord
    have hmul : x₁ = σ₁ (α : K) * (σ₁ (β : K) + b.1 ⟨w₁, realPlace_isReal σ₁⟩) := by
      rw [← hcoord, mul_div_cancel₀ _ hσ₁_ne]
    have hdiff : σ₁ (θ : K) - x₁ = -(σ₁ (α : K) * b.1 ⟨w₁, realPlace_isReal σ₁⟩) := by
      have hθ : σ₁ (θ : K) = σ₁ (α : K) * σ₁ (β : K) := by simp [θ]
      linarith
    rw [hdiff, abs_neg, abs_mul]
    calc |σ₁ (α : K)| * |b.1 ⟨w₁, realPlace_isReal σ₁⟩|
        ≤ (basisMinkowskiConst K ρ ε / ρ w₁) * ρ w₁ :=
          mul_le_mul hα₁ (hb_real ⟨w₁, realPlace_isReal σ₁⟩) (abs_nonneg _) (by
            have hc := basisMinkowskiConst_pos hρ.1 hε
            have hρ₁ := hρ.1 w₁
            positivity)
      _ = basisMinkowskiConst K ρ ε := div_mul_cancel₀ _ (hρ.1 w₁).ne'
  · have hemb_ne : embedding_of_isReal w.prop.1 (α : K) ≠ 0 :=
      (map_ne_zero_iff _ (embedding_of_isReal w.prop.1).injective).mpr hαK_ne
    have hcoord := congrFun (congrArg Prod.fst hv_eq) ⟨w.val, w.prop.1⟩
    simp only [v, Prod.fst_add, Pi.add_apply, mixedEmbedding_apply_isReal] at hcoord
    split_ifs at hcoord with hw_eq
    · exact False.elim (w.prop.2 hw_eq)
    · have hmul : x_real w = embedding_of_isReal w.prop.1 (α : K) *
          (embedding_of_isReal w.prop.1 (β : K) + b.1 ⟨w.val, w.prop.1⟩) := by
        rw [← hcoord, mul_div_cancel₀ _ hemb_ne]
      have hdiff : embedding_of_isReal w.prop.1 (θ : K) - x_real w =
          -(embedding_of_isReal w.prop.1 (α : K) * b.1 ⟨w.val, w.prop.1⟩) := by
        have hθ : embedding_of_isReal w.prop.1 (θ : K) =
            embedding_of_isReal w.prop.1 (α : K) * embedding_of_isReal w.prop.1 (β : K) := by
          simp [θ]
        linarith
      rw [hdiff, abs_neg, abs_mul]
      calc |embedding_of_isReal w.prop.1 (α : K)| * |b.1 ⟨w.val, w.prop.1⟩|
          ≤ (ε / ρ w.val) * ρ w.val :=
            mul_le_mul (hα_real w) (hb_real ⟨w.val, w.prop.1⟩) (abs_nonneg _) (by
              have hρw := hρ.1 w.val
              positivity)
        _ = ε := div_mul_cancel₀ ε (hρ.1 w.val).ne'
  · have hemb_ne : w.val.embedding (α : K) ≠ 0 :=
      (map_ne_zero_iff _ w.val.embedding.injective).mpr hαK_ne
    have hcoord := congrFun (congrArg Prod.snd hv_eq) w
    simp only [v, Prod.snd_add, Pi.add_apply, mixedEmbedding_apply_isComplex] at hcoord
    have hmul : x_cplx w =
        w.val.embedding (α : K) * (w.val.embedding (β : K) + b.2 w) := by
      rw [← hcoord, mul_div_cancel₀ _ hemb_ne]
    have hθ : w.val.embedding (θ : K) =
        w.val.embedding (α : K) * w.val.embedding (β : K) := by
      simp [θ]
    have hdiff : w.val.embedding (θ : K) - x_cplx w = -(w.val.embedding (α : K) * b.2 w) := by
      rw [hθ, hmul]
      ring
    rw [hdiff, norm_neg, norm_mul]
    have hsqrt_pos : 0 < Real.sqrt (ρ w.val) := Real.sqrt_pos.mpr (hρ.1 w.val)
    calc ‖w.val.embedding (α : K)‖ * ‖b.2 w‖
        ≤ (ε / Real.sqrt (ρ w.val)) * Real.sqrt (ρ w.val) :=
          mul_le_mul (hα_cplx w) (hb_cplx w) (norm_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ ε hsqrt_pos.ne'

/-- A real number field of degree `2 ≤ Module.finrank ℚ K` has at least one infinite place
distinct from `realPlace σ₁`. -/
theorem nonempty_ne_realPlace (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) :
    Nonempty {w : InfinitePlace K // w ≠ realPlace σ₁} := by
  classical
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hsum := NumberField.InfinitePlace.sum_mult_eq (K := K)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (realPlace σ₁)),
    (realPlace_isReal σ₁).mult_eq_one] at hsum
  have hzero : ∑ w ∈ Finset.univ.erase (realPlace σ₁), mult w = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    exact False.elim (hempty.false ⟨w, (Finset.mem_erase.mp hw).1⟩)
  omega

/-- Basis-explicit simultaneous Minkowski approximation inside the open unit disc: when
`2 ≤ Module.finrank ℚ K`, `IsParallelepipedBound ω ρ`, `ε > 0`, and the closed `ε`-balls around
`(x_real, x_cplx)` lie inside the open unit disc, every interval
`[x₁ - basisMinkowskiConst K ρ ε, x₁ + basisMinkowskiConst K ρ ε]` contains an algebraic integer
`θ : 𝓞 K` within `ε` of `(x_real, x_cplx)` whose non-identity places satisfy `w' θ < 1`. -/
theorem theorem_one_of_parallelepipedBound {ι : Type*} [Fintype ι]
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ)
    {ε : ℝ} (hε : 0 < ε)
    (x_real : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ)
    (x_cplx : {w : InfinitePlace K // IsComplex w} → ℂ)
    (hε_real : ∀ w, Set.Icc (x_real w - ε) (x_real w + ε) ⊆ Set.Ioo (-1) 1)
    (hε_cplx : ∀ w, Metric.closedBall (x_cplx w) ε ⊆ Metric.ball 0 1)
    (x₁ : ℝ) :
    Nonempty {w : InfinitePlace K // w ≠ realPlace σ₁} ∧
      ∃ θ : 𝓞 K,
        σ₁ (θ : K) ∈
          Set.Icc (x₁ - basisMinkowskiConst K ρ ε) (x₁ + basisMinkowskiConst K ρ ε) ∧
        (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
          |x_real w - embedding_of_isReal w.prop.1 (θ : K)| ≤ ε) ∧
        (∀ w : {w : InfinitePlace K // IsComplex w},
          ‖x_cplx w - w.val.embedding (θ : K)‖ ≤ ε) ∧
        (∀ w' : InfinitePlace K, w' ≠ realPlace σ₁ → w' (θ : K) < 1) := by
  refine ⟨nonempty_ne_realPlace σ₁ hd, ?_⟩
  obtain ⟨θ, h1, hreal, hcplx⟩ :=
    exists_ringOfIntegers_approx_of_parallelepipedBound σ₁ hρ hε x_real x_cplx x₁
  refine ⟨θ, ?_, fun w ↦ ?_, fun w ↦ ?_, fun w' hw' ↦ ?_⟩
  · rw [Set.mem_Icc]
    have hab := abs_le.mp h1
    exact ⟨by linarith, by linarith⟩
  · rw [abs_sub_comm]
    exact hreal w
  · rw [norm_sub_rev]
    exact hcplx w
  · obtain hw'_real | hw'_cplx := isReal_or_isComplex w'
    · let u : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} := ⟨w', hw'_real, hw'⟩
      have hmem :
          embedding_of_isReal hw'_real (θ : K) ∈ Set.Icc (x_real u - ε) (x_real u + ε) := by
        have hab := abs_le.mp (hreal u)
        exact ⟨by linarith, by linarith⟩
      have hioo := hε_real u hmem
      rw [← norm_embedding_eq, ← embedding_of_isReal_apply hw'_real, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨hioo.1, hioo.2⟩
    · let u : {w : InfinitePlace K // IsComplex w} := ⟨w', hw'_cplx⟩
      have hmem : w'.embedding (θ : K) ∈ Metric.closedBall (x_cplx u) ε := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hcplx u
      have hball := hε_cplx u hmem
      rwa [Metric.mem_ball, dist_zero_right, norm_embedding_eq] at hball

/-- Uniform inhomogeneous Minkowski approximation in `mixedSpace K`: for every `ε > 0`, there
exists `c > 0` depending only on `K` and `ε` such that for any `(x_real, x_cplx)` at the
non-identity places and any `x₁ : ℝ`, there exists `θ : 𝓞 K` satisfying `|σ₁ θ - x₁| ≤ c` and
`|σ_w θ - x_w| ≤ ε` for all `w ≠ realPlace σ₁`. -/
theorem exists_ringOfIntegers_approx (σ₁ : K →+* ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (x_real : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ)
        (x_cplx : {w : InfinitePlace K // IsComplex w} → ℂ)
        (x₁ : ℝ),
        ∃ θ : 𝓞 K,
          |σ₁ (θ : K) - x₁| ≤ c ∧
          (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
            |embedding_of_isReal w.prop.1 (θ : K) - x_real w| ≤ ε) ∧
          (∀ w : {w : InfinitePlace K // IsComplex w},
            ‖w.val.embedding (θ : K) - x_cplx w‖ ≤ ε) := by
  obtain ⟨ρ, hρ⟩ := exists_parallelepipedBound K
  exact ⟨basisMinkowskiConst K ρ ε, basisMinkowskiConst_pos hρ.1 hε,
    fun x_real x_cplx x₁ ↦
      exists_ringOfIntegers_approx_of_parallelepipedBound σ₁ hρ hε x_real x_cplx x₁⟩

/-- Uniform simultaneous Minkowski approximation inside the open unit disc for a real number field
`K` of degree `2 ≤ Module.finrank ℚ K`: for every `ε > 0`, there exists `c > 0` (depending only on
`K` and `ε`, independent of `(x_real, x_cplx)` and `x₁`) and a non-identity infinite place
`w ≠ realPlace σ₁` such that whenever the closed `ε`-neighborhoods of `(x_real, x_cplx)` lie in
the open unit disc, every interval `[x₁ - c, x₁ + c]` contains an algebraic integer `θ : 𝓞 K`
within `ε` of `(x_real, x_cplx)` satisfying `w' θ < 1` for all `w' ≠ realPlace σ₁`. -/
theorem theorem_one (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      Nonempty {w : InfinitePlace K // w ≠ realPlace σ₁} ∧
      ∀ (x_real : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ)
        (x_cplx : {w : InfinitePlace K // IsComplex w} → ℂ),
        (∀ w, Set.Icc (x_real w - ε) (x_real w + ε) ⊆ Set.Ioo (-1) 1) →
        (∀ w, Metric.closedBall (x_cplx w) ε ⊆ Metric.ball 0 1) →
        ∀ x₁ : ℝ, ∃ θ : 𝓞 K,
          σ₁ (θ : K) ∈ Set.Icc (x₁ - c) (x₁ + c) ∧
          (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
            |x_real w - embedding_of_isReal w.prop.1 (θ : K)| ≤ ε) ∧
          (∀ w : {w : InfinitePlace K // IsComplex w},
            ‖x_cplx w - w.val.embedding (θ : K)‖ ≤ ε) ∧
          (∀ w' : InfinitePlace K, w' ≠ realPlace σ₁ → w' (θ : K) < 1) := by
  obtain ⟨ρ, hρ⟩ := exists_parallelepipedBound K
  exact ⟨basisMinkowskiConst K ρ ε, basisMinkowskiConst_pos hρ.1 hε,
    nonempty_ne_realPlace σ₁ hd, fun x_real x_cplx hε_real hε_cplx x₁ ↦
      (theorem_one_of_parallelepipedBound σ₁ hd hρ hε x_real x_cplx hε_real hε_cplx x₁).2⟩

end SimultaneousApproximation

end Papers.arxiv_2503_21028
