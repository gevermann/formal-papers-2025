module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi
   Zhao, "Efficient Preparation of Quantum States via Randomized Truncation", arXiv:2510.12247,
   https://arxiv.org/abs/2510.12247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Randomized Quantum State Preparation

This module defines the mathematical objects of Algorithm 1 (`alg:randomized_state_prep`) and the
Large- and Small-Amplitude Partition definition (`main.tex`,
L222–268 and L482–493; `arXiv:2510.12247`) on canonical `CslibFrontier` and `Mathlib` quantum
carriers (`EuclideanSpace ℂ ι`, `Cslib.Quantum.ket`, `Cslib.Quantum.pureState`,
`Cslib.Quantum.IsDensityMatrix`).

## Main definitions

* `outerProduct`: the rank-1 outer product `|u⟩⟨v|` on `EuclideanSpace ℂ ι`.
* `mixedDensityMatrix`: convex mixture `∑ m ∈ s, p m • |ψ_m⟩⟨ψ_m|` of pure states.
* `largeSet`, `smallSet`: threshold bipartition `A = {i : t ≤ ‖α i‖}`, `B = {i : ‖α i‖ < t}`.
* `stateOfAmps`, `largeComponent`, `truncatedPureState`: target state `|ψ⟩`, truncated component
  `|ψ_A⟩`, and normalized truncated pure state `|ψ̃_A⟩`.
* `tailL2Sq`, `tailL2`, `tailL1`, `sampleProb`: tail `ℓ²` and `ℓ¹` weights (`ε²`, `ε`, `S`) and
  sampling probabilities `p_m = ‖α_m‖ / S`.
* `unnormSampleState`, `normFactor`, `normSampleState`, `randomizedMixture`: ensemble states
  `|ψ_m⟩`, normalization factor `Γ`, normalized states `|ψ̃_m⟩`, and mixed output `ρ_approx`.
-/

public section

namespace Papers.arxiv_2510_12247

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder

variable {ι : Type*}

/-! ### Rank-1 outer products and mixed density matrices -/

/-- The rank-1 outer product `|u⟩⟨v|` as a matrix with entries `u_i * conj(v_j)`. -/
noncomputable def outerProduct (u v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

/-- Entrywise evaluation of `outerProduct u v`. -/
@[simp] theorem outerProduct_apply (u v : EuclideanSpace ℂ ι) (i j : ι) :
    outerProduct u v i j = u.ofLp i * star (v.ofLp j) := by
  rfl

/-- Diagonal outer product `|ψ⟩⟨ψ|` coincides with `Cslib.Quantum.pureState ψ`. -/
@[simp] theorem outerProduct_self (ψ : EuclideanSpace ℂ ι) :
    outerProduct ψ ψ = pureState ψ := by
  ext i j
  simp [outerProduct_apply, pureState_apply]

/-- Outer product with zero ket vanishes. -/
@[simp] theorem outerProduct_zero_left (v : EuclideanSpace ℂ ι) :
    outerProduct 0 v = 0 := by
  ext i j
  simp [outerProduct_apply]

/-- Outer product with zero bra vanishes. -/
@[simp] theorem outerProduct_zero_right (u : EuclideanSpace ℂ ι) :
    outerProduct u 0 = 0 := by
  ext i j
  simp [outerProduct_apply]

/-- Additivity of `outerProduct` in the left (ket) argument. -/
theorem outerProduct_add_left (u₁ u₂ v : EuclideanSpace ℂ ι) :
    outerProduct (u₁ + u₂) v = outerProduct u₁ v + outerProduct u₂ v := by
  ext i j
  simp [outerProduct_apply, add_mul]

/-- Additivity of `outerProduct` in the right (bra) argument. -/
theorem outerProduct_add_right (u v₁ v₂ : EuclideanSpace ℂ ι) :
    outerProduct u (v₁ + v₂) = outerProduct u v₁ + outerProduct u v₂ := by
  ext i j
  simp [outerProduct_apply, mul_add]

/-- Complex linearity of `outerProduct` in the left (ket) argument. -/
theorem outerProduct_smul_left (c : ℂ) (u v : EuclideanSpace ℂ ι) :
    outerProduct (c • u) v = c • outerProduct u v := by
  ext i j
  simp [outerProduct_apply, mul_assoc]

/-- Complex conjugate-linearity of `outerProduct` in the right (bra) argument. -/
theorem outerProduct_smul_right (c : ℂ) (u v : EuclideanSpace ℂ ι) :
    outerProduct u (c • v) = (star c) • outerProduct u v := by
  ext i j
  simp only [outerProduct_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul,
    Matrix.smul_apply]
  ring

/-- Real linearity of `outerProduct` in the left (ket) argument. -/
theorem outerProduct_real_smul_left (r : ℝ) (u v : EuclideanSpace ℂ ι) :
    outerProduct (r • u) v = r • outerProduct u v := by
  ext i j
  simp only [outerProduct_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul,
    Matrix.smul_apply]
  ring

/-- Real linearity of `outerProduct` in the right (bra) argument. -/
theorem outerProduct_real_smul_right (r : ℝ) (u v : EuclideanSpace ℂ ι) :
    outerProduct u (r • v) = r • outerProduct u v := by
  ext i j
  simp only [outerProduct_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul,
    star_mul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
  ring

/-- Finite-sum linearity of `outerProduct` in the left (ket) argument. -/
theorem outerProduct_sum_left {κ : Type*} (s : Finset κ) (u : κ → EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ ι) :
    outerProduct (∑ m ∈ s, u m) v = ∑ m ∈ s, outerProduct (u m) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, outerProduct_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `outerProduct` in the right (bra) argument. -/
theorem outerProduct_sum_right {κ : Type*} (s : Finset κ) (u : EuclideanSpace ℂ ι)
    (v : κ → EuclideanSpace ℂ ι) :
    outerProduct u (∑ m ∈ s, v m) = ∑ m ∈ s, outerProduct u (v m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, outerProduct_add_right, ih, Finset.sum_insert ha]

/-- Conjugate transpose of a rank-1 outer product: `(|u⟩⟨v|)ᴴ = |v⟩⟨u|`. -/
theorem outerProduct_conjTranspose (u v : EuclideanSpace ℂ ι) :
    (outerProduct u v)ᴴ = outerProduct v u := by
  ext i j
  simp [outerProduct_apply, mul_comm]

/-- Product of two rank-1 outer products: `|u⟩⟨v| |w⟩⟨z| = ⟨v|w⟩ |u⟩⟨z|`. -/
theorem outerProduct_mul_outerProduct [Fintype ι] (u v w z : EuclideanSpace ℂ ι) :
    outerProduct u v * outerProduct w z = inner ℂ v w • outerProduct u z := by
  ext i j
  simp only [Matrix.mul_apply, outerProduct_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `(|u⟩⟨v|)ᴴ * (|u⟩⟨v|) = ‖u‖² |v⟩⟨v|`. -/
theorem outerProduct_conjTranspose_mul_self [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (outerProduct u v)ᴴ * outerProduct u v = (‖u‖ ^ 2 : ℝ) • pureState v := by
  rw [outerProduct_conjTranspose, outerProduct_mul_outerProduct, outerProduct_self,
    inner_self_eq_norm_sq_to_K]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- Mixed density matrix `ρ_mix = ∑ m ∈ s, p m • |ψ_m⟩⟨ψ_m|`. -/
noncomputable def mixedDensityMatrix {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (ψm : κ → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  ∑ m ∈ s, p m • pureState (ψm m)

/-- Expansion of `mixedDensityMatrix` as a weighted sum of pure states. -/
theorem mixedDensityMatrix_eq_sum {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (ψm : κ → EuclideanSpace ℂ ι) :
    mixedDensityMatrix s p ψm = ∑ m ∈ s, p m • pureState (ψm m) := by
  rfl

/-- A convex mixture of unit pure states is a valid density matrix. -/
theorem isDensityMatrix_mixedDensityMatrix [Fintype ι] {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (ψm : κ → EuclideanSpace ℂ ι) (hp_nonneg : ∀ m ∈ s, 0 ≤ p m) (hp_sum : ∑ m ∈ s, p m = 1)
    (hψm : ∀ m ∈ s, ‖ψm m‖ = 1) :
    IsDensityMatrix (mixedDensityMatrix s p ψm) := by
  refine ⟨?_, ?_⟩
  · rw [mixedDensityMatrix_eq_sum]
    exact Matrix.posSemidef_sum s fun m hm ↦ (posSemidef_pureState (ψm m)).smul (hp_nonneg m hm)
  · rw [mixedDensityMatrix_eq_sum, Matrix.trace_sum]
    calc
      ∑ m ∈ s, (p m • pureState (ψm m)).trace
          = ∑ m ∈ s, (p m : ℂ) * (pureState (ψm m)).trace := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Matrix.trace_smul, Complex.real_smul]
      _ = ∑ m ∈ s, (p m : ℂ) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [trace_pureState, hψm m hm, one_pow, Complex.ofReal_one, mul_one]
      _ = ((∑ m ∈ s, p m : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = 1 := by rw [hp_sum, Complex.ofReal_one]

/-! ### Large- and Small-Amplitude Partition and Randomized State Ensemble -/

/-- Large-amplitude index set `A = {i : t ≤ ‖α i‖}` (Appendix B, Definition). -/
noncomputable def largeSet [Fintype ι] (α : ι → ℂ) (t : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ t ≤ ‖α i‖

/-- Small-amplitude index set `B = {j : ‖α j‖ < t}` (Appendix B, Definition). -/
noncomputable def smallSet [Fintype ι] (α : ι → ℂ) (t : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ ‖α j‖ < t

/-- Membership characterization for `largeSet`. -/
@[simp] theorem mem_largeSet [Fintype ι] (α : ι → ℂ) (t : ℝ) (i : ι) :
    i ∈ largeSet α t ↔ t ≤ ‖α i‖ := by
  classical
  simp [largeSet]

/-- Membership characterization for `smallSet`. -/
@[simp] theorem mem_smallSet [Fintype ι] (α : ι → ℂ) (t : ℝ) (j : ι) :
    j ∈ smallSet α t ↔ ‖α j‖ < t := by
  classical
  simp [smallSet]

/-- The large- and small-amplitude sets are disjoint. -/
theorem disjoint_largeSet_smallSet [Fintype ι] (α : ι → ℂ) (t : ℝ) :
    Disjoint (largeSet α t) (smallSet α t) := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  rw [mem_largeSet] at hiA
  rw [mem_smallSet] at hiB
  linarith

/-- The large- and small-amplitude sets partition the entire computational basis. -/
theorem largeSet_union_smallSet [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (t : ℝ) :
    largeSet α t ∪ smallSet α t = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_largeSet, mem_smallSet, Finset.mem_univ, iff_true]
  exact le_or_gt t ‖α i‖

/-- The quantum state `|ψ⟩ = ∑ i, α_i |i⟩` with amplitudes `α`. -/
noncomputable def stateOfAmps [Fintype ι] [DecidableEq ι] (α : ι → ℂ) : EuclideanSpace ℂ ι :=
  ∑ i, α i • ket i

/-- Coordinate evaluation of `stateOfAmps α`. -/
@[simp] theorem stateOfAmps_apply [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (i : ι) :
    (stateOfAmps α).ofLp i = α i := by
  simp [stateOfAmps, Finset.sum_apply]

/-- Squared Euclidean norm of `stateOfAmps α`. -/
theorem norm_sq_stateOfAmps [Fintype ι] [DecidableEq ι] (α : ι → ℂ) :
    ‖stateOfAmps α‖ ^ 2 = ∑ i, ‖α i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [stateOfAmps_apply]

/-- The large-amplitude component `|ψ_A⟩ = ∑ i ∈ A, α_i |i⟩`. -/
noncomputable def largeComponent [DecidableEq ι] (α : ι → ℂ) (A : Finset ι) :
    EuclideanSpace ℂ ι :=
  ∑ i ∈ A, α i • ket i

/-- Coordinate evaluation of `largeComponent α A`. -/
@[simp] theorem largeComponent_apply [DecidableEq ι] (α : ι → ℂ) (A : Finset ι) (i : ι) :
    (largeComponent α A).ofLp i = if i ∈ A then α i else 0 := by
  simp [largeComponent, Finset.sum_apply]

/-- Squared Euclidean norm of `largeComponent α A`. -/
theorem norm_sq_largeComponent [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A : Finset ι) :
    ‖largeComponent α A‖ ^ 2 = ∑ i ∈ A, ‖α i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ i, ‖(largeComponent α A).ofLp i‖ ^ 2
        = ∑ i, if i ∈ A then ‖α i‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [largeComponent_apply]
          split_ifs <;> simp
    _ = ∑ i ∈ A, ‖α i‖ ^ 2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Explicit sum form of `largeComponent`: `|ψ_A⟩ = ∑ i ∈ A, α_i |i⟩`. -/
theorem largeComponent_eq_sum [DecidableEq ι] (α : ι → ℂ) (A : Finset ι) :
    largeComponent α A = ∑ i ∈ A, α i • ket i := by
  rfl

/-- Splitting `|ψ⟩ = |ψ_A⟩ + |ψ_B⟩` across a bipartition `A ⊔ B = univ`. -/
theorem stateOfAmps_eq_largeComponent_add [Fintype ι] [DecidableEq ι] (α : ι → ℂ)
    {A B : Finset ι} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    stateOfAmps α = largeComponent α A + largeComponent α B := by
  rw [stateOfAmps, ← hunion, Finset.sum_union hdisj, largeComponent, largeComponent]

/-- Normalized deterministically truncated state `|ψ̃_A⟩ = ‖ψ_A‖⁻¹ |ψ_A⟩`. -/
noncomputable def truncatedPureState [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A : Finset ι) :
    EuclideanSpace ℂ ι :=
  (‖largeComponent α A‖⁻¹ : ℝ) • largeComponent α A

/-- Scalar-multiple characterization of `truncatedPureState`. -/
theorem truncatedPureState_eq_smul [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A : Finset ι) :
    truncatedPureState α A = (‖largeComponent α A‖⁻¹ : ℝ) • largeComponent α A := by
  rfl

/-- The normalized truncated state `|ψ̃_A⟩` is a unit vector when `|ψ_A⟩ ≠ 0`. -/
theorem norm_truncatedPureState [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A : Finset ι)
    (hA : largeComponent α A ≠ 0) :
    ‖truncatedPureState α A‖ = 1 := by
  rw [truncatedPureState_eq_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]

/-- Squared tail `ℓ²` weight `ε² = ∑ j ∈ B, ‖α_j‖²`. -/
noncomputable def tailL2Sq (α : ι → ℂ) (B : Finset ι) : ℝ :=
  ∑ j ∈ B, ‖α j‖ ^ 2

/-- Tail `ℓ²` norm `ε = √(∑ j ∈ B, ‖α_j‖²)`. -/
noncomputable def tailL2 (α : ι → ℂ) (B : Finset ι) : ℝ :=
  Real.sqrt (tailL2Sq α B)

/-- Tail `ℓ¹` norm `S = ∑ j ∈ B, ‖α_j‖`. -/
noncomputable def tailL1 (α : ι → ℂ) (B : Finset ι) : ℝ :=
  ∑ j ∈ B, ‖α j‖

/-- Sum expression for `tailL2Sq`. -/
theorem tailL2Sq_eq_sum (α : ι → ℂ) (B : Finset ι) :
    tailL2Sq α B = ∑ j ∈ B, ‖α j‖ ^ 2 := by
  rfl

/-- Square-root expression for `tailL2`. -/
theorem tailL2_eq_sqrt (α : ι → ℂ) (B : Finset ι) :
    tailL2 α B = Real.sqrt (tailL2Sq α B) := by
  rfl

/-- Sum expression for `tailL1`. -/
theorem tailL1_eq_sum (α : ι → ℂ) (B : Finset ι) :
    tailL1 α B = ∑ j ∈ B, ‖α j‖ := by
  rfl

/-- Nonnegativity of `tailL2Sq`. -/
theorem tailL2Sq_nonneg (α : ι → ℂ) (B : Finset ι) : 0 ≤ tailL2Sq α B :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of `tailL2`. -/
theorem tailL2_nonneg (α : ι → ℂ) (B : Finset ι) : 0 ≤ tailL2 α B :=
  Real.sqrt_nonneg _

/-- Squaring `tailL2` recovers `tailL2Sq`. -/
theorem tailL2_sq (α : ι → ℂ) (B : Finset ι) : tailL2 α B ^ 2 = tailL2Sq α B :=
  Real.sq_sqrt (tailL2Sq_nonneg α B)

/-- Nonnegativity of `tailL1`. -/
theorem tailL1_nonneg (α : ι → ℂ) (B : Finset ι) : 0 ≤ tailL1 α B :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- For real amplitudes `α : ι → ℝ`, `tailL2Sq` equals `∑ j ∈ B, α_j ^ 2`. -/
theorem tailL2Sq_ofReal (α : ι → ℝ) (B : Finset ι) :
    tailL2Sq (fun i ↦ (α i : ℂ)) B = ∑ j ∈ B, α j ^ 2 := by
  simp [tailL2Sq]

/-- For real amplitudes `α : ι → ℝ`, `tailL1` equals `∑ j ∈ B, |α_j|`. -/
theorem tailL1_ofReal (α : ι → ℝ) (B : Finset ι) :
    tailL1 (fun i ↦ (α i : ℂ)) B = ∑ j ∈ B, |α j| := by
  simp [tailL1]

/-- For a unit state `|ψ⟩`, `‖ψ_A‖² = 1 - ε²`. -/
theorem norm_sq_largeComponent_eq_one_sub [Fintype ι] [DecidableEq ι] (α : ι → ℂ)
    {A B : Finset ι} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps α‖ = 1) :
    ‖largeComponent α A‖ ^ 2 = 1 - tailL2Sq α B := by
  have htot : ∑ i ∈ A, ‖α i‖ ^ 2 + ∑ j ∈ B, ‖α j‖ ^ 2 = 1 := by
    rw [← Finset.sum_union hdisj, hunion, ← norm_sq_stateOfAmps, hψ, one_pow]
  rw [norm_sq_largeComponent, tailL2Sq]
  linarith

/-- Tail `ℓ²` norm squared is at most `1` for a unit state. -/
theorem tailL2Sq_le_one [Fintype ι] [DecidableEq ι] (α : ι → ℂ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) :
    tailL2Sq α B ≤ 1 := by
  have h := norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ
  linarith [sq_nonneg ‖largeComponent α A‖]

/-- The tail `ℓ²` norm is always at most the tail `ℓ¹` norm: `ε² ≤ S²`. -/
theorem tailL2Sq_le_tailL1_sq (α : ι → ℂ) (B : Finset ι) :
    tailL2Sq α B ≤ tailL1 α B ^ 2 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [tailL2Sq, tailL1]
  | insert a s ha ih =>
    have hs : 0 ≤ ∑ j ∈ s, ‖α j‖ := tailL1_nonneg α s
    have ha0 : 0 ≤ ‖α a‖ := norm_nonneg _
    simp only [tailL2Sq, tailL1, Finset.sum_insert ha] at ih ⊢
    nlinarith

/-- The tail `ℓ²` norm is bounded above by the tail `ℓ¹` norm: `ε ≤ S`. -/
theorem tailL2_le_tailL1 (α : ι → ℂ) (B : Finset ι) :
    tailL2 α B ≤ tailL1 α B := by
  rw [tailL2, ← Real.sqrt_sq (tailL1_nonneg α B)]
  exact Real.sqrt_le_sqrt (tailL2Sq_le_tailL1_sq α B)

/-- Positivity of `tailL1` when `B` is nonempty and every amplitude in `B` is nonzero. -/
theorem tailL1_pos (α : ι → ℂ) {B : Finset ι} (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) :
    0 < tailL1 α B := by
  obtain ⟨m, hm⟩ := hB
  exact Finset.sum_pos' (fun j _ ↦ norm_nonneg _) ⟨m, hm, norm_pos_iff.mpr (hα m hm)⟩

/-- Selection probability `p_m = ‖α_m‖ / S` (Algorithm 1 & Theorem 1). -/
noncomputable def sampleProb (α : ι → ℂ) (B : Finset ι) (m : ι) : ℝ :=
  ‖α m‖ / tailL1 α B

/-- Quotient expression for `sampleProb`. -/
theorem sampleProb_eq_div (α : ι → ℂ) (B : Finset ι) (m : ι) :
    sampleProb α B m = ‖α m‖ / tailL1 α B := by
  rfl

/-- Nonnegativity of selection probabilities `p_m`. -/
theorem sampleProb_nonneg (α : ι → ℂ) (B : Finset ι) (m : ι) :
    0 ≤ sampleProb α B m :=
  div_nonneg (norm_nonneg _) (tailL1_nonneg α B)

/-- Positivity of `sampleProb α B m` for `m ∈ B` with `α m ≠ 0`. -/
theorem sampleProb_pos (α : ι → ℂ) {B : Finset ι} {m : ι} (hm : m ∈ B)
    (hαm : α m ≠ 0) :
    0 < sampleProb α B m := by
  have hS : 0 < tailL1 α B :=
    Finset.sum_pos' (fun j _ ↦ norm_nonneg _) ⟨m, hm, norm_pos_iff.mpr hαm⟩
  exact div_pos (norm_pos_iff.mpr hαm) hS

/-- Selection probabilities over `B` sum to `1` whenever `S > 0`. -/
theorem sum_sampleProb_eq_one (α : ι → ℂ) {B : Finset ι} (hS : 0 < tailL1 α B) :
    ∑ m ∈ B, sampleProb α B m = 1 := by
  simp only [sampleProb, ← Finset.sum_div]
  exact div_self hS.ne'

/-- Unnormalized ensemble state `|ψ_m⟩ = |ψ_A⟩ + (α_m / p_m) |m⟩` (Algorithm 1, Eq. (3)). -/
noncomputable def unnormSampleState [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι) (m : ι) :
    EuclideanSpace ℂ ι :=
  largeComponent α A + (α m / (sampleProb α B m : ℂ)) • ket m

/-- Additive decomposition of `unnormSampleState`. -/
theorem unnormSampleState_eq_add [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι) (m : ι) :
    unnormSampleState α A B m =
      largeComponent α A + (α m / (sampleProb α B m : ℂ)) • ket m := by
  rfl

/-- For real nonzero `α_m`, `α_m / p_m = S * sign(α_m)` (Appendix B, Eq. (18)). -/
theorem unnormSampleState_ofReal_eq_sign [DecidableEq ι] (α : ι → ℝ) (A B : Finset ι)
    {m : ι} (hm : m ∈ B) (hαm : α m ≠ 0) :
    unnormSampleState (fun i ↦ (α i : ℂ)) A B m =
      largeComponent (fun i ↦ (α i : ℂ)) A +
        ((tailL1 (fun i ↦ (α i : ℂ)) B * Real.sign (α m) : ℝ) : ℂ) • ket m := by
  rw [unnormSampleState_eq_add]
  congr 2
  set S : ℝ := tailL1 (fun i ↦ (α i : ℂ)) B
  have hS : 0 < S :=
    Finset.sum_pos' (fun j _ ↦ norm_nonneg _) ⟨m, hm, by simpa using hαm⟩
  have habs : |α m| ≠ 0 := abs_ne_zero.mpr hαm
  have hsign : α m / |α m| = Real.sign (α m) := by
    rcases lt_or_gt_of_ne hαm with hlt | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt, div_neg, div_self hlt.ne]
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt, div_self hgt.ne']
  have hreal : α m / (|α m| / S) = S * Real.sign (α m) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, hsign]
  rw [sampleProb_eq_div, Complex.norm_real, Real.norm_eq_abs]
  rw [← Complex.ofReal_div, hreal]

/-- Common normalization norm `Γ = √(‖ψ_A‖² + S²)` (equals `√(1 - ε² + S²)` when `‖ψ‖ = 1`). -/
noncomputable def normFactor [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι) : ℝ :=
  Real.sqrt (‖largeComponent α A‖ ^ 2 + tailL1 α B ^ 2)

/-- Square-root formula for `normFactor`. -/
theorem normFactor_eq_sqrt [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι) :
    normFactor α A B = Real.sqrt (‖largeComponent α A‖ ^ 2 + tailL1 α B ^ 2) := by
  rfl

/-- For a unit state, `Γ = √(1 - ε² + S²)`. -/
theorem normFactor_eq_sqrt_one_sub_add [Fintype ι] [DecidableEq ι] (α : ι → ℂ)
    {A B : Finset ι} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps α‖ = 1) :
    normFactor α A B = Real.sqrt (1 - tailL2Sq α B + tailL1 α B ^ 2) := by
  rw [normFactor_eq_sqrt, norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ]

/-- For a unit state, `1 ≤ Γ` unconditionally (since `ε² ≤ S²`). -/
theorem one_le_normFactor [Fintype ι] [DecidableEq ι] (α : ι → ℂ)
    {A B : Finset ι} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps α‖ = 1) :
    1 ≤ normFactor α A B := by
  rw [normFactor_eq_sqrt_one_sub_add α hdisj hunion hψ]
  have hle : tailL2Sq α B ≤ tailL1 α B ^ 2 := tailL2Sq_le_tailL1_sq α B
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 - tailL2Sq α B + tailL1 α B ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Normalized ensemble state `|ψ̃_m⟩ = Γ⁻¹ |ψ_m⟩` (Algorithm 1, Eq. (4) & Theorem 1). -/
noncomputable def normSampleState [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι)
    (m : ι) : EuclideanSpace ℂ ι :=
  (normFactor α A B)⁻¹ • unnormSampleState α A B m

/-- Scalar-multiple characterization of `normSampleState`. -/
theorem normSampleState_eq_smul [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι)
    (m : ι) :
    normSampleState α A B m = (normFactor α A B)⁻¹ • unnormSampleState α A B m := by
  rfl

/-- Output mixed density matrix `ρ_approx = ∑ m ∈ B, p_m |ψ̃_m⟩⟨ψ̃_m|` (Algorithm 1, Eq. (5)). -/
noncomputable def randomizedMixture [Fintype ι] [DecidableEq ι] (α : ι → ℂ) (A B : Finset ι) :
    Matrix ι ι ℂ :=
  mixedDensityMatrix B (sampleProb α B) (normSampleState α A B)

/-- Mixture characterization of `randomizedMixture`. -/
theorem randomizedMixture_eq_mixedDensityMatrix [Fintype ι] [DecidableEq ι] (α : ι → ℂ)
    (A B : Finset ι) :
    randomizedMixture α A B = mixedDensityMatrix B (sampleProb α B) (normSampleState α A B) := by
  rfl

end Papers.arxiv_2510_12247
