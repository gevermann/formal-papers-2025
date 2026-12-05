module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, Isiaka Aremua, "Spectral
   Barron spaces of vector-valued functions on compact groups", arXiv:2512.12382,
   https://arxiv.org/abs/2512.12382v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12382.SpectralBarronSpace
public import Papers.arxiv_2512_12382.ConvolutionAndEmbeddings
public import Papers.arxiv_2512_12382.Examples
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Counterexamples and Non-Vacuity Witnesses for Spectral Barron Spaces

This module re-exports the concrete examples on `𝕋` and `SU(2)` from
`Papers.arxiv_2512_12382.Examples` and constructs explicit, verified counterexamples to the two
false claims in Subsection 3.2 (Eq. (17), line 354) and Subsection 3.3 (Theorem 3.9,
lines 412--423) of Yaogan Mensah and Isiaka Aremua, *Spectral Barron spaces of vector-valued
functions on compact groups* (`arXiv:2512.12382v4`), together with a strict-inclusion witness for
Theorem 3.8 (Subsection 3.3, lines 384--392) and a joint standing-hypothesis non-vacuity witness.

## Main definitions

* `Papers.arxiv_2512_12382.q8IrrepModel2`: the standard two-dimensional unitary irreducible
  representation model of the quaternion group `Q₈ = QuaternionGroup 2`.

## Main statements

* `Papers.arxiv_2512_12382.strictInclusion_barron_zero_two`: strict-inclusion witness on `𝕋`
  with `γ(n) = |n| + 1 > 0`, `s = 0`, `t = 2` showing `counterexampleOneLp ∈ 𝔅^0_γ(𝕋, ℂ)` and
  `counterexampleOneLp ∉ 𝔅^2_γ(𝕋, ℂ)`, i.e., `𝔅^2_γ(𝕋, ℂ) ⊊ 𝔅^0_γ(𝕋, ℂ)` for Theorem 3.8
  (Subsection 3.3, lines 384--392, `arXiv:2512.12382v4`).
* `Papers.arxiv_2512_12382.counterexample_sobolev_to_barron_norm` and
  `Papers.arxiv_2512_12382.counterexample_sobolev_to_barron_embedding`: counterexamples on the
  non-abelian group `Q₈ = QuaternionGroup 2` with `γ ≡ 1 > 0`, `s = 0`, `t = 1` exhibiting
  `fSob ∈ H^0_γ(Q₈, ℂ)` and `fBar ∈ 𝔅^1_γ(Q₈, ℂ)` with `‖fBar‖ = 8 √2`, `‖fSob‖ = √8`, and
  `κ ≤ 12`, refuting `‖f‖_{𝔅^t_γ} ≤ κ^{1/2} ‖f‖_{H^s_γ}` in Theorem 3.9 (Subsection 3.3,
  lines 412--423, `arXiv:2512.12382v4`).
* `Papers.arxiv_2512_12382.counterexample_convolution_fourierCoeff_index_order`: counterexample on
  `Q₈` showing that `(f * g)^_{ji}(σ) = ∑_k f̂_{jk}(σ) ĝ_{ki}(σ)` differs from the transposed sum
  written in Eq. (17) (Subsection 3.2, line 354, `arXiv:2512.12382v4`).
* `Papers.arxiv_2512_12382.nonvacuity_spectralBarron_and_sobolev`: joint standing-hypothesis
  non-vacuity witness on `Q₈` with strictly positive weight `γ ≡ 1` and nonzero `f ∈ H^0_γ(Q₈, ℂ)`.

## Source correspondence

Provides the companion counterexamples for Subsection 3.2 (Eq. (17), line 354) and Subsection 3.3
(Theorem 3.9, lines 412--423), together with the strict-inclusion witness for Subsection 3.3
(Theorem 3.8, lines 384--392), of `Spectral_Barron_space_Assiamoua.tex` (`arXiv:2512.12382v4`).

## References

* Y. Mensah, I. Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*,
  arXiv:2512.12382v4 (2026).
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

local instance instNeZeroIrrepModelDim {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel 𝕜 G) : NeZero m.dim :=
  ⟨m.dim_pos.ne'⟩

/-! ### Subsection 3.3, Theorem 3.8: Strict Inclusion `𝔅^2_γ(𝕋, ℂ) ⊊ 𝔅^0_γ(𝕋, ℂ)` -/

section StrictInclusionBarron

/-- Strictly positive spectral weight `γ(n) = |n| + 1 > 0` on `ℤ`. -/
def torusCounterexampleWeight (n : ℤ) : ℝ :=
  (|n| : ℝ) + 1

theorem torusCounterexampleWeight_pos (n : ℤ) : 0 < torusCounterexampleWeight n := by
  unfold torusCounterexampleWeight
  positivity

private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv := by rintro (k | k) <;> rfl
  right_inv := by rintro (k | k) <;> rfl

private theorem summable_nat_inv_add_one_sq :
    Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  refine h.congr fun k ↦ ?_
  have hpos : 0 ≤ (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg hpos, Real.rpow_two]

private noncomputable def counterexampleOneCoeffFamily :
    CoeffFamily (TauCeti.fourierIrrepModel (1 : ℝ)) ℂ :=
  fun n _ _ ↦ if 0 ≤ n then (1 / ((n : ℝ) + 1) ^ 2 : ℂ) else 0

private theorem memAssiamoua_counterexampleOneCoeffFamily :
    MemAssiamouaSpace (TauCeti.fourierIrrepModel (1 : ℝ)) 1
      (sesqOfCoeffFamily (TauCeti.fourierIrrepModel (1 : ℝ)) ℂ counterexampleOneCoeffFamily) := by
  rw [memAssiamouaSpace_one_iff_summable, ← torusIndexEquiv.summable_iff]
  have heq :
      ((fun x : Σ n : ℤ,
          Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim ×
            Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim ↦
        ((TauCeti.fourierIrrepModel (1 : ℝ) x.1).dim : ℝ) *
          ‖sesqOfCoeffFamily (TauCeti.fourierIrrepModel (1 : ℝ)) ℂ counterexampleOneCoeffFamily
            x.1 ((TauCeti.fourierIrrepModel (1 : ℝ) x.1).basis x.2.2)
            ((TauCeti.fourierIrrepModel (1 : ℝ) x.1).basis x.2.1)‖) ∘ torusIndexEquiv) =
      fun n : ℤ ↦ if 0 ≤ n then 1 / ((n : ℝ) + 1) ^ 2 else 0 := by
    ext n
    simp only [Function.comp_apply, torusIndexEquiv_apply, fourierIrrepModel_one_dim, Nat.cast_one,
      one_mul, sesqOfCoeffFamily_apply_basis, counterexampleOneCoeffFamily]
    split_ifs with hn
    · have hn' : (0 : ℝ) ≤ (n : ℝ) := Int.cast_nonneg hn
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · simp
  rw [heq, ← intEquivNatSumNat.summable_iff]
  refine Summable.sum
      (f := (fun n : ℤ ↦ if 0 ≤ n then 1 / ((n : ℝ) + 1) ^ 2 else 0) ∘ intEquivNatSumNat)
      ?_ ?_
  · refine summable_nat_inv_add_one_sq.congr fun k ↦ ?_
    simp [intEquivNatSumNat]
  · refine summable_zero.congr fun k ↦ ?_
    simp [intEquivNatSumNat]

/-- The continuous function on `𝕋` with Fourier coefficients `φ(n) = (n + 1)⁻²` for `n ≥ 0`
and `0` for `n < 0`. -/
noncomputable def counterexampleOneCont : C(TorusGroup, ℂ) :=
  fourierSynthesisCont
    ⟨sesqOfCoeffFamily (TauCeti.fourierIrrepModel (1 : ℝ)) ℂ counterexampleOneCoeffFamily,
      memAssiamoua_counterexampleOneCoeffFamily⟩

/-- The `L¹(𝕋, ℂ)` class of `counterexampleOneCont`. -/
noncomputable def counterexampleOneLp :
    MeasureTheory.Lp ℂ 1 (TauCeti.haarProb TorusGroup) :=
  continuousMapToLp 1 counterexampleOneCont

private theorem fourierCoeffBasis_counterexampleOneLp (n : ℤ) :
    fourierCoeffBasis counterexampleOneLp (TauCeti.fourierIrrepModel (1 : ℝ) n) 0 0 =
      counterexampleOneCoeffFamily n 0 0 := by
  rw [counterexampleOneLp, counterexampleOneCont,
    fourierCoeffBasis_toLp_fourierSynthesisCont
      (TauCeti.isIrrepSkeleton_fourierIrrepModel (1 : ℝ))]
  exact sesqOfCoeffFamily_apply_basis _ ℂ counterexampleOneCoeffFamily n 0 0

/-- **Strict inclusion for Theorem 3.8 (Subsection 3.3, lines 384--392, `arXiv:2512.12382v4`)**:
on `𝕋` with `γ(n) = |n| + 1 > 0`, `s = 0`, and `t = 2`, the function `counterexampleOneLp`
belongs to `𝔅^0_γ(𝕋, ℂ)` while failing to belong to `𝔅^2_γ(𝕋, ℂ)`, witnessing the strict
inclusion `𝔅^2_γ(𝕋, ℂ) ⊊ 𝔅^0_γ(𝕋, ℂ)`. In Theorem 3.8 (`arXiv:2512.12382v4`), the continuous
embedding is already stated in the true direction `𝔅^t_γ(G, A) ↪ 𝔅^s_γ(G, A)` with
`‖f‖_{𝔅^s_γ} ≤ ‖f‖_{𝔅^t_γ}` for `0 ≤ s < t`; this witness explains why the literal domain
quantifier `∀ f ∈ 𝔅^s_γ(G, A)` on line 385 must be understood as `∀ f ∈ 𝔅^t_γ(G, A)`, since
elements of `𝔅^s_γ(G, A)` need not lie in `𝔅^t_γ(G, A)`. -/
theorem strictInclusion_barron_zero_two :
    MemSpectralBarronSpace (TauCeti.fourierIrrepModel (1 : ℝ))
        torusCounterexampleWeight 0 counterexampleOneLp ∧
      ¬ MemSpectralBarronSpace (TauCeti.fourierIrrepModel (1 : ℝ))
          torusCounterexampleWeight 2 counterexampleOneLp := by
  refine ⟨?_, ?_⟩
  · rw [memSpectralBarronSpace_torus_iff]
    have h := (memAssiamouaSpace_one_iff_summable _).mp memAssiamoua_counterexampleOneCoeffFamily
    rw [← torusIndexEquiv.summable_iff] at h
    refine h.congr fun n ↦ ?_
    change ((TauCeti.fourierIrrepModel (1 : ℝ) (torusIndexEquiv n).1).dim : ℝ) * _ = _
    generalize hx : torusIndexEquiv n = x
    rw [torusIndexEquiv_apply] at hx
    subst hx
    simp [fourierCoeffBasis_counterexampleOneLp, sesqOfCoeffFamily_apply_basis]
  · rw [memSpectralBarronSpace_torus_iff]
    intro hsum
    have hnat :
        Summable fun k : ℕ ↦
          barronWeight torusCounterexampleWeight 2 (k : ℤ) *
            ‖fourierCoeffBasis counterexampleOneLp
              (TauCeti.fourierIrrepModel (1 : ℝ) (k : ℤ)) 0 0‖ :=
      hsum.comp_injective Nat.cast_injective
    have hlim := hnat.tendsto_atTop_zero
    rw [Metric.tendsto_nhds] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim 1 zero_lt_one)
    have hge :
        1 ≤ barronWeight torusCounterexampleWeight 2 (N : ℤ) *
          ‖fourierCoeffBasis counterexampleOneLp
            (TauCeti.fourierIrrepModel (1 : ℝ) (N : ℤ)) 0 0‖ := by
      rw [fourierCoeffBasis_counterexampleOneLp]
      simp only [counterexampleOneCoeffFamily, Nat.cast_nonneg, ↓reduceIte, barronWeight_def,
        torusCounterexampleWeight, Int.cast_natCast, Nat.abs_cast]
      have hpow :
          (1 + ((N : ℝ) + 1) ^ 2) ^ ((2 : ℝ) / 2) = 1 + ((N : ℝ) + 1) ^ 2 := by
        norm_num
      have hnonneg : 0 ≤ (1 : ℝ) / ((N : ℝ) + 1) ^ 2 := by positivity
      rw [hpow, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      have hne : ((N : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      calc
        (1 : ℝ) ≤ 1 / ((N : ℝ) + 1) ^ 2 + 1 := by linarith
        _ = (1 + ((N : ℝ) + 1) ^ 2) * (1 / ((N : ℝ) + 1) ^ 2) := by
          field_simp [hne]
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    linarith

end StrictInclusionBarron

/-! ### Theorem 3.9 (Subsection 3.3, lines 412--423, `arXiv:2512.12382v4`) and Eq. (17) on `Q₈` -/

section CounterexampleTwo

/-- Discrete topological space structure on the finite group `QuaternionGroup 2`. -/
local instance instTopologicalSpaceQ8 : TopologicalSpace (QuaternionGroup 2) := ⊥

local instance instDiscreteTopologyQ8 : DiscreteTopology (QuaternionGroup 2) := ⟨rfl⟩

/-- Discrete measurable space structure on the finite group `QuaternionGroup 2`. -/
local instance instMeasurableSpaceQ8 : MeasurableSpace (QuaternionGroup 2) := ⊤

local instance instDiscreteMeasurableSpaceQ8 : DiscreteMeasurableSpace (QuaternionGroup 2) :=
  ⟨fun _ ↦ trivial⟩

private noncomputable def q8Phase (i : ZMod 4) : ℂ :=
  Complex.I ^ i.val

private theorem q8Phase_zero : q8Phase 0 = 1 := by
  simp [q8Phase]

private theorem q8Phase_one : q8Phase 1 = Complex.I := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  simp [q8Phase, h1]

private theorem q8Phase_two : q8Phase 2 = -1 := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  simp [q8Phase, h2, Complex.I_sq]

private theorem q8Phase_add (i j : ZMod 4) :
    q8Phase (i + j) = q8Phase i * q8Phase j := by
  unfold q8Phase
  rw [ZMod.val_add, ← pow_add]
  have hmod : (i.val + j.val) % 4 = (i.val + j.val) % 4 := rfl
  have hdiv : i.val + j.val = 4 * ((i.val + j.val) / 4) + (i.val + j.val) % 4 :=
    (Nat.div_add_mod _ _).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc
      (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [hI4, one_pow, one_mul]

private theorem q8Phase_mul_star (i : ZMod 4) :
    q8Phase i * starRingEnd ℂ (q8Phase i) = 1 := by
  unfold q8Phase
  rw [map_pow, Complex.conj_I, ← mul_pow]
  have hI : Complex.I * (-Complex.I) = 1 := by
    calc
      Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
      _ = -(-1) := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [hI, one_pow]

private theorem norm_q8Phase (i : ZMod 4) : ‖q8Phase i‖ = 1 := by
  simp [q8Phase]

private theorem q8Phase_sub (j i : ZMod 4) :
    q8Phase (j - i) = q8Phase j * starRingEnd ℂ (q8Phase i) := by
  have h := q8Phase_add (j - i) i
  rw [sub_add_cancel] at h
  calc
    q8Phase (j - i) = q8Phase (j - i) * (q8Phase i * starRingEnd ℂ (q8Phase i)) := by
      rw [q8Phase_mul_star, mul_one]
    _ = (q8Phase (j - i) * q8Phase i) * starRingEnd ℂ (q8Phase i) := by ring
    _ = q8Phase j * starRingEnd ℂ (q8Phase i) := by rw [← h]

private noncomputable def q8ActionFun (g : QuaternionGroup 2) (v : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  match g with
  | QuaternionGroup.a i =>
      (EuclideanSpace.equiv (Fin 2) ℂ).symm
        ![q8Phase i * v 0, starRingEnd ℂ (q8Phase i) * v 1]
  | QuaternionGroup.xa i =>
      (EuclideanSpace.equiv (Fin 2) ℂ).symm
        ![starRingEnd ℂ (q8Phase i) * v 1, -(q8Phase i * v 0)]

private theorem q8ActionFun_a_apply (i : ZMod 4) (v : EuclideanSpace ℂ (Fin 2)) (k : Fin 2) :
    q8ActionFun (QuaternionGroup.a i) v k =
      ![q8Phase i * v 0, starRingEnd ℂ (q8Phase i) * v 1] k := rfl

private theorem q8ActionFun_xa_apply (i : ZMod 4) (v : EuclideanSpace ℂ (Fin 2)) (k : Fin 2) :
    q8ActionFun (QuaternionGroup.xa i) v k =
      ![starRingEnd ℂ (q8Phase i) * v 1, -(q8Phase i * v 0)] k := rfl

private noncomputable def q8ActionCLM (g : QuaternionGroup 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := q8ActionFun g
      map_add' := fun u v ↦ by
        ext k
        fin_cases k <;> cases g <;>
          simp [q8ActionFun_a_apply, q8ActionFun_xa_apply, mul_add, add_comm]
      map_smul' := fun c v ↦ by
        ext k
        fin_cases k <;> cases g <;>
          simp [q8ActionFun_a_apply, q8ActionFun_xa_apply] <;> ring }

private noncomputable def q8Rep2 :
    ContRepresentation ℂ (QuaternionGroup 2) (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun := q8ActionCLM
      map_one' := ContinuousLinearMap.ext fun v ↦ by
        ext k
        dsimp only [q8ActionCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, one_apply_eq_self]
        have hone : (1 : QuaternionGroup 2) = QuaternionGroup.a (0 : ZMod 4) :=
          mul_left_cancel (a := QuaternionGroup.a (0 : ZMod 4)) (by rw [mul_one]; rfl)
        have hact :
            (q8ActionFun 1 v).ofLp k =
              (q8ActionFun (QuaternionGroup.a (0 : ZMod 4)) v).ofLp k :=
          congrArg (fun g ↦ (q8ActionFun g v).ofLp k) hone
        rw [hact, q8ActionFun_a_apply]
        fin_cases k <;>
          simp [q8Phase_zero]
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun v ↦ by
        ext k
        change q8ActionFun (g * h) v k = q8ActionFun g (q8ActionFun h v) k
        rcases g with i | i <;> rcases h with j | j <;> fin_cases k
        · simp [q8ActionFun_a_apply, q8Phase_add, mul_assoc]
        · simp [q8ActionFun_a_apply, q8Phase_add, map_mul, mul_assoc]
        · simp [q8ActionFun_a_apply, q8ActionFun_xa_apply, q8Phase_sub, mul_assoc]
          ring
        · simp [q8ActionFun_a_apply, q8ActionFun_xa_apply, q8Phase_sub, map_mul]
          ring
        · simp [q8ActionFun_a_apply, q8ActionFun_xa_apply, q8Phase_add, map_mul]
          ring
        · simp [q8ActionFun_a_apply, q8ActionFun_xa_apply, q8Phase_add]
          ring
        · rw [QuaternionGroup.xa_mul_xa]
          simp only [q8ActionFun_a_apply, q8ActionFun_xa_apply, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
          rw [q8Phase_sub, q8Phase_add, q8Phase_two]
          ring
        · rw [QuaternionGroup.xa_mul_xa]
          simp only [q8ActionFun_a_apply, q8ActionFun_xa_apply, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_ofNat]
          rw [q8Phase_sub, q8Phase_add, q8Phase_two]
          simp only [map_mul, map_neg, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring }

@[simp]
private theorem q8Rep2_apply (g : QuaternionGroup 2) (v : EuclideanSpace ℂ (Fin 2)) :
    q8Rep2 g v = q8ActionFun g v := rfl

private theorem isUnitary_q8Rep2 : ContRepresentation.IsUnitary q8Rep2 := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g v
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases g with i | i
  · simp [q8ActionFun_a_apply, norm_q8Phase]
  · simp only [q8Rep2_apply, q8ActionFun_xa_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, norm_neg, RingHomIsometric.norm_map, norm_q8Phase, one_mul]
    ring

private theorem isIrreducible_q8Rep2 :
    Representation.IsIrreducible q8Rep2.toRepresentation := by
  rw [Representation.IsIrreducible, isSimpleOrder_iff]
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩, fun W ↦ ?_⟩
  · have hmem :
        (EuclideanSpace.basisFun (Fin 2) ℂ 0 : EuclideanSpace ℂ (Fin 2)) ∈
          (⊤ : Subrepresentation q8Rep2.toRepresentation).toSubmodule := trivial
    rw [← h] at hmem
    change (EuclideanSpace.basisFun (Fin 2) ℂ 0 : EuclideanSpace ℂ (Fin 2)) ∈
      (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) at hmem
    rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hmem
    simp at h0
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
        by_contra! hall
        apply hbot
        ext v
        exact ⟨fun hv ↦ by simp [hall v hv], fun hv ↦ by simp at hv; simp [hv]⟩
      obtain ⟨v, hvW, hv0⟩ := hex
      have hbasis_mem :
          ∀ u ∈ W.toSubmodule, u 0 ≠ 0 →
            (EuclideanSpace.basisFun (Fin 2) ℂ 0 ∈ W.toSubmodule) ∧
              (EuclideanSpace.basisFun (Fin 2) ℂ 1 ∈ W.toSubmodule) := by
        intro u huW hu0
        have ha1 : q8Rep2 (QuaternionGroup.a 1) u ∈ W.toSubmodule :=
          W.apply_mem_toSubmodule (QuaternionGroup.a 1) huW
        let w : EuclideanSpace ℂ (Fin 2) :=
          Complex.I • u + q8Rep2 (QuaternionGroup.a 1) u
        have hwW : w ∈ W.toSubmodule :=
          W.toSubmodule.add_mem (W.toSubmodule.smul_mem Complex.I huW) ha1
        have hw_eq :
            w = (2 * Complex.I * u 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
          ext k
          fin_cases k
          · simp [w, q8ActionFun_a_apply, q8Phase_one]
            ring
          · simp [w, q8ActionFun_a_apply, q8Phase_one, Complex.conj_I]
        have hc_ne : (2 * Complex.I * u 0 : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hu0
        have he0 : EuclideanSpace.basisFun (Fin 2) ℂ 0 ∈ W.toSubmodule := by
          have hsc := W.toSubmodule.smul_mem (2 * Complex.I * u 0)⁻¹ hwW
          rw [hw_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsc
          exact hsc
        have hxa0 : q8Rep2 (QuaternionGroup.xa 0) (EuclideanSpace.basisFun (Fin 2) ℂ 0) ∈
            W.toSubmodule := W.apply_mem_toSubmodule (QuaternionGroup.xa 0) he0
        have hxa0_eq :
            q8Rep2 (QuaternionGroup.xa 0) (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
              (-1 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
          ext k
          fin_cases k <;>
            simp [q8ActionFun_xa_apply, q8Phase_zero]
        have he1 : EuclideanSpace.basisFun (Fin 2) ℂ 1 ∈ W.toSubmodule := by
          have hsc := W.toSubmodule.smul_mem (-1 : ℂ) hxa0
          rw [hxa0_eq, smul_smul] at hsc
          simpa using hsc
        exact ⟨he0, he1⟩
      have he01 :
          (EuclideanSpace.basisFun (Fin 2) ℂ 0 ∈ W.toSubmodule) ∧
            (EuclideanSpace.basisFun (Fin 2) ℂ 1 ∈ W.toSubmodule) := by
        by_cases hv_zero : v 0 = 0
        · have hv_one : v 1 ≠ 0 := by
            intro hv1
            apply hv0
            ext k
            fin_cases k <;> simp [hv_zero, hv1]
          have hxa : q8Rep2 (QuaternionGroup.xa 0) v ∈ W.toSubmodule :=
            W.apply_mem_toSubmodule (QuaternionGroup.xa 0) hvW
          refine hbasis_mem _ hxa ?_
          simpa [q8ActionFun_xa_apply, q8Phase_zero] using hv_one
        · exact hbasis_mem v hvW hv_zero
      ext u
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hu_decomp :
          u = u 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
            u 1 • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
        ext k
        fin_cases k <;> simp
      rw [hu_decomp]
      exact W.toSubmodule.add_mem
        (W.toSubmodule.smul_mem _ he01.1) (W.toSubmodule.smul_mem _ he01.2)

/-- The standard two-dimensional unitary irreducible representation model of the quaternion group
`Q₈ = QuaternionGroup 2` sending `a 1 ↦ diag(I, -I)` and `xa 0 ↦ [[0, 1], [-1, 0]]`. -/
noncomputable def q8IrrepModel2 : TauCeti.IrrepModel ℂ (QuaternionGroup 2) where
  dim := 2
  rep := q8Rep2
  continuous_rep := continuous_of_discreteTopology
  isUnitary := isUnitary_q8Rep2
  isIrreducible := isIrreducible_q8Rep2

/-- Existence of a two-dimensional representation class `σ₂ : TauCeti.IrrepClass ℂ Q₈`. -/
theorem exists_q8_irrepClass_dim_two :
    ∃ σ₂ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
      (TauCeti.IrrepClass.model σ₂).dim = 2 := by
  obtain ⟨σ₂, e, _⟩ :=
    (TauCeti.isIrrepSkeleton_model (𝕜 := ℂ) (G := QuaternionGroup 2)).exists_congr_eq
      2 q8IrrepModel2.rep q8IrrepModel2.continuous_rep q8IrrepModel2.isUnitary
      q8IrrepModel2.isIrreducible
  refine ⟨σ₂, ?_⟩
  have hfin := e.toLinearEquiv.finrank_eq
  simpa using hfin.symm

/-- For the canonical skeleton `TauCeti.IrrepClass.model` on `Q₈`, the sum of squared dimensions
is summable and bounded by `|Q₈| = 8`. -/
theorem q8_tsum_dim_sq_le_eight :
    Summable (fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
        ((TauCeti.IrrepClass.model σ).dim : ℝ) ^ 2) ∧
      ∑' σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
        ((TauCeti.IrrepClass.model σ).dim : ℝ) ^ 2 ≤ 8 := by
  let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := QuaternionGroup 2)
  have hskel := TauCeti.isIrrepSkeleton_model (𝕜 := ℂ) (G := QuaternionGroup 2)
  have hli := hskel.orthonormal_peterWeylFamily.linearIndependent
  have hfin_lp :
      FiniteDimensional ℂ (MeasureTheory.Lp ℂ 2 (TauCeti.haarProb (QuaternionGroup 2))) :=
    TauCeti.finiteDimensional_lp_haarProb (QuaternionGroup 2) ℂ 2
  have hfinrank :
      Module.finrank ℂ (MeasureTheory.Lp ℂ 2 (TauCeti.haarProb (QuaternionGroup 2))) = 8 := by
    rw [TauCeti.finrank_lp_haarProb, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hbound :
      ∀ T : Finset (TauCeti.IrrepClass ℂ (QuaternionGroup 2)),
        ∑ σ ∈ T, ((models σ).dim : ℝ) ^ 2 ≤ 8 := by
    intro T
    let S : Finset (Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
        Fin (models σ).dim × Fin (models σ).dim) :=
      T.sigma fun _ ↦ Finset.univ ×ˢ Finset.univ
    have hliS :
        LinearIndependent ℂ (fun x : S ↦ TauCeti.peterWeylFamily models x.1) :=
      hli.comp Subtype.val Subtype.val_injective
    have hcard := hliS.fintype_card_le_finrank
    rw [Fintype.card_coe, hfinrank] at hcard
    have hS_card : S.card = ∑ σ ∈ T, (models σ).dim ^ 2 := by
      simp [S, Finset.card_sigma, sq]
    rw [hS_card] at hcard
    exact_mod_cast hcard
  refine ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound, ?_⟩
  exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hbound

private theorem memAssiamoua_sesqOfCoeffFamily_of_support_single
    {G ι A : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]
    {models : ι → TauCeti.IrrepModel ℂ G} (σ₀ : ι) (M : CoeffFamily models A)
    (hM : ∀ σ j i, σ ≠ σ₀ → M σ j i = 0) :
    MemAssiamouaSpace models 1 (sesqOfCoeffFamily models A M) := by
  classical
  let S : Finset (Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) :=
    Finset.univ.image fun p : Fin (models σ₀).dim × Fin (models σ₀).dim ↦ ⟨σ₀, p⟩
  rw [memAssiamouaSpace_one_iff_summable]
  refine summable_of_ne_finset_zero (s := S) fun ⟨σ, j, i⟩ hx ↦ ?_
  have hne : σ ≠ σ₀ := by
    rintro rfl
    exact hx (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
  rw [sesqOfCoeffFamily_apply_basis, hM σ j i hne, norm_zero, mul_zero]

private noncomputable def singleBlockAssiamoua
    {G ι : Type*} [Group G] [TopologicalSpace G] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel ℂ G) (σ₀ : ι) : AssiamouaSpace models 1 ℂ :=
  ⟨sesqOfCoeffFamily models ℂ (fun σ _ _ ↦ if σ = σ₀ then 1 else 0),
    memAssiamoua_sesqOfCoeffFamily_of_support_single σ₀ (fun σ _ _ ↦ if σ = σ₀ then 1 else 0)
      fun _ _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne⟩

private theorem singleBlockAssiamoua_toSesq_basis
    {G ι : Type*} [Group G] [TopologicalSpace G] [DecidableEq ι]
    (models : ι → TauCeti.IrrepModel ℂ G) (σ₀ σ : ι) (i j : Fin (models σ).dim) :
    (singleBlockAssiamoua models σ₀).toSesq σ ((models σ).basis i) ((models σ).basis j) =
      if σ = σ₀ then 1 else 0 := by
  unfold singleBlockAssiamoua
  exact sesqOfCoeffFamily_apply_basis models ℂ (fun σ _ _ ↦ if σ = σ₀ then 1 else 0) σ i j

/-- **Counterexample 1 (Theorem 3.9, Subsection 3.3, lines 412--423, `arXiv:2512.12382v4`)**: on
the non-abelian compact group `G = QuaternionGroup 2` (`Q₈`) with `A = ℂ`, `γ ≡ 1 > 0`, `s = 0`,
and `t = 1`:
1. The constant `κ = ∑' σ, d_σ (1 + γ(σ)^2)^{t - s}` is finite and satisfies `κ ≤ 12`.
2. Choosing a two-dimensional representation class `σ₂` (`d_{σ₂} = 2`) and the function `f` whose
   four basis Fourier coefficients at `σ₂` equal `1` and all other Fourier coefficients vanish,
   we have `‖f‖_{𝔅^1_γ} = 8 √2` (`‖f‖_{𝔅^1_γ}^2 = 128`) and Sobolev `H^0_γ` norm-squared
   `‖f‖_{H^0_γ}^2 = 8` (both as the spectral series and via Parseval in `L²(Q₈)`), so
   `‖f‖_{𝔅^1_γ}^2 = 128 > 96 ≥ κ ‖f‖_{H^0_γ}^2`, refuting `‖f‖_{𝔅^t_γ} ≤ κ^{1/2} ‖f‖_{H^s_γ}`. -/
theorem counterexample_sobolev_to_barron_norm :
    let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := QuaternionGroup 2)
    let γ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) → ℝ := fun _ ↦ 1
    let κ : ℝ :=
      ∑' σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0)
    (∀ σ, 0 < γ σ) ∧
      Summable (fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0)) ∧
      κ ≤ 12 ∧
      ∃ (f : SpectralBarronSpace models γ 1 ℂ)
        (f₂ : MeasureTheory.Lp ℂ 2 (TauCeti.haarProb (QuaternionGroup 2))),
        lpTwoToOne f₂ = f.toLp ∧
        ‖f‖ = 8 * Real.sqrt 2 ∧
        ‖f‖ ^ 2 = 128 ∧
        ‖f₂‖ ^ 2 = 8 ∧
        (∑' x : Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
            Fin (models σ).dim × Fin (models σ).dim,
          ((models x.1).dim : ℝ) * (1 + γ x.1 ^ 2) ^ (0 : ℝ) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ 2) = 8 ∧
        ¬ (‖f‖ ^ 2 ≤ κ * ‖f₂‖ ^ 2) := by
  classical
  intro models γ κ
  have hskel := TauCeti.isIrrepSkeleton_model (𝕜 := ℂ) (G := QuaternionGroup 2)
  obtain ⟨σ₂, hdim2⟩ := exists_q8_irrepClass_dim_two
  obtain ⟨hsum_sq, htsum_sq⟩ := q8_tsum_dim_sq_le_eight
  have hdim_le_sq :
      ∀ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
        ((models σ).dim : ℝ) ≤ ((models σ).dim : ℝ) ^ 2 := by
    intro σ
    have hd : (1 : ℝ) ≤ (models σ).dim := by
      exact_mod_cast (models σ).dim_pos
    nlinarith
  have hsum_dim :
      Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦ ((models σ).dim : ℝ) :=
    hsum_sq.of_nonneg_of_le (fun _ ↦ Nat.cast_nonneg _) hdim_le_sq
  have hterm_κ :
      (fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0)) =
      fun σ ↦ 2 * ((models σ).dim : ℝ) := by
    ext σ
    simp only [γ]
    norm_num
    ring
  have hsum_κ :
      Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0) := by
    rw [hterm_κ]
    exact hsum_dim.mul_left 2
  have htsum_dim_le_six :
      ∑' σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2), ((models σ).dim : ℝ) ≤ 6 := by
    have hdiff :
        ∀ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
          ((models σ).dim : ℝ) + (if σ = σ₂ then (2 : ℝ) else 0) ≤
            ((models σ).dim : ℝ) ^ 2 := by
      intro σ
      split_ifs with hσ
      · subst hσ
        simp [models, hdim2]
        norm_num
      · simpa using hdim_le_sq σ
    have hsum_ind :
        Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
          if σ = σ₂ then (2 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {σ₂}) fun σ hσ ↦ by
        simp only [Finset.mem_singleton] at hσ
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hσ
    have hle :=
      (hsum_dim.add hsum_ind).tsum_le_tsum hdiff hsum_sq
    rw [hsum_dim.tsum_add hsum_ind, tsum_ite_eq σ₂ (fun _ ↦ (2 : ℝ))] at hle
    linarith
  have hκ_le : κ ≤ 12 := by
    dsimp only [κ]
    rw [hterm_κ, tsum_mul_left]
    linarith
  let S₂ : Finset (Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
      Fin (models σ).dim × Fin (models σ).dim) :=
    Finset.univ.image fun p : Fin (models σ₂).dim × Fin (models σ₂).dim ↦ ⟨σ₂, p⟩
  let φ : AssiamouaSpace models 1 ℂ := singleBlockAssiamoua models σ₂
  let fCont : C(QuaternionGroup 2, ℂ) := fourierSynthesisCont φ
  let f₁ : MeasureTheory.Lp ℂ 1 (TauCeti.haarProb (QuaternionGroup 2)) :=
    continuousMapToLp 1 fCont
  let f₂ : MeasureTheory.Lp ℂ 2 (TauCeti.haarProb (QuaternionGroup 2)) :=
    ContinuousMap.toLp 2 (TauCeti.haarProb (QuaternionGroup 2)) ℂ fCont
  have hf_coeff :
      ∀ σ j i, fourierCoeffBasis f₁ (models σ) j i = if σ = σ₂ then 1 else 0 := fun σ j i ↦ by
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel φ σ j i]
    exact singleBlockAssiamoua_toSesq_basis models σ₂ σ i j
  have hf_mem : MemSpectralBarronSpace models γ 1 f₁ := by
    rw [memSpectralBarronSpace_iff_summable]
    refine (((memAssiamouaSpace_one_iff_summable _).mp φ.mem_schatten).mul_left (Real.sqrt 2)).congr
      fun x ↦ ?_
    have hw : barronWeight γ 1 x.1 = Real.sqrt 2 := by
      simp only [barronWeight_def, γ]
      norm_num [Real.sqrt_eq_rpow]
    rw [singleBlockAssiamoua_toSesq_basis, hw, hf_coeff]
    ring
  let f : SpectralBarronSpace models γ 1 ℂ := ⟨f₁, hf_mem⟩
  have hf_norm : ‖f‖ = 8 * Real.sqrt 2 := by
    rw [SpectralBarronSpace.norm_eq_tsum, tsum_eq_sum (s := S₂)]
    · rw [Finset.sum_image (fun p _ q _ h ↦ by injection h with _ hp)]
      have hterm :
          ∀ p : Fin (models σ₂).dim × Fin (models σ₂).dim,
            ((models σ₂).dim : ℝ) * barronWeight γ 1 σ₂ *
              ‖fourierCoeffBasis f.toLp (models σ₂) p.1 p.2‖ = 2 * Real.sqrt 2 := by
        intro p
        have hfb : fourierCoeffBasis f.toLp (models σ₂) p.1 p.2 = 1 := by
          change fourierCoeffBasis f₁ (models σ₂) p.1 p.2 = 1
          rw [hf_coeff, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hw : barronWeight γ 1 σ₂ = Real.sqrt 2 := by
          simp only [barronWeight_def, γ]
          norm_num [Real.sqrt_eq_rpow]
        rw [hfb, hw, norm_one, mul_one]
        have hd : ((models σ₂).dim : ℝ) = 2 := by exact_mod_cast hdim2
        rw [hd]
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdim2]
      norm_num
      ring
    · intro ⟨σ, j, i⟩ hx
      have hne : σ ≠ σ₂ := by
        rintro rfl
        exact hx (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
      have hfb : fourierCoeffBasis f.toLp (models σ) j i = 0 := by
        change fourierCoeffBasis f₁ (models σ) j i = 0
        rw [hf_coeff]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hfb, norm_zero, mul_zero]
  have hf_norm_sq : ‖f‖ ^ 2 = 128 := by
    rw [hf_norm]
    calc
      (8 * Real.sqrt 2) ^ 2 = 64 * Real.sqrt 2 ^ 2 := by ring
      _ = 64 * 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 128 := by norm_num
  have hsob_eq :
      (∑' x : Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
          Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) * (1 + γ x.1 ^ 2) ^ (0 : ℝ) *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ 2) = 8 := by
    rw [tsum_eq_sum (s := S₂)]
    · rw [Finset.sum_image (fun p _ q _ h ↦ by injection h with _ hp)]
      have hterm :
          ∀ p : Fin (models σ₂).dim × Fin (models σ₂).dim,
            ((models σ₂).dim : ℝ) * (1 + γ σ₂ ^ 2) ^ (0 : ℝ) *
              ‖fourierCoeffBasis f.toLp (models σ₂) p.1 p.2‖ ^ 2 = 2 := by
        intro p
        have hfb : fourierCoeffBasis f.toLp (models σ₂) p.1 p.2 = 1 := by
          change fourierCoeffBasis f₁ (models σ₂) p.1 p.2 = 1
          rw [hf_coeff, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [hfb, norm_one, Real.rpow_zero]
        have hd : ((models σ₂).dim : ℝ) = 2 := by exact_mod_cast hdim2
        rw [hd]
        norm_num
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdim2]
      norm_num
    · intro ⟨σ, j, i⟩ hx
      have hne : σ ≠ σ₂ := by
        rintro rfl
        exact hx (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
      have hfb : fourierCoeffBasis f.toLp (models σ) j i = 0 := by
        change fourierCoeffBasis f₁ (models σ) j i = 0
        rw [hf_coeff]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hfb, norm_zero]
      norm_num
  have hfCont_eq :
      ∀ g : QuaternionGroup 2,
        fCont g =
          ∑ p : Fin (models σ₂).dim × Fin (models σ₂).dim,
            (2 : ℂ) * matrixCoeffEntry (models σ₂) p.1 p.2 g := by
    intro g
    dsimp only [fCont, φ]
    rw [fourierSynthesisCont_apply, tsum_eq_single σ₂]
    · rw [CompactGroupHarmonic.vecFourierSynthesis_apply, Finset.sum_singleton,
        Fintype.sum_prod_type]
      have hd : ((models σ₂).dim : ℂ) = 2 := by exact_mod_cast hdim2
      rw [smul_eq_mul, hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [singleBlockAssiamoua_toSesq_basis]
      simp only [↓reduceIte, smul_eq_mul, mul_one, matrixCoeffEntry_apply]
      rw [← (models σ₂).isUnitary.adjoint_eq_inv, ContinuousLinearMap.adjoint_inner_left]
    · intro σ hσ
      rw [CompactGroupHarmonic.vecFourierSynthesis_apply, Finset.sum_singleton]
      have hzero : ∀ a b,
          (singleBlockAssiamoua models σ₂).toSesq σ ((models σ).basis b) ((models σ).basis a) =
            0 := by
        intro a b
        rw [singleBlockAssiamoua_toSesq_basis]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hσ
      simp [hzero]
  have hinner_f2 : ⟪f₂, f₂⟫_ℂ = (8 : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hae :
        (∫ g, ⟪f₂ g, f₂ g⟫_ℂ ∂(TauCeti.haarProb (QuaternionGroup 2))) =
          ∫ g, fCont g * starRingEnd ℂ (fCont g) ∂(TauCeti.haarProb (QuaternionGroup 2)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      have hg2 : f₂ g = fCont g :=
        congrFun (TauCeti.coeFn_toLp_haarProb (QuaternionGroup 2) (p := 2) fCont) g
      rw [hg2, RCLike.inner_apply, mul_comm]
    rw [hae]
    simp_rw [hfCont_eq, Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun p _ ↦
      Continuous.integrable_of_hasCompactSupport
        (continuous_finsetSum _ fun q _ ↦
          ((continuous_const.mul (matrixCoeffEntry (models σ₂) p.1 p.2).continuous).mul
            (Complex.continuous_conj.comp
              (continuous_const.mul (matrixCoeffEntry (models σ₂) q.1 q.2).continuous))))
        (HasCompactSupport.of_compactSpace _)]
    have hdiag :
        ∀ p : Fin (models σ₂).dim × Fin (models σ₂).dim,
          (∫ g, ∑ q : Fin (models σ₂).dim × Fin (models σ₂).dim,
            ((2 : ℂ) * matrixCoeffEntry (models σ₂) p.1 p.2 g) *
              starRingEnd ℂ ((2 : ℂ) * matrixCoeffEntry (models σ₂) q.1 q.2 g)
            ∂(TauCeti.haarProb (QuaternionGroup 2))) = 2 := by
      intro p
      rw [MeasureTheory.integral_finsetSum
        (f := fun (q : Fin (models σ₂).dim × Fin (models σ₂).dim) (g : QuaternionGroup 2) ↦
          ((2 : ℂ) * matrixCoeffEntry (models σ₂) p.1 p.2 g) *
            starRingEnd ℂ ((2 : ℂ) * matrixCoeffEntry (models σ₂) q.1 q.2 g))
        _ fun q _ ↦
          Continuous.integrable_of_hasCompactSupport
            (((continuous_const.mul (matrixCoeffEntry (models σ₂) p.1 p.2).continuous).mul
              (Complex.continuous_conj.comp
                (continuous_const.mul (matrixCoeffEntry (models σ₂) q.1 q.2).continuous))))
            (HasCompactSupport.of_compactSpace _)]
      rw [Finset.sum_eq_single p]
      · have hrew :
            (fun g ↦
              ((2 : ℂ) * matrixCoeffEntry (models σ₂) p.1 p.2 g) *
                starRingEnd ℂ ((2 : ℂ) * matrixCoeffEntry (models σ₂) p.1 p.2 g)) =
            fun g ↦
              (4 : ℂ) * (matrixCoeffEntry (models σ₂) p.1 p.2 g *
                starRingEnd ℂ (matrixCoeffEntry (models σ₂) p.1 p.2 g)) := by
          ext g
          simp only [map_mul, Complex.conj_ofNat]
          ring
        rw [hrew, integral_const_mul,
          integral_matrixCoeffEntry_mul_star hskel σ₂ σ₂ p.1 p.2 p.1 p.2]
        simp only [↓reduceDIte, and_self, ↓reduceIte]
        have hd : ((models σ₂).dim : ℂ) = 2 := by exact_mod_cast hdim2
        rw [hd]
        norm_num
      · intro q _ hqp
        have hrew :
            (fun g ↦
              ((2 : ℂ) * matrixCoeffEntry (models σ₂) p.1 p.2 g) *
                starRingEnd ℂ ((2 : ℂ) * matrixCoeffEntry (models σ₂) q.1 q.2 g)) =
            fun g ↦
              (4 : ℂ) * (matrixCoeffEntry (models σ₂) p.1 p.2 g *
                starRingEnd ℂ (matrixCoeffEntry (models σ₂) q.1 q.2 g)) := by
          ext g
          simp only [map_mul, Complex.conj_ofNat]
          ring
        rw [hrew, integral_const_mul,
          integral_matrixCoeffEntry_mul_star hskel σ₂ σ₂ p.1 p.2 q.1 q.2]
        simp only [↓reduceDIte]
        have hne_pair : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
          rintro ⟨h1, h2⟩
          exact hqp (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_pair, mul_zero]
      · intro hp_mem
        exact absurd (Finset.mem_univ p) hp_mem
    simp_rw [hdiag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdim2]
    norm_num
  have hf2_norm_sq : ‖f₂‖ ^ 2 = 8 := by
    have hre := congrArg RCLike.re hinner_f2
    rw [inner_self_eq_norm_sq] at hre
    simpa using hre
  have hf2_eq_f : lpTwoToOne f₂ = f.toLp :=
    Lp.ext ((coeFn_lpTwoToOne f₂).trans
      ((ContinuousMap.coeFn_toLp (TauCeti.haarProb (QuaternionGroup 2)) fCont).trans
        (coeFn_continuousMapToLp 1 fCont).symm))
  refine ⟨fun _ ↦ zero_lt_one, hsum_κ, hκ_le, f, f₂, hf2_eq_f, hf_norm, hf_norm_sq, hf2_norm_sq,
    hsob_eq, ?_⟩
  intro hle
  rw [hf_norm_sq, hf2_norm_sq] at hle
  linarith

/-- Explicit counterexample to the claimed Sobolev-to-Barron norm inequality
`‖f‖_{𝔅^t_γ} ≤ √κ ‖f‖_{H^s_γ}` in Theorem 3.9 (Subsection 3.3, lines 412--423,
`arXiv:2512.12382v4`) on the non-abelian compact group `G = QuaternionGroup 2` (`Q₈`) with
`A = ℂ`, `γ ≡ 1 > 0`, `s = 0`, and `t = 1`, stated directly on the actual `SobolevSpace` and
`SpectralBarronSpace` structures: `κ ≤ 12`, `fSob ∈ H^0_γ(Q₈, ℂ)` with `‖fSob‖ = √8`, and its
image `fBar ∈ 𝔅^1_γ(Q₈, ℂ)` with `lpTwoToOne fSob.toLp = fBar.toLp` and `‖fBar‖ = 8 √2`,
refuting `‖fBar‖ ≤ √κ ‖fSob‖`. -/
theorem counterexample_sobolev_to_barron_embedding :
    let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := QuaternionGroup 2)
    let γ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) → ℝ := fun _ ↦ 1
    let κ : ℝ :=
      ∑' σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0)
    (∀ σ, 0 < γ σ) ∧
      Summable (fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
          ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0)) ∧
      κ ≤ 12 ∧
      ∃ (fSob : SobolevSpace models γ 0 ℂ) (fBar : SpectralBarronSpace models γ 1 ℂ),
        lpTwoToOne fSob.toLp = fBar.toLp ∧
        ‖fBar‖ = 8 * Real.sqrt 2 ∧
        ‖fSob‖ = Real.sqrt 8 ∧
        ¬ (‖fBar‖ ≤ Real.sqrt κ * ‖fSob‖) := by
  classical
  intro models γ κ
  obtain ⟨_, hsum_κ, hκ_le, _⟩ := counterexample_sobolev_to_barron_norm
  have hskel := TauCeti.isIrrepSkeleton_model (𝕜 := ℂ) (G := QuaternionGroup 2)
  obtain ⟨σ₂, hdim2⟩ := exists_q8_irrepClass_dim_two
  let S₂ : Finset (Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
      Fin (models σ).dim × Fin (models σ).dim) :=
    Finset.univ.image fun p : Fin (models σ₂).dim × Fin (models σ₂).dim ↦ ⟨σ₂, p⟩
  let φ₀ : CoeffFamily models ℂ := fun σ _ _ ↦ if σ = σ₂ then 1 else 0
  have hne_of_not_mem : ∀ {σ j i},
      (⟨σ, j, i⟩ : Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
        Fin (models σ).dim × Fin (models σ).dim) ∉ S₂ → σ ≠ σ₂ := by
    rintro σ j i hx rfl
    exact hx (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
  have hsum_φ₀ : MemAssiamouaSpace models 1 (sesqOfCoeffFamily models ℂ φ₀) :=
    memAssiamoua_sesqOfCoeffFamily_of_support_single σ₂ φ₀ fun _ _ _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
  let φ : AssiamouaSpace models 1 ℂ := ⟨sesqOfCoeffFamily models ℂ φ₀, hsum_φ₀⟩
  let fCont : C(QuaternionGroup 2, ℂ) := fourierSynthesisCont φ
  let f₁ : MeasureTheory.Lp ℂ 1 (TauCeti.haarProb (QuaternionGroup 2)) :=
    continuousMapToLp 1 fCont
  let f₂ : MeasureTheory.Lp ℂ 2 (TauCeti.haarProb (QuaternionGroup 2)) :=
    continuousMapToLp 2 fCont
  have hf_lp1 : lpTwoToOne f₂ = f₁ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpTwoToOne f₂,
      coeFn_continuousMapToLp 2 fCont, coeFn_continuousMapToLp 1 fCont] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hf_coeff : ∀ σ j i, fourierCoeffBasis f₁ (models σ) j i = φ₀ σ j i := fun σ j i ↦ by
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel φ σ j i]
    exact sesqOfCoeffFamily_apply_basis models ℂ φ₀ σ i j
  have hf_memSob : MemSobolevSpace models γ 0 f₂ := by
    rw [memSobolevSpace_iff_summable]
    exact summable_of_ne_finset_zero (s := S₂) fun ⟨σ, j, i⟩ hx ↦ by
      simp [hf_lp1, hf_coeff, φ₀,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hne_of_not_mem hx)]
  have hf_memBar : MemSpectralBarronSpace models γ 1 f₁ := by
    rw [memSpectralBarronSpace_iff_summable]
    refine (((memAssiamouaSpace_one_iff_summable _).mp hsum_φ₀).mul_left (Real.sqrt 2)).congr
      fun x ↦ ?_
    have hw : barronWeight γ 1 x.1 = Real.sqrt 2 := by
      simp only [barronWeight_def, γ]; norm_num [Real.sqrt_eq_rpow]
    rw [sesqOfCoeffFamily_apply_basis, hw, hf_coeff]
    ring
  let fSob : SobolevSpace models γ 0 ℂ := ⟨f₂, hf_memSob⟩
  let fBar : SpectralBarronSpace models γ 1 ℂ := ⟨f₁, hf_memBar⟩
  have hbar_norm : ‖fBar‖ = 8 * Real.sqrt 2 := by
    rw [SpectralBarronSpace.norm_eq_tsum, tsum_eq_sum (s := S₂)]
    · rw [Finset.sum_image (fun p _ q _ h ↦ by injection h with _ hp)]
      have hterm : ∀ p : Fin (models σ₂).dim × Fin (models σ₂).dim,
          ((models σ₂).dim : ℝ) * barronWeight γ 1 σ₂ *
            ‖fourierCoeffBasis fBar.toLp (models σ₂) p.1 p.2‖ = 2 * Real.sqrt 2 := fun p ↦ by
        have hw : barronWeight γ 1 σ₂ = Real.sqrt 2 := by
          simp only [barronWeight_def, γ]; norm_num [Real.sqrt_eq_rpow]
        have hd : ((models σ₂).dim : ℝ) = 2 := by exact_mod_cast hdim2
        simp [fBar, hf_coeff, φ₀, hw, hd]
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, hdim2]
      norm_num; ring
    · intro ⟨σ, j, i⟩ hx
      have hfb : fourierCoeffBasis fBar.toLp (models σ) j i = 0 := by
        simpa [fBar, hf_coeff, φ₀] using hne_of_not_mem hx
      rw [hfb, norm_zero, mul_zero]
  have hsob_sq : ‖fSob‖ ^ 2 = 8 := by
    rw [SobolevSpace.norm_sq_eq_tsum, tsum_eq_sum (s := S₂)]
    · rw [Finset.sum_image (fun p _ q _ h ↦ by injection h with _ hp)]
      have hterm : ∀ p : Fin (models σ₂).dim × Fin (models σ₂).dim,
          ((models σ₂).dim : ℝ) * (1 + γ σ₂ ^ 2) ^ (0 : ℝ) *
            ‖fourierCoeffBasis (lpTwoToOne fSob.toLp) (models σ₂) p.1 p.2‖ ^ 2 = 2 := fun p ↦ by
        have hd : ((models σ₂).dim : ℝ) = 2 := by exact_mod_cast hdim2
        simp [fSob, hf_lp1, hf_coeff, φ₀, hd]
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, hdim2]
      norm_num
    · intro ⟨σ, j, i⟩ hx
      have hfb : fourierCoeffBasis (lpTwoToOne fSob.toLp) (models σ) j i = 0 := by
        simpa [fSob, hf_lp1, hf_coeff, φ₀] using hne_of_not_mem hx
      rw [hfb, norm_zero]; norm_num
  have hsob_norm : ‖fSob‖ = Real.sqrt 8 := by
    rw [← Real.sqrt_sq (SobolevSpace.norm_nonneg' fSob), hsob_sq]
  refine ⟨fun _ ↦ zero_lt_one, hsum_κ, hκ_le, fSob, fBar, hf_lp1, hbar_norm, hsob_norm, ?_⟩
  intro hle
  have hκ0 : 0 ≤ κ := tsum_nonneg fun σ ↦ by positivity
  have hsq : ‖fBar‖ ^ 2 ≤ (Real.sqrt κ * ‖fSob‖) ^ 2 :=
    pow_le_pow_left₀ (SpectralBarronSpace.norm_nonneg' fBar) hle 2
  have hbar_sq : ‖fBar‖ ^ 2 = 128 := by
    rw [hbar_norm, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, Real.sq_sqrt hκ0, hbar_sq, hsob_sq] at hsq
  linarith

/-- **Counterexample 2: Eq. (17) (Subsection 3.2, line 354, `arXiv:2512.12382v4`)**: on the
non-abelian compact group `G = QuaternionGroup 2` (`Q₈`) with `A = ℂ`, at the two-dimensional
representation class `σ₂` (`d_{σ₂} = 2`), choosing `f` with `f̂_{0,1}(σ₂) = 1` (and all other
entries `0`) and `g` with `ĝ_{1,0}(σ₂) = 1` (and all other entries `0`), the true matrix-product
formula gives `(f * g)^_{0,0}(σ₂) = ∑_k f̂_{0,k}(σ₂) ĝ_{k,0}(σ₂) = 1`, whereas the transposed
index order `∑_k f̂_{k,0}(σ₂) ĝ_{0,k}(σ₂)` written in Eq. (17) evaluates to `0`. -/
theorem counterexample_convolution_fourierCoeff_index_order :
    let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := QuaternionGroup 2)
    ∃ (σ₂ : TauCeti.IrrepClass ℂ (QuaternionGroup 2))
      (j₀ i₀ : Fin (models σ₂).dim)
      (f g : MeasureTheory.Lp ℂ 1 (TauCeti.haarProb (QuaternionGroup 2))),
      (models σ₂).dim = 2 ∧
      fourierCoeffBasis (convLp f g) (models σ₂) j₀ i₀ = 1 ∧
      (∑ k : Fin (models σ₂).dim,
        fourierCoeffBasis f (models σ₂) k i₀ *
          fourierCoeffBasis g (models σ₂) j₀ k) = 0 ∧
      fourierCoeffBasis (convLp f g) (models σ₂) j₀ i₀ ≠
        ∑ k : Fin (models σ₂).dim,
          fourierCoeffBasis f (models σ₂) k i₀ *
            fourierCoeffBasis g (models σ₂) j₀ k := by
  classical
  intro models
  have hskel := TauCeti.isIrrepSkeleton_model (𝕜 := ℂ) (G := QuaternionGroup 2)
  obtain ⟨σ₂, hdim2⟩ := exists_q8_irrepClass_dim_two
  have hd2 : (models σ₂).dim = 2 := hdim2
  let e0 : Fin (models σ₂).dim := ⟨0, by omega⟩
  let e1 : Fin (models σ₂).dim := ⟨1, by omega⟩
  let φf₀ : CoeffFamily models ℂ :=
    fun σ j i ↦ if σ = σ₂ ∧ j.val = 0 ∧ i.val = 1 then 1 else 0
  let φg₀ : CoeffFamily models ℂ :=
    fun σ j i ↦ if σ = σ₂ ∧ j.val = 1 ∧ i.val = 0 then 1 else 0
  have hsum_f : MemAssiamouaSpace models 1 (sesqOfCoeffFamily models ℂ φf₀) :=
    memAssiamoua_sesqOfCoeffFamily_of_support_single σ₂ φf₀ fun _ _ _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
  have hsum_g : MemAssiamouaSpace models 1 (sesqOfCoeffFamily models ℂ φg₀) :=
    memAssiamoua_sesqOfCoeffFamily_of_support_single σ₂ φg₀ fun _ _ _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
  let φf : AssiamouaSpace models 1 ℂ := ⟨sesqOfCoeffFamily models ℂ φf₀, hsum_f⟩
  let φg : AssiamouaSpace models 1 ℂ := ⟨sesqOfCoeffFamily models ℂ φg₀, hsum_g⟩
  let f : MeasureTheory.Lp ℂ 1 (TauCeti.haarProb (QuaternionGroup 2)) :=
    continuousMapToLp 1 (fourierSynthesisCont φf)
  let g : MeasureTheory.Lp ℂ 1 (TauCeti.haarProb (QuaternionGroup 2)) :=
    continuousMapToLp 1 (fourierSynthesisCont φg)
  have hf_coeff : ∀ j i, fourierCoeffBasis f (models σ₂) j i = φf₀ σ₂ j i := fun j i ↦ by
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel φf σ₂ j i]
    exact sesqOfCoeffFamily_apply_basis models ℂ φf₀ σ₂ i j
  have hg_coeff : ∀ j i, fourierCoeffBasis g (models σ₂) j i = φg₀ σ₂ j i := fun j i ↦ by
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel φg σ₂ j i]
    exact sesqOfCoeffFamily_apply_basis models ℂ φg₀ σ₂ i j
  have hlhs : fourierCoeffBasis (convLp f g) (models σ₂) e0 e0 = 1 := by
    rw [fourierCoeffBasis_convLp, Finset.sum_eq_single e1]
    · rw [hf_coeff, hg_coeff]
      dsimp only [φf₀, φg₀, e0, e1]
      simp
    · intro k _ hk
      rw [hf_coeff]
      dsimp only [φf₀, e0]
      have hk1 : k.val ≠ 1 := fun hval ↦ hk (Fin.ext hval)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hk1, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ e1) hmem
  have hrhs :
      (∑ k : Fin (models σ₂).dim,
        fourierCoeffBasis f (models σ₂) k e0 *
          fourierCoeffBasis g (models σ₂) e0 k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hf_coeff, hg_coeff]
    dsimp only [φf₀, φg₀, e0]
    by_cases hk1 : k.val = 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
    · simp
  refine ⟨σ₂, e0, e0, f, g, hd2, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact one_ne_zero

/-- **Standing-hypothesis non-vacuity witness**: on the compact Hausdorff group
`G = QuaternionGroup 2` (`Q₈`) with `A = ℂ`, strictly positive spectral weight `γ ≡ 1 > 0`, and
orders `s = 0 < t = 1`, the Sobolev-to-Barron summability condition `κ₃ < ∞` holds and there
exists a non-zero element `f ∈ H^0_γ(Q₈, ℂ)` whose image in `𝔅^1_γ(Q₈, ℂ)` has strictly positive
norm (`‖f‖_{𝔅^1_γ} = 8 √2 > 0`). -/
theorem nonvacuity_spectralBarron_and_sobolev :
    let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := QuaternionGroup 2)
    let γ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) → ℝ := fun _ ↦ 1
    (∀ σ, 0 < γ σ) ∧
      ∃ (hκ₃ : Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
          ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0))
        (f : SobolevSpace models γ 0 ℂ),
        f.toLp ≠ 0 ∧
        0 < ‖f‖ ∧
        0 < ‖SobolevSpace.toSpectralBarron hκ₃ f‖ := by
  classical
  intro models γ
  have hskel := TauCeti.isIrrepSkeleton_model (𝕜 := ℂ) (G := QuaternionGroup 2)
  obtain ⟨σ₂, hdim2⟩ := exists_q8_irrepClass_dim_two
  have hd2 : (models σ₂).dim = 2 := hdim2
  let e0 : Fin (models σ₂).dim := ⟨0, by omega⟩
  obtain ⟨hsum_sq, htsum_sq⟩ := q8_tsum_dim_sq_le_eight
  have hdim_le : ∀ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
      ((models σ).dim : ℝ) ≤ Real.sqrt 8 := by
    intro σ
    have hle_tsum : ((models σ).dim : ℝ) ^ 2 ≤
        ∑' τ : TauCeti.IrrepClass ℂ (QuaternionGroup 2), ((models τ).dim : ℝ) ^ 2 :=
      hsum_sq.le_tsum σ (fun _ _ ↦ sq_nonneg _)
    have hsq8 : ((models σ).dim : ℝ) ^ 2 ≤ 8 := hle_tsum.trans htsum_sq
    calc
      ((models σ).dim : ℝ) = Real.sqrt (((models σ).dim : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt 8 := Real.sqrt_le_sqrt hsq8
  have hsum_dim : Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
      ((models σ).dim : ℝ) := by
    refine hsum_sq.of_nonneg_of_le (fun _ ↦ Nat.cast_nonneg _) fun σ ↦ ?_
    have hd1 : (1 : ℝ) ≤ (models σ).dim := by exact_mod_cast (models σ).dim_pos
    nlinarith
  have hsum_κ : Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
      ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0) := by
    have heq : (fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0)) =
        fun σ ↦ 2 * ((models σ).dim : ℝ) := by
      ext σ
      simp only [γ]
      norm_num
      ring
    rw [heq]
    exact hsum_dim.mul_left 2
  have hκ₃ : Summable fun σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2) ↦
      ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ ((1 : ℝ) - 0) :=
    SobolevSpace.summable_dim_cube_of_dim_le (Real.sqrt_nonneg 8) hdim_le hsum_κ
  let S₂ : Finset (Σ σ : TauCeti.IrrepClass ℂ (QuaternionGroup 2),
      Fin (models σ).dim × Fin (models σ).dim) :=
    Finset.univ.image fun p : Fin (models σ₂).dim × Fin (models σ₂).dim ↦ ⟨σ₂, p⟩
  let φ₀ : CoeffFamily models ℂ := fun σ _ _ ↦ if σ = σ₂ then 1 else 0
  have hsum_φ₀ : MemAssiamouaSpace models 1 (sesqOfCoeffFamily models ℂ φ₀) :=
    memAssiamoua_sesqOfCoeffFamily_of_support_single σ₂ φ₀ fun _ _ _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
  let φ : AssiamouaSpace models 1 ℂ := ⟨sesqOfCoeffFamily models ℂ φ₀, hsum_φ₀⟩
  let fCont : C(QuaternionGroup 2, ℂ) := fourierSynthesisCont φ
  let f₂ : MeasureTheory.Lp ℂ 2 (TauCeti.haarProb (QuaternionGroup 2)) :=
    continuousMapToLp 2 fCont
  have hf_coe : (lpTwoToOne f₂ : QuaternionGroup 2 → ℂ) =ᵐ[TauCeti.haarProb (QuaternionGroup 2)]
      (continuousMapToLp 1 fCont : QuaternionGroup 2 → ℂ) := by
    filter_upwards [coeFn_lpTwoToOne f₂,
      coeFn_continuousMapToLp 2 fCont, coeFn_continuousMapToLp 1 fCont] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hf_lp1 : lpTwoToOne f₂ = continuousMapToLp 1 fCont :=
    Lp.ext hf_coe
  have hf_coeff : ∀ σ j i,
      fourierCoeffBasis (lpTwoToOne f₂) (models σ) j i = φ₀ σ j i := by
    intro σ j i
    rw [hf_lp1, fourierCoeffBasis_toLp_fourierSynthesisCont hskel φ σ j i]
    exact sesqOfCoeffFamily_apply_basis models ℂ φ₀ σ i j
  have hf_mem : MemSobolevSpace models γ 0 f₂ := by
    rw [memSobolevSpace_iff_summable]
    refine summable_of_ne_finset_zero (s := S₂) fun ⟨σ, j, i⟩ hx ↦ ?_
    have hne : σ ≠ σ₂ := by
      rintro rfl
      exact hx (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
    simp only [hf_coeff, φ₀, ite_eq_right_iff.mpr fun h ↦ absurd h hne, norm_zero]
    norm_num
  let f : SobolevSpace models γ 0 ℂ := ⟨f₂, hf_mem⟩
  have hf_ne : f.toLp ≠ 0 := by
    intro h0
    have hc := fourierCoeffBasis_zero (G := QuaternionGroup 2) (A := ℂ) (models σ₂) e0 e0
    have h1 : fourierCoeffBasis (lpTwoToOne f₂) (models σ₂) e0 e0 = 1 := by
      rw [hf_coeff]
      dsimp only [φ₀]
      simp
    have h2 : lpTwoToOne f₂ = 0 := by
      change lpTwoToOne f.toLp = 0
      rw [h0, lpTwoToOne_zero]
    rw [h2, hc] at h1
    exact zero_ne_one h1
  have hfact : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  refine ⟨fun _ ↦ zero_lt_one, hκ₃, f, hf_ne, ?_, ?_⟩
  · exact norm_pos_iff.mpr fun h0 ↦ hf_ne (congrArg SobolevSpace.toLp h0)
  · refine norm_pos_iff.mpr fun h0 ↦ hf_ne ?_
    have hlp0 : lpTwoToOne f₂ = 0 := by
      have h := congrArg SpectralBarronSpace.toLp h0
      rw [SobolevSpace.toLp_toSpectralBarron] at h
      exact h
    have hc := fourierCoeffBasis_zero (G := QuaternionGroup 2) (A := ℂ) (models σ₂) e0 e0
    have h1 : fourierCoeffBasis (lpTwoToOne f₂) (models σ₂) e0 e0 = 1 := by
      rw [hf_coeff]
      dsimp only [φ₀]
      simp
    rw [hlp0, hc] at h1
    exact absurd h1 zero_ne_one

end CounterexampleTwo

end Papers.arxiv_2512_12382
