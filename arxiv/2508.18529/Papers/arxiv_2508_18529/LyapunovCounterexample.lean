module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2508_18529.RotationModel

import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Circle.AddCircle

/-!
# Mahler-Measure Formula, Regime Realizations, and Counterexamples for Torus Log-Products

This module establishes the explicit Mahler-measure space-average formula for two-node irrational
rotations, realizes all dynamical sign regimes of `lyapunovExponent` on a single infinite connected
monothetic subgroup, and constructs two counterexamples on canonical torus carriers:

1. **Two-node irrational Mahler-measure formula and regime realizations**: for $x = (0, 1)$ and
   irrational $b$, $H = \overline{\langle u \rangle} \subseteq (S^1)^2$ is homeomorphic to
   $\mathbb{T}^1$ (hence connected and infinite), its Haar probability coincides with the
   pushforward of volume from $\mathbb{T}^1$, and $C(\xi) = \log \max(\lVert a \rVert, \lVert d
   \rVert)$ for $c = (a, d)$. At $b = \sqrt{2}$, explicit coefficients realize zero-free
   observables with $C(0) > 0$, $C(0) < 0$, and $C(0) = 0$, plus a singular integrable observable
   with $C(0) = 0$.
2. **Disconnected monothetic subgroup zero-locus counterexample**: for $x = (0, 1/2)$, $b = 1$,
   and $c = (1, 1)$, $H = \{(1, 1), (1, -1)\}$ is disconnected and $h_1 + h_2$ is nonzero at
   $(1, 1)$ yet vanishes on $\{(1, -1)\}$ of Haar probability $1/2$.
3. **Liouville nonvanishing-orbit counterexample**: for an explicit Liouville-type irrational
   $b = 2\beta$, $\xi = -\beta$, $x = (0, 1)$, and $c = (2, -2)$, $p(\xi + j b) \neq 0$ for all
   $j \in \mathbb{Z}$ and $C(\xi) = \log 2 > 0$, yet empirical Birkhoff averages diverge to
   $-\infty$ along a strictly increasing subsequence.

## Main declarations

* `Papers.«arxiv-2508.18529».connectedSpace_closedZpowers_pair_zero_one_of_irrational`,
  `Papers.«arxiv-2508.18529».infinite_closedZpowers_pair_zero_one_of_irrational`,
  `Papers.«arxiv-2508.18529».lyapunovExponent_pair_zero_one_of_irrational`,
  `Papers.«arxiv-2508.18529».exists_connected_infinite_lyapunov_regimes`.
* `Papers.«arxiv-2508.18529».exists_disconnected_closedZpowers_zeroSet_pos_measure`,
  `Papers.«arxiv-2508.18529».exists_liouville_orbit_counterexample`.

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, 2025-12-13, Sections 2--3.1,
  lines 158--231): `\label{eq:C-def}`, zero-locus remark (lines 158--160), `\label{eq:Lyapunov}`
  (lines 183--190), and Section 3.1 lower-bound passage (lines 200--213).

## Formalization notes

* Zero-locus nullity on disconnected $H$ (`hrt.tex`, lines 158--160): witnessed false without
  connectedness or full-orbit nonvanishing by
  `exists_disconnected_closedZpowers_zeroSet_pos_measure`.
* Unconditional pointwise convergence along the identity orbit in `\label{eq:Lyapunov}` and
  Section 3.1 (`hrt.tex`, lines 183--190, 200--213): witnessed false for singular $L^1$
  observables by `exists_liouville_orbit_counterexample`, where $I \notin \mathrm{birkhoffConvSet}$
  despite $H$ being connected and infinite, $p(\xi + j b) \neq 0$ on $\mathbb{Z}$, and
  $C(\xi) = \log 2 > 0$.
-/

public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2508_18529

/-! ### Irrational two-node Mahler-measure formula and regime realizations -/

section IrrationalPairFormula

private lemma addOrderOf_coe_neg_eq_zero_of_irrational {b : ℝ} (hb : Irrational b) :
    addOrderOf ((-b : ℝ) : UnitAddCircle) = 0 := by
  rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨m, hm_pos, hm_zero⟩
  have hcast : (((m : ℝ) * (-b) : ℝ) : UnitAddCircle) = 0 := by simpa [nsmul_eq_mul] using hm_zero
  rw [AddCircle.coe_eq_zero_iff] at hcast
  obtain ⟨z, hz⟩ := hcast
  have hzb : (z : ℝ) = -(m : ℝ) * b := by simpa [zsmul_eq_mul] using hz
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let q : ℚ := (-z : ℚ) / (m : ℚ)
  have hrat : (q : ℝ) = b := by simp only [q]; push_cast; field_simp [hm_ne]; linarith
  exact hb ⟨q, hrat⟩

private lemma fst_eq_one_of_mem_closedZpowers_pair_zero_one (b : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) : h.1 0 = 1 := by
  let u := rotationGenerator ![(0 : ℝ), 1] b
  have hu0 : u 0 = 1 := by ext; simp [u]
  have hzpow : (Subgroup.zpowers u : Set (Fin 2 → Circle)) ⊆ {z | z 0 = 1} := by
    rintro z ⟨m, rfl⟩; simp [hu0]
  let z : Fin 2 → Circle := h.1
  have hmem : z ∈ (TauCeti.closedZpowers u : Set (Fin 2 → Circle)) := h.2
  rw [TauCeti.closedZpowers_def] at hmem
  exact closure_minimal hzpow (isClosed_eq (continuous_apply 0) continuous_const) hmem

private lemma pair_one_toCircle_mem_closedZpowers_of_irrational {b : ℝ} (hb : Irrational b)
    (t : UnitAddCircle) :
    ![(1 : Circle), AddCircle.toCircle t] ∈
      TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b) := by
  let u := rotationGenerator ![(0 : ℝ), 1] b
  let α : UnitAddCircle := ((-b : ℝ) : UnitAddCircle)
  have hstrict : IsStrictlyErgodic (α + ·) :=
    AddCircle.isStrictlyErgodic_add_left_iff.mpr (addOrderOf_coe_neg_eq_zero_of_irrational hb)
  obtain ⟨_, ⟨_, hmin⟩, _⟩ := isStrictlyErgodic_iff_forall_isClosed.mp hstrict
  let K : Set UnitAddCircle :=
    {s | ![(1 : Circle), AddCircle.toCircle s] ∈ (TauCeti.closedZpowers u : Set (Fin 2 → Circle))}
  have hcont : Continuous (fun s : UnitAddCircle ↦ ![(1 : Circle), AddCircle.toCircle s]) :=
    continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, AddCircle.continuous_toCircle⟩)
  have hK_ne : K.Nonempty := ⟨0, by
    have hone : ![(1 : Circle), AddCircle.toCircle (0 : UnitAddCircle)] = 1 :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, by simp⟩)
    change ![(1 : Circle), AddCircle.toCircle (0 : UnitAddCircle)] ∈ TauCeti.closedZpowers u
    rw [hone]; exact Subgroup.one_mem _⟩
  have hu_eq : u = ![(1 : Circle), AddCircle.toCircle α] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, Subtype.ext ?_⟩)
    · ext; simp [u]
    · simp only [u, coe_rotationGenerator_apply, Matrix.cons_val_one, Matrix.cons_val_zero, α]
      rw [← fourier_one, fourier_coe_apply]; congr 1; push_cast; ring
  have hK_maps : Set.MapsTo (α + ·) K K := fun s hs ↦ by
    change ![(1 : Circle), AddCircle.toCircle (α + s)] ∈ TauCeti.closedZpowers u
    have hmul : ![(1 : Circle), AddCircle.toCircle (α + s)] =
        u * ![(1 : Circle), AddCircle.toCircle s] := by
      rw [hu_eq, AddCircle.toCircle_add]
      exact funext (Fin.forall_fin_two.mpr ⟨by simp, rfl⟩)
    rw [hmul]; exact Subgroup.mul_mem _ (TauCeti.mem_closedZpowers u) hs
  have hK_univ : K = Set.univ :=
    hmin K ((TauCeti.isClosed_closedZpowers u).preimage hcont) hK_ne hK_maps
  have ht : t ∈ K := by rw [hK_univ]; trivial
  exact ht

private lemma homeomorphCircle_symm_toCircle (t : UnitAddCircle) :
    (AddCircle.homeomorphCircle one_ne_zero).symm (AddCircle.toCircle t) = t := by
  let e := TauCeti.unitAddTorusEquivPiCircle (ι := Fin 1)
  have h1 : AddCircle.toCircle t = (e (fun _ ↦ t)).toMul 0 :=
    (TauCeti.toMul_unitAddTorusEquivPiCircle_apply (fun _ ↦ t) 0).symm
  rw [h1, ← TauCeti.unitAddTorusEquivPiCircle_symm_apply]
  exact congrFun (e.symm_apply_apply (fun _ ↦ t)) 0

private lemma toCircle_homeomorphCircle_symm (z : Circle) :
    AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm z) = z := by
  let e := TauCeti.unitAddTorusEquivPiCircle (ι := Fin 1)
  have h1 : (AddCircle.homeomorphCircle one_ne_zero).symm z =
      e.symm (Additive.ofMul (fun _ ↦ z)) 0 :=
    (TauCeti.unitAddTorusEquivPiCircle_symm_apply (fun _ ↦ z) 0).symm
  rw [h1, ← TauCeti.toMul_unitAddTorusEquivPiCircle_apply, e.apply_symm_apply]; rfl

private def homeomorphPairZeroOne {b : ℝ} (hb : Irrational b) :
    UnitAddTorus (Fin 1) ≃ₜ TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b) where
  toFun θ := ⟨![(1 : Circle), AddCircle.toCircle (θ 0)],
    pair_one_toCircle_mem_closedZpowers_of_irrational hb (θ 0)⟩
  invFun h := fun _ ↦ (AddCircle.homeomorphCircle one_ne_zero).symm (h.1 1)
  left_inv θ := funext fun i ↦ Subsingleton.elim i 0 ▸ homeomorphCircle_symm_toCircle (θ 0)
  right_inv h := Subtype.ext <| funext <| Fin.forall_fin_two.mpr
    ⟨(fst_eq_one_of_mem_closedZpowers_pair_zero_one b h).symm,
      toCircle_homeomorphCircle_symm (h.1 1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_const
    · exact AddCircle.continuous_toCircle.comp (continuous_apply 0)
  continuous_invFun := continuous_pi fun _ ↦
    (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      ((continuous_apply 1).comp continuous_subtype_val)

@[simp]
private lemma coe_homeomorphPairZeroOne_apply {b : ℝ} (hb : Irrational b)
    (θ : UnitAddTorus (Fin 1)) :
    (homeomorphPairZeroOne hb θ).1 = ![(1 : Circle), AddCircle.toCircle (θ 0)] := rfl

private lemma semiconj_homeomorphPairZeroOne {b : ℝ} (hb : Irrational b) :
    Semiconj (homeomorphPairZeroOne hb)
      ((fun _ : Fin 1 ↦ ((-b : ℝ) : UnitAddCircle)) + ·)
      (monotheticRotation (rotationGenerator ![(0 : ℝ), 1] b)) := fun θ ↦ by
  apply Subtype.ext
  refine funext (Fin.forall_fin_two.mpr ⟨?_, Subtype.ext ?_⟩)
  · ext; simp [monotheticRotation_apply]
  · simp only [coe_homeomorphPairZeroOne_apply, Pi.add_apply, AddCircle.toCircle_add,
      Matrix.cons_val_one, Matrix.cons_val_zero, monotheticRotation_apply, Subgroup.coe_mul,
      Pi.mul_apply, coe_rotationGenerator_apply, Circle.coe_mul]
    congr 1; rw [← fourier_one, fourier_coe_apply]; congr 1; push_cast; ring

private lemma map_volume_homeomorphPairZeroOne {b : ℝ} (hb : Irrational b) :
    (volume : Measure (UnitAddTorus (Fin 1))).map (homeomorphPairZeroOne hb) =
      TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) := by
  let ψ := homeomorphPairZeroOne hb
  let α : UnitAddTorus (Fin 1) := fun _ ↦ ((-b : ℝ) : UnitAddCircle)
  let u := rotationGenerator ![(0 : ℝ), 1] b
  have hprob : IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin 1))).map ψ) :=
    (Measure.isProbabilityMeasure_map_iff ψ.continuous.aemeasurable).mpr inferInstance
  have hmp_torus := measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin 1))) α
  have hmp_rot : MeasurePreserving (monotheticRotation u)
      ((volume : Measure (UnitAddTorus (Fin 1))).map ψ)
      ((volume : Measure (UnitAddTorus (Fin 1))).map ψ) := by
    refine ⟨(continuous_monotheticRotation u).measurable, ?_⟩
    rw [Measure.map_map (continuous_monotheticRotation u).measurable ψ.continuous.measurable]
    have hcomp : monotheticRotation u ∘ ψ = ψ ∘ (α + ·) :=
      funext fun θ ↦ (semiconj_homeomorphPairZeroOne hb θ).symm
    rw [hcomp, ← Measure.map_map ψ.continuous.measurable (measurable_const_add α),
      hmp_torus.map_eq]
  exact ((isUniquelyErgodic_monotheticRotation u).eq_uniqueErgodicMeasure hmp_rot hprob).trans
    (uniqueErgodicMeasure_monotheticRotation u)

/-- For two translation nodes `(0, 1)` and irrational frequency `b`, the compact monothetic
subgroup `TauCeti.closedZpowers (rotationGenerator ![0, 1] b)` is connected. -/
theorem connectedSpace_closedZpowers_pair_zero_one_of_irrational {b : ℝ} (hb : Irrational b) :
    ConnectedSpace (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) := by
  let f : ℝ → TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b) :=
    fun t ↦ homeomorphPairZeroOne hb (fun _ ↦ (t : UnitAddCircle))
  have hf_cont : Continuous f :=
    (homeomorphPairZeroOne hb).continuous.comp (continuous_pi fun _ ↦ continuous_quotient_mk')
  have hf_surj : Surjective f := fun h ↦ by
    obtain ⟨θ, rfl⟩ := (homeomorphPairZeroOne hb).surjective h
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (θ 0)
    exact ⟨t, congrArg (homeomorphPairZeroOne hb) (funext fun i ↦ Subsingleton.elim i 0 ▸ ht)⟩
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := inferInstance }
  rw [← hf_surj.range_eq, ← Set.image_univ]
  exact isPreconnected_univ.image f hf_cont.continuousOn

/-- For two translation nodes `(0, 1)` and irrational frequency `b`, the compact monothetic
subgroup `TauCeti.closedZpowers (rotationGenerator ![0, 1] b)` is infinite. -/
theorem infinite_closedZpowers_pair_zero_one_of_irrational {b : ℝ} (hb : Irrational b) :
    Infinite (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) := by
  let α : UnitAddCircle := ((-b : ℝ) : UnitAddCircle)
  have hord := addOrderOf_coe_neg_eq_zero_of_irrational hb
  have hinj_α : Injective (fun n : ℕ ↦ n • α) := fun m n hmn ↦ by
    change m • α = n • α at hmn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hadd : ((n - m) + m) • α = m • α := by rw [Nat.sub_add_cancel hlt.le, hmn]
    rw [add_nsmul] at hadd
    have hsub : (n - m) • α = 0 := add_right_cancel (hadd.trans (zero_add (m • α)).symm)
    exact (addOrderOf_eq_zero_iff.mp hord)
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, hsub⟩)
  exact Infinite.of_injective (fun n : ℕ ↦ homeomorphPairZeroOne hb (fun _ ↦ n • α))
    fun m n hmn ↦ hinj_α (congrFun ((homeomorphPairZeroOne hb).injective hmn) 0)

/-- **Two-node irrational Mahler-measure space-average formula**: for nodes `x = ![0, 1]`,
irrational modulation frequency `b`, coefficients `c = ![a, d]`, and shift `ξ`, the space average
evaluates to `Real.log (max ‖a‖ ‖d‖)`. -/
theorem lyapunovExponent_pair_zero_one_of_irrational {b : ℝ} (hb : Irrational b)
    (a d : ℂ) (ξ : ℝ) :
    lyapunovExponent ![a, d] ![(0 : ℝ), 1] b ξ = Real.log (max ‖a‖ ‖d‖) := by
  let ψ := homeomorphPairZeroOne hb
  let w : ℂ := d * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))
  let P : Polynomial ℂ := Polynomial.C w * Polynomial.X + Polynomial.C a
  let Q : MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) P
  rw [lyapunovExponent_eq_torusLinearForm, ← map_volume_homeomorphPairZeroOne hb,
    ψ.measurableEmbedding.integral_map]
  have heval (θ : UnitAddTorus (Fin 1)) :
      torusLinearForm (rotatedCoeffVec ![a, d] ![(0 : ℝ), 1] ξ) (ψ θ).1 =
        MvPolynomial.toUnitAddTorus (Fin 1) Q θ := by
    rw [torusLinearForm_apply, Fin.sum_univ_two, MvPolynomial.toUnitAddTorus_apply]
    simp only [Q, P, ψ, coe_homeomorphPairZeroOne_apply, rotatedCoeffVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, Complex.ofReal_one, Circle.coe_one, fourier_one, map_add, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.eval_C,
      MvPolynomial.eval_X, w]
    ring
  simp_rw [heval]
  rw [← MvPolynomial.logMahlerMeasure_def, MvPolynomial.logMahlerMeasure_aeval_X,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  congr 1
  by_cases hd : d = 0
  · subst hd; simp [P, w, Polynomial.mahlerMeasure_const]
  · have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
          ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hw_norm : ‖w‖ = ‖d‖ := by rw [norm_mul, hexp, mul_one]
    have hP : P.mahlerMeasure = max ‖w‖ ‖a‖ := by
      dsimp only [P]
      rw [Polynomial.mahlerMeasure_C_mul_X_add_C]
    rw [hP, hw_norm, max_comm]

private lemma torusLinearForm_pair_zero_ne_zero_of_norm_gt {a d : ℂ} (hgt : ‖d‖ < ‖a‖)
    (z : Fin 2 → Circle) :
    torusLinearForm (rotatedCoeffVec ![a, d] ![(0 : ℝ), 1] 0) z ≠ 0 := fun hz ↦ by
  have hsum : a * (z 0 : ℂ) + d * (z 1 : ℂ) = 0 := by
    simpa [torusLinearForm_apply, Fin.sum_univ_two, rotatedCoeffVec_apply] using hz
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hsum)
  simp only [norm_neg, norm_mul, Circle.norm_coe, mul_one] at hnorm
  linarith

/-- On the single infinite connected monothetic subgroup generated by nodes `![0, 1]` and
irrational frequency `Real.sqrt 2`, explicit coefficient pairs at `ξ = 0` realize zero-free
continuous observables with strictly positive, strictly negative, and zero space averages, together
with a logarithmically singular observable of zero space average. -/
theorem exists_connected_infinite_lyapunov_regimes :
    ConnectedSpace (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2))) ∧
    Infinite (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2))) ∧
    ((∀ h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2)),
        torusLinearForm (rotatedCoeffVec ![(3 : ℂ), 1] ![(0 : ℝ), 1] 0) h.1 ≠ 0) ∧
      0 < lyapunovExponent ![(3 : ℂ), 1] ![(0 : ℝ), 1] (Real.sqrt 2) 0) ∧
    ((∀ h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2)),
        torusLinearForm (rotatedCoeffVec ![(1 / 3 : ℂ), 1 / 6] ![(0 : ℝ), 1] 0) h.1 ≠ 0) ∧
      lyapunovExponent ![(1 / 3 : ℂ), 1 / 6] ![(0 : ℝ), 1] (Real.sqrt 2) 0 < 0) ∧
    ((∀ h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2)),
        torusLinearForm (rotatedCoeffVec ![(1 : ℂ), 1 / 2] ![(0 : ℝ), 1] 0) h.1 ≠ 0) ∧
      lyapunovExponent ![(1 : ℂ), 1 / 2] ![(0 : ℝ), 1] (Real.sqrt 2) 0 = 0) ∧
    ((∃ h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2)),
        torusLinearForm (rotatedCoeffVec ![(1 : ℂ), -1] ![(0 : ℝ), 1] 0) h.1 = 0) ∧
      (∃ h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] (Real.sqrt 2)),
        torusLinearForm (rotatedCoeffVec ![(1 : ℂ), -1] ![(0 : ℝ), 1] 0) h.1 ≠ 0) ∧
      lyapunovExponent ![(1 : ℂ), -1] ![(0 : ℝ), 1] (Real.sqrt 2) 0 = 0) := by
  have hb : Irrational (Real.sqrt 2) := irrational_sqrt_two
  refine ⟨connectedSpace_closedZpowers_pair_zero_one_of_irrational hb,
    infinite_closedZpowers_pair_zero_one_of_irrational hb, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h ↦ torusLinearForm_pair_zero_ne_zero_of_norm_gt (by norm_num) h.1, ?_⟩
    rw [lyapunovExponent_pair_zero_one_of_irrational hb,
      show max ‖(3 : ℂ)‖ ‖(1 : ℂ)‖ = 3 by norm_num]
    exact Real.log_pos (by norm_num)
  · refine ⟨fun h ↦ torusLinearForm_pair_zero_ne_zero_of_norm_gt (by norm_num) h.1, ?_⟩
    rw [lyapunovExponent_pair_zero_one_of_irrational hb,
      show max ‖(1 / 3 : ℂ)‖ ‖(1 / 6 : ℂ)‖ = 1 / 3 by norm_num]
    exact Real.log_neg (by norm_num) (by norm_num)
  · refine ⟨fun h ↦ torusLinearForm_pair_zero_ne_zero_of_norm_gt (by norm_num) h.1, ?_⟩
    rw [lyapunovExponent_pair_zero_one_of_irrational hb,
      show max ‖(1 : ℂ)‖ ‖(1 / 2 : ℂ)‖ = 1 by norm_num, Real.log_one]
  · refine ⟨⟨1, by simp [torusLinearForm_apply, Fin.sum_univ_two, rotatedCoeffVec_apply]⟩,
      ⟨homeomorphPairZeroOne hb (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)), ?_⟩, ?_⟩
    · have hhalf : AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) = -1 :=
        AddCircle.toCircle_half_period one_ne_zero
      simp only [coe_homeomorphPairZeroOne_apply, hhalf, torusLinearForm_apply, Fin.sum_univ_two,
        rotatedCoeffVec_apply]
      norm_num
    · rw [lyapunovExponent_pair_zero_one_of_irrational hb]; simp

end IrrationalPairFormula

/-! ### Disconnected monothetic subgroup zero-locus counterexample -/

section DisconnectedZeroLocus

private lemma rotationGenerator_pair_zero_half_one :
    rotationGenerator ![(0 : ℝ), 1 / 2] 1 = ![(1 : Circle), -1] := by
  refine funext (Fin.forall_fin_two.mpr ⟨Subtype.ext (by simp), Subtype.ext ?_⟩)
  simp only [coe_rotationGenerator_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Complex.ofReal_one, mul_one, Circle.coe_neg, Circle.coe_one]
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma eq_one_or_eq_gen_pair_zero_half_one
    (h : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1 / 2] 1)) :
    h = 1 ∨ h = ⟨rotationGenerator ![(0 : ℝ), 1 / 2] 1, TauCeti.mem_closedZpowers _⟩ := by
  let u := rotationGenerator ![(0 : ℝ), 1 / 2] 1
  have hu_sq : u ^ 2 = 1 := by
    change (rotationGenerator ![(0 : ℝ), 1 / 2] 1) ^ 2 = 1
    rw [rotationGenerator_pair_zero_half_one]
    exact funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  let S : Set (Fin 2 → Circle) := {1, u}
  have hzpow : (Subgroup.zpowers u : Set (Fin 2 → Circle)) ⊆ S := by
    rintro z ⟨m, rfl⟩; change u ^ m ∈ S
    have hm : m = 2 * (m / 2) + m % 2 := by omega
    rcases Int.emod_two_eq_zero_or_one m with hmod | hmod
    · left; rw [hm, hmod, add_zero, zpow_mul, zpow_two, ← sq, hu_sq, one_zpow]
    · right
      rw [hm, hmod, zpow_add, zpow_mul, zpow_two, ← sq, hu_sq, one_zpow, one_mul, zpow_one]; rfl
  let z : Fin 2 → Circle := h.1
  have hmem : z ∈ (TauCeti.closedZpowers u : Set (Fin 2 → Circle)) := h.2
  rw [TauCeti.closedZpowers_def] at hmem
  rcases closure_minimal hzpow (((Set.finite_singleton u).insert 1).isClosed) hmem with h1 | hu
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext hu)

/-- On the disconnected monothetic subgroup generated by `x = ![0, 1 / 2]` and `b = 1 ≠ 0`, the
trigonometric linear form associated with `c = ![1, 1]` and `ξ = 0` is nonzero at the identity yet
its zero locus in `TauCeti.closedZpowers` has normalized Haar probability measure `1 / 2`. -/
theorem exists_disconnected_closedZpowers_zeroSet_pos_measure :
    ∃ (c : Fin 2 → ℂ) (x : Fin 2 → ℝ) (b ξ : ℝ),
      b ≠ 0 ∧
      ¬ ConnectedSpace (TauCeti.closedZpowers (rotationGenerator x b)) ∧
      (∃ h : TauCeti.closedZpowers (rotationGenerator x b),
        torusLinearForm (rotatedCoeffVec c x ξ) h.1 ≠ 0) ∧
      TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
        {h | torusLinearForm (rotatedCoeffVec c x ξ) h.1 = 0} = 1 / 2 := by
  let c : Fin 2 → ℂ := ![1, 1]
  let x : Fin 2 → ℝ := ![0, 1 / 2]
  let u := rotationGenerator ![(0 : ℝ), 1 / 2] 1
  let g : TauCeti.closedZpowers u := ⟨u, TauCeti.mem_closedZpowers u⟩
  have hg_ne_one : g ≠ 1 := fun hg ↦ by
    have hval : u 1 = 1 := congrFun (congrArg Subtype.val hg) 1
    change rotationGenerator ![(0 : ℝ), 1 / 2] 1 1 = 1 at hval
    rw [rotationGenerator_pair_zero_half_one] at hval
    have hvalC := congrArg Subtype.val hval
    norm_num at hvalC
  have huniv : (Set.univ : Set (TauCeti.closedZpowers u)) = {1} ∪ {g} := by
    ext h; simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
    exact eq_one_or_eq_gen_pair_zero_half_one h
  have hnot_conn : ¬ ConnectedSpace (TauCeti.closedZpowers u) := fun hconn ↦ by
    have hclopen : IsClopen ({(1 : TauCeti.closedZpowers u)} : Set (TauCeti.closedZpowers u)) := by
      refine ⟨isClosed_singleton, isClosed_compl_iff.mp ?_⟩
      have hcompl :
          ({(1 : TauCeti.closedZpowers u)} : Set (TauCeti.closedZpowers u))ᶜ = {g} := by
        ext h
        rcases eq_one_or_eq_gen_pair_zero_half_one h with rfl | rfl
        · simp [hg_ne_one.symm]
        · change g ∉ ({1} : Set _) ↔ g ∈ ({g} : Set _); simp [hg_ne_one]
      rw [hcompl]; exact isClosed_singleton
    rcases isClopen_iff.mp hclopen with hempty | hfull
    · exact (Set.singleton_nonempty 1).ne_empty hempty
    · exact hg_ne_one (Set.mem_singleton_iff.mp (hfull.symm ▸ Set.mem_univ g))
  have hpre : monotheticRotation u ⁻¹' ({g} : Set (TauCeti.closedZpowers u)) = {1} := by
    ext h; simp [monotheticRotation_apply, g]
  have hmeas_eq :
      TauCeti.haarProb (TauCeti.closedZpowers u) {1} =
        TauCeti.haarProb (TauCeti.closedZpowers u) {g} := by
    rw [← hpre]
    exact (measurePreserving_monotheticRotation u).measure_preimage
      (measurableSet_singleton g).nullMeasurableSet
  have hsum :
      TauCeti.haarProb (TauCeti.closedZpowers u) {1} +
        TauCeti.haarProb (TauCeti.closedZpowers u) {g} = 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr hg_ne_one.symm) (measurableSet_singleton g),
      ← huniv, measure_univ]
  have hmeas_g : TauCeti.haarProb (TauCeti.closedZpowers u) {g} = 1 / 2 := by
    rw [hmeas_eq, ← two_mul] at hsum
    calc
      TauCeti.haarProb (TauCeti.closedZpowers u) {g} =
          (2 : ℝ≥0∞)⁻¹ * (2 * TauCeti.haarProb (TauCeti.closedZpowers u) {g}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = 1 / 2 := by rw [hsum, mul_one, one_div]
  have hzero_set :
      {h : TauCeti.closedZpowers u | torusLinearForm (rotatedCoeffVec c x 0) h.1 = 0} = {g} := by
    ext h
    rcases eq_one_or_eq_gen_pair_zero_half_one h with rfl | rfl
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun h0 ↦ ?_, fun h1g ↦ absurd h1g.symm hg_ne_one⟩
      simp [c, x, torusLinearForm_apply, Fin.sum_univ_two, rotatedCoeffVec_apply] at h0
    · change torusLinearForm (rotatedCoeffVec c x 0) g.1 = 0 ↔ g = g
      have hg_val : g.1 = ![(1 : Circle), -1] := rotationGenerator_pair_zero_half_one
      rw [hg_val]; simp [c, x, torusLinearForm_apply, Fin.sum_univ_two, rotatedCoeffVec_apply]
  refine ⟨c, x, 1, 0, one_ne_zero, hnot_conn, ⟨1, ?_⟩, ?_⟩
  · simp [c, x, torusLinearForm_apply, Fin.sum_univ_two, rotatedCoeffVec_apply]
  · change TauCeti.haarProb (TauCeti.closedZpowers u)
      {h | torusLinearForm (rotatedCoeffVec c x 0) h.1 = 0} = 1 / 2
    rw [hzero_set, hmeas_g]

end DisconnectedZeroLocus

/-! ### Liouville nonvanishing-orbit counterexample to unconditional empirical convergence -/

section LiouvilleCounterexample

private def liouvilleTowerExp : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 10) * 3 ^ liouvilleTowerExp k

private lemma liouvilleTowerExp_step_bound (k : ℕ) :
    liouvilleTowerExp k + (k + 9) * 3 ^ liouvilleTowerExp k ≤ liouvilleTowerExp (k + 1) := by
  have hpow : liouvilleTowerExp k ≤ 3 ^ liouvilleTowerExp k :=
    (Nat.lt_pow_self (by decide : 1 < 3)).le
  change liouvilleTowerExp k + (k + 9) * 3 ^ liouvilleTowerExp k ≤
    (k + 10) * 3 ^ liouvilleTowerExp k
  have hsplit : (k + 10) * 3 ^ liouvilleTowerExp k =
      3 ^ liouvilleTowerExp k + (k + 9) * 3 ^ liouvilleTowerExp k := by ring
  rw [hsplit]; exact Nat.add_le_add_right hpow _

private lemma strictMono_liouvilleTowerExp : StrictMono liouvilleTowerExp :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hpos : 0 < (k + 9) * 3 ^ liouvilleTowerExp k :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
    have hle := liouvilleTowerExp_step_bound k; omega

private lemma one_le_liouvilleTowerExp (k : ℕ) : 1 ≤ liouvilleTowerExp k :=
  strictMono_liouvilleTowerExp.monotone (Nat.zero_le k)

private lemma liouville_pow_mul_inv_pow (k : ℕ) :
    (3 : ℝ) ^ liouvilleTowerExp k * ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1) =
      ((3 : ℝ)⁻¹) ^ (liouvilleTowerExp (k + 1) - liouvilleTowerExp k) := by
  have hsplit : liouvilleTowerExp (k + 1) =
      liouvilleTowerExp k + (liouvilleTowerExp (k + 1) - liouvilleTowerExp k) :=
    (Nat.add_sub_of_le (strictMono_liouvilleTowerExp (Nat.lt_succ_self k)).le).symm
  conv_lhs => rw [hsplit]
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]

private noncomputable def liouvilleTerm (i : ℕ) : ℝ := ((3 : ℝ)⁻¹) ^ liouvilleTowerExp i

private lemma liouvilleTerm_pos (i : ℕ) : 0 < liouvilleTerm i := by unfold liouvilleTerm; positivity

private lemma summable_liouvilleTerm : Summable liouvilleTerm :=
  Summable.of_nonneg_of_le (fun i ↦ (liouvilleTerm_pos i).le)
    (fun i ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (strictMono_liouvilleTowerExp.id_le i))
    (summable_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num))

private noncomputable def liouvilleSlope : ℝ := ∑' i : ℕ, liouvilleTerm i

private noncomputable def liouvilleRem (k : ℕ) : ℝ := ∑' j : ℕ, liouvilleTerm (k + 1 + j)

private lemma liouvilleSlope_eq_sum_add_rem (k : ℕ) :
    liouvilleSlope = (∑ i ∈ Finset.range (k + 1), liouvilleTerm i) + liouvilleRem k := by
  simpa [liouvilleSlope, liouvilleRem, add_comm] using
    (summable_liouvilleTerm.sum_add_tsum_nat_add (k + 1)).symm

private lemma liouvilleRem_bounds (k : ℕ) :
    0 < liouvilleRem k ∧ liouvilleRem k < 2 * ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1) := by
  have hsum_shift : Summable (fun j : ℕ ↦ liouvilleTerm (k + 1 + j)) :=
    summable_liouvilleTerm.comp_injective fun _ _ h ↦ by omega
  have hpos : 0 < liouvilleRem k :=
    (liouvilleTerm_pos (k + 1 + 0)).trans_le (hsum_shift.le_tsum 0 fun _ _ ↦
      (liouvilleTerm_pos _).le)
  have hexp_add (j : ℕ) : liouvilleTowerExp (k + 1) + j ≤ liouvilleTowerExp (k + 1 + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : liouvilleTowerExp (k + 1 + j) < liouvilleTowerExp (k + 1 + (j + 1)) :=
        strictMono_liouvilleTowerExp (by omega)
      omega
  have hgeom : Summable (fun j : ℕ ↦ ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1) * ((3 : ℝ)⁻¹) ^ j) :=
    (summable_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
  have hle := hsum_shift.tsum_le_tsum (fun j ↦ by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hexp_add j)) hgeom
  have htsum_geom :
      (∑' j : ℕ, ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1) * ((3 : ℝ)⁻¹) ^ j) =
        (3 / 2 : ℝ) * ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hpow_pos : 0 < ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1) := by positivity
  change liouvilleRem k ≤ _ at hle
  exact ⟨hpos, by linarith⟩

private def liouvillePrefixNat (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), 3 ^ (liouvilleTowerExp k - liouvilleTowerExp i)

private lemma mul_sum_liouvilleTerm_eq_prefixNat (k : ℕ) :
    (3 : ℝ) ^ liouvilleTowerExp k * (∑ i ∈ Finset.range (k + 1), liouvilleTerm i) =
      (liouvillePrefixNat k : ℝ) := by
  rw [Finset.mul_sum, liouvillePrefixNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle := strictMono_liouvilleTowerExp.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hsplit := (Nat.sub_add_cancel hle).symm
  unfold liouvilleTerm; rw [Nat.cast_pow, Nat.cast_ofNat]
  conv_lhs => rw [hsplit]
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

private lemma irrational_liouvilleSlope : Irrational liouvilleSlope := by
  rintro ⟨q, hq⟩
  let k : ℕ := 2 * q.den
  have hden_pos : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_mul : (q.den : ℝ) * liouvilleSlope = (q.num : ℝ) := by
    rw [← hq, Rat.cast_def, mul_div_cancel₀ _ hden_pos.ne']
  let Z : ℤ := q.num * (3 : ℤ) ^ liouvilleTowerExp k - (q.den : ℤ) * (liouvillePrefixNat k : ℤ)
  have hZ_eq : (Z : ℝ) = (q.den : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k * liouvilleRem k := by
    have hslope := congrArg (fun r : ℝ ↦ (q.den : ℝ) * ((3 : ℝ) ^ liouvilleTowerExp k * r))
      (liouvilleSlope_eq_sum_add_rem k)
    simp only [mul_add, mul_sum_liouvilleTerm_eq_prefixNat] at hslope
    rw [← mul_assoc, mul_comm (q.den : ℝ) ((3 : ℝ) ^ liouvilleTowerExp k), mul_assoc,
      hq_mul] at hslope
    push_cast [Z]; linarith
  obtain ⟨_, hrem_lt⟩ := liouvilleRem_bounds k
  have hZ_one : (1 : ℝ) ≤ (Z : ℝ) :=
    by exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp (by rw [hZ_eq]; positivity))
  let d : ℕ := liouvilleTowerExp (k + 1) - liouvilleTowerExp k
  have hd_ge : k ≤ d := by
    have hstep := liouvilleTowerExp_step_bound k
    have h1 : 1 ≤ 3 ^ liouvilleTowerExp k := Nat.one_le_pow _ _ (by decide)
    have hk9 : k ≤ (k + 9) * 3 ^ liouvilleTowerExp k := by nlinarith
    omega
  have hd_le : ((3 : ℝ)⁻¹) ^ d ≤ ((3 : ℝ)⁻¹) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge
  have hbernoulli : 2 * (q.den : ℝ) < (3 : ℝ) ^ k := by
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) k
    rw [show (1 + (2 : ℝ)) ^ k = (3 : ℝ) ^ k by norm_num] at hbern
    have hk_cast : (k : ℝ) = 2 * (q.den : ℝ) := by push_cast [k]; ring
    linarith
  have hmul1 := mul_lt_mul_of_pos_left hrem_lt
    (by positivity : 0 < (q.den : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k)
  have heq_rhs : (q.den : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k *
      (2 * ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1)) = 2 * (q.den : ℝ) * ((3 : ℝ)⁻¹) ^ d := by
    calc
      (q.den : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k *
          (2 * ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1)) =
          2 * (q.den : ℝ) * ((3 : ℝ) ^ liouvilleTowerExp k *
            ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1)) := by ring
      _ = 2 * (q.den : ℝ) * ((3 : ℝ)⁻¹) ^ d := by rw [liouville_pow_mul_inv_pow]
  have hle_rhs : 2 * (q.den : ℝ) * ((3 : ℝ)⁻¹) ^ d ≤ 2 * (q.den : ℝ) * ((3 : ℝ)⁻¹) ^ k :=
    mul_le_mul_of_nonneg_left hd_le (by positivity)
  have h2 : 2 * (q.den : ℝ) * ((3 : ℝ)⁻¹) ^ k < 1 := by
    rw [inv_pow]; exact (mul_inv_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

private lemma three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ _ ih => omega

private def liouvilleStepIdx (k : ℕ) : ℕ := (3 ^ liouvilleTowerExp k + 1) / 2

private def liouvilleSubseq (k : ℕ) : ℕ := liouvilleStepIdx k + 1

private lemma two_mul_liouvilleStepIdx (k : ℕ) :
    2 * liouvilleStepIdx k = 3 ^ liouvilleTowerExp k + 1 := by
  have hmod := three_pow_mod_two (liouvilleTowerExp k); unfold liouvilleStepIdx; omega

private lemma strictMono_liouvilleSubseq : StrictMono liouvilleSubseq := fun k₁ k₂ hk ↦ by
  have hpow : 3 ^ liouvilleTowerExp k₁ < 3 ^ liouvilleTowerExp k₂ :=
    Nat.pow_lt_pow_right (by decide) (strictMono_liouvilleTowerExp hk)
  have h1 := two_mul_liouvilleStepIdx k₁
  have h2 := two_mul_liouvilleStepIdx k₂
  unfold liouvilleSubseq; omega

private lemma liouvilleSubseq_le_pow (k : ℕ) : liouvilleSubseq k ≤ 3 ^ liouvilleTowerExp k := by
  have h3 : 3 ≤ 3 ^ liouvilleTowerExp k :=
    (pow_one 3).symm.trans_le (Nat.pow_le_pow_right (by decide) (one_le_liouvilleTowerExp k))
  have h2 := two_mul_liouvilleStepIdx k; unfold liouvilleSubseq; omega

/-- **Liouville nonvanishing-orbit counterexample**: for coefficients `c = ![2, -2]` and nodes
`x = ![0, 1]`, there exist an irrational frequency `b`, a shift `ξ`, and a strictly increasing
sequence `φ : ℕ → ℕ` with `1 ≤ φ k` such that the monothetic subgroup is connected and infinite,
`trigPoly ![2, -2] ![0, 1] (ξ + j * b) ≠ 0` for all `j : ℤ`, and
`lyapunovExponent ![2, -2] ![0, 1] b ξ = Real.log 2 > 0`, yet the empirical Birkhoff averages of
`Real.log ‖trigPoly ![2, -2] ![0, 1] (ξ + j * b)‖` diverge to `-∞` along `φ`, the identity of `H`
lies outside `birkhoffConvSet`, and the eventual lower bound `(1 / 2) * C(ξ)` fails. -/
theorem exists_liouville_orbit_counterexample :
    ∃ (b ξ : ℝ) (φ : ℕ → ℕ),
      Irrational b ∧
      ConnectedSpace (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) ∧
      Infinite (TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) ∧
      (∀ j : ℤ, trigPoly ![(2 : ℂ), -2] ![(0 : ℝ), 1] (ξ + (j : ℝ) * b) ≠ 0) ∧
      lyapunovExponent ![(2 : ℂ), -2] ![(0 : ℝ), 1] b ξ = Real.log 2 ∧
      0 < lyapunovExponent ![(2 : ℂ), -2] ![(0 : ℝ), 1] b ξ ∧
      StrictMono φ ∧
      (∀ k : ℕ, 1 ≤ φ k) ∧
      Tendsto (fun k : ℕ ↦
        (φ k : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ k),
          Real.log ‖trigPoly ![(2 : ℂ), -2] ![(0 : ℝ), 1] (ξ + (j : ℝ) * b)‖) atTop atBot ∧
      (1 : TauCeti.closedZpowers (rotationGenerator ![(0 : ℝ), 1] b)) ∉
        birkhoffConvSet ![(2 : ℂ), -2] ![(0 : ℝ), 1] b ξ ∧
      ¬ (∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) * lyapunovExponent ![(2 : ℂ), -2] ![(0 : ℝ), 1] b ξ ≤
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
            Real.log ‖trigPoly ![(2 : ℂ), -2] ![(0 : ℝ), 1] (ξ + (j : ℝ) * b)‖) := by
  let b : ℝ := 2 * liouvilleSlope
  let ξ : ℝ := -liouvilleSlope
  let c : Fin 2 → ℂ := ![2, -2]
  let x : Fin 2 → ℝ := ![0, 1]
  have hb : Irrational b := by
    simpa [b] using irrational_liouvilleSlope.natCast_mul (by decide : (2 : ℕ) ≠ 0)
  have hprog_eq (j : ℤ) : ξ + (j : ℝ) * b = ((2 * j - 1 : ℤ) : ℝ) * liouvilleSlope := by
    simp only [b, ξ]; push_cast; ring
  have htrig_eval (η : ℝ) :
      trigPoly c x η = (2 : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ))) := by
    rw [trigPoly_def, Fin.sum_univ_two]
    simp only [c, x, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_one]
    ring
  have hnz (j : ℤ) : trigPoly c x (ξ + (j : ℝ) * b) ≠ 0 := by
    have hirr : Irrational (ξ + (j : ℝ) * b) :=
      hprog_eq j ▸ irrational_liouvilleSlope.intCast_mul (by omega)
    intro h0; rw [htrig_eval] at h0
    have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * ((ξ + (j : ℝ) * b : ℝ) : ℂ)) = 1 := by
      rcases mul_eq_zero.mp h0 with h2 | hsub
      · norm_num at h2
      · exact (sub_eq_zero.mp hsub).symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
    have hcast_eq : -((ξ + (j : ℝ) * b : ℝ) : ℂ) = (m : ℂ) :=
      mul_right_cancel₀ h2pi_ne <| by
        calc
          -((ξ + (j : ℝ) * b : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
              -2 * Real.pi * Complex.I * ((ξ + (j : ℝ) * b : ℝ) : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hreal : -(ξ + (j : ℝ) * b) = (m : ℝ) := by exact_mod_cast hcast_eq
    exact hirr ⟨(-m : ℤ), by push_cast; linarith⟩
  have hlyap : lyapunovExponent c x b ξ = Real.log 2 := by
    rw [lyapunovExponent_pair_zero_one_of_irrational hb,
      show max ‖(2 : ℂ)‖ ‖(-2 : ℂ)‖ = 2 by norm_num]
  have hlyap_pos : 0 < lyapunovExponent c x b ξ := hlyap ▸ Real.log_pos (by norm_num)
  have hterm_upper (j : ℕ) : Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖ ≤ Real.log 4 :=
    Real.log_le_log (norm_pos_iff.mpr (by simpa using hnz (j : ℤ)))
      ((norm_trigPoly_le c x _).trans (by simp [c, Fin.sum_univ_two]; norm_num))
  have hspike (k : ℕ) :
      Real.log ‖trigPoly c x (ξ + (liouvilleStepIdx k : ℝ) * b)‖ ≤
        -((k + 5 : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k) * Real.log 3 := by
    let δ : ℝ := (3 : ℝ) ^ liouvilleTowerExp k * liouvilleRem k
    obtain ⟨hrem_pos, hrem_lt⟩ := liouvilleRem_bounds k
    have hδ_pos : 0 < δ := by positivity
    have hstep_eta : ξ + (liouvilleStepIdx k : ℝ) * b = (liouvillePrefixNat k : ℝ) + δ := by
      have h2 := two_mul_liouvilleStepIdx k
      have h2z : ((2 * (liouvilleStepIdx k : ℤ) - 1 : ℤ) : ℝ) =
          (3 : ℝ) ^ liouvilleTowerExp k := by
        have hz : 2 * (liouvilleStepIdx k : ℤ) - 1 = ((3 ^ liouvilleTowerExp k : ℕ) : ℤ) := by
          omega
        rw [hz, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hp := hprog_eq (liouvilleStepIdx k : ℤ)
      simp only [Int.cast_natCast] at hp
      rw [hp, h2z, liouvilleSlope_eq_sum_add_rem k, mul_add, mul_sum_liouvilleTerm_eq_prefixNat]
    have hexp_per :
        Complex.exp (-2 * Real.pi * Complex.I * (((liouvillePrefixNat k : ℝ) + δ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-2 * Real.pi * δ : ℝ) : ℂ)) := by
      have hsplit_arg :
          -2 * (Real.pi : ℂ) * Complex.I * (((liouvillePrefixNat k : ℝ) + δ : ℝ) : ℂ) =
            (liouvillePrefixNat k : ℕ) * (-(2 * Real.pi * Complex.I)) +
              Complex.I * ((-2 * Real.pi * δ : ℝ) : ℂ) := by push_cast; ring
      rw [hsplit_arg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one, one_pow, one_mul]
    have hnorm_spike : ‖trigPoly c x (ξ + (liouvilleStepIdx k : ℝ) * b)‖ ≤ 4 * Real.pi * δ := by
      rw [hstep_eta, htrig_eval, hexp_per, norm_mul, norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hbd := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -2 * Real.pi * δ)
      have harg_norm : ‖(-2 * Real.pi * δ : ℝ)‖ = 2 * Real.pi * δ := by
        rw [Real.norm_eq_abs, abs_of_neg (by nlinarith [Real.pi_pos, hδ_pos])]; ring
      rw [harg_norm] at hbd; linarith
    have h4pi_δ : 4 * Real.pi * δ ≤ ((3 : ℝ)⁻¹) ^ ((k + 5) * 3 ^ liouvilleTowerExp k) := by
      let d : ℕ := liouvilleTowerExp (k + 1) - liouvilleTowerExp k
      have hd_bound : 4 + (k + 5) * 3 ^ liouvilleTowerExp k ≤ d := by
        have hstep := liouvilleTowerExp_step_bound k
        have h1 : 1 ≤ 3 ^ liouvilleTowerExp k := Nat.one_le_pow _ _ (by decide)
        have h4 : 4 + (k + 5) * 3 ^ liouvilleTowerExp k ≤
            (k + 9) * 3 ^ liouvilleTowerExp k := by nlinarith
        omega
      have h8pi : 8 * Real.pi ≤ (3 : ℝ) ^ 4 := by
        linarith [Real.pi_lt_four, show (3 : ℝ) ^ 4 = 81 by norm_num]
      have hmul_δ := mul_le_mul_of_nonneg_left hrem_lt.le
        (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (3 : ℝ) ^ liouvilleTowerExp k)
      calc
        4 * Real.pi * δ ≤
            8 * Real.pi * ((3 : ℝ) ^ liouvilleTowerExp k *
              ((3 : ℝ)⁻¹) ^ liouvilleTowerExp (k + 1)) := by dsimp only [δ]; linarith
        _ = 8 * Real.pi * ((3 : ℝ)⁻¹) ^ d := by rw [liouville_pow_mul_inv_pow]
        _ ≤ (3 : ℝ) ^ 4 * ((3 : ℝ)⁻¹) ^ (4 + (k + 5) * 3 ^ liouvilleTowerExp k) :=
          mul_le_mul h8pi (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_bound)
            (by positivity) (by positivity)
        _ = ((3 : ℝ)⁻¹) ^ ((k + 5) * 3 ^ liouvilleTowerExp k) := by
          rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
    calc
      Real.log ‖trigPoly c x (ξ + (liouvilleStepIdx k : ℝ) * b)‖ ≤
          Real.log (((3 : ℝ)⁻¹) ^ ((k + 5) * 3 ^ liouvilleTowerExp k)) :=
        Real.log_le_log (norm_pos_iff.mpr (by simpa using hnz (liouvilleStepIdx k : ℤ)))
          (hnorm_spike.trans h4pi_δ)
      _ = -((k + 5 : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k) * Real.log 3 := by
        rw [Real.log_pow, Real.log_inv]; push_cast; ring
  have havg_upper (k : ℕ) :
      (liouvilleSubseq k : ℝ)⁻¹ * ∑ j ∈ Finset.range (liouvilleSubseq k),
          Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖ ≤
        Real.log 4 - (k : ℝ) * Real.log 3 := by
    have hphi_pos : (0 : ℝ) < (liouvilleSubseq k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hphi_le : (liouvilleSubseq k : ℝ) ≤ (3 : ℝ) ^ liouvilleTowerExp k := by
      exact_mod_cast liouvilleSubseq_le_pow k
    have hsum_prefix :
        ∑ j ∈ Finset.range (liouvilleStepIdx k),
            Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖ ≤
          (liouvilleSubseq k : ℝ) * Real.log 4 :=
      (Finset.sum_le_sum fun j _ ↦ hterm_upper j).trans <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _)
          (Real.log_nonneg (by norm_num))
    refine (inv_mul_le_iff₀ hphi_pos).mpr ?_
    conv_lhs => rw [liouvilleSubseq, Finset.sum_range_succ]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hk_mul :
        (liouvilleSubseq k : ℝ) * ((k : ℝ) * Real.log 3) ≤
          ((k + 5 : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k) * Real.log 3 := by
      have hk5 : (liouvilleSubseq k : ℝ) * (k : ℝ) ≤
          (k + 5 : ℝ) * (3 : ℝ) ^ liouvilleTowerExp k := by
        nlinarith [hphi_le, Nat.cast_nonneg (α := ℝ) k,
          show (0 : ℝ) ≤ (3 : ℝ) ^ liouvilleTowerExp k by positivity]
      nlinarith
    linarith [hsum_prefix, hspike k]
  have htendsto_bot :
      Tendsto (fun k : ℕ ↦
        (liouvilleSubseq k : ℝ)⁻¹ * ∑ j ∈ Finset.range (liouvilleSubseq k),
          Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖) atTop atBot := by
    rw [Filter.tendsto_atBot]; intro M
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    obtain ⟨K, hK⟩ := exists_nat_gt ((Real.log 4 - M) / Real.log 3)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hm := (div_le_iff₀ hlog3_pos).mp (hK.le.trans (Nat.cast_le.mpr hk))
    exact (havg_upper k).trans (by linarith)
  have hnot_birkhoff :
      (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∉ birkhoffConvSet c x b ξ :=
    fun hmem ↦ by
      rw [mem_birkhoffConvSet_iff] at hmem
      have hsub_conv :
          Tendsto (fun k : ℕ ↦
            (liouvilleSubseq k : ℝ)⁻¹ * ∑ j ∈ Finset.range (liouvilleSubseq k),
              Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖)
            atTop (𝓝 (lyapunovExponent c x b ξ)) := by
        refine (hmem.comp strictMono_liouvilleSubseq.tendsto_atTop).congr fun k ↦ ?_
        simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦
          phiObservable_iterate_monotheticRotation_one c x b ξ j
      obtain ⟨_, hk_pos, hk_neg⟩ :=
        ((hsub_conv.eventually (lt_mem_nhds hlyap_pos)).and
          (htendsto_bot.eventually (eventually_lt_atBot 0))).exists
      linarith
  have hnot_lower :
      ¬ (∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) * lyapunovExponent c x b ξ ≤
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
            Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖) := fun hev ↦ by
    obtain ⟨_, hk_ge, hk_lt⟩ :=
      ((strictMono_liouvilleSubseq.tendsto_atTop.eventually hev).and
        (htendsto_bot.eventually (eventually_lt_atBot 0))).exists
    linarith [hlyap_pos]
  exact ⟨b, ξ, liouvilleSubseq, hb,
    connectedSpace_closedZpowers_pair_zero_one_of_irrational hb,
    infinite_closedZpowers_pair_zero_one_of_irrational hb,
    hnz, hlyap, hlyap_pos, strictMono_liouvilleSubseq, fun _ ↦ Nat.succ_pos _,
    htendsto_bot, hnot_birkhoff, hnot_lower⟩

end LiouvilleCounterexample

end Papers.arxiv_2508_18529

end
