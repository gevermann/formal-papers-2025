module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ariyo, M. E. Egwe, "Equivalence of
   Quaternionic Heisenberg Homogeneous Quasi-norms", arXiv:2509.06961v1,
   https://arxiv.org/abs/2509.06961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.QuaternionicHeisenberg.Homogeneous
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quaternionic Heisenberg Group Structure, Center, Haar Measure, and Motion Group

This module formalizes the group-theoretic and measure-theoretic foundations in Section 1 of
Ariyo and Egwe, *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*
(`arXiv:2509.06961`), on the canonical carrier `QuaternionicHeisenberg n` under standard Lean
axioms:

- **Group structure, stratification, center, commutator, and Haar measure**: group law
  (`mul_law`), topological dimension `4 * n + 3` (`dim_eq`), homogeneous dimension `4 * n + 6`
  (`homDim_eq`), Carnot step `2` (`carnotGroup_step`), identification of the center and
  commutator subgroup with `ℝ³`, and bi-invariant Lebesgue Haar measure
  (`volume_eq_map_euclideanProd`).
- **Motion group `H_q^n ⋊ K` and line-90 formula erratum**: semidirect product `MotionGroup n φ`
  with product Haar measure `du dt dk` (left- and right-invariant under `MeasurePreserving` and
  measurability of `φ`), nontrivial `Circle` unitary action `unitaryCircleAut`, and disproof of
  the literal line-90 formula `literalMotionOp` together with the sharp semidirect-product repair.
-/

public section

namespace Papers.arxiv_2509_06961

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Quaternion Topology commutatorElement

/-! ### 1. Group Structure, Center, Commutator Subgroup, and Haar Measure -/

section GroupAndCenter

/-- Section-1 group multiplication law on `QuaternionicHeisenberg n`:
`(u, v) * (r, s) = (u + r, v + s + 2 • quatIm (quatDot r u))`. -/
private lemma mul_law (n : ℕ) (p q : QuaternionicHeisenberg n) :
    p * q = ⟨p.horiz + q.horiz,
      p.vert + q.vert + (2 : ℝ) • QuaternionicHeisenberg.quatIm
        (QuaternionicHeisenberg.quatDot q.horiz p.horiz)⟩ := by
  rfl

/-- Topological dimension of `QuaternionicHeisenberg n` is `4 * n + 3`. -/
private lemma dim_eq (n : ℕ) : HomogeneousGroup.dim (QuaternionicHeisenberg n) = 4 * n + 3 :=
  QuaternionicHeisenberg.dim_eq n

/-- Homogeneous dimension of `QuaternionicHeisenberg n` is `4 * n + 6`. -/
private lemma homDim_eq (n : ℕ) : HomogeneousGroup.homDim (QuaternionicHeisenberg n) = 4 * n + 6 :=
  QuaternionicHeisenberg.homDim_eq n

/-- Stratification step of `QuaternionicHeisenberg n` (`n ≥ 1`) is `2`. -/
private lemma carnotGroup_step (n : ℕ) [NeZero n] :
    CarnotGroup.step (QuaternionicHeisenberg n) = 2 := by
  rfl

/-- The center of `QuaternionicHeisenberg n` coincides with `{0} × ℝ³`. -/
theorem center_eq_vert (n : ℕ) :
    (Subgroup.center (QuaternionicHeisenberg n) : Set (QuaternionicHeisenberg n)) =
      Set.range fun t : EuclideanSpace ℝ (Fin 3) ↦ (⟨0, t⟩ : QuaternionicHeisenberg n) := by
  ext x
  simp only [SetLike.mem_coe, QuaternionicHeisenberg.mem_center_iff, Set.mem_range]
  constructor
  · intro hx
    exact ⟨x.vert, QuaternionicHeisenberg.ext hx.symm rfl⟩
  · rintro ⟨t, rfl⟩
    rfl

/-- For `n ≥ 1`, the commutator subgroup equals the center of `QuaternionicHeisenberg n`. -/
theorem commutator_eq_center (n : ℕ) [NeZero n] :
    commutator (QuaternionicHeisenberg n) = Subgroup.center (QuaternionicHeisenberg n) := by
  ext x
  rw [QuaternionicHeisenberg.mem_commutator_iff, QuaternionicHeisenberg.mem_center_iff]

/-- Group isomorphism identifying the center of `QuaternionicHeisenberg n` with `ℝ³`. -/
noncomputable def centerMulEquiv (n : ℕ) :
    Subgroup.center (QuaternionicHeisenberg n) ≃* Multiplicative (EuclideanSpace ℝ (Fin 3)) where
  toFun x := Multiplicative.ofAdd x.1.vert
  invFun t := ⟨⟨0, Multiplicative.toAdd t⟩, QuaternionicHeisenberg.mem_center_iff.mpr rfl⟩
  left_inv x := Subtype.ext <| QuaternionicHeisenberg.ext
    (QuaternionicHeisenberg.mem_center_iff.mp x.2).symm rfl
  right_inv _ := rfl
  map_mul' x y := by
    have hx : x.1.horiz = 0 := QuaternionicHeisenberg.mem_center_iff.mp x.2
    have hy : y.1.horiz = 0 := QuaternionicHeisenberg.mem_center_iff.mp y.2
    change Multiplicative.ofAdd (x.1 * y.1).vert =
      Multiplicative.ofAdd x.1.vert * Multiplicative.ofAdd y.1.vert
    rw [QuaternionicHeisenberg.mul_vert, hx, hy, QuaternionicHeisenberg.quatDot_zero_left,
      map_zero, smul_zero, add_zero, ofAdd_add]

@[simp, grind =]
theorem centerMulEquiv_apply (n : ℕ) (x : Subgroup.center (QuaternionicHeisenberg n)) :
    centerMulEquiv n x = Multiplicative.ofAdd x.1.vert := by rfl

@[simp, grind =]
theorem centerMulEquiv_symm_apply (n : ℕ) (t : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    (centerMulEquiv n).symm t =
      ⟨⟨0, Multiplicative.toAdd t⟩, QuaternionicHeisenberg.mem_center_iff.mpr rfl⟩ := by rfl

/-- The Haar measure `volume` on `QuaternionicHeisenberg n` is the Lebesgue pushforward from
`(ℝ⁴)^n × ℝ³`. -/
private lemma volume_eq_map_euclideanProd (n : ℕ) :
    (volume : Measure (QuaternionicHeisenberg n)) =
      Measure.map (QuaternionicHeisenberg.homeomorphEuclideanProd (n := n)).symm volume :=
  QuaternionicHeisenberg.volume_eq_map_euclideanProd

/-- The Lebesgue Haar measure `volume` on `QuaternionicHeisenberg n` is left-invariant. -/
theorem haar_isMulLeftInvariant (n : ℕ) :
    (volume : Measure (QuaternionicHeisenberg n)).IsMulLeftInvariant :=
  inferInstance

/-- The Lebesgue Haar measure `volume` on `QuaternionicHeisenberg n` is right-invariant. -/
theorem haar_isMulRightInvariant (n : ℕ) :
    (volume : Measure (QuaternionicHeisenberg n)).IsMulRightInvariant :=
  inferInstance

/-- The Lebesgue Haar measure `volume` on `QuaternionicHeisenberg n` is inversion-invariant. -/
theorem haar_isInvInvariant (n : ℕ) :
    (volume : Measure (QuaternionicHeisenberg n)).IsInvInvariant :=
  inferInstance

end GroupAndCenter

/-! ### 2. Motion Group `H_q^n ⋊ K`, Haar Measure `du dt dk`, and Line-90 Erratum -/

section MotionGroup

/-- Motion group `H_q^n ⋊[φ] K` formed by the semidirect product of `QuaternionicHeisenberg n`
with an automorphism group `K`. -/
abbrev MotionGroup (n : ℕ) {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) : Type _ :=
  QuaternionicHeisenberg n ⋊[φ] K

/-- Product measurable space on `MotionGroup n φ` pulled back along `SemidirectProduct.equivProd`.
Defined as a `def` rather than an `instance` to avoid orphan instances on `SemidirectProduct`. -/
@[instance_reducible]
noncomputable def motionMeasurableSpace (n : ℕ) {K : Type*} [Group K] [MeasurableSpace K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) : MeasurableSpace (MotionGroup n φ) :=
  MeasurableSpace.comap SemidirectProduct.equivProd Prod.instMeasurableSpace

/-- Definitional unfolding of `motionMeasurableSpace`. -/
theorem motionMeasurableSpace_def (n : ℕ) {K : Type*} [Group K] [MeasurableSpace K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) :
    motionMeasurableSpace n φ =
      MeasurableSpace.comap SemidirectProduct.equivProd Prod.instMeasurableSpace := by rfl

/-- Product Haar measure `du dt dk` on `MotionGroup n φ` pushed forward from `volume.prod μK`. -/
noncomputable def motionHaarMeasure (n : ℕ) {K : Type*} [Group K] [MeasurableSpace K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) (μK : Measure K) :
    @Measure (MotionGroup n φ) (motionMeasurableSpace n φ) :=
  @Measure.map _ _ Prod.instMeasurableSpace (motionMeasurableSpace n φ)
    SemidirectProduct.equivProd.symm (volume.prod μK)

/-- Definitional unfolding of `motionHaarMeasure`. -/
theorem motionHaarMeasure_def (n : ℕ) {K : Type*} [Group K] [MeasurableSpace K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) (μK : Measure K) :
    motionHaarMeasure n φ μK =
      @Measure.map _ _ Prod.instMeasurableSpace (motionMeasurableSpace n φ)
        SemidirectProduct.equivProd.symm (volume.prod μK) := by rfl

private theorem measurable_equivProd {n : ℕ} {K : Type*} [Group K] [MeasurableSpace K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) :
    @Measurable (MotionGroup n φ) (QuaternionicHeisenberg n × K)
      (motionMeasurableSpace n φ) Prod.instMeasurableSpace SemidirectProduct.equivProd :=
  fun _ hs ↦ ⟨_, hs, rfl⟩

private theorem measurable_equivProd_symm {n : ℕ} {K : Type*} [Group K] [MeasurableSpace K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) :
    @Measurable (QuaternionicHeisenberg n × K) (MotionGroup n φ)
      Prod.instMeasurableSpace (motionMeasurableSpace n φ) SemidirectProduct.equivProd.symm := by
  rintro _ ⟨t, ht, hs⟩
  have hid : (fun x : QuaternionicHeisenberg n × K ↦
      SemidirectProduct.equivProd (φ := φ) (SemidirectProduct.equivProd.symm x)) = id :=
    funext fun x ↦ (SemidirectProduct.equivProd (φ := φ)).apply_symm_apply x
  rw [← hs, Set.preimage_preimage, hid, Set.preimage_id]
  exact ht

/-- Left invariance of `motionHaarMeasure n φ μK` when `μK` is left-invariant and each `φ k`
preserves Lebesgue volume on `QuaternionicHeisenberg n`. -/
theorem isMulLeftInvariant_motionHaarMeasure {n : ℕ} {K : Type*} [Group K] [MeasurableSpace K]
    [MeasurableMul K] (φ : K →* MulAut (QuaternionicHeisenberg n)) (μK : Measure K)
    [μK.IsMulLeftInvariant] (hφ : ∀ k : K, MeasurePreserving (φ k) volume volume) :
    @Measure.IsMulLeftInvariant (MotionGroup n φ) (motionMeasurableSpace n φ) _
      (motionHaarMeasure n φ μK) := by
  let _ : MeasurableSpace (MotionGroup n φ) := motionMeasurableSpace n φ
  have _ : SigmaFinite (volume : Measure (QuaternionicHeisenberg n)) := by
    rw [← QuaternionicHeisenberg.haarMeasure_eq_volume]; infer_instance
  refine ⟨fun g ↦ ?_⟩
  by_cases hsf : SFinite μK
  · have _ : SFinite μK := hsf
    let L : QuaternionicHeisenberg n × K → QuaternionicHeisenberg n × K :=
      Prod.map (fun x ↦ g.left * φ g.right x) (g.right * ·)
    have hL : MeasurePreserving L (volume.prod μK) (volume.prod μK) :=
      ((MeasureTheory.measurePreserving_mul_left volume g.left).comp (hφ g.right)).prod
        (MeasureTheory.measurePreserving_mul_left μK g.right)
    have hconj : (g * ·) ∘ (SemidirectProduct.equivProd (φ := φ)).symm =
        (SemidirectProduct.equivProd (φ := φ)).symm ∘ L := by
      funext x; apply SemidirectProduct.ext <;> rfl
    have hmul_meas : @Measurable (MotionGroup n φ) (MotionGroup n φ)
        (motionMeasurableSpace n φ) (motionMeasurableSpace n φ) (g * ·) := by
      rw [show (g * · : MotionGroup n φ → MotionGroup n φ) =
          SemidirectProduct.equivProd.symm ∘ L ∘ SemidirectProduct.equivProd by
        funext a; apply SemidirectProduct.ext <;> rfl]
      exact (measurable_equivProd_symm φ).comp (hL.measurable.comp (measurable_equivProd φ))
    rw [motionHaarMeasure_def, Measure.map_map hmul_meas (measurable_equivProd_symm φ), hconj,
      ← Measure.map_map (measurable_equivProd_symm φ) hL.measurable, hL.map_eq]
  · rw [motionHaarMeasure_def, Measure.prod_eq_zero_of_not_sfinite hsf, Measure.map_zero,
      Measure.map_zero]

/-- Right invariance of `motionHaarMeasure n φ μK` when `μK` is right-invariant and `SFinite`
and each orbit map `k ↦ φ k x` is measurable. -/
theorem isMulRightInvariant_motionHaarMeasure {n : ℕ} {K : Type*} [Group K] [MeasurableSpace K]
    [MeasurableMul K] (φ : K →* MulAut (QuaternionicHeisenberg n)) (μK : Measure K)
    [μK.IsMulRightInvariant] [SFinite μK]
    (hφ : ∀ x : QuaternionicHeisenberg n, Measurable fun k : K ↦ φ k x) :
    @Measure.IsMulRightInvariant (MotionGroup n φ) (motionMeasurableSpace n φ) _
      (motionHaarMeasure n φ μK) := by
  let _ : MeasurableSpace (MotionGroup n φ) := motionMeasurableSpace n φ
  have _ : SigmaFinite (volume : Measure (QuaternionicHeisenberg n)) := by
    rw [← QuaternionicHeisenberg.haarMeasure_eq_volume]; infer_instance
  refine ⟨fun g ↦ ?_⟩
  let R' : K × QuaternionicHeisenberg n → K × QuaternionicHeisenberg n :=
    fun p ↦ (p.1 * g.right, p.2 * φ p.1 g.left)
  have hR' : MeasurePreserving R' (μK.prod volume) (μK.prod volume) :=
    (MeasureTheory.measurePreserving_mul_right μK g.right).skew_product
      (measurable_snd.mul ((hφ g.left).comp measurable_fst))
      (Filter.Eventually.of_forall fun k ↦ map_mul_right_eq_self volume (φ k g.left))
  let R : QuaternionicHeisenberg n × K → QuaternionicHeisenberg n × K :=
    fun p ↦ (p.1 * φ p.2 g.left, p.2 * g.right)
  have hR : MeasurePreserving R (volume.prod μK) (volume.prod μK) := by
    rw [show R = Prod.swap ∘ R' ∘ Prod.swap by rfl]
    exact Measure.measurePreserving_swap.comp (hR'.comp Measure.measurePreserving_swap)
  have hconj : (· * g) ∘ (SemidirectProduct.equivProd (φ := φ)).symm =
      (SemidirectProduct.equivProd (φ := φ)).symm ∘ R := by
    funext x; apply SemidirectProduct.ext <;> rfl
  have hmul_meas : @Measurable (MotionGroup n φ) (MotionGroup n φ)
      (motionMeasurableSpace n φ) (motionMeasurableSpace n φ) (· * g) := by
    rw [show (· * g : MotionGroup n φ → MotionGroup n φ) =
        SemidirectProduct.equivProd.symm ∘ R ∘ SemidirectProduct.equivProd by
      funext a; apply SemidirectProduct.ext <;> rfl]
    exact (measurable_equivProd_symm φ).comp (hR.measurable.comp (measurable_equivProd φ))
  rw [motionHaarMeasure_def, Measure.map_map hmul_meas (measurable_equivProd_symm φ), hconj,
    ← Measure.map_map (measurable_equivProd_symm φ) hR.measurable, hR.map_eq]

/-- Embed a unit complex number `z : Circle` into the quaternions `ℍ`. -/
noncomputable def circleToQuat (z : Circle) : ℍ :=
  Quaternion.coeComplex (z : ℂ)

/-- Definitional unfolding of `circleToQuat`. -/
theorem circleToQuat_def (z : Circle) : circleToQuat z = Quaternion.coeComplex (z : ℂ) := by rfl

@[simp, grind =]
theorem circleToQuat_one : circleToQuat (1 : Circle) = 1 := by simp [circleToQuat_def]

@[simp, grind =]
theorem circleToQuat_mul (z w : Circle) :
    circleToQuat (z * w) = circleToQuat z * circleToQuat w := by
  simp [circleToQuat_def]

private theorem normSq_circleToQuat (z : Circle) : Quaternion.normSq (circleToQuat z) = 1 := by
  rw [circleToQuat_def, Quaternion.normSq_def']
  simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z

@[simp, grind =]
theorem norm_circleToQuat (z : Circle) : ‖circleToQuat z‖ = 1 := by
  have hsq := normSq_circleToQuat z
  rw [Quaternion.normSq_eq_norm_mul_self] at hsq
  nlinarith [norm_nonneg (circleToQuat z)]

@[simp, grind =]
theorem star_circleToQuat_mul (z : Circle) : star (circleToQuat z) * circleToQuat z = 1 := by
  rw [Quaternion.star_mul_self, normSq_circleToQuat]; simp

@[simp, grind =]
theorem circleToQuat_mul_star (z : Circle) : circleToQuat z * star (circleToQuat z) = 1 := by
  rw [Quaternion.self_mul_star, normSq_circleToQuat]; simp

/-- Continuity of `circleToQuat : Circle → ℍ`. -/
theorem continuous_circleToQuat : Continuous circleToQuat := by
  have h : circleToQuat = Quaternion.linearIsometryEquivTuple.symm ∘
      fun z : Circle ↦ WithLp.toLp 2 fun k : Fin 4 ↦ match k with
        | 0 => (z : ℂ).re | 1 => (z : ℂ).im | 2 => 0 | 3 => 0 := by
    funext z; ext <;> rfl
  rw [h]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_))
  fin_cases k
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val
  all_goals exact continuous_const

/-- Unitary `Circle` action on `QuaternionicHeisenberg n` by right multiplication on horizontal
coordinates `q_j ↦ q_j * star (circleToQuat z)`, fixing the center `vert`. -/
noncomputable def unitaryCircleAut (n : ℕ) :
    Circle →* MulAut (QuaternionicHeisenberg n) where
  toFun z :=
    { toFun := fun p ↦
        ⟨WithLp.toLp 2 (fun j ↦ p.horiz.ofLp j * star (circleToQuat z)), p.vert⟩
      invFun := fun p ↦
        ⟨WithLp.toLp 2 (fun j ↦ p.horiz.ofLp j * circleToQuat z), p.vert⟩
      left_inv := fun p ↦ QuaternionicHeisenberg.ext
        (PiLp.ext fun j ↦ by simp [mul_assoc]) rfl
      right_inv := fun p ↦ QuaternionicHeisenberg.ext
        (PiLp.ext fun j ↦ by simp [mul_assoc]) rfl
      map_mul' := fun p q ↦ by
        refine QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ ?_) ?_
        · simp [add_mul]
        · have hdot : QuaternionicHeisenberg.quatDot
              (WithLp.toLp 2 (fun j ↦ q.horiz.ofLp j * star (circleToQuat z)))
              (WithLp.toLp 2 (fun j ↦ p.horiz.ofLp j * star (circleToQuat z))) =
              QuaternionicHeisenberg.quatDot q.horiz p.horiz := by
            simp only [QuaternionicHeisenberg.quatDot_def, star_mul, star_star]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            calc (q.horiz.ofLp j * star (circleToQuat z)) *
                  (circleToQuat z * star (p.horiz.ofLp j))
                = q.horiz.ofLp j * ((star (circleToQuat z) * circleToQuat z) *
                    star (p.horiz.ofLp j)) := by simp only [mul_assoc]
              _ = q.horiz.ofLp j * star (p.horiz.ofLp j) := by
                    rw [star_circleToQuat_mul, one_mul]
          simp [hdot] }
  map_one' := MulEquiv.ext fun p ↦ QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ by simp) rfl
  map_mul' z w := MulEquiv.ext fun p ↦ QuaternionicHeisenberg.ext
    (PiLp.ext fun j ↦ by
      simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        circleToQuat_mul, star_mul, mul_assoc]) rfl

@[simp, grind =]
theorem unitaryCircleAut_horiz (n : ℕ) (z : Circle) (p : QuaternionicHeisenberg n) :
    (unitaryCircleAut n z p).horiz =
      WithLp.toLp 2 (fun j ↦ p.horiz.ofLp j * star (circleToQuat z)) := by rfl

@[simp, grind =]
theorem unitaryCircleAut_vert (n : ℕ) (z : Circle) (p : QuaternionicHeisenberg n) :
    (unitaryCircleAut n z p).vert = p.vert := by rfl

/-- For `z : Circle`, `unitaryCircleAut n z` is continuous. -/
theorem continuous_unitaryCircleAut (n : ℕ) (z : Circle) :
    Continuous (unitaryCircleAut n z) := by
  rw [QuaternionicHeisenberg.homeomorphProd.isInducing.continuous_iff]
  simp only [Function.comp_def, QuaternionicHeisenberg.homeomorphProd_apply,
    unitaryCircleAut_horiz, unitaryCircleAut_vert]
  refine Continuous.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℍ)).comp (continuous_pi fun j ↦ ?_))
    QuaternionicHeisenberg.continuous_vert
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℍ) j).comp
    QuaternionicHeisenberg.continuous_horiz).mul continuous_const

/-- Orbit map `z ↦ unitaryCircleAut n z p` is continuous on `Circle`. -/
theorem continuous_unitaryCircleAut_eval (n : ℕ) (p : QuaternionicHeisenberg n) :
    Continuous (fun z : Circle ↦ unitaryCircleAut n z p) := by
  rw [QuaternionicHeisenberg.homeomorphProd.isInducing.continuous_iff]
  simp only [Function.comp_def, QuaternionicHeisenberg.homeomorphProd_apply,
    unitaryCircleAut_horiz, unitaryCircleAut_vert]
  refine Continuous.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℍ)).comp (continuous_pi fun j ↦ ?_))
    continuous_const
  exact continuous_const.mul (continuous_star.comp continuous_circleToQuat)

private noncomputable def quatRightMulLIE (z : Circle) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple.symm.trans
    (({ toFun := fun q : ℍ ↦ q * star (circleToQuat z)
        invFun := fun q : ℍ ↦ q * circleToQuat z
        left_inv := fun q ↦ by simp [mul_assoc]
        right_inv := fun q ↦ by simp [mul_assoc]
        map_add' := fun p q ↦ add_mul p q _
        map_smul' := fun r q ↦ by simp
        norm_map' := fun q ↦ by
          dsimp; rw [norm_mul, Quaternion.norm_star, norm_circleToQuat, mul_one] } :
        ℍ ≃ₗᵢ[ℝ] ℍ).trans
      Quaternion.linearIsometryEquivTuple)

/-- Every `unitaryCircleAut n z` preserves Lebesgue Haar volume on `QuaternionicHeisenberg n`. -/
theorem measurePreserving_unitaryCircleAut (n : ℕ) (z : Circle) :
    MeasurePreserving (unitaryCircleAut n z) volume volume := by
  let fH : (Fin n → EuclideanSpace ℝ (Fin 4)) → (Fin n → EuclideanSpace ℝ (Fin 4)) :=
    fun a j ↦ quatRightMulLIE z (a j)
  have hfH : MeasurePreserving fH volume volume :=
    MeasureTheory.volume_preserving_pi fun _ ↦ (quatRightMulLIE z).measurePreserving
  have hfP : MeasurePreserving (Prod.map fH (id : EuclideanSpace ℝ (Fin 3) → _)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hfH.prod (MeasurePreserving.id volume)
  have hconj : (unitaryCircleAut n z : QuaternionicHeisenberg n → QuaternionicHeisenberg n) ∘
      (QuaternionicHeisenberg.homeomorphEuclideanProd (n := n)).symm =
      (QuaternionicHeisenberg.homeomorphEuclideanProd (n := n)).symm ∘
        Prod.map fH (id : EuclideanSpace ℝ (Fin 3) → _) := by
    funext x
    refine QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ ?_) (by simp)
    simp only [Function.comp_apply, QuaternionicHeisenberg.homeomorphEuclideanProd_symm_apply,
      unitaryCircleAut_horiz, PiLp.toLp_apply, Prod.map_fst, fH, quatRightMulLIE,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hmeas : Measurable (unitaryCircleAut n z :
      QuaternionicHeisenberg n → QuaternionicHeisenberg n) :=
    (continuous_unitaryCircleAut n z).measurable
  refine ⟨hmeas, ?_⟩
  rw [volume_eq_map_euclideanProd,
    Measure.map_map hmeas
      (QuaternionicHeisenberg.homeomorphEuclideanProd (n := n)).symm.continuous.measurable,
    hconj, ← Measure.map_map
      (QuaternionicHeisenberg.homeomorphEuclideanProd (n := n)).symm.continuous.measurable
      hfP.measurable,
    hfP.map_eq]

/-- Non-vacuity witness: the Haar measure on `MotionGroup n (unitaryCircleAut n)` built from
`Measure.haar : Measure Circle` is left-invariant. -/
theorem motionHaar_unitaryCircle_isMulLeftInvariant (n : ℕ) :
    @Measure.IsMulLeftInvariant (MotionGroup n (unitaryCircleAut n))
      (motionMeasurableSpace n (unitaryCircleAut n)) _
      (motionHaarMeasure n (unitaryCircleAut n) (Measure.haar : Measure Circle)) :=
  isMulLeftInvariant_motionHaarMeasure (unitaryCircleAut n) (Measure.haar : Measure Circle)
    (measurePreserving_unitaryCircleAut n)

/-- Non-vacuity witness: the Haar measure on `MotionGroup n (unitaryCircleAut n)` built from
`Measure.haar : Measure Circle` is right-invariant. -/
theorem motionHaar_unitaryCircle_isMulRightInvariant (n : ℕ) :
    @Measure.IsMulRightInvariant (MotionGroup n (unitaryCircleAut n))
      (motionMeasurableSpace n (unitaryCircleAut n)) _
      (motionHaarMeasure n (unitaryCircleAut n) (Measure.haar : Measure Circle)) := by
  have _ : (Measure.haar : Measure Circle).IsMulRightInvariant :=
    ⟨fun k ↦ by
      have hcomm : (· * k : Circle → Circle) = (k * ·) := funext fun x ↦ mul_comm x k
      rw [hcomm, map_mul_left_eq_self]⟩
  exact isMulRightInvariant_motionHaarMeasure (unitaryCircleAut n)
    (Measure.haar : Measure Circle) fun p ↦ (continuous_unitaryCircleAut_eval n p).measurable

/-- The `Circle` action `unitaryCircleAut n` is nontrivial for every `n ≥ 1`. -/
theorem unitaryCircleAut_nontrivial (n : ℕ) [NeZero n] :
    unitaryCircleAut n (-1 : Circle) ≠ 1 := by
  intro h
  let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let p : QuaternionicHeisenberg n := ⟨WithLp.toLp 2 (Pi.single j0 1), 0⟩
  have hp := congrArg (fun f : MulAut (QuaternionicHeisenberg n) ↦ (f p).horiz.ofLp j0) h
  simp only [unitaryCircleAut_horiz, Pi.single_eq_same, one_mul, MulAut.one_apply, p] at hp
  have hre := congrArg (fun q : ℍ ↦ q.re) hp
  simp [circleToQuat_def] at hre
  norm_num at hre

/-- Literal multiplication formula written in line 90 of the paper:
`(k, x, t) · (k', x', t') = [k * k', (x, t) * (k · x', t)]` (repeating `t` instead of `t'`). -/
noncomputable def literalMotionOp {n : ℕ} {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n))
    (a b : K × QuaternionicHeisenberg n) : K × QuaternionicHeisenberg n :=
  (a.1 * b.1, a.2 * ⟨(φ a.1 b.2).horiz, a.2.vert⟩)

/-- Definitional unfolding of `literalMotionOp`. -/
theorem literalMotionOp_def {n : ℕ} {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n))
    (a b : K × QuaternionicHeisenberg n) :
    literalMotionOp φ a b = (a.1 * b.1, a.2 * ⟨(φ a.1 b.2).horiz, a.2.vert⟩) := by rfl

/-- **Source erratum disproof (line 90)**: for all `n : ℕ`, every group `K`, and every action `φ`,
`literalMotionOp φ` fails associativity and admits neither a left identity nor a right identity. -/
theorem literalMotionOp_not_group (n : ℕ) {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n)) :
    (∃ a b c : K × QuaternionicHeisenberg n,
      literalMotionOp φ (literalMotionOp φ a b) c ≠
        literalMotionOp φ a (literalMotionOp φ b c)) ∧
    (¬ ∃ e : K × QuaternionicHeisenberg n,
      ∀ a : K × QuaternionicHeisenberg n, literalMotionOp φ e a = a) ∧
    (¬ ∃ e : K × QuaternionicHeisenberg n,
      ∀ a : K × QuaternionicHeisenberg n, literalMotionOp φ a e = a) := by
  let v0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hv0 : v0 2 = 1 := rfl
  let a : K × QuaternionicHeisenberg n := (1, ⟨0, v0⟩)
  let b : K × QuaternionicHeisenberg n := (1, ⟨0, 0⟩)
  refine ⟨⟨a, b, b, ?_⟩, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun p : K × QuaternionicHeisenberg n ↦ p.2.vert 2) h
    simp only [literalMotionOp_def, a, b, map_one, MulAut.one_apply,
      QuaternionicHeisenberg.mul_vert, QuaternionicHeisenberg.mul_horiz, add_zero,
      QuaternionicHeisenberg.quatDot_zero_left, map_zero, smul_zero, PiLp.add_apply, hv0] at hv
    norm_num at hv
  · rintro ⟨e, he⟩
    have h1 := congrArg (fun p : K × QuaternionicHeisenberg n ↦ p.2.vert 2) (he a)
    have h2 := congrArg (fun p : K × QuaternionicHeisenberg n ↦ p.2.vert 2) (he b)
    have hca : (φ e.1 a.2).horiz = 0 := by
      rw [← QuaternionicHeisenberg.mem_center_iff, Subgroup.mem_center_iff]
      intro y
      have ha_center : a.2 ∈ Subgroup.center (QuaternionicHeisenberg n) :=
        QuaternionicHeisenberg.mem_center_iff.mpr rfl
      have hcomm : (φ e.1).symm y * a.2 = a.2 * (φ e.1).symm y :=
        Subgroup.mem_center_iff.mp ha_center _
      simpa using congrArg (φ e.1) hcomm
    have hcb : (φ e.1 b.2).horiz = 0 := by
      have hb1 : b.2 = (1 : QuaternionicHeisenberg n) := rfl
      rw [hb1, map_one, QuaternionicHeisenberg.one_horiz]
    simp only [literalMotionOp_def, a, b, QuaternionicHeisenberg.mul_vert, hca, hcb,
      QuaternionicHeisenberg.quatDot_zero_left, map_zero, smul_zero, add_zero,
      PiLp.add_apply, PiLp.zero_apply, hv0] at h1 h2
    linarith
  · rintro ⟨e, he⟩
    have hv := congrArg (fun p : K × QuaternionicHeisenberg n ↦ p.2.vert 2) (he a)
    simp only [literalMotionOp_def, a, map_one, MulAut.one_apply,
      QuaternionicHeisenberg.mul_vert, QuaternionicHeisenberg.quatDot_zero_right, map_zero,
      smul_zero, add_zero, PiLp.add_apply, hv0] at hv
    linarith

/-- Sharp repair of the line-90 motion-group operation on `K × QuaternionicHeisenberg n`:
`(k, p) · (k', p') = (k * k', p * φ k p')`. -/
noncomputable def motionOpRepair {n : ℕ} {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n))
    (a b : K × QuaternionicHeisenberg n) : K × QuaternionicHeisenberg n :=
  (a.1 * b.1, a.2 * φ a.1 b.2)

/-- Definitional unfolding of `motionOpRepair`. -/
theorem motionOpRepair_def {n : ℕ} {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n))
    (a b : K × QuaternionicHeisenberg n) :
    motionOpRepair φ a b = (a.1 * b.1, a.2 * φ a.1 b.2) := by rfl

/-- `motionOpRepair` corresponds strictly to multiplication in `MotionGroup n φ`. -/
theorem motionOpRepair_eq_mul {n : ℕ} {K : Type*} [Group K]
    (φ : K →* MulAut (QuaternionicHeisenberg n))
    (a b : K × QuaternionicHeisenberg n) :
    (⟨(motionOpRepair φ a b).2, (motionOpRepair φ a b).1⟩ : MotionGroup n φ) =
      ⟨a.2, a.1⟩ * ⟨b.2, b.1⟩ := by
  apply SemidirectProduct.ext <;> simp [motionOpRepair]

end MotionGroup

end Papers.arxiv_2509_06961
