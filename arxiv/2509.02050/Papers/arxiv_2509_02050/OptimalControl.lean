/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugur G. Abdulla, Jose H. Rodrigues, "Cancer
   Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs",
   arXiv:2509.02050, https://arxiv.org/abs/2509.02050. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02050.ForwardAndAdjoint
public import PaperLib.Analysis.Sobolev.GagliardoWsp

/-!
# Admissible Controls, Cyclic Rotation Scheme, and Optimal Control Problems `𝒥` and `𝒦`

Formalizes the admissible control set `V_R`, the cyclic electrode voltage rotation scheme and
inverse shift index `θ_{kj}`, the inverse EIT optimal control functionals `𝒥` and `𝒦`, reduction of
`𝒦` to `𝒥` on the trivial shift `{0}`, and joint global optimality of the two-stage simulation
procedure from Sections 2.1 and 2.4 of `arXiv:2509.02050`
(`main.tex`).

## Main declarations

* `Papers.arxiv_2509_02050.IsAdmissibleControl`,
  `Papers.arxiv_2509_02050.constConductivityLp`,
  `Papers.arxiv_2509_02050.isAdmissibleControl_constConductivityLp`,
  `Papers.arxiv_2509_02050.exists_isAdmissibleControl_const`: admissible control predicate
  defining `V_R` in `(L^∞(Q) ∩ W^{ε,2}(Q)) × ℝᵐ` and its constant-conductivity non-vacuity
  witnesses.
* `Papers.arxiv_2509_02050.rotVec`, `Papers.arxiv_2509_02050.rotVecL`,
  `Papers.arxiv_2509_02050.rotIndex`: cyclic boundary voltage rotation operator `U^j` and inverse
  shift index `θ_{kj}`.
* `Papers.arxiv_2509_02050.costFunctionalJ`, `Papers.arxiv_2509_02050.costFunctionalK`,
  `Papers.arxiv_2509_02050.costFunctionalKOver`,
  `Papers.arxiv_2509_02050.costFunctionalKOver_def`,
  `Papers.arxiv_2509_02050.costFunctionalKOver_nonneg`,
  `Papers.arxiv_2509_02050.costFunctionalKOver_univ_eq_costFunctionalK`,
  `Papers.arxiv_2509_02050.costFunctionalKOver_singleton_zero_eq_costFunctionalJ`,
  `Papers.arxiv_2509_02050.twoStage_isGlobalMinimizer_costFunctionalK`,
  `Papers.arxiv_2509_02050.twoStage_isOptimalControl_costFunctionalK`: inverse EIT functionals
  `𝒥` and `𝒦` (and subset-indexed `costFunctionalKOver`), reduction of `𝒦` to `𝒥` on `{0}`, and
  joint global optimality of `(σ_true, U_true)` in the two-stage procedure.

## Source correspondence

* `main.tex` lines 133–144, 164, 169–174, 189–193, 261–262.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

/-! ### 1. Admissible Control Set `V_R` -/

section AdmissibleControl

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Admissible control predicate defining `V_R`: `σ ∈ L^∞(Q) ∩ W^{ε,2}(Q)`, `U ∈ W` (`∑ U_l = 0`),
`‖σ‖_{L^∞} + ‖σ‖_{W^{ε,2}} + ‖U‖ ≤ R`, and `σ ≥ μ` almost everywhere on `Q`. -/
def IsAdmissibleControl (ε μ R : ℝ)
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (U : EuclideanSpace ℝ (Fin m)) : Prop :=
  TauCeti.MemWsp 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (σ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    U ∈ groundedSubspace m ∧
    ‖σ‖ + TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (σ : EuclideanSpace ℝ (Fin n) → ℝ) + ‖U‖ ≤ R ∧
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (ε μ R : ℝ)
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (U : EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleControl D ε μ R σ U =
      (TauCeti.MemWsp 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
          (σ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        U ∈ groundedSubspace m ∧
        ‖σ‖ + TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
            (σ : EuclideanSpace ℝ (Fin n) → ℝ) + ‖U‖ ≤ R ∧
        ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) := by
  rfl

/-- Characterization of `IsAdmissibleControl`. -/
@[grind =]
theorem isAdmissibleControl_iff {ε μ R : ℝ}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} :
    IsAdmissibleControl D ε μ R σ U ↔
      TauCeti.MemWsp 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
          (σ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        U ∈ groundedSubspace m ∧
        ‖σ‖ + TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
            (σ : EuclideanSpace ℝ (Fin n) → ℝ) + ‖U‖ ≤ R ∧
        ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x :=
  Iff.rfl

/-- Fractional Sobolev regularity `σ ∈ W^{ε,2}(Q)` of an admissible control. -/
theorem IsAdmissibleControl.memWsp {ε μ R : ℝ}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} (h : IsAdmissibleControl D ε μ R σ U) :
    TauCeti.MemWsp 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (σ : EuclideanSpace ℝ (Fin n) → ℝ) :=
  h.1

/-- Grounded voltage condition `U ∈ W` of an admissible control. -/
theorem IsAdmissibleControl.mem_groundedSubspace {ε μ R : ℝ}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} (h : IsAdmissibleControl D ε μ R σ U) :
    U ∈ groundedSubspace m :=
  h.2.1

/-- Combined norm bound `‖σ‖_{L^∞} + ‖σ‖_{W^{ε,2}} + ‖U‖ ≤ R` of an admissible control. -/
theorem IsAdmissibleControl.norm_add_wspNorm_add_norm_le {ε μ R : ℝ}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} (h : IsAdmissibleControl D ε μ R σ U) :
    ‖σ‖ + TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (σ : EuclideanSpace ℝ (Fin n) → ℝ) + ‖U‖ ≤ R :=
  h.2.2.1

/-- Lower ellipticity bound `μ ≤ σ x` a.e. on `Q` of an admissible control. -/
theorem IsAdmissibleControl.ae_ge {ε μ R : ℝ}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} (h : IsAdmissibleControl D ε μ R σ U) :
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x :=
  h.2.2.2

/-- Nonnegativity of the control radius `R` whenever `V_R` is inhabited. -/
theorem IsAdmissibleControl.nonneg_radius {ε μ R : ℝ}
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} (h : IsAdmissibleControl D ε μ R σ U) :
    0 ≤ R := by
  have h1 : 0 ≤ ‖σ‖ := norm_nonneg σ
  have h2 : 0 ≤ TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (σ : EuclideanSpace ℝ (Fin n) → ℝ) := TauCeti.wspNorm_nonneg 2 ε _ _
  have h3 : 0 ≤ ‖U‖ := norm_nonneg U
  linarith [h.norm_add_wspNorm_add_norm_le]

/-- Constant conductivity `c` in `L^∞(Q)` on `D.domain`. -/
def constConductivityLp (c : ℝ) :
    Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  (memLp_top_of_bound measurable_const.aestronglyMeasurable |c|
    (Filter.Eventually.of_forall fun _ ↦ (Real.norm_eq_abs c).le)).toLp (fun _ ↦ c)

/-- Definitional unfolding of `constConductivityLp`. -/
theorem constConductivityLp_def (c : ℝ) :
    constConductivityLp D c =
      (memLp_top_of_bound measurable_const.aestronglyMeasurable |c|
        (Filter.Eventually.of_forall fun _ ↦ (Real.norm_eq_abs c).le)).toLp (fun _ ↦ c) := by
  rfl

/-- Almost-everywhere evaluation of `constConductivityLp D c` on `D.domain`. -/
theorem constConductivityLp_ae (c : ℝ) :
    (constConductivityLp D c : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ c :=
  MemLp.coeFn_toLp _

/-- Non-vacuity witness for `IsAdmissibleControl`: for any `μ ≤ c` and grounded voltage
`U ∈ groundedSubspace m`, `constConductivityLp D c` and `U` belong to `V_R` with
`R = |c| + ‖fun _ ↦ c‖_{W^{ε,2}} + ‖U‖`. -/
theorem isAdmissibleControl_constConductivityLp (ε : ℝ) {μ c : ℝ} (hc : μ ≤ c)
    {U : EuclideanSpace ℝ (Fin m)} (hU : U ∈ groundedSubspace m) :
    IsAdmissibleControl D ε μ
      (|c| + TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n))) (fun _ ↦ c) + ‖U‖)
      (constConductivityLp D c) U := by
  have : IsFiniteMeasure (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
    D.isFiniteMeasure_volume
  have hae : (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) =ᵐ[
      volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))]
      (constConductivityLp D c : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (constConductivityLp_ae D c).symm
  have hmemWsp : TauCeti.MemWsp 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (constConductivityLp D c : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (TauCeti.memWsp_const_of_measure_lt_top (by norm_num : (0 : ℝ) < 2) ε
      D.measure_lt_top c).congr_ae hae
  have hwsp : TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (constConductivityLp D c : EuclideanSpace ℝ (Fin n) → ℝ) =
      TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n))) (fun _ ↦ c) :=
    TauCeti.wspNorm_congr_ae hae.symm
  have hnorm_lp : ‖constConductivityLp D c‖ ≤ |c| := by
    have hbd := MeasureTheory.Lp.norm_le_of_ae_bound (abs_nonneg c) (by
      filter_upwards [constConductivityLp_ae D c] with x hx
      rw [hx, Real.norm_eq_abs])
    simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using hbd
  refine ⟨hmemWsp, hU, ?_, ?_⟩
  · rw [hwsp]
    linarith
  · filter_upwards [constConductivityLp_ae D c] with x hx
    rw [hx]
    exact hc

/-- Existence of a non-degenerate admissible control `(σ, U) ∈ V_R` with `0 < R` and `σ ≠ 0`
for any `0 < μ ≤ c` and grounded voltage `U ∈ groundedSubspace m`. -/
theorem exists_isAdmissibleControl_const (ε : ℝ) {μ c : ℝ} (hμ : 0 < μ) (hc : μ ≤ c)
    {U : EuclideanSpace ℝ (Fin m)} (hU : U ∈ groundedSubspace m) :
    ∃ (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) (R : ℝ),
      0 < R ∧ σ ≠ 0 ∧ IsAdmissibleControl D ε μ R σ U := by
  let R : ℝ :=
    |c| + TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n))) (fun _ ↦ c) + ‖U‖
  have hR : 0 < R := by
    have hc_pos : 0 < |c| := abs_pos.mpr (hμ.trans_le hc).ne'
    have hwsp_nn : 0 ≤ TauCeti.wspNorm 2 ε (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (fun _ ↦ c) := TauCeti.wspNorm_nonneg 2 ε _ _
    have hU_nn : 0 ≤ ‖U‖ := norm_nonneg U
    linarith
  have hσ_ne : constConductivityLp D c ≠ 0 := by
    intro h0
    have : (ae (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))).NeBot := by
      rw [ae_neBot, ne_eq, Measure.restrict_eq_zero]
      exact D.measure_pos.ne'
    have hzero : (constConductivityLp D c : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℝ ⊤ _
    have hae_eq : ∀ᵐ _x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), c = 0 := by
      filter_upwards [constConductivityLp_ae D c, hzero] with x hx1 hx2
      exact hx1.symm.trans (hx2.trans (Pi.zero_apply x))
    exact (hμ.trans_le hc).ne' hae_eq.exists.choose_spec
  exact ⟨constConductivityLp D c, R, hR, hσ_ne,
    isAdmissibleControl_constConductivityLp D ε hc hU⟩

end AdmissibleControl

/-! ### 2. Cyclic Electrode Voltage Rotation Scheme and Inverse Shift Index -/

section RotationScheme

/-- Cyclic shift `U^j` of a boundary voltage vector `U ∈ ℝᵐ`: `(U^j)_l = U_{l + j}`. -/
def rotVec {m : ℕ} (j : Fin m) (U : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun l ↦ U (l + j)

/-- Definitional unfolding of `rotVec`. -/
theorem rotVec_def {m : ℕ} (j : Fin m) (U : EuclideanSpace ℝ (Fin m)) :
    rotVec j U = (EuclideanSpace.equiv (Fin m) ℝ).symm fun l ↦ U (l + j) := by rfl

/-- Coordinate evaluation of `rotVec`. -/
@[simp, grind =]
theorem rotVec_apply {m : ℕ} (j : Fin m) (U : EuclideanSpace ℝ (Fin m)) (l : Fin m) :
    rotVec j U l = U (l + j) := by rfl

/-- Cyclic shift `rotVec j` as a continuous linear operator on `ℝᵐ`. -/
def rotVecL {m : ℕ} (j : Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap :=
    { toFun := rotVec j
      map_add' := fun U V ↦ by ext l; simp [PiLp.add_apply]
      map_smul' := fun c U ↦ by ext l; simp [PiLp.smul_apply] }
  cont := by
    have heq : (rotVec j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
        fun U ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm
          (fun l ↦ (EuclideanSpace.proj (𝕜 := ℝ) (l + j)) U) := by
      ext U l; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun l ↦ (EuclideanSpace.proj (𝕜 := ℝ) (l + j)).continuous)

/-- Evaluation of `rotVecL`. -/
@[simp, grind =]
theorem rotVecL_apply {m : ℕ} (j : Fin m) (U : EuclideanSpace ℝ (Fin m)) :
    rotVecL j U = rotVec j U := by rfl

attribute [irreducible] rotVecL

/-- Zero shift leaves `U` unchanged. -/
@[simp]
theorem rotVec_zero {m : ℕ} [NeZero m] (U : EuclideanSpace ℝ (Fin m)) :
    rotVec (0 : Fin m) U = U := by
  ext l; simp

/-- Cyclic rotation preserves the sum of coordinates `∑ l, (U^j)_l = ∑ l, U_l`. -/
theorem sum_rotVec_eq_sum {m : ℕ} (j : Fin m) (U : EuclideanSpace ℝ (Fin m)) :
    ∑ l : Fin m, rotVec j U l = ∑ l : Fin m, U l := by
  have : NeZero m := ⟨j.pos.ne'⟩
  simp only [rotVec_apply]
  exact Equiv.sum_comp (Equiv.addRight j) (fun l : Fin m ↦ U l)

/-- Cyclic rotation preserves membership in the grounded voltage subspace `W`. -/
theorem mem_groundedSubspace_rotVec {m : ℕ} (j : Fin m) {U : EuclideanSpace ℝ (Fin m)}
    (hU : U ∈ groundedSubspace m) : rotVec j U ∈ groundedSubspace m := by
  rw [mem_groundedSubspace_iff, sum_rotVec_eq_sum]
  exact (mem_groundedSubspace_iff U).mp hU

/-- Cyclic rotation is a Euclidean isometry: `‖U^j‖ = ‖U‖`. -/
@[simp]
theorem norm_rotVec {m : ℕ} (j : Fin m) (U : EuclideanSpace ℝ (Fin m)) :
    ‖rotVec j U‖ = ‖U‖ := by
  have : NeZero m := ⟨j.pos.ne'⟩
  have hsq : ‖rotVec j U‖ ^ 2 = ‖U‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, rotVec_apply]
    exact Equiv.sum_comp (Equiv.addRight j) (fun l : Fin m ↦ ‖U l‖ ^ 2)
  nlinarith [norm_nonneg (rotVec j U), norm_nonneg U]

/-- Inverse shift index `θ_{kj} = k - j` in `Fin m` locating coordinate `k` inside `U^j`. -/
def rotIndex {m : ℕ} (k j : Fin m) : Fin m := k - j

/-- Definitional evaluation of `rotIndex`. -/
@[simp, grind =]
theorem rotIndex_apply {m : ℕ} (k j : Fin m) : rotIndex k j = k - j := by rfl

/-- Right-addition identity `θ_{kj} + j = k`. -/
theorem rotIndex_add_right {m : ℕ} (k j : Fin m) : rotIndex k j + j = k := by
  have : NeZero m := ⟨k.pos.ne'⟩
  exact sub_add_cancel k j

/-- Equivalence characterizing `θ_{kj} = l ↔ l + j = k`. -/
theorem rotIndex_eq_iff {m : ℕ} (k j l : Fin m) : rotIndex k j = l ↔ l + j = k := by
  have : NeZero m := ⟨k.pos.ne'⟩
  rw [rotIndex_apply]
  exact (sub_eq_iff_eq_add (a := k) (b := j) (c := l)).trans eq_comm

/-- Action of `rotVec j` on the `k`-th standard unit vector `e_k`: `(e_k)^j = e_{θ_{kj}}`. -/
@[simp]
theorem rotVec_single {m : ℕ} (j k : Fin m) :
    rotVec j (EuclideanSpace.single k (1 : ℝ)) = EuclideanSpace.single (rotIndex k j) 1 := by
  ext l
  simp only [rotVec_apply, PiLp.single_apply]
  congr 1
  exact propext ((rotIndex_eq_iff k j l).symm.trans eq_comm)

/-- Piecewise index formula for `θ_{kj}` when `j ≤ k` (`k - j`). -/
theorem rotIndex_val_of_le {m : ℕ} {k j : Fin m} (hjk : j.val ≤ k.val) :
    (rotIndex k j).val = k.val - j.val := by
  rw [rotIndex_apply, Fin.val_sub]
  have hk : k.val < m := k.isLt
  have hsub : k.val + (m - j.val) = m + (k.val - j.val) := by omega
  rw [Nat.add_comm (m - j.val) k.val, hsub, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Piecewise index formula for `θ_{kj}` when `k < j` (`m + k - j`). -/
theorem rotIndex_val_of_gt {m : ℕ} {k j : Fin m} (hkj : k.val < j.val) :
    (rotIndex k j).val = m + k.val - j.val := by
  rw [rotIndex_apply, Fin.val_sub]
  have hk : k.val < m := k.isLt
  have hj : j.val < m := j.isLt
  have hsub : k.val + (m - j.val) = m + k.val - j.val := by omega
  rw [Nat.add_comm (m - j.val) k.val, hsub]
  exact Nat.mod_eq_of_lt (by omega)

end RotationScheme

/-! ### 3. Cost Functionals `𝒥` and `𝒦` and Two-Stage Global Optimality -/

section CostFunctionals

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Inverse EIT cost functional `𝒥(σ, U)` (`\eqref{cost_j}`) for a single current pattern `I`. -/
def costFunctionalJ
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I U_star : EuclideanSpace ℝ (Fin m)) (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ l : Fin m, (elecCurrentFlux D U (cemForwardSol D hμ hσ U) l - I l) ^ 2) +
    β * ‖U - U_star‖ ^ 2

/-- Definitional unfolding of `costFunctionalJ`. -/
theorem costFunctionalJ_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I U_star : EuclideanSpace ℝ (Fin m)) (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalJ D hμ hσ I U_star β U =
      (∑ l : Fin m, (elecCurrentFlux D U (cemForwardSol D hμ hσ U) l - I l) ^ 2) +
        β * ‖U - U_star‖ ^ 2 := by rfl

/-- Nonnegativity of `costFunctionalJ` for `β ≥ 0`. -/
theorem costFunctionalJ_nonneg
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I U_star : EuclideanSpace ℝ (Fin m)) {β : ℝ} (hβ : 0 ≤ β)
    (U : EuclideanSpace ℝ (Fin m)) :
    0 ≤ costFunctionalJ D hμ hσ I U_star β U :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hβ (sq_nonneg _))

/-- Augmented cyclic-rotation inverse EIT cost functional `𝒦(σ, U)` over `m²` measurements. -/
def costFunctionalK
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j : Fin m, ∑ l : Fin m,
      (elecCurrentFlux D (rotVec j U) (cemForwardSol D hμ hσ (rotVec j U)) l - I_mat j l) ^ 2) +
    β * ‖U - U_star‖ ^ 2

/-- Definitional unfolding of `costFunctionalK`. -/
theorem costFunctionalK_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalK D hμ hσ I_mat U_star β U =
      (∑ j : Fin m, ∑ l : Fin m,
          (elecCurrentFlux D (rotVec j U)
            (cemForwardSol D hμ hσ (rotVec j U)) l - I_mat j l) ^ 2) +
        β * ‖U - U_star‖ ^ 2 := by rfl

/-- Nonnegativity of `costFunctionalK` for `β ≥ 0`. -/
theorem costFunctionalK_nonneg
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    {β : ℝ} (hβ : 0 ≤ β) (U : EuclideanSpace ℝ (Fin m)) :
    0 ≤ costFunctionalK D hμ hσ I_mat U_star β U :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hβ (sq_nonneg _))

/-- Subset-indexed inverse EIT cost functional `𝒦_S(σ, U)` summing over cyclic shifts `j ∈ S`. -/
def costFunctionalKOver
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (S : Finset (Fin m))
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j ∈ S, ∑ l : Fin m,
      (elecCurrentFlux D (rotVec j U)
        (cemForwardSol D hμ hσ (rotVec j U)) l - I_mat j l) ^ 2) +
    β * ‖U - U_star‖ ^ 2

/-- Definitional unfolding of `costFunctionalKOver`. -/
theorem costFunctionalKOver_def
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (S : Finset (Fin m))
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalKOver D hμ hσ S I_mat U_star β U =
      (∑ j ∈ S, ∑ l : Fin m,
          (elecCurrentFlux D (rotVec j U)
            (cemForwardSol D hμ hσ (rotVec j U)) l - I_mat j l) ^ 2) +
        β * ‖U - U_star‖ ^ 2 := by rfl

/-- Nonnegativity of `costFunctionalKOver` for `β ≥ 0`. -/
theorem costFunctionalKOver_nonneg
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (S : Finset (Fin m))
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    {β : ℝ} (hβ : 0 ≤ β) (U : EuclideanSpace ℝ (Fin m)) :
    0 ≤ costFunctionalKOver D hμ hσ S I_mat U_star β U :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hβ (sq_nonneg _))

/-- Evaluating `costFunctionalKOver` on `Finset.univ` recovers `costFunctionalK`. -/
theorem costFunctionalKOver_univ_eq_costFunctionalK
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalKOver D hμ hσ Finset.univ I_mat U_star β U =
      costFunctionalK D hμ hσ I_mat U_star β U := by rfl

/-- Reduction of Problem `𝒦` to Problem `𝒥` for arbitrary `m ≥ 1` by restricting the permutation
set to the trivial shift `{0}`. -/
theorem costFunctionalKOver_singleton_zero_eq_costFunctionalJ
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (I_mat : Fin m → EuclideanSpace ℝ (Fin m)) (U_star : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (U : EuclideanSpace ℝ (Fin m)) :
    costFunctionalKOver D hμ hσ {⟨0, D.elec_pos⟩} I_mat U_star β U =
      costFunctionalJ D hμ hσ (I_mat ⟨0, D.elec_pos⟩) U_star β U := by
  have : NeZero m := ⟨D.elec_pos.ne'⟩
  have h0 : (⟨0, D.elec_pos⟩ : Fin m) = 0 := Fin.ext (by simp only [Fin.val_zero])
  rw [costFunctionalKOver_def, costFunctionalJ_def, Finset.sum_singleton, h0, rotVec_zero]

/-- In the two-stage procedure, the `j = 0` rotated current vector recovers `I`. -/
theorem twoStage_I_mat_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {I U_true : EuclideanSpace ℝ (Fin m)}
    (hflux : elecCurrentFlux D U_true (cemForwardSol D hμ hσ U_true) = I) :
    have : NeZero m := ⟨D.elec_pos.ne'⟩
    elecCurrentFlux D (rotVec (0 : Fin m) U_true)
      (cemForwardSol D hμ hσ (rotVec (0 : Fin m) U_true)) = I := by
  have : NeZero m := ⟨D.elec_pos.ne'⟩
  simpa only [rotVec_zero] using hflux

/-- In the two-stage procedure, `(σ, U_true)` achieves zero cost `𝒦(σ, U_true) = 0`. -/
theorem twoStage_costFunctionalK_eq_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (U_true : EuclideanSpace ℝ (Fin m)) (β : ℝ) :
    let I_mat : Fin m → EuclideanSpace ℝ (Fin m) :=
      fun j ↦ elecCurrentFlux D (rotVec j U_true)
        (cemForwardSol D hμ hσ (rotVec j U_true))
    costFunctionalK D hμ hσ I_mat U_true β U_true = 0 := by
  dsimp only
  rw [costFunctionalK_def, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp

/-- **Global Optimality of the Two-Stage Procedure**: with cyclic data `I^j` generated at
`(σ_true, U_true)` and `U^* = U_true`, `(σ_true, U_true)` is a global minimizer of `𝒦` jointly
over all elliptic conductivities `σ'` (`σ' ≥ μ' > 0` a.e.) and boundary voltages `U'`. -/
theorem twoStage_isGlobalMinimizer_costFunctionalK
    {σ_true : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ_true : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ_true x)
    (U_true : EuclideanSpace ℝ (Fin m)) {β : ℝ} (hβ : 0 ≤ β)
    {σ' : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ' : ℝ} (hμ' : 0 < μ')
    (hσ' : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ' ≤ σ' x)
    (U' : EuclideanSpace ℝ (Fin m)) :
    let I_mat : Fin m → EuclideanSpace ℝ (Fin m) :=
      fun j ↦ elecCurrentFlux D (rotVec j U_true)
        (cemForwardSol D hμ hσ_true (rotVec j U_true))
    costFunctionalK D hμ hσ_true I_mat U_true β U_true ≤
      costFunctionalK D hμ' hσ' I_mat U_true β U' := by
  dsimp only
  rw [twoStage_costFunctionalK_eq_zero D hμ hσ_true U_true β]
  exact costFunctionalK_nonneg D hμ' hσ' _ U_true hβ U'

/-- **Two-Stage Optimal Control Theorem**: with cyclic data `I^j` generated at an admissible
control `(σ_true, U_true) ∈ V_R` and `U^* = U_true`, `(σ_true, U_true)` is an optimal control for
Problem `𝒦` over `V_R`. -/
theorem twoStage_isOptimalControl_costFunctionalK
    {ε μ R : ℝ} (hμ : 0 < μ) {β : ℝ} (hβ : 0 ≤ β)
    {σ_true : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U_true : EuclideanSpace ℝ (Fin m)}
    (hadm_true : IsAdmissibleControl D ε μ R σ_true U_true)
    {σ' : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U' : EuclideanSpace ℝ (Fin m)}
    (hadm' : IsAdmissibleControl D ε μ R σ' U') :
    let I_mat : Fin m → EuclideanSpace ℝ (Fin m) :=
      fun j ↦ elecCurrentFlux D (rotVec j U_true)
        (cemForwardSol D hμ hadm_true.ae_ge (rotVec j U_true))
    costFunctionalK D hμ hadm_true.ae_ge I_mat U_true β U_true ≤
      costFunctionalK D hμ hadm'.ae_ge I_mat U_true β U' :=
  twoStage_isGlobalMinimizer_costFunctionalK D hμ hadm_true.ae_ge U_true hβ hμ hadm'.ae_ge U'

end CostFunctionals

end Papers.arxiv_2509_02050
