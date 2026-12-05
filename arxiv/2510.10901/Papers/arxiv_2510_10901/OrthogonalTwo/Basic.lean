module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import TauCeti.Analysis.Complex.Circle
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Tactic.FinCases

/-!
# O(2), SO(2), Rotations, Reflections, and Closed Subgroups of the Circle

This module establishes the concrete structure of the 2-dimensional orthogonal group
$O(2) = \mathrm{Matrix.orthogonalGroup}\,(\mathrm{Fin}\,2)\,\mathbb{R}$: its special orthogonal
subgroup $SO(2)$, the continuous group isomorphism $S^1 \simeq_t^* SO(2)$ via planar rotation
matrices, the reflection $\kappa = \mathrm{diag}(1, -1)$, the dihedral conjugation identity
$\kappa\,\mathrm{rot}(z)\,\kappa = \mathrm{rot}(z^{-1})$, and the complete classification of closed
subgroups of `Circle` ($S^1$ and finite cyclic subgroups $C_k$).
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real

/-! ### The orthogonal group `O2` and special orthogonal subgroup `SO2` -/

/-- The 2-dimensional real orthogonal group $O(2)$. -/
abbrev O2 : Type := Matrix.orthogonalGroup (Fin 2) ℝ

/-- Every matrix in $O(2)$ has determinant $1$ or $-1$. -/
theorem det_o2_eq_one_or_neg_one (g : O2) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨
      (g : Matrix (Fin 2) (Fin 2) ℝ).det = -1 :=
  TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup g.2

/-- The special orthogonal subgroup $SO(2) \le O(2)$ of matrices with determinant $1$. -/
def SO2 : Subgroup O2 where
  carrier := {g : O2 | (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
  mul_mem' {a b} ha hb := by
    change (a : Matrix (Fin 2) (Fin 2) ℝ).det = 1 at ha
    change (b : Matrix (Fin 2) (Fin 2) ℝ).det = 1 at hb
    change ((a * b : O2) : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change (a : Matrix (Fin 2) (Fin 2) ℝ).det = 1 at ha
    change ((a⁻¹ : O2) : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    have h := congrArg (fun g : O2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det) (inv_mul_cancel a)
    rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, ha, mul_one,
      Matrix.UnitaryGroup.one_val, Matrix.det_one] at h
    exact h

/-- Membership in `SO2` means determinant `1`. -/
@[simp]
theorem mem_SO2_iff {g : O2} :
    g ∈ SO2 ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  Iff.rfl

/-- An element of `O2` outside `SO2` has determinant `-1`. -/
theorem det_eq_neg_one_of_notMem_SO2 {g : O2} (hg : g ∉ SO2) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  rcases det_o2_eq_one_or_neg_one g with h1 | hm1
  · exact False.elim (hg h1)
  · exact hm1

/-- `SO2` is a closed subgroup of `O2`. -/
theorem isClosed_SO2 : IsClosed (SO2 : Set O2) :=
  isClosed_singleton.preimage
    ((Continuous.matrix_det continuous_id).comp continuous_subtype_val)

/-- `SO2` is a normal subgroup of `O2`. -/
lemma SO2_normal : SO2.Normal where
  conj_mem g hg h := by
    change ((h * g * h⁻¹ : O2) : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, mem_SO2_iff.mp hg, mul_one]
    rw [← Matrix.det_mul, ← Matrix.UnitaryGroup.mul_val, mul_inv_cancel,
      Matrix.UnitaryGroup.one_val, Matrix.det_one]

/-! ### Planar rotations and the diagonal reflection `kappa` -/

/-- The planar rotation matrix in $M_2(\mathbb{R})$ associated to $z \in S^1$. -/
noncomputable def rotMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

/-- Every `rotMatrix z` lies in `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rotMatrix_mem_SO2 (z : Circle) :
    rotMatrix z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [rotMatrix, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, rfl, ?_⟩
  simpa [neg_sq, sq] using Circle.re_sq_add_im_sq z

/-- The rotation matrix map `Circle →* O2`. -/
noncomputable def rotHom : Circle →* O2 where
  toFun z := ⟨rotMatrix z, Matrix.specialUnitaryGroup_le_unitaryGroup (rotMatrix_mem_SO2 z)⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, mul_re, mul_im] <;> ring

/-- Entries of `rotHom z`. -/
@[simp]
theorem rotHom_apply_00 (z : Circle) : (rotHom z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (z : ℂ).re :=
  rfl

/-- Entry `(0, 1)` of `rotHom z`. -/
@[simp]
theorem rotHom_apply_01 (z : Circle) :
    (rotHom z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(z : ℂ).im :=
  rfl

/-- Entry `(1, 0)` of `rotHom z`. -/
@[simp]
theorem rotHom_apply_10 (z : Circle) : (rotHom z : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (z : ℂ).im :=
  rfl

/-- Entry `(1, 1)` of `rotHom z`. -/
@[simp]
theorem rotHom_apply_11 (z : Circle) : (rotHom z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (z : ℂ).re :=
  rfl

/-- `rotHom` is continuous. -/
theorem continuous_rotHom : Continuous rotHom := by
  rw [continuous_induced_rng]
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact (Complex.continuous_im.comp continuous_subtype_val).neg
  · exact Complex.continuous_im.comp continuous_subtype_val
  · exact Complex.continuous_re.comp continuous_subtype_val

/-- Every rotation `rotHom z` lies in `SO2`. -/
theorem rotHom_mem_SO2 (z : Circle) : rotHom z ∈ SO2 :=
  (rotMatrix_mem_SO2 z).2

/-- `rotHom` is injective. -/
theorem rotHom_injective : Function.Injective rotHom := by
  intro z w h
  apply Circle.ext
  apply Complex.ext
  · simpa using congrArg (fun g : O2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  · simpa using congrArg (fun g : O2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h

/-- The coordinate reflection $\kappa = \mathrm{diag}(1, -1) \in O(2)$. -/
noncomputable def kappa : O2 := TauCeti.orthogonalDiagonalReflection ℝ (1 : Fin 2)

/-- Underlying matrix of `kappa`. -/
theorem coe_kappa :
    (kappa : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappa, TauCeti.coe_orthogonalDiagonalReflection]

/-- `kappa` has determinant `-1`. -/
@[simp]
theorem kappa_det : (kappa : Matrix (Fin 2) (Fin 2) ℝ).det = -1 :=
  TauCeti.det_orthogonalDiagonalReflection ℝ (1 : Fin 2)

/-- `kappa` does not lie in `SO2`. -/
theorem kappa_notMem_SO2 : kappa ∉ SO2 := by
  rw [mem_SO2_iff, kappa_det]
  norm_num

/-- `kappa` is not the identity. -/
theorem kappa_ne_one : kappa ≠ 1 := by
  intro h
  have hmem : kappa ∈ SO2 := h ▸ SO2.one_mem
  exact kappa_notMem_SO2 hmem

/-- `kappa * kappa = 1`. -/
@[simp]
theorem kappa_mul_self : kappa * kappa = 1 := by
  ext i j
  have hk : (kappa : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := coe_kappa
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hk]

/-- `kappa⁻¹ = kappa`. -/
@[simp]
theorem kappa_inv : kappa⁻¹ = kappa :=
  inv_eq_of_mul_eq_one_right kappa_mul_self

/-- Dihedral conjugation relation $\kappa\,\mathrm{rot}(z)\,\kappa = \mathrm{rot}(z^{-1})$. -/
@[simp]
theorem kappa_mul_rot_mul_kappa (z : Circle) :
    kappa * rotHom z * kappa = rotHom z⁻¹ := by
  apply Subtype.ext
  ext i j
  change ((kappa : Matrix (Fin 2) (Fin 2) ℝ) * (rotHom z : Matrix (Fin 2) (Fin 2) ℝ) *
      (kappa : Matrix (Fin 2) (Fin 2) ℝ)) i j = (rotHom z⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_kappa, rotHom, rotMatrix]

/-- Commutation relation $\kappa\,\mathrm{rot}(z) = \mathrm{rot}(z^{-1})\,\kappa$. -/
theorem kappa_mul_rot (z : Circle) : kappa * rotHom z = rotHom z⁻¹ * kappa := by
  calc
    kappa * rotHom z = kappa * rotHom z * (kappa * kappa) := by simp
    _ = (kappa * rotHom z * kappa) * kappa := by group
    _ = rotHom z⁻¹ * kappa := by rw [kappa_mul_rot_mul_kappa]

/-- Every element of `SO2` is a rotation `rotHom z`. -/
theorem exists_rotHom_eq_of_mem_SO2 {g : O2} (hg : g ∈ SO2) :
    ∃ z : Circle, rotHom z = g := by
  have hg' : (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    ⟨g.2, hg⟩
  obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hg'
  let c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * I
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : c.re = (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by simp [c]
    have him : c.im = (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by simp [c]
    have hsq' : c.re * c.re + c.im * c.im = 1 := by
      rw [hre, him]
      have h01' : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
        linarith
      rw [h01']
      nlinarith [hsq]
    rw [hsq', Real.sqrt_one]
  let z : Circle := ⟨c, mem_sphere_zero_iff_norm.2 hc_norm⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotHom, rotMatrix, z, c, h00, h01]

/-- Every element of `O2` outside `SO2` has the unique form `rotHom z * kappa`. -/
theorem exists_rotHom_mul_kappa_eq_of_notMem_SO2 {g : O2} (hg : g ∉ SO2) :
    ∃ z : Circle, rotHom z * kappa = g := by
  have hmem : g * kappa ∈ SO2 := by
    rw [mem_SO2_iff, Matrix.UnitaryGroup.mul_val, Matrix.det_mul,
      det_eq_neg_one_of_notMem_SO2 hg, kappa_det]
    norm_num
  obtain ⟨z, hz⟩ := exists_rotHom_eq_of_mem_SO2 hmem
  refine ⟨z, ?_⟩
  calc
    rotHom z * kappa = (g * kappa) * kappa := by rw [hz]
    _ = g * (kappa * kappa) := mul_assoc _ _ _
    _ = g := by simp

/-- Every element of `O2` is either `rotHom z` or `rotHom z * kappa`. -/
theorem o2_eq_rotHom_or_rotHom_mul_kappa (g : O2) :
    (∃ z : Circle, g = rotHom z) ∨ (∃ z : Circle, g = rotHom z * kappa) := by
  by_cases hg : g ∈ SO2
  · exact Or.inl (let ⟨z, hz⟩ := exists_rotHom_eq_of_mem_SO2 hg; ⟨z, hz.symm⟩)
  · exact Or.inr (let ⟨z, hz⟩ := exists_rotHom_mul_kappa_eq_of_notMem_SO2 hg; ⟨z, hz.symm⟩)

/-- A rotation is never equal to a reflection `rotHom w * kappa`. -/
theorem rotHom_ne_rotHom_mul_kappa (z w : Circle) :
    rotHom z ≠ rotHom w * kappa := by
  intro h
  have h1 : rotHom z ∈ SO2 := rotHom_mem_SO2 z
  rw [h] at h1
  have hk : (rotHom w)⁻¹ * (rotHom w * kappa) ∈ SO2 :=
    SO2.mul_mem (SO2.inv_mem (rotHom_mem_SO2 w)) h1
  simp only [inv_mul_cancel_left] at hk
  exact kappa_notMem_SO2 hk

/-- `rotHom w * kappa` is uniquely determined by `w`. -/
theorem rotHom_mul_kappa_inj {z w : Circle} :
    rotHom z * kappa = rotHom w * kappa ↔ z = w := by
  refine ⟨fun h ↦ rotHom_injective ?_, fun h ↦ h ▸ rfl⟩
  calc
    rotHom z = (rotHom z * kappa) * kappa := by simp [mul_assoc]
    _ = (rotHom w * kappa) * kappa := by rw [h]
    _ = rotHom w := by simp [mul_assoc]

/-- The continuous group isomorphism `Circle ≃ₜ* SO2`. -/
noncomputable def circleContinuousMulEquivSO2 : Circle ≃ₜ* SO2 where
  toFun z := ⟨rotHom z, rotHom_mem_SO2 z⟩
  invFun g :=
    ⟨(g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * I,
      mem_sphere_zero_iff_norm.2 (by
        have hg' : (g.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
          ⟨g.1.2, g.2⟩
        obtain ⟨_, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hg'
        rw [Complex.norm_def, Complex.normSq_apply]
        have hsq' : ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
            ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 = 1 := by
          rw [h01, neg_sq] at hsq
          exact hsq
        have hre : ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
            (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * I : ℂ).re =
            (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by simp
        have him : ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
            (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * I : ℂ).im =
            (g.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by simp
        rw [hre, him, ← sq, ← sq, hsq', Real.sqrt_one])⟩
  left_inv z := by
    apply Circle.ext
    apply Complex.ext <;> simp
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    have hg' : (g.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      ⟨g.1.2, g.2⟩
    obtain ⟨h00, h01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hg'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotHom, rotMatrix, h00, h01]
  map_mul' z w := Subtype.ext (rotHom.map_mul z w)
  continuous_toFun := continuous_rotHom.subtype_mk _
  continuous_invFun := by
    let mat : SO2 → Matrix (Fin 2) (Fin 2) ℝ := fun g ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hmat : Continuous mat := continuous_subtype_val.comp continuous_subtype_val
    have h00 : Continuous fun g : SO2 ↦ ((mat g 0 0 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Continuous.matrix_elem hmat 0 0)
    have h10 : Continuous fun g : SO2 ↦ ((mat g 1 0 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Continuous.matrix_elem hmat 1 0)
    exact Continuous.subtype_mk (h00.add (h10.mul continuous_const)) _

/-- Applying `circleContinuousMulEquivSO2` gives `rotHom z` in `O2`. -/
@[simp]
theorem coe_circleContinuousMulEquivSO2_apply (z : Circle) :
    ((circleContinuousMulEquivSO2 z : SO2) : O2) = rotHom z :=
  rfl

/-! ### Finite cyclic subgroups and closed subgroup classification of `Circle` -/

/-- The cyclic subgroup $\{z \in S^1 \mid z^k = 1\}$ of order $k$ inside `Circle`. -/
def circleRootsSubgroup (k : ℕ+) : Subgroup Circle where
  carrier := {z : Circle | z ^ (k : ℕ) = 1}
  mul_mem' {a b} ha hb := by
    change a ^ (k : ℕ) = 1 at ha
    change b ^ (k : ℕ) = 1 at hb
    change (a * b) ^ (k : ℕ) = 1
    rw [mul_pow, ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a ^ (k : ℕ) = 1 at ha
    change a⁻¹ ^ (k : ℕ) = 1
    rw [inv_pow, ha, inv_one]

/-- Membership characterization for `circleRootsSubgroup`. -/
@[simp]
theorem mem_circleRootsSubgroup_iff {k : ℕ+} {z : Circle} :
    z ∈ circleRootsSubgroup k ↔ z ^ (k : ℕ) = 1 :=
  Iff.rfl

/-- Canonical generator $\exp(2\pi i / k)$ of `circleRootsSubgroup k`. -/
noncomputable def circleGen (k : ℕ+) : Circle :=
  Circle.exp (2 * π / k)

/-- `circleGen k` has order `k` in `Circle`. -/
theorem orderOf_circleGen (k : ℕ+) : orderOf (circleGen k) = k := by
  have : NeZero (k : ℕ) := ⟨k.ne_zero⟩
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hpk ↦ ?_
  · rw [circleGen, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.ne_zero),
      Circle.exp_two_pi]
  · intro hpow
    rw [circleGen, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at hpow
    rcases hpow with ⟨n, hn⟩
    have hq_pos : 0 < (k : ℕ) / p :=
      Nat.div_pos (Nat.le_of_dvd k.pos hpk) hp.pos
    have hq_lt : (k : ℕ) / p < k :=
      Nat.div_lt_self k.pos hp.one_lt
    have hcast : ((↑((k : ℕ) / p) : ℝ) / (k : ℝ)) = (n : ℝ) := by
      have h2pi : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
      apply mul_right_cancel₀ h2pi
      calc
        ((↑((k : ℕ) / p) : ℝ) / (k : ℝ)) * (2 * π)
            = (↑((k : ℕ) / p) : ℝ) * (2 * π / (k : ℝ)) := by ring
        _ = (n : ℝ) * (2 * π) := hn
    have hlt1 : ((↑((k : ℕ) / p) : ℝ) / (k : ℝ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr k.pos)]
      exact_mod_cast hq_lt
    have hpos0 : 0 < ((↑((k : ℕ) / p) : ℝ) / (k : ℝ)) :=
      div_pos (Nat.cast_pos.mpr hq_pos) (Nat.cast_pos.mpr k.pos)
    rw [hcast] at hpos0 hlt1
    have hn0 : 0 < n := by exact_mod_cast hpos0
    have hn1 : n < 1 := by exact_mod_cast hlt1
    omega

/-- `circleRootsSubgroup k` is generated by `circleGen k`. -/
theorem circleRootsSubgroup_eq_zpowers (k : ℕ+) :
    circleRootsSubgroup k = Subgroup.zpowers (circleGen k) := by
  ext z
  rw [mem_circleRootsSubgroup_iff, Subgroup.mem_zpowers_iff]
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [← Circle.exp_natCast_mul, Circle.exp_eq_one]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [circleGen, ← Circle.exp_intCast_mul]
    congr 1
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    apply mul_left_cancel₀ hk0
    calc
      (k : ℝ) * ((n : ℝ) * (2 * π / k)) = (n : ℝ) * (2 * π) := by field_simp
      _ = (k : ℝ) * t := hn.symm
  · rintro ⟨n, hn⟩
    rw [circleGen, ← Circle.exp_intCast_mul, Circle.exp_eq_exp] at hn
    rcases hn with ⟨m, hm⟩
    refine ⟨n - (k : ℤ) * m, ?_⟩
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    push_cast
    calc
      (k : ℝ) * t = (k : ℝ) * ((n : ℝ) * (2 * π / (k : ℝ)) - (m : ℝ) * (2 * π)) := by
        nlinarith [hm]
      _ = ((n : ℝ) - (k : ℝ) * (m : ℝ)) * (2 * π) := by field_simp

/-- The cardinality of `circleRootsSubgroup k` is `k`. -/
theorem card_circleRootsSubgroup (k : ℕ+) :
    Nat.card (circleRootsSubgroup k) = k := by
  rw [circleRootsSubgroup_eq_zpowers, Nat.card_zpowers, orderOf_circleGen]

/-- Every `circleRootsSubgroup k` is finite. -/
instance instFiniteCircleRootsSubgroup (k : ℕ+) :
    Finite (circleRootsSubgroup k) :=
  Nat.finite_of_card_ne_zero (by rw [card_circleRootsSubgroup]; exact k.ne_zero)

/-- `circleRootsSubgroup` is injective in `k`. -/
theorem circleRootsSubgroup_inj {k m : ℕ+} :
    circleRootsSubgroup k = circleRootsSubgroup m ↔ k = m := by
  refine ⟨fun h ↦ PNat.coe_injective ?_, fun h ↦ h ▸ rfl⟩
  have hc := congrArg (fun S : Subgroup Circle ↦ Nat.card S) h
  simpa only [card_circleRootsSubgroup] using hc

/-- Subgroups `circleRootsSubgroup k ≤ circleRootsSubgroup m` iff `k ∣ m`. -/
theorem circleRootsSubgroup_le_iff {k m : ℕ+} :
    circleRootsSubgroup k ≤ circleRootsSubgroup m ↔ (k : ℕ) ∣ (m : ℕ) := by
  constructor
  · intro h
    have hmem : circleGen k ∈ circleRootsSubgroup m := h (by
      rw [circleRootsSubgroup_eq_zpowers]
      exact Subgroup.mem_zpowers _)
    rw [mem_circleRootsSubgroup_iff, ← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen] at hmem
    exact hmem
  · rintro ⟨d, hd⟩ z hz
    rw [mem_circleRootsSubgroup_iff] at hz ⊢
    rw [hd, pow_mul, hz, one_pow]

/-- `circleRootsSubgroup k` is a proper subgroup of `Circle`. -/
theorem circleRootsSubgroup_ne_top (k : ℕ+) : circleRootsSubgroup k ≠ ⊤ := by
  intro h
  have hmem : Circle.exp (π / k) ∈ circleRootsSubgroup k := h ▸ Subgroup.mem_top _
  rw [mem_circleRootsSubgroup_iff, ← Circle.exp_natCast_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.ne_zero)] at hmem
  exact Circle.exp_pi_ne_one hmem

/-- `circleRootsSubgroup k` is closed in `Circle`. -/
theorem isClosed_circleRootsSubgroup (k : ℕ+) :
    IsClosed (circleRootsSubgroup k : Set Circle) :=
  isClosed_singleton.preimage (continuous_pow (k : ℕ))

/-- Every closed subgroup of `Circle` is either all of `Circle` or `circleRootsSubgroup k` for a
unique $k \in \mathbb{N}_+$. -/
theorem closed_subgroup_circle_classification {K : Subgroup Circle}
    (hK : IsClosed (K : Set Circle)) :
    K = ⊤ ∨ ∃ k : ℕ+, K = circleRootsSubgroup k := by
  let A : AddSubgroup ℝ := K.toAddSubgroup.comap Circle.expHom
  have hA_closed : IsClosed (A : Set ℝ) := by
    have heq : (A : Set ℝ) = Circle.exp ⁻¹' (K : Set Circle) := rfl
    rw [heq]
    exact hK.preimage Circle.exp.continuous
  rcases AddSubgroup.dense_or_isCyclic A with hdense | hcyc
  · left
    have hA_top : A = ⊤ := by
      rw [← AddSubgroup.coe_eq_univ, ← hA_closed.closure_eq, hdense.closure_eq]
    rw [eq_top_iff]
    intro z _
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have ht : t ∈ A := hA_top ▸ AddSubgroup.mem_top t
    exact ht
  · right
    rw [AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq] at hcyc
    rcases hcyc with ⟨a₀, ha₀⟩
    obtain ⟨a, ha_nonneg, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ AddSubgroup.zmultiples a = A := by
      by_cases h0 : 0 ≤ a₀
      · exact ⟨a₀, h0, ha₀⟩
      · exact ⟨-a₀, neg_nonneg.mpr (le_of_not_ge h0), by simpa [AddSubgroup.zmultiples_neg]⟩
    have h2pi : 2 * π ∈ A := by
      change Circle.exp (2 * π) ∈ K
      rw [Circle.exp_two_pi]
      exact K.one_mem
    rw [← ha, AddSubgroup.mem_zmultiples_iff] at h2pi
    rcases h2pi with ⟨n, hn⟩
    have ha_pos : 0 < a := by
      rcases lt_or_eq_of_le ha_nonneg with hpos | rfl
      · exact hpos
      · exfalso
        simp only [smul_zero] at hn
        exact (mul_pos two_pos pi_pos).ne hn
    have hn_pos : 0 < n := by
      by_contra hle
      have hle' : (n : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hle
      have hprod : n • a ≤ 0 := by
        rw [zsmul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hle' ha_nonneg
      linarith [mul_pos two_pos pi_pos]
    let k : ℕ+ := ⟨n.toNat, by omega⟩
    have hk_eq : (k : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn_pos)
    have ha_eq : a = 2 * π / k := by
      have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
      rw [zsmul_eq_mul, ← hk_eq] at hn
      push_cast at hn
      field_simp
      linarith [hn]
    refine ⟨k, ?_⟩
    ext z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have ht_mem : Circle.exp t ∈ K ↔ t ∈ A := Iff.rfl
    rw [ht_mem, ← ha, AddSubgroup.mem_zmultiples_iff, ha_eq, mem_circleRootsSubgroup_iff,
      ← Circle.exp_natCast_mul, Circle.exp_eq_one]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
      rw [zsmul_eq_mul] at hm
      rw [← hm]
      field_simp
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [zsmul_eq_mul]
      have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
      apply mul_left_cancel₀ hk0
      calc
        (k : ℝ) * (m * (2 * π / k)) = m * (2 * π) := by field_simp
        _ = (k : ℝ) * t := hm.symm

end Papers.arxiv_2510_10901
