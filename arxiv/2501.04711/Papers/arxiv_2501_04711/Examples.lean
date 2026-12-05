module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.SuperlinearConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 6: Concrete Numerical Test Problems and Joint Headline Non-Vacuity Witness

This module formalizes Section 6 (`\label{section6}`, `Revision_Paper.tex`, lines 1218–1694) of
`arXiv:2501.04711` together with a concrete multi-branch, vector-valued joint-hypothesis
non-vacuity witness instantiating the full algorithmic and convergence pipeline:

1. **Ordering cones and `C²` objective builders (`Revision_Paper.tex:1221, 1483, 1556`)**:
   the standard nonnegative orthant `stdCone m`, interior direction `allOnesVec m`, general planar
   polyhedral proper cones `polyCone2`, and regularity proofs for `example5Cone` and `example6Cone`
   (including `allOnesVec 2 ∉ example6Cone` and `example6Dir ∈ interior example6Cone`).
2. **All seven numerical test problems (Examples 6.1–6.7, `\label{example1}`–`\label{example7}`,
   `Revision_Paper.tex:1247-1693`)**: `example1Obj` (`p = 50`), `example2Obj` (`p = 30`),
   `example3Obj` (`p = 25`), `example4Obj` (`p = 10`), `example5Obj` (`p = 4`), `example6Obj`
   (`p = 100`), and the robust multi-facility location problem `example7Obj` (`p = 100`) with
   proved componentwise `1`-strong convexity and strict BFGS curvature positivity (instantiating
   Remark 3.1).
3. **Concrete joint-hypothesis non-vacuity witness (`witnessObj`, `witnessRun`,
   `joint_headline_witness`)**: a genuine vector-valued, multi-function problem (`n = 1`, `m = 2`,
   `p = 2`) and explicit infinite nonstationary `QuasiNewtonRun` starting at `x₀ ≠ xBar` that
   simultaneously satisfies all hypotheses and conclusions of Theorem 3.4, Theorem 4.3,
   Proposition 4.5, Theorem 5.3a, Theorem 5.3b, and Theorem 5.6.
-/

@[expose] public section

open Filter Topology Matrix Real
open scoped Pointwise NNReal BigOperators

namespace Papers.arxiv_2501_04711

/-! ### Coordinate projections, `FiniteSetObj` constructor, and polyhedral ordering cones -/

section ConeAndObjBuilders

/-- Continuous linear `k`-th coordinate projection on `EuclidVec n`. -/
noncomputable def euclidCoord {n : ℕ} (k : Fin n) : EuclidVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp]
theorem euclidCoord_apply {n : ℕ} (k : Fin n) (x : EuclidVec n) :
    euclidCoord k x = x.ofLp k := rfl

theorem contDiff_euclidCoord {n : ℕ} (k : Fin n) :
    ContDiff ℝ 2 (fun x : EuclidVec n ↦ x.ofLp k) :=
  (euclidCoord k).contDiff

/-- Builds a `FiniteSetObj n m p` from coordinatewise `C²` scalar functions. -/
noncomputable def mkFiniteSetObj {n m p : ℕ} (coords : Fin p → Fin m → EuclidVec n → ℝ)
    (hC2 : ∀ i j, ContDiff ℝ 2 (coords i j)) : FiniteSetObj n m p where
  f i x := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ coords i j x)
  contDiff_two i :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ hC2 i j)

@[simp]
theorem mkFiniteSetObj_ofLp {n m p : ℕ} (coords : Fin p → Fin m → EuclidVec n → ℝ)
    (hC2 : ∀ i j, ContDiff ℝ 2 (coords i j)) (i : Fin p) (x : EuclidVec n) (j : Fin m) :
    ((mkFiniteSetObj coords hC2).f i x).ofLp j = coords i j x := rfl

/-- Standard ordering cone `ℝ^m_+` (`Revision_Paper.tex:1221`). -/
def stdCone (m : ℕ) : ProperCone ℝ (EuclidVec m) :=
  ProperCone.nonnegOrthant (Fin m)

theorem stdCone_def (m : ℕ) : stdCone m = ProperCone.nonnegOrthant (Fin m) := rfl

theorem mem_stdCone_iff {m : ℕ} {z : EuclidVec m} :
    z ∈ stdCone m ↔ ∀ j : Fin m, 0 ≤ z.ofLp j :=
  ProperCone.mem_nonnegOrthant_iff

theorem mem_interior_stdCone_iff {m : ℕ} {z : EuclidVec m} :
    z ∈ interior (stdCone m : Set (EuclidVec m)) ↔ ∀ j : Fin m, 0 < z.ofLp j :=
  ProperCone.mem_interior_nonnegOrthant_iff

/-- All-ones vector `(1, ..., 1)ᵀ ∈ ℝ^m` (`Revision_Paper.tex:1221`). -/
def allOnesVec (m : ℕ) : EuclidVec m :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

theorem allOnesVec_def (m : ℕ) : allOnesVec m = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

@[simp]
theorem allOnesVec_ofLp (m : ℕ) (j : Fin m) : (allOnesVec m).ofLp j = 1 := rfl

@[simp]
theorem norm_allOnesVec_one : ‖allOnesVec 1‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  simp [allOnesVec]

theorem isRegular_stdCone (m : ℕ) : (stdCone m).IsRegular :=
  ProperCone.isRegular_nonnegOrthant (Fin m)

theorem mem_interior_allOnesVec (m : ℕ) :
    allOnesVec m ∈ interior (stdCone m : Set (EuclidVec m)) :=
  ProperCone.mem_interior_nonnegOrthant_iff.mpr fun _ ↦ zero_lt_one

/-- Planar polyhedral cone `{z ∈ ℝ^2 | 0 ≤ a₁ z₀ + b₁ z₁ ∧ 0 ≤ a₂ z₀ + b₂ z₁}` used in
Examples 6.5 and 6.6 (`Revision_Paper.tex:1483, 1556`). -/
def polyCone2 (a₁ b₁ a₂ b₂ : ℝ) : ProperCone ℝ (EuclidVec 2) where
  carrier := {z | 0 ≤ a₁ * z.ofLp 0 + b₁ * z.ofLp 1 ∧ 0 ≤ a₂ * z.ofLp 0 + b₂ * z.ofLp 1}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply] at hx hy ⊢
    exact ⟨by linarith, by linarith⟩
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    change 0 ≤ a₁ * ((c : ℝ) * x.ofLp 0) + b₁ * ((c : ℝ) * x.ofLp 1) ∧
      0 ≤ a₂ * ((c : ℝ) * x.ofLp 0) + b₂ * ((c : ℝ) * x.ofLp 1)
    exact ⟨by nlinarith [hx.1, c.2], by nlinarith [hx.2, c.2]⟩
  isClosed' := by
    have hc0 : Continuous (fun z : EuclidVec 2 ↦ z.ofLp 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun z : EuclidVec 2 ↦ z.ofLp 1) := PiLp.continuous_apply 2 _ 1
    exact (isClosed_Ici.preimage ((continuous_const.mul hc0).add (continuous_const.mul hc1))).inter
      (isClosed_Ici.preimage ((continuous_const.mul hc0).add (continuous_const.mul hc1)))

@[simp]
theorem mem_polyCone2_iff {a₁ b₁ a₂ b₂ : ℝ} {z : EuclidVec 2} :
    z ∈ polyCone2 a₁ b₁ a₂ b₂ ↔
      0 ≤ a₁ * z.ofLp 0 + b₁ * z.ofLp 1 ∧ 0 ≤ a₂ * z.ofLp 0 + b₂ * z.ofLp 1 := .rfl

theorem mem_interior_polyCone2_of_pos {a₁ b₁ a₂ b₂ : ℝ} {e : EuclidVec 2}
    (h₁ : 0 < a₁ * e.ofLp 0 + b₁ * e.ofLp 1) (h₂ : 0 < a₂ * e.ofLp 0 + b₂ * e.ofLp 1) :
    e ∈ interior (polyCone2 a₁ b₁ a₂ b₂ : Set (EuclidVec 2)) := by
  refine mem_interior.mpr
    ⟨{z | 0 < a₁ * z.ofLp 0 + b₁ * z.ofLp 1 ∧ 0 < a₂ * z.ofLp 0 + b₂ * z.ofLp 1},
      fun z hz ↦ ⟨hz.1.le, hz.2.le⟩, ?_, ⟨h₁, h₂⟩⟩
  have hc0 : Continuous (fun z : EuclidVec 2 ↦ z.ofLp 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun z : EuclidVec 2 ↦ z.ofLp 1) := PiLp.continuous_apply 2 _ 1
  exact (isOpen_Ioi.preimage ((continuous_const.mul hc0).add (continuous_const.mul hc1))).inter
    (isOpen_Ioi.preimage ((continuous_const.mul hc0).add (continuous_const.mul hc1)))

theorem isSalient_polyCone2_of_det_ne_zero {a₁ b₁ a₂ b₂ : ℝ}
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    (polyCone2 a₁ b₁ a₂ b₂).IsSalient := by
  intro z hz hnz
  rw [mem_polyCone2_iff] at hz hnz
  simp only [WithLp.ofLp_neg, Pi.neg_apply, mul_neg] at hnz
  have heq₁ : a₁ * z.ofLp 0 + b₁ * z.ofLp 1 = 0 := by linarith
  have heq₂ : a₂ * z.ofLp 0 + b₂ * z.ofLp 1 = 0 := by linarith
  have hz0_mul : (a₁ * b₂ - b₁ * a₂) * z.ofLp 0 = 0 := by
    calc
      (a₁ * b₂ - b₁ * a₂) * z.ofLp 0
        = b₂ * (a₁ * z.ofLp 0 + b₁ * z.ofLp 1) - b₁ * (a₂ * z.ofLp 0 + b₂ * z.ofLp 1) := by ring
      _ = 0 := by rw [heq₁, heq₂]; ring
  have hz1_mul : (a₁ * b₂ - b₁ * a₂) * z.ofLp 1 = 0 := by
    calc
      (a₁ * b₂ - b₁ * a₂) * z.ofLp 1
        = a₁ * (a₂ * z.ofLp 0 + b₂ * z.ofLp 1) - a₂ * (a₁ * z.ofLp 0 + b₁ * z.ofLp 1) := by ring
      _ = 0 := by rw [heq₁, heq₂]; ring
  have hz0 : z.ofLp 0 = 0 := (mul_eq_zero.mp hz0_mul).resolve_left hdet
  have hz1 : z.ofLp 1 = 0 := (mul_eq_zero.mp hz1_mul).resolve_left hdet
  ext k
  fin_cases k
  · exact hz0
  · exact hz1

end ConeAndObjBuilders

/-! ### Section 6 Concrete Numerical Examples 6.1–6.7 -/

section ConcreteExamples

/-- **Example 6.1 (`\label{example1}`, `Revision_Paper.tex:1247-1256`)**:
`F : ℝ ⇉ ℝ^2` given by `50` vector-valued functions
`f^i(x) = (x e^x + sin(2π i / 50), 2 x cos(2 x) + cos(2π i / 50))ᵀ` (`0`-indexed `i : Fin 50`). -/
noncomputable def example1Obj : FiniteSetObj 1 2 50 :=
  mkFiniteSetObj
    (fun i j x ↦
      let θ : ℝ := 2 * Real.pi * (i.1 : ℝ) / 50
      match j with
      | ⟨0, _⟩ => x.ofLp 0 * Real.exp (x.ofLp 0) + Real.sin θ
      | ⟨1, _⟩ => 2 * x.ofLp 0 * Real.cos (2 * x.ofLp 0) + Real.cos θ)
    (fun i j ↦ by
      have hx := contDiff_euclidCoord (0 : Fin 1)
      fin_cases j
      · exact (hx.mul hx.exp).add contDiff_const
      · exact ((contDiff_const.mul hx).mul (contDiff_const.mul hx).cos).add contDiff_const)

/-- **Example 6.2 (`\label{example2}`, `Revision_Paper.tex:1310-1320`)**:
`F : ℝ ⇉ ℝ^3` given by `30` vector-valued functions (`0`-indexed `i : Fin 30`). -/
noncomputable def example2Obj : FiniteSetObj 1 3 30 :=
  mkFiniteSetObj
    (fun i j x ↦
      let θ : ℝ := 2 * Real.pi * (i.1 : ℝ) / 30
      match j with
      | ⟨0, _⟩ => (27 / 100 : ℝ) * Real.sin θ * Real.cos θ + x.ofLp 0 ^ 2
      | ⟨1, _⟩ =>
          Real.cos (2 * x.ofLp 0) + (1 + Real.exp (2 * x.ofLp 0))⁻¹ +
            (27 / 100 : ℝ) * Real.cos θ
      | ⟨2, _⟩ => (27 / 100 : ℝ) * x.ofLp 0 ^ 2 + (i.1 : ℝ) / 30)
    (fun i j ↦ by
      have hx := contDiff_euclidCoord (0 : Fin 1)
      fin_cases j
      · exact contDiff_const.add (hx.pow 2)
      · have hden : ContDiff ℝ 2 (fun x : EuclidVec 1 ↦ 1 + Real.exp (2 * x.ofLp 0)) :=
          contDiff_const.add (contDiff_const.mul hx).exp
        have hne : ∀ x : EuclidVec 1, 1 + Real.exp (2 * x.ofLp 0) ≠ 0 := fun x ↦ by positivity
        exact ((contDiff_const.mul hx).cos.add (hden.inv hne)).add contDiff_const
      · exact (contDiff_const.mul (hx.pow 2)).add contDiff_const)

/-- **Example 6.3 (`\label{example3}`, `Revision_Paper.tex:1356-1365`)**:
`F : ℝ^2 ⇉ ℝ^2` given by `25` vector-valued functions (domain `ℝ^2` repaired from the `ℝ` header
typo on lines 1357 and 1359). -/
noncomputable def example3Obj : FiniteSetObj 2 2 25 :=
  mkFiniteSetObj
    (fun i j x ↦
      let θ : ℝ := 2 * Real.pi * (i.1 : ℝ) / 100
      match j with
      | ⟨0, _⟩ => x.ofLp 0 ^ 2 + Real.cos (x.ofLp 1) + Real.cos θ * Real.sin θ ^ 2 + x.ofLp 1 ^ 2
      | ⟨1, _⟩ =>
          2 * x.ofLp 0 ^ 2 + Real.sin (x.ofLp 0) + Real.cos θ ^ 2 * Real.sin θ + 2 * x.ofLp 1 ^ 2)
    (fun i j ↦ by
      have hx0 := contDiff_euclidCoord (0 : Fin 2)
      have hx1 := contDiff_euclidCoord (1 : Fin 2)
      fin_cases j
      · exact (((hx0.pow 2).add hx1.cos).add contDiff_const).add (hx1.pow 2)
      · exact ((((contDiff_const.mul (hx0.pow 2)).add hx0.sin).add contDiff_const)).add
          (contDiff_const.mul (hx1.pow 2)))

/-- **Example 6.4 (`\label{example4}`, `Revision_Paper.tex:1425-1435`)**:
`F : ℝ^2 ⇉ ℝ^3` given by `10` vector-valued functions (signature `ℝ^2 → ℝ^3` matching line 1426
and the 3-row formula on lines 1430–1434, repairing the `ℝ → ℝ^2` typo on line 1428). -/
noncomputable def example4Obj : FiniteSetObj 2 3 10 :=
  mkFiniteSetObj
    (fun i j x ↦
      let θ : ℝ := 2 * Real.pi * (i.1 : ℝ) / 20
      match j with
      | ⟨0, _⟩ => Real.exp (x.ofLp 0) + Real.sin θ + Real.exp (x.ofLp 1)
      | ⟨1, _⟩ => 2 * Real.exp (x.ofLp 0) + Real.cos θ + 2 * Real.exp (x.ofLp 1)
      | ⟨2, _⟩ => x.ofLp 0 ^ 2 + (i.1 : ℝ) / 20 + x.ofLp 1 ^ 2)
    (fun i j ↦ by
      have hx0 := contDiff_euclidCoord (0 : Fin 2)
      have hx1 := contDiff_euclidCoord (1 : Fin 2)
      fin_cases j
      · exact (hx0.exp.add contDiff_const).add hx1.exp
      · exact ((contDiff_const.mul hx0.exp).add contDiff_const).add (contDiff_const.mul hx1.exp)
      · exact ((hx0.pow 2).add contDiff_const).add (hx1.pow 2))

/-- **Example 6.5 (`\label{example5}`, `Revision_Paper.tex:1473-1484`)**:
`F : ℝ ⇉ ℝ^2` with `p = 4` functions and non-orthant ordering cone `example5Cone`.
Note `0`-indexed `i : Fin 4` corresponds to `1`-indexed `i + 1 ∈ {1, 2, 3, 4}`, so `(i_1 - 3) / 2`
equals `((i.1 : ℝ) - 2) / 2`. -/
noncomputable def example5Obj : FiniteSetObj 1 2 4 :=
  mkFiniteSetObj
    (fun i j x ↦
      match j with
      | ⟨0, _⟩ => 2 * x.ofLp 0 ^ 2 + Real.exp (x.ofLp 0) + ((i.1 : ℝ) - 2) / 2
      | ⟨1, _⟩ =>
          (x.ofLp 0 / 2) * Real.cos (x.ofLp 0) +
            (2 - (i.1 : ℝ)) / 2 * Real.sin (x.ofLp 0) ^ 2)
    (fun i j ↦ by
      have hx := contDiff_euclidCoord (0 : Fin 1)
      fin_cases j
      · exact ((contDiff_const.mul (hx.pow 2)).add hx.exp).add contDiff_const
      · exact ((hx.mul contDiff_const).mul hx.cos).add (contDiff_const.mul (hx.sin.pow 2)))

/-- Ordering cone `K = {z ∈ ℝ^2 : 6 z₁ - 2 z₂ ≥ 0, -7 z₁ + 10 z₂ ≥ 0}` of Example 6.5
(`Revision_Paper.tex:1483`). -/
def example5Cone : ProperCone ℝ (EuclidVec 2) :=
  polyCone2 6 (-2) (-7) 10

theorem mem_interior_allOnesVec_example5Cone :
    allOnesVec 2 ∈ interior (example5Cone : Set (EuclidVec 2)) :=
  mem_interior_polyCone2_of_pos (by norm_num) (by norm_num)

theorem isRegular_example5Cone : example5Cone.IsRegular :=
  ⟨isSalient_polyCone2_of_det_ne_zero (by norm_num),
    ⟨allOnesVec 2, mem_interior_allOnesVec_example5Cone⟩⟩

/-- **Example 6.6 (`\label{example6}`, `Revision_Paper.tex:1546-1556`)**:
`F : ℝ^2 ⇉ ℝ^2` with `p = 100` functions and third-quadrant ordering cone `example6Cone`. -/
noncomputable def example6Obj : FiniteSetObj 2 2 100 :=
  mkFiniteSetObj
    (fun i j x ↦
      let θ : ℝ := 2 * Real.pi * (i.1 : ℝ) / 100
      match j with
      | ⟨0, _⟩ =>
          x.ofLp 0 ^ 2 + Real.sin (x.ofLp 0) + x.ofLp 0 ^ 2 * Real.cos (x.ofLp 1) +
            (1 / 4 : ℝ) * Real.cos θ * Real.sin θ ^ 2 +
            Real.exp (x.ofLp 0 + x.ofLp 1) + x.ofLp 1 ^ 2
      | ⟨1, _⟩ =>
          2 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 * Real.cos (x.ofLp 0) +
            (1 / 4 : ℝ) * Real.cos θ ^ 2 * Real.sin θ + Real.cos (x.ofLp 1) +
            Real.exp (x.ofLp 0 + x.ofLp 1) + 2 * x.ofLp 1 ^ 2)
    (fun i j ↦ by
      have hx0 := contDiff_euclidCoord (0 : Fin 2)
      have hx1 := contDiff_euclidCoord (1 : Fin 2)
      fin_cases j
      · exact (((((hx0.pow 2).add hx0.sin).add ((hx0.pow 2).mul hx1.cos)).add
          contDiff_const).add (hx0.add hx1).exp).add (hx1.pow 2)
      · exact ((((((contDiff_const.mul (hx0.pow 2)).add ((hx1.pow 2).mul hx0.cos)).add
          contDiff_const).add hx1.cos).add (hx0.add hx1).exp)).add
          (contDiff_const.mul (hx1.pow 2)))

/-- Ordering cone `K = {z ∈ ℝ^2 : 2 z₁ - 6 z₂ ≥ 0, -6 z₁ + 7 z₂ ≥ 0}` of Example 6.6
(`Revision_Paper.tex:1556`). -/
def example6Cone : ProperCone ℝ (EuclidVec 2) :=
  polyCone2 2 (-6) (-6) 7

/-- Valid interior direction `(-5, -2)ᵀ ∈ interior example6Cone`. -/
def example6Dir : EuclidVec 2 :=
  WithLp.toLp 2 ![(-5 : ℝ), -2]

theorem example6Dir_ofLp : example6Dir.ofLp = ![(-5 : ℝ), -2] := rfl

theorem mem_interior_example6Dir :
    example6Dir ∈ interior (example6Cone : Set (EuclidVec 2)) :=
  mem_interior_polyCone2_of_pos (by norm_num [example6Dir]) (by norm_num [example6Dir])

theorem isRegular_example6Cone : example6Cone.IsRegular :=
  ⟨isSalient_polyCone2_of_det_ne_zero (by norm_num), ⟨example6Dir, mem_interior_example6Dir⟩⟩

/-- Note on `Revision_Paper.tex:1221` vs `1556`: the default vector `e = (1, 1)ᵀ` does **not**
belong to `example6Cone` (since `2 · 1 - 6 · 1 = -4 < 0`); `example6Dir = (-5, -2)ᵀ` provides a
valid interior direction. -/
theorem notMem_allOnesVec_example6Cone : allOnesVec 2 ∉ example6Cone := by
  rw [example6Cone, mem_polyCone2_iff]
  norm_num

/-- Uniform 10-point partition `{-1 + 2 k / 9 | k ∈ Fin 10}` of `[-1, 1]` with step `1 / 4.5 = 2/9`
for Example 6.7 (`Revision_Paper.tex:1618-1621`; note line 1620 prints `2(s-1)/s` where the 9th
grid point before `1` is `-1 + (2s - 1)/s = -1 + 8/4.5 = 7/9`). -/
noncomputable def example7Grid1D (k : Fin 10) : ℝ :=
  -1 + (k.1 : ℝ) / (9 / 2 : ℝ)

theorem example7Grid1D_endpoints :
    example7Grid1D 0 = -1 ∧ example7Grid1D ⟨9, by decide⟩ = 1 := by
  simp only [example7Grid1D, Fin.val_zero]
  norm_num

/-- Enumeration `{u_i : i ∈ Fin 100}` of `𝓤 × 𝓤 ⊆ [-1, 1]^2` (`Revision_Paper.tex:1622`). -/
noncomputable def example7Grid2D (i : Fin 100) : EuclidVec 2 :=
  WithLp.toLp 2 ![example7Grid1D ⟨i.1 / 10, by omega⟩, example7Grid1D ⟨i.1 % 10, by omega⟩]

/-- Facility centers `l₁ = (0, 0)ᵀ`, `l₂ = (8, 0)ᵀ`, `l₃ = (0, 8)ᵀ`
(`Revision_Paper.tex:1608-1617`). -/
def example7Loc : Fin 3 → EuclidVec 2
  | ⟨0, _⟩ => WithLp.toLp 2 ![(0 : ℝ), 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![(8 : ℝ), 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![(0 : ℝ), 8]

/-- **Example 6.7 (`\label{example7}`, `Revision_Paper.tex:1596-1623`)**:
Robust vector-valued 3-facility location problem `F : ℝ^2 ⇉ ℝ^3` with `p = 100` scenarios
`f^i_ℓ(x) = (1 / 2) ‖x - l_ℓ - u_i‖^2`. -/
noncomputable def example7Obj : FiniteSetObj 2 3 100 :=
  mkFiniteSetObj
    (fun i l x ↦ 2⁻¹ * ‖x - example7Loc l - example7Grid2D i‖ ^ 2)
    (fun i l ↦ by
      have hx0 := contDiff_euclidCoord (0 : Fin 2)
      have hx1 := contDiff_euclidCoord (1 : Fin 2)
      let c : EuclidVec 2 := example7Loc l + example7Grid2D i
      have hrew : (fun x : EuclidVec 2 ↦ 2⁻¹ * ‖x - example7Loc l - example7Grid2D i‖ ^ 2) =
          fun x ↦ 2⁻¹ * ((x.ofLp 0 - c.ofLp 0) ^ 2 + (x.ofLp 1 - c.ofLp 1) ^ 2) := by
        ext x
        rw [sub_sub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        rfl
      rw [hrew]
      exact contDiff_const.mul
        (((hx0.sub contDiff_const).pow 2).add ((hx1.sub contDiff_const).pow 2)))

/-- Every component `x ↦ f^i_ℓ(x) = (1/2) ‖x - l_ℓ - u_i‖^2` of Example 6.7 is `1`-strongly convex
on `ℝ^2`. -/
theorem strongConvexOn_example7_coord (i : Fin 100) (l : Fin 3) :
    StrongConvexOn Set.univ 1 (fun x : EuclidVec 2 ↦ (example7Obj.f i x).ofLp l) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
  dsimp only [example7Obj, mkFiniteSetObj_ofLp]
  simp only [smul_eq_mul]
  let c : EuclidVec 2 := example7Loc l + example7Grid2D i
  have h1 : ∀ z : EuclidVec 2, ‖z - example7Loc l - example7Grid2D i‖ ^ 2 =
      (z.ofLp 0 - c.ofLp 0) ^ 2 + (z.ofLp 1 - c.ofLp 1) ^ 2 := by
    intro z
    rw [sub_sub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  rw [h1, h1, h1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb
  linarith [le_of_eq (by ring :
    2⁻¹ * ((a * (x₁.ofLp 0) + (1 - a) * (x₂.ofLp 0) - c.ofLp 0) ^ 2 +
      (a * (x₁.ofLp 1) + (1 - a) * (x₂.ofLp 1) - c.ofLp 1) ^ 2) =
    a * (2⁻¹ * ((x₁.ofLp 0 - c.ofLp 0) ^ 2 + (x₁.ofLp 1 - c.ofLp 1) ^ 2)) +
      (1 - a) * (2⁻¹ * ((x₂.ofLp 0 - c.ofLp 0) ^ 2 + (x₂.ofLp 1 - c.ofLp 1) ^ 2)) -
      a * (1 - a) * (1 / 2 * ((x₁.ofLp 0 - x₂.ofLp 0) ^ 2 + (x₁.ofLp 1 - x₂.ofLp 1) ^ 2)))]

/-- Concrete instantiation of Remark 3.1 (`curvature_pos_of_strongConvexOn`) on Example 6.7:
every component `f^i_ℓ` satisfies strict BFGS secant curvature `0 < s_kᵀ y^{i,ℓ}_k` for all
distinct points `x ≠ y` in `ℝ^2`. -/
theorem bfgs_curvature_pos_example7 (i : Fin 100) (l : Fin 3) {x y : EuclidVec 2} (hxy : x ≠ y) :
    0 < (fderiv ℝ (fun z ↦ (example7Obj.f i z).ofLp l) y -
      fderiv ℝ (fun z ↦ (example7Obj.f i z).ofLp l) x) (y - x) := by
  have hdiff : Differentiable ℝ (fun z ↦ (example7Obj.f i z).ofLp l) := by
    have hc2 : ContDiff ℝ 2 (fun z ↦ (example7Obj.f i z).ofLp l) :=
      ((euclidCoord l).contDiff.comp (example7Obj.contDiff_two i))
    exact hc2.differentiable (by norm_num)
  exact (curvature_pos_of_strongConvexOn zero_lt_one hdiff (strongConvexOn_example7_coord i l)
    hxy).1

end ConcreteExamples

/-! ### Concrete Joint-Hypothesis Non-Vacuity Witness for Headline Theorems -/

section JointHeadlineWitness

/-- Concrete vector-valued, two-branch `C²` set optimization problem `F : ℝ^1 ⇉ ℝ^2` (`n = 1`,
`m = 2`, `p = 2`) with `f^0(x) = (x^2 / 2, x^2 / 2)ᵀ` and `f^1(x) = f^0(x) + (1, 1)ᵀ`. -/
noncomputable def witnessObj : FiniteSetObj 1 2 2 where
  f i x := (2⁻¹ * (euclidCoord 0 x) ^ 2 + (i.1 : ℝ)) • allOnesVec 2
  contDiff_two _i :=
    ((contDiff_const.mul ((euclidCoord 0).contDiff.pow 2)).add contDiff_const).smul
      contDiff_const

/-- Base rank-1 linear map `u ↦ u₀ • (1, 1)ᵀ` from `EuclidVec 1` to `EuclidVec 2`. -/
noncomputable def witnessLin : EuclidVec 1 →L[ℝ] EuclidVec 2 :=
  (euclidCoord 0).smulRight (allOnesVec 2)

/-- Constant second Fréchet derivative `x ↦ (u ↦ x₀ • witnessLin u)` of `witnessObj.f i`. -/
noncomputable def witnessHess : EuclidVec 1 →L[ℝ] (EuclidVec 1 →L[ℝ] EuclidVec 2) :=
  (euclidCoord 0).smulRight witnessLin

theorem hasFDerivAt_witnessObj (i : Fin 2) (x : EuclidVec 1) :
    HasFDerivAt (witnessObj.f i) (witnessHess x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hnorm_e : ‖allOnesVec 2‖ ≤ 2 := by
    have hsq : ‖allOnesVec 2‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [allOnesVec]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  filter_upwards [Metric.ball_mem_nhds (0 : EuclidVec 1) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : witnessObj.f i (x + h) - witnessObj.f i x - (witnessHess x) h =
      (2⁻¹ * (h.ofLp 0) ^ 2) • allOnesVec 2 := by
    ext j
    simp only [witnessObj, witnessHess, witnessLin, smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm_h : |h.ofLp 0| = ‖h‖ := by
    have hsq : ‖h‖ ^ 2 = |h.ofLp 0| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
    exact ((sq_eq_sq₀ (norm_nonneg h) (abs_nonneg _)).mp hsq).symm
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2⁻¹ * (h.ofLp 0) ^ 2)]
  have hsq_eq : (h.ofLp 0) ^ 2 = ‖h‖ ^ 2 := by rw [← sq_abs, hnorm_h]
  rw [hsq_eq]
  nlinarith [norm_nonneg h, norm_nonneg (allOnesVec 2)]

theorem fderiv_witnessObj (i : Fin 2) : fderiv ℝ (witnessObj.f i) = witnessHess :=
  funext fun x ↦ (hasFDerivAt_witnessObj i x).fderiv

theorem fderiv2_witnessObj (i : Fin 2) (x : EuclidVec 1) :
    fderiv ℝ (fderiv ℝ (witnessObj.f i)) x = witnessHess := by
  rw [fderiv_witnessObj i]
  exact witnessHess.fderiv

theorem coneMinSet_witnessObj (x : EuclidVec 1) :
    coneMinSet (stdCone 2) (witnessObj.eval x) = {witnessObj.f 0 x} := by
  ext y
  rw [Set.mem_singleton_iff, mem_coneMinSet_iff]
  refine ⟨fun ⟨⟨i, hi⟩, hmin⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hi
    fin_cases i
    · rfl
    · exfalso
      have hdom : witnessObj.f 1 x - witnessObj.f 0 x ∈ stdCone 2 := by
        rw [stdCone, ProperCone.mem_nonnegOrthant_iff]
        intro j
        simp [witnessObj]
      have heq := hmin (witnessObj.f 0 x) ⟨0, rfl⟩ hdom
      have hc := congrArg (fun z : EuclidVec 2 ↦ z.ofLp 0) heq
      simp [witnessObj] at hc
  · subst hy
    refine ⟨⟨0, rfl⟩, fun y' ⟨i, hi⟩ hdom ↦ ?_⟩
    subst hi
    fin_cases i
    · rfl
    · exfalso
      rw [stdCone, ProperCone.mem_nonnegOrthant_iff] at hdom
      have h0 := hdom 0
      simp [witnessObj] at h0
      linarith

theorem coneWMinSet_witnessObj (x : EuclidVec 1) :
    coneWMinSet (stdCone 2) (witnessObj.eval x) = {witnessObj.f 0 x} := by
  ext y
  rw [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨⟨i, rfl⟩, hwmin⟩ := mem_coneWMinSet_iff.mp hy
    fin_cases i
    · rfl
    · exfalso
      dsimp only at hwmin
      refine hwmin (witnessObj.f 0 x) ⟨0, rfl⟩ ?_
      have heq : witnessObj.f ⟨1, by decide⟩ x - witnessObj.f 0 x = allOnesVec 2 := by
        ext j
        simp [witnessObj]
      rw [heq]
      exact mem_interior_allOnesVec 2
  · subst hy
    exact coneMinSet_subset_coneWMinSet (isRegular_stdCone 2).isSalient (witnessObj.eval x)
      (coneMinSet_witnessObj x ▸ Set.mem_singleton _)

theorem partitionSet_witnessObj (x : EuclidVec 1) :
    partitionSet witnessObj (stdCone 2) x = {[0]} := by
  ext a
  rw [Finset.mem_singleton, mem_partitionSet_iff]
  refine ⟨fun ⟨hpw, hlen, hsub, _⟩ ↦ ?_, fun ha ↦ ?_⟩
  · have hmin_val : minValFinset witnessObj (stdCone 2) x = {witnessObj.f 0 x} := by
      ext z
      rw [mem_minValFinset_iff, coneMinSet_witnessObj, Finset.mem_singleton, Set.mem_singleton_iff]
    have hw1 : minCard witnessObj (stdCone 2) x = 1 := by
      rw [minCard_eq_card_minValFinset, hmin_val, Finset.card_singleton]
    rw [hw1] at hlen
    obtain ⟨i₀, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hi₀ := mem_activeMinIdx_iff.mp (hsub i₀ List.mem_cons_self)
    rw [coneMinSet_witnessObj, Set.mem_singleton_iff] at hi₀
    fin_cases i₀
    · rfl
    · have hc := congrArg (fun z : EuclidVec 2 ↦ z.ofLp 0) hi₀
      simp [witnessObj] at hc
  · subst ha
    have hmin_val : minValFinset witnessObj (stdCone 2) x = {witnessObj.f 0 x} := by
      ext z
      rw [mem_minValFinset_iff, coneMinSet_witnessObj, Finset.mem_singleton, Set.mem_singleton_iff]
    have hw1 : minCard witnessObj (stdCone 2) x = 1 := by
      rw [minCard_eq_card_minValFinset, hmin_val, Finset.card_singleton]
    refine ⟨List.pairwise_singleton _ _, by simp [hw1], fun i hi ↦ ?_,
      fun z hz ↦ ?_⟩
    · rw [List.mem_singleton.mp hi, mem_activeMinIdx_iff, coneMinSet_witnessObj]
      rfl
    · rw [coneMinSet_witnessObj, Set.mem_singleton_iff] at hz
      exact ⟨0, List.mem_singleton.mpr rfl, hz.symm⟩

/-- Scalar iterate sequence `x_0 = 1`, `x_{k+1} = x_k / (k + 3)` for `witnessRun`. -/
noncomputable def witnessXVal : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k : ℝ) + 3)⁻¹ * witnessXVal k

theorem witnessXVal_pos (k : ℕ) : 0 < witnessXVal k := by
  induction k with
  | zero => simp [witnessXVal]
  | succ k ih =>
    simp only [witnessXVal]
    positivity

theorem witnessXVal_le_inv (k : ℕ) : witnessXVal k ≤ ((k : ℝ) + 1)⁻¹ := by
  induction k with
  | zero => simp [witnessXVal]
  | succ k ih =>
    simp only [witnessXVal]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    calc
      ((k : ℝ) + 3)⁻¹ * witnessXVal k
        ≤ ((k : ℝ) + 3)⁻¹ * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hk3.le)
      _ ≤ ((k : ℝ) + 2)⁻¹ := by
          rw [← mul_inv, inv_le_inv₀ (mul_pos hk3 hk1) hk2]
          nlinarith
      _ = (((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by push_cast; ring

theorem tendsto_witnessXVal : Tendsto witnessXVal atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (witnessXVal_pos k).le) witnessXVal_le_inv ?_
  have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  exact h1.congr fun k ↦ by push_cast; rfl

/-- Explicit Hessian approximation sequence `B_k^i = (1 + (k + 2)⁻¹) I_1 ⊗ e` for `witnessRun`. -/
noncomputable def witnessB (k : ℕ) (_i : Fin 2) : HessianApprox 1 2 :=
  scalarHessianApprox (allOnesVec 2) (Matrix.of fun _ _ : Fin 1 ↦ 1 + ((k : ℝ) + 2)⁻¹)

theorem posDef_witnessMat (k : ℕ) :
    (Matrix.of fun _ _ : Fin 1 ↦ 1 + ((k : ℝ) + 2)⁻¹).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext r c
    fin_cases r; fin_cases c; rfl
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
    have hpos_c : 0 < 1 + ((k : ℝ) + 2)⁻¹ := by positivity
    nlinarith

private theorem gerstewitz_smul_allOnesVec (c : ℝ) :
    (stdCone 2).gerstewitz (allOnesVec 2) (c • allOnesVec 2) = c := by
  have htop : stdCone 2 ≠ ⊤ := ProperCone.ne_top_of_isSalient (isRegular_stdCone 2).isSalient
  have he := mem_interior_allOnesVec 2
  have h := ProperCone.gerstewitz_add_smul htop he 0 c
  simpa [ProperCone.gerstewitz_zero htop he] using h

private theorem xiFunc_witness_apply (k : ℕ) (x u : EuclidVec 1) :
    xiFunc witnessObj (stdCone 2) (allOnesVec 2) (witnessB k) x [0] u =
      x.ofLp 0 * u.ofLp 0 + 2⁻¹ * (1 + ((k : ℝ) + 2)⁻¹) * (u.ofLp 0) ^ 2 := by
  rw [xiFunc_eq_sup' (List.cons_ne_nil 0 [])]
  have hfin : ([0] : List (Fin 2)).toFinset = {0} := rfl
  simp only [hfin, Finset.sup'_singleton]
  have hvec : fderiv ℝ (witnessObj.f 0) x u + (2⁻¹ : ℝ) • quadEval (witnessB k 0) u =
      (x.ofLp 0 * u.ofLp 0 + 2⁻¹ * (1 + ((k : ℝ) + 2)⁻¹) * (u.ofLp 0) ^ 2) • allOnesVec 2 := by
    ext j
    rw [fderiv_witnessObj 0]
    simp only [witnessHess, witnessLin, witnessB, smul_apply, ContinuousLinearMap.smulRight_apply,
      euclidCoord_apply, quadEval_scalarHessianApprox, dotProduct, mulVec, Fin.sum_univ_one,
      Matrix.of_apply, WithLp.ofLp_add, WithLp.ofLp_smul, allOnesVec_ofLp, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec, gerstewitz_smul_allOnesVec]

/-- Explicit infinite nonstationary `QuasiNewtonRun` on `witnessObj` with `β = 1/4` and `ν = 1/2`
starting at `x_0 = (1) ≠ (0)`. -/
noncomputable def witnessRun :
    QuasiNewtonRun witnessObj (stdCone 2) (allOnesVec 2) (1 / 4) (1 / 2) where
  x k := (witnessXVal k) • allOnesVec 1
  B := witnessB
  a _ := [0]
  u k := (-(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k) • allOnesVec 1
  q _ := 0
  posDef_B k i := isKPosDef_scalarHessianApprox_of_posDef
    (interior_subset (mem_interior_allOnesVec 2)) (posDef_witnessMat k)
  a_mem k := by simp [partitionSet_witnessObj]
  eq_phi k := by
    classical
    have hmin : ∀ u : EuclidVec 1,
        xiFunc witnessObj (stdCone 2) (allOnesVec 2) (witnessB k)
          ((witnessXVal k) • allOnesVec 1) [0]
          ((-(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k) • allOnesVec 1) ≤
        xiFunc witnessObj (stdCone 2) (allOnesVec 2) (witnessB k)
          ((witnessXVal k) • allOnesVec 1) [0] u := by
      intro u
      rw [xiFunc_witness_apply, xiFunc_witness_apply]
      simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one]
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hdiff_sq :
          (witnessXVal k * u.ofLp 0 + 2⁻¹ * (1 + ((k : ℝ) + 2)⁻¹) * (u.ofLp 0) ^ 2) -
          (witnessXVal k * (-(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k) +
            2⁻¹ * (1 + ((k : ℝ) + 2)⁻¹) *
              (-(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k) ^ 2) =
          (((k : ℝ) + 3) / (2 * ((k : ℝ) + 2))) *
            (u.ofLp 0 + (((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k) ^ 2 := by
        field_simp [hk2.ne', hk3.ne']
        ring
      have hnn : 0 ≤ (((k : ℝ) + 3) / (2 * ((k : ℝ) + 2))) *
          (u.ofLp 0 + (((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k) ^ 2 := by positivity
      linarith
    have hpart : partitionSet witnessObj (stdCone 2) ((witnessXVal k) • allOnesVec 1) = {[0]} :=
      partitionSet_witnessObj _
    rw [phiFunc_eq_sInf_of_partitionSet_eq_singleton hpart]
    refine le_antisymm ?_ ?_
    · exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hmin)
    · exact csInf_le ⟨_, Set.forall_mem_range.mpr hmin⟩ (Set.mem_range_self _)
  u_ne_zero k := by
    intro h0
    have hc := congrArg (fun z : EuclidVec 1 ↦ z.ofLp 0) h0
    simp only [WithLp.ofLp_smul, allOnesVec_ofLp, Pi.smul_apply, smul_eq_mul, mul_one,
      WithLp.ofLp_zero, Pi.zero_apply] at hc
    have hpos : 0 < (((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k :=
      mul_pos (by positivity) (witnessXVal_pos k)
    linarith
  isLeast_q k := by
    refine ⟨?_, fun q _ ↦ Nat.zero_le q⟩
    rw [Set.mem_ofPred_eq, pow_zero]
    intro i hi
    have hi0 : i = 0 := List.mem_singleton.mp hi
    subst hi0
    rw [coneLe_iff, mem_stdCone_iff, fderiv_witnessObj 0]
    intro j
    simp only [witnessObj, witnessHess, witnessLin, smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, allOnesVec_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, Fin.val_zero, Nat.cast_zero, add_zero]
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have halg : (2⁻¹ * witnessXVal k ^ 2 +
        1 / 4 * (witnessXVal k * (-(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k))) -
        2⁻¹ * (witnessXVal k + 1 * (-(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k)) ^ 2 =
        (((k : ℝ) + 3) * ((k : ℝ) + 4) - 2) / (4 * ((k : ℝ) + 3) ^ 2) * witnessXVal k ^ 2 := by
      field_simp [hk3.ne']
      ring
    rw [halg]
    have hnum : 0 ≤ ((k : ℝ) + 3) * ((k : ℝ) + 4) - 2 := by nlinarith
    positivity
  x_succ k := by
    ext j
    simp only [witnessXVal, pow_zero, one_smul, WithLp.ofLp_add, WithLp.ofLp_smul,
      allOnesVec_ofLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    field_simp [hk3.ne']
    ring

/-- **Joint-Hypothesis Non-Vacuity Theorem**:
Simultaneous concrete instantiation of `IsWeakMinSOP`, Theorem 3.4 (`IsLocalWeakMinVOP`),
Theorem 4.3 (`¬ IsStationarySOP` along all iterates), Theorem 5.3a & 5.3b (`IsRegularPoint`,
`IsPartitionRegularPoint`, cluster-point stationarity), and Theorem 5.6 (`β = 1/4 ∈ (0, 1/2)`,
`ν = 1/2 ∈ (0, 1)`, Dennis–Moré `→ 0`, eventual unit step `t_k = 1`, and Q-superlinear
convergence to `xBar = 0` from `x_0 ≠ 0`). -/
theorem joint_headline_witness :
    let F := witnessObj
    let K := stdCone 2
    let e := allOnesVec 2
    let run := witnessRun
    K.IsRegular ∧
      e ∈ interior (K : Set (EuclidVec 2)) ∧
      run.x 0 ≠ 0 ∧
      (∀ k, ¬ IsStationarySOP F K (run.x k)) ∧
      IsWeakMinSOP F K 0 ∧
      (∀ a ∈ partitionSet F K 0, IsLocalWeakMinVOP F K a 0) ∧
      IsPartitionRegularPoint F K 0 ∧
      IsStationarySOP F K 0 ∧
      Tendsto run.x atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, run.q k = 0 ∧ run.stepLength k = 1) ∧
      Tendsto (fun k ↦ ‖run.x (k + 1) - 0‖ / ‖run.x k - 0‖) atTop (𝓝 0) := by
  have hregK := isRegular_stdCone 2
  have he := mem_interior_allOnesVec 2
  have hx0_ne : witnessRun.x 0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : EuclidVec 1 ↦ z.ofLp 0) h0
    simp [witnessRun, witnessXVal] at hc
  have hnonstat : ∀ k, ¬ IsStationarySOP witnessObj (stdCone 2) (witnessRun.x k) := fun k ↦
    (nonstationary_iff_phi_lt_zero_and_u_ne_zero hregK.isSalient he (witnessRun.posDef_B k)
      (witnessRun.a_mem k) (witnessRun.eq_phi k).symm).2.2.mp (witnessRun.u_ne_zero k)
  have hwmin0 : IsWeakMinSOP witnessObj (stdCone 2) 0 := by
    intro x hlt
    obtain ⟨y₀, ⟨i, hi⟩, k_vec, hk_int, hsum⟩ := hlt ⟨0, rfl⟩
    subst hi
    dsimp only at hsum
    rw [mem_interior_stdCone_iff] at hk_int
    have h0 := hk_int 0
    have heq0 := congrArg (fun z : EuclidVec 2 ↦ z.ofLp 0) hsum
    simp only [witnessObj, euclidCoord_apply, WithLp.ofLp_zero, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Fin.val_zero, Nat.cast_zero,
      add_zero, zero_smul, WithLp.ofLp_add, WithLp.ofLp_smul, allOnesVec_ofLp, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_one] at heq0
    have hnn : 0 ≤ 2⁻¹ * (x.ofLp 0) ^ 2 + (i.1 : ℝ) := by positivity
    linarith
  have hvop0 : ∀ a ∈ partitionSet witnessObj (stdCone 2) 0,
      IsLocalWeakMinVOP witnessObj (stdCone 2) a 0 :=
    (isLocalWeakMinSOP_iff_forall_vop hregK.isSalient).mp hwmin0.isLocalWeakMinSOP
  have hpreg0 : IsPartitionRegularPoint witnessObj (stdCone 2) 0 := by
    refine ⟨⟨?_, ?_⟩, Filter.Eventually.of_forall fun x ↦ by simp [partitionSet_witnessObj]⟩
    · rw [coneMinSet_witnessObj, coneWMinSet_witnessObj]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hmin_x : ∀ y, minValFinset witnessObj (stdCone 2) y = {witnessObj.f 0 y} := fun y ↦ by
        ext z
        rw [mem_minValFinset_iff, coneMinSet_witnessObj, Finset.mem_singleton,
          Set.mem_singleton_iff]
      rw [minCard_eq_card_minValFinset, minCard_eq_card_minValFinset, hmin_x x, hmin_x 0,
        Finset.card_singleton, Finset.card_singleton]
  have hx_tend : Tendsto witnessRun.x atTop (𝓝 0) := by
    simpa [witnessRun, zero_smul] using tendsto_witnessXVal.smul_const (allOnesVec 1)
  have hcoerc : ∀ k i u,
      ConeLe (stdCone 2) ((1 * ‖u‖ ^ 2) • allOnesVec 2) (quadEval (witnessRun.B k i) u) := by
    intro k i u
    rw [coneLe_iff, mem_stdCone_iff]
    intro j
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [witnessRun, witnessB, quadEval_scalarHessianApprox, dotProduct, mulVec,
      Fin.sum_univ_one, Matrix.of_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, allOnesVec_ofLp,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg]
    have hpos_inv : 0 ≤ ((k : ℝ) + 2)⁻¹ * (u.ofLp 0) ^ 2 := by positivity
    nlinarith
  have hB_bdd : ∀ k i l r c, |witnessRun.B k i l r c| ≤ 2 := by
    intro k i l r c
    fin_cases r; fin_cases c
    simp only [witnessRun, witnessB, scalarHessianApprox_apply, allOnesVec_ofLp, one_smul,
      Matrix.of_apply]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk2
    have hpos : 0 ≤ 1 + ((k : ℝ) + 2)⁻¹ := by positivity
    rw [abs_of_nonneg hpos]
    linarith
  have hstat0 : IsStationarySOP witnessObj (stdCone 2) 0 :=
    isStationarySOP_of_partitionRegular_clusterPt hregK.isSalient he
      (by norm_num) (by norm_num) witnessRun hx_tend.mapClusterPt hpreg0 zero_lt_one hcoerc hB_bdd
  have hDM : ∀ i ∈ ([0] : List (Fin 2)), Tendsto
      (fun k ↦ ‖(fderiv ℝ (fderiv ℝ (witnessObj.f i)) (witnessRun.x k) -
        hessianCLM (witnessRun.B k i)) (witnessRun.u k)‖ / ‖witnessRun.u k‖)
      atTop (𝓝 0) := by
    intro i _
    have hcongr : (fun k ↦ ‖(fderiv ℝ (fderiv ℝ (witnessObj.f i)) (witnessRun.x k) -
          hessianCLM (witnessRun.B k i)) (witnessRun.u k)‖ / ‖witnessRun.u k‖) =
        fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ * ‖allOnesVec 2‖ := by
      ext k
      rw [fderiv2_witnessObj]
      let c_k : ℝ := -(((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k
      have hc_neg : c_k < 0 := by
        dsimp [c_k]
        have hp : 0 < (((k : ℝ) + 2) / ((k : ℝ) + 3)) * witnessXVal k :=
          mul_pos (by positivity) (witnessXVal_pos k)
        linarith
      have hu_norm : ‖witnessRun.u k‖ = |c_k| := by
        change ‖c_k • allOnesVec 1‖ = |c_k|
        rw [norm_smul, Real.norm_eq_abs, norm_allOnesVec_one, mul_one]
      have hdiff_clm : (witnessHess - hessianCLM (witnessRun.B k i)) (witnessRun.u k) =
          (-(((k : ℝ) + 2)⁻¹ * c_k)) • witnessLin := by
        ext v j
        simp only [sub_apply, smul_apply, witnessHess, witnessLin,
          witnessRun, witnessB, hessianCLM_apply_ofLp, ContinuousLinearMap.smulRight_apply,
          euclidCoord_apply, scalarHessianApprox_apply, allOnesVec_ofLp, one_smul, dotProduct,
          mulVec, Fin.sum_univ_one, Matrix.of_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [c_k]
        ring
      have hnorm_wlin : ‖witnessLin‖ = ‖allOnesVec 2‖ := by
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
          have hv_eq : |v.ofLp 0| = ‖v‖ := by
            have hsq : ‖v‖ ^ 2 = |v.ofLp 0| ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
            exact ((sq_eq_sq₀ (norm_nonneg v) (abs_nonneg _)).mp hsq).symm
          simp only [witnessLin, ContinuousLinearMap.smulRight_apply, euclidCoord_apply,
            norm_smul, Real.norm_eq_abs, hv_eq]
          exact le_of_eq (mul_comm _ _)
        · have hle := witnessLin.le_opNorm (allOnesVec 1)
          have hw1 : witnessLin (allOnesVec 1) = allOnesVec 2 := by
            ext j; simp [witnessLin]
          rw [hw1, norm_allOnesVec_one, mul_one] at hle
          exact hle
      rw [hdiff_clm, norm_smul, Real.norm_eq_abs, hnorm_wlin, hu_norm,
        abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)]
      have hc_abs : |c_k| ≠ 0 := abs_ne_zero.mpr hc_neg.ne
      field_simp [hc_abs]
    rw [hcongr]
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      exact h1.congr fun k ↦ by push_cast; rfl
    simpa [zero_mul] using hinv.mul_const ‖allOnesVec 2‖
  have hq_bdd : ∀ k i u,
      ConeLe (stdCone 2) (quadEval (witnessRun.B k i) u)
        (((3 / 2 : ℝ) * ‖u‖ ^ 2) • allOnesVec 2) := by
    intro k i u
    rw [coneLe_iff, mem_stdCone_iff]
    intro j
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [witnessRun, witnessB, quadEval_scalarHessianApprox, dotProduct, mulVec,
      Fin.sum_univ_one, Matrix.of_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, allOnesVec_ofLp,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hk2
    have hsq : 0 ≤ (u.ofLp 0) ^ 2 := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right hinv_le hsq
    linarith
  have hsuper := eventually_unit_step_and_superlinear hregK.isSalient he
    (by norm_num) (by norm_num) witnessRun hx_tend zero_lt_one hcoerc hq_bdd (by norm_num)
    (Filter.Eventually.of_forall fun _ ↦ rfl) hDM
  exact ⟨hregK, he, hx0_ne, hnonstat, hwmin0, hvop0, hpreg0, hstat0, hx_tend, hsuper.1,
    hsuper.2.2.2⟩

end JointHeadlineWitness

end Papers.arxiv_2501_04711
