module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Rinaldi, Alvise Sommariva, Marco
   Vianello, "Effective numerical integration on complex shaped elements by discrete signed
   measures", arXiv:2510.23069v1, https://arxiv.org/abs/2510.23069. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23069.SplineCurvilinear

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concrete Nonconvex and Convex Planar Spline Element Witnesses

Instantiation of `SplineBoundaryCurve` and the spline Green–Gauss–Legendre–Chebyshev quadrature
theory on two concrete non-degenerate planar curvilinear elements modeled on the shapes in
Section 3.1 of *Effective numerical integration on complex shaped elements by discrete signed
measures* (arXiv:2510.23069) under standard Lean axioms.

## Main declarations

* `omega1Witness`, `omega1Interior`: nonconvex planar spline element with 4 linear sides
  (degree `≤ 1`) and 1 two-panel cubic-spline side (degree `≤ 3`), together with its exact
  interior characterization `omega1Witness_interiorℂ_eq`, nonconvexity proof
  `not_convex_omega1Domain`, minimal bounding box `[0, 2] × [0, 2]`, exact polynomial
  quadrature `omega1Witness_exact`, and `n`-independent `L^2` stability bound
  `omega1Witness_absCont_stability_explicit`.
* `omega2Witness`, `omega2Interior`: convex planar spline element with 6 linear sides
  (degree `≤ 1`) and 1 curved cubic-spline side (degree `≤ 3`), together with its exact interior
  characterization `omega2Witness_interiorℂ_eq`, convexity proof `convex_omega2Domain`, exact
  polynomial quadrature `omega2Witness_exact`, and `n`-independent `L^2` stability bound
  `omega2Witness_absCont_stability`.

## Source correspondence

* `main_arxiv.tex` (arXiv:2510.23069v1):
  - Section 3.1, `\Omega_1` (4 linear sides + 1 cubic-spline side, nonconvex, L307):
    `omega1Witness`, `omega1Interior`, `omega1Witness_interiorℂ_eq`, `not_convex_omega1Domain`,
    `omega1Witness_exact`, `omega1Witness_absCont_stability_explicit`.
  - Section 3.1, `\Omega_2` (6 linear sides + 1 cubic-spline side, convex, L308):
    `omega2Witness`, `omega2Interior`, `omega2Witness_interiorℂ_eq`, `convex_omega2Domain`,
    `omega2Witness_exact`, `omega2Witness_absCont_stability`.

## Formalization Notes

* Because exact numerical vertex and knot coordinates for `\Omega_1` and `\Omega_2` live only in
  external `.eps` figures and MATLAB/Python scripts absent from `main_arxiv.tex:305–310`,
  `omega1Witness` and `omega2Witness` instantiate explicit non-degenerate witness elements matching
  the compiled TeX side counts, spline degrees, and (non)convexity descriptions.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset Polynomial Real

namespace Papers.arxiv_2510_23069

/-! ### Shared Geometry Helpers -/

private lemma continuousOn_Icc_glue {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hf1 : ContinuousOn f (Set.Icc a m)) (hf2 : ContinuousOn f (Set.Icc m b)) :
    ContinuousOn f (Set.Icc a b) := by
  rw [← Set.Icc_union_Icc_eq_Icc ham hmb]
  exact hf1.union_of_isClosed hf2 isClosed_Icc isClosed_Icc

private lemma continuous_complex_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t : ℝ ↦ (⟨f t, g t⟩ : ℂ)) := by
  have heq : (fun t : ℝ ↦ (⟨f t, g t⟩ : ℂ)) =
      fun t : ℝ ↦ (f t : ℂ) + (g t : ℂ) * Complex.I := by
    ext t; exact Complex.mk_eq_add_mul_I (f t) (g t)
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private lemma strictSubdiv_two {a b : ℝ} (hab : a < b) :
    Order.IsStrictIntervalSubdivision ![a, b] a b := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl⟩

private lemma strictSubdiv_three {a m b : ℝ} (ham : a < m) (hmb : m < b) :
    Order.IsStrictIntervalSubdivision ![a, m, b] a b := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> dsimp at * <;> try contradiction
  · exact ham
  · exact ham.trans hmb
  · exact hmb

private lemma notMem_filledHull_of_ray {C : Set ℂ} {z d : ℂ} (hd : d ≠ 0)
    (hdisj : ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) * d ∉ C) : z ∉ TauCeti.filledHull C := by
  intro hz
  let r : ℝ → ℂ := fun t ↦ z + (t : ℂ) * d
  have hcont : Continuous r := by fun_prop
  have hpre : IsPreconnected (r '' Set.Ici 0) :=
    isPreconnected_Ici.image r hcont.continuousOn
  have hsub : r '' Set.Ici 0 ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hdisj t ht
  have hz_mem : z ∈ r '' Set.Ici 0 := ⟨0, Set.mem_Ici.mpr le_rfl, by simp [r]⟩
  have hcomp : r '' Set.Ici 0 ⊆ connectedComponentIn Cᶜ z :=
    hpre.subset_connectedComponentIn hz_mem hsub
  obtain ⟨R, hR⟩ := ((TauCeti.mem_filledHull_iff.mp hz).subset hcomp).subset_closedBall 0
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t : ℝ := (|R| + ‖z‖ + 1) / ‖d‖
  have ht : 0 ≤ t := by positivity
  have hmem := Metric.mem_closedBall.mp (hR ⟨t, ht, rfl⟩)
  rw [dist_zero_right] at hmem
  have hnorm : ‖(t : ℂ) * d‖ - ‖z‖ ≤ ‖z + (t : ℂ) * d‖ := by
    have htri := norm_add_le (z + (t : ℂ) * d) (-z)
    simp only [add_neg_cancel_comm, norm_neg] at htri
    linarith
  have htd : ‖(t : ℂ) * d‖ = |R| + ‖z‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    simp only [t]
    field_simp [hd_pos.ne']
  linarith [le_abs_self R]

private lemma complex_linear_image_convex {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ (complexToEuclidean2 '' S) := by
  let L : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := complexToEuclidean2
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [complexToEuclidean2_apply]
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [complexToEuclidean2_apply] }
  exact hS.linear_image L

/-! ### Nonconvex 5-Sided Spline Element (`omega1Witness`) -/

section OmegaOne

/-- Continuous upper boundary height for the nonconvex 5-sided element: a `C²` two-panel cubic
spline on `[0, 1]` dipping to `1` at `x = 1/2`, followed by the constant segment `y = 2` on
`[1, 2]`. -/
def omega1Height (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 2 - 12 * x ^ 2 + 16 * x ^ 3
  else if x ≤ 1 then 2 - 12 * (1 - x) ^ 2 + 16 * (1 - x) ^ 3
  else 2

private lemma continuous_omega1Height : Continuous omega1Height := by
  have hc1 : ContinuousOn omega1Height (Set.Iic (1 / 2)) := by
    refine (Continuous.continuousOn (by fun_prop :
      Continuous fun x : ℝ ↦ 2 - 12 * x ^ 2 + 16 * x ^ 3)).congr fun x hx ↦ ?_
    unfold omega1Height
    split_ifs <;> first | rfl | (exfalso; linarith [Set.mem_Iic.mp hx])
  have hc2 : ContinuousOn omega1Height (Set.Icc (1 / 2) 1) := by
    refine (Continuous.continuousOn (by fun_prop :
      Continuous fun x : ℝ ↦ 2 - 12 * (1 - x) ^ 2 + 16 * (1 - x) ^ 3)).congr fun x hx ↦ ?_
    unfold omega1Height
    split_ifs with h1 h2
    · have hhalf : x = 1 / 2 := le_antisymm h1 (Set.mem_Icc.mp hx).1
      subst hhalf; norm_num
    · rfl
    · exfalso; exact h2 (Set.mem_Icc.mp hx).2
  have hc3 : ContinuousOn omega1Height (Set.Ici 1) := by
    refine (continuousOn_const (c := (2 : ℝ))).congr fun x hx ↦ ?_
    unfold omega1Height
    split_ifs with h1 h2
    · exfalso; linarith [Set.mem_Ici.mp hx]
    · have h1' : x = 1 := le_antisymm h2 (Set.mem_Ici.mp hx)
      subst h1'; norm_num
    · rfl
  have hc12 : ContinuousOn omega1Height (Set.Iic 1) := by
    rw [← Set.Iic_union_Icc_eq_Iic (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
  have hc123 : ContinuousOn omega1Height Set.univ := by
    rw [← Set.Iic_union_Ici (a := (1 : ℝ))]
    exact hc12.union_of_isClosed hc3 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp hc123

private lemma omega1Height_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ omega1Height x := by
  unfold omega1Height
  split_ifs with h1 h2
  · have hid : 2 - 12 * x ^ 2 + 16 * x ^ 3 - 1 = (1 - 2 * x) ^ 2 * (1 + 4 * x) := by ring
    have hnn : 0 ≤ (1 - 2 * x) ^ 2 * (1 + 4 * x) := by positivity
    linarith
  · have hgt : 1 / 2 < x := lt_of_not_ge h1
    have hid : 2 - 12 * (1 - x) ^ 2 + 16 * (1 - x) ^ 3 - 1 =
        (2 * x - 1) ^ 2 * (5 - 4 * x) := by ring
    have h5 : 0 ≤ 5 - 4 * x := by linarith
    have hnn : 0 ≤ (2 * x - 1) ^ 2 * (5 - 4 * x) := by positivity
    linarith
  · norm_num

private lemma omega1Height_le_two {x : ℝ} : omega1Height x ≤ 2 := by
  unfold omega1Height
  split_ifs with h1 h2
  · have hid : 2 - (2 - 12 * x ^ 2 + 16 * x ^ 3) = 4 * x ^ 2 * (3 - 4 * x) := by ring
    have h3 : 0 ≤ 3 - 4 * x := by linarith
    have hnn : 0 ≤ 4 * x ^ 2 * (3 - 4 * x) := by positivity
    linarith
  · have hgt : 1 / 2 < x := lt_of_not_ge h1
    have hid : 2 - (2 - 12 * (1 - x) ^ 2 + 16 * (1 - x) ^ 3) =
        4 * (1 - x) ^ 2 * (4 * x - 1) := by ring
    have h4 : 0 ≤ 4 * x - 1 := by linarith
    have hnn : 0 ≤ 4 * (1 - x) ^ 2 * (4 * x - 1) := by positivity
    linarith
  · norm_num

/-- Boundary parametrization of the nonconvex 5-sided spline element on `[0, 5]`. -/
def omega1Gamma (u : ℝ) : ℂ :=
  if u ≤ 1 then ⟨2 * u, 0⟩
  else if u ≤ 2 then ⟨2, 2 * (u - 1)⟩
  else if u ≤ 3 then ⟨4 - u, 2⟩
  else if u ≤ 7 / 2 then ⟨4 - u, 2 - 12 * (u - 3) ^ 2 + 16 * (u - 3) ^ 3⟩
  else if u ≤ 4 then ⟨4 - u, 2 - 12 * (4 - u) ^ 2 + 16 * (4 - u) ^ 3⟩
  else ⟨0, 2 * (5 - u)⟩

/-- Outer arc parameter partition `[0, 1, 2, 3, 4, 5]` for `omega1Witness`. -/
def omega1T : Fin 6 → ℝ := fun i ↦ (i : ℝ)
/-- Polynomial degree bounds `[1, 1, 1, 3, 1]` on the five boundary arcs of `omega1Witness`. -/
def omega1Delta : Fin 5 → ℕ := ![1, 1, 1, 3, 1]
/-- Number of spline panels `[1, 1, 1, 2, 1]` per arc of `omega1Witness`. -/
@[expose] def omega1M : Fin 5 → ℕ := ![1, 1, 1, 2, 1]

/-- Panel subpartitions for the five boundary arcs of `omega1Witness`. -/
def omega1S : (k : Fin 5) → Fin (omega1M k + 1) → ℝ
  | ⟨0, _⟩ => ![0, 1]
  | ⟨1, _⟩ => ![1, 2]
  | ⟨2, _⟩ => ![2, 3]
  | ⟨3, _⟩ => ![3, 7 / 2, 4]
  | ⟨4, _⟩ => ![4, 5]

/-- Piecewise polynomial `x`-coordinate pieces for `omega1Witness`. -/
def omega1Phi : (k : Fin 5) → Fin (omega1M k) → ℝ[X]
  | ⟨0, _⟩ => ![2 * Polynomial.X]
  | ⟨1, _⟩ => ![Polynomial.C 2]
  | ⟨2, _⟩ => ![Polynomial.C 4 - Polynomial.X]
  | ⟨3, _⟩ => ![Polynomial.C 4 - Polynomial.X, Polynomial.C 4 - Polynomial.X]
  | ⟨4, _⟩ => ![0]

/-- Piecewise polynomial `y`-coordinate pieces for `omega1Witness`. -/
def omega1Psi : (k : Fin 5) → Fin (omega1M k) → ℝ[X]
  | ⟨0, _⟩ => ![0]
  | ⟨1, _⟩ => ![2 * (Polynomial.X - Polynomial.C 1)]
  | ⟨2, _⟩ => ![Polynomial.C 2]
  | ⟨3, _⟩ =>
    ![Polynomial.C 2 - Polynomial.C 12 * (Polynomial.X - Polynomial.C 3) ^ 2 +
        Polynomial.C 16 * (Polynomial.X - Polynomial.C 3) ^ 3,
      Polynomial.C 2 - Polynomial.C 12 * (Polynomial.C 4 - Polynomial.X) ^ 2 +
        Polynomial.C 16 * (Polynomial.C 4 - Polynomial.X) ^ 3]
  | ⟨4, _⟩ => ![2 * (Polynomial.C 5 - Polynomial.X)]

private lemma omega1Gamma_eq_arc0 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    omega1Gamma u = ⟨2 * u, 0⟩ := by
  unfold omega1Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega1Gamma_eq_arc1 {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) :
    omega1Gamma u = ⟨2, 2 * (u - 1)⟩ := by
  unfold omega1Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega1Gamma_eq_arc2 {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 3) :
    omega1Gamma u = ⟨4 - u, 2⟩ := by
  unfold omega1Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega1Gamma_eq_arc3a {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (7 / 2)) :
    omega1Gamma u = ⟨4 - u, 2 - 12 * (u - 3) ^ 2 + 16 * (u - 3) ^ 3⟩ := by
  unfold omega1Gamma
  split_ifs with h1 h2 h3 h4
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · have hu3 : u = 3 := le_antisymm h3 hu.1
    subst hu3; norm_num
  · rfl
  · exfalso; linarith [hu.2]
  · exfalso; linarith [hu.2]

private lemma omega1Gamma_eq_arc3b {u : ℝ} (hu : u ∈ Set.Icc (7 / 2 : ℝ) 4) :
    omega1Gamma u = ⟨4 - u, 2 - 12 * (4 - u) ^ 2 + 16 * (4 - u) ^ 3⟩ := by
  unfold omega1Gamma
  split_ifs with h1 h2 h3 h4 h5
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · have hu35 : u = 7 / 2 := le_antisymm h4 hu.1
    subst hu35; norm_num
  · rfl
  · exfalso; linarith [hu.2]

private lemma omega1Gamma_eq_arc4 {u : ℝ} (hu : u ∈ Set.Icc (4 : ℝ) 5) :
    omega1Gamma u = ⟨0, 2 * (5 - u)⟩ := by
  unfold omega1Gamma
  split_ifs with h1 h2 h3 h4 h5
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · have hu4 : u = 4 := le_antisymm h5 hu.1
    subst hu4; norm_num
  · rfl

private lemma omega1Gamma_eq_height {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 4) :
    omega1Gamma u = ⟨4 - u, omega1Height (4 - u)⟩ := by
  rcases le_or_gt u 3 with hu3 | hu3
  · rw [omega1Gamma_eq_arc2 ⟨hu.1, hu3⟩]
    unfold omega1Height
    split_ifs with h1 h2
    · exfalso; linarith
    · have hu3' : u = 3 := le_antisymm hu3 (by linarith)
      subst hu3'; norm_num
    · rfl
  · rcases le_or_gt u (7 / 2) with hu35 | hu35
    · rw [omega1Gamma_eq_arc3a ⟨hu3.le, hu35⟩]
      unfold omega1Height
      split_ifs with h1 h2
      · have hu35' : u = 7 / 2 := le_antisymm hu35 (by linarith)
        subst hu35'; norm_num
      · apply Complex.ext
        · rfl
        · dsimp; ring
      · exfalso; linarith
    · rw [omega1Gamma_eq_arc3b ⟨hu35.le, hu.2⟩]
      unfold omega1Height
      split_ifs <;> first | rfl | (exfalso; linarith)

private lemma continuousOn_omega1Gamma : ContinuousOn omega1Gamma (Set.Icc 0 5) := by
  have hc0 : ContinuousOn omega1Gamma (Set.Icc 0 1) :=
    (continuous_complex_mk (by fun_prop) continuous_const).continuousOn.congr
      fun _ hu ↦ omega1Gamma_eq_arc0 hu
  have hc1 : ContinuousOn omega1Gamma (Set.Icc 1 2) :=
    (continuous_complex_mk continuous_const (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega1Gamma_eq_arc1 hu
  have hc2 : ContinuousOn omega1Gamma (Set.Icc 2 3) :=
    (continuous_complex_mk (by fun_prop) continuous_const).continuousOn.congr
      fun _ hu ↦ omega1Gamma_eq_arc2 hu
  have hc3a : ContinuousOn omega1Gamma (Set.Icc 3 (7 / 2)) :=
    (continuous_complex_mk (by fun_prop) (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega1Gamma_eq_arc3a hu
  have hc3b : ContinuousOn omega1Gamma (Set.Icc (7 / 2) 4) :=
    (continuous_complex_mk (by fun_prop) (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega1Gamma_eq_arc3b hu
  have hc4 : ContinuousOn omega1Gamma (Set.Icc 4 5) :=
    (continuous_complex_mk continuous_const (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega1Gamma_eq_arc4 hu
  exact continuousOn_Icc_glue (by norm_num) (by norm_num)
    (continuousOn_Icc_glue (by norm_num) (by norm_num) hc0 hc1)
    (continuousOn_Icc_glue (by norm_num) (by norm_num) hc2
      (continuousOn_Icc_glue (by norm_num) (by norm_num)
        (continuousOn_Icc_glue (by norm_num) (by norm_num) hc3a hc3b) hc4))

private lemma injOn_omega1Gamma : Set.InjOn omega1Gamma (Set.Ico 0 5) := by
  have hht2 : omega1Height 2 = 2 := by norm_num [omega1Height]
  intro u hu v hv huv
  have hr := congrArg Complex.re huv
  have hi := congrArg Complex.im huv
  rcases lt_or_ge u 1 with hu1 | hu1 <;> rcases lt_or_ge v 1 with hv1 | hv1
  · rw [omega1Gamma_eq_arc0 ⟨hu.1, hu1.le⟩, omega1Gamma_eq_arc0 ⟨hv.1, hv1.le⟩] at hr
    linarith
  · rw [omega1Gamma_eq_arc0 ⟨hu.1, hu1.le⟩] at hr hi
    rcases lt_or_ge v 2 with hv2 | hv2
    · rw [omega1Gamma_eq_arc1 ⟨hv1, hv2.le⟩] at hr; linarith
    · rcases le_or_gt v 4 with hv4 | hv4
      · rw [omega1Gamma_eq_height ⟨hv2, hv4⟩] at hi
        have := omega1Height_ge_one (x := 4 - v) (by linarith)
        dsimp at hi; linarith
      · rw [omega1Gamma_eq_arc4 ⟨hv4.le, hv.2.le⟩] at hi; dsimp at hi; linarith [hv.2]
  · rw [omega1Gamma_eq_arc0 ⟨hv.1, hv1.le⟩] at hr hi
    rcases lt_or_ge u 2 with hu2 | hu2
    · rw [omega1Gamma_eq_arc1 ⟨hu1, hu2.le⟩] at hr; linarith
    · rcases le_or_gt u 4 with hu4 | hu4
      · rw [omega1Gamma_eq_height ⟨hu2, hu4⟩] at hi
        have := omega1Height_ge_one (x := 4 - u) (by linarith)
        dsimp at hi; linarith
      · rw [omega1Gamma_eq_arc4 ⟨hu4.le, hu.2.le⟩] at hi; dsimp at hi; linarith [hu.2]
  · rcases lt_or_ge u 2 with hu2 | hu2 <;> rcases lt_or_ge v 2 with hv2 | hv2
    · rw [omega1Gamma_eq_arc1 ⟨hu1, hu2.le⟩, omega1Gamma_eq_arc1 ⟨hv1, hv2.le⟩] at hi
      dsimp at hi; linarith
    · rw [omega1Gamma_eq_arc1 ⟨hu1, hu2.le⟩] at hr hi
      rcases le_or_gt v 4 with hv4 | hv4
      · rw [omega1Gamma_eq_height ⟨hv2, hv4⟩] at hr hi
        rcases eq_or_lt_of_le hv2 with rfl | hv2_gt
        · dsimp at hi; norm_num at hi; linarith [hht2]
        · dsimp at hr; linarith
      · rw [omega1Gamma_eq_arc4 ⟨hv4.le, hv.2.le⟩] at hr; dsimp at hr; linarith
    · rw [omega1Gamma_eq_arc1 ⟨hv1, hv2.le⟩] at hr hi
      rcases le_or_gt u 4 with hu4 | hu4
      · rw [omega1Gamma_eq_height ⟨hu2, hu4⟩] at hr hi
        rcases eq_or_lt_of_le hu2 with rfl | hu2_gt
        · dsimp at hi; norm_num at hi; linarith [hht2]
        · dsimp at hr; linarith
      · rw [omega1Gamma_eq_arc4 ⟨hu4.le, hu.2.le⟩] at hr; dsimp at hr; linarith
    · rcases lt_or_ge u 4 with hu4 | hu4 <;> rcases lt_or_ge v 4 with hv4 | hv4
      · rw [omega1Gamma_eq_height ⟨hu2, hu4.le⟩, omega1Gamma_eq_height ⟨hv2, hv4.le⟩] at hr
        dsimp at hr; linarith
      · rw [omega1Gamma_eq_height ⟨hu2, hu4.le⟩, omega1Gamma_eq_arc4 ⟨hv4, hv.2.le⟩] at hr
        dsimp at hr; linarith
      · rw [omega1Gamma_eq_arc4 ⟨hu4, hu.2.le⟩, omega1Gamma_eq_height ⟨hv2, hv4.le⟩] at hr
        dsimp at hr; linarith
      · rw [omega1Gamma_eq_arc4 ⟨hu4, hu.2.le⟩, omega1Gamma_eq_arc4 ⟨hv4, hv.2.le⟩] at hi
        dsimp at hi; linarith

/-- Proof that the 5-sided nonconvex curve satisfies `IsSplineBoundaryCurve`. -/
theorem isSplineBoundaryCurve_omega1 :
    IsSplineBoundaryCurve 0 5 omega1Gamma 5 omega1T omega1Delta omega1M omega1S
      omega1Phi omega1Psi := by
  refine ⟨by norm_num, continuousOn_omega1Gamma, by norm_num [omega1Gamma], injOn_omega1Gamma,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Order.isStrictIntervalSubdivision_iff]
    exact ⟨fun i j hij ↦ by
        dsimp [omega1T]; exact (Nat.cast_lt (α := ℝ)).mpr hij,
      by norm_num [omega1T], by norm_num [omega1T]⟩
  · intro k; fin_cases k <;> decide
  · intro k
    fin_cases k <;> dsimp [omega1M, omega1S, omega1T]
    · convert strictSubdiv_two (by norm_num : (0 : ℝ) < 1) <;> norm_num
    · convert strictSubdiv_two (by norm_num : (1 : ℝ) < 2); norm_num
    · convert strictSubdiv_two (by norm_num : (2 : ℝ) < 3)
    · convert strictSubdiv_three (by norm_num : (3 : ℝ) < 7 / 2)
        (by norm_num : (7 / 2 : ℝ) < 4)
    · convert strictSubdiv_two (by norm_num : (4 : ℝ) < 5)
  · intro k j
    fin_cases k <;> dsimp [omega1M, omega1Delta] at j ⊢ <;> fin_cases j <;> dsimp [omega1Phi]
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · simp
  · intro k j
    fin_cases k <;> dsimp [omega1M, omega1Delta] at j ⊢ <;> fin_cases j <;> dsimp [omega1Psi]
    · simp
    · have h : (Polynomial.X - Polynomial.C (1 : ℝ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [show ((2 : ℝ[X])).natDegree = 0 from Polynomial.natDegree_ofNat 2, zero_add]
      exact h
    · simp
    · have h0 : (Polynomial.X - Polynomial.C (3 : ℝ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h1p : ((Polynomial.X - Polynomial.C (3 : ℝ)) ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have h2p : ((Polynomial.X - Polynomial.C (3 : ℝ)) ^ 3).natDegree ≤ 3 :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have h1 : (Polynomial.C (12 : ℝ) * (Polynomial.X - Polynomial.C 3) ^ 2).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact h1p
      have h2 : (Polynomial.C (16 : ℝ) * (Polynomial.X - Polynomial.C 3) ^ 3).natDegree ≤ 3 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact h2p
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) (h1.trans (by omega)))) h2)
    · have h0 : (Polynomial.C (4 : ℝ) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h1p : ((Polynomial.C (4 : ℝ) - Polynomial.X) ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have h2p : ((Polynomial.C (4 : ℝ) - Polynomial.X) ^ 3).natDegree ≤ 3 :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have h1 : (Polynomial.C (12 : ℝ) * (Polynomial.C 4 - Polynomial.X) ^ 2).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact h1p
      have h2 : (Polynomial.C (16 : ℝ) * (Polynomial.C 4 - Polynomial.X) ^ 3).natDegree ≤ 3 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact h2p
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) (h1.trans (by omega)))) h2)
    · have h : (Polynomial.C (5 : ℝ) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [show ((2 : ℝ[X])).natDegree = 0 from Polynomial.natDegree_ofNat 2, zero_add]
      exact h
  · intro k j u hu
    fin_cases k <;> dsimp [omega1M] at j hu ⊢ <;> fin_cases j <;>
      dsimp [omega1S, omega1Phi, omega1Psi] at hu ⊢
    · rw [omega1Gamma_eq_arc0 hu]; simp
    · rw [omega1Gamma_eq_arc1 hu]; simp [mul_sub]
    · rw [omega1Gamma_eq_arc2 hu]; simp
    · rw [omega1Gamma_eq_arc3a hu]; simp
    · rw [omega1Gamma_eq_arc3b hu]; simp
    · rw [omega1Gamma_eq_arc4 hu]; simp [mul_sub]

/-- Concrete nonconvex 5-sided planar spline element (4 linear sides and 1 two-panel cubic side).
-/
def omega1Witness : SplineBoundaryCurve where
  a := 0
  b := 5
  γ := omega1Gamma
  M := 5
  t := omega1T
  δ := omega1Delta
  m := omega1M
  s := omega1S
  φ := omega1Phi
  ψ := omega1Psi
  spec := isSplineBoundaryCurve_omega1

/-- Explicit open nonconvex interior of `omega1Witness`. -/
def omega1Interior : Set ℂ :=
  { z : ℂ | 0 < z.re ∧ z.re < 2 ∧ 0 < z.im ∧ z.im < omega1Height z.re }

private lemma trace_omega1Witness_subset :
    omega1Witness.trace ⊆
      { z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ omega1Height z.re } := by
  rw [SplineBoundaryCurve.trace_eq_image_Icc]
  rintro _ ⟨u, hu, rfl⟩
  have hu0 : (0 : ℝ) ≤ u := hu.1
  have hu5 : u ≤ 5 := hu.2
  change omega1Gamma u ∈ _
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [omega1Gamma_eq_arc0 ⟨hu0, hu1⟩]
    dsimp
    exact ⟨by linarith, by linarith, le_rfl, (omega1Height_ge_one (by linarith)).trans' zero_le_one⟩
  · rcases le_or_gt u 2 with hu2 | hu2
    · rw [omega1Gamma_eq_arc1 ⟨hu1.le, hu2⟩]
      have h2 : omega1Height 2 = 2 := by norm_num [omega1Height]
      dsimp
      exact ⟨by norm_num, by norm_num, by linarith, by rw [h2]; linarith⟩
    · rcases le_or_gt u 4 with hu4 | hu4
      · rw [omega1Gamma_eq_height ⟨hu2.le, hu4⟩]
        dsimp
        exact ⟨by linarith, by linarith, (omega1Height_ge_one (by linarith)).trans' zero_le_one,
          le_rfl⟩
      · rw [omega1Gamma_eq_arc4 ⟨hu4.le, hu5⟩]
        have h0 : omega1Height 0 = 2 := by norm_num [omega1Height]
        dsimp
        exact ⟨le_rfl, by norm_num, by linarith, by rw [h0]; linarith⟩

private lemma mem_trace_omega1_of_boundary {z : ℂ} (hz_re0 : 0 ≤ z.re) (hz_re2 : z.re ≤ 2)
    (hz_im0 : 0 ≤ z.im) (hz_imh : z.im ≤ omega1Height z.re) (hz_not : z ∉ omega1Interior) :
    z ∈ omega1Witness.trace := by
  rw [SplineBoundaryCurve.trace_eq_image_Icc]
  change ∃ u ∈ Set.Icc (0 : ℝ) 5, omega1Gamma u = z
  have hle2 : omega1Height z.re ≤ 2 := omega1Height_le_two
  rcases hz_re0.eq_or_lt with hre0 | hre0
  · refine ⟨5 - z.im / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [omega1Gamma_eq_arc4 ⟨by linarith, by linarith⟩]
    apply Complex.ext <;> dsimp <;> linarith [hre0]
  · rcases hz_re2.eq_or_lt with hre2 | hre2
    · refine ⟨1 + z.im / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [omega1Gamma_eq_arc1 ⟨by linarith, by linarith⟩]
      apply Complex.ext <;> dsimp <;> linarith [hre2]
    · rcases hz_im0.eq_or_lt with him0 | him0
      · refine ⟨z.re / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [omega1Gamma_eq_arc0 ⟨by linarith, by linarith⟩]
        apply Complex.ext <;> dsimp <;> linarith [him0]
      · have him_eq : z.im = omega1Height z.re := by
          by_contra hne
          exact hz_not ⟨hre0, hre2, him0, lt_of_le_of_ne hz_imh hne⟩
        refine ⟨4 - z.re, ⟨by linarith, by linarith⟩, ?_⟩
        rw [omega1Gamma_eq_height ⟨by linarith, by linarith⟩]
        apply Complex.ext <;> dsimp
        · ring
        · rw [show 4 - (4 - z.re) = z.re by ring, him_eq]

private lemma frontier_omega1Interior_subset :
    frontier omega1Interior ⊆ omega1Witness.trace := by
  let K : Set ℂ := { z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ omega1Height z.re }
  have hK_eq : K = { z : ℂ | 0 ≤ z.re } ∩ ({ z : ℂ | z.re ≤ 2 } ∩
      ({ z : ℂ | 0 ≤ z.im } ∩ { z : ℂ | z.im ≤ omega1Height z.re })) := by
    ext z; exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact (isClosed_Ici.preimage Complex.continuous_re).inter
      ((isClosed_Iic.preimage Complex.continuous_re).inter
        ((isClosed_Ici.preimage Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im
            (continuous_omega1Height.comp Complex.continuous_re))))
  have hsub_K : omega1Interior ⊆ K := fun z hz ↦
    ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hcl_K : closure omega1Interior ⊆ K := closure_minimal hsub_K hK_closed
  have ho_eq : omega1Interior = { w : ℂ | 0 < w.re } ∩ ({ w : ℂ | w.re < 2 } ∩
      ({ w : ℂ | 0 < w.im } ∩ { w : ℂ | w.im < omega1Height w.re })) := by
    ext w; exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  have ho : IsOpen omega1Interior := by
    rw [ho_eq]
    exact (isOpen_Ioi.preimage Complex.continuous_re).inter
      ((isOpen_Iio.preimage Complex.continuous_re).inter
        ((isOpen_Ioi.preimage Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im
            (continuous_omega1Height.comp Complex.continuous_re))))
  intro z hz
  have hzK : z ∈ K := hcl_K hz.1
  have hz_not : z ∉ omega1Interior := by
    intro h
    have hi : z ∈ interior omega1Interior := by rwa [ho.interior_eq]
    exact hz.2 hi
  exact mem_trace_omega1_of_boundary hzK.1 hzK.2.1 hzK.2.2.1 hzK.2.2.2 hz_not

/-- Exact characterization of the interior `filledHull C₁ \ C₁` of `omega1Witness`. -/
theorem omega1Witness_interiorℂ_eq : omega1Witness.interiorℂ = omega1Interior := by
  have hsub1 : omega1Interior ⊆ omega1Witness.interiorℂ := by
    have hbdd : Bornology.IsBounded omega1Interior := by
      refine isBounded_iff_forall_norm_le.mpr ⟨4, fun z hz ↦ ?_⟩
      have h1 : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
      have h2 : |z.im| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hz.2.2.1],
          by linarith [hz.2.2.2, omega1Height_le_two (x := z.re)]⟩
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
    have hdisj : Disjoint omega1Interior omega1Witness.trace := by
      rw [Set.disjoint_left]
      intro z hz hzt
      rw [SplineBoundaryCurve.trace_eq_image_Icc] at hzt
      obtain ⟨u, hu, rfl⟩ := hzt
      change u ∈ Set.Icc (0 : ℝ) 5 at hu
      change omega1Gamma u ∈ omega1Interior at hz
      rcases le_or_gt u 1 with hu1 | hu1
      · rw [omega1Gamma_eq_arc0 ⟨hu.1, hu1⟩] at hz; linarith [hz.2.2.1]
      · rcases le_or_gt u 2 with hu2 | hu2
        · rw [omega1Gamma_eq_arc1 ⟨hu1.le, hu2⟩] at hz; linarith [hz.2.1]
        · rcases le_or_gt u 4 with hu4 | hu4
          · rw [omega1Gamma_eq_height ⟨hu2.le, hu4⟩] at hz; exact hz.2.2.2.ne rfl
          · rw [omega1Gamma_eq_arc4 ⟨hu4.le, hu.2⟩] at hz; linarith [hz.1]
    intro z hz
    exact ⟨TauCeti.subset_filledHull_of_frontier_subset hbdd frontier_omega1Interior_subset hz,
      Set.disjoint_left.mp hdisj hz⟩
  refine Set.Subset.antisymm (fun z hz ↦ ?_) hsub1
  by_contra hz_not
  have hz_not_trace : z ∉ omega1Witness.trace := hz.2
  have hz_hull : z ∈ TauCeti.filledHull omega1Witness.trace := hz.1
  by_cases hre0 : z.re < 0
  · refine notMem_filledHull_of_ray (z := z) (d := (-1 : ℂ)) (by norm_num) (fun t ht hmem ↦ ?_)
      hz_hull
    have hsub := trace_omega1Witness_subset hmem
    have hre_eq : (z + (t : ℂ) * (-1 : ℂ)).re = z.re - t := by simp [sub_eq_add_neg]
    linarith [hsub.1]
  by_cases hre2 : 2 < z.re
  · refine notMem_filledHull_of_ray (z := z) (d := (1 : ℂ)) (by norm_num) (fun t ht hmem ↦ ?_)
      hz_hull
    have hsub := trace_omega1Witness_subset hmem
    have hre_eq : (z + (t : ℂ) * (1 : ℂ)).re = z.re + t := by simp
    linarith [hsub.2.1]
  by_cases him0 : z.im < 0
  · refine notMem_filledHull_of_ray (z := z) (d := -Complex.I) (by simp) (fun t ht hmem ↦ ?_)
      hz_hull
    have hsub := trace_omega1Witness_subset hmem
    have him_eq : (z + (t : ℂ) * -Complex.I).im = z.im - t := by simp [sub_eq_add_neg]
    linarith [hsub.2.2.1]
  have h0re : 0 ≤ z.re := not_lt.mp hre0
  have hre2' : z.re ≤ 2 := not_lt.mp hre2
  have h0im : 0 ≤ z.im := not_lt.mp him0
  have hz_above : omega1Height z.re < z.im := by
    by_contra hle
    exact hz_not_trace (mem_trace_omega1_of_boundary h0re hre2' h0im (not_lt.mp hle) hz_not)
  refine notMem_filledHull_of_ray (z := z) (d := Complex.I) Complex.I_ne_zero
    (fun t ht hmem ↦ ?_) hz_hull
  have hsub := trace_omega1Witness_subset hmem
  have hre_eq : (z + (t : ℂ) * Complex.I).re = z.re := by simp
  have him_eq : (z + (t : ℂ) * Complex.I).im = z.im + t := by simp
  have him_le := hsub.2.2.2
  rw [hre_eq, him_eq] at him_le
  linarith

theorem omega1Witness_domain_eq :
    omega1Witness.domain = complexToEuclidean2 '' omega1Interior := by
  rw [SplineBoundaryCurve.domain_def, omega1Witness_interiorℂ_eq]

/-- Proof that `omega1Witness.domain` (and `complexToEuclidean2 '' omega1Interior`) is genuinely
nonconvex. -/
theorem not_convex_omega1Domain : ¬ Convex ℝ omega1Witness.domain := by
  intro hconv
  rw [omega1Witness_domain_eq] at hconv
  have hz1 : (⟨1 / 8, 3 / 2⟩ : ℂ) ∈ omega1Interior := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [omega1Height]
  have hz2 : (⟨7 / 8, 3 / 2⟩ : ℂ) ∈ omega1Interior := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [omega1Height]
  have hmid := hconv ⟨⟨1 / 8, 3 / 2⟩, hz1, rfl⟩ ⟨⟨7 / 8, 3 / 2⟩, hz2, rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨w, hw, hweq⟩ := hmid
  have hre : w.re = 1 / 2 := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hweq
    simp only [complexToEuclidean2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    dsimp at h0; linarith
  have him : w.im = 3 / 2 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hweq
    simp only [complexToEuclidean2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    dsimp at h1; linarith
  have hht : omega1Height w.re = 1 := by
    rw [hre]; norm_num [omega1Height]
  linarith [hw.2.2.2]

theorem omega1Witness_boxMin : omega1Witness.boxMin = ![0, 0] := by
  have hre_ne : (Complex.re '' omega1Witness.trace).Nonempty :=
    omega1Witness.nonempty_trace.image Complex.re
  have him_ne : (Complex.im '' omega1Witness.trace).Nonempty :=
    omega1Witness.nonempty_trace.image Complex.im
  have h0_mem : (0 : ℂ) ∈ omega1Witness.trace := by
    rw [SplineBoundaryCurve.trace_eq_image_Icc]
    exact ⟨0, ⟨le_rfl, by norm_num [omega1Witness]⟩,
      by norm_num [omega1Witness, omega1Gamma, Complex.ext_iff]⟩
  have h0 : omega1Witness.boxMin 0 = 0 := by
    rw [SplineBoundaryCurve.boxMin_zero]
    refine le_antisymm (csInf_le (omega1Witness.isCompact_trace.image
      Complex.continuous_re).bddBelow ⟨0, h0_mem, rfl⟩) (le_csInf hre_ne ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (trace_omega1Witness_subset hz).1
  have h1 : omega1Witness.boxMin 1 = 0 := by
    rw [SplineBoundaryCurve.boxMin_one]
    refine le_antisymm (csInf_le (omega1Witness.isCompact_trace.image
      Complex.continuous_im).bddBelow ⟨0, h0_mem, rfl⟩) (le_csInf him_ne ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (trace_omega1Witness_subset hz).2.2.1
  ext k; fin_cases k <;> assumption

theorem omega1Witness_boxMax : omega1Witness.boxMax = ![2, 2] := by
  have hre_ne : (Complex.re '' omega1Witness.trace).Nonempty :=
    omega1Witness.nonempty_trace.image Complex.re
  have him_ne : (Complex.im '' omega1Witness.trace).Nonempty :=
    omega1Witness.nonempty_trace.image Complex.im
  have h2_mem : (⟨2, 2⟩ : ℂ) ∈ omega1Witness.trace := by
    rw [SplineBoundaryCurve.trace_eq_image_Icc]
    exact ⟨2, ⟨by norm_num [omega1Witness], by norm_num [omega1Witness]⟩,
      by norm_num [omega1Witness, omega1Gamma]⟩
  have h0 : omega1Witness.boxMax 0 = 2 := by
    rw [SplineBoundaryCurve.boxMax_zero]
    refine le_antisymm (csSup_le hre_ne ?_) (le_csSup (omega1Witness.isCompact_trace.image
      Complex.continuous_re).bddAbove ⟨⟨2, 2⟩, h2_mem, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact (trace_omega1Witness_subset hz).2.1
  have h1 : omega1Witness.boxMax 1 = 2 := by
    rw [SplineBoundaryCurve.boxMax_one]
    refine le_antisymm (csSup_le him_ne ?_) (le_csSup (omega1Witness.isCompact_trace.image
      Complex.continuous_im).bddAbove ⟨⟨2, 2⟩, h2_mem, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact (trace_omega1Witness_subset hz).2.2.2.trans omega1Height_le_two
  ext k; fin_cases k <;> assumption

theorem omega1Witness_exact (n : ℕ) :
    ∀ q ∈ TauCeti.polynomialsDegLE (Fin 2) n,
      ∫ x in omega1Witness.domain, q x =
        ∑ i : Fin 2 → Fin (n + 1),
          splineCheapWeights omega1Witness omega1Witness.boxMin omega1Witness.boxMax n i *
            q (gaussChebBoxNode omega1Witness.boxMin omega1Witness.boxMax n i) :=
  splineCheap_exact omega1Witness n

theorem omega1Witness_christoffel_bound (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1),
        |splineCheapWeights omega1Witness omega1Witness.boxMin omega1Witness.boxMax n i| ≤
      volume.real omega1Witness.domain * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) :=
  splineCheap_christoffel_bound omega1Witness n

theorem omega1Witness_absCont_stability (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1),
        |splineCheapWeights omega1Witness omega1Witness.boxMin omega1Witness.boxMax n i| ≤
      Real.pi * Real.sqrt (volume.real omega1Witness.domain *
        (((omega1Witness.boxMax 0 - omega1Witness.boxMin 0) / 2) *
          ((omega1Witness.boxMax 1 - omega1Witness.boxMin 1) / 2))) :=
  splineCheap_absCont_stability omega1Witness n

theorem omega1Witness_absCont_stability_explicit (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1),
        |splineCheapWeights omega1Witness ![0, 0] ![2, 2] n i| ≤
      Real.pi * Real.sqrt (volume.real omega1Witness.domain) := by
  have h := omega1Witness_absCont_stability n
  rw [omega1Witness_boxMin, omega1Witness_boxMax] at h
  simpa using h

end OmegaOne

/-! ### Convex 7-Sided Spline Element (`omega2Witness`) -/

section OmegaTwo

/-- Smooth concave cubic polynomial forming the upper curved arch of the 7-sided convex element
on `[1, 3]`, passing through `(1, 3)`, `(2, 13/4)`, and `(3, 3)`. -/
def omega2Cubic (x : ℝ) : ℝ :=
  13 / 4 + (1 / 24) * (x - 2) - (1 / 4) * (x - 2) ^ 2 - (1 / 24) * (x - 2) ^ 3

private lemma continuous_omega2Cubic : Continuous omega2Cubic := by
  unfold omega2Cubic; fun_prop

private lemma omega2Cubic_concave {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * omega2Cubic x₁ + (1 - t) * omega2Cubic x₂ ≤
      omega2Cubic (t * x₁ + (1 - t) * x₂) := by
  have hid : omega2Cubic (t * x₁ + (1 - t) * x₂) -
      (t * omega2Cubic x₁ + (1 - t) * omega2Cubic x₂) =
      t * (1 - t) * (x₁ - x₂) ^ 2 * ((1 + t) * x₁ + (2 - t) * x₂) / 24 := by
    simp only [omega2Cubic]; ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1p : 0 ≤ 1 + t := by linarith
  have h2m : 0 ≤ 2 - t := by linarith
  have hnn : 0 ≤ t * (1 - t) * (x₁ - x₂) ^ 2 * ((1 + t) * x₁ + (2 - t) * x₂) / 24 := by
    positivity
  linarith

private lemma omega2Cubic_ge_three {x : ℝ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3) :
    3 ≤ omega2Cubic x := by
  have hid : omega2Cubic x - 3 = (x - 1) * (3 - x) * (x + 4) / 24 := by
    simp only [omega2Cubic]; ring
  have h1 : 0 ≤ x - 1 := sub_nonneg.mpr hx1
  have h2 : 0 ≤ 3 - x := sub_nonneg.mpr hx3
  have h3 : 0 ≤ x + 4 := by linarith
  have hnn : 0 ≤ (x - 1) * (3 - x) * (x + 4) / 24 := by positivity
  linarith

private lemma omega2Cubic_le_four {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    omega2Cubic x ≤ 4 := by
  have h1 : |(x - 2 : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcube : (x - 2) ^ 3 ≥ -8 := by nlinarith [sq_nonneg (x - 2)]
  have hsq : (x - 2) ^ 2 ≥ 0 := sq_nonneg _
  simp only [omega2Cubic]
  linarith

private lemma two_mul_add_one_le_omega2Cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * x + 1 ≤ omega2Cubic x := by
  have hid : omega2Cubic x - (2 * x + 1) =
      (1 - x) * (38 + 3 * (x - 1) + (x - 1) ^ 2) / 24 := by
    simp only [omega2Cubic]; ring
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hq : 0 ≤ 38 + 3 * (x - 1) + (x - 1) ^ 2 := by nlinarith
  have hnn : 0 ≤ (1 - x) * (38 + 3 * (x - 1) + (x - 1) ^ 2) / 24 := by positivity
  linarith

private lemma omega2Cubic_le_two_mul_add_one {x : ℝ} (hx1 : 1 ≤ x) :
    omega2Cubic x ≤ 2 * x + 1 := by
  have hid : 2 * x + 1 - omega2Cubic x =
      (x - 1) * (38 + 3 * (x - 1) + (x - 1) ^ 2) / 24 := by
    simp only [omega2Cubic]; ring
  have h1x : 0 ≤ x - 1 := sub_nonneg.mpr hx1
  have hq : 0 ≤ 38 + 3 * (x - 1) + (x - 1) ^ 2 := by nlinarith
  have hnn : 0 ≤ (x - 1) * (38 + 3 * (x - 1) + (x - 1) ^ 2) / 24 := by positivity
  linarith

private lemma six_sub_le_omega2Cubic {x : ℝ} (hx3 : 3 ≤ x) (hx4 : x ≤ 4) :
    6 - x ≤ omega2Cubic x := by
  have hid : omega2Cubic x - (6 - x) = (x - 3) * (4 - x) * (x + 7) / 24 := by
    simp only [omega2Cubic]; ring
  have h3x : 0 ≤ x - 3 := sub_nonneg.mpr hx3
  have h4x : 0 ≤ 4 - x := sub_nonneg.mpr hx4
  have h7x : 0 ≤ x + 7 := by linarith
  have hnn : 0 ≤ (x - 3) * (4 - x) * (x + 7) / 24 := by positivity
  linarith

private lemma omega2Cubic_le_six_sub {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    omega2Cubic x ≤ 6 - x := by
  have hid : 6 - x - omega2Cubic x = (3 - x) * (4 - x) * (x + 7) / 24 := by
    simp only [omega2Cubic]; ring
  have h3x : 0 ≤ 3 - x := sub_nonneg.mpr hx3
  have h4x : 0 ≤ 4 - x := by linarith
  have h7x : 0 ≤ x + 7 := by linarith
  have hnn : 0 ≤ (3 - x) * (4 - x) * (x + 7) / 24 := by positivity
  linarith

/-- Boundary parametrization of the convex 7-sided spline element on `[0, 7]`. -/
def omega2Gamma (u : ℝ) : ℂ :=
  if u ≤ 1 then ⟨1 + 2 * u, 0⟩
  else if u ≤ 2 then ⟨2 + u, u - 1⟩
  else if u ≤ 3 then ⟨4, u - 1⟩
  else if u ≤ 4 then ⟨7 - u, u - 1⟩
  else if u ≤ 5 then ⟨11 - 2 * u, omega2Cubic (11 - 2 * u)⟩
  else if u ≤ 6 then ⟨6 - u, 13 - 2 * u⟩
  else ⟨u - 6, 7 - u⟩

/-- Outer arc parameter partition `[0, 1, ..., 7]` for `omega2Witness`. -/
def omega2T : Fin 8 → ℝ := fun i ↦ (i : ℝ)
/-- Polynomial degree bounds `[1, 1, 1, 1, 3, 1, 1]` on the seven arcs of `omega2Witness`. -/
def omega2Delta : Fin 7 → ℕ := ![1, 1, 1, 1, 3, 1, 1]
/-- Number of spline panels (`1` per arc) for `omega2Witness`. -/
@[expose] def omega2M : Fin 7 → ℕ := fun _ ↦ 1
/-- Single-panel subpartitions `[k, k + 1]` for the seven arcs of `omega2Witness`. -/
def omega2S : (k : Fin 7) → Fin (omega2M k + 1) → ℝ :=
  fun k ↦ ![((k : ℕ) : ℝ), ((k : ℕ) + 1 : ℝ)]

/-- Piecewise polynomial `x`-coordinate pieces for `omega2Witness`. -/
def omega2Phi : (k : Fin 7) → Fin (omega2M k) → ℝ[X]
  | ⟨0, _⟩ => ![Polynomial.C 1 + Polynomial.C 2 * Polynomial.X]
  | ⟨1, _⟩ => ![Polynomial.C 2 + Polynomial.X]
  | ⟨2, _⟩ => ![Polynomial.C 4]
  | ⟨3, _⟩ => ![Polynomial.C 7 - Polynomial.X]
  | ⟨4, _⟩ => ![Polynomial.C 11 - Polynomial.C 2 * Polynomial.X]
  | ⟨5, _⟩ => ![Polynomial.C 6 - Polynomial.X]
  | ⟨6, _⟩ => ![Polynomial.X - Polynomial.C 6]

/-- Piecewise polynomial `y`-coordinate pieces for `omega2Witness`. -/
def omega2Psi : (k : Fin 7) → Fin (omega2M k) → ℝ[X]
  | ⟨0, _⟩ => ![0]
  | ⟨1, _⟩ => ![Polynomial.X - Polynomial.C 1]
  | ⟨2, _⟩ => ![Polynomial.X - Polynomial.C 1]
  | ⟨3, _⟩ => ![Polynomial.X - Polynomial.C 1]
  | ⟨4, _⟩ =>
    ![Polynomial.C (13 / 4) +
        Polynomial.C (1 / 24) * (Polynomial.C 9 - Polynomial.C 2 * Polynomial.X) -
        Polynomial.C (1 / 4) * (Polynomial.C 9 - Polynomial.C 2 * Polynomial.X) ^ 2 -
        Polynomial.C (1 / 24) * (Polynomial.C 9 - Polynomial.C 2 * Polynomial.X) ^ 3]
  | ⟨5, _⟩ => ![Polynomial.C 13 - Polynomial.C 2 * Polynomial.X]
  | ⟨6, _⟩ => ![Polynomial.C 7 - Polynomial.X]

private lemma omega2Gamma_eq_arc0 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    omega2Gamma u = ⟨1 + 2 * u, 0⟩ := by
  unfold omega2Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega2Gamma_eq_arc1 {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) :
    omega2Gamma u = ⟨2 + u, u - 1⟩ := by
  unfold omega2Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega2Gamma_eq_arc2 {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 3) :
    omega2Gamma u = ⟨4, u - 1⟩ := by
  unfold omega2Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega2Gamma_eq_arc3 {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) 4) :
    omega2Gamma u = ⟨7 - u, u - 1⟩ := by
  unfold omega2Gamma
  split_ifs <;> apply Complex.ext <;> dsimp <;> linarith [hu.1, hu.2]

private lemma omega2Gamma_eq_arc4 {u : ℝ} (hu : u ∈ Set.Icc (4 : ℝ) 5) :
    omega2Gamma u = ⟨11 - 2 * u, omega2Cubic (11 - 2 * u)⟩ := by
  unfold omega2Gamma
  split_ifs with h1 h2 h3 h4 h5
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · have hu4 : u = 4 := le_antisymm h4 hu.1
    subst hu4; norm_num [omega2Cubic]
  · rfl
  · exfalso; linarith [hu.2]
  · exfalso; linarith [hu.2]

private lemma omega2Gamma_eq_arc5 {u : ℝ} (hu : u ∈ Set.Icc (5 : ℝ) 6) :
    omega2Gamma u = ⟨6 - u, 13 - 2 * u⟩ := by
  unfold omega2Gamma
  split_ifs with h1 h2 h3 h4 h5 h6
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · have hu5 : u = 5 := le_antisymm h5 hu.1
    subst hu5; norm_num [omega2Cubic]
  · rfl
  · exfalso; linarith [hu.2]

private lemma omega2Gamma_eq_arc6 {u : ℝ} (hu : u ∈ Set.Icc (6 : ℝ) 7) :
    omega2Gamma u = ⟨u - 6, 7 - u⟩ := by
  unfold omega2Gamma
  split_ifs with h1 h2 h3 h4 h5 h6
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · exfalso; linarith [hu.1]
  · have hu6 : u = 6 := le_antisymm h6 hu.1
    subst hu6; norm_num
  · rfl

private lemma continuousOn_omega2Gamma : ContinuousOn omega2Gamma (Set.Icc 0 7) := by
  have hc0 : ContinuousOn omega2Gamma (Set.Icc 0 1) :=
    (continuous_complex_mk (by fun_prop) continuous_const).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc0 hu
  have hc1 : ContinuousOn omega2Gamma (Set.Icc 1 2) :=
    (continuous_complex_mk (by fun_prop) (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc1 hu
  have hc2 : ContinuousOn omega2Gamma (Set.Icc 2 3) :=
    (continuous_complex_mk continuous_const (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc2 hu
  have hc3 : ContinuousOn omega2Gamma (Set.Icc 3 4) :=
    (continuous_complex_mk (by fun_prop) (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc3 hu
  have hc4 : ContinuousOn omega2Gamma (Set.Icc 4 5) :=
    (continuous_complex_mk (by fun_prop)
      (continuous_omega2Cubic.comp (by fun_prop))).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc4 hu
  have hc5 : ContinuousOn omega2Gamma (Set.Icc 5 6) :=
    (continuous_complex_mk (by fun_prop) (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc5 hu
  have hc6 : ContinuousOn omega2Gamma (Set.Icc 6 7) :=
    (continuous_complex_mk (by fun_prop) (by fun_prop)).continuousOn.congr
      fun _ hu ↦ omega2Gamma_eq_arc6 hu
  exact continuousOn_Icc_glue (by norm_num) (by norm_num)
    (continuousOn_Icc_glue (by norm_num) (by norm_num)
      (continuousOn_Icc_glue (by norm_num) (by norm_num) hc0 hc1) hc2)
    (continuousOn_Icc_glue (by norm_num) (by norm_num) hc3
      (continuousOn_Icc_glue (by norm_num) (by norm_num) hc4
        (continuousOn_Icc_glue (by norm_num) (by norm_num) hc5 hc6)))

private lemma omega2Gamma_im_pos {v : ℝ} (hv1 : 1 < v) (hv7 : v < 7) :
    0 < (omega2Gamma v).im := by
  rcases le_or_gt v 2 with hv2 | hv2
  · rw [omega2Gamma_eq_arc1 ⟨hv1.le, hv2⟩]; dsimp; linarith
  · rcases le_or_gt v 3 with hv3 | hv3
    · rw [omega2Gamma_eq_arc2 ⟨hv2.le, hv3⟩]; dsimp; linarith
    · rcases le_or_gt v 4 with hv4 | hv4
      · rw [omega2Gamma_eq_arc3 ⟨hv3.le, hv4⟩]; dsimp; linarith
      · rcases le_or_gt v 5 with hv5 | hv5
        · rw [omega2Gamma_eq_arc4 ⟨hv4.le, hv5⟩]; dsimp
          linarith [omega2Cubic_ge_three (x := 11 - 2 * v) (by linarith) (by linarith)]
        · rcases le_or_gt v 6 with hv6 | hv6
          · rw [omega2Gamma_eq_arc5 ⟨hv5.le, hv6⟩]; dsimp; linarith
          · rw [omega2Gamma_eq_arc6 ⟨hv6.le, hv7.le⟩]; dsimp; linarith

private lemma omega2Gamma_im_gt_one {v : ℝ} (hv2 : 2 < v) (hv5 : v ≤ 5) :
    1 < (omega2Gamma v).im := by
  rcases le_or_gt v 3 with hv3 | hv3
  · rw [omega2Gamma_eq_arc2 ⟨hv2.le, hv3⟩]; dsimp; linarith
  · rcases le_or_gt v 4 with hv4 | hv4
    · rw [omega2Gamma_eq_arc3 ⟨hv3.le, hv4⟩]; dsimp; linarith
    · rw [omega2Gamma_eq_arc4 ⟨hv4.le, hv5⟩]; dsimp
      linarith [omega2Cubic_ge_three (x := 11 - 2 * v) (by linarith) (by linarith)]

private lemma omega2Gamma_re_lt_three {v : ℝ} (hv4 : 4 < v) (hv7 : v < 7) :
    (omega2Gamma v).re < 3 := by
  rcases le_or_gt v 5 with hv5 | hv5
  · rw [omega2Gamma_eq_arc4 ⟨hv4.le, hv5⟩]; dsimp; linarith
  · rcases le_or_gt v 6 with hv6 | hv6
    · rw [omega2Gamma_eq_arc5 ⟨hv5.le, hv6⟩]; dsimp; linarith
    · rw [omega2Gamma_eq_arc6 ⟨hv6.le, hv7.le⟩]; dsimp; linarith

private lemma omega2Gamma_re_lt_one {v : ℝ} (hv5 : 5 < v) (hv7 : v < 7) :
    (omega2Gamma v).re < 1 := by
  rcases le_or_gt v 6 with hv6 | hv6
  · rw [omega2Gamma_eq_arc5 ⟨hv5.le, hv6⟩]; dsimp; linarith
  · rw [omega2Gamma_eq_arc6 ⟨hv6.le, hv7.le⟩]; dsimp; linarith

private lemma injOn_omega2Gamma : Set.InjOn omega2Gamma (Set.Ico 0 7) := by
  intro u hu v hv huv
  wlog hle : u ≤ v generalizing u v
  · exact (this hv hu huv.symm (le_of_not_ge hle)).symm
  have hr := congrArg Complex.re huv
  have hi := congrArg Complex.im huv
  rcases le_or_gt u 1 with hu1 | hu1
  · rcases le_or_gt v 1 with hv1 | hv1
    · rw [omega2Gamma_eq_arc0 ⟨hu.1, hu1⟩, omega2Gamma_eq_arc0 ⟨hv.1, hv1⟩] at hr
      dsimp at hr; linarith
    · rw [omega2Gamma_eq_arc0 ⟨hu.1, hu1⟩] at hi; dsimp at hi
      linarith [omega2Gamma_im_pos hv1 hv.2]
  · rcases le_or_gt u 2 with hu2 | hu2
    · rcases le_or_gt v 2 with hv2 | hv2
      · rw [omega2Gamma_eq_arc1 ⟨hu1.le, hu2⟩,
          omega2Gamma_eq_arc1 ⟨(hu1.trans_le hle).le, hv2⟩] at hr
        dsimp at hr; linarith
      · rw [omega2Gamma_eq_arc1 ⟨hu1.le, hu2⟩] at hr hi; dsimp at hr hi
        rcases le_or_gt v 5 with hv5 | hv5
        · linarith [omega2Gamma_im_gt_one hv2 hv5]
        · linarith [omega2Gamma_re_lt_one hv5 hv.2]
    · rcases le_or_gt u 3 with hu3 | hu3
      · rcases le_or_gt v 3 with hv3 | hv3
        · rw [omega2Gamma_eq_arc2 ⟨hu2.le, hu3⟩,
            omega2Gamma_eq_arc2 ⟨(hu2.trans_le hle).le, hv3⟩] at hi
          dsimp at hi; linarith
        · rw [omega2Gamma_eq_arc2 ⟨hu2.le, hu3⟩] at hr; dsimp at hr
          rcases le_or_gt v 4 with hv4 | hv4
          · rw [omega2Gamma_eq_arc3 ⟨hv3.le, hv4⟩] at hr; dsimp at hr; linarith
          · linarith [omega2Gamma_re_lt_three hv4 hv.2]
      · rcases le_or_gt u 4 with hu4 | hu4
        · rcases le_or_gt v 4 with hv4 | hv4
          · rw [omega2Gamma_eq_arc3 ⟨hu3.le, hu4⟩,
              omega2Gamma_eq_arc3 ⟨(hu3.trans_le hle).le, hv4⟩] at hr
            dsimp at hr; linarith
          · rw [omega2Gamma_eq_arc3 ⟨hu3.le, hu4⟩] at hr; dsimp at hr
            linarith [omega2Gamma_re_lt_three hv4 hv.2]
        · rcases le_or_gt u 5 with hu5 | hu5
          · rcases le_or_gt v 5 with hv5 | hv5
            · rw [omega2Gamma_eq_arc4 ⟨hu4.le, hu5⟩,
                omega2Gamma_eq_arc4 ⟨(hu4.trans_le hle).le, hv5⟩] at hr
              dsimp at hr; linarith
            · rw [omega2Gamma_eq_arc4 ⟨hu4.le, hu5⟩] at hr; dsimp at hr
              linarith [omega2Gamma_re_lt_one hv5 hv.2]
          · rcases le_or_gt u 6 with hu6 | hu6
            · rcases le_or_gt v 6 with hv6 | hv6
              · rw [omega2Gamma_eq_arc5 ⟨hu5.le, hu6⟩,
                  omega2Gamma_eq_arc5 ⟨(hu5.trans_le hle).le, hv6⟩] at hr
                dsimp at hr; linarith
              · rw [omega2Gamma_eq_arc5 ⟨hu5.le, hu6⟩,
                  omega2Gamma_eq_arc6 ⟨hv6.le, hv.2.le⟩] at hi
                dsimp at hi; linarith
            · rw [omega2Gamma_eq_arc6 ⟨hu6.le, hu.2.le⟩,
                omega2Gamma_eq_arc6 ⟨hle.trans' hu6.le, hv.2.le⟩] at hr
              dsimp at hr; linarith

/-- Proof that the 7-sided convex curve satisfies `IsSplineBoundaryCurve`. -/
theorem isSplineBoundaryCurve_omega2 :
    IsSplineBoundaryCurve 0 7 omega2Gamma 7 omega2T omega2Delta omega2M omega2S
      omega2Phi omega2Psi := by
  refine ⟨by norm_num, continuousOn_omega2Gamma, by norm_num [omega2Gamma], injOn_omega2Gamma,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Order.isStrictIntervalSubdivision_iff]
    exact ⟨fun i j hij ↦ by
        dsimp [omega2T]; exact (Nat.cast_lt (α := ℝ)).mpr hij,
      by norm_num [omega2T], by norm_num [omega2T]⟩
  · intro k; fin_cases k <;> decide
  · intro k
    dsimp [omega2M, omega2S, omega2T]
    have hk : ((k : ℕ) : ℝ) < ((k : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_self (k : ℕ)
    convert strictSubdiv_two hk; simp
  · intro k j
    fin_cases k <;> dsimp [omega2M, omega2Delta] at j ⊢ <;> fin_cases j <;> dsimp [omega2Phi]
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · intro k j
    fin_cases k <;> dsimp [omega2M, omega2Delta] at j ⊢ <;> fin_cases j <;> dsimp [omega2Psi]
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · have hlin : (Polynomial.C (9 : ℝ) - Polynomial.C 2 * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simp)))
      have hsq : ((Polynomial.C (9 : ℝ) - Polynomial.C 2 * Polynomial.X) ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have hcb : ((Polynomial.C (9 : ℝ) - Polynomial.C 2 * Polynomial.X) ^ 3).natDegree ≤ 3 :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have h1 : (Polynomial.C (1 / 24 : ℝ) *
          (Polynomial.C 9 - Polynomial.C 2 * Polynomial.X)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact hlin
      have h2 : (Polynomial.C (1 / 4 : ℝ) *
          (Polynomial.C 9 - Polynomial.C 2 * Polynomial.X) ^ 2).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact hsq
      have h3 : (Polynomial.C (1 / 24 : ℝ) *
          (Polynomial.C 9 - Polynomial.C 2 * Polynomial.X) ^ 3).natDegree ≤ 3 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]; exact hcb
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (h1.trans (by omega))))
          (h2.trans (by omega)))) h3)
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · intro k j u hu
    fin_cases k <;> dsimp [omega2M] at j hu ⊢ <;> fin_cases j <;>
      dsimp [omega2S, omega2Phi, omega2Psi] at hu ⊢
    all_goals norm_num at hu
    · rw [omega2Gamma_eq_arc0 hu]; simp
    · rw [omega2Gamma_eq_arc1 hu]; simp
    · rw [omega2Gamma_eq_arc2 hu]; simp
    · rw [omega2Gamma_eq_arc3 hu]; simp
    · rw [omega2Gamma_eq_arc4 hu]
      simp only [omega2Cubic, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Complex.ext_iff, true_and]
      ring
    · rw [omega2Gamma_eq_arc5 hu]; simp
    · rw [omega2Gamma_eq_arc6 hu]; simp

/-- Concrete convex 7-sided planar spline element (6 linear sides and 1 smooth cubic arch). -/
def omega2Witness : SplineBoundaryCurve where
  a := 0
  b := 7
  γ := omega2Gamma
  M := 7
  t := omega2T
  δ := omega2Delta
  m := omega2M
  s := omega2S
  φ := omega2Phi
  ψ := omega2Psi
  spec := isSplineBoundaryCurve_omega2

/-- Explicit open convex interior of `omega2Witness`. -/
def omega2Interior : Set ℂ :=
  { z : ℂ | 0 < z.re ∧ z.re < 4 ∧ 0 < z.im ∧ 1 - z.re < z.im ∧ z.re - 3 < z.im ∧
    z.im < 6 - z.re ∧ z.im < 2 * z.re + 1 ∧ z.im < omega2Cubic z.re }

private def omega2ClosureSet : Set ℂ :=
  { z : ℂ | 0 ≤ z.re ∧ z.re ≤ 4 ∧ 0 ≤ z.im ∧ 1 - z.re ≤ z.im ∧ z.re - 3 ≤ z.im ∧
    z.im ≤ 6 - z.re ∧ z.im ≤ 2 * z.re + 1 ∧ z.im ≤ omega2Cubic z.re }

private lemma convex_omega2ClosureSet : Convex ℝ omega2ClosureSet := by
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have hconc := omega2Cubic_concave hx.1 hy.1 ha (by linarith)
  have hre : (a • x + b • y).re = a * x.re + (1 - a) * y.re := by simp [hb_eq]
  have him : (a • x + b • y).im = a * x.im + (1 - a) * y.im := by simp [hb_eq]
  refine ⟨by rw [hre]; nlinarith [hx.1, hy.1], by rw [hre]; nlinarith [hx.2.1, hy.2.1],
    by rw [him]; nlinarith [hx.2.2.1, hy.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.1, hy.2.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.2.1, hy.2.2.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.2.2.1, hy.2.2.2.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.1], ?_⟩
  rw [hre, him]
  calc a * x.im + (1 - a) * y.im
      ≤ a * omega2Cubic x.re + (1 - a) * omega2Cubic y.re := by
        nlinarith [hx.2.2.2.2.2.2.2, hy.2.2.2.2.2.2.2]
    _ ≤ omega2Cubic (a * x.re + (1 - a) * y.re) := hconc

/-- Proof that `omega2Interior` is convex in `ℂ`. -/
theorem convex_omega2Interior : Convex ℝ omega2Interior := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa [show a = 1 by linarith] using hx
  have hb_eq : b = 1 - a := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hconc := omega2Cubic_concave hx.1.le hy.1.le ha_pos.le (by linarith)
  have hre : (a • x + b • y).re = a * x.re + (1 - a) * y.re := by simp [hb_eq]
  have him : (a • x + b • y).im = a * x.im + (1 - a) * y.im := by simp [hb_eq]
  refine ⟨by rw [hre]; nlinarith [hx.1, hy.1], by rw [hre]; nlinarith [hx.2.1, hy.2.1],
    by rw [him]; nlinarith [hx.2.2.1, hy.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.1, hy.2.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.2.1, hy.2.2.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.2.2.1, hy.2.2.2.2.2.1],
    by rw [hre, him]; nlinarith [hx.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.1], ?_⟩
  rw [hre, him]
  have hlt : a * x.im + (1 - a) * y.im < a * omega2Cubic x.re + (1 - a) * omega2Cubic y.re := by
    nlinarith [hx.2.2.2.2.2.2.2, hy.2.2.2.2.2.2.2]
  exact hlt.trans_le hconc

private lemma isClosed_omega2ClosureSet : IsClosed omega2ClosureSet := by
  have heq : omega2ClosureSet = { z : ℂ | 0 ≤ z.re } ∩ ({ z : ℂ | z.re ≤ 4 } ∩
      ({ z : ℂ | 0 ≤ z.im } ∩ ({ z : ℂ | 1 - z.re ≤ z.im } ∩ ({ z : ℂ | z.re - 3 ≤ z.im } ∩
        ({ z : ℂ | z.im ≤ 6 - z.re } ∩ ({ z : ℂ | z.im ≤ 2 * z.re + 1 } ∩
          { z : ℂ | z.im ≤ omega2Cubic z.re })))))) := by
    ext z; exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩
  rw [heq]
  exact (isClosed_Ici.preimage Complex.continuous_re).inter
    ((isClosed_Iic.preimage Complex.continuous_re).inter
      ((isClosed_Ici.preimage Complex.continuous_im).inter
        ((isClosed_le (continuous_const.sub Complex.continuous_re) Complex.continuous_im).inter
          ((isClosed_le (Complex.continuous_re.sub continuous_const) Complex.continuous_im).inter
            ((isClosed_le Complex.continuous_im (continuous_const.sub Complex.continuous_re)).inter
              ((isClosed_le Complex.continuous_im
                ((continuous_const.mul Complex.continuous_re).add continuous_const)).inter
                (isClosed_le Complex.continuous_im
                  (continuous_omega2Cubic.comp Complex.continuous_re))))))))

private lemma isOpen_omega2Interior : IsOpen omega2Interior := by
  have heq : omega2Interior = { z : ℂ | 0 < z.re } ∩ ({ z : ℂ | z.re < 4 } ∩
      ({ z : ℂ | 0 < z.im } ∩ ({ z : ℂ | 1 - z.re < z.im } ∩ ({ z : ℂ | z.re - 3 < z.im } ∩
        ({ z : ℂ | z.im < 6 - z.re } ∩ ({ z : ℂ | z.im < 2 * z.re + 1 } ∩
          { z : ℂ | z.im < omega2Cubic z.re })))))) := by
    ext z; exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩
  rw [heq]
  exact (isOpen_Ioi.preimage Complex.continuous_re).inter
    ((isOpen_Iio.preimage Complex.continuous_re).inter
      ((isOpen_Ioi.preimage Complex.continuous_im).inter
        ((isOpen_lt (continuous_const.sub Complex.continuous_re) Complex.continuous_im).inter
          ((isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im).inter
            ((isOpen_lt Complex.continuous_im (continuous_const.sub Complex.continuous_re)).inter
              ((isOpen_lt Complex.continuous_im
                ((continuous_const.mul Complex.continuous_re).add continuous_const)).inter
                (isOpen_lt Complex.continuous_im
                  (continuous_omega2Cubic.comp Complex.continuous_re))))))))

private lemma trace_omega2Witness_subset : omega2Witness.trace ⊆ omega2ClosureSet := by
  rw [SplineBoundaryCurve.trace_eq_image_Icc]
  rintro _ ⟨u, hu, rfl⟩
  have hu0 : (0 : ℝ) ≤ u := hu.1
  have hu7 : u ≤ 7 := hu.2
  change omega2Gamma u ∈ omega2ClosureSet
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [omega2Gamma_eq_arc0 ⟨hu0, hu1⟩]
    have hcb : (0 : ℝ) ≤ omega2Cubic (1 + 2 * u) :=
      (by norm_num : (0 : ℝ) ≤ 3).trans
        (omega2Cubic_ge_three (x := 1 + 2 * u) (by linarith) (by linarith))
    refine ⟨by dsimp; linarith, by dsimp; linarith, le_rfl, by dsimp; linarith,
      by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; exact hcb⟩
  · rcases le_or_gt u 2 with hu2 | hu2
    · rw [omega2Gamma_eq_arc1 ⟨hu1.le, hu2⟩]
      have hc2 : u - 1 ≤ omega2Cubic (2 + u) :=
        by linarith [six_sub_le_omega2Cubic (x := 2 + u) (by linarith) (by linarith)]
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
        by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; exact hc2⟩
    · rcases le_or_gt u 3 with hu3 | hu3
      · rw [omega2Gamma_eq_arc2 ⟨hu2.le, hu3⟩]
        have h4 : omega2Cubic 4 = 2 := by norm_num [omega2Cubic]
        refine ⟨by dsimp; norm_num, by dsimp; norm_num, by dsimp; linarith,
          by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
          by dsimp; linarith, ?_⟩
        dsimp; rw [h4]; linarith
      · rcases le_or_gt u 4 with hu4 | hu4
        · rw [omega2Gamma_eq_arc3 ⟨hu3.le, hu4⟩]
          have hc : u - 1 ≤ omega2Cubic (7 - u) :=
            by linarith [six_sub_le_omega2Cubic (x := 7 - u) (by linarith) (by linarith)]
          exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
            by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; exact hc⟩
        · rcases le_or_gt u 5 with hu5 | hu5
          · rw [omega2Gamma_eq_arc4 ⟨hu4.le, hu5⟩]
            have h1x : 1 ≤ 11 - 2 * u := by linarith
            have h3x : 11 - 2 * u ≤ 3 := by linarith
            have hge := omega2Cubic_ge_three h1x h3x
            have h6 := omega2Cubic_le_six_sub (by linarith) h3x
            have h2p := omega2Cubic_le_two_mul_add_one h1x
            exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
              by dsimp; linarith, by dsimp; linarith, by dsimp; exact h6,
              by dsimp; exact h2p, le_rfl⟩
          · rcases le_or_gt u 6 with hu6 | hu6
            · rw [omega2Gamma_eq_arc5 ⟨hu5.le, hu6⟩]
              have hc := two_mul_add_one_le_omega2Cubic (x := 6 - u) (by linarith) (by linarith)
              exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
                by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
                by dsimp; linarith, by dsimp; linarith⟩
            · rw [omega2Gamma_eq_arc6 ⟨hu6.le, hu7⟩]
              have hc := two_mul_add_one_le_omega2Cubic (x := u - 6) (by linarith) (by linarith)
              exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
                by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
                by dsimp; linarith, by dsimp; linarith⟩

private lemma mem_trace_omega2_of_boundary {z : ℂ} (hzK : z ∈ omega2ClosureSet)
    (hz_not : z ∉ omega2Interior) : z ∈ omega2Witness.trace := by
  rw [SplineBoundaryCurve.trace_eq_image_Icc]
  change ∃ u ∈ Set.Icc (0 : ℝ) 7, omega2Gamma u = z
  rcases hzK.1.eq_or_lt with hre0 | hre0
  · have him1 : z.im = 1 := by linarith [hzK.2.2.2.1, hzK.2.2.2.2.2.2.1]
    refine ⟨6, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [omega2Gamma_eq_arc6 ⟨le_rfl, by norm_num⟩]
    apply Complex.ext <;> dsimp <;> linarith [hre0, him1]
  rcases hzK.2.1.eq_or_lt with hre4 | hre4
  · refine ⟨z.im + 1, ⟨by linarith [hzK.2.2.2.2.1], by linarith [hzK.2.2.2.2.2.1]⟩, ?_⟩
    rw [omega2Gamma_eq_arc2 ⟨by linarith [hzK.2.2.2.2.1], by linarith [hzK.2.2.2.2.2.1]⟩]
    apply Complex.ext <;> dsimp <;> linarith [hre4]
  rcases hzK.2.2.1.eq_or_lt with him0 | him0
  · have h1 : 1 ≤ z.re := by linarith [hzK.2.2.2.1]
    have h3 : z.re ≤ 3 := by linarith [hzK.2.2.2.2.1]
    refine ⟨(z.re - 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [omega2Gamma_eq_arc0 ⟨by linarith, by linarith⟩]
    apply Complex.ext <;> dsimp <;> linarith [him0]
  rcases hzK.2.2.2.1.eq_or_lt with h_arc6 | h_arc6
  · have h1 : z.re ≤ 1 := by linarith [hzK.2.2.1]
    refine ⟨z.re + 6, ⟨by linarith [hzK.1], by linarith⟩, ?_⟩
    rw [omega2Gamma_eq_arc6 ⟨by linarith [hzK.1], by linarith⟩]
    apply Complex.ext <;> dsimp <;> linarith [h_arc6]
  rcases hzK.2.2.2.2.1.eq_or_lt with h_arc1 | h_arc1
  · have h3 : 3 ≤ z.re := by linarith [hzK.2.2.1]
    refine ⟨z.re - 2, ⟨by linarith, by linarith [hzK.2.1]⟩, ?_⟩
    rw [omega2Gamma_eq_arc1 ⟨by linarith, by linarith [hzK.2.1]⟩]
    apply Complex.ext <;> dsimp <;> linarith [h_arc1]
  rcases hzK.2.2.2.2.2.1.eq_or_lt with h_arc3 | h_arc3
  · have h3 : 3 ≤ z.re := by
      by_contra hlt
      have hlt3 : z.re < 3 := lt_of_not_ge hlt
      have hid : 6 - z.re - omega2Cubic z.re = (3 - z.re) * (4 - z.re) * (z.re + 7) / 24 := by
        simp only [omega2Cubic]; ring
      have h3r : 0 < 3 - z.re := by linarith
      have h4r : 0 < 4 - z.re := by linarith
      have h7r : 0 < z.re + 7 := by linarith [hzK.1]
      have hpos : 0 < (3 - z.re) * (4 - z.re) * (z.re + 7) / 24 := by positivity
      linarith [hzK.2.2.2.2.2.2.2]
    refine ⟨7 - z.re, ⟨by linarith [hzK.2.1], by linarith⟩, ?_⟩
    rw [omega2Gamma_eq_arc3 ⟨by linarith [hzK.2.1], by linarith⟩]
    apply Complex.ext <;> dsimp <;> linarith [h_arc3]
  rcases hzK.2.2.2.2.2.2.1.eq_or_lt with h_arc5 | h_arc5
  · have h1 : z.re ≤ 1 := by
      by_contra hgt
      have hgt1 : 1 < z.re := lt_of_not_ge hgt
      have hid : 2 * z.re + 1 - omega2Cubic z.re =
          (z.re - 1) * (38 + 3 * (z.re - 1) + (z.re - 1) ^ 2) / 24 := by
        simp only [omega2Cubic]; ring
      have hq : 0 < 38 + 3 * (z.re - 1) + (z.re - 1) ^ 2 := by nlinarith
      have h1r : 0 < z.re - 1 := by linarith
      have hpos : 0 < (z.re - 1) * (38 + 3 * (z.re - 1) + (z.re - 1) ^ 2) / 24 := by positivity
      linarith [hzK.2.2.2.2.2.2.2]
    refine ⟨6 - z.re, ⟨by linarith, by linarith [hzK.1]⟩, ?_⟩
    rw [omega2Gamma_eq_arc5 ⟨by linarith, by linarith [hzK.1]⟩]
    apply Complex.ext <;> dsimp <;> linarith [h_arc5]
  · have h_arc4 : z.im = omega2Cubic z.re := by
      by_contra hne
      exact hz_not ⟨hre0, hre4, him0, h_arc6, h_arc1, h_arc3, h_arc5,
        lt_of_le_of_ne hzK.2.2.2.2.2.2.2 hne⟩
    have h1 : 1 ≤ z.re := by
      by_contra hlt
      have hlt1 : z.re < 1 := lt_of_not_ge hlt
      have hid : omega2Cubic z.re - (2 * z.re + 1) =
          (1 - z.re) * (38 + 3 * (z.re - 1) + (z.re - 1) ^ 2) / 24 := by
        simp only [omega2Cubic]; ring
      have hq : 0 < 38 + 3 * (z.re - 1) + (z.re - 1) ^ 2 := by nlinarith
      have h1r : 0 < 1 - z.re := by linarith
      have hpos : 0 < (1 - z.re) * (38 + 3 * (z.re - 1) + (z.re - 1) ^ 2) / 24 := by positivity
      linarith [hzK.2.2.2.2.2.2.1]
    have h3 : z.re ≤ 3 := by
      by_contra hgt
      have hgt3 : 3 < z.re := lt_of_not_ge hgt
      have hid : omega2Cubic z.re - (6 - z.re) = (z.re - 3) * (4 - z.re) * (z.re + 7) / 24 := by
        simp only [omega2Cubic]; ring
      have h3r : 0 < z.re - 3 := by linarith
      have h4r : 0 < 4 - z.re := by linarith [hzK.2.1]
      have h7r : 0 < z.re + 7 := by linarith [hzK.1]
      have hpos : 0 < (z.re - 3) * (4 - z.re) * (z.re + 7) / 24 := by positivity
      linarith [hzK.2.2.2.2.2.1]
    refine ⟨(11 - z.re) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [omega2Gamma_eq_arc4 ⟨by linarith, by linarith⟩]
    apply Complex.ext <;> dsimp
    · ring
    · rw [show 11 - 2 * ((11 - z.re) / 2) = z.re by ring, h_arc4]

/-- Exact characterization of the interior `filledHull C₂ \ C₂` of `omega2Witness`. -/
theorem omega2Witness_interiorℂ_eq : omega2Witness.interiorℂ = omega2Interior := by
  have hsub1 : omega2Interior ⊆ omega2Witness.interiorℂ := by
    have hbdd : Bornology.IsBounded omega2Interior := by
      refine isBounded_iff_forall_norm_le.mpr ⟨8, fun z hz ↦ ?_⟩
      have h1 : |z.re| ≤ 4 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
      have h2 : |z.im| ≤ 4 :=
        abs_le.mpr ⟨by linarith [hz.2.2.1],
          by linarith [hz.2.2.2.2.2.2.2, omega2Cubic_le_four hz.1.le hz.2.1.le]⟩
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
    have hfr : frontier omega2Interior ⊆ omega2Witness.trace := by
      have hsubK : omega2Interior ⊆ omega2ClosureSet := fun z hz ↦
        ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le, hz.2.2.2.2.2.1.le,
          hz.2.2.2.2.2.2.1.le, hz.2.2.2.2.2.2.2.le⟩
      have hcl : closure omega2Interior ⊆ omega2ClosureSet :=
        closure_minimal hsubK isClosed_omega2ClosureSet
      intro z hz
      have hz_not : z ∉ omega2Interior := by
        intro h
        exact hz.2 (by rwa [isOpen_omega2Interior.interior_eq])
      exact mem_trace_omega2_of_boundary (hcl hz.1) hz_not
    have hdisj : Disjoint omega2Interior omega2Witness.trace := by
      rw [Set.disjoint_left]
      intro z hz hzt
      rw [SplineBoundaryCurve.trace_eq_image_Icc] at hzt
      obtain ⟨u, hu, rfl⟩ := hzt
      have hu0 : (0 : ℝ) ≤ u := hu.1
      have hu7 : u ≤ 7 := hu.2
      change omega2Gamma u ∈ omega2Interior at hz
      rcases le_or_gt u 1 with hu1 | hu1
      · rw [omega2Gamma_eq_arc0 ⟨hu0, hu1⟩] at hz; linarith [hz.2.2.1]
      · rcases le_or_gt u 2 with hu2 | hu2
        · rw [omega2Gamma_eq_arc1 ⟨hu1.le, hu2⟩] at hz; linarith [hz.2.2.2.2.1]
        · rcases le_or_gt u 3 with hu3 | hu3
          · rw [omega2Gamma_eq_arc2 ⟨hu2.le, hu3⟩] at hz; linarith [hz.2.1]
          · rcases le_or_gt u 4 with hu4 | hu4
            · rw [omega2Gamma_eq_arc3 ⟨hu3.le, hu4⟩] at hz; linarith [hz.2.2.2.2.2.1]
            · rcases le_or_gt u 5 with hu5 | hu5
              · rw [omega2Gamma_eq_arc4 ⟨hu4.le, hu5⟩] at hz; exact hz.2.2.2.2.2.2.2.ne rfl
              · rcases le_or_gt u 6 with hu6 | hu6
                · rw [omega2Gamma_eq_arc5 ⟨hu5.le, hu6⟩] at hz; linarith [hz.2.2.2.2.2.2.1]
                · rw [omega2Gamma_eq_arc6 ⟨hu6.le, hu7⟩] at hz; linarith [hz.2.2.2.1]
    intro z hz
    exact ⟨TauCeti.subset_filledHull_of_frontier_subset hbdd hfr hz,
      Set.disjoint_left.mp hdisj hz⟩
  refine Set.Subset.antisymm (fun z hz ↦ ?_) hsub1
  have hcl_conv : closedConvexHull ℝ omega2Witness.trace ⊆ omega2ClosureSet :=
    closedConvexHull_min trace_omega2Witness_subset convex_omega2ClosureSet
      isClosed_omega2ClosureSet
  have hzK : z ∈ omega2ClosureSet :=
    hcl_conv (TauCeti.filledHull_subset_closedConvexHull omega2Witness.nonempty_trace hz.1)
  by_contra hz_not
  exact hz.2 (mem_trace_omega2_of_boundary hzK hz_not)

theorem omega2Witness_domain_eq :
    omega2Witness.domain = complexToEuclidean2 '' omega2Interior := by
  rw [SplineBoundaryCurve.domain_def, omega2Witness_interiorℂ_eq]

/-- Proof that `omega2Witness.domain` is convex. -/
theorem convex_omega2Domain : Convex ℝ omega2Witness.domain := by
  rw [omega2Witness_domain_eq]
  exact complex_linear_image_convex convex_omega2Interior

theorem omega2Witness_exact (n : ℕ) :
    ∀ q ∈ TauCeti.polynomialsDegLE (Fin 2) n,
      ∫ x in omega2Witness.domain, q x =
        ∑ i : Fin 2 → Fin (n + 1),
          splineCheapWeights omega2Witness omega2Witness.boxMin omega2Witness.boxMax n i *
            q (gaussChebBoxNode omega2Witness.boxMin omega2Witness.boxMax n i) :=
  splineCheap_exact omega2Witness n

theorem omega2Witness_christoffel_bound (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1),
        |splineCheapWeights omega2Witness omega2Witness.boxMin omega2Witness.boxMax n i| ≤
      volume.real omega2Witness.domain * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) :=
  splineCheap_christoffel_bound omega2Witness n

theorem omega2Witness_absCont_stability (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1),
        |splineCheapWeights omega2Witness omega2Witness.boxMin omega2Witness.boxMax n i| ≤
      Real.pi * Real.sqrt (volume.real omega2Witness.domain *
        (((omega2Witness.boxMax 0 - omega2Witness.boxMin 0) / 2) *
          ((omega2Witness.boxMax 1 - omega2Witness.boxMin 1) / 2))) :=
  splineCheap_absCont_stability omega2Witness n

end OmegaTwo

end Papers.arxiv_2510_23069

end

end
