module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_07689.CanonicalForms
public import Papers.arxiv_2506_07689.GeneralQuadratic
public import Papers.arxiv_2506_07689.OrbitStructure

import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Orbit Dimensions and Main Covering-Dimension Theorem

This module completes Section 4 of Vitalij A. Chatyrko and Alexandre Karassev, *"Simple polynomial
equations over `(2 × 2)`-matrices"* (`arXiv:2506.07689`, 2025-06-09): the exact covering dimension
`2` and embedded $\mathbb{R}^2$-sheets of the non-scalar similarity orbits $S(D(p, q))$
($p \neq q$), $S(J(p))$, and $S(R(a, b))$ ($b \neq 0$) in Corollary 4.4 (`cor_about_S`), and the
main dimension theorem $\dim S = 2$ for every real polynomial equation $f(X) = O$ of degree at
least `2` in Theorem 4.5 (`theorem_dim`).

## Main declarations

* `orbitSurfaceEmbed`, `coveringDim_similarityOrbit_diagTwo`,
  `coveringDim_similarityOrbit_jordanTwo`, `coveringDim_similarityOrbit_rotScaleTwo`,
  `exists_subset_homeomorph_euclideanTwo_similarityOrbit_diagTwo`,
  `exists_subset_homeomorph_euclideanTwo_similarityOrbit_jordanTwo`,
  `exists_subset_homeomorph_euclideanTwo_similarityOrbit_rotScaleTwo`: covering dimension `2` and
  embedded $\mathbb{R}^2$ sheets inside non-scalar similarity orbits.
* `coveringDim_scalarPolySolSet`, `coveringDim_matrixPolySolSet_smul_one`: main theorem
  $\dim S = 2$ for every real polynomial of degree at least `2`.

## Source correspondence

* Corollary 4.4 (`\label{cor_about_S}`, lines 418–426): `orbitSurfaceEmbed`,
  `coveringDim_similarityOrbit_diagTwo`, `coveringDim_similarityOrbit_jordanTwo`,
  `coveringDim_similarityOrbit_rotScaleTwo`,
  `exists_subset_homeomorph_euclideanTwo_similarityOrbit_diagTwo`,
  `exists_subset_homeomorph_euclideanTwo_similarityOrbit_jordanTwo`,
  `exists_subset_homeomorph_euclideanTwo_similarityOrbit_rotScaleTwo`.
* Theorem 4.5 (`\label{theorem_dim}`, lines 428–430): `coveringDim_scalarPolySolSet`,
  `coveringDim_matrixPolySolSet_smul_one`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

open TopologicalSpace

/-! ### Covering dimension `2` and embedded $\mathbb{R}^2$ sheets of similarity orbits -/

section OrbitDimensions

/-- Explicit smooth surface parametrization `(u, v) ↦ s • 1 + ...` in `Matrix (Fin 2) (Fin 2) ℝ`
with constant trace `2 * s`, constant determinant `s ^ 2 + α`, and positive `(0, 1)` entry
`exp u`. -/
noncomputable def orbitSurfaceEmbed (s α : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matTwo (s + Real.sqrt (1 + Real.exp p.2)) (Real.exp p.1)
    ((-α - 1 - Real.exp p.2) * Real.exp (-p.1)) (s - Real.sqrt (1 + Real.exp p.2))

/-- Unfolding identity for `orbitSurfaceEmbed`. -/
theorem orbitSurfaceEmbed_def (s α : ℝ) (p : ℝ × ℝ) :
    orbitSurfaceEmbed s α p =
      matTwo (s + Real.sqrt (1 + Real.exp p.2)) (Real.exp p.1)
        ((-α - 1 - Real.exp p.2) * Real.exp (-p.1)) (s - Real.sqrt (1 + Real.exp p.2)) := rfl

private theorem continuous_orbitSurfaceEmbed (s α : ℝ) : Continuous (orbitSurfaceEmbed s α) := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (1 + Real.exp p.2) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_snd)).sqrt
  have h2 : Continuous fun p : ℝ × ℝ ↦ Real.exp p.1 :=
    Real.continuous_exp.comp continuous_fst
  have h3 : Continuous fun p : ℝ × ℝ ↦ (-α - 1 - Real.exp p.2) * Real.exp (-p.1) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_snd)).mul
      (Real.continuous_exp.comp continuous_fst.neg)
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const.add h1
  · exact h2
  · exact h3
  · exact continuous_const.sub h1

private theorem trace_orbitSurfaceEmbed (s α : ℝ) (p : ℝ × ℝ) :
    (orbitSurfaceEmbed s α p).trace = 2 * s := by
  rw [orbitSurfaceEmbed_def, trace_matTwo]; ring

private theorem orbitSurfaceEmbed_zero_one_mul_one_zero (s α : ℝ) (p : ℝ × ℝ) :
    (orbitSurfaceEmbed s α p) 0 1 * (orbitSurfaceEmbed s α p) 1 0 = -α - 1 - Real.exp p.2 := by
  rw [orbitSurfaceEmbed_def, matTwo_zero_one, matTwo_one_zero]
  calc
    Real.exp p.1 * ((-α - 1 - Real.exp p.2) * Real.exp (-p.1)) =
      (-α - 1 - Real.exp p.2) * (Real.exp p.1 * Real.exp (-p.1)) := by ring
    _ = (-α - 1 - Real.exp p.2) * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ = -α - 1 - Real.exp p.2 := mul_one _

private theorem det_orbitSurfaceEmbed (s α : ℝ) (p : ℝ × ℝ) :
    (orbitSurfaceEmbed s α p).det = s ^ 2 + α := by
  have hsq : Real.sqrt (1 + Real.exp p.2) ^ 2 = 1 + Real.exp p.2 :=
    Real.sq_sqrt (by positivity)
  have hprod := orbitSurfaceEmbed_zero_one_mul_one_zero s α p
  rw [orbitSurfaceEmbed_def, matTwo_zero_one, matTwo_one_zero] at hprod
  rw [orbitSurfaceEmbed_def, det_matTwo, hprod]
  linear_combination -hsq

private theorem orbitSurfaceEmbed_notMem_range_scalar (s α : ℝ) (p : ℝ × ℝ) :
    orbitSurfaceEmbed s α p ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rw [TauCeti.mem_range_scalar_fin_two_iff]
  rintro ⟨h01, -, -⟩
  rw [orbitSurfaceEmbed_def, matTwo_zero_one] at h01
  exact (Real.exp_pos p.1).ne' h01

/-- Homeomorphism between `ℝ × ℝ` and `Set.range (orbitSurfaceEmbed s α)`. -/
private noncomputable def orbitSurfaceHomeomorph (s α : ℝ) :
    (ℝ × ℝ) ≃ₜ ↥(Set.range (orbitSurfaceEmbed s α)) where
  toFun p := ⟨orbitSurfaceEmbed s α p, Set.mem_range_self p⟩
  invFun X := (Real.log (X.1 0 1), Real.log (-α - 1 - X.1 0 1 * X.1 1 0))
  left_inv p := by
    refine Prod.ext (Real.log_exp p.1) ?_
    change Real.log (-α - 1 - (orbitSurfaceEmbed s α p) 0 1 * (orbitSurfaceEmbed s α p) 1 0) = p.2
    rw [orbitSurfaceEmbed_zero_one_mul_one_zero, sub_sub_cancel, Real.log_exp]
  right_inv X := by
    obtain ⟨p, hp⟩ := X.2
    apply Subtype.ext
    dsimp only
    rw [← hp]
    have h1 : Real.log ((orbitSurfaceEmbed s α p) 0 1) = p.1 := by
      simp [orbitSurfaceEmbed_def]
    have h2 : Real.log
        (-α - 1 - (orbitSurfaceEmbed s α p) 0 1 * (orbitSurfaceEmbed s α p) 1 0) = p.2 := by
      rw [orbitSurfaceEmbed_zero_one_mul_one_zero, sub_sub_cancel, Real.log_exp]
    exact congrArg (orbitSurfaceEmbed s α) (Prod.ext h1 h2)
  continuous_toFun := (continuous_orbitSurfaceEmbed s α).subtype_mk _
  continuous_invFun := by
    have hc1 : Continuous fun Y : ↥(Set.range (orbitSurfaceEmbed s α)) ↦ Y.1 0 1 :=
      continuous_subtype_val.matrix_elem 0 1
    have hc2 : Continuous fun Y : ↥(Set.range (orbitSurfaceEmbed s α)) ↦
        -α - 1 - Y.1 0 1 * Y.1 1 0 :=
      continuous_const.sub ((continuous_subtype_val.matrix_elem 0 1).mul
        (continuous_subtype_val.matrix_elem 1 0))
    have hne1 : ∀ Y : ↥(Set.range (orbitSurfaceEmbed s α)), Y.1 0 1 ∈ ({0} : Set ℝ)ᶜ := by
      rintro ⟨_, p, rfl⟩
      simp [orbitSurfaceEmbed_def, (Real.exp_pos p.1).ne']
    have hne2 : ∀ Y : ↥(Set.range (orbitSurfaceEmbed s α)),
        -α - 1 - Y.1 0 1 * Y.1 1 0 ∈ ({0} : Set ℝ)ᶜ := by
      rintro ⟨_, p, rfl⟩
      rw [orbitSurfaceEmbed_zero_one_mul_one_zero, sub_sub_cancel]
      exact Set.mem_compl_singleton_iff.mpr (Real.exp_pos p.2).ne'
    exact (Real.continuousOn_log.comp_continuous hc1 hne1).prodMk
      (Real.continuousOn_log.comp_continuous hc2 hne2)

private theorem exists_subset_homeomorph_euclideanTwo_of_orbit {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ns : B ∉ Set.range (Matrix.scalar (Fin 2))) (s α : ℝ)
    (htr : B.trace = 2 * s) (hdet : B.det = s ^ 2 + α) :
    ∃ T : Set (Matrix (Fin 2) (Fin 2) ℝ),
      T ⊆ similarityOrbit B ∧ Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨Set.range (orbitSurfaceEmbed s α), ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [mem_similarityOrbit_iff_isConj]
    exact (isConj_iff_trace_and_det_of_notMem_range_scalar hB_ns
      (orbitSurfaceEmbed_notMem_range_scalar s α p)).mpr
      ⟨htr.trans (trace_orbitSurfaceEmbed s α p).symm,
        hdet.trans (det_orbitSurfaceEmbed s α p).symm⟩
  · let eProd : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun v ↦ (v 0, v 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        continuous_toFun := continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd]
        continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
    exact ⟨(orbitSurfaceHomeomorph s α).symm.trans
      (eProd.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph)⟩

/-- Whenever `p ≠ q`, the similarity orbit $S(D(p, q))$ has covering dimension `2`. -/
theorem coveringDim_similarityOrbit_diagTwo {p q : ℝ} (hpq : p ≠ q) :
    coveringDim ↥(similarityOrbit (diagTwo p q)) = 2 := by
  let f : Polynomial ℝ := (Polynomial.X - Polynomial.C p) * (Polynomial.X - Polynomial.C q)
  have hf_ne : f ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero p) (Polynomial.X_sub_C_ne_zero q)
  have hS_eq : scalarPolySolSet f = quadScalarSolSet (-(p + q)) (p * q) := by
    rw [quadScalarSolSet_eq_scalarPolySolSet]; congr 1
    simp only [f, Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring
  have hdim_S : coveringDim ↥(scalarPolySolSet f) = 2 := by
    rw [hS_eq]; exact coveringDim_quadScalarSolSet (-(p + q)) (p * q)
  have hroot_iff : ∀ r : ℝ, f.IsRoot r ↔ r = p ∨ r = q := fun r ↦ by
    simp [f, Polynomial.IsRoot, sub_eq_zero]
  have hno_mult : ∀ r : ℝ, ¬ 2 ≤ f.rootMultiplicity r := fun r hr ↦ by
    have hr1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hf_ne).mp
      (Nat.lt_of_lt_of_le Nat.one_lt_two hr)
    have hderiv : f.derivative =
        (Polynomial.X - Polynomial.C q) + (Polynomial.X - Polynomial.C p) := by
      simp [f, Polynomial.derivative_mul]
    have h2r : r - q + (r - p) = 0 := by simpa [hderiv] using hr1.2.eq_zero
    rcases (hroot_iff r).mp hr1.1 with rfl | rfl <;> exact hpq (by linarith)
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      have hf' : f =
          Polynomial.X ^ 2 + Polynomial.C (-(p + q)) * Polynomial.X + Polynomial.C (p * q) := by
        simp only [f, Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring
      rw [hf', quad_aeval_complex_eq_zero_iff (-(p + q)) (p * q) a b hb] at haev
      have hneg : -(p - q) ^ 2 = 4 * b ^ 2 := by linarith [haev.2]
      linarith [sq_nonneg (p - q), sq_pos_of_ne_zero hb.ne']
  have hS_decomp : scalarPolySolSet f =
      {diagTwo p p, diagTwo q q} ∪ similarityOrbit (diagTwo p q) := by
    rw [scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne]
    ext X
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop]
    constructor
    · rintro (((⟨r, hr, hX⟩ | ⟨r, hr, _⟩) | ⟨r, s, ⟨hrs, hr, hs⟩, hX⟩) | ⟨a, b, hab, _⟩)
      · rcases (hroot_iff r).mp hr with rfl | rfl
        · exact .inl (.inl (by simpa using hX))
        · exact .inl (.inr (by simpa using hX))
      · exact absurd hr (hno_mult r)
      · rcases (hroot_iff r).mp hr with rfl | rfl <;>
          rcases (hroot_iff s).mp hs with rfl | rfl
        · exact absurd hrs (lt_irrefl _)
        · exact .inr hX
        · exact .inr (by rwa [similarityOrbit_diagTwo_swap])
        · exact absurd hrs (lt_irrefl _)
      · exact absurd hab (hno_c a b)
    · rintro ((rfl | rfl) | hX)
      · exact .inl (.inl (.inl ⟨p, (hroot_iff p).mpr (.inl rfl), self_mem_similarityOrbit _⟩))
      · exact .inl (.inl (.inl ⟨q, (hroot_iff q).mpr (.inr rfl), self_mem_similarityOrbit _⟩))
      · rcases lt_or_gt_of_ne hpq with hpq_lt | hqp_lt
        · exact .inl (.inr ⟨p, q, ⟨hpq_lt, (hroot_iff p).mpr (.inl rfl),
            (hroot_iff q).mpr (.inr rfl)⟩, hX⟩)
        · exact .inl (.inr ⟨q, p, ⟨hqp_lt, (hroot_iff q).mpr (.inr rfl),
            (hroot_iff p).mpr (.inl rfl)⟩, by rwa [similarityOrbit_diagTwo_swap]⟩)
  have hdisj : Disjoint ({diagTwo p p, diagTwo q q} : Set (Matrix (Fin 2) (Fin 2) ℝ))
      (similarityOrbit (diagTwo p q)) := by
    rw [Set.disjoint_left]
    rintro _ (rfl | rfl) hX <;>
      exact Set.disjoint_left.mp (disjoint_similarityOrbit_diagTwo_self_diagTwo hpq)
        (self_mem_similarityOrbit _) hX
  exact coveringDim_eq_of_union_finite hS_decomp ((Set.finite_singleton _).insert _) hdisj
    (similarityOrbit_nonempty _) hdim_S

/-- For every `p : ℝ`, the similarity orbit $S(J(p))$ has covering dimension `2`. -/
theorem coveringDim_similarityOrbit_jordanTwo (p : ℝ) :
    coveringDim ↥(similarityOrbit (jordanTwo p)) = 2 := by
  let f : Polynomial ℝ := (Polynomial.X - Polynomial.C p) ^ 2
  have hf_ne : f ≠ 0 := pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero p)
  have hS_eq : scalarPolySolSet f = quadScalarSolSet (-2 * p) (p ^ 2) := by
    rw [quadScalarSolSet_eq_scalarPolySolSet]; congr 1
    simp only [f, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_pow]; ring
  have hdim_S : coveringDim ↥(scalarPolySolSet f) = 2 := by
    rw [hS_eq]; exact coveringDim_quadScalarSolSet (-2 * p) (p ^ 2)
  have hroot_iff : ∀ r : ℝ, f.IsRoot r ↔ r = p := fun r ↦ by
    simp [f, Polynomial.IsRoot, sub_eq_zero]
  have hmult_iff : ∀ r : ℝ, 2 ≤ f.rootMultiplicity r ↔ r = p := fun r ↦ by
    rw [show 2 ≤ f.rootMultiplicity r ↔ 1 < f.rootMultiplicity r by omega,
      Polynomial.one_lt_rootMultiplicity_iff_isRoot hf_ne, hroot_iff]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simp [f, Polynomial.IsRoot, Polynomial.derivative_pow]
  have hno_c : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) :=
    fun a b ⟨hb, haev⟩ ↦ by
      have hf' : f = Polynomial.X ^ 2 + Polynomial.C (-2 * p) * Polynomial.X +
          Polynomial.C (p ^ 2) := by
        simp only [f, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_pow]
        ring
      rw [hf', quad_aeval_complex_eq_zero_iff (-2 * p) (p ^ 2) a b hb] at haev
      linarith [sq_pos_of_ne_zero hb.ne']
  have hS_decomp : scalarPolySolSet f = {diagTwo p p} ∪ similarityOrbit (jordanTwo p) := by
    rw [scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne]
    ext X
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (((⟨r, hr, hX⟩ | ⟨r, hr, hX⟩) | ⟨r, s, ⟨hrs, hr, hs⟩, _⟩) | ⟨a, b, hab, _⟩)
      · rw [(hroot_iff r).mp hr] at hX; exact .inl (by simpa using hX)
      · rw [(hmult_iff r).mp hr] at hX; exact .inr hX
      · rw [(hroot_iff r).mp hr, (hroot_iff s).mp hs] at hrs; exact absurd hrs (lt_irrefl _)
      · exact absurd hab (hno_c a b)
    · rintro (rfl | hX)
      · exact .inl (.inl (.inl ⟨p, (hroot_iff p).mpr rfl, self_mem_similarityOrbit _⟩))
      · exact .inl (.inl (.inr ⟨p, (hmult_iff p).mpr rfl, hX⟩))
  have hdisj : Disjoint ({diagTwo p p} : Set (Matrix (Fin 2) (Fin 2) ℝ))
      (similarityOrbit (jordanTwo p)) := by
    rw [Set.disjoint_left]
    rintro _ rfl hX
    exact Set.disjoint_left.mp (disjoint_similarityOrbit_diagTwo_self_jordanTwo p p)
      (self_mem_similarityOrbit _) hX
  exact coveringDim_eq_of_union_finite hS_decomp (Set.finite_singleton _) hdisj
    (similarityOrbit_nonempty _) hdim_S

/-- Whenever `b ≠ 0`, the similarity orbit $S(R(a, b))$ has covering dimension `2`. -/
theorem coveringDim_similarityOrbit_rotScaleTwo {a b : ℝ} (hb : b ≠ 0) :
    coveringDim ↥(similarityOrbit (rotScaleTwo a b)) = 2 := by
  wlog hb_pos : 0 < b generalizing b
  · have hb' : 0 < -b := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hb_pos) hb)
    have heq := similarityOrbit_rotScaleTwo_neg a b
    rw [← heq]
    exact this (neg_ne_zero.mpr hb) hb'
  let f : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := congr_arg (Polynomial.eval a) h0
    simp [f, hb] at this
  have hS_eq : scalarPolySolSet f = quadScalarSolSet (-2 * a) (a ^ 2 + b ^ 2) := by
    rw [quadScalarSolSet_eq_scalarPolySolSet]; congr 1
    simp only [f, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat,
      Polynomial.C_pow]; ring
  have hdim_S : coveringDim ↥(scalarPolySolSet f) = 2 := by
    rw [hS_eq]; exact coveringDim_quadScalarSolSet (-2 * a) (a ^ 2 + b ^ 2)
  have hno_r : ∀ p : ℝ, ¬ f.IsRoot p := fun p hp ↦ by
    have hev := hp.eq_zero
    simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    linarith [sq_nonneg (p - a), sq_pos_of_ne_zero hb]
  have hno_m : ∀ p : ℝ, ¬ 2 ≤ f.rootMultiplicity p := fun p hp ↦
    hno_r p ((Polynomial.rootMultiplicity_pos hf_ne).mp (Nat.lt_of_lt_of_le zero_lt_two hp))
  have hc_iff : ∀ u v : ℝ, (0 < v ∧ Polynomial.aeval ((u : ℂ) + Complex.I * v) f = 0) ↔
      u = a ∧ v = b := fun u v ↦ by
    have hf' : f = Polynomial.X ^ 2 + Polynomial.C (-2 * a) * Polynomial.X +
        Polynomial.C (a ^ 2 + b ^ 2) := by
      simp only [f, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat,
        Polynomial.C_pow]; ring
    rw [hf']
    constructor
    · rintro ⟨hv, haev⟩
      rw [quad_aeval_complex_eq_zero_iff (-2 * a) (a ^ 2 + b ^ 2) u v hv] at haev
      have hv_sq : v ^ 2 = b ^ 2 := by linarith [haev.2]
      rcases eq_or_eq_neg_of_sq_eq_sq v b hv_sq with rfl | rfl
      · exact ⟨by linarith [haev.1], rfl⟩
      · linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨hb_pos, (quad_aeval_complex_eq_zero_iff (-2 * u) (u ^ 2 + v ^ 2) u v hb_pos).mpr
        ⟨by ring, by ring⟩⟩
  have hS_orb : scalarPolySolSet f = similarityOrbit (rotScaleTwo a b) := by
    rw [scalarPolySolSet_eq_biUnion_similarityOrbit hf_ne]
    ext X
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (((⟨p, hp, _⟩ | ⟨p, hp, _⟩) | ⟨p, q, ⟨-, hp, _⟩, _⟩) | ⟨u, v, huv, hX⟩)
      · exact absurd hp (hno_r p)
      · exact absurd hp (hno_m p)
      · exact absurd hp (hno_r p)
      · obtain ⟨rfl, rfl⟩ := (hc_iff u v).mp huv
        exact hX
    · intro hX
      exact .inr ⟨a, b, (hc_iff a b).mpr ⟨rfl, rfl⟩, hX⟩
  rwa [← hS_orb]

/-- Whenever `p ≠ q`, $S(D(p, q))$ contains a subset homeomorphic to $\mathbb{R}^2$. -/
theorem exists_subset_homeomorph_euclideanTwo_similarityOrbit_diagTwo {p q : ℝ} (hpq : p ≠ q) :
    ∃ T : Set (Matrix (Fin 2) (Fin 2) ℝ),
      T ⊆ similarityOrbit (diagTwo p q) ∧ Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have hns : diagTwo p q ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    rintro ⟨-, -, h00⟩
    exact hpq h00
  refine exists_subset_homeomorph_euclideanTwo_of_orbit hns ((p + q) / 2) (-((p - q) / 2) ^ 2)
    (by rw [trace_diagTwo]; ring) (by rw [det_diagTwo]; ring)

/-- For every `p : ℝ`, $S(J(p))$ contains a subset homeomorphic to $\mathbb{R}^2$. -/
theorem exists_subset_homeomorph_euclideanTwo_similarityOrbit_jordanTwo (p : ℝ) :
    ∃ T : Set (Matrix (Fin 2) (Fin 2) ℝ),
      T ⊆ similarityOrbit (jordanTwo p) ∧ Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have hns : jordanTwo p ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    rintro ⟨h01, -, -⟩
    norm_num at h01
  refine exists_subset_homeomorph_euclideanTwo_of_orbit hns p 0
    (by rw [trace_jordanTwo]; ring) (by rw [det_jordanTwo]; ring)

/-- Whenever `b ≠ 0`, $S(R(a, b))$ contains a subset homeomorphic to $\mathbb{R}^2$. -/
theorem exists_subset_homeomorph_euclideanTwo_similarityOrbit_rotScaleTwo {a b : ℝ} (hb : b ≠ 0) :
    ∃ T : Set (Matrix (Fin 2) (Fin 2) ℝ),
      T ⊆ similarityOrbit (rotScaleTwo a b) ∧ Nonempty (↥T ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have hns : rotScaleTwo a b ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]
    rintro ⟨h01, -, -⟩
    exact hb h01
  refine exists_subset_homeomorph_euclideanTwo_of_orbit hns a (b ^ 2)
    (by rw [trace_rotScaleTwo]; ring) (by rw [det_rotScaleTwo])

end OrbitDimensions

/-! ### Main dimension theorem $\dim S = 2$ for degree $\ge 2$ real polynomials -/

section MainDimensionTheorem

private theorem exists_two_dim_orbit_subset_scalarPolySolSet {f : Polynomial ℝ}
    (hf : 2 ≤ f.natDegree) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      similarityOrbit B ⊆ scalarPolySolSet f ∧ coveringDim ↥(similarityOrbit B) = 2 := by
  let fC : Polynomial ℂ := f.map (algebraMap ℝ ℂ)
  have hfC_deg : fC.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective
    Complex.ofReal_injective _
  have hcard : 2 ≤ fC.roots.card := by
    have hsplits : fC.Splits := IsAlgClosed.splits fC
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hfC_deg]
    exact hf
  by_cases him : ∃ z ∈ fC.roots, z.im ≠ 0
  · obtain ⟨z, hz_mem, hz_im⟩ := him
    have haev : Polynomial.aeval z f = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact (Polynomial.isRoot_of_mem_roots hz_mem).eq_zero
    have hz_eq : (z.re : ℂ) + Complex.I * z.im = z := by
      rw [mul_comm Complex.I _, Complex.re_add_im]
    by_cases hpos : 0 < z.im
    · refine ⟨rotScaleTwo z.re z.im, fun A hA ↦ ?_, coveringDim_similarityOrbit_rotScaleTwo hz_im⟩
      have hrot : rotScaleTwo z.re z.im ∈ scalarPolySolSet f := by
        rw [rotScaleTwo_mem_scalarPolySolSet_iff_left, hz_eq]; exact haev
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hA) hrot
    · have hneg : 0 < (-z.im) := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hz_im)
      refine ⟨rotScaleTwo z.re (-z.im), fun A hA ↦ ?_,
        coveringDim_similarityOrbit_rotScaleTwo hneg.ne'⟩
      have hrot : rotScaleTwo z.re (-z.im) ∈ scalarPolySolSet f := by
        rw [rotScaleTwo_mem_scalarPolySolSet_iff_left]
        have hconj := aeval_sub_I_mul_eq_star f z.re z.im
        rw [hz_eq, haev, star_zero] at hconj
        simpa [sub_eq_add_neg, mul_neg] using hconj
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hA) hrot
  · push Not at him
    have hroots_ne : fC.roots ≠ 0 := fun h0 ↦ by simp [h0] at hcard
    obtain ⟨z₁, hz₁⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have isRoot_re_of_mem : ∀ z ∈ fC.roots, f.IsRoot z.re := fun z hz ↦ by
      have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [him z hz])
      have hz_ev := (Polynomial.isRoot_of_mem_roots hz).eq_zero
      rw [← hz_real, Polynomial.eval_map_algebraMap] at hz_ev
      have haeval : Polynomial.aeval (z.re : ℂ) f = ((f.eval z.re : ℝ) : ℂ) := by
        simpa using Polynomial.aeval_algHom_apply (Algebra.ofId ℝ ℂ) z.re f
      rw [haeval, Complex.ofReal_eq_zero] at hz_ev
      exact hz_ev
    by_cases hex : ∃ z₂ ∈ fC.roots, z₂ ≠ z₁
    · obtain ⟨z₂, hz₂, hne⟩ := hex
      have hp_root : f.IsRoot z₁.re := isRoot_re_of_mem z₁ hz₁
      have hq_root : f.IsRoot z₂.re := isRoot_re_of_mem z₂ hz₂
      have hre_ne : z₁.re ≠ z₂.re := fun heq ↦ hne <|
        Complex.ext heq.symm ((him z₂ hz₂).trans (him z₁ hz₁).symm)
      refine ⟨diagTwo z₁.re z₂.re, fun A hA ↦ ?_, coveringDim_similarityOrbit_diagTwo hre_ne⟩
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hA)
        ((diagTwo_mem_scalarPolySolSet_iff f z₁.re z₂.re).mpr ⟨hp_root.eq_zero, hq_root.eq_zero⟩)
    · push Not at hex
      have hsub : fC.roots = Multiset.replicate fC.roots.card z₁ :=
        Multiset.eq_replicate_card.mpr fun z hz ↦ hex z hz
      have hfC_ne : fC ≠ 0 := fun h0 ↦ by
        have : fC.natDegree = 0 := by simp [h0]
        omega
      have hcnt : 2 ≤ fC.rootMultiplicity z₁ := by
        rw [← Polynomial.count_roots fC, hsub, Multiset.count_replicate]
        simpa using hcard
      have hp_mult : 2 ≤ f.rootMultiplicity z₁.re := by
        have hz₁_real : (z₁.re : ℂ) = z₁ := Complex.ext rfl (by simp [him z₁ hz₁])
        have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
        rwa [Polynomial.eq_rootMultiplicity_map hinj, Complex.coe_algebraMap, hz₁_real]
      have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
      refine ⟨jordanTwo z₁.re, fun A hA ↦ ?_, coveringDim_similarityOrbit_jordanTwo z₁.re⟩
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hA)
        ((jordanTwo_mem_scalarPolySolSet_iff hf_ne z₁.re).mpr hp_mult)

/-- For every real polynomial `f` of degree at least `2`, the solution set `scalarPolySolSet f`
has Lebesgue covering dimension `2`. -/
theorem coveringDim_scalarPolySolSet {f : Polynomial ℝ} (hf : 2 ≤ f.natDegree) :
    coveringDim ↥(scalarPolySolSet f) = 2 := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hup : coveringDim ↥(scalarPolySolSet f) ≤ 2 := by
    let Orbs := canonicalSolutionOrbits f
    let _ : Finite Orbs := (finite_canonicalSolutionOrbits hf_ne).to_subtype
    have horb_prop : ∀ O : Orbs, SigmaCompactSpace ↥O.1 ∧ coveringDim ↥O.1 ≤ 2 := fun ⟨O, hO⟩ ↦ by
      rcases hO with (((⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨p, q, ⟨hpq, -, -⟩, rfl⟩) |
          ⟨a, b, ⟨hb, -⟩, rfl⟩)
      · exact ⟨instSigmaCompactSpaceSimilarityOrbit _, by
          rw [coveringDim_similarityOrbit_diagTwo_self]; norm_num⟩
      · exact ⟨instSigmaCompactSpaceSimilarityOrbit _,
          (coveringDim_similarityOrbit_jordanTwo p).le⟩
      · exact ⟨instSigmaCompactSpaceSimilarityOrbit _,
          (coveringDim_similarityOrbit_diagTwo hpq.ne).le⟩
      · exact ⟨instSigmaCompactSpaceSimilarityOrbit _,
          (coveringDim_similarityOrbit_rotScaleTwo hb.ne').le⟩
    let K : Orbs → ℕ → Set (Matrix (Fin 2) (Fin 2) ℝ) := fun O n ↦
      let _ : SigmaCompactSpace ↥O.1 := (horb_prop O).1
      (Subtype.val : ↥O.1 → Matrix (Fin 2) (Fin 2) ℝ) '' compactCovering ↥O.1 n
    let F : Orbs × ℕ → Set ↥(scalarPolySolSet f) := fun ⟨O, n⟩ ↦ Subtype.val ⁻¹' K O n
    have hO_sub : ∀ O : Orbs, O.1 ⊆ scalarPolySolSet f := fun ⟨O, hO⟩ x hx ↦ by
      rw [← sUnion_canonicalSolutionOrbits hf_ne]; exact Set.mem_sUnion.mpr ⟨O, hO, hx⟩
    have hK_compact : ∀ O n, IsCompact (K O n) := fun O n ↦ by
      let _ : SigmaCompactSpace ↥O.1 := (horb_prop O).1
      exact (isCompact_compactCovering ↥O.1 n).image continuous_subtype_val
    have hFc : ∀ p : Orbs × ℕ, IsClosed (F p) := fun ⟨O, n⟩ ↦
      (hK_compact O n).isClosed.preimage continuous_subtype_val
    have hFcov : (⋃ p : Orbs × ℕ, F p) = Set.univ := by
      apply Set.eq_univ_of_forall; intro ⟨X, hX⟩
      rw [← sUnion_canonicalSolutionOrbits hf_ne] at hX
      obtain ⟨O, hO, hXO⟩ := Set.mem_sUnion.mp hX
      let O' : Orbs := ⟨O, hO⟩
      let _ : SigmaCompactSpace ↥O'.1 := (horb_prop O').1
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨X, hXO⟩ : ↥O'.1)
      exact Set.mem_iUnion.mpr ⟨(O', n), ⟨⟨X, hXO⟩, hn, rfl⟩⟩
    have hFdim : ∀ p : Orbs × ℕ, HasCoveringDimLE (F p) 2 := fun ⟨O, n⟩ ↦ by
      let _ : SigmaCompactSpace ↥O.1 := (horb_prop O).1
      have hK_sub_S : K O n ⊆ scalarPolySolSet f := by
        rintro _ ⟨x, -, rfl⟩; exact hO_sub O x.2
      have hK_closed_M : IsClosed (K O n) := (hK_compact O n).isClosed
      have hK_closed_O : IsClosed (compactCovering ↥O.1 n) := by
        have hpre : (Subtype.val : ↥O.1 → Matrix (Fin 2) (Fin 2) ℝ) ⁻¹' K O n =
            compactCovering ↥O.1 n :=
          Set.preimage_image_eq _ Subtype.val_injective
        exact hpre ▸ hK_closed_M.preimage continuous_subtype_val
      have he1 : ↥(F (O, n)) ≃ₜ ↥(K O n) := Set.subtypePreimageHomeomorph hK_sub_S
      have he2 : ↥(compactCovering ↥O.1 n) ≃ₜ ↥(K O n) := Set.subtypeImageHomeomorph _
      have hdim_F : coveringDim ↥(F (O, n)) ≤ 2 := by
        rw [he1.coveringDim_congr, ← he2.coveringDim_congr]
        exact hK_closed_O.coveringDim_le.trans (horb_prop O).2
      exact coveringDim_le_iff.mp hdim_F
    exact coveringDim_le_iff.mpr (hasCoveringDimLE_of_countable_isClosed_cover hFc hFcov hFdim)
  have hlow : 2 ≤ coveringDim ↥(scalarPolySolSet f) := by
    obtain ⟨B, hB_sub, hB_dim⟩ := exists_two_dim_orbit_subset_scalarPolySolSet hf
    rw [← hB_dim]
    exact (Topology.IsEmbedding.inclusion hB_sub).coveringDim_le
  exact le_antisymm hup hlow

/-- For any degree `n ≥ 2` and scalar coefficients `a : Fin n → ℝ`, the monic matrix polynomial
equation $X^n + \sum_{i < n} a_i X^i = O$ has solution set of Lebesgue covering dimension `2`.
-/
theorem coveringDim_matrixPolySolSet_smul_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    coveringDim ↥(matrixPolySolSet n (fun i ↦ a i • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 2 := by
  let f : Polynomial ℝ :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
  have hsum_deg : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree < n := by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by omega : 0 < n)).mpr fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
  have hdeg : f.natDegree = n := by
    have hlt : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree <
        (Polynomial.X ^ n : Polynomial ℝ).natDegree := by
      simpa using hsum_deg
    simpa [f] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
  rw [matrixPolySolSet_smul_one]
  have hdeg2 : 2 ≤ f.natDegree := by omega
  exact coveringDim_scalarPolySolSet hdeg2

end MainDimensionTheorem

end Papers.arxiv_2506_07689
