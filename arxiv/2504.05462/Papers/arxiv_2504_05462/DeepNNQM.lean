module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.MarkovReflection
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Schur Product, Joint Reflection Positivity, and Linear Combinations of RP Processes

Formalization of Section 4.1 (`\label{sec:deep}`, lines 790–813 & 868–886) of Christian Ferko and
James Halverson, *"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): Schur product lemma
(`posSemidef_schurProd`, `schurProd_sum_re_nonneg_im_zero`), counterexample to unguarded linear
combinations (`rademacher_sub_shifted_not_isReflectionPositive`), and joint reflection positivity
(`IsJointReflectionPositive`) with closure under products, `iIndepFun` / `Measure.pi`, and
linear combinations (`IsJointReflectionPositive.linearCombination`,
`IsReflectionPositive.linearCombination_of_indepFun`, `IsReflectionPositive.linearCombination_prod`,
`IsEuclideanInvariant.linearCombination_of_iIndepFun`, `IsMQM.linearCombination`).

## Source correspondence & errata
- `main.tex` (`arXiv:2504.05462v1`), Section 4.1:
  Proposition `\label{lincomb}` (lines 804–806) omits an independence (or joint RP) hypothesis on
  `x_t` and `y_t`; `rademacher_sub_shifted_not_isReflectionPositive` exhibits two stationary,
  time-symmetric, mixing Markov RP processes whose sum fails reflection positivity.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix

namespace Papers.arxiv_2504_05462

section Helpers

private lemma integrable_of_bdd_c {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : Ω → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
  Integrable.mono' (integrable_const (max C 0)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (hC ω).trans (le_max_left C 0))

private lemma integrable_mul_of_bdd_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C)
    (hg : Measurable g) {D : ℝ} (hD : ∀ ω, ‖g ω‖ ≤ D) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  integrable_of_bdd_c (hf.mul hg) (C := max C 0 * max D 0) fun ω ↦ by
    rw [norm_mul]
    exact mul_le_mul ((hC ω).trans (le_max_left C 0)) ((hD ω).trans (le_max_left D 0))
      (norm_nonneg _) (le_max_right C 0)

private lemma norm_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hf2 := hf.integrable_sq; have hg2 := hg.integrable_sq
  have hfg := (hf.integrable_mul hg).abs
  set A := ∫ ω, (f ω) ^ 2 ∂P; set B := ∫ ω, (g ω) ^ 2 ∂P; set C := ∫ ω, |f ω * g ω| ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hf2t : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2) P := hf2.const_mul (t ^ 2)
    have hfgt : Integrable (fun ω ↦ 2 * t * |f ω * g ω|) P := hfg.const_mul (2 * t)
    have h1 : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) P := hf2t.sub hfgt
    have hpt (ω : Ω) : (0 : ℝ) ≤ (t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) + (g ω) ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (t * |f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    have hle : (0 : ℝ) ≤ ∫ ω, ((t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) + (g ω) ^ 2) ∂P :=
      integral_nonneg hpt
    rw [integral_add h1 hg2, integral_sub hf2t hfgt, integral_const_mul, integral_const_mul] at hle
    exact hle
  refine abs_integral_le_integral_abs.trans ?_
  change C ≤ Real.sqrt A * Real.sqrt B
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hC_eq : C = 0 := by
      by_contra hne
      have hC_pos := lt_of_le_of_ne hC0 (Ne.symm hne)
      have h1 := hquad ((B + 1) / (2 * C))
      rw [← hA_eq, mul_zero, zero_sub,
        show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp [hC_pos.ne']] at h1
      linarith
    rw [hC_eq, ← hA_eq, Real.sqrt_zero, zero_mul]
  · have h1 := hquad (C / A)
    rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by field_simp [hA_pos.ne']; ring]
      at h1
    rw [← Real.sqrt_sq hC0, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt (by rw [mul_comm]; exact (div_le_iff₀ hA_pos).mp (sub_nonneg.mp h1))

private lemma norm_integral_complex_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖∫ ω, f ω * g ω ∂P‖ ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have hf_norm : MemLp (fun ω ↦ ‖f ω‖) 2 P := hf.norm
  have hg_norm : MemLp (fun ω ↦ ‖g ω‖) 2 P := hg.norm
  calc ‖∫ ω, f ω * g ω ∂P‖
      ≤ ∫ ω, ‖f ω * g ω‖ ∂P := norm_integral_le_integral_norm _
    _ = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P := by simp_rw [norm_mul]
    _ ≤ |∫ ω, ‖f ω‖ * ‖g ω‖ ∂P| := le_abs_self _
    _ ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) :=
        norm_integral_mul_le_sqrt_mul_sqrt hf_norm hg_norm

private lemma quad_basis_pair {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (k l : Fin m) (a b : ℂ) :
    let v : Fin m → ℂ := fun i ↦ (if i = k then a else 0) + (if i = l then b else 0)
    star v ⬝ᵥ (A *ᵥ v) =
      star a * A k k * a + star a * A k l * b + star b * A l k * a + star b * A l l * b := by
  intro v
  have hstar (i : Fin m) :
      star (v i) = (if i = k then star a else 0) + (if i = l then star b else 0) :=
    by dsimp [v]; split_ifs <;> simp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hstar, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [v]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; ring

private lemma posSemidef_of_forall_ofReal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ x : Fin m → ℂ, ∃ r : ℝ, 0 ≤ r ∧ star x ⬝ᵥ (A *ᵥ x) = (r : ℂ)) :
    A.PosSemidef := by
  have him : ∀ x : Fin m → ℂ, (star x ⬝ᵥ (A *ᵥ x)).im = 0 := fun x ↦ by
    obtain ⟨r, _, hr⟩ := h x; rw [hr, Complex.ofReal_im]
  have hherm : A.IsHermitian := by
    ext k l
    have hdiag (j : Fin m) : (A j j).im = 0 := by
      have h1 := him (fun i ↦ (if i = j then (1 : ℂ) else 0) + (if i = j then 0 else 0))
      rw [quad_basis_pair A j j 1 0] at h1; simpa using h1
    have hsum := him (fun i ↦ (if i = k then (1 : ℂ) else 0) + (if i = l then 1 else 0))
    rw [quad_basis_pair A k l 1 1] at hsum
    simp only [star_one, one_mul, mul_one, Complex.add_im, hdiag k, hdiag l] at hsum
    have hI := him (fun i ↦ (if i = k then (1 : ℂ) else 0) + (if i = l then Complex.I else 0))
    rw [quad_basis_pair A k l 1 Complex.I] at hI
    simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I] at hI
    have hII : (-Complex.I) * A l l * Complex.I = A l l := by
      calc (-Complex.I) * A l l * Complex.I = -(Complex.I * Complex.I) * A l l := by ring
        _ = A l l := by rw [Complex.I_mul_I]; ring
    rw [hII] at hI
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, hdiag k, hdiag l] at hI
    rw [Matrix.conjTranspose_apply, Complex.star_def]
    exact Complex.ext (by simp [show (A l k).re = (A k l).re by linarith])
      (by simp [show (A l k).im = -(A k l).im by linarith])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  obtain ⟨r, hr, hrx⟩ := h x; rw [hrx]; exact RCLike.nonneg_iff.mpr ⟨hr, rfl⟩

private lemma hasCompactSupport_bound_norm {E : Type*} [TopologicalSpace E] [Nonempty E]
    {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hg_cont.norm.exists_forall_ge_of_hasCompactSupport hg_supp.norm
  exact ⟨max ‖g x₀‖ 0, le_max_right _ _, fun x ↦ (hx₀ x).trans (le_max_left _ _)⟩

private lemma integral_rademacherProcess_eq_zero (u : ℝ) :
    (∫ ω, rademacherProcess u ω ∂rademacherPathMeasure) = 0 := by
  have hmap : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω u) = rademacherBoolMeasure := by
    rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ u
  let bfun : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hbf : Measurable bfun := measurable_of_countable bfun
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  change (∫ ω, bfun (ω u) ∂rademacherPathMeasure) = 0
  rw [← integral_map (measurable_pi_apply u).aemeasurable hbf.aestronglyMeasurable, hmap,
    rademacherBoolMeasure_def, integral_add_measure
      (integrable_of_bdd_c (P := (1 / 2 : ℝ≥0∞) • Measure.dirac true) hbf (C := 1) fun b ↦ by
        rw [Real.norm_eq_abs]; cases b <;> simp [bfun])
      (integrable_of_bdd_c (P := (1 / 2 : ℝ≥0∞) • Measure.dirac false) hbf (C := 1) fun b ↦ by
        rw [Real.norm_eq_abs]; cases b <;> simp [bfun]),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp [bfun]

end Helpers

/-! ### 1. Schur's Product Lemma for Hermitian PSD Complex Matrices -/

section SchurProduct

/-- **Schur's product lemma**: the entrywise (Hadamard) product of two positive-semidefinite
Hermitian complex matrices $A, B \in M_m(\mathbb{C})$ is positive semidefinite, proved via the
spectral theorem `Matrix.IsHermitian.spectral_theorem`. -/
theorem posSemidef_schurProd {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun k l ↦ A k l * B k l).PosSemidef := by
  let U : Matrix (Fin m) (Fin m) ℂ := hA.isHermitian.eigenvectorUnitary
  let ev : Fin m → ℝ := hA.isHermitian.eigenvalues
  have hev : ∀ r : Fin m, 0 ≤ ev r := hA.eigenvalues_nonneg
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hA_entry (k l : Fin m) : A k l = ∑ r : Fin m, (ev r : ℂ) * (U k r * star (U l r)) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by
      change U k r * ((ev r : ℝ) : ℂ) * star (U l r) = ((ev r : ℝ) : ℂ) * (U k r * star (U l r))
      ring
  let D (r : Fin m) : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ U k r
  have hsum_eq :
      (Matrix.of fun k l ↦ A k l * B k l) = ∑ r : Fin m, (ev r : ℝ) • (D r * B * (D r)ᴴ) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.mul_apply, D, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
    rw [hA_entry k l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single l (fun x _ hx ↦ by simp [hx.symm])
      (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp only [↓reduceIte, mul_comm, mul_assoc, mul_left_comm]
  rw [hsum_eq]
  exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
    (hB.mul_mul_conjTranspose_same (D r)).smul (hev r)

/-- For any two positive-semidefinite complex matrices $A, B \in M_m(\mathbb{C})$, the sum of
entrywise products $\sum_{k, l} A_{kl} B_{kl}$ is a nonnegative real number. -/
theorem schurProd_sum_re_nonneg_im_zero {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (∑ k : Fin m, ∑ l : Fin m, A k l * B k l).re ∧
      (∑ k : Fin m, ∑ l : Fin m, A k l * B k l).im = 0 := by
  have hnonneg := (posSemidef_schurProd hA hB).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℂ))
  have hsum : star (fun _ : Fin m ↦ (1 : ℂ)) ⬝ᵥ
      ((Matrix.of fun k l ↦ A k l * B k l) *ᵥ (fun _ ↦ 1)) =
      ∑ k : Fin m, ∑ l : Fin m, A k l * B k l := by simp [dotProduct, Matrix.mulVec]
  rw [hsum] at hnonneg
  exact ⟨(Complex.nonneg_iff.mp hnonneg).1, (Complex.nonneg_iff.mp hnonneg).2.symm⟩

end SchurProduct

/-! ### 2. Counterexample to Unguarded Linear Combinations (Proposition `\label{lincomb}`) -/

section LinearCombCounterexample

private lemma map_rademacherBoolMeasure_not :
    rademacherBoolMeasure.map Bool.not = rademacherBoolMeasure := by
  ext s _
  rw [Measure.map_apply (measurable_of_countable Bool.not) MeasurableSet.of_discrete,
    rademacherBoolMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, add_comm]

/-- Time-shifting by $1$ and negating `rademacherProcess` preserves all finite-dimensional joint
distributions (`HasSameFiniteDimLaws`). -/
theorem hasSameFiniteDimLaws_rademacherProcess_neg_shift :
    HasSameFiniteDimLaws rademacherProcess rademacherPathMeasure
      (fun t ω ↦ -rademacherProcess (t + 1) ω) rademacherPathMeasure := by
  let e : ℝ ≃ ℝ := (Equiv.addRight (1 : ℝ)).symm
  let eMeas := MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e
  let φ_not : (ℝ → Bool) → (ℝ → Bool) := fun ω t ↦ !(ω t)
  have hφ_not : Measurable φ_not := Measurable.of_eval fun t ↦
    (measurable_of_countable Bool.not).comp (measurable_pi_apply t)
  have hinv_shift : rademacherPathMeasure.map eMeas = rademacherPathMeasure := by
    rw [rademacherPathMeasure_def]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℝ ↦ rademacherBoolMeasure) e
  have hinv_not : rademacherPathMeasure.map φ_not = rademacherPathMeasure := by
    rw [rademacherPathMeasure_def, Measure.infinitePi_map_pi (fun _ : ℝ ↦ rademacherBoolMeasure)
      (f := fun _ : ℝ ↦ Bool.not) (fun _ ↦ measurable_of_countable _)]
    simp_rw [map_rademacherBoolMeasure_not]
  intro n t
  let Φ : (ℝ → Bool) → (Fin n → ℝ) := fun ω i ↦ rademacherProcess (t i) ω
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ measurable_rademacherProcess (t i)
  have hcomp : Φ ∘ φ_not ∘ eMeas = fun ω (i : Fin n) ↦ -rademacherProcess (t i + 1) ω := by
    ext ω i
    simp only [Function.comp_apply, Φ, φ_not, eMeas, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, e, Equiv.addRight, rademacherProcess_apply]
    by_cases h : ω (t i + 1) = true <;> simp [h]
  calc rademacherPathMeasure.map Φ
      = ((rademacherPathMeasure.map eMeas).map φ_not).map Φ := by rw [hinv_shift, hinv_not]
    _ = rademacherPathMeasure.map (Φ ∘ φ_not ∘ eMeas) := by
        rw [Measure.map_map hΦ hφ_not, Measure.map_map (hΦ.comp hφ_not) eMeas.measurable]; rfl
    _ = rademacherPathMeasure.map (fun ω (i : Fin n) ↦ -rademacherProcess (t i + 1) ω) := by
        rw [hcomp]

/-- `rademacherProcess` satisfies cylindrical mixing (`IsMixing`), because disjoint finite time
windows are independent under `rademacherPathMeasure`. -/
theorem isMixing_rademacherProcess : IsMixing rademacherProcess rademacherPathMeasure := by
  classical
  intro p q t s f g hf ⟨C, hC⟩ hg ⟨D, hD⟩
  by_cases hp : p = 0
  · subst hp
    have hconst : ∀ ω, f (fun i : Fin 0 ↦ rademacherProcess (t i) ω) = f Fin.elim0 := fun ω ↦ by
      congr 1; ext i; exact Fin.elim0 i
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun τ _ ↦ ?_
    simp_rw [hconst, integral_const, probReal_univ, one_smul, integral_const_mul, sub_self]
  by_cases hq : q = 0
  · subst hq
    have hconst : ∀ τ ω, g (fun j : Fin 0 ↦ rademacherProcess (s j + τ) ω) = g Fin.elim0 :=
      fun τ ω ↦ by congr 1; ext j; exact Fin.elim0 j
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun τ _ ↦ ?_
    simp_rw [hconst, integral_const, probReal_univ, one_smul, integral_mul_const, sub_self]
  have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero hq⟩⟩
  let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty t
  let M₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty s
  have hindep : iIndepFun (fun (u : ℝ) (ω : ℝ → Bool) ↦ ω u) rademacherPathMeasure := by
    rw [rademacherPathMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
      (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  refine tendsto_atTop_of_eventually_const (i₀ := M₁ - M₂ + 1) fun τ hτ ↦ ?_
  let S : Finset ℝ := Finset.univ.image t
  let T : Finset ℝ := Finset.univ.image (fun j ↦ s j + τ)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro x hxS hxT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxT
    have h1 : t i ≤ M₁ := Finset.le_sup' t (Finset.mem_univ i)
    have h2 : M₂ ≤ s j := Finset.inf'_le s (Finset.mem_univ j)
    linarith
  have hfin := hindep.indepFun_finset S T hdisj (fun u ↦ measurable_pi_apply u)
  let bval : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hbval : Measurable bval := measurable_of_countable bval
  have hfg_indep : IndepFun (fun ω ↦ f (fun i ↦ rademacherProcess (t i) ω))
      (fun ω ↦ g (fun j ↦ rademacherProcess (s j + τ) ω)) rademacherPathMeasure :=
    hfin.comp
      (hf.comp (Measurable.of_eval fun i ↦ hbval.comp
        (measurable_pi_apply (⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ : ↥S))))
      (hg.comp (Measurable.of_eval fun j ↦ hbval.comp
        (measurable_pi_apply
          (⟨s j + τ, Finset.mem_image_of_mem (fun j ↦ s j + τ) (Finset.mem_univ j)⟩ : ↥T))))
  have hint_f : Integrable (fun ω ↦ f (fun i ↦ rademacherProcess (t i) ω)) rademacherPathMeasure :=
    integrable_of_bdd_c (hf.comp (Measurable.of_eval fun i ↦ measurable_rademacherProcess (t i)))
      (C := C) fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _
  have hint_g :
      Integrable (fun ω ↦ g (fun j ↦ rademacherProcess (s j + τ) ω)) rademacherPathMeasure :=
    integrable_of_bdd_c
      (hg.comp (Measurable.of_eval fun j ↦ measurable_rademacherProcess (s j + τ)))
      (C := D) fun ω ↦ by rw [Real.norm_eq_abs]; exact hD _
  rw [hfg_indep.integral_fun_mul_eq_mul_integral hint_f.aestronglyMeasurable
    hint_g.aestronglyMeasurable, sub_self]

private lemma iIndepFun_rademacherPathMeasure :
    iIndepFun (fun (u : ℝ) (ω : ℝ → Bool) ↦ ω u) rademacherPathMeasure := by
  rw [rademacherPathMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
    (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)

private lemma indepFun_rademacherProcess {u v : ℝ} (huv : u ≠ v) :
    IndepFun (rademacherProcess u) (rademacherProcess v) rademacherPathMeasure :=
  (iIndepFun_rademacherPathMeasure.indepFun huv).comp
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1))
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1))

private lemma rademacherProcess_abs_le_one (u : ℝ) (ω : ℝ → Bool) :
    |rademacherProcess u ω| ≤ 1 := by
  rcases rademacherProcess_eq_one_or_neg_one u ω with h | h <;> rw [h] <;> norm_num

/-- Counterexample to the unguarded Proposition `\label{lincomb}`: taking
$X_t = R_t$ and $Y_t = -R_{t+1}$ from `rademacherProcess`, both $X$ and $Y$ are stationary,
time-symmetric, Euclidean-invariant, mixing, tempered, Markov, and reflection positive, yet their
linear combination $Z_t = X_t + Y_t$ fails `IsReflectionPositive`. -/
theorem rademacher_sub_shifted_not_isReflectionPositive :
    let X : ℝ → (ℝ → Bool) → ℝ := rademacherProcess
    let Y : ℝ → (ℝ → Bool) → ℝ := fun t ω ↦ -rademacherProcess (t + 1) ω
    HasSameFiniteDimLaws X rademacherPathMeasure Y rademacherPathMeasure ∧
      (IsTemperedSchwinger X rademacherPathMeasure ∧
        IsEuclideanInvariant X rademacherPathMeasure ∧
        IsMixing X rademacherPathMeasure ∧
        IsMarkovProcess X rademacherPathMeasure ∧
        IsReflectionPositive X rademacherPathMeasure) ∧
      (IsTemperedSchwinger Y rademacherPathMeasure ∧
        IsEuclideanInvariant Y rademacherPathMeasure ∧
        IsMixing Y rademacherPathMeasure ∧
        IsMarkovProcess Y rademacherPathMeasure ∧
        IsReflectionPositive Y rademacherPathMeasure) ∧
      ¬ IsReflectionPositive (fun t ω ↦ 1 * X t ω + 1 * Y t ω) rademacherPathMeasure := by
  intro X Y
  have hsame := hasSameFiniteDimLaws_rademacherProcess_neg_shift
  have hX_meas : ∀ t : ℝ, Measurable (X t) := measurable_rademacherProcess
  have hY_meas : ∀ t : ℝ, Measurable (Y t) := fun t ↦ (measurable_rademacherProcess (t + 1)).neg
  have hX_bdd : ∀ t ω, |X t ω| ≤ 1 := rademacherProcess_abs_le_one
  have hY_bdd : ∀ t ω, |Y t ω| ≤ 1 := fun t ω ↦ by dsimp [Y]; rw [abs_neg]; exact hX_bdd (t + 1) ω
  have hX_euc : IsEuclideanInvariant X rademacherPathMeasure :=
    isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
      ⟨isStationary_rademacherProcess, isTimeSymmetric_rademacherProcess⟩
  refine ⟨hsame, ⟨IsTemperedSchwinger.of_bdd hX_meas hX_bdd, hX_euc,
      isMixing_rademacherProcess, isMarkovProcess_rademacherProcess,
      isReflectionPositive_rademacherProcess⟩,
    ⟨IsTemperedSchwinger.of_bdd hY_meas hY_bdd,
      (hsame.isEuclideanInvariant_congr).mp hX_euc,
      (hsame.isMixing_congr hX_meas hY_meas).mp isMixing_rademacherProcess,
      (hsame.isMarkovProcess_congr hX_meas hY_meas).mp isMarkovProcess_rademacherProcess,
      (hsame.isReflectionPositive_congr hX_meas hY_meas).mp isReflectionPositive_rademacherProcess⟩,
    ?_⟩
  intro hRP
  let Z : ℝ → (ℝ → Bool) → ℝ := fun t ω ↦ 1 * X t ω + 1 * Y t ω
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ max (-2) (min 2 (x 0))
  have hf_meas : Measurable f :=
    measurable_const.max (measurable_const.min (measurable_pi_apply 0))
  have hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨2, fun x ↦ by
    dsimp [f]; rw [abs_le]; constructor <;> [exact le_max_left _ _; exact max_le (by norm_num)
      (min_le_left _ _)]⟩
  have hnonneg := hRP.real_nonneg (t := fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    hf_meas hf_bdd
  have hf_eq (s : ℝ) (ω : ℝ → Bool) : f (fun _ : Fin 1 ↦ Z s ω) = Z s ω := by
    have hZ : |Z s ω| ≤ 2 := by
      calc |1 * X s ω + 1 * Y s ω| ≤ |X s ω| + |Y s ω| := by simpa using abs_add_le (X s ω) (Y s ω)
        _ ≤ 1 + 1 := add_le_add (hX_bdd s ω) (hY_bdd s ω)
        _ = 2 := by norm_num
    have h := abs_le.mp hZ; dsimp [f]; rw [min_eq_right h.2, max_eq_right h.1]
  have hpt : (fun ω ↦ f (fun _ : Fin 1 ↦ Z (1 / 2) ω) * f (fun _ : Fin 1 ↦ Z (-(1 / 2)) ω)) =
      fun ω ↦ X (1 / 2) ω * X (-1 / 2) ω - 1 - X (3 / 2) ω * X (-1 / 2) ω +
        X (3 / 2) ω * X (1 / 2) ω := by
    ext ω; rw [hf_eq (1 / 2) ω, hf_eq (-(1 / 2)) ω]
    have hsq : X (1 / 2) ω * X (1 / 2) ω = 1 := by
      dsimp [X]
      rcases rademacherProcess_eq_one_or_neg_one (1 / 2) ω with h | h <;> rw [h] <;> norm_num
    dsimp [Z, Y]; rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    linarith [show (1 * X (1 / 2) ω + 1 * -X (3 / 2) ω) * (1 * X (-1 / 2) ω + 1 * -X (1 / 2) ω) =
      X (1 / 2) ω * X (-1 / 2) ω - X (1 / 2) ω * X (1 / 2) ω - X (3 / 2) ω * X (-1 / 2) ω +
        X (3 / 2) ω * X (1 / 2) ω by ring]
  have hprod_zero {u v : ℝ} (huv : u ≠ v) :
      (∫ ω, X u ω * X v ω ∂rademacherPathMeasure) = 0 := by
    have hu_int : Integrable (X u) rademacherPathMeasure :=
      integrable_of_bdd_c (hX_meas u) (C := 1) fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd u ω
    have hv_int : Integrable (X v) rademacherPathMeasure :=
      integrable_of_bdd_c (hX_meas v) (C := 1) fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd v ω
    rw [(indepFun_rademacherProcess huv).integral_fun_mul_eq_mul_integral
      hu_int.aestronglyMeasurable hv_int.aestronglyMeasurable,
      integral_rademacherProcess_eq_zero u, zero_mul]
  have hint_prod (u v : ℝ) : Integrable (fun ω ↦ X u ω * X v ω) rademacherPathMeasure :=
    integrable_of_bdd_c ((hX_meas u).mul (hX_meas v)) (C := 1) fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (hX_bdd u ω) (hX_bdd v ω) (abs_nonneg _) zero_le_one
  have heq : (∫ ω, f (fun _ : Fin 1 ↦ Z (1 / 2) ω) *
      f (fun _ : Fin 1 ↦ Z (-(1 / 2)) ω) ∂rademacherPathMeasure) = -1 := by
    have hp1 := hprod_zero (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2)
    have hp2 := hprod_zero (by norm_num : (3 / 2 : ℝ) ≠ -1 / 2)
    have hp3 := hprod_zero (by norm_num : (3 / 2 : ℝ) ≠ 1 / 2)
    let f1 : (ℝ → Bool) → ℝ := fun ω ↦ X (1 / 2) ω * X (-1 / 2) ω
    let f2 : (ℝ → Bool) → ℝ := fun _ ↦ 1
    let f3 : (ℝ → Bool) → ℝ := fun ω ↦ X (3 / 2) ω * X (-1 / 2) ω
    let f4 : (ℝ → Bool) → ℝ := fun ω ↦ X (3 / 2) ω * X (1 / 2) ω
    have hf1 : Integrable f1 rademacherPathMeasure := hint_prod (1 / 2) (-1 / 2)
    have hf2 : Integrable f2 rademacherPathMeasure := integrable_const 1
    have hf3 : Integrable f3 rademacherPathMeasure := hint_prod (3 / 2) (-1 / 2)
    have hf4 : Integrable f4 rademacherPathMeasure := hint_prod (3 / 2) (1 / 2)
    have h1 : (∫ ω, (f1 ω - f2 ω - f3 ω + f4 ω) ∂rademacherPathMeasure) =
        (∫ ω, (f1 ω - f2 ω - f3 ω) ∂rademacherPathMeasure) +
          (∫ ω, f4 ω ∂rademacherPathMeasure) := integral_add ((hf1.sub hf2).sub hf3) hf4
    have h2 : (∫ ω, (f1 ω - f2 ω - f3 ω) ∂rademacherPathMeasure) =
        (∫ ω, (f1 ω - f2 ω) ∂rademacherPathMeasure) -
          (∫ ω, f3 ω ∂rademacherPathMeasure) := integral_sub (hf1.sub hf2) hf3
    have h3 : (∫ ω, (f1 ω - f2 ω) ∂rademacherPathMeasure) =
        (∫ ω, f1 ω ∂rademacherPathMeasure) -
          (∫ ω, f2 ω ∂rademacherPathMeasure) := integral_sub hf1 hf2
    rw [hpt]; change (∫ ω, (f1 ω - f2 ω - f3 ω + f4 ω) ∂rademacherPathMeasure) = -1
    rw [h1, h2, h3, integral_const, probReal_univ, one_smul, hp1, hp2, hp3]; norm_num
  rw [heq] at hnonneg; linarith

end LinearCombCounterexample

/-! ### 3. Joint Reflection Positivity and Repaired Linear Combinations -/

section JointReflectionPositivity

/-- Two $d$-tuples of processes `Y` on `(Ω, P)` and `Y'` on `(Ω', P')` have the same joint
finite-dimensional laws if all joint marginal pushforwards on `Fin n → Fin d → ℝ` agree. -/
def HasSameJointFiniteDimLaws {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Y : Fin d → ℝ → Ω → ℝ) (P : Measure Ω) (Y' : Fin d → ℝ → Ω' → ℝ) (P' : Measure Ω') : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ),
    P.map (fun ω (i : Fin n) (j : Fin d) ↦ Y j (t i) ω) =
      P'.map (fun ω' (i : Fin n) (j : Fin d) ↦ Y' j (t i) ω')

/-- Definitional unfolding of `HasSameJointFiniteDimLaws`. -/
theorem hasSameJointFiniteDimLaws_def {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (Y : Fin d → ℝ → Ω → ℝ) (P : Measure Ω) (Y' : Fin d → ℝ → Ω' → ℝ)
    (P' : Measure Ω') :
    HasSameJointFiniteDimLaws Y P Y' P' =
      (∀ (n : ℕ) (t : Fin n → ℝ),
        P.map (fun ω (i : Fin n) (j : Fin d) ↦ Y j (t i) ω) =
          P'.map (fun ω' (i : Fin n) (j : Fin d) ↦ Y' j (t i) ω')) := rfl

/-- Characterization of `HasSameJointFiniteDimLaws`. -/
@[simp, grind =] theorem hasSameJointFiniteDimLaws_iff {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} {Y' : Fin d → ℝ → Ω' → ℝ}
    {P' : Measure Ω'} :
    HasSameJointFiniteDimLaws Y P Y' P' ↔
      ∀ (n : ℕ) (t : Fin n → ℝ),
        P.map (fun ω (i : Fin n) (j : Fin d) ↦ Y j (t i) ω) =
          P'.map (fun ω' (i : Fin n) (j : Fin d) ↦ Y' j (t i) ω') := Iff.rfl

theorem HasSameJointFiniteDimLaws.symm {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} {Y' : Fin d → ℝ → Ω' → ℝ}
    {P' : Measure Ω'} (h : HasSameJointFiniteDimLaws Y P Y' P') :
    HasSameJointFiniteDimLaws Y' P' Y P := fun n t ↦ (h n t).symm

theorem HasSameJointFiniteDimLaws.linearCombination {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} {Y' : Fin d → ℝ → Ω' → ℝ}
    {P' : Measure Ω'} (h : HasSameJointFiniteDimLaws Y P Y' P')
    (hY : ∀ j t, Measurable (Y j t)) (hY' : ∀ j t, Measurable (Y' j t)) (c : Fin d → ℝ) :
    HasSameFiniteDimLaws (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P
      (fun t ω' ↦ ∑ j : Fin d, c j * Y' j t ω') P' := by
  intro n t
  let L : (Fin n → Fin d → ℝ) → (Fin n → ℝ) := fun x i ↦ ∑ j : Fin d, c j * x i j
  have hL : Measurable L := Measurable.of_eval fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmY : Measurable (fun ω (i : Fin n) (j : Fin d) ↦ Y j (t i) ω) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY j (t i)
  have hmY' : Measurable (fun ω' (i : Fin n) (j : Fin d) ↦ Y' j (t i) ω') :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY' j (t i)
  calc P.map (fun ω (i : Fin n) ↦ ∑ j : Fin d, c j * Y j (t i) ω)
      = (P.map (fun ω (i : Fin n) (j : Fin d) ↦ Y j (t i) ω)).map L :=
        (Measure.map_map hL hmY).symm
    _ = (P'.map (fun ω' (i : Fin n) (j : Fin d) ↦ Y' j (t i) ω')).map L := by rw [h n t]
    _ = P'.map (fun ω' (i : Fin n) ↦ ∑ j : Fin d, c j * Y' j (t i) ω') :=
        Measure.map_map hL hmY'

/-- Joint stationarity of a $d$-tuple of processes `Y : Fin d → ℝ → Ω → ℝ` under `P`. -/
def IsJointStationary {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Fin d → ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∀ τ : ℝ, HasSameJointFiniteDimLaws Y P (fun j t ω ↦ Y j (t + τ) ω) P

/-- Definitional unfolding of `IsJointStationary`. -/
theorem isJointStationary_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Fin d → ℝ → Ω → ℝ)
    (P : Measure Ω) :
    IsJointStationary Y P =
      (∀ τ : ℝ, HasSameJointFiniteDimLaws Y P (fun j t ω ↦ Y j (t + τ) ω) P) := rfl

/-- Characterization of `IsJointStationary`. -/
@[simp, grind =] theorem isJointStationary_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} :
    IsJointStationary Y P ↔
      ∀ τ : ℝ, HasSameJointFiniteDimLaws Y P (fun j t ω ↦ Y j (t + τ) ω) P := Iff.rfl

/-- Joint time-reflection symmetry of a $d$-tuple of processes `Y : Fin d → ℝ → Ω → ℝ` under `P`. -/
def IsJointTimeSymmetric {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Fin d → ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  HasSameJointFiniteDimLaws Y P (fun j t ω ↦ Y j (-t) ω) P

/-- Definitional unfolding of `IsJointTimeSymmetric`. -/
theorem isJointTimeSymmetric_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Fin d → ℝ → Ω → ℝ)
    (P : Measure Ω) :
    IsJointTimeSymmetric Y P = HasSameJointFiniteDimLaws Y P (fun j t ω ↦ Y j (-t) ω) P := rfl

/-- Characterization of `IsJointTimeSymmetric`. -/
@[simp, grind =] theorem isJointTimeSymmetric_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} :
    IsJointTimeSymmetric Y P ↔ HasSameJointFiniteDimLaws Y P (fun j t ω ↦ Y j (-t) ω) P :=
  Iff.rfl

/-- Joint Euclidean invariance (`(E1)`) of a $d$-tuple of processes: simultaneous invariance under
all time translations and time reversal. -/
def IsJointEuclideanInvariant {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Fin d → ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  IsJointStationary Y P ∧ IsJointTimeSymmetric Y P

/-- Definitional unfolding of `IsJointEuclideanInvariant`. -/
theorem isJointEuclideanInvariant_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin d → ℝ → Ω → ℝ) (P : Measure Ω) :
    IsJointEuclideanInvariant Y P = (IsJointStationary Y P ∧ IsJointTimeSymmetric Y P) := rfl

/-- Characterization of `IsJointEuclideanInvariant`. -/
@[simp, grind =] theorem isJointEuclideanInvariant_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} :
    IsJointEuclideanInvariant Y P ↔ IsJointStationary Y P ∧ IsJointTimeSymmetric Y P := Iff.rfl

/-- A linear combination of jointly stationary processes is stationary. -/
theorem IsJointStationary.linearCombination {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hS : IsJointStationary Y P)
    (hY : ∀ j t, Measurable (Y j t)) (c : Fin d → ℝ) :
    IsStationary (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P := fun τ ↦
  (hS τ).linearCombination hY (fun j t ↦ hY j (t + τ)) c

/-- A linear combination of jointly time-symmetric processes is time-symmetric. -/
theorem IsJointTimeSymmetric.linearCombination {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hT : IsJointTimeSymmetric Y P)
    (hY : ∀ j t, Measurable (Y j t)) (c : Fin d → ℝ) :
    IsTimeSymmetric (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P :=
  HasSameJointFiniteDimLaws.linearCombination hT hY (fun j t ↦ hY j (-t)) c

/-- A linear combination of jointly Euclidean-invariant processes is Euclidean-invariant. -/
theorem IsJointEuclideanInvariant.linearCombination {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hE : IsJointEuclideanInvariant Y P)
    (hY : ∀ j t, Measurable (Y j t)) (c : Fin d → ℝ) :
    IsEuclideanInvariant (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P :=
  isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
    ⟨hE.1.linearCombination hY c, hE.2.linearCombination hY c⟩

/-- Joint finite-dimensional distribution preservation for mutually independent families of
processes. -/
theorem hasSameJointFiniteDimLaws_of_iIndepFun {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} {Y' : Fin d → ℝ → Ω' → ℝ}
    {P' : Measure Ω'} (hY : ∀ j t, Measurable (Y j t)) (hY' : ∀ j t, Measurable (Y' j t))
    (hInd : iIndepFun (fun j ω t ↦ Y j t ω) P) (hInd' : iIndepFun (fun j ω' t ↦ Y' j t ω') P')
    (hlaw : ∀ j, HasSameFiniteDimLaws (Y j) P (Y' j) P') :
    HasSameJointFiniteDimLaws Y P Y' P' := by
  intro n t
  let evalT : (ℝ → ℝ) → (Fin n → ℝ) := fun η i ↦ η (t i)
  have hevalT : Measurable evalT := Measurable.of_eval fun i ↦ measurable_pi_apply (t i)
  have hm1 : iIndepFun (fun j ω i ↦ Y j (t i) ω) P := hInd.comp (fun _ ↦ evalT) (fun _ ↦ hevalT)
  have hm2 : iIndepFun (fun j ω' i ↦ Y' j (t i) ω') P' :=
    hInd'.comp (fun _ ↦ evalT) (fun _ ↦ hevalT)
  let swapIdx : (Fin d → Fin n → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) :=
    { toFun := fun f i j ↦ f j i, invFun := fun g j i ↦ g i j
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j)
      measurable_invFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i) }
  have heq1 : P.map (fun ω (i : Fin n) (j : Fin d) ↦ Y j (t i) ω) =
      (P.map (fun ω (j : Fin d) (i : Fin n) ↦ Y j (t i) ω)).map swapIdx := by
    rw [Measure.map_map swapIdx.measurable (Measurable.of_eval fun j ↦
      Measurable.of_eval fun i ↦ hY j (t i))]; rfl
  have heq2 : P'.map (fun ω' (i : Fin n) (j : Fin d) ↦ Y' j (t i) ω') =
      (P'.map (fun ω' (j : Fin d) (i : Fin n) ↦ Y' j (t i) ω')).map swapIdx := by
    rw [Measure.map_map swapIdx.measurable (Measurable.of_eval fun j ↦
      Measurable.of_eval fun i ↦ hY' j (t i))]; rfl
  rw [heq1, heq2,
    hm1.map_fun_eq_pi_map (fun j ↦ (Measurable.of_eval fun i ↦ hY j (t i)).aemeasurable),
    hm2.map_fun_eq_pi_map (fun j ↦ (Measurable.of_eval fun i ↦ hY' j (t i)).aemeasurable)]
  congr 2; exact funext fun j ↦ hlaw j n t

/-- Mutually independent stationary processes are jointly stationary. -/
theorem isJointStationary_of_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hY : ∀ j t, Measurable (Y j t))
    (hInd : iIndepFun (fun j ω t ↦ Y j t ω) P) (hS : ∀ j, IsStationary (Y j) P) :
    IsJointStationary Y P := fun τ ↦ by
  let shift (u : ℝ → ℝ) (t : ℝ) : ℝ := u (t + τ)
  exact hasSameJointFiniteDimLaws_of_iIndepFun hY (fun j t ↦ hY j (t + τ)) hInd
    (hInd.comp (fun _ ↦ shift) (fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply (t + τ)))
    (fun j ↦ hS j τ)

/-- Mutually independent time-symmetric processes are jointly time-symmetric. -/
theorem isJointTimeSymmetric_of_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hY : ∀ j t, Measurable (Y j t))
    (hInd : iIndepFun (fun j ω t ↦ Y j t ω) P) (hT : ∀ j, IsTimeSymmetric (Y j) P) :
    IsJointTimeSymmetric Y P := by
  let rev (u : ℝ → ℝ) (t : ℝ) : ℝ := u (-t)
  exact hasSameJointFiniteDimLaws_of_iIndepFun hY (fun j t ↦ hY j (-t)) hInd
    (hInd.comp (fun _ ↦ rev) (fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply (-t))) hT

/-- Mutually independent Euclidean-invariant processes are jointly Euclidean-invariant. -/
theorem isJointEuclideanInvariant_of_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hY : ∀ j t, Measurable (Y j t))
    (hInd : iIndepFun (fun j ω t ↦ Y j t ω) P) (hE : ∀ j, IsEuclideanInvariant (Y j) P) :
    IsJointEuclideanInvariant Y P :=
  ⟨isJointStationary_of_iIndepFun hY hInd (fun j ↦ (hE j).isStationary),
    isJointTimeSymmetric_of_iIndepFun hY hInd (fun j ↦ (hE j).isTimeSymmetric)⟩

/-- Joint reflection positivity of a $d$-tuple of processes $Y_0, \ldots, Y_{d-1}$ on $(\Omega, P)$:
for all $n$, positive times $t_1, \ldots, t_n > 0$, and bounded measurable
$F : (\mathrm{Fin}\,n \to \mathrm{Fin}\,d \to \mathbb{R}) \to \mathbb{C}$,
$\langle F((Y_j(t_i))_{i, j}) \, F((Y_j(-t_i))_{i, j})^* \rangle \ge 0$. -/
def IsJointReflectionPositive {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin d → ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
    ∀ (F : (Fin n → Fin d → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
      ∃ r : ℝ, 0 ≤ r ∧
        (∫ ω, F (fun i j ↦ Y j (t i) ω) *
          starRingEnd ℂ (F (fun i j ↦ Y j (-t i) ω)) ∂P) = (r : ℂ)

/-- Definitional unfolding of `IsJointReflectionPositive`. -/
theorem isJointReflectionPositive_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin d → ℝ → Ω → ℝ) (P : Measure Ω) :
    IsJointReflectionPositive Y P =
      (∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
        ∀ (F : (Fin n → Fin d → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
          ∃ r : ℝ, 0 ≤ r ∧
            (∫ ω, F (fun i j ↦ Y j (t i) ω) *
              starRingEnd ℂ (F (fun i j ↦ Y j (-t i) ω)) ∂P) = (r : ℂ)) := rfl

/-- Characterization of `IsJointReflectionPositive`. -/
@[simp, grind =] theorem isJointReflectionPositive_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} :
    IsJointReflectionPositive Y P ↔
      ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
        ∀ (F : (Fin n → Fin d → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
          ∃ r : ℝ, 0 ≤ r ∧
            (∫ ω, F (fun i j ↦ Y j (t i) ω) *
              starRingEnd ℂ (F (fun i j ↦ Y j (-t i) ω)) ∂P) = (r : ℂ) := Iff.rfl

/-- For $d = 0$, every $0$-tuple of processes is vacuously jointly reflection positive. -/
theorem isJointReflectionPositive_zero {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin 0 → ℝ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsJointReflectionPositive Y P := by
  intro n t _ F _ _
  let x₀ : Fin n → Fin 0 → ℝ := fun _ j ↦ Fin.elim0 j
  have hpt (s : Fin n → ℝ) (ω : Ω) : (fun i (j : Fin 0) ↦ Y j (s i) ω) = x₀ :=
    funext fun _ ↦ funext fun j ↦ Fin.elim0 j
  simp_rw [hpt t, hpt (fun i ↦ -t i), integral_const, probReal_univ, one_smul]
  exact ⟨‖F x₀‖ ^ 2, sq_nonneg _, by simpa [pow_two] using Complex.mul_conj' (F x₀)⟩

/-- A single process `X` is reflection positive iff the $1$-tuple `fun _ ↦ X` is jointly
reflection positive. -/
theorem isJointReflectionPositive_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsJointReflectionPositive (fun (_ : Fin 1) ↦ X) P ↔ IsReflectionPositive X P := by
  constructor
  · intro hJ n t ht F hF ⟨C, hC⟩
    exact hJ n t ht (fun x ↦ F (fun i ↦ x i 0))
      (hF.comp (Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp (measurable_pi_apply i)))
      ⟨C, fun x ↦ hC _⟩
  · intro hRP n t ht F hF ⟨C, hC⟩
    exact hRP n t ht (fun x ↦ F (fun i _ ↦ x i))
      (hF.comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply i))
      ⟨C, fun x ↦ hC _⟩

/-- Joint reflection positivity is preserved under `HasSameJointFiniteDimLaws`. -/
theorem IsJointReflectionPositive.of_hasSameJointFiniteDimLaws {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω}
    {Y' : Fin d → ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameJointFiniteDimLaws Y P Y' P')
    (hY : ∀ j t, Measurable (Y j t)) (hY' : ∀ j t, Measurable (Y' j t))
    (hRP : IsJointReflectionPositive Y P) :
    IsJointReflectionPositive Y' P' := by
  intro n t ht F hF hFb
  obtain ⟨r, hr, heq⟩ := hRP n t ht F hF hFb
  let u : Fin (n + n) → ℝ := Fin.append t (fun i ↦ -t i)
  let φ : (Fin (n + n) → Fin d → ℝ) → ℂ := fun z ↦
    F (fun i ↦ z (Fin.castAdd n i)) * starRingEnd ℂ (F (fun i ↦ z (Fin.natAdd n i)))
  have hφ : Measurable φ :=
    (hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).mul
      (continuous_star.measurable.comp (hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)))
  have hrew (Z : Fin d → ℝ → Ω → ℝ) (ω : Ω) :
      F (fun i j ↦ Z j (t i) ω) * starRingEnd ℂ (F (fun i j ↦ Z j (-t i) ω)) =
        φ (fun k j ↦ Z j (u k) ω) := by
    dsimp [φ, u]; congr 2
    · ext i j; exact congrArg (fun s ↦ Z j s ω) (Fin.append_left t (fun i ↦ -t i) i).symm
    · congr 1; ext i j; exact congrArg (fun s ↦ Z j s ω) (Fin.append_right t (fun i ↦ -t i) i).symm
  have hrew' (ω' : Ω') :
      F (fun i j ↦ Y' j (t i) ω') * starRingEnd ℂ (F (fun i j ↦ Y' j (-t i) ω')) =
        φ (fun k j ↦ Y' j (u k) ω') := by
    dsimp [φ, u]; congr 2
    · ext i j; exact congrArg (fun s ↦ Y' j s ω') (Fin.append_left t (fun i ↦ -t i) i).symm
    · congr 1; ext i j
      exact congrArg (fun s ↦ Y' j s ω') (Fin.append_right t (fun i ↦ -t i) i).symm
  have hmY : Measurable (fun ω (k : Fin (n + n)) (j : Fin d) ↦ Y j (u k) ω) :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY j (u k)
  have hmY' : Measurable (fun ω' (k : Fin (n + n)) (j : Fin d) ↦ Y' j (u k) ω') :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY' j (u k)
  refine ⟨r, hr, ?_⟩
  simp_rw [hrew', hrew Y] at heq ⊢
  rw [← integral_map hmY'.aemeasurable hφ.aestronglyMeasurable, ← h (n + n) u,
    integral_map hmY.aemeasurable hφ.aestronglyMeasurable, heq]

/-- Any linear combination of jointly reflection-positive processes is reflection positive. -/
theorem IsJointReflectionPositive.linearCombination {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} (hJ : IsJointReflectionPositive Y P)
    (c : Fin d → ℝ) : IsReflectionPositive (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P := by
  intro n t ht F hF ⟨C, hC⟩
  let F' : (Fin n → Fin d → ℝ) → ℂ := fun x ↦ F (fun i ↦ ∑ j : Fin d, c j * x i j)
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ
    fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  exact hJ n t ht F' hF' ⟨C, fun x ↦ hC _⟩

private lemma exists_finite_ball_partition {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {R δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → E) (A : Fin m → Set E),
      (∀ k, MeasurableSet (A k)) ∧ (∀ k, A k ⊆ Metric.closedBall 0 R) ∧
      (∀ k, A k ⊆ Metric.ball (c k) δ) ∧ Pairwise (fun k l ↦ Disjoint (A k) (A l)) ∧
      (∀ x ∈ Metric.closedBall (0 : E) R, ∃ k, x ∈ A k) := by
  classical
  obtain ⟨s, _, hs⟩ := (isCompact_closedBall (0 : E) R).elim_nhds_subcover
    (fun x ↦ Metric.ball x δ) (fun x _ ↦ Metric.ball_mem_nhds x hδ)
  let m : ℕ := s.card; let e : s ≃ Fin m := s.equivFin; let c : Fin m → E := fun k ↦ (e.symm k).1
  let B : Set E := Metric.closedBall 0 R
  let A : Fin m → Set E := fun k ↦
    (B ∩ Metric.ball (c k) δ) \ ⋃ l ∈ Finset.univ.filter (· < k), Metric.ball (c l) δ
  refine ⟨m, c, A, ?_, (fun _ _ hx ↦ hx.1.1), (fun _ _ hx ↦ hx.1.2), ?_, ?_⟩
  · exact fun k ↦ ((Metric.isClosed_closedBall (x := (0 : E))).measurableSet.inter
      Metric.isOpen_ball.measurableSet).diff (MeasurableSet.biUnion
        (Finset.countable_toSet (Finset.univ.filter (· < k)))
        fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.disjoint_left]; intro x hx1 hx2
      exact hx2.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hx1.1.2)
    · rw [Set.disjoint_right]; intro x hx2 hx1
      exact hx1.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) hx2.1.2)
  · intro x hxB
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (hs hxB)
    have hne : (Finset.univ.filter fun k : Fin m ↦ x ∈ Metric.ball (c k) δ).Nonempty :=
      ⟨e ⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c] using hxu⟩⟩
    let k₀ := (Finset.univ.filter fun k : Fin m ↦ x ∈ Metric.ball (c k) δ).min' hne
    have hk₀ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    refine ⟨k₀, ⟨hxB, hk₀.2⟩, fun hxU ↦ ?_⟩
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.mp hxU
    exact not_lt.mpr (Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩))
      (Finset.mem_filter.mp hl).2

private lemma gram_matrix_posSemidef {E : Type*} [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Upos Uneg : Ω → E} (hUpos : Measurable Upos)
    (hUneg : Measurable Uneg)
    (hRP : ∀ F : E → ℂ, Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
      ∃ r : ℝ, 0 ≤ r ∧ (∫ ω, F (Upos ω) * starRingEnd ℂ (F (Uneg ω)) ∂P) = (r : ℂ))
    {m : ℕ} {f : Fin m → E → ℂ} (hf : ∀ k, Measurable (f k))
    (hfb : ∀ k, ∃ C : ℝ, ∀ x, ‖f k x‖ ≤ C) :
    (Matrix.of fun k l ↦ ∫ ω, f k (Upos ω) * starRingEnd ℂ (f l (Uneg ω)) ∂P).PosSemidef := by
  refine posSemidef_of_forall_ofReal _ fun x ↦ ?_
  let Fx : E → ℂ := fun u ↦ ∑ k : Fin m, star (x k) * f k u
  have hFx_meas : Measurable Fx := Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (hf k)
  choose Cf hCf using hfb
  have hFx_bdd : ∃ C : ℝ, ∀ u, ‖Fx u‖ ≤ C := ⟨∑ k : Fin m, ‖star (x k)‖ * max (Cf k) 0, fun u ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hCf k u).trans (le_max_left _ _)) (norm_nonneg _))⟩
  obtain ⟨r, hr, hrx⟩ := hRP Fx hFx_meas hFx_bdd
  refine ⟨r, hr, ?_⟩
  have hpt (ω : Ω) : Fx (Upos ω) * starRingEnd ℂ (Fx (Uneg ω)) =
      ∑ k : Fin m, ∑ l : Fin m,
        star (x k) * (f k (Upos ω) * starRingEnd ℂ (f l (Uneg ω))) * x l := by
    simp only [Fx, map_sum, map_mul, Complex.star_def, starRingEnd_self_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    set a := starRingEnd ℂ (x k); set b := f k (Upos ω)
    set c := starRingEnd ℂ (f l (Uneg ω)); set d := x l; ring
  have hint0 (k l : Fin m) :
      Integrable (fun ω ↦ f k (Upos ω) * starRingEnd ℂ (f l (Uneg ω))) P :=
    integrable_mul_of_bdd_c ((hf k).comp hUpos) (C := Cf k) (fun _ ↦ hCf k _)
      (continuous_star.measurable.comp ((hf l).comp hUneg)) (D := Cf l)
      (fun ω ↦ by rw [Complex.norm_conj]; exact hCf l _)
  have hint_kl (k l : Fin m) :
      Integrable (fun ω ↦ star (x k) * (f k (Upos ω) * starRingEnd ℂ (f l (Uneg ω))) * x l) P := by
    simpa only [mul_assoc] using ((hint0 k l).const_mul (star (x k))).mul_const (x l)
  rw [← hrx]; simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]; simp only [Pi.star_apply]; ring

private lemma jointRP_prod_step1_separated {d n m : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {Y : Fin d → ℝ → Ω₁ → ℝ} {Z : ℝ → Ω₂ → ℝ}
    (hY_meas : ∀ j t, Measurable (Y j t)) (hZ_meas : ∀ t, Measurable (Z t))
    (hJY : IsJointReflectionPositive Y P₁) (hRZ : IsReflectionPositive Z P₂)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {f : Fin m → (Fin n → Fin d → ℝ) → ℂ} {g : Fin m → (Fin n → ℝ) → ℂ}
    (hf : ∀ k, Measurable (f k)) (hfb : ∀ k, ∃ C : ℝ, ∀ u, ‖f k u‖ ≤ C)
    (hg : ∀ k, Measurable (g k)) (hgb : ∀ k, ∃ D : ℝ, ∀ v, ‖g k v‖ ≤ D) :
    let G : (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℂ := fun p ↦ ∑ k : Fin m, f k p.1 * g k p.2
    let I : ℂ := ∫ ω : Ω₁ × Ω₂,
      G ((fun i j ↦ Y j (t i) ω.1), (fun i ↦ Z (t i) ω.2)) *
        starRingEnd ℂ (G ((fun i j ↦ Y j (-t i) ω.1), (fun i ↦ Z (-t i) ω.2))) ∂(P₁.prod P₂)
    0 ≤ I.re ∧ I.im = 0 := by
  intro G I
  let Upos : Ω₁ → Fin n → Fin d → ℝ := fun ω₁ i j ↦ Y j (t i) ω₁
  let Uneg : Ω₁ → Fin n → Fin d → ℝ := fun ω₁ i j ↦ Y j (-t i) ω₁
  let Vpos : Ω₂ → Fin n → ℝ := fun ω₂ i ↦ Z (t i) ω₂
  let Vneg : Ω₂ → Fin n → ℝ := fun ω₂ i ↦ Z (-t i) ω₂
  have hUpos : Measurable Upos :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY_meas j (t i)
  have hUneg : Measurable Uneg :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY_meas j (-t i)
  have hVpos : Measurable Vpos := Measurable.of_eval fun i ↦ hZ_meas (t i)
  have hVneg : Measurable Vneg := Measurable.of_eval fun i ↦ hZ_meas (-t i)
  have hA_psd := gram_matrix_posSemidef hUpos hUneg (fun F hF hFb ↦ hJY n t ht F hF hFb) hf hfb
  have hB_psd := gram_matrix_posSemidef hVpos hVneg (fun F hF hFb ↦ hRZ n t ht F hF hFb) hg hgb
  choose Cf hCf using hfb; choose Dg hDg using hgb
  have hI_eq : I = ∑ k : Fin m, ∑ l : Fin m,
      (∫ ω₁, f k (Upos ω₁) * starRingEnd ℂ (f l (Uneg ω₁)) ∂P₁) *
        (∫ ω₂, g k (Vpos ω₂) * starRingEnd ℂ (g l (Vneg ω₂)) ∂P₂) := by
    have hpt (ω : Ω₁ × Ω₂) :
        G (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (G (Uneg ω.1, Vneg ω.2)) =
          ∑ k : Fin m, ∑ l : Fin m,
            (f k (Upos ω.1) * starRingEnd ℂ (f l (Uneg ω.1))) *
              (g k (Vpos ω.2) * starRingEnd ℂ (g l (Vneg ω.2))) := by
      simp only [G, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      set a1 := f k (Upos ω.1); set b1 := g k (Vpos ω.2)
      set a2 := starRingEnd ℂ (f l (Uneg ω.1)); set b2 := starRingEnd ℂ (g l (Vneg ω.2)); ring
    have hint_prod (k l : Fin m) : Integrable (fun ω : Ω₁ × Ω₂ ↦
        (f k (Upos ω.1) * starRingEnd ℂ (f l (Uneg ω.1))) *
          (g k (Vpos ω.2) * starRingEnd ℂ (g l (Vneg ω.2)))) (P₁.prod P₂) :=
      Integrable.mono'
        (integrable_const ((max (Cf k) 0 * max (Cf l) 0) * (max (Dg k) 0 * max (Dg l) 0)))
        ((((hf k).comp (hUpos.comp measurable_fst)).mul
          (continuous_star.measurable.comp ((hf l).comp (hUneg.comp measurable_fst)))).mul
          (((hg k).comp (hVpos.comp measurable_snd)).mul
            (continuous_star.measurable.comp
              ((hg l).comp (hVneg.comp measurable_snd))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
          exact mul_le_mul
            (mul_le_mul ((hCf k _).trans (le_max_left _ _)) ((hCf l _).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _))
            (mul_le_mul ((hDg k _).trans (le_max_left _ _)) ((hDg l _).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _))
            (by positivity) (by positivity))
    change (∫ ω : Ω₁ × Ω₂, G (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (G (Uneg ω.1, Vneg ω.2))
      ∂(P₁.prod P₂)) = _
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_prod k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_prod k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact integral_prod_mul (fun ω₁ ↦ f k (Upos ω₁) * starRingEnd ℂ (f l (Uneg ω₁)))
      (fun ω₂ ↦ g k (Vpos ω₂) * starRingEnd ℂ (g l (Vneg ω₂)))
  rw [hI_eq]; exact schurProd_sum_re_nonneg_im_zero hA_psd hB_psd

private lemma re_nonneg_im_eq_zero_of_approx {I : ℂ}
    (hclose : ∀ ε > 0, ∃ r : ℝ, 0 ≤ r ∧ ‖I - (r : ℂ)‖ ≤ ε) :
    0 ≤ I.re ∧ I.im = 0 := by
  have him : I.im = 0 := by
    by_contra hne
    obtain ⟨r, _, hr⟩ := hclose (|I.im| / 2) (half_pos (abs_pos.mpr hne))
    have hle : |I.im| ≤ ‖I - (r : ℂ)‖ := by
      simpa [Complex.sub_im, Complex.ofReal_im] using Complex.abs_im_le_norm (I - (r : ℂ))
    linarith [abs_pos.mpr hne]
  have hre : 0 ≤ I.re := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, _, hr⟩ := hclose ((-I.re) / 2) (half_pos (neg_pos.mpr hlt))
    have hle : r - I.re ≤ ‖I - (r : ℂ)‖ := by
      have h1 : -(I.re - r) ≤ ‖I - (r : ℂ)‖ :=
        (neg_le_abs (I.re - r)).trans (by simpa using Complex.abs_re_le_norm (I - (r : ℂ)))
      linarith
    linarith
  exact ⟨hre, him⟩

private lemma jointRP_prod_step2_compactContinuous {d n : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {Y : Fin d → ℝ → Ω₁ → ℝ} {Z : ℝ → Ω₂ → ℝ}
    (hY_meas : ∀ j t, Measurable (Y j t)) (hZ_meas : ∀ t, Measurable (Z t))
    (hJY : IsJointReflectionPositive Y P₁) (hRZ : IsReflectionPositive Z P₂)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {Gc : (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℂ} (hGc_cont : Continuous Gc)
    (hGc_supp : HasCompactSupport Gc) :
    let I : ℂ := ∫ ω : Ω₁ × Ω₂,
      Gc ((fun i j ↦ Y j (t i) ω.1), (fun i ↦ Z (t i) ω.2)) *
        starRingEnd ℂ (Gc ((fun i j ↦ Y j (-t i) ω.1), (fun i ↦ Z (-t i) ω.2))) ∂(P₁.prod P₂)
    0 ≤ I.re ∧ I.im = 0 := by
  intro I
  let Upos : Ω₁ → Fin n → Fin d → ℝ := fun ω₁ i j ↦ Y j (t i) ω₁
  let Uneg : Ω₁ → Fin n → Fin d → ℝ := fun ω₁ i j ↦ Y j (-t i) ω₁
  let Vpos : Ω₂ → Fin n → ℝ := fun ω₂ i ↦ Z (t i) ω₂
  let Vneg : Ω₂ → Fin n → ℝ := fun ω₂ i ↦ Z (-t i) ω₂
  have hUpos : Measurable Upos :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY_meas j (t i)
  have hUneg : Measurable Uneg :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY_meas j (-t i)
  have hVpos : Measurable Vpos := Measurable.of_eval fun i ↦ hZ_meas (t i)
  have hVneg : Measurable Vneg := Measurable.of_eval fun i ↦ hZ_meas (-t i)
  obtain ⟨M, hM0, hGc_bdd⟩ := hasCompactSupport_bound_norm hGc_cont hGc_supp
  obtain ⟨R, hR⟩ :=
    (hGc_supp.isCompact.isBounded).subset_closedBall (0 : (Fin n → Fin d → ℝ) × (Fin n → ℝ))
  have hGc_zero : ∀ u v, (u ∉ Metric.closedBall 0 R ∨ v ∉ Metric.closedBall 0 R) →
      Gc (u, v) = 0 := by
    intro u v huv; apply image_eq_zero_of_notMem_tsupport; intro hmem
    have hball := hR hmem; rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hball
    rcases huv with hu | hv
    · exact hu (Metric.mem_closedBall.mpr hball.1)
    · exact hv (Metric.mem_closedBall.mpr hball.2)
  have happrox (η : ℝ) (hη : 0 < η) :
      ∃ (m : ℕ) (f : Fin m → (Fin n → Fin d → ℝ) → ℂ) (g : Fin m → (Fin n → ℝ) → ℂ),
        (∀ k, Measurable (f k)) ∧ (∀ k, ∃ C, ∀ u, ‖f k u‖ ≤ C) ∧
        (∀ k, Measurable (g k)) ∧ (∀ k, ∃ D, ∀ v, ‖g k v‖ ≤ D) ∧
        ∀ u v, ‖Gc (u, v) - ∑ k : Fin m, f k u * g k v‖ ≤ η := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuous_iff.mp (hGc_supp.uniformContinuous_of_continuous hGc_cont) η hη
    obtain ⟨m₁, c₁, A₁, hA₁m, hA₁B, hA₁ball, hA₁disj, hA₁cov⟩ :=
      exists_finite_ball_partition (E := Fin n → Fin d → ℝ) (R := R) hδ_pos
    obtain ⟨m₂, c₂, A₂, hA₂m, hA₂B, hA₂ball, hA₂disj, hA₂cov⟩ :=
      exists_finite_ball_partition (E := Fin n → ℝ) (R := R) hδ_pos
    let e := (Fintype.equivFin (Fin m₁ × Fin m₂)).symm
    let f : Fin (Fintype.card (Fin m₁ × Fin m₂)) → (Fin n → Fin d → ℝ) → ℂ := fun k u ↦
      Gc (c₁ (e k).1, c₂ (e k).2) * (A₁ (e k).1).indicator (fun _ ↦ (1 : ℂ)) u
    let g : Fin (Fintype.card (Fin m₁ × Fin m₂)) → (Fin n → ℝ) → ℂ := fun k v ↦
      (A₂ (e k).2).indicator (fun _ ↦ (1 : ℂ)) v
    refine ⟨_, f, g, (fun k ↦ measurable_const.mul (measurable_const.indicator (hA₁m _))),
      (fun k ↦ ⟨M, fun u ↦ by
        dsimp [f]; rw [norm_mul]; by_cases hu : u ∈ A₁ (e k).1 <;> simp [hu, hGc_bdd, hM0]⟩),
      (fun k ↦ measurable_const.indicator (hA₂m _)),
      (fun k ↦ ⟨1, fun v ↦ by dsimp [g]; by_cases hv : v ∈ A₂ (e k).2 <;> simp [hv]⟩), ?_⟩
    intro u v
    have hsum_eq : (∑ k, f k u * g k v) = ∑ p : Fin m₁ × Fin m₂, Gc (c₁ p.1, c₂ p.2) *
        ((A₁ p.1).indicator (fun _ ↦ (1 : ℂ)) u * (A₂ p.2).indicator (fun _ ↦ (1 : ℂ)) v) := by
      rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [f, g, Equiv.apply_symm_apply]; ring
    rw [hsum_eq]
    by_cases huv : u ∈ Metric.closedBall 0 R ∧ v ∈ Metric.closedBall 0 R
    · obtain ⟨k₀, hk₀⟩ := hA₁cov u huv.1; obtain ⟨l₀, hl₀⟩ := hA₂cov v huv.2
      have huniq : (∑ p : Fin m₁ × Fin m₂, Gc (c₁ p.1, c₂ p.2) *
          ((A₁ p.1).indicator (fun _ ↦ (1 : ℂ)) u *
            (A₂ p.2).indicator (fun _ ↦ (1 : ℂ)) v)) = Gc (c₁ k₀, c₂ l₀) := by
        rw [Finset.sum_eq_single (k₀, l₀)]
        · simp [hk₀, hl₀]
        · intro p _ hp
          by_cases h1 : p.1 = k₀
          · have h2 : p.2 ≠ l₀ := fun h2 ↦ hp (Prod.ext h1 h2)
            simp [(hA₂disj (Ne.symm h2)).notMem_of_mem_left hl₀]
          · simp [(hA₁disj (Ne.symm h1)).notMem_of_mem_left hk₀]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [huniq, ← dist_eq_norm]; refine (hδ ?_).le; rw [Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp (hA₁ball k₀ hk₀), Metric.mem_ball.mp (hA₂ball l₀ hl₀)⟩
    · rw [not_and_or] at huv
      have hsum_zero : (∑ p : Fin m₁ × Fin m₂, Gc (c₁ p.1, c₂ p.2) *
          ((A₁ p.1).indicator (fun _ ↦ (1 : ℂ)) u *
            (A₂ p.2).indicator (fun _ ↦ (1 : ℂ)) v)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rcases huv with hu | hv
        · rw [Set.indicator_of_notMem (fun h ↦ hu (hA₁B p.1 h))]; simp
        · rw [Set.indicator_of_notMem (fun h ↦ hv (hA₂B p.2 h))]; simp
      rw [hGc_zero u v huv, hsum_zero, sub_self, norm_zero]; exact hη.le
  refine re_nonneg_im_eq_zero_of_approx fun ε hε ↦ ?_
  let η : ℝ := min 1 (ε / (2 * M + 1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by linarith))
  obtain ⟨m, f, g, hf, hfb, hg, hgb, hη_unif⟩ := happrox η hη
  let Gsep : (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℂ := fun p ↦ ∑ k : Fin m, f k p.1 * g k p.2
  have hstep1 := jointRP_prod_step1_separated hY_meas hZ_meas hJY hRZ ht hf hfb hg hgb
  let Isep : ℂ := ∫ ω : Ω₁ × Ω₂,
    Gsep (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gsep (Uneg ω.1, Vneg ω.2)) ∂(P₁.prod P₂)
  refine ⟨Isep.re, hstep1.1, ?_⟩
  rw [← (Complex.ext rfl hstep1.2 : Isep = ((Isep.re : ℝ) : ℂ))]
  have hGsep_meas : Measurable Gsep := Finset.measurable_sum Finset.univ fun k _ ↦
    ((hf k).comp measurable_fst).mul ((hg k).comp measurable_snd)
  have hGsep_bdd : ∀ p, ‖Gsep p‖ ≤ M + 1 := fun p ↦ by
    have h1 : ‖Gsep p - Gc p‖ ≤ η := by rw [norm_sub_rev]; exact hη_unif p.1 p.2
    have h2 : η ≤ 1 := min_le_left _ _; have h3 := hGc_bdd p
    have h4 := norm_sub_norm_le (Gsep p) (Gc p); linarith
  have hΦpos : Measurable (fun ω : Ω₁ × Ω₂ ↦ (Upos ω.1, Vpos ω.2)) :=
    (hUpos.comp measurable_fst).prodMk (hVpos.comp measurable_snd)
  have hΦneg : Measurable (fun ω : Ω₁ × Ω₂ ↦ (Uneg ω.1, Vneg ω.2)) :=
    (hUneg.comp measurable_fst).prodMk (hVneg.comp measurable_snd)
  have hint1 : Integrable (fun ω : Ω₁ × Ω₂ ↦
      Gc (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2))) (P₁.prod P₂) :=
    integrable_mul_of_bdd_c (hGc_cont.measurable.comp hΦpos) (C := M) (fun _ ↦ hGc_bdd _)
      (continuous_star.measurable.comp (hGc_cont.measurable.comp hΦneg))
      (D := M) (fun _ ↦ by rw [Complex.norm_conj]; exact hGc_bdd _)
  have hint2 : Integrable (fun ω : Ω₁ × Ω₂ ↦
      Gsep (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gsep (Uneg ω.1, Vneg ω.2))) (P₁.prod P₂) :=
    integrable_mul_of_bdd_c (hGsep_meas.comp hΦpos) (C := M + 1) (fun _ ↦ hGsep_bdd _)
      (continuous_star.measurable.comp (hGsep_meas.comp hΦneg))
      (D := M + 1) (fun _ ↦ by rw [Complex.norm_conj]; exact hGsep_bdd _)
  change ‖(∫ ω, Gc (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2)) ∂(P₁.prod P₂)) -
      (∫ ω, Gsep (Upos ω.1, Vpos ω.2) *
        starRingEnd ℂ (Gsep (Uneg ω.1, Vneg ω.2)) ∂(P₁.prod P₂))‖ ≤ ε
  rw [← integral_sub hint1 hint2]; refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_le (ω : Ω₁ × Ω₂) :
      ‖Gc (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2)) -
        Gsep (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gsep (Uneg ω.1, Vneg ω.2))‖ ≤
        η * (2 * M + 1) := by
    have hid : Gc (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2)) -
        Gsep (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gsep (Uneg ω.1, Vneg ω.2)) =
        (Gc (Upos ω.1, Vpos ω.2) - Gsep (Upos ω.1, Vpos ω.2)) *
          starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2)) + Gsep (Upos ω.1, Vpos ω.2) *
          starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2) - Gsep (Uneg ω.1, Vneg ω.2)) := by
      rw [map_sub]; ring
    rw [hid]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have h1 := hη_unif (Upos ω.1) (Vpos ω.2); have h2 := hη_unif (Uneg ω.1) (Vneg ω.2)
    have h3 := hGc_bdd (Uneg ω.1, Vneg ω.2); have h4 := hGsep_bdd (Upos ω.1, Vpos ω.2)
    nlinarith [norm_nonneg (Gc (Upos ω.1, Vpos ω.2) - Gsep (Upos ω.1, Vpos ω.2)),
      norm_nonneg (Gc (Uneg ω.1, Vneg ω.2) - Gsep (Uneg ω.1, Vneg ω.2)),
      norm_nonneg (Gc (Uneg ω.1, Vneg ω.2)), norm_nonneg (Gsep (Upos ω.1, Vpos ω.2))]
  have hle_const : (∫ ω : Ω₁ × Ω₂,
      ‖Gc (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gc (Uneg ω.1, Vneg ω.2)) -
        Gsep (Upos ω.1, Vpos ω.2) * starRingEnd ℂ (Gsep (Uneg ω.1, Vneg ω.2))‖ ∂(P₁.prod P₂)) ≤
      η * (2 * M + 1) := by
    simpa [integral_const, probReal_univ] using
      integral_mono (hint1.sub hint2).norm (integrable_const (η * (2 * M + 1))) hpt_le
  exact hle_const.trans ((le_div_iff₀ (by linarith : 0 < 2 * M + 1)).mp (min_le_right _ _))

private lemma jointRP_prod_step3_general {d n : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {Y : Fin d → ℝ → Ω₁ → ℝ} {Z : ℝ → Ω₂ → ℝ}
    (hY_meas : ∀ j t, Measurable (Y j t)) (hZ_meas : ∀ t, Measurable (Z t))
    (hJY : IsJointReflectionPositive Y P₁) (hRZ : IsReflectionPositive Z P₂)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {G : (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℂ} (hG : Measurable G)
    {C : ℝ} (hGb : ∀ p, ‖G p‖ ≤ C) :
    let I : ℂ := ∫ ω : Ω₁ × Ω₂,
      G ((fun i j ↦ Y j (t i) ω.1), (fun i ↦ Z (t i) ω.2)) *
        starRingEnd ℂ (G ((fun i j ↦ Y j (-t i) ω.1), (fun i ↦ Z (-t i) ω.2))) ∂(P₁.prod P₂)
    0 ≤ I.re ∧ I.im = 0 := by
  intro I
  let Φpos : Ω₁ × Ω₂ → (Fin n → Fin d → ℝ) × (Fin n → ℝ) :=
    fun ω ↦ ((fun i j ↦ Y j (t i) ω.1), (fun i ↦ Z (t i) ω.2))
  let Φneg : Ω₁ × Ω₂ → (Fin n → Fin d → ℝ) × (Fin n → ℝ) :=
    fun ω ↦ ((fun i j ↦ Y j (-t i) ω.1), (fun i ↦ Z (-t i) ω.2))
  have hΦpos : Measurable Φpos := (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (hY_meas j (t i)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i ↦ hZ_meas (t i)).comp measurable_snd)
  have hΦneg : Measurable Φneg := (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (hY_meas j (-t i)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i ↦ hZ_meas (-t i)).comp measurable_snd)
  let P := P₁.prod P₂
  let ν : Measure ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) := P.map Φpos + P.map Φneg
  set C₀ : ℝ := max C 0; have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hG_lp : MemLp G 2 ν := MemLp.of_bound hG.aestronglyMeasurable C₀
    (Filter.Eventually.of_forall fun p ↦ (hGb p).trans (le_max_left C 0))
  refine re_nonneg_im_eq_zero_of_approx fun ε hε ↦ ?_
  let B₀ : ℝ := C₀ + Real.sqrt (2 * C₀ ^ 2 + 2) + 1; have hB₀ : 0 < B₀ := by positivity
  let δ : ℝ := min 1 (ε / B₀); have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hB₀)
  obtain ⟨Gc, hGc_supp, hGc_l2, hGc_cont, _⟩ :=
    (by simpa using hG_lp :
      MemLp G (ENNReal.ofReal 2) ν).exists_hasCompactSupport_integral_rpow_sub_le
      two_pos (pow_pos hδ 2)
  have hstep2 := jointRP_prod_step2_compactContinuous hY_meas hZ_meas hJY hRZ ht hGc_cont hGc_supp
  let Ic : ℂ := ∫ ω : Ω₁ × Ω₂, Gc (Φpos ω) * starRingEnd ℂ (Gc (Φneg ω)) ∂P
  refine ⟨Ic.re, hstep2.1, ?_⟩
  rw [← (Complex.ext rfl hstep2.2 : Ic = ((Ic.re : ℝ) : ℂ))]
  obtain ⟨M_c, _, hMc⟩ := hasCompactSupport_bound_norm hGc_cont hGc_supp
  have hmem_Gpos : MemLp (fun ω ↦ G (Φpos ω)) 2 P := MemLp.of_bound
    (hG.comp hΦpos).aestronglyMeasurable C₀
    (Filter.Eventually.of_forall fun _ ↦ (hGb _).trans (le_max_left C 0))
  have hmem_Gneg : MemLp (fun ω ↦ G (Φneg ω)) 2 P := MemLp.of_bound
    (hG.comp hΦneg).aestronglyMeasurable C₀
    (Filter.Eventually.of_forall fun _ ↦ (hGb _).trans (le_max_left C 0))
  have hmem_Gcpos : MemLp (fun ω ↦ Gc (Φpos ω)) 2 P := MemLp.of_bound
    (hGc_cont.measurable.comp hΦpos).aestronglyMeasurable M_c
    (Filter.Eventually.of_forall fun _ ↦ hMc _)
  have hmem_Gcneg : MemLp (fun ω ↦ Gc (Φneg ω)) 2 P := MemLp.of_bound
    (hGc_cont.measurable.comp hΦneg).aestronglyMeasurable M_c
    (Filter.Eventually.of_forall fun _ ↦ hMc _)
  have hdiff_l2 (Φ : Ω₁ × Ω₂ → (Fin n → Fin d → ℝ) × (Fin n → ℝ)) (hΦ : Measurable Φ)
      (hle_ν : P.map Φ ≤ ν) : ∫ ω, ‖G (Φ ω) - Gc (Φ ω)‖ ^ 2 ∂P ≤ δ ^ 2 := by
    have hsub : MemLp (G - Gc) 2 ν := hG_lp.sub (MemLp.of_bound
      hGc_cont.measurable.aestronglyMeasurable M_c (Filter.Eventually.of_forall hMc))
    calc ∫ ω, ‖G (Φ ω) - Gc (Φ ω)‖ ^ 2 ∂P
        = ∫ p, ‖G p - Gc p‖ ^ 2 ∂(P.map Φ) := (integral_map hΦ.aemeasurable
            (((hG.sub hGc_cont.measurable).norm).pow_const 2).aestronglyMeasurable).symm
      _ ≤ ∫ p, ‖G p - Gc p‖ ^ 2 ∂ν := integral_mono_measure hle_ν
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.norm.integrable_sq
      _ ≤ δ ^ 2 := by simpa using hGc_l2
  have hdpos := hdiff_l2 Φpos hΦpos (Measure.le_add_right le_rfl)
  have hdneg := hdiff_l2 Φneg hΦneg (Measure.le_add_left le_rfl)
  have hGcneg_sq : ∫ ω, ‖starRingEnd ℂ (Gc (Φneg ω))‖ ^ 2 ∂P ≤ 2 * C₀ ^ 2 + 2 := by
    have hpt (ω : Ω₁ × Ω₂) : ‖starRingEnd ℂ (Gc (Φneg ω))‖ ^ 2 ≤
        2 * C₀ ^ 2 + 2 * ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2 := by
      rw [Complex.norm_conj]
      have htri : ‖Gc (Φneg ω)‖ ≤ ‖G (Φneg ω)‖ + ‖G (Φneg ω) - Gc (Φneg ω)‖ := by
        simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (Gc (Φneg ω)) (G (Φneg ω))
      have hsq : ‖Gc (Φneg ω)‖ ^ 2 ≤ (‖G (Φneg ω)‖ + ‖G (Φneg ω) - Gc (Φneg ω)‖) ^ 2 := by
        simpa [pow_two] using mul_self_le_mul_self (norm_nonneg _) htri
      have h1 : (‖G (Φneg ω)‖ + ‖G (Φneg ω) - Gc (Φneg ω)‖) ^ 2 ≤
          2 * ‖G (Φneg ω)‖ ^ 2 + 2 * ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖G (Φneg ω)‖ - ‖G (Φneg ω) - Gc (Φneg ω)‖)]
      have h2 : ‖G (Φneg ω)‖ ^ 2 ≤ C₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hGb _).trans (le_max_left C 0)) 2
      linarith
    have hint_lhs : Integrable (fun ω ↦ ‖starRingEnd ℂ (Gc (Φneg ω))‖ ^ 2) P :=
      (hmem_Gcneg.norm.integrable_sq).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hint_rhs : Integrable (fun ω ↦ 2 * C₀ ^ 2 + 2 * ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2) P :=
      (integrable_const _).add (((hmem_Gneg.sub hmem_Gcneg).norm.integrable_sq).const_mul 2)
    have hδ1 : δ ^ 2 ≤ 1 := by nlinarith [min_le_left (1 : ℝ) (ε / B₀), hδ.le]
    calc ∫ ω, ‖starRingEnd ℂ (Gc (Φneg ω))‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * C₀ ^ 2 + 2 * ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = 2 * C₀ ^ 2 + 2 * ∫ ω, ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2 ∂P := by
          have hg2 : Integrable (fun ω ↦ 2 * ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2) P :=
            ((hmem_Gneg.sub hmem_Gcneg).norm.integrable_sq).const_mul 2
          rw [integral_add (integrable_const (2 * C₀ ^ 2)) hg2,
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 2 * C₀ ^ 2 + 2 := by linarith
  have hGpos_sq : ∫ ω, ‖G (Φpos ω)‖ ^ 2 ∂P ≤ C₀ ^ 2 := by
    simpa [integral_const, probReal_univ] using
      integral_mono hmem_Gpos.norm.integrable_sq (integrable_const (C₀ ^ 2))
        (fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) ((hGb _).trans (le_max_left C 0)) 2)
  have hsplit : I - Ic =
      (∫ ω, (G (Φpos ω) - Gc (Φpos ω)) * starRingEnd ℂ (Gc (Φneg ω)) ∂P) +
        (∫ ω, G (Φpos ω) * starRingEnd ℂ (G (Φneg ω) - Gc (Φneg ω)) ∂P) := by
    have h1 := hmem_Gpos.integrable_mul hmem_Gneg.star
    have h2 := hmem_Gcpos.integrable_mul hmem_Gcneg.star
    have h3 := (hmem_Gpos.sub hmem_Gcpos).integrable_mul hmem_Gcneg.star
    have h4 := hmem_Gpos.integrable_mul (hmem_Gneg.sub hmem_Gcneg).star
    change (∫ ω, ((fun ω ↦ G (Φpos ω)) * star (fun ω ↦ G (Φneg ω))) ω ∂P) -
        (∫ ω, ((fun ω ↦ Gc (Φpos ω)) * star (fun ω ↦ Gc (Φneg ω))) ω ∂P) =
      (∫ ω, (((fun ω ↦ G (Φpos ω)) - fun ω ↦ Gc (Φpos ω)) * star (fun ω ↦ Gc (Φneg ω))) ω ∂P) +
        (∫ ω, ((fun ω ↦ G (Φpos ω)) * star ((fun ω ↦ G (Φneg ω)) - fun ω ↦ Gc (Φneg ω))) ω ∂P)
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, Pi.star_apply, Pi.sub_apply, Complex.star_def, map_sub]; ring
  have hcs1 := norm_integral_complex_mul_le (hmem_Gpos.sub hmem_Gcpos) hmem_Gcneg.star
  have hcs2 := norm_integral_complex_mul_le hmem_Gpos (hmem_Gneg.sub hmem_Gcneg).star
  have hnorm_sub : ‖I - Ic‖ ≤
      Real.sqrt (δ ^ 2) * Real.sqrt (2 * C₀ ^ 2 + 2) + Real.sqrt (C₀ ^ 2) * Real.sqrt (δ ^ 2) := by
    rw [hsplit]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hcs1.trans (mul_le_mul (Real.sqrt_le_sqrt hdpos) (Real.sqrt_le_sqrt hGcneg_sq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hnorm_conj :
          (∫ ω, ‖star ((fun ω ↦ G (Φneg ω)) - fun ω ↦ Gc (Φneg ω)) ω‖ ^ 2 ∂P) =
            ∫ ω, ‖G (Φneg ω) - Gc (Φneg ω)‖ ^ 2 ∂P := by
        simp only [Pi.star_apply, Pi.sub_apply, Complex.star_def]; simp_rw [Complex.norm_conj]
      rw [hnorm_conj] at hcs2
      exact hcs2.trans (mul_le_mul (Real.sqrt_le_sqrt hGpos_sq) (Real.sqrt_le_sqrt hdneg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq hδ.le, Real.sqrt_sq hC₀] at hnorm_sub
  calc ‖I - Ic‖ ≤ δ * (C₀ + Real.sqrt (2 * C₀ ^ 2 + 2)) := by linarith
    _ ≤ δ * B₀ := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ ≤ ε := (le_div_iff₀ hB₀).mp (min_le_right _ _)

/-- If `Y : Fin d → ℝ → Ω₁ → ℝ` is jointly reflection positive under `P₁` and `Z : ℝ → Ω₂ → ℝ` is
reflection positive under `P₂`, then appending `Z` yields a jointly reflection-positive
`(d + 1)`-tuple under the product measure `P₁.prod P₂`. -/
theorem IsJointReflectionPositive.prod_isReflectionPositive {d : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Fin d → ℝ → Ω₁ → ℝ} {Z : ℝ → Ω₂ → ℝ}
    (hY_meas : ∀ j t, Measurable (Y j t)) (hZ_meas : ∀ t, Measurable (Z t))
    (hJY : IsJointReflectionPositive Y P₁) (hRZ : IsReflectionPositive Z P₂) :
    IsJointReflectionPositive
      (fun j t (ω : Ω₁ × Ω₂) ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Y k t ω.1) (Z t ω.2) j)
      (P₁.prod P₂) := by
  intro n t ht F hF ⟨C, hC⟩
  let invE : ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) → Fin n → Fin (d + 1) → ℝ :=
    fun p i j ↦ @Fin.snoc d (fun _ ↦ ℝ) (p.1 i) (p.2 i) j
  let e : (Fin n → Fin (d + 1) → ℝ) ≃ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun x ↦ (fun i j ↦ x i j.castSucc, fun i ↦ x i (Fin.last d))
      invFun := invE
      left_inv := fun x ↦ funext fun i ↦ funext fun j ↦
        Fin.lastCases (Fin.snoc_last _ _) (fun k ↦ Fin.snoc_castSucc _ _ k) j
      right_inv := fun p ↦ Prod.ext
        (funext fun i ↦ funext fun j ↦ @Fin.snoc_castSucc d (fun _ ↦ ℝ) (p.2 i) (p.1 i) j)
        (funext fun i ↦ @Fin.snoc_last d (fun _ ↦ ℝ) (p.2 i) (p.1 i)) }
  let G : (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℂ := F ∘ e.symm
  have he_symm : Measurable e.symm := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Fin.lastCases (motive := fun j ↦ Measurable (fun c ↦ invE c i j))
      (by have heq : (fun c ↦ invE c i (Fin.last d)) = fun c ↦ c.2 i :=
            funext fun c ↦ Fin.snoc_last _ _
          rw [heq]; exact (measurable_pi_apply i).comp measurable_snd)
      (fun k ↦ by
          have heq : (fun c ↦ invE c i k.castSucc) = fun c ↦ c.1 i k :=
            funext fun c ↦ Fin.snoc_castSucc _ _ k
          rw [heq]; exact (measurable_pi_apply k).comp
            ((measurable_pi_apply i).comp measurable_fst)) j
  have hstep := jointRP_prod_step3_general hY_meas hZ_meas hJY hRZ ht (hF.comp he_symm)
    (C := C) (fun _ ↦ hC _)
  have hrew (s : Fin n → ℝ) (ω : Ω₁ × Ω₂) :
      F (fun i j ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Y k (s i) ω.1) (Z (s i) ω.2) j) =
        G ((fun i j ↦ Y j (s i) ω.1), (fun i ↦ Z (s i) ω.2)) := rfl
  simp_rw [hrew]; exact ⟨_, hstep.1, Complex.ext rfl hstep.2⟩

/-- Product of two independent reflection-positive processes on `P₁.prod P₂` is jointly
reflection positive. -/
theorem IsReflectionPositive.joint_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : ℝ → Ω₁ → ℝ} {Y : ℝ → Ω₂ → ℝ} (hX : IsReflectionPositive X P₁)
    (hX_meas : ∀ t, Measurable (X t)) (hY_meas : ∀ t, Measurable (Y t))
    (hY : IsReflectionPositive Y P₂) :
    IsJointReflectionPositive
      (fun (j : Fin 2) t (ω : Ω₁ × Ω₂) ↦ if j = 0 then X t ω.1 else Y t ω.2)
      (P₁.prod P₂) := by
  have hsnoc := IsJointReflectionPositive.prod_isReflectionPositive
    (fun _ ↦ hX_meas) hY_meas ((isJointReflectionPositive_one_iff X P₁).mpr hX) hY
  have hEq : (fun (j : Fin 2) t (ω : Ω₁ × Ω₂) ↦
      @Fin.snoc 1 (fun _ ↦ ℝ) (fun (_ : Fin 1) ↦ X t ω.1) (Y t ω.2) j) =
      (fun (j : Fin 2) t (ω : Ω₁ × Ω₂) ↦ if j = 0 then X t ω.1 else Y t ω.2) := by
    ext j t ω; fin_cases j
    · simp
    · change @Fin.snoc 1 (fun _ ↦ ℝ) (fun (_ : Fin 1) ↦ X t ω.1) (Y t ω.2) (Fin.last 1) = Y t ω.2
      exact Fin.snoc_last _ _
  rwa [← hEq]

/-- Extending a jointly reflection-positive $d$-tuple by an independent reflection-positive process
on the same probability space `(Ω, P)` yields a jointly reflection-positive `(d + 1)`-tuple. -/
theorem IsJointReflectionPositive.snoc_of_indepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin d → ℝ → Ω → ℝ} {Z : ℝ → Ω → ℝ}
    (hY_meas : ∀ j t, Measurable (Y j t)) (hZ_meas : ∀ t, Measurable (Z t))
    (hInd : IndepFun (fun ω t j ↦ Y j t ω) (fun ω t ↦ Z t ω) P)
    (hJY : IsJointReflectionPositive Y P) (hRZ : IsReflectionPositive Z P) :
    IsJointReflectionPositive
      (fun j t ω ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Y k t ω) (Z t ω) j) P := by
  let Ω₁ := ℝ → Fin d → ℝ; let Ω₂ := ℝ → ℝ
  let φ₁ : Ω → Ω₁ := fun ω t j ↦ Y j t ω; let φ₂ : Ω → Ω₂ := fun ω t ↦ Z t ω
  have hφ₁ : Measurable φ₁ := Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ hY_meas j t
  have hφ₂ : Measurable φ₂ := Measurable.of_eval fun t ↦ hZ_meas t
  let P₁ : Measure Ω₁ := P.map φ₁; let P₂ : Measure Ω₂ := P.map φ₂
  let Y₁ : Fin d → ℝ → Ω₁ → ℝ := fun j t η ↦ η t j; let Z₂ : ℝ → Ω₂ → ℝ := fun t ζ ↦ ζ t
  have hY₁_meas : ∀ j t, Measurable (Y₁ j t) := fun j t ↦
    (measurable_pi_apply j).comp (measurable_pi_apply t)
  have hZ₂_meas : ∀ t, Measurable (Z₂ t) := fun t ↦ measurable_pi_apply t
  have hlaw₁ : HasSameJointFiniteDimLaws Y P Y₁ P₁ := fun n t ↦ by
    rw [Measure.map_map (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hY₁_meas j (t i))
      hφ₁]; rfl
  have hlaw₂ : HasSameFiniteDimLaws Z P Z₂ P₂ := fun n t ↦ by
    rw [Measure.map_map (Measurable.of_eval fun i ↦ hZ₂_meas (t i)) hφ₂]; rfl
  have hprod := (IsJointReflectionPositive.of_hasSameJointFiniteDimLaws
      hlaw₁ hY_meas hY₁_meas hJY).prod_isReflectionPositive
    hY₁_meas hZ₂_meas ((hlaw₂.isReflectionPositive_congr hZ_meas hZ₂_meas).mp hRZ)
  have hmap_prod : P.map (fun ω ↦ (φ₁ ω, φ₂ ω)) = P₁.prod P₂ :=
    hInd.map_prod_eq_prod_map_map hφ₁.aemeasurable hφ₂.aemeasurable
  have hm_snoc1 {A : Fin d → Ω₁ × Ω₂ → ℝ} {B : Ω₁ × Ω₂ → ℝ}
      (hA : ∀ k, Measurable (A k)) (hB : Measurable B) (j : Fin (d + 1)) :
      Measurable (fun x : Ω₁ × Ω₂ ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ A k x) (B x) j) :=
    Fin.lastCases (motive := fun j ↦ Measurable (fun x : Ω₁ × Ω₂ ↦
        @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ A k x) (B x) j))
      (by convert hB using 1; ext x; exact Fin.snoc_last _ _)
      (fun k ↦ by convert hA k using 1; ext x; exact Fin.snoc_castSucc _ _ k) j
  have hm_snoc2 {A : Fin d → Ω → ℝ} {B : Ω → ℝ}
      (hA : ∀ k, Measurable (A k)) (hB : Measurable B) (j : Fin (d + 1)) :
      Measurable (fun x : Ω ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ A k x) (B x) j) :=
    Fin.lastCases (motive := fun j ↦ Measurable (fun x : Ω ↦
        @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ A k x) (B x) j))
      (by convert hB using 1; ext x; exact Fin.snoc_last _ _)
      (fun k ↦ by convert hA k using 1; ext x; exact Fin.snoc_castSucc _ _ k) j
  have hlaw_joint : HasSameJointFiniteDimLaws
      (fun j t (p : Ω₁ × Ω₂) ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Y₁ k t p.1) (Z₂ t p.2) j)
      (P₁.prod P₂)
      (fun j t ω ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Y k t ω) (Z t ω) j) P := by
    intro n t
    have hΨ : Measurable (fun (p : Ω₁ × Ω₂) (i : Fin n) (j : Fin (d + 1)) ↦
        @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Y₁ k (t i) p.1) (Z₂ (t i) p.2) j) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        hm_snoc1 (fun k ↦ (hY₁_meas k (t i)).comp measurable_fst)
          ((hZ₂_meas (t i)).comp measurable_snd) j
    rw [← hmap_prod, Measure.map_map hΨ (hφ₁.prodMk hφ₂)]; rfl
  refine IsJointReflectionPositive.of_hasSameJointFiniteDimLaws hlaw_joint
    (fun j t ↦ hm_snoc1 (fun k ↦ (hY₁_meas k t).comp measurable_fst)
      ((hZ₂_meas t).comp measurable_snd) j)
    (fun j t ↦ hm_snoc2 (fun k ↦ hY_meas k t) (hZ_meas t) j) hprod

/-- Any finite mutually independent family of reflection-positive processes is jointly reflection
positive (`iIndepFun` closure by induction on `d`). -/
theorem IsJointReflectionPositive.of_iIndepFun :
    ∀ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Y : Fin d → ℝ → Ω → ℝ}, (∀ j t, Measurable (Y j t)) →
      iIndepFun (fun j ω t ↦ Y j t ω) P → (∀ j, IsReflectionPositive (Y j) P) →
      IsJointReflectionPositive Y P
  | 0, _, _, P, _, Y, _, _, _ => isJointReflectionPositive_zero Y P
  | d + 1, Ω, _, P, _, Y, hY_meas, hInd, hRP => by
    let Yinit : Fin d → ℝ → Ω → ℝ := fun k ↦ Y k.castSucc; let Ylast : ℝ → Ω → ℝ := Y (Fin.last d)
    have hJY_init : IsJointReflectionPositive Yinit P :=
      IsJointReflectionPositive.of_iIndepFun (fun k ↦ hY_meas k.castSucc)
        (hInd.precomp (Fin.castSucc_injective (n := d))) (fun k ↦ hRP k.castSucc)
    let S : Finset (Fin (d + 1)) := Finset.univ.image Fin.castSucc
    let T : Finset (Fin (d + 1)) := {Fin.last d}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]; intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      exact (Fin.castSucc_lt_last k).ne hk
    have hfin := hInd.indepFun_finset S T hdisj fun j ↦ Measurable.of_eval fun t ↦ hY_meas j t
    have hInd2 : IndepFun (fun ω t k ↦ Yinit k t ω) (fun ω t ↦ Ylast t ω) P :=
      hfin.comp
        (Measurable.of_eval fun t ↦ Measurable.of_eval fun (k : Fin d) ↦
          (measurable_pi_apply t).comp (measurable_pi_apply
            (⟨Fin.castSucc k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : ↥S)))
        (Measurable.of_eval fun t ↦ (measurable_pi_apply t).comp
          (measurable_pi_apply (⟨Fin.last d, Finset.mem_singleton_self _⟩ : ↥T)))
    have hsnoc := hJY_init.snoc_of_indepFun (fun k ↦ hY_meas k.castSucc) (hY_meas (Fin.last d))
      hInd2 (hRP (Fin.last d))
    have hEq : (fun j t ω ↦ @Fin.snoc d (fun _ ↦ ℝ) (fun k ↦ Yinit k t ω) (Ylast t ω) j) = Y := by
      ext j t ω; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [Yinit, Ylast]
    rwa [← hEq]

/-- Any product measure `Measure.pi P` of reflection-positive processes yields a jointly
reflection-positive tuple. -/
theorem IsJointReflectionPositive.of_measure_pi {d : ℕ} {Ω : Fin d → Type*}
    [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (X : ∀ j : Fin d, ℝ → Ω j → ℝ) (hX_meas : ∀ j t, Measurable (X j t))
    (hRP : ∀ j, IsReflectionPositive (X j) (P j)) :
    IsJointReflectionPositive (fun j t (ω : ∀ k, Ω k) ↦ X j t (ω j)) (Measure.pi P) := by
  refine IsJointReflectionPositive.of_iIndepFun
    (fun j t ↦ (hX_meas j t).comp (measurable_pi_apply j))
    (iIndepFun_pi (μ := P) (X := fun j ω t ↦ X j t ω) fun j ↦
      (Measurable.of_eval fun t ↦ hX_meas j t).aemeasurable) fun j ↦ ?_
  have hlaw : HasSameFiniteDimLaws (X j) (P j) (fun t (ω : ∀ k, Ω k) ↦ X j t (ω j))
      (Measure.pi P) := fun n t ↦ by
    have hm : Measurable (fun ω : Ω j ↦ fun i : Fin n ↦ X j (t i) ω) :=
      Measurable.of_eval fun i ↦ hX_meas j (t i)
    have hmap : (Measure.pi P).map (fun ω : ∀ k, Ω k ↦ fun i : Fin n ↦ X j (t i) (ω j)) =
        (P j).map (fun ω : Ω j ↦ fun i : Fin n ↦ X j (t i) ω) := by
      change Measure.map ((fun ω i ↦ X j (t i) ω) ∘ Function.eval j) (Measure.pi P) = _
      rw [← Measure.map_map hm (measurable_pi_apply j), Measure.pi_map_eval]; simp
    exact hmap.symm
  exact (hlaw.isReflectionPositive_congr (hX_meas j)
    (fun t ↦ (hX_meas j t).comp (measurable_pi_apply j))).mp (hRP j)

/-- **Repaired Proposition `\label{lincomb}`** (`IndepFun` form): any real linear combination
$Z_t = a X_t + b Y_t$ of two independent reflection-positive processes on $(\Omega, P)$ is
reflection positive. -/
theorem IsReflectionPositive.linearCombination_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hY_meas : ∀ t, Measurable (Y t))
    (hInd : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P)
    (hX : IsReflectionPositive X P) (hY : IsReflectionPositive Y P) (a b : ℝ) :
    IsReflectionPositive (fun t ω ↦ a * X t ω + b * Y t ω) P := by
  let Z : Fin 2 → ℝ → Ω → ℝ := ![X, Y]
  have hZ_meas : ∀ j t, Measurable (Z j t) := fun j t ↦ by
    fin_cases j <;> [exact hX_meas t; exact hY_meas t]
  have hZ_ind : iIndepFun (fun j ω t ↦ Z j t ω) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun j ↦ (Measurable.of_eval fun t ↦ hZ_meas j t).aemeasurable)]
    let swap2 : ((ℝ → ℝ) × (ℝ → ℝ)) ≃ᵐ (Fin 2 → ℝ → ℝ) :=
      { toFun := fun p ↦ ![p.1, p.2], invFun := fun f ↦ (f 0, f 1)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl
        measurable_toFun := Measurable.of_eval fun j ↦ by
          fin_cases j <;> [exact measurable_fst; exact measurable_snd]
        measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1) }
    have hcomp : (fun ω (j : Fin 2) t ↦ Z j t ω) =
        swap2 ∘ fun ω ↦ (fun t ↦ X t ω, fun t ↦ Y t ω) :=
      funext fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl
    have hm1 : Measurable (fun ω t ↦ X t ω) := Measurable.of_eval hX_meas
    have hm2 : Measurable (fun ω t ↦ Y t ω) := Measurable.of_eval hY_meas
    rw [hcomp, ← Measure.map_map swap2.measurable (hm1.prodMk hm2),
      hInd.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply swap2.measurable (.univ_pi hs)]
    have hpre : swap2 ⁻¹' (Set.univ.pi s) = s 0 ×ˢ s 1 := by
      ext ⟨u, v⟩; simp only [swap2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage,
        Set.mem_univ_pi, Set.mem_prod]
      exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> [exact h0; exact h1]⟩
    rw [hpre, Measure.prod_prod]; simp [Fin.prod_univ_two]
  have hcomb := (IsJointReflectionPositive.of_iIndepFun hZ_meas hZ_ind
    (fun j ↦ by fin_cases j <;> [exact hX; exact hY])).linearCombination ![a, b]
  simpa only [Z, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hcomb

/-- **Repaired Proposition `\label{lincomb}`** (product-space form): for reflection-positive
processes `X` on `(Ω₁, P₁)` and `Y` on `(Ω₂, P₂)`, `a * X + b * Y` is reflection positive on
`P₁.prod P₂`. -/
theorem IsReflectionPositive.linearCombination_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X : ℝ → Ω₁ → ℝ} {Y : ℝ → Ω₂ → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hY_meas : ∀ t, Measurable (Y t))
    (hX : IsReflectionPositive X P₁) (hY : IsReflectionPositive Y P₂) (a b : ℝ) :
    IsReflectionPositive (fun t (ω : Ω₁ × Ω₂) ↦ a * X t ω.1 + b * Y t ω.2) (P₁.prod P₂) := by
  have hcomb := (IsReflectionPositive.joint_prod hX hX_meas hY_meas hY).linearCombination ![a, b]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    Fin.isValue, one_ne_zero] using hcomb

/-- Euclidean invariance (`IsStationary` and `IsTimeSymmetric`) is preserved by linear combinations
of independent processes (line 812). -/
theorem IsEuclideanInvariant.linearCombination_of_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin d → ℝ → Ω → ℝ} (hY : ∀ j t, Measurable (Y j t))
    (hInd : iIndepFun (fun j ω t ↦ Y j t ω) P) (hE : ∀ j, IsEuclideanInvariant (Y j) P)
    (c : Fin d → ℝ) : IsEuclideanInvariant (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P :=
  (isJointEuclideanInvariant_of_iIndepFun hY hInd hE).linearCombination hY c

private lemma memLp_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `IsMQM` is preserved by finite linear combinations (without needing independence). -/
theorem IsMQM.linearCombination {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin d → ℝ → Ω → ℝ} (hM : ∀ j, IsMQM (Y j) P) (hP : IsProbabilityMeasure P)
    (c : Fin d → ℝ) : IsMQM (fun t ω ↦ ∑ j : Fin d, c j * Y j t ω) P := by
  refine ⟨hP, (fun t ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((hM j).2.1 t)),
    (fun t ↦ memLp_finset_sum Finset.univ fun j _ ↦ ((hM j).2.2.1 t).const_smul (c j)), ?_⟩
  intro s
  have hpt (t : ℝ) (ω : Ω) : (∑ j : Fin d, c j * Y j t ω - ∑ j : Fin d, c j * Y j s ω) ^ 2 ≤
      (d : ℝ) * ∑ j : Fin d, c j ^ 2 * (Y j t ω - Y j s ω) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d ↦ (1 : ℝ)) (fun j : Fin d ↦ c j * Y j t ω - c j * Y j s ω)
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans_eq (by congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  have htend : Tendsto (fun t ↦ (d : ℝ) * ∑ j : Fin d, c j ^ 2 * ∫ ω, (Y j t ω - Y j s ω) ^ 2 ∂P)
      (𝓝 s) (𝓝 0) := by
    rw [show (0 : ℝ) = (d : ℝ) * ∑ _j : Fin d, (0 : ℝ) by simp]
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
    simpa using tendsto_const_nhds.mul ((hM j).2.2.2 s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
  have hint_j (j : Fin d) : Integrable (fun ω ↦ c j ^ 2 * (Y j t ω - Y j s ω) ^ 2) P :=
    (((hM j).2.2.1 t).sub ((hM j).2.2.1 s)).integrable_sq.const_mul (c j ^ 2)
  have hint_lhs : Integrable (fun ω ↦
      (∑ j : Fin d, c j * Y j t ω - ∑ j : Fin d, c j * Y j s ω) ^ 2) P :=
    ((memLp_finset_sum Finset.univ fun j _ ↦ ((hM j).2.2.1 t).const_smul (c j)).sub
      (memLp_finset_sum Finset.univ fun j _ ↦ ((hM j).2.2.1 s).const_smul (c j))).integrable_sq
  calc ∫ ω, (∑ j : Fin d, c j * Y j t ω - ∑ j : Fin d, c j * Y j s ω) ^ 2 ∂P
      ≤ ∫ ω, (d : ℝ) * ∑ j : Fin d, c j ^ 2 * (Y j t ω - Y j s ω) ^ 2 ∂P :=
        integral_mono hint_lhs ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul _)
          (hpt t)
    _ = (d : ℝ) * ∑ j : Fin d, c j ^ 2 * ∫ ω, (Y j t ω - Y j s ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        exact congrArg ((d : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)

end JointReflectionPositivity
end Papers.arxiv_2504_05462
