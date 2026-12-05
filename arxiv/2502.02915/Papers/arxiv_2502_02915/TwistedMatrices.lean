module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2502_02915.EulerianCharacterization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Twisted Characters, Adjacency Matrices, Spectral Symmetry, and Trace Expansions

Primitive `t`-th roots of unity `rootOfUnity t` (`ε_t`), twisted homology characters `twistChar`
(`χ_γ`), plain and twisted vertex and edge adjacency matrices (`vertexAdjMatrix`,
`twistedVertexAdjMatrix`, `edgeAdjMatrix`, `twistedEdgeAdjMatrix`, `D:twist`), Hermitian reality of
`A_γ` eigenvalues, conjugate-pair symmetry of non-real eigenvalues of `W_{1,γ}`, and trace-power
expansions over circuits and closed walks (`L:circuit-counting`, `L:trace`).

## Main declarations

* `rootOfUnity`, `isPrimitiveRoot_rootOfUnity`, `rootPow`, `rootPow_zero`, `rootPow_add`,
  `rootPow_neg`, `rootPow_two`: primitive `t`-th root of unity `ε_t = exp(2πi / t)` and `ZMod t`
  exponentiation.
* `twistChar`, `twistChar_indep`, `twistChar_add_left`, `twistChar_add_right`,
  `twistChar_dartChain_rev`, `twistChar_walkAb_reverse`: twisted character `χ_γ(α) = ε_t^{⟨γ, α⟩}`.
* `vertexAdjMatrix`, `twistedVertexAdjMatrix`, `isHermitian_twistedVertexAdjMatrix`,
  `eigenvalues_twistedVertexAdjMatrix_mem_spectrum_real`: plain and twisted vertex adjacency
  matrices and reality of eigenvalues of `A_γ`.
* `FeedsInto`, `edgeAdjMatrix`, `twistedEdgeAdjMatrix`,
  `isSimilar_twistedEdgeAdjMatrix_conjTranspose`, `charpoly_twistedEdgeAdjMatrix_map_star`,
  `rootMultiplicity_star_charpoly_twistedEdgeAdjMatrix`: plain and twisted edge adjacency matrices
  and conjugate-pair root symmetry of `W_{1,γ}`.
* `trace_twistedVertexAdjMatrix_pow`, `trace_twistedEdgeAdjMatrix_pow`,
  `trace_vertexAdjMatrix_pow`, `trace_edgeAdjMatrix_pow`, `im_trace_twistedVertexAdjMatrix_pow`,
  `im_trace_twistedEdgeAdjMatrix_pow`: trace formulas `L:circuit-counting` and `L:trace`.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 2, line 169: `rootOfUnity`, `isPrimitiveRoot_rootOfUnity`.
* Section 2.2 (`\label{D:twist}` and line 233): `twistChar`, `vertexAdjMatrix`,
  `twistedVertexAdjMatrix`, `edgeAdjMatrix`, `twistedEdgeAdjMatrix`,
  `isHermitian_twistedVertexAdjMatrix`, `rootMultiplicity_star_charpoly_twistedEdgeAdjMatrix`.
* Section 3 (`\label{L:circuit-counting}` and `\label{L:trace}`): `trace_edgeAdjMatrix_pow`,
  `trace_vertexAdjMatrix_pow`, `trace_twistedEdgeAdjMatrix_pow`,
  `trace_twistedVertexAdjMatrix_pow`, `im_trace_twistedEdgeAdjMatrix_pow`,
  `im_trace_twistedVertexAdjMatrix_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix Polynomial TauCeti TauCeti.SerreGraph

/-! ### Primitive Roots of Unity and `ZMod t` Characters -/

/-- The standard primitive `t`-th root of unity `ε_t = exp(2πi / t)`. -/
noncomputable def rootOfUnity (t : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / t)

/-- Unfolding characterization of `rootOfUnity`. -/
theorem rootOfUnity_def (t : ℕ) :
    rootOfUnity t = Complex.exp (2 * Real.pi * Complex.I / t) := (rfl)

/-- For `t ≠ 0`, `rootOfUnity t` is a primitive `t`-th root of unity. -/
theorem isPrimitiveRoot_rootOfUnity {t : ℕ} (ht : t ≠ 0) :
    IsPrimitiveRoot (rootOfUnity t) t :=
  Complex.isPrimitiveRoot_exp t ht

private theorem rootOfUnity_pow_mod {t : ℕ} (ht : t ≠ 0) (k : ℕ) :
    rootOfUnity t ^ (k % t) = rootOfUnity t ^ k := by
  have h1 : rootOfUnity t ^ t = 1 := (isPrimitiveRoot_rootOfUnity ht).pow_eq_one
  conv_rhs => rw [← Nat.mod_add_div k t, pow_add, pow_mul, h1, one_pow, mul_one]

/-- Exponentiation `ε_t ^ a` for `a : ZMod t`. -/
noncomputable def rootPow (t : ℕ) (a : ZMod t) : ℂ :=
  rootOfUnity t ^ a.val

/-- Unfolding characterization of `rootPow`. -/
theorem rootPow_def (t : ℕ) (a : ZMod t) :
    rootPow t a = rootOfUnity t ^ a.val := (rfl)

@[simp]
theorem rootPow_zero (t : ℕ) : rootPow t 0 = 1 := by
  simp [rootPow_def]

theorem rootPow_add (t : ℕ) [NeZero t] (a b : ZMod t) :
    rootPow t (a + b) = rootPow t a * rootPow t b := by
  rw [rootPow_def, rootPow_def, rootPow_def, ZMod.val_add,
    rootOfUnity_pow_mod (NeZero.ne t), pow_add]

theorem rootPow_norm_eq_one (t : ℕ) (a : ZMod t) :
    ‖rootPow t a‖ = 1 := by
  rw [rootPow_def, norm_pow, rootOfUnity_def]
  have harg :
      (2 * Real.pi * Complex.I / (t : ℂ)) = ((2 * Real.pi / (t : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]

@[simp]
theorem rootPow_neg (t : ℕ) [NeZero t] (a : ZMod t) :
    rootPow t (-a) = star (rootPow t a) := by
  have hmul : rootPow t (-a) * rootPow t a = 1 := by
    rw [← rootPow_add, neg_add_cancel, rootPow_zero]
  have hstar : star (rootPow t a) * rootPow t a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', rootPow_norm_eq_one, Complex.ofReal_one, one_pow]
  have hne : rootPow t a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

theorem rootPow_sub (t : ℕ) [NeZero t] (a b : ZMod t) :
    rootPow t (a - b) = rootPow t a * star (rootPow t b) := by
  rw [sub_eq_add_neg, rootPow_add, rootPow_neg]

theorem rootPow_nsmul (t : ℕ) [NeZero t] (n : ℕ) (a : ZMod t) :
    rootPow t (n • a) = rootPow t a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, rootPow_add, ih, pow_succ]

theorem rootPow_natCast (t : ℕ) [NeZero t] (n : ℕ) :
    rootPow t (n : ZMod t) = rootOfUnity t ^ n := by
  rw [rootPow_def, ZMod.val_natCast, rootOfUnity_pow_mod (NeZero.ne t)]

@[simp]
theorem rootPow_two (a : ZMod 2) :
    rootPow 2 a = (-1 : ℂ) ^ a.val := by
  rw [rootPow_def, rootOfUnity_def]
  have h2 : (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h2, Complex.exp_pi_mul_I]

/-- The twisted homology character `χ_γ(α) = ε_t^{⟨γ, α⟩}` (`D:twist`). -/
noncomputable def twistChar (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    (γ α : Chain₁ Γ (ZMod t)) : ℂ :=
  rootPow t (chainPair Γ hO (ZMod t) γ α)

/-- Unfolding characterization of `twistChar`. -/
theorem twistChar_def (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    (γ α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t γ α = rootPow t (chainPair Γ hO (ZMod t) γ α) := (rfl)

/-- `twistChar` is independent of the chosen reference orientation `O`. -/
theorem twistChar_indep (Γ : SerreGraph) {O₁ O₂ : Set Γ.E}
    (hO₁ : Γ.IsOrientation O₁) (hO₂ : Γ.IsOrientation O₂)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    (γ α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO₁ t γ α = twistChar Γ hO₂ t γ α := by
  rw [twistChar_def, twistChar_def, chainPair_indep Γ hO₁ hO₂]

@[simp]
theorem twistChar_zero_left (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    (α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t 0 α = 1 := by
  simp [twistChar_def]

@[simp]
theorem twistChar_zero_right (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t γ 0 = 1 := by
  simp [twistChar_def]

theorem twistChar_add_left (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ₁ γ₂ α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t (γ₁ + γ₂) α = twistChar Γ hO t γ₁ α * twistChar Γ hO t γ₂ α := by
  rw [twistChar_def, twistChar_def, twistChar_def, ← rootPow_add]
  congr 1; simp [map_add]

theorem twistChar_add_right (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ α₁ α₂ : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t γ (α₁ + α₂) = twistChar Γ hO t γ α₁ * twistChar Γ hO t γ α₂ := by
  rw [twistChar_def, twistChar_def, twistChar_def, ← rootPow_add]
  congr 1; simp [map_add]

theorem twistChar_neg_left (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t (-γ) α = star (twistChar Γ hO t γ α) := by
  rw [twistChar_def, twistChar_def, ← rootPow_neg]
  congr 1; simp

theorem twistChar_neg_right (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t γ (-α) = star (twistChar Γ hO t γ α) := by
  rw [twistChar_def, twistChar_def, ← rootPow_neg]
  congr 1; simp

theorem twistChar_dartChain_rev (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) (d : Γ.E) :
    twistChar Γ hO t γ (dartChain Γ (ZMod t) (Γ.rev d)) =
      star (twistChar Γ hO t γ (dartChain Γ (ZMod t) d)) := by
  rw [dartChain_rev, twistChar_neg_right]

theorem twistChar_walkAb_reverse (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) {l : ℕ} (w : ClosedWalk Γ l) :
    twistChar Γ hO t γ (modCast Γ t (walkAb Γ w.reverse.toList)) =
      star (twistChar Γ hO t γ (modCast Γ t (walkAb Γ w.toList))) := by
  rw [walkAb_reverse, map_neg, twistChar_neg_right]

theorem twistChar_two (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] (γ α : Chain₁ Γ (ZMod 2)) :
    twistChar Γ hO 2 γ α = (-1 : ℂ) ^ (chainPair Γ hO (ZMod 2) γ α).val := by
  rw [twistChar_def, rootPow_two]

/-! ### Twisted Vertex and Edge Adjacency Matrices (`D:twist`) -/

/-- The vertex adjacency matrix `A` of `Γ`: `A u v` counts darts from `u` to `v`. -/
noncomputable def vertexAdjMatrix (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] :
    Matrix Γ.V Γ.V ℂ :=
  Matrix.of fun u v => ((Finset.univ.filter fun d : Γ.E => Γ.src d = u ∧ Γ.tgt d = v).card : ℂ)

/-- Entry formula for `vertexAdjMatrix`. -/
theorem vertexAdjMatrix_apply (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (u v : Γ.V) :
    vertexAdjMatrix Γ u v =
      ((Finset.univ.filter fun d : Γ.E => Γ.src d = u ∧ Γ.tgt d = v).card : ℂ) := (rfl)

/-- The twisted vertex adjacency matrix `A_γ` of `Γ` with respect to `γ` (`D:twist(i)`). -/
noncomputable def twistedVertexAdjMatrix (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) : Matrix Γ.V Γ.V ℂ :=
  Matrix.of fun u v =>
    ∑ d ∈ Finset.univ.filter (fun d : Γ.E => Γ.src d = u ∧ Γ.tgt d = v),
      twistChar Γ hO t γ (dartChain Γ (ZMod t) d)

/-- Entry formula for `twistedVertexAdjMatrix`. -/
theorem twistedVertexAdjMatrix_apply (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) (u v : Γ.V) :
    twistedVertexAdjMatrix Γ hO t γ u v =
      ∑ d ∈ Finset.univ.filter (fun d : Γ.E => Γ.src d = u ∧ Γ.tgt d = v),
        twistChar Γ hO t γ (dartChain Γ (ZMod t) d) := (rfl)

@[simp]
theorem twistedVertexAdjMatrix_zero (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] :
    twistedVertexAdjMatrix Γ hO t 0 = vertexAdjMatrix Γ := by
  ext u v
  simp [twistedVertexAdjMatrix_apply, vertexAdjMatrix_apply]

/-- Every twisted vertex adjacency matrix `A_γ` is Hermitian (`A_γᴴ = A_γ`). -/
theorem isHermitian_twistedVertexAdjMatrix (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) :
    (twistedVertexAdjMatrix Γ hO t γ).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, twistedVertexAdjMatrix_apply, star_sum]
  refine Finset.sum_bij (fun d _ => Γ.rev d)
    (fun d hd => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Γ.src_rev, Γ.tgt_rev] at hd ⊢
      exact ⟨hd.2, hd.1⟩)
    (fun _ _ _ _ h => Γ.rev_injective h)
    (fun d hd => ⟨Γ.rev d, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Γ.src_rev, Γ.tgt_rev] at hd ⊢
      exact ⟨hd.2, hd.1⟩, Γ.rev_rev d⟩)
    (fun d _ => (twistChar_dartChain_rev Γ hO t γ d).symm)

/-- All eigenvalues of `A_γ` are real (`spectrum ℝ A_γ`). -/
theorem eigenvalues_twistedVertexAdjMatrix_mem_spectrum_real (Γ : SerreGraph)
    [Fintype Γ.V] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) (v : Γ.V) :
    (isHermitian_twistedVertexAdjMatrix Γ hO t γ).eigenvalues v ∈
      spectrum ℝ (twistedVertexAdjMatrix Γ hO t γ) :=
  (isHermitian_twistedVertexAdjMatrix Γ hO t γ).eigenvalues_mem_spectrum_real v

/-- Directed edge feeding relation: dart `d₁` feeds into `d₂` when `d₂ ≠ Γ.rev d₁` and
`Γ.tgt d₁ = Γ.src d₂` (Section 2.2). -/
def FeedsInto (Γ : SerreGraph) (d₁ d₂ : Γ.E) : Prop :=
  d₂ ≠ Γ.rev d₁ ∧ Γ.tgt d₁ = Γ.src d₂

/-- Unfolding characterization of `FeedsInto`. -/
theorem feedsInto_def (Γ : SerreGraph) (d₁ d₂ : Γ.E) :
    FeedsInto Γ d₁ d₂ ↔ d₂ ≠ Γ.rev d₁ ∧ Γ.tgt d₁ = Γ.src d₂ := Iff.rfl

instance instDecidableRelFeedsInto (Γ : SerreGraph) [DecidableEq Γ.V] [DecidableEq Γ.E] :
    DecidableRel (FeedsInto Γ) :=
  fun d₁ d₂ => inferInstanceAs (Decidable (d₂ ≠ Γ.rev d₁ ∧ Γ.tgt d₁ = Γ.src d₂))

theorem feedsInto_rev_iff (Γ : SerreGraph) (d₁ d₂ : Γ.E) :
    FeedsInto Γ (Γ.rev d₂) (Γ.rev d₁) ↔ FeedsInto Γ d₁ d₂ := by
  simp only [feedsInto_def, Γ.tgt_rev, Γ.src_rev]
  refine and_congr ?_ eq_comm
  refine ⟨fun h heq => h (by rw [← heq, Γ.rev_rev]), fun h heq => h (by rw [heq, Γ.rev_rev])⟩

/-- The edge adjacency (Hashimoto) matrix `W_1` of `Γ`. -/
noncomputable def edgeAdjMatrix (Γ : SerreGraph) [DecidableEq Γ.V] [DecidableEq Γ.E] :
    Matrix Γ.E Γ.E ℂ :=
  Matrix.of fun d₁ d₂ => if FeedsInto Γ d₁ d₂ then 1 else 0

/-- Entry formula for `edgeAdjMatrix`. -/
theorem edgeAdjMatrix_apply (Γ : SerreGraph) [DecidableEq Γ.V] [DecidableEq Γ.E]
    (d₁ d₂ : Γ.E) :
    edgeAdjMatrix Γ d₁ d₂ = if FeedsInto Γ d₁ d₂ then 1 else 0 := (rfl)

/-- The twisted edge adjacency matrix `W_{1,γ}` of `Γ` with respect to `γ` (`D:twist(ii)`). -/
noncomputable def twistedEdgeAdjMatrix (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) : Matrix Γ.E Γ.E ℂ :=
  Matrix.of fun d₁ d₂ =>
    if FeedsInto Γ d₁ d₂ then twistChar Γ hO t γ (dartChain Γ (ZMod t) d₁) else 0

/-- Entry formula for `twistedEdgeAdjMatrix`. -/
theorem twistedEdgeAdjMatrix_apply (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) (d₁ d₂ : Γ.E) :
    twistedEdgeAdjMatrix Γ hO t γ d₁ d₂ =
      if FeedsInto Γ d₁ d₂ then twistChar Γ hO t γ (dartChain Γ (ZMod t) d₁) else 0 := (rfl)

@[simp]
theorem twistedEdgeAdjMatrix_zero (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] :
    twistedEdgeAdjMatrix Γ hO t 0 = edgeAdjMatrix Γ := by
  ext d₁ d₂
  simp [twistedEdgeAdjMatrix_apply, edgeAdjMatrix_apply]

/-- Explicit coordinate formula for `W_{1,γ}` when `d₁ ∈ O` (`D:twist(ii)`). -/
theorem twistedEdgeAdjMatrix_apply_of_mem (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) {d₁ : Γ.E} (hd₁ : d₁ ∈ O) (d₂ : Γ.E) :
    twistedEdgeAdjMatrix Γ hO t γ d₁ d₂ =
      if FeedsInto Γ d₁ d₂ then rootPow t (chainEquivFun Γ hO (ZMod t) γ ⟨d₁, hd₁⟩) else 0 := by
  classical
  rw [twistedEdgeAdjMatrix_apply]
  refine if_congr Iff.rfl ?_ rfl
  rw [twistChar_def, chainPair_apply, chainEquivFun_dartChain_of_mem Γ hO (ZMod t) hd₁]
  simp [Pi.single_apply]

/-- Explicit coordinate formula for `W_{1,γ}` when `d₁ ∉ O` (`D:twist(ii)`). -/
theorem twistedEdgeAdjMatrix_apply_of_notMem (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) {d₁ : Γ.E} (hd₁ : d₁ ∉ O) (d₂ : Γ.E) :
    twistedEdgeAdjMatrix Γ hO t γ d₁ d₂ =
      if FeedsInto Γ d₁ d₂ then
        rootPow t (-chainEquivFun Γ hO (ZMod t) γ
          ⟨Γ.rev d₁, (IsOrientation.mem_rev_iff Γ hO d₁).mpr hd₁⟩)
      else 0 := by
  classical
  rw [twistedEdgeAdjMatrix_apply]
  refine if_congr Iff.rfl ?_ rfl
  rw [twistChar_def, chainPair_apply, chainEquivFun_dartChain_of_notMem Γ hO (ZMod t) hd₁]
  simp [Pi.single_apply]

/-- The conjugate transpose `W_{1,γ}ᴴ` is similar to `W_{1,γ}` via `d ↦ χ_γ(d)⁻¹ • e_{Γ.rev d}`. -/
theorem isSimilar_twistedEdgeAdjMatrix_conjTranspose (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) :
    (twistedEdgeAdjMatrix Γ hO t γ).IsSimilar (twistedEdgeAdjMatrix Γ hO t γ)ᴴ := by
  rw [Matrix.isSimilar_iff]
  let w : Γ.E → ℂ := fun d => twistChar Γ hO t γ (dartChain Γ (ZMod t) d)
  have hw_mul : ∀ d : Γ.E, w (Γ.rev d) * w d = 1 := fun d => by
    dsimp only [w]
    rw [twistChar_dartChain_rev, Complex.star_def, Complex.conj_mul', twistChar_def,
      rootPow_norm_eq_one, Complex.ofReal_one, one_pow]
  let Pmat : Matrix Γ.E Γ.E ℂ := Matrix.of fun d₁ d₂ => if d₂ = Γ.rev d₁ then w d₁ else 0
  let Qmat : Matrix Γ.E Γ.E ℂ := Matrix.of fun d₁ d₂ => if d₂ = Γ.rev d₁ then w d₁ else 0
  have hPQ : Pmat * Qmat = 1 := by
    ext d₁ d₂
    simp only [Matrix.mul_apply, Pmat, Qmat, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.rev d₁)]
    · by_cases h : d₁ = d₂
      · subst d₂
        rw [one_apply_eq, ite_eq_left (Γ.rev_rev d₁).symm, ite_eq_left rfl, mul_comm, hw_mul]
      · have hne : d₂ ≠ Γ.rev (Γ.rev d₁) := by rwa [Γ.rev_rev, ne_comm]
        rw [one_apply_ne h, ite_eq_left rfl, ite_eq_right hne, mul_zero]
    · intro x _ hx; rw [ite_eq_right hx, zero_mul]
    · simp
  have hQP : Qmat * Pmat = 1 := by
    ext d₁ d₂
    simp only [Matrix.mul_apply, Pmat, Qmat, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.rev d₁)]
    · by_cases h : d₁ = d₂
      · subst d₂
        rw [one_apply_eq, ite_eq_left (Γ.rev_rev d₁).symm, ite_eq_left rfl, mul_comm, hw_mul]
      · have hne : d₂ ≠ Γ.rev (Γ.rev d₁) := by rwa [Γ.rev_rev, ne_comm]
        rw [one_apply_ne h, ite_eq_left rfl, ite_eq_right hne, mul_zero]
    · intro x _ hx; rw [ite_eq_right hx, zero_mul]
    · simp
  refine ⟨⟨Pmat, Qmat, hPQ, hQP⟩, ?_⟩
  ext d₁ d₂
  simp only [Matrix.mul_apply, Pmat, Qmat, Matrix.of_apply, conjTranspose_apply,
    twistedEdgeAdjMatrix_apply]
  have hinner : ∀ x : Γ.E,
      (∑ j : Γ.E, (if j = Γ.rev d₁ then w d₁ else 0) *
        if FeedsInto Γ j x then twistChar Γ hO t γ (dartChain Γ (ZMod t) j) else 0) =
        w d₁ *
          if FeedsInto Γ (Γ.rev d₁) x then
            twistChar Γ hO t γ (dartChain Γ (ZMod t) (Γ.rev d₁))
          else 0 := fun x => by
    rw [Finset.sum_eq_single (Γ.rev d₁)]
    · rw [ite_eq_left rfl]
    · intro j _ hj; rw [ite_eq_right hj, zero_mul]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Γ.rev d₂)]
  · rw [ite_eq_left (Γ.rev_rev d₂).symm]
    by_cases hf : FeedsInto Γ (Γ.rev d₁) (Γ.rev d₂)
    · have hf' : FeedsInto Γ d₂ d₁ := (feedsInto_rev_iff Γ d₂ d₁).mp hf
      rw [ite_eq_left hf, ite_eq_left hf']
      dsimp only [w]
      have h1 : twistChar Γ hO t γ (dartChain Γ (ZMod t) d₁) *
          twistChar Γ hO t γ (dartChain Γ (ZMod t) (Γ.rev d₁)) = 1 := by
        rw [mul_comm]; exact hw_mul d₁
      calc (twistChar Γ hO t γ (dartChain Γ (ZMod t) d₁) *
              twistChar Γ hO t γ (dartChain Γ (ZMod t) (Γ.rev d₁))) *
              twistChar Γ hO t γ (dartChain Γ (ZMod t) (Γ.rev d₂))
          = twistChar Γ hO t γ (dartChain Γ (ZMod t) (Γ.rev d₂)) := by rw [h1, one_mul]
        _ = star (twistChar Γ hO t γ (dartChain Γ (ZMod t) d₂)) :=
            twistChar_dartChain_rev Γ hO t γ d₂
    · have hf' : ¬FeedsInto Γ d₂ d₁ := fun h => hf ((feedsInto_rev_iff Γ d₂ d₁).mpr h)
      rw [ite_eq_right hf, ite_eq_right hf']; simp
  · intro x _ hx
    have hne : d₂ ≠ Γ.rev x := fun heq => hx (by rw [heq, Γ.rev_rev])
    rw [ite_eq_right hne, mul_zero]
  · simp

/-- The characteristic polynomial of `W_{1,γ}` is invariant under complex conjugation. -/
theorem charpoly_twistedEdgeAdjMatrix_map_star (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) :
    (twistedEdgeAdjMatrix Γ hO t γ).charpoly.map (starRingEnd ℂ) =
      (twistedEdgeAdjMatrix Γ hO t γ).charpoly := by
  have hsim := (isSimilar_twistedEdgeAdjMatrix_conjTranspose Γ hO t γ).charpoly_eq
  have hconjT : (twistedEdgeAdjMatrix Γ hO t γ)ᴴ =
      (twistedEdgeAdjMatrix Γ hO t γ)ᵀ.map (starRingEnd ℂ) := by
    ext i j; simp
  rw [hconjT, Matrix.charpoly_map, Matrix.charpoly_transpose] at hsim
  exact hsim.symm

private theorem rootMultiplicity_le_map_star (p : ℂ[X]) (z : ℂ) :
    p.rootMultiplicity z ≤ (p.map (starRingEnd ℂ)).rootMultiplicity (star z) := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hp' : p.map (starRingEnd ℂ) ≠ 0 := Polynomial.map_ne_zero hp
    rw [Polynomial.le_rootMultiplicity_iff hp']
    have hdvd : (X - C z) ^ p.rootMultiplicity z ∣ p := Polynomial.pow_rootMultiplicity_dvd p z
    have hmap_dvd := Polynomial.map_dvd (starRingEnd ℂ) hdvd
    simpa [Polynomial.map_pow, Polynomial.map_sub] using hmap_dvd

/-- Non-real eigenvalues of `W_{1,γ}` come in complex-conjugate pairs with equal multiplicity
(Section 2.2, line 233). -/
theorem rootMultiplicity_star_charpoly_twistedEdgeAdjMatrix (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) (z : ℂ) :
    (twistedEdgeAdjMatrix Γ hO t γ).charpoly.rootMultiplicity (star z) =
      (twistedEdgeAdjMatrix Γ hO t γ).charpoly.rootMultiplicity z := by
  have hmap := charpoly_twistedEdgeAdjMatrix_map_star Γ hO t γ
  refine le_antisymm ?_ ?_
  · have h1 := rootMultiplicity_le_map_star (twistedEdgeAdjMatrix Γ hO t γ).charpoly (star z)
    rw [hmap, star_star] at h1
    exact h1
  · have h2 := rootMultiplicity_le_map_star (twistedEdgeAdjMatrix Γ hO t γ).charpoly z
    rw [hmap] at h2
    exact h2

/-! ### Trace Expansions (`L:circuit-counting` and `L:trace`) -/

private theorem walkAb_ofFn (Γ : SerreGraph) [DecidableEq Γ.E] {l : ℕ} (f : Fin l → Γ.E) :
    walkAb Γ (List.ofFn f) = ∑ i : Fin l, dartChain Γ ℤ (f i) := by
  rw [walkAb_def, List.map_ofFn, List.sum_ofFn]; rfl

private theorem modCast_walkAb_ofFn (Γ : SerreGraph) [DecidableEq Γ.E] (t : ℕ) {l : ℕ}
    (f : Fin l → Γ.E) :
    modCast Γ t (walkAb Γ (List.ofFn f)) = ∑ i : Fin l, dartChain Γ (ZMod t) (f i) := by
  rw [walkAb_ofFn, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact modCast_dartChain Γ t (f i)

private theorem twistChar_sum_dartChain (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E]
    (γ : Chain₁ Γ (ZMod t)) {ι : Type*} (s : Finset ι) (f : ι → Γ.E) :
    twistChar Γ hO t γ (∑ i ∈ s, dartChain Γ (ZMod t) (f i)) =
      ∏ i ∈ s, twistChar Γ hO t γ (dartChain Γ (ZMod t) (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, twistChar_add_right, ih]

private theorem finRotate_val_eq {l : ℕ} (hl : 1 ≤ l) (i : Fin l) :
    (finRotate l i).1 = (i.1 + 1) % l := by
  rcases l with _ | n
  · omega
  · cases i using Fin.lastCases with
    | last => simp [finRotate, finAddFlip]
    | cast j =>
      simp only [finRotate, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
      have hj : (finAddFlip j.castSucc).1 = j.1 + 1 := by
        simp [finAddFlip, Fin.castSucc, Nat.add_comm]
      rw [hj, Nat.mod_eq_of_lt (by omega)]

/-- Trace of `A_γ ^ l` as a sum over closed walks of length `l` (`L:trace(b)`). -/
theorem trace_twistedVertexAdjMatrix_pow (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    ((twistedVertexAdjMatrix Γ hO t γ) ^ l).trace =
      ∑ w : ClosedWalk Γ l, twistChar Γ hO t γ (modCast Γ t (walkAb Γ w.toList)) := by
  rw [Matrix.trace_pow_eq_sum_prod _ (Nat.ne_of_gt hl)]
  simp only [twistedVertexAdjMatrix_apply]
  let P (p : Σ v : Fin l → Γ.V, ∀ i : Fin l, Γ.E) : Prop :=
    ∀ i : Fin l, Γ.src (p.2 i) = p.1 i ∧ Γ.tgt (p.2 i) = p.1 (finRotate l i)
  have hprod : ∀ v : Fin l → Γ.V,
      (∏ i : Fin l, ∑ d ∈ Finset.univ.filter
        (fun d : Γ.E => Γ.src d = v i ∧ Γ.tgt d = v (finRotate l i)),
        twistChar Γ hO t γ (dartChain Γ (ZMod t) d)) =
      ∑ f : ∀ i : Fin l, {d : Γ.E // Γ.src d = v i ∧ Γ.tgt d = v (finRotate l i)},
        ∏ i : Fin l, twistChar Γ hO t γ (dartChain Γ (ZMod t) (f i).1) := fun v => by
    have hsub : ∀ i : Fin l,
        (∑ d ∈ Finset.univ.filter
          (fun d : Γ.E => Γ.src d = v i ∧ Γ.tgt d = v (finRotate l i)),
          twistChar Γ hO t γ (dartChain Γ (ZMod t) d)) =
        ∑ d : {d : Γ.E // Γ.src d = v i ∧ Γ.tgt d = v (finRotate l i)},
          twistChar Γ hO t γ (dartChain Γ (ZMod t) d.1) := fun i =>
      Finset.sum_subtype _ (fun _ => by simp) _
    simp_rw [hsub]
    exact Fintype.prod_sum _
  simp_rw [hprod]
  rw [← Fintype.sum_sigma (fun q : Σ v : Fin l → Γ.V,
    ∀ i : Fin l, {d : Γ.E // Γ.src d = v i ∧ Γ.tgt d = v (finRotate l i)} =>
    ∏ i : Fin l, twistChar Γ hO t γ (dartChain Γ (ZMod t) (q.2 i).1))]
  let P' (p : (Fin l → Γ.V) × (Fin l → Γ.E)) : Prop :=
    ∀ i : Fin l, Γ.src (p.2 i) = p.1 i ∧ Γ.tgt (p.2 i) = p.1 (finRotate l i)
  let esig : (Σ v : Fin l → Γ.V,
      ∀ i : Fin l, {d : Γ.E // Γ.src d = v i ∧ Γ.tgt d = v (finRotate l i)}) ≃
      {p : (Fin l → Γ.V) × (Fin l → Γ.E) // P' p} :=
    { toFun := fun q => ⟨(q.1, fun i => (q.2 i).1), fun i => (q.2 i).2⟩
      invFun := fun p => ⟨p.1.1, fun i => ⟨p.1.2 i, p.2 i⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  refine (Equiv.sum_comp esig (fun q : {p : (Fin l → Γ.V) × (Fin l → Γ.E) // P' p} =>
    ∏ i : Fin l, twistChar Γ hO t γ (dartChain Γ (ZMod t) (q.1.2 i)))).trans ?_
  let e : {p : (Fin l → Γ.V) × (Fin l → Γ.E) // P' p} ≃ ClosedWalk Γ l :=
    { toFun := fun q =>
        { base := q.1.1 ⟨0, hl⟩
          darts := q.1.2
          src_zero := fun _ => (q.2 ⟨0, hl⟩).1
          tgt_last := fun _ => by
            have h1 := (q.2 ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩).2
            have hrot : finRotate l ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ = ⟨0, hl⟩ :=
              Fin.ext (by
                rw [finRotate_val_eq hl, show l - 1 + 1 = l by omega, Nat.mod_self])
            exact h1.trans (congrArg q.1.1 hrot)
          step := fun i hi => by
            have h1 := (q.2 ⟨i, Nat.lt_of_succ_lt hi⟩).2
            have h2 := (q.2 ⟨i + 1, hi⟩).1
            have hrot : finRotate l ⟨i, Nat.lt_of_succ_lt hi⟩ = ⟨i + 1, hi⟩ :=
              Fin.ext (by rw [finRotate_val_eq hl, Nat.mod_eq_of_lt hi])
            exact (h1.trans (congrArg q.1.1 hrot)).trans h2.symm }
      invFun := fun w =>
        ⟨(fun i => Γ.src (w.darts i), w.darts), fun i =>
          ⟨rfl, by
            by_cases hi : i.1 + 1 < l
            · have hrot : finRotate l i = ⟨i.1 + 1, hi⟩ :=
                Fin.ext (by rw [finRotate_val_eq hl, Nat.mod_eq_of_lt hi])
              rw [hrot]; exact w.step i.1 hi
            · have hi_eq : i = ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ :=
                Fin.ext (by dsimp; omega)
              have hrot : finRotate l i = ⟨0, hl⟩ :=
                Fin.ext (by
                  rw [finRotate_val_eq hl, show i.1 + 1 = l by omega, Nat.mod_self])
              rw [hrot, hi_eq]; exact (w.tgt_last hl).trans (w.src_zero hl).symm⟩⟩
      left_inv := fun q =>
        Subtype.ext (Prod.ext (funext fun i => (q.2 i).1) rfl)
      right_inv := fun w => ClosedWalk.ext (w.src_zero hl) rfl }
  refine (Finset.sum_congr rfl fun q _ => ?_).trans
    (Equiv.sum_comp e (fun w => twistChar Γ hO t γ (modCast Γ t (walkAb Γ w.toList))))
  change _ = twistChar Γ hO t γ (modCast Γ t (walkAb Γ (List.ofFn q.1.2)))
  rw [modCast_walkAb_ofFn, twistChar_sum_dartChain]

/-- Trace of `W_{1,γ} ^ l` as a sum over circuits of length `l` (`L:trace(a)`). -/
theorem trace_twistedEdgeAdjMatrix_pow (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    ((twistedEdgeAdjMatrix Γ hO t γ) ^ l).trace =
      ∑ c : Circuit Γ l, twistChar Γ hO t γ (modCast Γ t (walkAb Γ c.toList)) := by
  rw [Matrix.trace_pow_eq_sum_prod _ (Nat.ne_of_gt hl)]
  let P (f : Fin l → Γ.E) : Prop := ∀ i : Fin l, FeedsInto Γ (f i) (f (finRotate l i))
  have hprod : ∀ f : Fin l → Γ.E,
      (∏ i : Fin l, twistedEdgeAdjMatrix Γ hO t γ (f i) (f (finRotate l i))) =
        if P f then twistChar Γ hO t γ (modCast Γ t (walkAb Γ (List.ofFn f))) else 0 := by
    intro f
    by_cases hf : P f
    · rw [ite_eq_left hf, modCast_walkAb_ofFn, twistChar_sum_dartChain]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [twistedEdgeAdjMatrix_apply, ite_eq_left (hf i)]
    · rw [ite_eq_right hf]
      have hex : ∃ i : Fin l, ¬FeedsInto Γ (f i) (f (finRotate l i)) := by
        by_contra hall; exact hf fun i => by by_contra hi; exact hall ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [twistedEdgeAdjMatrix_apply, ite_eq_right hi]
  simp_rw [hprod]
  rw [← Finset.sum_filter]
  let e : {f : Fin l → Γ.E // P f} ≃ Circuit Γ l :=
    { toFun := fun q =>
        { base := Γ.src (q.1 ⟨0, hl⟩)
          darts := q.1
          pos_length := hl
          src_zero := fun _ => rfl
          tgt_last := fun _ => by
            have h1 := (q.2 ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩).2
            have hrot : finRotate l ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ = ⟨0, hl⟩ :=
              Fin.ext (by
                rw [finRotate_val_eq hl, show l - 1 + 1 = l by omega, Nat.mod_self])
            rwa [hrot] at h1
          step := fun i hi => by
            have h1 := (q.2 ⟨i, Nat.lt_of_succ_lt hi⟩).2
            have hrot : finRotate l ⟨i, Nat.lt_of_succ_lt hi⟩ = ⟨i + 1, hi⟩ :=
              Fin.ext (by rw [finRotate_val_eq hl, Nat.mod_eq_of_lt hi])
            rwa [hrot] at h1
          no_backtrack := fun i hi => by
            have h1 := (q.2 ⟨i, Nat.lt_of_succ_lt hi⟩).1
            have hrot : finRotate l ⟨i, Nat.lt_of_succ_lt hi⟩ = ⟨i + 1, hi⟩ :=
              Fin.ext (by rw [finRotate_val_eq hl, Nat.mod_eq_of_lt hi])
            rwa [hrot] at h1
          no_tail := by
            have h1 := (q.2 ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩).1
            have hrot : finRotate l ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ = ⟨0, hl⟩ :=
              Fin.ext (by
                rw [finRotate_val_eq hl, show l - 1 + 1 = l by omega, Nat.mod_self])
            rwa [hrot] at h1 }
      invFun := fun c =>
        ⟨c.darts, fun i => by
          by_cases hi : i.1 + 1 < l
          · have hrot : finRotate l i = ⟨i.1 + 1, hi⟩ :=
              Fin.ext (by rw [finRotate_val_eq hl, Nat.mod_eq_of_lt hi])
            rw [hrot]; exact ⟨c.no_backtrack i.1 hi, c.step i.1 hi⟩
          · have hi_eq : i = ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ :=
              Fin.ext (by dsimp; omega)
            have hrot : finRotate l i = ⟨0, hl⟩ :=
              Fin.ext (by
                rw [finRotate_val_eq hl, show i.1 + 1 = l by omega, Nat.mod_self])
            rw [hrot, hi_eq]
            exact ⟨c.no_tail, (c.tgt_last hl).trans (c.src_zero hl).symm⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Circuit.ext rfl }
  refine Finset.sum_bij (fun f hf => e ⟨f, (Finset.mem_filter.mp hf).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext_iff.mp (e.injective h))
    (fun c _ => ⟨(e.symm c).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm c).2⟩,
      e.apply_symm_apply c⟩)
    (fun _ _ => rfl)

/-- `L:circuit-counting (b)`: `trace(A^l) = |C~_l|` for `1 ≤ l`. -/
theorem trace_vertexAdjMatrix_pow (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {l : ℕ} (hl : 1 ≤ l) :
    ((vertexAdjMatrix Γ) ^ l).trace = (Fintype.card (ClosedWalk Γ l) : ℂ) := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  classical
  rw [← twistedVertexAdjMatrix_zero Γ hO 2, trace_twistedVertexAdjMatrix_pow Γ hO 2 0 hl]
  simp

/-- `L:circuit-counting (a)`: `trace(W_1^l) = |C_l|` for `1 ≤ l`. -/
theorem trace_edgeAdjMatrix_pow (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {l : ℕ} (hl : 1 ≤ l) :
    ((edgeAdjMatrix Γ) ^ l).trace = (Fintype.card (Circuit Γ l) : ℂ) := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  classical
  rw [← twistedEdgeAdjMatrix_zero Γ hO 2, trace_twistedEdgeAdjMatrix_pow Γ hO 2 0 hl]
  simp

/-- Spectrum power sum `trace(M^l) = ∑_{λ ∈ spec M} λ^l` for complex matrices. -/
theorem trace_pow_eq_sum_roots_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (l : ℕ) :
    (M ^ l).trace = (M.charpoly.roots.map (· ^ l)).sum := by
  have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits M.charpoly)
    (Polynomial.X ^ l : ℂ[X])
  simpa using h

/-- `L:trace (b)` reality: `trace(A_γ^l)` has zero imaginary part for `1 ≤ l`. -/
theorem im_trace_twistedVertexAdjMatrix_pow (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    ((twistedVertexAdjMatrix Γ hO t γ ^ l).trace).im = 0 := by
  have hconj : star ((twistedVertexAdjMatrix Γ hO t γ ^ l).trace) =
      (twistedVertexAdjMatrix Γ hO t γ ^ l).trace := by
    rw [trace_twistedVertexAdjMatrix_pow Γ hO t γ hl, star_sum]
    refine Finset.sum_bij (fun w _ => w.reverse)
      (fun _ _ => Finset.mem_univ _)
      (fun w₁ _ w₂ _ h => by rw [← w₁.reverse_reverse, ← w₂.reverse_reverse, h])
      (fun w _ => ⟨w.reverse, Finset.mem_univ _, w.reverse_reverse⟩)
      (fun w _ => (twistChar_walkAb_reverse Γ hO t γ w).symm)
  exact Complex.conj_eq_iff_im.mp hconj

/-- `L:trace (a)` reality: `trace(W_{1,γ}^l)` has zero imaginary part for `1 ≤ l`. -/
theorem im_trace_twistedEdgeAdjMatrix_pow (Γ : SerreGraph) [Finite Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    ((twistedEdgeAdjMatrix Γ hO t γ ^ l).trace).im = 0 := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  have hconj : star ((twistedEdgeAdjMatrix Γ hO t γ ^ l).trace) =
      (twistedEdgeAdjMatrix Γ hO t γ ^ l).trace := by
    rw [trace_twistedEdgeAdjMatrix_pow Γ hO t γ hl, star_sum]
    refine Finset.sum_bij (fun c _ => c.reverse)
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ _ c₂ _ h => by rw [← c₁.reverse_reverse, ← c₂.reverse_reverse, h])
      (fun c _ => ⟨c.reverse, Finset.mem_univ _, c.reverse_reverse⟩)
      (fun c _ => by
        change star (twistChar Γ hO t γ (modCast Γ t (walkAb Γ c.toClosedWalk.toList))) =
          twistChar Γ hO t γ (modCast Γ t (walkAb Γ c.reverse.toClosedWalk.toList))
        rw [Circuit.reverse_toClosedWalk]
        exact (twistChar_walkAb_reverse Γ hO t γ c.toClosedWalk).symm)
  exact Complex.conj_eq_iff_im.mp hconj

end Papers.arxiv_2502_02915
