module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan
   Hsieh, "Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)",
   arXiv:2510.13717v1, https://arxiv.org/abs/2510.13717v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13717.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.FieldTheory.Finite.Trace

/-!
# Trace-Orthogonal Duality on Grassmannians

This module develops trace-orthogonal complements and Grassmannian duality over field extensions
$E / F$ for `arXiv:2510.13717` under standard Lean axioms, providing the algebraic bridge between
$\mathrm{Gr}_F(k, E)$ and $\mathrm{Gr}_F(n - k, E)$ (in particular between $G_q(3, 5)$ and
$G_q(2, 5)$).

## Main declarations

* `Papers.«arxiv-2510.13717».traceOrthogonal`: trace-orthogonal complement $W^\perp$ of an
  $F$-subspace $W \le E$ with respect to `Algebra.traceForm F E`, with scaling equivariance
  `traceOrthogonal_scaleSubspace`, involution `traceOrthogonal_traceOrthogonal`, and dimension
  formula `finrank_traceOrthogonal`.
* `Papers.«arxiv-2510.13717».traceDualGrassmannian`: canonical equivalence
  $\mathrm{Gr}_F(k, E) \simeq \mathrm{Gr}_F(n - k, E)$ induced by `traceOrthogonal`, equivariant
  under $E^\times$ and $\Gamma = E^\times / F^\times$ scaling up to inversion.
* `Papers.«arxiv-2510.13717».traceDualOfAdd`: cast-free Grassmannian duality equivalence
  $\mathrm{Gr}_F(k, E) \simeq \mathrm{Gr}_F(l, E)$ whenever $k + l = [E : F]$.
* `Papers.«arxiv-2510.13717».traceDualThreeToTwo`: finite-field specialization
  $\mathrm{Gr}_F(3, E) \simeq \mathrm{Gr}_F(2, E)$ for $[E : F] = 5$, together with trace-power
  criteria for explicit computations over finite fields.

## Source correspondence

* Abstract, Section 1, Section 4, and Additional Remark ($G_q(2, 5)$ vs. $G_q(3, 5)$ Grassmannian
  duality) of `arXiv:2510.13717`.
-/

public section

namespace Papers.arxiv_2510_13717

section TraceOrthogonalGeneral

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Trace-orthogonal complement $W^\perp = \{x \in E : \forall w \in W,\, \mathrm{Tr}_{E/F}(wx)
= 0\}$ of an $F$-subspace $W \le E$. -/
noncomputable def traceOrthogonal (W : Submodule F E) : Submodule F E :=
  (Algebra.traceForm F E).orthogonal W

/-- Unfolding characterization of `traceOrthogonal`. -/
theorem traceOrthogonal_def (W : Submodule F E) :
    traceOrthogonal F E W = (Algebra.traceForm F E).orthogonal W := by rfl

/-- Membership characterization for `traceOrthogonal`. -/
@[simp]
theorem mem_traceOrthogonal_iff {W : Submodule F E} {x : E} :
    x ∈ traceOrthogonal F E W ↔ ∀ w ∈ W, Algebra.trace F E (w * x) = 0 := by
  rw [traceOrthogonal_def, LinearMap.BilinForm.mem_orthogonal_iff]
  simp only [Algebra.traceForm_apply]

/-- The trace-orthogonal complement of $\bot$ is $\top$. -/
@[simp]
theorem traceOrthogonal_bot : traceOrthogonal F E ⊥ = ⊤ := by
  rw [traceOrthogonal_def, LinearMap.BilinForm.orthogonal_bot]

/-- Trace orthogonality reverses subspace inclusion. -/
theorem traceOrthogonal_antitone {W₁ W₂ : Submodule F E} (h : W₁ ≤ W₂) :
    traceOrthogonal F E W₂ ≤ traceOrthogonal F E W₁ :=
  LinearMap.BilinForm.orthogonal_le h

/-- Every $F$-subspace is contained in its double trace-orthogonal complement. -/
theorem le_traceOrthogonal_traceOrthogonal (W : Submodule F E) :
    W ≤ traceOrthogonal F E (traceOrthogonal F E W) :=
  LinearMap.BilinForm.le_orthogonal_orthogonal
    (LinearMap.BilinForm.IsSymm.isRefl (Algebra.traceForm_isSymm F))

/-- Symmetry of subspace orthogonality under `traceOrthogonal`. -/
theorem le_traceOrthogonal_comm {U W : Submodule F E} :
    U ≤ traceOrthogonal F E W ↔ W ≤ traceOrthogonal F E U := by
  constructor
  · intro h w hw
    rw [mem_traceOrthogonal_iff]
    intro u hu
    rw [mul_comm]
    exact (mem_traceOrthogonal_iff F E).mp (h hu) w hw
  · intro h u hu
    rw [mem_traceOrthogonal_iff]
    intro w hw
    rw [mul_comm]
    exact (mem_traceOrthogonal_iff F E).mp (h hw) u hu

/-- Membership in `traceOrthogonal` of a span reduces to orthogonality against the spanning
set. -/
theorem mem_traceOrthogonal_span_iff {s : Set E} {x : E} :
    x ∈ traceOrthogonal F E (Submodule.span F s) ↔ ∀ w ∈ s, Algebra.trace F E (w * x) = 0 := by
  rw [mem_traceOrthogonal_iff]
  constructor
  · intro h w hw
    exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y z _ _ hy hz => simp [add_mul, map_add, hy, hz]
    | smul a y _ hy => simp [map_smul, hy]

/-- Membership in `traceOrthogonal` of a two-generator span. -/
theorem mem_traceOrthogonal_span_pair_iff {v w x : E} :
    x ∈ traceOrthogonal F E (Submodule.span F {v, w}) ↔
      Algebra.trace F E (v * x) = 0 ∧ Algebra.trace F E (w * x) = 0 := by
  rw [mem_traceOrthogonal_span_iff]
  simp

/-- Trace-orthogonal complement turns joins of subspaces into intersections. -/
theorem traceOrthogonal_sup (W₁ W₂ : Submodule F E) :
    traceOrthogonal F E (W₁ ⊔ W₂) = traceOrthogonal F E W₁ ⊓ traceOrthogonal F E W₂ := by
  ext x
  simp only [Submodule.mem_inf, mem_traceOrthogonal_iff]
  constructor
  · intro h
    exact ⟨fun w hw ↦ h w (Submodule.mem_sup_left hw),
      fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h₁, h₂⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    simp [add_mul, map_add, h₁ w₁ hw₁, h₂ w₂ hw₂]

/-- Scaling a subspace by $u \in E^\times$ scales its trace-orthogonal complement by $u^{-1}$. -/
theorem traceOrthogonal_scaleSubspace (u : Eˣ) (W : Submodule F E) :
    traceOrthogonal F E (scaleSubspace F E u W) =
      scaleSubspace F E u⁻¹ (traceOrthogonal F E W) := by
  ext x
  rw [mem_traceOrthogonal_iff, mem_scaleSubspace_iff, inv_inv, mem_traceOrthogonal_iff]
  constructor
  · intro h w hw
    have hmul : (u : E) * w ∈ scaleSubspace F E u W := by
      rw [mem_scaleSubspace_iff]
      simpa [← mul_assoc] using hw
    have htr := h ((u : E) * w) hmul
    rwa [show (u : E) * w * x = w * ((u : E) * x) by ring] at htr
  · intro h y hy
    rw [mem_scaleSubspace_iff] at hy
    have htr := h ((u⁻¹ : Eˣ).1 * y) hy
    have hxy : y * x = (u⁻¹ : Eˣ).1 * y * ((u : E) * x) := by
      calc y * x = ((u⁻¹ : Eˣ).1 * (u : E)) * (y * x) := by simp
        _ = (u⁻¹ : Eˣ).1 * y * ((u : E) * x) := by ring
    rwa [hxy]

/-- Membership criterion for the trace-orthogonal complement of a scaled subspace. -/
theorem mem_traceOrthogonal_scaleSubspace_iff (u : Eˣ) (W : Submodule F E) (x : E) :
    x ∈ traceOrthogonal F E (scaleSubspace F E u W) ↔ (u : E) * x ∈ traceOrthogonal F E W := by
  rw [traceOrthogonal_scaleSubspace, mem_scaleSubspace_iff, inv_inv]

private lemma finrank_span_pair' {u v : E} (hli : LinearIndependent F ![u, v]) :
    Module.finrank F (Submodule.span F {u, v}) = 2 := by
  have hrange : Set.range ![u, v] = {u, v} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

end TraceOrthogonalGeneral

section TraceOrthogonalSeparable

variable (F E : Type*) [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- For a finite separable extension $E / F$, the trace-orthogonal complement of $\top$ is
$\bot$. -/
@[simp]
theorem traceOrthogonal_top : traceOrthogonal F E ⊤ = ⊥ := by
  rw [traceOrthogonal_def]
  exact LinearMap.BilinForm.orthogonal_top_eq_bot (traceForm_nondegenerate F E)

/-- For a finite separable extension $E / F$, `traceOrthogonal` is an involution on
subspaces. -/
@[simp]
theorem traceOrthogonal_traceOrthogonal (W : Submodule F E) :
    traceOrthogonal F E (traceOrthogonal F E W) = W := by
  rw [traceOrthogonal_def]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (traceForm_nondegenerate F E)
    (LinearMap.BilinForm.IsSymm.isRefl (Algebra.traceForm_isSymm F)) W

/-- Dimension formula for the trace-orthogonal complement:
$\dim_F W^\perp = [E : F] - \dim_F W$. -/
theorem finrank_traceOrthogonal (W : Submodule F E) :
    Module.finrank F (traceOrthogonal F E W) = Module.finrank F E - Module.finrank F W := by
  rw [traceOrthogonal_def]
  exact LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate F E) W

/-- Sum of dimensions of a subspace and its trace-orthogonal complement:
$\dim_F W + \dim_F W^\perp = [E : F]$. -/
theorem finrank_add_finrank_traceOrthogonal (W : Submodule F E) :
    Module.finrank F W + Module.finrank F (traceOrthogonal F E W) = Module.finrank F E := by
  have hle : Module.finrank F W ≤ Module.finrank F E := Submodule.finrank_le W
  rw [finrank_traceOrthogonal]
  omega

/-- Injectivity of `traceOrthogonal` on subspaces of $E$. -/
theorem traceOrthogonal_injective : Function.Injective (traceOrthogonal F E) :=
  Function.Involutive.injective (traceOrthogonal_traceOrthogonal F E)

/-- Surjectivity of `traceOrthogonal` on subspaces of $E$. -/
theorem traceOrthogonal_surjective : Function.Surjective (traceOrthogonal F E) :=
  Function.Involutive.surjective (traceOrthogonal_traceOrthogonal F E)

/-- Equality of trace-orthogonal complements is equivalent to equality of subspaces. -/
@[simp]
theorem traceOrthogonal_inj {W₁ W₂ : Submodule F E} :
    traceOrthogonal F E W₁ = traceOrthogonal F E W₂ ↔ W₁ = W₂ :=
  (traceOrthogonal_injective F E).eq_iff

/-- Inclusion of trace-orthogonal complements reverses subspace inclusion iff. -/
@[simp]
theorem traceOrthogonal_le_traceOrthogonal_iff {W₁ W₂ : Submodule F E} :
    traceOrthogonal F E W₂ ≤ traceOrthogonal F E W₁ ↔ W₁ ≤ W₂ := by
  constructor
  · intro h
    simpa only [traceOrthogonal_traceOrthogonal] using traceOrthogonal_antitone F E h
  · exact traceOrthogonal_antitone F E

/-- Trace-orthogonal complement turns intersections of subspaces into joins. -/
theorem traceOrthogonal_inf (W₁ W₂ : Submodule F E) :
    traceOrthogonal F E (W₁ ⊓ W₂) = traceOrthogonal F E W₁ ⊔ traceOrthogonal F E W₂ := by
  apply traceOrthogonal_injective F E
  rw [traceOrthogonal_traceOrthogonal, traceOrthogonal_sup,
    traceOrthogonal_traceOrthogonal, traceOrthogonal_traceOrthogonal]

/-- A subspace contained in $W^\perp$ with complementary dimension equals $W^\perp$. -/
theorem eq_traceOrthogonal_of_le_of_finrank {U W : Submodule F E}
    (hle : U ≤ traceOrthogonal F E W)
    (hdim : Module.finrank F U + Module.finrank F W = Module.finrank F E) :
    U = traceOrthogonal F E W := by
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_traceOrthogonal]
  omega

/-- Two linearly independent elements of $W^\perp$ span $W^\perp$ whenever $W$ has codimension
$2$. -/
theorem traceOrthogonal_eq_span_pair {W : Submodule F E}
    (hdim : Module.finrank F W + 2 = Module.finrank F E) {u v : E}
    (hli : LinearIndependent F ![u, v])
    (hu : u ∈ traceOrthogonal F E W) (hv : v ∈ traceOrthogonal F E W) :
    traceOrthogonal F E W = Submodule.span F {u, v} := by
  have hle : Submodule.span F {u, v} ≤ traceOrthogonal F E W := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact hu
    · exact hv
  have hfin : Module.finrank F (Submodule.span F {u, v}) + Module.finrank F W =
      Module.finrank F E := by
    rw [finrank_span_pair' F E hli]
    omega
  exact (eq_traceOrthogonal_of_le_of_finrank F E hle hfin).symm

end TraceOrthogonalSeparable

section GrassmannianTraceDuality

variable (F E : Type*) [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- Trace-duality equivalence $\mathrm{Gr}_F(k, E) \simeq \mathrm{Gr}_F([E : F] - k, E)$ for
$k \le [E : F]$. -/
noncomputable def traceDualGrassmannian {k : ℕ} (hk : k ≤ Module.finrank F E) :
    Grassmannian F k E ≃ Grassmannian F (Module.finrank F E - k) E where
  toFun W :=
    have : FiniteDimensional F (traceOrthogonal F E W.submodule) := inferInstance
    mkGrassmannian F E (traceOrthogonal F E W.submodule) (by
      rw [finrank_traceOrthogonal, W.finrank_submodule])
  invFun U :=
    have : FiniteDimensional F (traceOrthogonal F E U.submodule) := inferInstance
    mkGrassmannian F E (traceOrthogonal F E U.submodule) (by
      rw [finrank_traceOrthogonal, U.finrank_submodule]
      exact Nat.sub_sub_self hk)
  left_inv W := by
    apply Grassmannian.ext
    simp
  right_inv U := by
    apply Grassmannian.ext
    simp

/-- Underlying submodule of `traceDualGrassmannian`. -/
@[simp]
theorem submodule_traceDualGrassmannian {k : ℕ} (hk : k ≤ Module.finrank F E)
    (W : Grassmannian F k E) :
    (traceDualGrassmannian F E hk W).submodule = traceOrthogonal F E W.submodule :=
  submodule_mkGrassmannian F E _ _

/-- Underlying submodule of `(traceDualGrassmannian F E hk).symm`. -/
@[simp]
theorem traceDualGrassmannian_symm_submodule {k : ℕ} (hk : k ≤ Module.finrank F E)
    (U : Grassmannian F (Module.finrank F E - k) E) :
    ((traceDualGrassmannian F E hk).symm U).submodule = traceOrthogonal F E U.submodule :=
  submodule_mkGrassmannian F E _ _

/-- Applying `traceDualGrassmannian` twice recovers the original underlying submodule. -/
theorem traceDualGrassmannian_involutive {k : ℕ} (hk : k ≤ Module.finrank F E)
    (hnk : Module.finrank F E - k ≤ Module.finrank F E) (W : Grassmannian F k E) :
    (traceDualGrassmannian F E hnk (traceDualGrassmannian F E hk W)).submodule =
      W.submodule := by
  simp

/-- Equivariance of `traceDualGrassmannian` under $E^\times$-scaling. -/
theorem traceDualGrassmannian_scaleGrassmannian {k : ℕ} (hk : k ≤ Module.finrank F E)
    (u : Eˣ) (W : Grassmannian F k E) :
    traceDualGrassmannian F E hk (scaleGrassmannian F E u W) =
      scaleGrassmannian F E u⁻¹ (traceDualGrassmannian F E hk W) := by
  apply Grassmannian.ext
  rw [submodule_traceDualGrassmannian, submodule_scaleGrassmannian,
    submodule_scaleGrassmannian, submodule_traceDualGrassmannian,
    traceOrthogonal_scaleSubspace]

/-- Equivariance of `traceDualGrassmannian` under $\Gamma$-scaling. -/
theorem traceDualGrassmannian_gammaScaleGrassmannian {k : ℕ} (hk : k ≤ Module.finrank F E)
    (g : GammaGroup F E) (W : Grassmannian F k E) :
    traceDualGrassmannian F E hk (gammaScaleGrassmannian F E g W) =
      gammaScaleGrassmannian F E g⁻¹ (traceDualGrassmannian F E hk W) := by
  induction g using gammaGroup_induction_on with | h u =>
  rw [← map_inv, gammaScaleGrassmannian_mk, gammaScaleGrassmannian_mk]
  exact traceDualGrassmannian_scaleGrassmannian F E hk u W

/-- Explicit $2$-plane span description of `traceDualGrassmannian` when $[E : F] - k = 2$. -/
theorem traceDualGrassmannian_eq_spanPair {k : ℕ} (hk : k ≤ Module.finrank F E)
    (hdim : Module.finrank F E - k = 2) (W : Grassmannian F k E) {u v : E}
    (hli : LinearIndependent F ![u, v])
    (hu : u ∈ traceOrthogonal F E W.submodule)
    (hv : v ∈ traceOrthogonal F E W.submodule) :
    (traceDualGrassmannian F E hk W).submodule = Submodule.span F {u, v} := by
  rw [submodule_traceDualGrassmannian]
  apply traceOrthogonal_eq_span_pair F E
  · rw [W.finrank_submodule]
    omega
  · exact hli
  · exact hu
  · exact hv

/-- Cast-free trace-duality equivalence $\mathrm{Gr}_F(k, E) \simeq \mathrm{Gr}_F(l, E)$ when
$k + l = [E : F]$. -/
noncomputable def traceDualOfAdd {k l : ℕ} (hkl : k + l = Module.finrank F E) :
    Grassmannian F k E ≃ Grassmannian F l E where
  toFun W :=
    have : FiniteDimensional F (traceOrthogonal F E W.submodule) := inferInstance
    mkGrassmannian F E (traceOrthogonal F E W.submodule) (by
      rw [finrank_traceOrthogonal, W.finrank_submodule]
      omega)
  invFun U :=
    have : FiniteDimensional F (traceOrthogonal F E U.submodule) := inferInstance
    mkGrassmannian F E (traceOrthogonal F E U.submodule) (by
      rw [finrank_traceOrthogonal, U.finrank_submodule]
      omega)
  left_inv W := by
    apply Grassmannian.ext
    simp
  right_inv U := by
    apply Grassmannian.ext
    simp

/-- Underlying submodule of `traceDualOfAdd`. -/
@[simp]
theorem submodule_traceDualOfAdd {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (W : Grassmannian F k E) :
    (traceDualOfAdd F E hkl W).submodule = traceOrthogonal F E W.submodule :=
  submodule_mkGrassmannian F E _ _

/-- Underlying submodule of `(traceDualOfAdd F E hkl).symm`. -/
@[simp]
theorem traceDualOfAdd_symm_submodule {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (U : Grassmannian F l E) :
    ((traceDualOfAdd F E hkl).symm U).submodule = traceOrthogonal F E U.submodule :=
  submodule_mkGrassmannian F E _ _

/-- Symmetry of `traceDualOfAdd`: the inverse equivalence agrees with `traceDualOfAdd` for the
swapped sum identity. -/
theorem traceDualOfAdd_symm_apply {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (hlk : l + k = Module.finrank F E) (U : Grassmannian F l E) :
    (traceDualOfAdd F E hkl).symm U = traceDualOfAdd F E hlk U :=
  Grassmannian.ext (by simp)

/-- Composition of `traceDualOfAdd` with its dual counterpart is the identity on
`Grassmannian F k E`. -/
@[simp]
theorem traceDualOfAdd_comp_eq {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (hlk : l + k = Module.finrank F E) (W : Grassmannian F k E) :
    traceDualOfAdd F E hlk (traceDualOfAdd F E hkl W) = W := by
  apply Grassmannian.ext
  simp

/-- Equivariance of `traceDualOfAdd` under $E^\times$-scaling. -/
theorem traceDualOfAdd_scaleGrassmannian {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (u : Eˣ) (W : Grassmannian F k E) :
    traceDualOfAdd F E hkl (scaleGrassmannian F E u W) =
      scaleGrassmannian F E u⁻¹ (traceDualOfAdd F E hkl W) := by
  apply Grassmannian.ext
  rw [submodule_traceDualOfAdd, submodule_scaleGrassmannian,
    submodule_scaleGrassmannian, submodule_traceDualOfAdd, traceOrthogonal_scaleSubspace]

/-- Equivariance of `traceDualOfAdd` under $\Gamma$-scaling. -/
theorem traceDualOfAdd_gammaScaleGrassmannian {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (g : GammaGroup F E) (W : Grassmannian F k E) :
    traceDualOfAdd F E hkl (gammaScaleGrassmannian F E g W) =
      gammaScaleGrassmannian F E g⁻¹ (traceDualOfAdd F E hkl W) := by
  induction g using gammaGroup_induction_on with | h u =>
  rw [← map_inv, gammaScaleGrassmannian_mk, gammaScaleGrassmannian_mk]
  exact traceDualOfAdd_scaleGrassmannian F E hkl u W

/-- Characterization of equality with `traceDualOfAdd F E hkl W` by pairwise trace
vanishing. -/
theorem eq_traceDualOfAdd_iff {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (W : Grassmannian F k E) (U : Grassmannian F l E) :
    U = traceDualOfAdd F E hkl W ↔
      ∀ u ∈ U.submodule, ∀ w ∈ W.submodule, Algebra.trace F E (w * u) = 0 := by
  constructor
  · rintro rfl u hu w hw
    rw [submodule_traceDualOfAdd, mem_traceOrthogonal_iff] at hu
    exact hu w hw
  · intro h
    apply Grassmannian.ext
    rw [submodule_traceDualOfAdd]
    apply eq_traceOrthogonal_of_le_of_finrank
    · intro u hu
      rw [mem_traceOrthogonal_iff]
      exact h u hu
    · rw [U.finrank_submodule, W.finrank_submodule]
      omega

/-- Explicit $2$-plane span description of `traceDualOfAdd` when $k + 2 = [E : F]$. -/
theorem traceDualOfAdd_eq_spanPair {k : ℕ} (hk2 : k + 2 = Module.finrank F E)
    (W : Grassmannian F k E) {u v : E} (hli : LinearIndependent F ![u, v])
    (hu : u ∈ traceOrthogonal F E W.submodule)
    (hv : v ∈ traceOrthogonal F E W.submodule) :
    (traceDualOfAdd F E hk2 W).submodule = Submodule.span F {u, v} := by
  rw [submodule_traceDualOfAdd]
  apply traceOrthogonal_eq_span_pair F E
  · rw [W.finrank_submodule]
    exact hk2
  · exact hli
  · exact hu
  · exact hv

end GrassmannianTraceDuality

section FiniteFieldTraceDual

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]

/-- Explicit trace-zero polynomial criterion over a finite extension $E / F$:
$\mathrm{Tr}_{E/F}(x) = 0 \iff \sum_{i = 0}^{n - 1} x^{q^i} = 0$. -/
theorem trace_eq_zero_iff_sum_pow (x : E) :
    Algebra.trace F E x = 0 ↔
      ∑ i ∈ Finset.range (Module.finrank F E), x ^ (Nat.card F ^ i) = 0 := by
  rw [← FiniteField.algebraMap_trace_eq_sum_pow]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact (algebraMap F E).injective (by simpa using h)

/-- Trace-orthogonality membership criterion over finite fields via Frobenius power sums. -/
theorem mem_traceOrthogonal_iff_sum_pow {W : Submodule F E} {x : E} :
    x ∈ traceOrthogonal F E W ↔
      ∀ w ∈ W, ∑ i ∈ Finset.range (Module.finrank F E), (w * x) ^ (Nat.card F ^ i) = 0 := by
  simp only [mem_traceOrthogonal_iff, trace_eq_zero_iff_sum_pow]

/-- Frobenius invariance of the field trace $\mathrm{Tr}_{E/F}(x^q) = \mathrm{Tr}_{E/F}(x)$ for
finite extensions $E / F$. -/
theorem trace_pow_card (x : E) :
    Algebra.trace F E (x ^ Nat.card F) = Algebra.trace F E x := by
  have : Finite F := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F E)
  have := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  let φ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hφ : φ x = x ^ Nat.card F := by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]
  rw [← hφ]
  exact Algebra.trace_eq_of_algEquiv φ x

/-- Finite-field Grassmannian trace duality $\mathrm{Gr}_F(k, E) \simeq \mathrm{Gr}_F(l, E)$ for
$k + l = [E : F]$. -/
noncomputable def traceDualOfAddFinite {k l : ℕ} (hkl : k + l = Module.finrank F E) :
    Grassmannian F k E ≃ Grassmannian F l E :=
  have : Finite F := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F E)
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : Algebra.IsSeparable F E := inferInstance
  traceDualOfAdd F E hkl

/-- Underlying submodule of `traceDualOfAddFinite`. -/
@[simp]
theorem submodule_traceDualOfAddFinite {k l : ℕ} (hkl : k + l = Module.finrank F E)
    (W : Grassmannian F k E) :
    (traceDualOfAddFinite F E hkl W).submodule = traceOrthogonal F E W.submodule := by
  have : Finite F := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F E)
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : Algebra.IsSeparable F E := inferInstance
  exact submodule_traceDualOfAdd F E hkl W

/-- Finite-field $5$-dimensional Grassmannian duality
$\mathrm{Gr}_F(3, E) \simeq \mathrm{Gr}_F(2, E)$. -/
noncomputable def traceDualThreeToTwo (hn5 : Module.finrank F E = 5) :
    Grassmannian F 3 E ≃ Grassmannian F 2 E :=
  traceDualOfAddFinite F E (k := 3) (l := 2) (by omega)

/-- Underlying submodule of `traceDualThreeToTwo`. -/
@[simp]
theorem submodule_traceDualThreeToTwo (hn5 : Module.finrank F E = 5) (W : Grassmannian F 3 E) :
    (traceDualThreeToTwo F E hn5 W).submodule = traceOrthogonal F E W.submodule :=
  submodule_traceDualOfAddFinite F E _ W

/-- Equivariance of `traceDualThreeToTwo` under $\Gamma$-scaling. -/
theorem traceDualThreeToTwo_gammaScaleGrassmannian (hn5 : Module.finrank F E = 5)
    (g : GammaGroup F E) (W : Grassmannian F 3 E) :
    traceDualThreeToTwo F E hn5 (gammaScaleGrassmannian F E g W) =
      gammaScaleGrassmannian F E g⁻¹ (traceDualThreeToTwo F E hn5 W) := by
  have : Finite F := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F E)
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : Algebra.IsSeparable F E := inferInstance
  exact traceDualOfAdd_gammaScaleGrassmannian F E (by omega) g W

/-- Explicit $2$-plane span description of `traceDualThreeToTwo`. -/
theorem traceDualThreeToTwo_eq_spanPair (hn5 : Module.finrank F E = 5)
    (W : Grassmannian F 3 E) {u v : E} (hli : LinearIndependent F ![u, v])
    (hu : u ∈ traceOrthogonal F E W.submodule)
    (hv : v ∈ traceOrthogonal F E W.submodule) :
    (traceDualThreeToTwo F E hn5 W).submodule = Submodule.span F {u, v} := by
  have : Finite F := Finite.of_injective _ (FaithfulSMul.algebraMap_injective F E)
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : Algebra.IsSeparable F E := inferInstance
  exact traceDualOfAdd_eq_spanPair F E (by omega) W hli hu hv

end FiniteFieldTraceDual

end Papers.arxiv_2510_13717
