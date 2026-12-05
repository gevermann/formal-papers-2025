module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.BimoduleConnection
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Differential Calculi, Volume Forms, Integral Forms, and Divergences

This module formalizes under standard Lean axioms the foundational theory of differential graded
algebras, differential calculi over associative algebras, volume forms, Nakayama volume
automorphisms, integral forms, and divergences (hom-connections) in the sense of Brzeziński and
Sitarz.

## Main declarations

- `Papers.arxiv_2511_15113.IsDifferentialGradedAlgebra`,
  `Papers.arxiv_2511_15113.natToIntGrading`,
  `Papers.arxiv_2511_15113.isDifferentialGradedAlgebra_iff_isDGAlgebra`: non-negatively graded
  differential graded algebras and their equivalence with `TauCeti.IsDGAlgebra`.
- `Papers.arxiv_2511_15113.DifferentialCalculus`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.𝒜_eq_rightDiffSpan`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.IsConnected`: differential calculi over an
  associative algebra `A`, equivalence of left and right density, and connectedness.
- `Papers.arxiv_2511_15113.BimoduleEquiv`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.Forms`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.HasDimension`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.AdmitsVolumeForm`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.IsVolumeForm`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.volumeRightProj`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.volumeAut`: diamond-free bimodules of `n`-forms,
  wedge product, differential, right volume projection `π_ω`, and Nakayama volume automorphism
  `ν_ω`.
- `Papers.arxiv_2511_15113.DifferentialCalculus.IntegralForms`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.contractForms`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.Divergence`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.Divergence.extend`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.Divergence.extend_contractForms`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.Divergence.IsFlat`: integral forms, contraction,
  divergences, Brzeziński's graded Leibniz rule, flatness, and the cokernel integral map.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`), Section 2.1
  (`\label{DefinitionsandpreliminariesDSA}`, lines 149–263):
  - `\label{defDGA}`: `IsDifferentialGradedAlgebra`, `DifferentialCalculus`, `𝒜_eq_rightDiffSpan`,
    `DifferentialCalculus.IsConnected`, `DifferentialCalculus.HasDimension`,
    `DifferentialCalculus.AdmitsVolumeForm`, `DifferentialCalculus.IsVolumeForm`.
  - `\label{BrzezinskiSitarz2017(2.1)}`, `\label{BrzezinskiSitarz2017(2.2)}`:
    `DifferentialCalculus.volumeRightProj`, `DifferentialCalculus.volumeAut`.
  - `\label{BrzezinskiSitarz2017(2.3)}`,
    `\label{BrzezinskiSitarz2017(2.5)}`: `DifferentialCalculus.IntegralForms`,
    `DifferentialCalculus.contractForms`, `DifferentialCalculus.Divergence`,
    `DifferentialCalculus.Divergence.extend`,
    `DifferentialCalculus.Divergence.extend_contractForms`,
    `DifferentialCalculus.Divergence.IsFlat`, `DifferentialCalculus.Divergence.integralMap`.

## Formalization Notes

None in this module.
-/

public section

open MulOpposite

namespace Papers.arxiv_2511_15113

universe u v w w'

/-! ### Bimodule equivalences -/

section BimoduleEquiv

/-- A `k`-linear isomorphism of `A`-bimodules intertwining both left and right `A`-actions. -/
structure BimoduleEquiv (k : Type u) (A : Type v) (M : Type w) (N : Type w')
    [CommSemiring k] [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module k M] [Module k N] [Module A M] [Module A N]
    [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]
    extends M ≃ₗ[k] N where
  /-- Compatibility with the left `A`-action. -/
  protected map_smul_left' (a : A) (m : M) : toLinearEquiv (a • m) = a • toLinearEquiv m
  /-- Compatibility with the right `A`-action. -/
  protected map_smul_right' (a : A) (m : M) : toLinearEquiv (op a • m) = op a • toLinearEquiv m

namespace BimoduleEquiv
variable {k : Type u} {A : Type v} {M : Type w} {N : Type w'}
  [CommSemiring k] [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
  [Module k M] [Module k N] [Module A M] [Module A N] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]

instance instEquivLike : EquivLike (BimoduleEquiv k A M N) M N where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h)

instance instLinearEquivClass : LinearEquivClass (BimoduleEquiv k A M N) k M N where
  map_add e := map_add e.toLinearEquiv
  map_smulₛₗ e := map_smul e.toLinearEquiv

@[ext] theorem ext {e₁ e₂ : BimoduleEquiv k A M N} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp] theorem coe_toLinearEquiv (e : BimoduleEquiv k A M N) : ⇑e.toLinearEquiv = e := by rfl

/-- Underlying `TauCeti.BimoduleLinearMap` of a `BimoduleEquiv`. -/
def toBimoduleLinearMap (e : BimoduleEquiv k A M N) : TauCeti.BimoduleLinearMap k A M N :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_smul_left', e.map_smul_right'⟩
@[simp] theorem coe_toBimoduleLinearMap (e : BimoduleEquiv k A M N) :
    ⇑e.toBimoduleLinearMap = e := by rfl
@[simp] theorem map_smul_left (e : BimoduleEquiv k A M N) (a : A) (m : M) :
    e (a • m) = a • e m := e.map_smul_left' a m
@[simp] theorem map_smul_right (e : BimoduleEquiv k A M N) (a : A) (m : M) :
    e (op a • m) = op a • e m := e.map_smul_right' a m

/-- Reflexive bimodule equivalence on `M`. -/
def refl : BimoduleEquiv k A M M := ⟨LinearEquiv.refl k M, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem refl_apply (m : M) : (refl : BimoduleEquiv k A M M) m = m := by rfl

/-- Inverse of a bimodule equivalence. -/
def symm (e : BimoduleEquiv k A M N) : BimoduleEquiv k A N M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_smul_left' a n := e.toLinearEquiv.injective <| by
    change e.toLinearEquiv (e.toLinearEquiv.symm (a • n)) =
      e.toLinearEquiv (a • e.toLinearEquiv.symm n)
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (a • ·) (LinearEquiv.apply_symm_apply e.toLinearEquiv n)).symm.trans
      (e.map_smul_left' a (e.toLinearEquiv.symm n)).symm
  map_smul_right' a n := e.toLinearEquiv.injective <| by
    change e.toLinearEquiv (e.toLinearEquiv.symm (op a • n)) =
      e.toLinearEquiv (op a • e.toLinearEquiv.symm n)
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (op a • ·) (LinearEquiv.apply_symm_apply e.toLinearEquiv n)).symm.trans
      (e.map_smul_right' a (e.toLinearEquiv.symm n)).symm
@[simp] theorem symm_apply_apply (e : BimoduleEquiv k A M N) (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m
@[simp] theorem apply_symm_apply (e : BimoduleEquiv k A M N) (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n
@[simp] theorem symm_symm (e : BimoduleEquiv k A M N) : e.symm.symm = e := by ext; rfl

/-- Transitive composition of two bimodule equivalences. -/
def trans {P : Type*} [AddCommMonoid P] [Module k P] [Module A P] [Module Aᵐᵒᵖ P]
    (e₁ : BimoduleEquiv k A M N) (e₂ : BimoduleEquiv k A N P) : BimoduleEquiv k A M P where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_smul_left' a m := by
    change e₂ (e₁ (a • m)) = a • e₂ (e₁ m); rw [e₁.map_smul_left, e₂.map_smul_left]
  map_smul_right' a m := by
    change e₂ (e₁ (op a • m)) = op a • e₂ (e₁ m); rw [e₁.map_smul_right, e₂.map_smul_right]
@[simp] theorem trans_apply {P : Type*} [AddCommMonoid P] [Module k P] [Module A P] [Module Aᵐᵒᵖ P]
    (e₁ : BimoduleEquiv k A M N) (e₂ : BimoduleEquiv k A N P) (m : M) :
    (e₁.trans e₂) m = e₂ (e₁ m) := by rfl

/-- Underlying left `A`-linear equivalence of a `BimoduleEquiv`. -/
def toLeftLinearEquiv (e : BimoduleEquiv k A M N) : M ≃ₗ[A] N :=
  { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply,
    map_add' := map_add e, map_smul' := e.map_smul_left }
@[simp] theorem toLeftLinearEquiv_apply (e : BimoduleEquiv k A M N) (m : M) :
    e.toLeftLinearEquiv m = e m := by rfl

/-- Underlying right `A`-linear (`Aᵐᵒᵖ`-linear) equivalence of a `BimoduleEquiv`. -/
def toRightLinearEquiv (e : BimoduleEquiv k A M N) : M ≃ₗ[Aᵐᵒᵖ] N where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e
  map_smul' a m := by change e (a • m) = a • e m; rw [← op_unop a]; exact e.map_smul_right a.unop m
@[simp] theorem toRightLinearEquiv_apply (e : BimoduleEquiv k A M N) (m : M) :
    e.toRightLinearEquiv m = e m := by rfl

/-- Promote a bijective `TauCeti.BimoduleLinearMap` to a `BimoduleEquiv`. -/
noncomputable def ofBijective (f : TauCeti.BimoduleLinearMap k A M N)
    (hf : Function.Bijective f) : BimoduleEquiv k A M N :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_smul_left, f.map_smul_right⟩
@[simp] theorem ofBijective_apply (f : TauCeti.BimoduleLinearMap k A M N)
    (hf : Function.Bijective f) (m : M) : ofBijective f hf m = f m := by rfl

end BimoduleEquiv
end BimoduleEquiv

/-! ### 1. Differential graded algebras -/

section DGA

/-- Predicate asserting that an internally `ℕ`-graded unital `k`-algebra `(Ω, 𝒜)` equipped with a
`k`-linear map `d : Ω →ₗ[k] Ω` is a differential graded algebra: `d` has degree `+1`, satisfies
`d ∘ d = 0`, and obeys the graded Leibniz rule `d (a * b) = d a * b + (-1) ^ n • (a * d b)` for
homogeneous `a ∈ 𝒜 n`. -/
structure IsDifferentialGradedAlgebra {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]
    (𝒜 : ℕ → Submodule k Ω) [GradedAlgebra 𝒜] (d : Ω →ₗ[k] Ω) : Prop where
  /-- The differential `d` maps degree `n` into degree `n + 1`. -/
  map_mem : ∀ {n : ℕ} {a : Ω}, a ∈ 𝒜 n → d a ∈ 𝒜 (n + 1)
  /-- The differential squares to zero as a `k`-linear endomorphism. -/
  d_comp_d : d ∘ₗ d = 0
  /-- Graded Leibniz rule for a left factor `a` homogeneous of degree `n`. -/
  leibniz : ∀ {n : ℕ} {a : Ω}, a ∈ 𝒜 n → ∀ b : Ω,
    d (a * b) = d a * b + (-1 : k) ^ n • (a * d b)

namespace IsDifferentialGradedAlgebra
variable {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]
  {𝒜 : ℕ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- Applying `d` twice to any element yields `0`. -/
theorem d_d (h : IsDifferentialGradedAlgebra 𝒜 d) (x : Ω) : d (d x) = 0 :=
  LinearMap.congr_fun h.d_comp_d x

/-- The differential annihilates the multiplicative identity `1`. -/
theorem d_one (h : IsDifferentialGradedAlgebra 𝒜 d) : d 1 = 0 := by
  have h1 := h.leibniz (SetLike.one_mem_graded 𝒜) 1
  simp only [mul_one, one_mul, pow_zero, one_smul] at h1
  exact left_eq_add.mp h1

/-- The differential annihilates every scalar in `algebraMap k Ω`. -/
theorem d_algebraMap (h : IsDifferentialGradedAlgebra 𝒜 d) (c : k) :
    d (algebraMap k Ω c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.d_one, smul_zero]

/-- Degree-zero Leibniz rule without sign factor. -/
theorem leibniz_zero (h : IsDifferentialGradedAlgebra 𝒜 d) {a : Ω} (ha : a ∈ 𝒜 0) (b : Ω) :
    d (a * b) = d a * b + a * d b := by simpa using h.leibniz ha b

end IsDifferentialGradedAlgebra

/-- Extension of an `ℕ`-grading `𝒜 : ℕ → Submodule k Ω` by `⊥` in negative integer degrees. -/
@[expose] def natToIntGrading {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]
    (𝒜 : ℕ → Submodule k Ω) : ℤ → Submodule k Ω := TauCeti.Graded.extendByZero 𝒜
@[simp] theorem natToIntGrading_natCast {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]
    (𝒜 : ℕ → Submodule k Ω) (n : ℕ) : natToIntGrading 𝒜 n = 𝒜 n :=
  TauCeti.Graded.extendByZero_natCast 𝒜 n
@[simp] theorem natToIntGrading_of_neg {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]
    (𝒜 : ℕ → Submodule k Ω) {p : ℤ} (hp : p < 0) : natToIntGrading 𝒜 p = ⊥ :=
  TauCeti.Graded.extendByZero_of_neg 𝒜 hp

noncomputable instance instGradedAlgebraNatToIntGrading {k Ω : Type*} [CommRing k] [Ring Ω]
    [Algebra k Ω] (𝒜 : ℕ → Submodule k Ω) [GradedAlgebra 𝒜] :
    GradedAlgebra (natToIntGrading 𝒜) := TauCeti.Graded.gradedAlgebraExtendByZero 𝒜

private lemma negOnePow_natCast_smul_eq (k : Type*) {M : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] (n : ℕ) (x : M) : (n : ℤ).negOnePow • x = (-1 : k) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ, mul_neg, mul_one, neg_smul]

/-- Equivalence between `IsDifferentialGradedAlgebra 𝒜 d` on an `ℕ`-graded algebra and
`TauCeti.IsDGAlgebra (natToIntGrading 𝒜) d` on its `ℤ`-graded extension by zero. -/
theorem isDifferentialGradedAlgebra_iff_isDGAlgebra {k Ω : Type*} [CommRing k] [Ring Ω]
    [Algebra k Ω] (𝒜 : ℕ → Submodule k Ω) [GradedAlgebra 𝒜] (d : Ω →ₗ[k] Ω) :
    IsDifferentialGradedAlgebra 𝒜 d ↔ TauCeti.IsDGAlgebra (natToIntGrading 𝒜) d := by
  refine ⟨fun h ↦ { map_mem := fun {p a} ha ↦ ?_, sq_zero := h.d_d,
                    leibniz := fun {p a} ha b ↦ ?_ },
    fun h ↦ { map_mem := fun {n a} ha ↦ ?_, d_comp_d := LinearMap.ext h.sq_zero,
              leibniz := fun {n a} ha b ↦ ?_ }⟩
  · rcases lt_or_ge p 0 with hp | hp
    · rw [natToIntGrading_of_neg 𝒜 hp, Submodule.mem_bot] at ha; rw [ha, map_zero]; exact zero_mem _
    · lift p to ℕ using hp; rw [natToIntGrading_natCast] at ha
      rw [← Nat.cast_one, ← Nat.cast_add, natToIntGrading_natCast]; exact h.map_mem ha
  · rcases lt_or_ge p 0 with hp | hp
    · rw [natToIntGrading_of_neg 𝒜 hp, Submodule.mem_bot] at ha; simp [ha]
    · lift p to ℕ using hp; rw [natToIntGrading_natCast] at ha
      rw [negOnePow_natCast_smul_eq k]; exact h.leibniz ha b
  · have hmem := h.map_mem (p := (n : ℤ)) (by simpa using ha)
    rwa [← Nat.cast_one, ← Nat.cast_add, natToIntGrading_natCast] at hmem
  · have hleib := h.leibniz (p := (n : ℤ)) (by simpa using ha) b
    rwa [negOnePow_natCast_smul_eq k] at hleib

end DGA

/-! ### 2. Differential calculi, left/right density, and connectedness -/

section DifferentialCalculus

/-- Left differential span `A · dA ∧ ⋯ ∧ dA` (`n` factors of `dA`) inside `Ω`. -/
def leftDiffSpan {k A Ω : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring Ω] [Algebra k Ω]
    (d : Ω →ₗ[k] Ω) (ι : A →ₐ[k] Ω) (n : ℕ) : Submodule k Ω :=
  Submodule.span k
    { ω : Ω | ∃ (a₀ : A) (as : Fin n → A), ω = ι a₀ * (List.ofFn fun i ↦ d (ι (as i))).prod }

theorem leftDiffSpan_def {k A Ω : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring Ω]
    [Algebra k Ω] (d : Ω →ₗ[k] Ω) (ι : A →ₐ[k] Ω) (n : ℕ) :
    leftDiffSpan d ι n = Submodule.span k
      { ω : Ω | ∃ (a₀ : A) (as : Fin n → A), ω = ι a₀ * (List.ofFn fun i ↦ d (ι (as i))).prod } :=
  by rfl

/-- Right differential span `dA ∧ ⋯ ∧ dA · A` (`n` factors of `dA`) inside `Ω`. -/
def rightDiffSpan {k A Ω : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring Ω] [Algebra k Ω]
    (d : Ω →ₗ[k] Ω) (ι : A →ₐ[k] Ω) (n : ℕ) : Submodule k Ω :=
  Submodule.span k
    { ω : Ω | ∃ (as : Fin n → A) (aₙ : A), ω = (List.ofFn fun i ↦ d (ι (as i))).prod * ι aₙ }

theorem rightDiffSpan_def {k A Ω : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring Ω]
    [Algebra k Ω] (d : Ω →ₗ[k] Ω) (ι : A →ₐ[k] Ω) (n : ℕ) :
    rightDiffSpan d ι n = Submodule.span k
      { ω : Ω | ∃ (as : Fin n → A) (aₙ : A), ω = (List.ofFn fun i ↦ d (ι (as i))).prod * ι aₙ } :=
  by rfl

/-- A differential calculus `(Ω(A), d)` over a `k`-algebra `A`: a non-negatively graded
differential graded `k`-algebra `(Ω, 𝒜, d)` equipped with an injective `k`-algebra embedding
`ι : A →ₐ[k] Ω` identifying `A` with `𝒜 0` and satisfying the density condition
`𝒜 n = leftDiffSpan d ι n` for every `n : ℕ`. -/
structure DifferentialCalculus (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] where
  /-- Underlying carrier of the differential graded algebra `Ω(A)`. -/
  Ω : Type (max u v)
  /-- Ring structure on `Ω`. -/
  [instRing : Ring Ω]
  /-- `k`-algebra structure on `Ω`. -/
  [instAlgebra : Algebra k Ω]
  /-- Internal `ℕ`-grading `𝒜 n = Ωⁿ(A)` on `Ω`. -/
  𝒜 : ℕ → Submodule k Ω
  /-- Graded `k`-algebra structure on `𝒜`. -/
  [instGradedAlgebra : GradedAlgebra 𝒜]
  /-- Exterior differential `d : Ω →ₗ[k] Ω`. -/
  d : Ω →ₗ[k] Ω
  /-- Differential graded algebra axioms for `(𝒜, d)`. -/
  isDGA : IsDifferentialGradedAlgebra 𝒜 d
  /-- Inclusion `ι : A →ₐ[k] Ω` identifying `A` with degree-zero forms. -/
  ι : A →ₐ[k] Ω
  /-- Injectivity of `ι`. -/
  ι_injective : Function.Injective ι
  /-- Exact identification of `𝒜 0` with the image of `ι`. -/
  range_ι : LinearMap.range ι.toLinearMap = 𝒜 0
  /-- Density condition `Ωⁿ(A) = A · dA ∧ ⋯ ∧ dA`. -/
  density : ∀ n : ℕ, 𝒜 n = leftDiffSpan d ι n

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
  DifferentialCalculus.instGradedAlgebra

namespace DifferentialCalculus
variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
  (C : DifferentialCalculus k A)

theorem ι_mem_zero (a : A) : C.ι a ∈ C.𝒜 0 :=
  C.range_ι ▸ LinearMap.mem_range_self C.ι.toLinearMap a
theorem d_ι_mem_one (a : A) : C.d (C.ι a) ∈ C.𝒜 1 := C.isDGA.map_mem (C.ι_mem_zero a)
theorem d_ι_mul (a b : A) : C.d (C.ι (a * b)) = C.d (C.ι a) * C.ι b + C.ι a * C.d (C.ι b) := by
  rw [map_mul, C.isDGA.leibniz_zero (C.ι_mem_zero a)]
@[simp] theorem d_algebraMap (c : k) : C.d (algebraMap k C.Ω c) = 0 := C.isDGA.d_algebraMap c
theorem d_ι_algebraMap (c : k) : C.d (C.ι (algebraMap k A c)) = 0 := by
  rw [AlgHom.commutes, C.d_algebraMap]

private lemma d_ι_mul_mem_rightDiffSpan_succ (c : A) {n : ℕ} {x : C.Ω}
    (hx : x ∈ rightDiffSpan C.d C.ι n) : C.d (C.ι c) * x ∈ rightDiffSpan C.d C.ι (n + 1) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun y z _ _ hy hz ↦ by rw [mul_add]; exact Submodule.add_mem _ hy hz)
    (fun r y _ hy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy) hx
  rintro _ ⟨as, aₙ, rfl⟩
  exact Submodule.subset_span ⟨Fin.cons c as, aₙ, by
    rw [List.ofFn_succ, Fin.cons_zero, List.prod_cons, mul_assoc]; rfl⟩

private lemma mul_d_ι_mem_leftDiffSpan_succ {n : ℕ} {x : C.Ω}
    (hx : x ∈ leftDiffSpan C.d C.ι n) (c : A) : x * C.d (C.ι c) ∈ leftDiffSpan C.d C.ι (n + 1) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun y z _ _ hy hz ↦ by rw [add_mul]; exact Submodule.add_mem _ hy hz)
    (fun r y _ hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy) hx
  rintro _ ⟨a₀, as, rfl⟩
  refine Submodule.subset_span ⟨a₀, Fin.snoc as c, ?_⟩
  rw [List.ofFn_succ', List.prod_concat, Fin.snoc_last, mul_assoc]; congr 2
  exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp))

private lemma leftDiffSpan_le_rightDiffSpan :
    ∀ n : ℕ, leftDiffSpan C.d C.ι n ≤ rightDiffSpan C.d C.ι n
  | 0 => Submodule.span_le.mpr fun _ ⟨a₀, _, h⟩ ↦ h ▸ Submodule.subset_span ⟨Fin.elim0, a₀, by simp⟩
  | n + 1 => by
    have ih := leftDiffSpan_le_rightDiffSpan n
    refine Submodule.span_le.mpr fun _ ⟨a₀, as, h⟩ ↦ h ▸ ?_
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have hcomm := eq_sub_of_add_eq' (C.d_ι_mul a₀ (as 0)).symm
    let P : C.Ω := (List.ofFn fun i : Fin n ↦ C.d (C.ι (as i.succ))).prod
    have hP1 := ih (Submodule.subset_span ⟨1, fun i ↦ as i.succ, rfl⟩)
    have hP2 := ih (Submodule.subset_span ⟨as 0, fun i ↦ as i.succ, rfl⟩)
    change (C.ι a₀ * C.d (C.ι (as 0))) * P ∈ rightDiffSpan C.d C.ι (n + 1)
    rw [hcomm, sub_mul, mul_assoc]
    have h1 : C.ι 1 * P = P := by rw [map_one, one_mul]
    exact Submodule.sub_mem _ (h1 ▸ C.d_ι_mul_mem_rightDiffSpan_succ (a₀ * as 0) hP1)
      (C.d_ι_mul_mem_rightDiffSpan_succ a₀ hP2)

private lemma rightDiffSpan_le_leftDiffSpan :
    ∀ n : ℕ, rightDiffSpan C.d C.ι n ≤ leftDiffSpan C.d C.ι n
  | 0 => Submodule.span_le.mpr fun _ ⟨_, a₀, h⟩ ↦ h ▸ Submodule.subset_span ⟨a₀, Fin.elim0, by simp⟩
  | n + 1 => by
    have ih := rightDiffSpan_le_leftDiffSpan n
    refine Submodule.span_le.mpr fun _ ⟨as, aₙ, h⟩ ↦ h ▸ ?_
    rw [List.ofFn_succ', List.prod_concat, mul_assoc]
    let Q : C.Ω := (List.ofFn fun i : Fin n ↦ C.d (C.ι (as i.castSucc))).prod
    let c : A := as (Fin.last n)
    have hcomm := eq_sub_of_add_eq (C.d_ι_mul c aₙ).symm
    have hQ1 := ih (Submodule.subset_span ⟨fun i ↦ as i.castSucc, 1, rfl⟩)
    have hQ2 := ih (Submodule.subset_span ⟨fun i ↦ as i.castSucc, c, rfl⟩)
    change Q * (C.d (C.ι c) * C.ι aₙ) ∈ leftDiffSpan C.d C.ι (n + 1)
    rw [hcomm, mul_sub, ← mul_assoc]
    have h1 : Q * C.ι 1 = Q := by rw [map_one, mul_one]
    exact Submodule.sub_mem _ (h1 ▸ C.mul_d_ι_mem_leftDiffSpan_succ hQ1 (c * aₙ))
      (C.mul_d_ι_mem_leftDiffSpan_succ hQ2 aₙ)

/-- Right-density identity `Ωⁿ(A) = dA ∧ ⋯ ∧ dA · A`, deduced by iterating the Leibniz rule. -/
theorem 𝒜_eq_rightDiffSpan (n : ℕ) :
    C.𝒜 n = Submodule.span k
      { ω : C.Ω | ∃ (as : Fin n → A) (aₙ : A),
        ω = (List.ofFn fun i ↦ C.d (C.ι (as i))).prod * C.ι aₙ } := by
  rw [C.density n]
  exact le_antisymm (C.leftDiffSpan_le_rightDiffSpan n) (C.rightDiffSpan_le_leftDiffSpan n)

/-- Connectedness of a differential calculus: `d (ι a) = 0` holds if and only if `a` lies in the
image of `algebraMap k A`. -/
def IsConnected : Prop := ∀ a : A, C.d (C.ι a) = 0 ↔ a ∈ Set.range (algebraMap k A)
theorem isConnected_def :
    C.IsConnected = (∀ a : A, C.d (C.ι a) = 0 ↔ a ∈ Set.range (algebraMap k A)) := by rfl
@[simp, grind =] theorem isConnected_iff :
    C.IsConnected ↔ ∀ a : A, C.d (C.ι a) = 0 ↔ a ∈ Set.range (algebraMap k A) := by rfl
theorem isConnected_of_imp (h : ∀ a : A, C.d (C.ι a) = 0 → a ∈ Set.range (algebraMap k A)) :
    C.IsConnected := fun a ↦ ⟨h a, by rintro ⟨c, rfl⟩; exact C.d_ι_algebraMap c⟩
theorem isConnected_iff_ker : C.IsConnected ↔
    LinearMap.ker (C.d.comp C.ι.toLinearMap) = LinearMap.range (Algebra.linearMap k A) := by
  rw [isConnected_iff, Submodule.ext_iff]; rfl

/-! ### 3. Diamond-free bimodule of `n`-forms, wedge product, and differential -/

/-- Homogeneous `n`-forms `Ωⁿ(A)` of a differential calculus `C`, bundled as elements of `C.Ω`
lying in `C.𝒜 n`. -/
structure Forms (n : ℕ) : Type (max u v) where
  /-- Underlying element of `C.Ω`. -/
  val : C.Ω
  /-- Degree-`n` membership proof `val ∈ C.𝒜 n`. -/
  mem : val ∈ C.𝒜 n

namespace Forms
variable {C} {n : ℕ}

@[ext] theorem ext {ω η : C.Forms n} (h : ω.val = η.val) : ω = η := by
  cases ω; cases η; cases h; rfl

instance instAddCommGroup : AddCommGroup (C.Forms n) where
  zero := ⟨0, (C.𝒜 n).zero_mem⟩
  add ω η := ⟨ω.val + η.val, (C.𝒜 n).add_mem ω.mem η.mem⟩
  neg ω := ⟨-ω.val, (C.𝒜 n).neg_mem ω.mem⟩
  sub ω η := ⟨ω.val - η.val, (C.𝒜 n).sub_mem ω.mem η.mem⟩
  nsmul m ω := ⟨m • ω.val, AddSubmonoid.nsmul_mem (C.𝒜 n).toAddSubmonoid ω.mem m⟩
  zsmul m ω := ⟨m • ω.val, AddSubgroup.zsmul_mem (C.𝒜 n).toAddSubgroup ω.mem m⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ m ω := ext (succ_nsmul ω.val m)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' m ω := ext (SubNegMonoid.zsmul_succ' m ω.val)
  zsmul_neg' m ω := ext (SubNegMonoid.zsmul_neg' m ω.val)

@[simp] theorem zero_val : (0 : C.Forms n).val = 0 := by rfl
@[simp] theorem add_val (ω η : C.Forms n) : (ω + η).val = ω.val + η.val := by rfl
@[simp] theorem neg_val (ω : C.Forms n) : (-ω).val = -ω.val := by rfl
@[simp] theorem sub_val (ω η : C.Forms n) : (ω - η).val = ω.val - η.val := by rfl

instance instModuleLeft : Module A (C.Forms n) where
  smul a ω := ⟨C.ι a * ω.val,
    by simpa only [Nat.zero_add] using SetLike.mul_mem_graded (C.ι_mem_zero a) ω.mem⟩
  one_smul ω := ext <| by change C.ι 1 * ω.val = ω.val; rw [map_one, one_mul]
  mul_smul a b ω := ext <| by
    change C.ι (a * b) * ω.val = C.ι a * (C.ι b * ω.val); rw [map_mul, mul_assoc]
  smul_zero a := ext <| mul_zero (C.ι a)
  smul_add a ω η := ext <| mul_add (C.ι a) ω.val η.val
  add_smul a b ω := ext <| by
    change C.ι (a + b) * ω.val = C.ι a * ω.val + C.ι b * ω.val; rw [map_add, add_mul]
  zero_smul _ := ext <| by change C.ι 0 * _ = 0; rw [map_zero, zero_mul]

@[simp] theorem smul_left_val (a : A) (ω : C.Forms n) : (a • ω).val = C.ι a * ω.val := by rfl

instance instModuleRight : Module Aᵐᵒᵖ (C.Forms n) where
  smul b ω := ⟨ω.val * C.ι b.unop, SetLike.mul_mem_graded ω.mem (C.ι_mem_zero b.unop)⟩
  one_smul ω := ext <| by change ω.val * C.ι 1 = ω.val; rw [map_one, mul_one]
  mul_smul b₁ b₂ ω := ext <| by
    change ω.val * C.ι (b₂.unop * b₁.unop) = (ω.val * C.ι b₂.unop) * C.ι b₁.unop
    rw [map_mul, mul_assoc]
  smul_zero b := ext <| zero_mul (C.ι b.unop)
  smul_add b ω η := ext <| add_mul ω.val η.val (C.ι b.unop)
  add_smul b₁ b₂ ω := ext <| by
    change ω.val * C.ι (b₁.unop + b₂.unop) = ω.val * C.ι b₁.unop + ω.val * C.ι b₂.unop
    rw [map_add, mul_add]
  zero_smul ω := ext <| by change ω.val * C.ι 0 = 0; rw [map_zero, mul_zero]

@[simp] theorem smul_right_val (a : A) (ω : C.Forms n) : (op a • ω).val = ω.val * C.ι a := by rfl

/-- Base `k`-module structure on `C.Forms n` via `Module.compHom` along `algebraMap k A` so that
at `A = k` it agrees definitionally with `instModuleLeft`. -/
instance instModuleBase : Module k (C.Forms n) := Module.compHom (C.Forms n) (algebraMap k A)

@[simp] theorem smul_base_val (c : k) (ω : C.Forms n) : (c • ω).val = c • ω.val := by
  change C.ι (algebraMap k A c) * ω.val = c • ω.val; rw [AlgHom.commutes, Algebra.smul_def]

theorem smul_base_eq_op_algebraMap_smul (c : k) (ω : C.Forms n) :
    c • ω = op (algebraMap k A c) • ω := by
  ext; rw [smul_base_val, smul_right_val, AlgHom.commutes, Algebra.smul_def, Algebra.commutes]

instance instIsScalarTowerLeft : IsScalarTower k A (C.Forms n) where
  smul_assoc c a ω := by
    change (c • a) • ω = algebraMap k A c • (a • ω); rw [Algebra.smul_def, mul_smul]

instance instIsScalarTowerRight : IsScalarTower k Aᵐᵒᵖ (C.Forms n) where
  smul_assoc c b ω := by
    induction b using MulOpposite.rec' with
    | h a =>
      ext
      rw [smul_base_val, smul_right_val, ← op_smul, smul_right_val, map_smul, mul_smul_comm]

instance instSMulCommClassBimodule : SMulCommClass A Aᵐᵒᵖ (C.Forms n) :=
  ⟨fun a b ω ↦ ext (mul_assoc (C.ι a) ω.val (C.ι b.unop)).symm⟩
instance instSMulCommClassBaseLeft : SMulCommClass k A (C.Forms n) :=
  ⟨fun c a ω ↦ ext <| by
    rw [smul_base_val, smul_left_val, smul_left_val, smul_base_val, mul_smul_comm]⟩
instance instSMulCommClassBaseRight : SMulCommClass k Aᵐᵒᵖ (C.Forms n) where
  smul_comm c b ω := by
    induction b using MulOpposite.rec' with
    | h a =>
      exact ext <| by
        rw [smul_base_val, smul_right_val, smul_right_val, smul_base_val, smul_mul_assoc]

@[simp] theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → C.Forms n) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi hs => rw [Finset.sum_insert hi, add_val, hs, Finset.sum_insert hi]

end Forms

/-- Wedge product `ω ∧ η` of an `m`-form and an `n`-form, given by multiplication in `C.Ω`. -/
def wedge {m n : ℕ} (ω : C.Forms m) (η : C.Forms n) : C.Forms (m + n) :=
  ⟨ω.val * η.val, SetLike.mul_mem_graded ω.mem η.mem⟩
@[simp] theorem wedge_val {m n : ℕ} (ω : C.Forms m) (η : C.Forms n) :
    (C.wedge ω η).val = ω.val * η.val := by rfl
@[simp] theorem wedge_add_left {m n : ℕ} (ω₁ ω₂ : C.Forms m) (η : C.Forms n) :
    C.wedge (ω₁ + ω₂) η = C.wedge ω₁ η + C.wedge ω₂ η := Forms.ext (add_mul _ _ _)
@[simp] theorem wedge_add_right {m n : ℕ} (ω : C.Forms m) (η₁ η₂ : C.Forms n) :
    C.wedge ω (η₁ + η₂) = C.wedge ω η₁ + C.wedge ω η₂ := Forms.ext (mul_add _ _ _)
@[simp] theorem wedge_zero_left {m n : ℕ} (η : C.Forms n) : C.wedge (0 : C.Forms m) η = 0 :=
  Forms.ext (zero_mul _)
@[simp] theorem wedge_zero_right {m n : ℕ} (ω : C.Forms m) : C.wedge ω (0 : C.Forms n) = 0 :=
  Forms.ext (mul_zero _)
@[simp] theorem smul_wedge {m n : ℕ} (a : A) (ω : C.Forms m) (η : C.Forms n) :
    C.wedge (a • ω) η = a • C.wedge ω η := Forms.ext (mul_assoc _ _ _)
@[simp] theorem wedge_op_smul {m n : ℕ} (a : A) (ω : C.Forms m) (η : C.Forms n) :
    C.wedge ω (op a • η) = op a • C.wedge ω η := Forms.ext (mul_assoc _ _ _).symm
theorem op_smul_wedge {m n : ℕ} (a : A) (ω : C.Forms m) (η : C.Forms n) :
    C.wedge (op a • ω) η = C.wedge ω (a • η) := Forms.ext (mul_assoc _ _ _)
@[simp] theorem smul_base_wedge {m n : ℕ} (c : k) (ω : C.Forms m) (η : C.Forms n) :
    C.wedge (c • ω) η = c • C.wedge ω η :=
  Forms.ext <| by rw [C.wedge_val, Forms.smul_base_val, Forms.smul_base_val, C.wedge_val,
    smul_mul_assoc]
@[simp] theorem wedge_smul_base {m n : ℕ} (c : k) (ω : C.Forms m) (η : C.Forms n) :
    C.wedge ω (c • η) = c • C.wedge ω η :=
  Forms.ext <| by rw [C.wedge_val, Forms.smul_base_val, Forms.smul_base_val, C.wedge_val,
    mul_smul_comm]

/-- Degree-equality cast `C.Forms m ≃ₗ[k] C.Forms n` preserving `.val` definitionally. -/
def formsCast {m n : ℕ} (h : m = n) : C.Forms m ≃ₗ[k] C.Forms n :=
  { toFun := fun ω ↦ ⟨ω.val, h ▸ ω.mem⟩, invFun := fun ω ↦ ⟨ω.val, h.symm ▸ ω.mem⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Forms.ext <| by simp }
@[simp] theorem formsCast_val {m n : ℕ} (h : m = n) (ω : C.Forms m) :
    (C.formsCast h ω).val = ω.val := by rfl
@[simp] theorem formsCast_rfl {n : ℕ} (ω : C.Forms n) : C.formsCast rfl ω = ω := by rfl
@[simp] theorem formsCast_symm {m n : ℕ} (h : m = n) :
    (C.formsCast h).symm = C.formsCast h.symm := by rfl
@[simp] theorem formsCast_formsCast {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) (ω : C.Forms l) :
    C.formsCast h₂ (C.formsCast h₁ ω) = C.formsCast (h₁.trans h₂) ω := by rfl
@[simp] theorem formsCast_smul_left {m n : ℕ} (h : m = n) (a : A) (ω : C.Forms m) :
    C.formsCast h (a • ω) = a • C.formsCast h ω := by rfl
@[simp] theorem formsCast_smul_right {m n : ℕ} (h : m = n) (a : A) (ω : C.Forms m) :
    C.formsCast h (op a • ω) = op a • C.formsCast h ω := by rfl

/-- Degree-equality cast bundled as an `A`-bimodule equivalence. -/
def formsCastBimoduleEquiv {m n : ℕ} (h : m = n) : BimoduleEquiv k A (C.Forms m) (C.Forms n) :=
  ⟨C.formsCast h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Degree-`n` exterior differential `C.diff n : C.Forms n →ₗ[k] C.Forms (n + 1)`. -/
def diff (n : ℕ) : C.Forms n →ₗ[k] C.Forms (n + 1) :=
  { toFun := fun ω ↦ ⟨C.d ω.val, C.isDGA.map_mem ω.mem⟩,
    map_add' := fun ω η ↦ Forms.ext (map_add C.d ω.val η.val),
    map_smul' := fun _ _ ↦ Forms.ext <| by simp }
@[simp] theorem diff_val (n : ℕ) (ω : C.Forms n) : (C.diff n ω).val = C.d ω.val := by rfl
@[simp] theorem diff_diff (n : ℕ) (ω : C.Forms n) : C.diff (n + 1) (C.diff n ω) = 0 :=
  Forms.ext (C.isDGA.d_d ω.val)
theorem diff_comp_diff (n : ℕ) : (C.diff (n + 1)).comp (C.diff n) = 0 :=
  LinearMap.ext (C.diff_diff n)
theorem diff_wedge {m n : ℕ} (ω : C.Forms m) (η : C.Forms n) :
    C.diff (m + n) (C.wedge ω η) =
      C.formsCast (by omega) (C.wedge (C.diff m ω) η) + (-1 : k) ^ m • C.wedge ω (C.diff n η) :=
  Forms.ext <| by simp [C.isDGA.leibniz ω.mem η.val]

/-- Canonical `k`-linear equivalence `A ≃ₗ[k] C.Forms 0` induced by `C.ι`. -/
noncomputable def formsZeroEquiv : A ≃ₗ[k] C.Forms 0 :=
  LinearEquiv.ofBijective
    { toFun := fun a ↦ ⟨C.ι a, C.ι_mem_zero a⟩, map_add' := fun a b ↦ Forms.ext (map_add C.ι a b),
      map_smul' := fun _ _ ↦ Forms.ext <| by simp }
    ⟨fun _ _ hab ↦ C.ι_injective (congrArg Forms.val hab), fun ω ↦ by
      obtain ⟨a, ha⟩ : ω.val ∈ LinearMap.range C.ι.toLinearMap := C.range_ι.symm ▸ ω.mem
      exact ⟨a, Forms.ext ha⟩⟩
@[simp] theorem formsZeroEquiv_val (a : A) : (C.formsZeroEquiv a).val = C.ι a := by rfl
@[simp] theorem ι_formsZeroEquiv_symm (ω : C.Forms 0) : C.ι (C.formsZeroEquiv.symm ω) = ω.val :=
  congrArg Forms.val (C.formsZeroEquiv.apply_symm_apply ω)
@[simp] theorem formsZeroEquiv_smul_left (a b : A) :
    C.formsZeroEquiv (a * b) = a • C.formsZeroEquiv b := Forms.ext (map_mul C.ι a b)
theorem formsZeroEquiv_smul_right (a b : A) :
    C.formsZeroEquiv (b * a) = op a • C.formsZeroEquiv b := Forms.ext (map_mul C.ι b a)
@[simp] theorem formsZeroEquiv_symm_op_smul (a : A) (ω : C.Forms 0) :
    C.formsZeroEquiv.symm (op a • ω) = C.formsZeroEquiv.symm ω * a :=
  C.formsZeroEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, formsZeroEquiv_smul_right, LinearEquiv.apply_symm_apply]

/-- Canonical `A`-bimodule isomorphism between `A` and `C.Forms 0`. -/
noncomputable def formsZeroBimoduleEquiv : BimoduleEquiv k A A (C.Forms 0) :=
  ⟨C.formsZeroEquiv, C.formsZeroEquiv_smul_left, fun a b ↦ C.formsZeroEquiv_smul_right a b⟩

theorem diff_op_smul (n : ℕ) (a : A) (ω : C.Forms n) :
    C.diff n (op a • ω) =
      op a • C.diff n ω + (-1 : k) ^ n • C.wedge ω (C.diff 0 (C.formsZeroEquiv a)) :=
  Forms.ext <| by simp [C.isDGA.leibniz ω.mem (C.ι a)]

/-! ### 4. Dimension, volume forms, `π_ω`, and `ν_ω` -/

/-- A differential calculus `C` has dimension `n` if `Ωⁿ(A)` is nontrivial and `Ωᵐ(A) = 0` for
every `m > n`. -/
def HasDimension (n : ℕ) : Prop :=
  Nontrivial (C.Forms n) ∧ ∀ m : ℕ, n < m → Subsingleton (C.Forms m)
theorem hasDimension_def (n : ℕ) :
    C.HasDimension n =
      (Nontrivial (C.Forms n) ∧ ∀ m : ℕ, n < m → Subsingleton (C.Forms m)) := by rfl
@[simp, grind =] theorem hasDimension_iff {n : ℕ} :
    C.HasDimension n ↔ Nontrivial (C.Forms n) ∧ ∀ m : ℕ, n < m → Subsingleton (C.Forms m) := by rfl
theorem HasDimension.eq_zero_of_lt {n m : ℕ} (hdim : C.HasDimension n) (hnm : n < m)
    (η : C.Forms m) : η = 0 := (hdim.2 m hnm).elim η 0

/-- A differential calculus admits a volume form in degree `n` if `Ωⁿ(A)` is isomorphic to `A` as
both a left and a right `A`-module. -/
def AdmitsVolumeForm (n : ℕ) : Prop :=
  Nonempty (C.Forms n ≃ₗ[A] A) ∧ Nonempty (C.Forms n ≃ₗ[Aᵐᵒᵖ] A)
theorem admitsVolumeForm_def (n : ℕ) :
    C.AdmitsVolumeForm n =
      (Nonempty (C.Forms n ≃ₗ[A] A) ∧ Nonempty (C.Forms n ≃ₗ[Aᵐᵒᵖ] A)) := by rfl
@[simp, grind =] theorem admitsVolumeForm_iff {n : ℕ} :
    C.AdmitsVolumeForm n ↔ Nonempty (C.Forms n ≃ₗ[A] A) ∧ Nonempty (C.Forms n ≃ₗ[Aᵐᵒᵖ] A) := by rfl

/-- An `n`-form `ω` is a volume form if it freely generates `C.Forms n` both as a right `A`-module
(`a ↦ op a • ω` bijective) and as a left `A`-module (`a ↦ a • ω` bijective). -/
def IsVolumeForm {n : ℕ} (ω : C.Forms n) : Prop :=
  Function.Bijective (fun a : A ↦ op a • ω) ∧ Function.Bijective (fun a : A ↦ a • ω)
theorem isVolumeForm_def {n : ℕ} (ω : C.Forms n) :
    C.IsVolumeForm ω =
      (Function.Bijective (fun a : A ↦ op a • ω) ∧ Function.Bijective (fun a : A ↦ a • ω)) := by rfl
@[simp, grind =] theorem isVolumeForm_iff {n : ℕ} {ω : C.Forms n} :
    C.IsVolumeForm ω ↔
      Function.Bijective (fun a : A ↦ op a • ω) ∧ Function.Bijective (fun a : A ↦ a • ω) := by rfl

/-- Right `A`-module isomorphism `π_ω : Ωⁿ(A) ≃ₗ[Aᵐᵒᵖ] A` associated with a volume form `ω`,
uniquely characterized by `π_ω (ω · a) = a`. -/
noncomputable def volumeRightProj {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) :
    C.Forms n ≃ₗ[Aᵐᵒᵖ] A :=
  (LinearEquiv.ofBijective
    { toFun := fun a : A ↦ op a • ω, map_add' := fun a b ↦ by rw [op_add, add_smul],
      map_smul' := fun b a ↦ by
        change op (a * b.unop) • ω = b • (op a • ω); rw [op_mul, mul_smul, op_unop] }
    hω.1).symm
theorem volumeRightProj_op_smul {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) (a : A) :
    C.volumeRightProj hω (op a • ω) = a := (C.volumeRightProj hω).apply_symm_apply a
@[simp] theorem op_volumeRightProj_smul {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω)
    (η : C.Forms n) : op (C.volumeRightProj hω η) • ω = η :=
  (C.volumeRightProj hω).symm_apply_apply η
@[simp] theorem volumeRightProj_self {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) :
    C.volumeRightProj hω ω = 1 := by simpa using C.volumeRightProj_op_smul hω 1
theorem volumeRightProj_smul_base {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) (c : k)
    (η : C.Forms n) : C.volumeRightProj hω (c • η) = c • C.volumeRightProj hω η := by
  rw [Forms.smul_base_eq_op_algebraMap_smul, LinearEquiv.map_smul]
  change C.volumeRightProj hω η * algebraMap k A c = c • C.volumeRightProj hω η
  rw [← Algebra.commutes, Algebra.smul_def]

/-- Left `A`-module isomorphism `Ωⁿ(A) ≃ₗ[A] A` associated with a volume form `ω`. -/
noncomputable def volumeLeftProj {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) :
    C.Forms n ≃ₗ[A] A :=
  (LinearEquiv.ofBijective
    { toFun := fun a : A ↦ a • ω, map_add' := fun a b ↦ add_smul a b ω,
      map_smul' := fun a b ↦ mul_smul a b ω } hω.2).symm

theorem IsVolumeForm.admitsVolumeForm {C : DifferentialCalculus k A} {n : ℕ} {ω : C.Forms n}
    (hω : C.IsVolumeForm ω) : C.AdmitsVolumeForm n :=
  ⟨⟨C.volumeLeftProj hω⟩, ⟨C.volumeRightProj hω⟩⟩

/-- Nakayama `k`-algebra automorphism `ν_ω : A ≃ₐ[k] A` determined by a volume form `ω` via
`a • ω = op (ν_ω a) • ω`. -/
noncomputable def volumeAut {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) : A ≃ₐ[k] A :=
  AlgEquiv.ofBijective
    { toFun := fun a ↦ C.volumeRightProj hω (a • ω), map_one' := by simp,
      map_mul' := fun a b ↦ hω.1.1 <| by
        dsimp only; rw [C.op_volumeRightProj_smul hω, mul_smul]
        conv_lhs => rw [← C.op_volumeRightProj_smul hω (b • ω), smul_comm,
          ← C.op_volumeRightProj_smul hω (a • ω), ← mul_smul, ← op_mul],
      map_zero' := by simp, map_add' := fun a b ↦ by rw [add_smul, map_add],
      commutes' := fun c ↦ hω.1.1 <| by
        dsimp only; rw [C.op_volumeRightProj_smul hω, ← Forms.smul_base_eq_op_algebraMap_smul]
        rfl }
    ((C.volumeRightProj hω).bijective.comp hω.2)
theorem volumeAut_apply {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) (a : A) :
    C.volumeAut hω a = C.volumeRightProj hω (a • ω) := by rfl
theorem smul_eq_op_volumeAut_smul {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) (a : A) :
    a • ω = op (C.volumeAut hω a) • ω := (C.op_volumeRightProj_smul hω (a • ω)).symm
theorem op_smul_eq_volumeAut_symm_smul {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) (a : A) :
    op a • ω = (C.volumeAut hω).symm a • ω := by
  rw [C.smul_eq_op_volumeAut_smul hω, AlgEquiv.apply_symm_apply]
theorem volumeAut_eq_of_smul_eq {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) {a b : A}
    (h : a • ω = op b • ω) : C.volumeAut hω a = b :=
  hω.1.1 ((C.smul_eq_op_volumeAut_smul hω a).symm.trans h)
theorem volumeRightProj_smul_left {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω) (a : A)
    (η : C.Forms n) :
    C.volumeRightProj hω (a • η) = C.volumeAut hω a * C.volumeRightProj hω η := by
  conv_lhs => rw [← C.op_volumeRightProj_smul hω η]
  rw [smul_comm, C.smul_eq_op_volumeAut_smul hω a, ← mul_smul, ← op_mul,
    C.volumeRightProj_op_smul hω]

/-! ### 5. Integral forms, contraction, and divergences -/

/-- Degree-`n` integral forms `ℐₙ A = Hom_{Aᵐᵒᵖ}(Ωⁿ(A), A)` on `C`. -/
structure IntegralForms (n : ℕ) : Type (max u v) where
  /-- Underlying right `A`-linear homomorphism `C.Forms n →ₗ[Aᵐᵒᵖ] A`. -/
  toRightLinearMap : C.Forms n →ₗ[Aᵐᵒᵖ] A

namespace IntegralForms
variable {C} {n : ℕ}

theorem ext_map {ϕ ψ : C.IntegralForms n} (h : ϕ.toRightLinearMap = ψ.toRightLinearMap) :
    ϕ = ψ := by cases ϕ; cases ψ; cases h; rfl

instance instFunLike : FunLike (C.IntegralForms n) (C.Forms n) A where
  coe ϕ := ϕ.toRightLinearMap
  coe_injective _ _ h := ext_map (LinearMap.ext (congrFun h))

@[ext] theorem ext {ϕ ψ : C.IntegralForms n} (h : ∀ ω, ϕ ω = ψ ω) : ϕ = ψ := DFunLike.ext ϕ ψ h
@[simp] theorem coe_toRightLinearMap (ϕ : C.IntegralForms n) : ⇑ϕ.toRightLinearMap = ϕ := by rfl
@[simp] theorem map_add (ϕ : C.IntegralForms n) (ω η : C.Forms n) : ϕ (ω + η) = ϕ ω + ϕ η :=
  ϕ.toRightLinearMap.map_add ω η
@[simp] theorem map_zero (ϕ : C.IntegralForms n) : ϕ 0 = 0 := ϕ.toRightLinearMap.map_zero
@[simp] theorem map_neg (ϕ : C.IntegralForms n) (ω : C.Forms n) : ϕ (-ω) = -ϕ ω :=
  ϕ.toRightLinearMap.map_neg ω
@[simp] theorem map_sub (ϕ : C.IntegralForms n) (ω η : C.Forms n) : ϕ (ω - η) = ϕ ω - ϕ η :=
  ϕ.toRightLinearMap.map_sub ω η
@[simp] theorem map_op_smul (ϕ : C.IntegralForms n) (a : A) (ω : C.Forms n) :
    ϕ (op a • ω) = ϕ ω * a := ϕ.toRightLinearMap.map_smul (op a) ω
@[simp] theorem map_smul_base (ϕ : C.IntegralForms n) (c : k) (ω : C.Forms n) :
    ϕ (c • ω) = c • ϕ ω := by
  rw [Forms.smul_base_eq_op_algebraMap_smul, map_op_smul, ← Algebra.commutes, Algebra.smul_def]
@[simp] theorem map_sum {ι : Type*} (ϕ : C.IntegralForms n) (s : Finset ι) (f : ι → C.Forms n) :
    ϕ (∑ i ∈ s, f i) = ∑ i ∈ s, ϕ (f i) := _root_.map_sum ϕ.toRightLinearMap f s

instance instAddCommGroup : AddCommGroup (C.IntegralForms n) where
  zero := ⟨0⟩
  add ϕ ψ := ⟨ϕ.toRightLinearMap + ψ.toRightLinearMap⟩
  neg ϕ := ⟨-ϕ.toRightLinearMap⟩
  sub ϕ ψ := ⟨ϕ.toRightLinearMap - ψ.toRightLinearMap⟩
  nsmul m ϕ := ⟨m • ϕ.toRightLinearMap⟩
  zsmul m ϕ := ⟨m • ϕ.toRightLinearMap⟩
  add_assoc _ _ _ := ext_map (add_assoc _ _ _)
  zero_add _ := ext_map (zero_add _)
  add_zero _ := ext_map (add_zero _)
  add_comm _ _ := ext_map (add_comm _ _)
  neg_add_cancel _ := ext_map (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_map (sub_eq_add_neg _ _)
  nsmul_zero _ := ext_map (zero_nsmul _)
  nsmul_succ m ϕ := ext_map (succ_nsmul ϕ.toRightLinearMap m)
  zsmul_zero' _ := ext_map (zero_zsmul _)
  zsmul_succ' m ϕ := ext_map (SubNegMonoid.zsmul_succ' m ϕ.toRightLinearMap)
  zsmul_neg' m ϕ := ext_map (SubNegMonoid.zsmul_neg' m ϕ.toRightLinearMap)

@[simp] theorem zero_apply (ω : C.Forms n) : (0 : C.IntegralForms n) ω = 0 := by rfl
@[simp] theorem add_apply (ϕ ψ : C.IntegralForms n) (ω : C.Forms n) : (ϕ + ψ) ω = ϕ ω + ψ ω := by
  rfl
@[simp] theorem neg_apply (ϕ : C.IntegralForms n) (ω : C.Forms n) : (-ϕ) ω = -ϕ ω := by rfl
@[simp] theorem sub_apply (ϕ ψ : C.IntegralForms n) (ω : C.Forms n) : (ϕ - ψ) ω = ϕ ω - ψ ω := by
  rfl

instance instModuleLeft : Module A (C.IntegralForms n) where
  smul a ϕ :=
    ⟨{ toFun := fun ω ↦ a * ϕ ω, map_add' := fun _ _ ↦ by rw [map_add, mul_add],
       map_smul' := fun b ω ↦ by
         induction b using MulOpposite.rec' with
         | h c => change a * ϕ (op c • ω) = (a * ϕ ω) * c; rw [map_op_smul, mul_assoc] }⟩
  one_smul ϕ := ext fun ω ↦ one_mul (ϕ ω)
  mul_smul a b ϕ := ext fun ω ↦ mul_assoc a b (ϕ ω)
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add a ϕ ψ := ext fun ω ↦ mul_add a (ϕ ω) (ψ ω)
  add_smul a b ϕ := ext fun ω ↦ add_mul a b (ϕ ω)
  zero_smul ϕ := ext fun ω ↦ zero_mul (ϕ ω)

@[simp] theorem smul_left_apply (a : A) (ϕ : C.IntegralForms n) (ω : C.Forms n) :
    (a • ϕ) ω = a * ϕ ω := by rfl

instance instModuleRight : Module Aᵐᵒᵖ (C.IntegralForms n) where
  smul b ϕ :=
    ⟨{ toFun := fun ω ↦ ϕ (b.unop • ω), map_add' := fun _ _ ↦ by rw [smul_add, map_add],
       map_smul' := fun c _ ↦ by rw [smul_comm]; exact ϕ.toRightLinearMap.map_smul c _ }⟩
  one_smul ϕ := ext fun ω ↦ by change ϕ ((1 : A) • ω) = ϕ ω; rw [one_smul]
  mul_smul b₁ b₂ ϕ := ext fun ω ↦ by
    change ϕ ((b₂.unop * b₁.unop) • ω) = ϕ (b₂.unop • (b₁.unop • ω)); rw [mul_smul]
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul b₁ b₂ ϕ := ext fun ω ↦ by
    change ϕ ((b₁.unop + b₂.unop) • ω) = ϕ (b₁.unop • ω) + ϕ (b₂.unop • ω); rw [add_smul, map_add]
  zero_smul ϕ := ext fun ω ↦ by change ϕ ((0 : A) • ω) = 0; rw [zero_smul, map_zero]

@[simp] theorem smul_right_apply (b : A) (ϕ : C.IntegralForms n) (ω : C.Forms n) :
    (op b • ϕ) ω = ϕ (b • ω) := by rfl

/-- Base `k`-module structure on `C.IntegralForms n` via `Module.compHom` along `algebraMap k A`
for diamond-free agreement at `A = k`. -/
instance instModuleBase : Module k (C.IntegralForms n) :=
  Module.compHom (C.IntegralForms n) (algebraMap k A)

@[simp] theorem smul_base_apply (c : k) (ϕ : C.IntegralForms n) (ω : C.Forms n) :
    (c • ϕ) ω = c • ϕ ω := by change algebraMap k A c * ϕ ω = c • ϕ ω; rw [Algebra.smul_def]

instance instIsScalarTowerLeft : IsScalarTower k A (C.IntegralForms n) where
  smul_assoc c a ϕ := by
    change (c • a) • ϕ = algebraMap k A c • (a • ϕ); rw [Algebra.smul_def, mul_smul]

instance instIsScalarTowerRight : IsScalarTower k Aᵐᵒᵖ (C.IntegralForms n) where
  smul_assoc c b ϕ := by
    induction b using MulOpposite.rec' with
    | h a =>
      exact ext fun ω ↦ by
        rw [smul_base_apply, smul_right_apply, ← op_smul, smul_right_apply, smul_assoc,
          map_smul_base]

instance instSMulCommClassBimodule : SMulCommClass A Aᵐᵒᵖ (C.IntegralForms n) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩
instance instSMulCommClassBaseLeft : SMulCommClass k A (C.IntegralForms n) :=
  ⟨fun c a ϕ ↦ ext fun ω ↦ by
    rw [smul_base_apply, smul_left_apply, smul_left_apply, smul_base_apply, mul_smul_comm]⟩
instance instSMulCommClassBaseRight : SMulCommClass k Aᵐᵒᵖ (C.IntegralForms n) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩

end IntegralForms

/-- Degree-equality cast `C.IntegralForms m ≃ₗ[k] C.IntegralForms n`. -/
def integralFormsCast {m n : ℕ} (h : m = n) : C.IntegralForms m ≃ₗ[k] C.IntegralForms n where
  toFun ϕ :=
    ⟨{ toFun := fun ω ↦ ϕ (C.formsCast h.symm ω), map_add' := fun _ _ ↦ by simp,
       map_smul' := fun b ω ↦ by
         induction b using MulOpposite.rec' with
         | h a =>
           change ϕ (C.formsCast h.symm (op a • ω)) = ϕ (C.formsCast h.symm ω) * a
           rw [C.formsCast_smul_right, IntegralForms.map_op_smul] }⟩
  invFun ϕ :=
    ⟨{ toFun := fun ω ↦ ϕ (C.formsCast h ω), map_add' := fun _ _ ↦ by simp,
       map_smul' := fun b ω ↦ by
         induction b using MulOpposite.rec' with
         | h a =>
           change ϕ (C.formsCast h (op a • ω)) = ϕ (C.formsCast h ω) * a
           rw [C.formsCast_smul_right, IntegralForms.map_op_smul] }⟩
  left_inv _ := IntegralForms.ext fun _ ↦ rfl
  right_inv _ := IntegralForms.ext fun _ ↦ rfl
  map_add' _ _ := IntegralForms.ext fun _ ↦ rfl
  map_smul' _ _ := IntegralForms.ext fun _ ↦ rfl
@[simp] theorem integralFormsCast_apply {m n : ℕ} (h : m = n) (ϕ : C.IntegralForms m)
    (ω : C.Forms n) : C.integralFormsCast h ϕ ω = ϕ (C.formsCast h.symm ω) := by rfl
@[simp] theorem integralFormsCast_rfl {n : ℕ} (ϕ : C.IntegralForms n) :
    C.integralFormsCast rfl ϕ = ϕ := by rfl
@[simp] theorem integralFormsCast_symm {m n : ℕ} (h : m = n) :
    (C.integralFormsCast h).symm = C.integralFormsCast h.symm := by rfl
@[simp] theorem integralFormsCast_smul_left {m n : ℕ} (h : m = n) (a : A)
    (ϕ : C.IntegralForms m) : C.integralFormsCast h (a • ϕ) = a • C.integralFormsCast h ϕ := by rfl
@[simp] theorem integralFormsCast_smul_right {m n : ℕ} (h : m = n) (a : A)
    (ϕ : C.IntegralForms m) :
    C.integralFormsCast h (op a • ϕ) = op a • C.integralFormsCast h ϕ := by rfl

/-- Unit degree-`0` integral form `1 ∈ ℐ₀ A ≅ A`, sending `C.formsZeroEquiv a` to `a`. -/
noncomputable def unitIntegralForm : C.IntegralForms 0 :=
  ⟨{ toFun := C.formsZeroEquiv.symm, map_add' := map_add C.formsZeroEquiv.symm,
     map_smul' := fun b ω ↦ C.formsZeroEquiv_symm_op_smul b.unop ω }⟩
@[simp] theorem unitIntegralForm_formsZeroEquiv (a : A) :
    C.unitIntegralForm (C.formsZeroEquiv a) = a := C.formsZeroEquiv.symm_apply_apply a

/-- Canonical `k`-linear equivalence `C.IntegralForms 0 ≃ₗ[k] A` given by evaluation at
`C.formsZeroEquiv 1`. -/
noncomputable def integralFormsZeroEquiv : C.IntegralForms 0 ≃ₗ[k] A where
  toFun ϕ := ϕ (C.formsZeroEquiv 1)
  invFun a := a • C.unitIntegralForm
  left_inv ϕ := IntegralForms.ext fun ω ↦ by
    have hω : ω = op (C.formsZeroEquiv.symm ω) • C.formsZeroEquiv 1 := by
      rw [← C.formsZeroEquiv_smul_right, one_mul, LinearEquiv.apply_symm_apply]
    conv_rhs => rw [hω]
    rw [IntegralForms.smul_left_apply, IntegralForms.map_op_smul]; rfl
  right_inv a := by simp
  map_add' _ _ := rfl
  map_smul' c ϕ := IntegralForms.smul_base_apply c ϕ (C.formsZeroEquiv 1)
@[simp] theorem integralFormsZeroEquiv_apply (ϕ : C.IntegralForms 0) :
    C.integralFormsZeroEquiv ϕ = ϕ (C.formsZeroEquiv 1) := by rfl
@[simp] theorem integralFormsZeroEquiv_symm_apply (a : A) :
    C.integralFormsZeroEquiv.symm a = a • C.unitIntegralForm := by rfl
theorem integralFormsZeroEquiv_unitIntegralForm :
    C.integralFormsZeroEquiv C.unitIntegralForm = 1 := by
  rw [integralFormsZeroEquiv_apply, unitIntegralForm_formsZeroEquiv]

/-- Canonical `A`-bimodule equivalence `C.IntegralForms 0 ≃ A`. -/
noncomputable def integralFormsZeroBimoduleEquiv : BimoduleEquiv k A (C.IntegralForms 0) A where
  toLinearEquiv := C.integralFormsZeroEquiv
  map_smul_left' a ϕ := IntegralForms.smul_left_apply a ϕ (C.formsZeroEquiv 1)
  map_smul_right' a ϕ := by
    rw [integralFormsZeroEquiv_apply, integralFormsZeroEquiv_apply, IntegralForms.smul_right_apply]
    have heq : a • C.formsZeroEquiv 1 = op a • C.formsZeroEquiv 1 := by
      rw [← C.formsZeroEquiv_smul_left, ← C.formsZeroEquiv_smul_right, mul_one, one_mul]
    rw [heq, IntegralForms.map_op_smul]; rfl

/-- Contraction `ϕ · ω : C.IntegralForms m` of `ϕ : C.IntegralForms (n + m)` with `ω : C.Forms n`,
defined by `(ϕ · ω)(ω') = ϕ (ω ∧ ω')`. -/
def contractForms {n m : ℕ} (ϕ : C.IntegralForms (n + m)) (ω : C.Forms n) :
    C.IntegralForms m where
  toRightLinearMap :=
    { toFun := fun ω' ↦ ϕ (C.wedge ω ω')
      map_add' := fun _ _ ↦ by rw [C.wedge_add_right, IntegralForms.map_add]
      map_smul' := fun b _ ↦ by rw [← op_unop b, C.wedge_op_smul, IntegralForms.map_op_smul]; rfl }
@[simp] theorem contractForms_apply {n m : ℕ} (ϕ : C.IntegralForms (n + m)) (ω : C.Forms n)
    (ω' : C.Forms m) : C.contractForms ϕ ω ω' = ϕ (C.wedge ω ω') := by rfl
@[simp] theorem contractForms_add_left {n m : ℕ} (ϕ ψ : C.IntegralForms (n + m)) (ω : C.Forms n) :
    C.contractForms (ϕ + ψ) ω = C.contractForms ϕ ω + C.contractForms ψ ω := by rfl
@[simp] theorem contractForms_add_right {n m : ℕ} (ϕ : C.IntegralForms (n + m))
    (ω₁ ω₂ : C.Forms n) :
    C.contractForms ϕ (ω₁ + ω₂) = C.contractForms ϕ ω₁ + C.contractForms ϕ ω₂ :=
  IntegralForms.ext fun _ ↦ by simp
@[simp] theorem contractForms_zero_left {n m : ℕ} (ω : C.Forms n) :
    C.contractForms (0 : C.IntegralForms (n + m)) ω = 0 := by rfl
@[simp] theorem contractForms_zero_right {n m : ℕ} (ϕ : C.IntegralForms (n + m)) :
    C.contractForms ϕ (0 : C.Forms n) = 0 := IntegralForms.ext fun _ ↦ by simp
@[simp] theorem contractForms_smul_left {n m : ℕ} (a : A) (ϕ : C.IntegralForms (n + m))
    (ω : C.Forms n) : C.contractForms (a • ϕ) ω = a • C.contractForms ϕ ω := by rfl
@[simp] theorem contractForms_op_smul_right {n m : ℕ} (a : A) (ϕ : C.IntegralForms (n + m))
    (ω : C.Forms n) : C.contractForms ϕ (op a • ω) = op a • C.contractForms ϕ ω :=
  IntegralForms.ext fun ω' ↦ by
    change ϕ (C.wedge (op a • ω) ω') = ϕ (C.wedge ω (a • ω')); rw [C.op_smul_wedge]
@[simp] theorem contractForms_smul_base_left {n m : ℕ} (c : k) (ϕ : C.IntegralForms (n + m))
    (ω : C.Forms n) : C.contractForms (c • ϕ) ω = c • C.contractForms ϕ ω := by rfl
@[simp] theorem contractForms_smul_base_right {n m : ℕ} (c : k) (ϕ : C.IntegralForms (n + m))
    (ω : C.Forms n) : C.contractForms ϕ (c • ω) = c • C.contractForms ϕ ω :=
  IntegralForms.ext fun _ ↦ by simp
theorem contractForms_formsZeroEquiv_one {m : ℕ} (ϕ : C.IntegralForms (0 + m)) :
    C.contractForms ϕ (C.formsZeroEquiv 1) = C.integralFormsCast (Nat.zero_add m) ϕ :=
  IntegralForms.ext fun _ ↦ congrArg ϕ <| Forms.ext <| by simp
theorem contractForms_contractForms {m n p : ℕ} (ϕ : C.IntegralForms (m + n + p))
    (ω : C.Forms m) (η : C.Forms n) :
    C.contractForms (C.contractForms (C.integralFormsCast (by omega) ϕ) ω) η =
      C.contractForms ϕ (C.wedge ω η) :=
  IntegralForms.ext fun _ ↦ congrArg ϕ <| Forms.ext <| by simp [mul_assoc]

/-- A divergence (hom-connection) on `C`: a `k`-linear map `nabla : ℐ₁ A →ₗ[k] A` obeying the
right Leibniz rule `nabla (op a • ϕ) = nabla ϕ * a + ϕ (d (ι a))`. -/
structure Divergence : Type (max u v) where
  /-- Underlying `k`-linear map `C.IntegralForms 1 →ₗ[k] A`. -/
  toLinearMap : C.IntegralForms 1 →ₗ[k] A
  /-- Right Leibniz rule `nabla (ϕ · a) = nabla ϕ * a + ϕ (d a)`. -/
  leibniz (ϕ : C.IntegralForms 1) (a : A) :
    toLinearMap (op a • ϕ) = toLinearMap ϕ * a + ϕ (C.diff 0 (C.formsZeroEquiv a))

namespace Divergence
variable {C}

instance instFunLike : FunLike C.Divergence (C.IntegralForms 1) A where
  coe nabla := nabla.toLinearMap
  coe_injective nabla₁ nabla₂ h := by
    cases nabla₁; cases nabla₂; congr; exact LinearMap.ext (congrFun h)
instance instLinearMapClass : LinearMapClass C.Divergence k (C.IntegralForms 1) A where
  map_add nabla := nabla.toLinearMap.map_add
  map_smulₛₗ nabla := nabla.toLinearMap.map_smul
@[ext] theorem ext {nabla₁ nabla₂ : C.Divergence} (h : ∀ ϕ, nabla₁ ϕ = nabla₂ ϕ) :
    nabla₁ = nabla₂ := DFunLike.ext nabla₁ nabla₂ h
@[simp] theorem coe_toLinearMap (nabla : C.Divergence) : ⇑nabla.toLinearMap = nabla := by rfl
theorem leibniz_apply (nabla : C.Divergence) (ϕ : C.IntegralForms 1) (a : A) :
    nabla (op a • ϕ) = nabla ϕ * a + ϕ (C.diff 0 (C.formsZeroEquiv a)) := nabla.leibniz ϕ a

/-- Canonical higher-degree extension `nablaₙ : ℐₙ₊₁ A →ₗ[k] ℐₙ A` of a divergence `nabla`,
defined by `(nablaₙ ϕ)(ω) = nabla (ϕ · ω) + (-1) ^ (n + 1) • ϕ (d ω)`. -/
def extend (nabla : C.Divergence) (n : ℕ) : C.IntegralForms (n + 1) →ₗ[k] C.IntegralForms n where
  toFun ϕ :=
    ⟨{ toFun := fun ω ↦ nabla (C.contractForms ϕ ω) + (-1 : k) ^ (n + 1) • ϕ (C.diff n ω)
       map_add' := fun _ _ ↦ by
         simp only [C.contractForms_add_right, map_add, IntegralForms.map_add, smul_add]; abel
       map_smul' := fun b ω ↦ by
         induction b using MulOpposite.rec' with
         | h a =>
           change nabla (C.contractForms ϕ (op a • ω)) +
               (-1 : k) ^ (n + 1) • ϕ (C.diff n (op a • ω)) =
             (nabla (C.contractForms ϕ ω) + (-1 : k) ^ (n + 1) • ϕ (C.diff n ω)) * a
           rw [C.contractForms_op_smul_right, nabla.leibniz_apply, C.diff_op_smul,
             IntegralForms.map_add, IntegralForms.map_op_smul, IntegralForms.map_smul_base,
             smul_add, ← mul_smul, C.contractForms_apply, add_mul, smul_mul_assoc]
           have hsign : (-1 : k) ^ (n + 1) * (-1 : k) ^ n = -1 := by
             rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]; simp
           rw [hsign, neg_one_smul]; abel }⟩
  map_add' ϕ ψ := IntegralForms.ext fun ω ↦ by
    change nabla (C.contractForms (ϕ + ψ) ω) + (-1 : k) ^ (n + 1) • (ϕ + ψ) (C.diff n ω) =
      (nabla (C.contractForms ϕ ω) + (-1 : k) ^ (n + 1) • ϕ (C.diff n ω)) +
        (nabla (C.contractForms ψ ω) + (-1 : k) ^ (n + 1) • ψ (C.diff n ω))
    simp only [C.contractForms_add_left, map_add, IntegralForms.add_apply, smul_add]; abel
  map_smul' c ϕ := IntegralForms.ext fun ω ↦ by
    rw [RingHom.id_apply, IntegralForms.smul_base_apply]
    change nabla (C.contractForms (c • ϕ) ω) + (-1 : k) ^ (n + 1) • (c • ϕ) (C.diff n ω) =
      c • (nabla (C.contractForms ϕ ω) + (-1 : k) ^ (n + 1) • ϕ (C.diff n ω))
    simp only [C.contractForms_smul_base_left, map_smul, IntegralForms.smul_base_apply, smul_add,
      smul_comm ((-1 : k) ^ (n + 1)) c]
@[simp] theorem extend_apply (nabla : C.Divergence) (n : ℕ) (ϕ : C.IntegralForms (n + 1))
    (ω : C.Forms n) :
    nabla.extend n ϕ ω = nabla (C.contractForms ϕ ω) + (-1 : k) ^ (n + 1) • ϕ (C.diff n ω) := by
  rfl
theorem extend_zero_formsZeroEquiv_one (nabla : C.Divergence) (ϕ : C.IntegralForms 1) :
    nabla.extend 0 ϕ (C.formsZeroEquiv 1) = nabla ϕ := by
  have hd1 : C.diff 0 (C.formsZeroEquiv 1) = 0 := Forms.ext <| by
    change C.d (C.ι 1) = 0; rw [map_one, C.isDGA.d_one]
  rw [extend_apply, hd1, IntegralForms.map_zero, smul_zero, add_zero,
    C.contractForms_formsZeroEquiv_one, C.integralFormsCast_rfl]

/-- Brzeziński's graded Leibniz rule for higher divergences:
`nablaₙ (ϕ · ω) = nablaₘ₊ₙ(ϕ) · ω + (-1) ^ (m + n) • (ϕ · d ω)`. -/
theorem extend_contractForms (nabla : C.Divergence) {m n : ℕ} (ϕ : C.IntegralForms (m + n + 1))
    (ω : C.Forms m) :
    nabla.extend n (C.contractForms (C.integralFormsCast (by omega) ϕ) ω) =
      C.contractForms (nabla.extend (m + n) ϕ) ω +
        (-1 : k) ^ (m + n) •
          C.contractForms (C.integralFormsCast (by omega) ϕ) (C.diff m ω) := by
  ext ω'
  simp only [extend_apply, C.contractForms_contractForms, IntegralForms.add_apply,
    IntegralForms.smul_base_apply, C.contractForms_apply, C.diff_wedge, IntegralForms.map_add,
    IntegralForms.map_smul_base, C.integralFormsCast_apply, smul_add, ← mul_smul]
  let t0 : A := nabla (C.contractForms (n := m + n) (m := 1) ϕ (C.wedge (m := m) (n := n) ω ω'))
  let t1 : A := ϕ (C.formsCast (by omega : (m + 1) + n = m + n + 1) (C.wedge (C.diff m ω) ω'))
  let t2 : A := ϕ (C.formsCast (by omega : m + (n + 1) = m + n + 1) (C.wedge ω (C.diff n ω')))
  have ht1 : ϕ (C.formsCast (by omega : m + 1 + n = m + n + 1) (C.wedge (C.diff m ω) ω')) = t1 :=
    rfl
  rw [ht1]
  change t0 + (-1 : k) ^ (n + 1) • t2 =
    (t0 + ((-1 : k) ^ (m + n + 1) • t1 + ((-1 : k) ^ (m + n + 1) * (-1 : k) ^ m) • t2)) +
      (-1 : k) ^ (m + n) • t1
  have hcancel : (-1 : k) ^ (m + n + 1) • t1 + (-1 : k) ^ (m + n) • t1 = 0 := by
    rw [← add_smul, pow_succ, mul_neg, mul_one, neg_add_cancel, zero_smul]
  have hsign : (-1 : k) ^ (m + n + 1) * (-1 : k) ^ m = (-1 : k) ^ (n + 1) := by
    rw [← pow_add, show m + n + 1 + m = 2 * m + (n + 1) by omega, pow_add, pow_mul]; simp
  rw [hsign]
  calc
    t0 + (-1 : k) ^ (n + 1) • t2 = (t0 + (-1 : k) ^ (n + 1) • t2) +
        ((-1 : k) ^ (m + n + 1) • t1 + (-1 : k) ^ (m + n) • t1) := by rw [hcancel, add_zero]
    _ = _ := by abel

/-- Curvature factorization `(nablaₙ ∘ nablaₙ₊₁)(ψ)(ω) = (nabla ∘ nabla₁)(ψ · ω)`. -/
theorem extend_extend_apply (nabla : C.Divergence) (n : ℕ) (ψ : C.IntegralForms (n + 2))
    (ω : C.Forms n) :
    nabla.extend n (nabla.extend (n + 1) ψ) ω =
      nabla (nabla.extend 1 (C.contractForms (C.integralFormsCast (by omega) ψ) ω)) := by
  have hgl := nabla.extend_contractForms (m := n) (n := 1) ψ ω
  have hcongr := congrArg nabla hgl
  rw [map_add, map_smul] at hcongr
  rw [extend_apply, extend_apply, C.diff_diff, IntegralForms.map_zero, smul_zero, add_zero, hcongr]
  have heq : C.contractForms
      (C.integralFormsCast (by omega : n + 1 + 1 = (n + 1) + 1) ψ) (C.diff n ω) =
      C.contractForms (n := n + 1) (m := 1) ψ (C.diff n ω) :=
    IntegralForms.ext fun _ ↦ congrArg ψ (Forms.ext rfl)
  rw [heq]

/-- Flatness of a divergence: `nablaₙ ∘ nablaₙ₊₁ = 0` for all `n : ℕ` so `(ℐ A, nabla)` forms a
chain complex. -/
def IsFlat (nabla : C.Divergence) : Prop :=
  ∀ n : ℕ, (nabla.extend n).comp (nabla.extend (n + 1)) = 0
theorem isFlat_def (nabla : C.Divergence) :
    nabla.IsFlat = ∀ n : ℕ, (nabla.extend n).comp (nabla.extend (n + 1)) = 0 := by rfl
@[simp, grind =] theorem isFlat_iff (nabla : C.Divergence) :
    nabla.IsFlat ↔ nabla.toLinearMap.comp (nabla.extend 1) = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun ψ ↦ ?_, fun h n ↦ LinearMap.ext fun ψ ↦ ?_⟩
  · have hval := congrArg (fun ϕ : C.IntegralForms 0 ↦ ϕ (C.formsZeroEquiv 1))
      (LinearMap.congr_fun (h 0) ψ)
    rw [LinearMap.comp_apply, extend_zero_formsZeroEquiv_one] at hval; exact hval
  · exact IntegralForms.ext fun ω ↦ by
      rw [LinearMap.comp_apply, nabla.extend_extend_apply n ψ ω]; exact LinearMap.congr_fun h _

/-- Canonical integral map `Λ : A →ₗ[k] A ⧸ range nabla` onto the cokernel of `nabla`. -/
def integralMap (nabla : C.Divergence) : A →ₗ[k] A ⧸ LinearMap.range nabla.toLinearMap :=
  Submodule.mkQ (LinearMap.range nabla.toLinearMap)
@[simp] theorem integralMap_apply (nabla : C.Divergence) (a : A) :
    nabla.integralMap a = Submodule.Quotient.mk a := by rfl

end Divergence
end DifferentialCalculus
end DifferentialCalculus

end Papers.arxiv_2511_15113
