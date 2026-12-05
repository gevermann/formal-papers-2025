module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative Shift Spectra, Sufficiency, and Descending Intersection Chains

This module develops under standard Lean axioms the foundational machinery, sufficiency theorems,
and descending intersection chain decompositions for subspaces of finite field extensions whose
nonzero multiplicative shifts attain every intersection dimension from `0` up to the subspace
dimension (Castello–Polverino–Zullo, *J. Combin. Theory Ser. A* **212** (2025), 106005,
Theorem 1.2), supporting the two-row rank-metric classification theorem of Castello, Santonastaso,
and Scotti (`arXiv:2512.13162v1`).

Given an extension of fields `E / F` with `E` finite of degree `m = Module.finrank F E` and an
`F`-subspace `S : Submodule F E` of dimension `ℓ = Module.finrank F S` (`1 ≤ ℓ`, `2 * ℓ ≤ m`),
we define the scaled subspaces `smulSubspace α S = α S` (`α : E`) and the cyclic intersection
spectrum
`cyclicInterSpectrum S = { d : ℕ | ∃ α : E, α ≠ 0 ∧ Module.finrank F ↥(S ⊓ smulSubspace α S) = d }`,
prove sufficiency for both cyclic power-span (Type 1) and hybrid quadratic-power (Type 2) subspaces,
and establish the stabilizer-field and descending intersection chain decompositions used in the
necessity proof in `Papers.arxiv_2512_13162.SubspaceSpectrumClassif`.

## Main declarations

* `Papers.arxiv_2512_13162.smulSubspace`, `Papers.arxiv_2512_13162.cyclicInterSpectrum`,
  `Papers.arxiv_2512_13162.two_mul_finrank_le_add_one_of_le_intermediateField`:
  left-multiplication scaling `α S`, cyclic intersection spectrum, and intermediate-field dimension
  bound when `1 ∈ cyclicInterSpectrum S`.
* `Papers.arxiv_2512_13162.existsUnique_intermediateField_finrank_two`,
  `Papers.arxiv_2512_13162.eq_frobeniusPow_two_of_finrank_eq_two`,
  `Papers.arxiv_2512_13162.quadraticBasisOfNotMemBot`,
  `Papers.arxiv_2512_13162.span_typeTwo_eq_span_quadratic_basis`: existence, uniqueness,
  Frobenius-power form, and `{1, ξ}` `F`-basis of the quadratic intermediate field `K` when
  `Module.finrank F E` is even.
* `Papers.arxiv_2512_13162.zero_mem_cyclicInterSpectrum`: pigeonhole existence of a disjoint
  nonzero multiplicative shift whenever `1 ≤ Module.finrank F S` and
  `2 * Module.finrank F S ≤ Module.finrank F E`.
* `Papers.arxiv_2512_13162.linearIndependent_pow_of_le_finrank_adjoin`,
  `Papers.arxiv_2512_13162.finrank_span_pow_of_le_finrank_adjoin`,
  `Papers.arxiv_2512_13162.cyclicInterSpectrum_eq_Icc_of_typeOne`,
  `Papers.arxiv_2512_13162.cyclicInterSpectrum_eq_Icc_of_typeTwo`: power-span dimension formulas
  and sufficiency of the Type 1 and Type 2 subspace families.
* `Papers.arxiv_2512_13162.stabilizerField`, `Papers.arxiv_2512_13162.promoteSubmodule`,
  `Papers.arxiv_2512_13162.finrank_restrictScalars_eq`,
  `Papers.arxiv_2512_13162.two_le_finrank_of_notMem_bot`,
  `Papers.arxiv_2512_13162.descChain`, `Papers.arxiv_2512_13162.descChain_eq_bot_structure`,
  `Papers.arxiv_2512_13162.descChain_ne_bot_structure`: multiplicative stabilizer intermediate
  fields and polymorphic descending intersection chain structure theorems.

## Source correspondence

* `main.tex`, proof of `\label{thm:classrankmetricFWS}` (lines
  1951–1961), invoking Castello–Polverino–Zullo (2025), Theorem 1.2:
  `existsUnique_intermediateField_finrank_two`, `quadraticBasisOfNotMemBot`,
  `span_typeTwo_eq_span_quadratic_basis`, `cyclicInterSpectrum_eq_Icc_of_typeOne`,
  `cyclicInterSpectrum_eq_Icc_of_typeTwo`, `descChain_eq_bot_structure`,
  `descChain_ne_bot_structure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_13162

/-! ### 1. Scaled Subspaces and the Cyclic Intersection Spectrum -/

section SmulSubspace

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Left-multiplication scaling `α S` of an `F`-subspace `S : Submodule F E` by `α : E`, defined as
the image of `S` under `LinearMap.mulLeft F α`. -/
def smulSubspace (α : E) (S : Submodule F E) : Submodule F E :=
  S.map (LinearMap.mulLeft F α)

/-- Definitional unfolding of `smulSubspace`. -/
theorem smulSubspace_def (α : E) (S : Submodule F E) :
    smulSubspace α S = S.map (LinearMap.mulLeft F α) := by rfl

/-- Membership in `smulSubspace α S`: `x ∈ smulSubspace α S` iff `x = α * y` for some `y ∈ S`. -/
@[simp, grind =] theorem mem_smulSubspace {α : E} {S : Submodule F E} {x : E} :
    x ∈ smulSubspace α S ↔ ∃ y ∈ S, α * y = x := by exact Submodule.mem_map

/-- Scaling an `F`-subspace by `1 : E` leaves it unchanged. -/
@[simp] theorem smulSubspace_one (S : Submodule F E) : smulSubspace (1 : E) S = S := by
  ext x; simp

/-- Multiplicativity of `smulSubspace`: `(α * β) S = α (β S)`. -/
theorem smulSubspace_mul (α β : E) (S : Submodule F E) :
    smulSubspace (α * β) S = smulSubspace α (smulSubspace β S) := by
  ext x; simp only [mem_smulSubspace]
  exact ⟨fun ⟨y, hy, hx⟩ ↦ ⟨β * y, ⟨y, hy, rfl⟩, hx ▸ (mul_assoc α β y).symm⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hx⟩ ↦ ⟨y, hy, hx ▸ mul_assoc α β y⟩⟩

/-- Commutativity of successive `smulSubspace` scalings in the commutative field `E`. -/
theorem smulSubspace_comm (α β : E) (S : Submodule F E) :
    smulSubspace α (smulSubspace β S) = smulSubspace β (smulSubspace α S) := by
  rw [← smulSubspace_mul, mul_comm, smulSubspace_mul]

/-- Scaling by `α⁻¹` undoes scaling by a nonzero `α : E`. -/
@[simp] theorem smulSubspace_inv_smulSubspace {α : E} (hα : α ≠ 0) (S : Submodule F E) :
    smulSubspace α⁻¹ (smulSubspace α S) = S := by
  rw [← smulSubspace_mul, inv_mul_cancel₀ hα, smulSubspace_one]

/-- Scaling by a nonzero `α : E` undoes scaling by `α⁻¹`. -/
@[simp] theorem smulSubspace_smulSubspace_inv {α : E} (hα : α ≠ 0) (S : Submodule F E) :
    smulSubspace α (smulSubspace α⁻¹ S) = S := by
  rw [← smulSubspace_mul, mul_inv_cancel₀ hα, smulSubspace_one]

/-- Monotonicity of `smulSubspace α` with respect to submodule inclusion. -/
theorem smulSubspace_mono (α : E) {S T : Submodule F E} (h : S ≤ T) :
    smulSubspace α S ≤ smulSubspace α T := Submodule.map_mono h

/-- `smulSubspace` distributes over suprema of submodules. -/
theorem smulSubspace_sup (α : E) (S T : Submodule F E) :
    smulSubspace α (S ⊔ T) = smulSubspace α S ⊔ smulSubspace α T := Submodule.map_sup _ _ _

/-- For `α ≠ 0`, `smulSubspace α` distributes over intersections of submodules. -/
theorem smulSubspace_inf_of_ne_zero {α : E} (hα : α ≠ 0) (S T : Submodule F E) :
    smulSubspace α (S ⊓ T) = smulSubspace α S ⊓ smulSubspace α T :=
  Submodule.map_inf _ (mul_right_injective₀ hα)

/-- Scaling a span `Submodule.span F s` equals spanning the scaled set `(α * ·) '' s`. -/
theorem smulSubspace_span (α : E) (s : Set E) :
    smulSubspace α (Submodule.span F s) = Submodule.span F ((α * ·) '' s) :=
  LinearMap.map_span _ _

/-- Restricting scalars from an intermediate field `K` to `F` commutes with `smulSubspace`. -/
theorem restrictScalars_smulSubspace (K : IntermediateField F E) (α : E) (U : Submodule K E) :
    (smulSubspace α U).restrictScalars F = smulSubspace α (U.restrictScalars F) := by ext x; simp

/-- Dimension over `F` of a `K`-submodule `U : Submodule K E` restricted to `F`. -/
theorem finrank_restrictScalars_eq (K : IntermediateField F E) (U : Submodule K E) :
    Module.finrank F ↥(U.restrictScalars F) = Module.finrank F K * Module.finrank K U := by
  change Module.finrank F ↥U = _; exact (Module.finrank_mul_finrank F K ↥U).symm

/-- Canonical `F`-linear equivalence `S ≃ₗ[F] smulSubspace α S` for `α ≠ 0`, given by left
multiplication by `α`. -/
def smulSubspaceEquiv {α : E} (hα : α ≠ 0) (S : Submodule F E) :
    S ≃ₗ[F] smulSubspace α S where
  toFun x := ⟨α * x.1, by exact mem_smulSubspace.mpr ⟨x.1, x.2, rfl⟩⟩
  map_add' x y := by exact Subtype.ext (mul_add α x.1 y.1)
  map_smul' c x := by exact Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])
  invFun y := ⟨α⁻¹ * y.1, by
    rcases mem_smulSubspace.mp y.2 with ⟨z, hz, hy⟩
    rwa [← hy, inv_mul_cancel_left₀ hα]⟩
  left_inv x := by exact Subtype.ext (inv_mul_cancel_left₀ hα x.1)
  right_inv y := by exact Subtype.ext (mul_inv_cancel_left₀ hα y.1)

/-- Scaling by a nonzero element `α : E` preserves `Module.finrank F`. -/
@[simp] theorem finrank_smulSubspace_of_ne_zero {α : E} (hα : α ≠ 0) (S : Submodule F E) :
    Module.finrank F ↥(smulSubspace α S) = Module.finrank F S :=
  (smulSubspaceEquiv hα S).symm.finrank_eq

/-- Scaling an `F`-subspace `S` by a nonzero element `α ∈ ⊥` leaves `S` fixed. -/
theorem smulSubspace_eq_self_of_mem_bot {α : E} (hα : α ∈ (⊥ : IntermediateField F E))
    (hα0 : α ≠ 0) (S : Submodule F E) :
    smulSubspace α S = S := by
  rw [IntermediateField.mem_bot] at hα; rcases hα with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hα0 (map_zero _)
  ext x; simp only [mem_smulSubspace]
  refine ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ (Algebra.smul_def c y ▸ S.smul_mem c hy),
    fun hx ↦ ⟨c⁻¹ • x, S.smul_mem c⁻¹ hx, ?_⟩⟩
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]

/-- The cyclic intersection spectrum of an `F`-subspace `S : Submodule F E`, consisting of all
dimensions `Module.finrank F ↥(S ⊓ smulSubspace α S)` as `α` ranges over nonzero elements of `E`. -/
def cyclicInterSpectrum (S : Submodule F E) : Set ℕ :=
  { d : ℕ | ∃ α : E, α ≠ 0 ∧ Module.finrank F ↥(S ⊓ smulSubspace α S) = d }

/-- Definitional unfolding of `cyclicInterSpectrum`. -/
theorem cyclicInterSpectrum_def (S : Submodule F E) :
    cyclicInterSpectrum S =
      { d : ℕ | ∃ α : E, α ≠ 0 ∧ Module.finrank F ↥(S ⊓ smulSubspace α S) = d } := by rfl

/-- Membership characterization for `cyclicInterSpectrum S`. -/
@[simp, grind =] theorem mem_cyclicInterSpectrum {S : Submodule F E} {d : ℕ} :
    d ∈ cyclicInterSpectrum S ↔ ∃ α : E, α ≠ 0 ∧ Module.finrank F ↥(S ⊓ smulSubspace α S) = d := by
  rfl

/-- Scaling `S` by any nonzero `c : E` preserves `cyclicInterSpectrum`. -/
@[simp] theorem cyclicInterSpectrum_smulSubspace {c : E} (hc : c ≠ 0) (S : Submodule F E) :
    cyclicInterSpectrum (smulSubspace c S) = cyclicInterSpectrum S := by
  ext d; simp only [mem_cyclicInterSpectrum]
  refine ⟨fun ⟨α, hα, hd⟩ ↦ ⟨α, hα, ?_⟩, fun ⟨α, hα, hd⟩ ↦ ⟨α, hα, ?_⟩⟩
  · rwa [smulSubspace_comm α c S, ← smulSubspace_inf_of_ne_zero hc,
      finrank_smulSubspace_of_ne_zero hc] at hd
  · rw [smulSubspace_comm α c S, ← smulSubspace_inf_of_ne_zero hc,
      finrank_smulSubspace_of_ne_zero hc, hd]

/-- `Module.finrank F S` always belongs to `cyclicInterSpectrum S` (witnessed by `α = 1`). -/
theorem finrank_mem_cyclicInterSpectrum (S : Submodule F E) :
    Module.finrank F S ∈ cyclicInterSpectrum S :=
  ⟨1, one_ne_zero, by rw [smulSubspace_one, inf_idem]⟩

/-- Every element of `cyclicInterSpectrum S` lies in `Set.Icc 0 (Module.finrank F S)`. -/
theorem cyclicInterSpectrum_subset_Icc [FiniteDimensional F E] (S : Submodule F E) :
    cyclicInterSpectrum S ⊆ Set.Icc 0 (Module.finrank F S) := by
  rintro d ⟨α, -, rfl⟩; exact ⟨Nat.zero_le _, Submodule.finrank_mono inf_le_left⟩

/-- Symmetry of intersection dimensions under inversion `α ↦ α⁻¹` for `α ≠ 0`. -/
theorem finrank_inf_smulSubspace_inv {α : E} (hα : α ≠ 0) (S : Submodule F E) :
    Module.finrank F ↥(S ⊓ smulSubspace α⁻¹ S) = Module.finrank F ↥(S ⊓ smulSubspace α S) := by
  have heq : smulSubspace α (S ⊓ smulSubspace α⁻¹ S) = S ⊓ smulSubspace α S := by
    rw [smulSubspace_inf_of_ne_zero hα, smulSubspace_smulSubspace_inv hα, inf_comm]
  rw [← finrank_smulSubspace_of_ne_zero hα (S ⊓ smulSubspace α⁻¹ S), heq]

/-- If `S` lies inside an intermediate field `M : IntermediateField F E` and
`1 ∈ cyclicInterSpectrum S`, then `2 * Module.finrank F S ≤ Module.finrank F M + 1`. -/
theorem two_mul_finrank_le_add_one_of_le_intermediateField [FiniteDimensional F E]
    {S : Submodule F E} {M : IntermediateField F E}
    (hSM : S ≤ M.toSubalgebra.toSubmodule) (h1 : 1 ∈ cyclicInterSpectrum S) :
    2 * Module.finrank F S ≤ Module.finrank F M + 1 := by
  rcases h1 with ⟨α, hα0, hdim1⟩
  by_cases hαM : α ∈ M
  · have hsup_le : S ⊔ smulSubspace α S ≤ M.toSubalgebra.toSubmodule :=
      sup_le hSM (by rintro _ ⟨y, hy, rfl⟩; exact M.mul_mem hαM (hSM hy))
    have hle : Module.finrank F ↥(S ⊔ smulSubspace α S) ≤ Module.finrank F M :=
      Submodule.finrank_mono hsup_le
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S (smulSubspace α S)
    rw [finrank_smulSubspace_of_ne_zero hα0, hdim1] at hgrass; omega
  · exfalso
    have hbot : S ⊓ smulSubspace α S = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxS, hxαS⟩; by_contra hx0
      rcases mem_smulSubspace.mp hxαS with ⟨y, hyS, rfl⟩
      have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
      have hα_eq : α = (α * y) * y⁻¹ := by rw [mul_inv_cancel_right₀ hy0]
      exact hαM (hα_eq ▸ M.mul_mem (hSM hxS) (M.inv_mem (hSM hyS)))
    rw [hbot, finrank_bot] at hdim1; omega

end SmulSubspace

/-! ### 2. Quadratic Intermediate Fields of Even-Degree Extensions -/

section QuadraticIntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- When `E` is finite and `Module.finrank F E` is even, there exists a unique intermediate field
`K : IntermediateField F E` of degree `Module.finrank F K = 2`. -/
theorem existsUnique_intermediateField_finrank_two [Finite E]
    (hEven : Even (Module.finrank F E)) :
    ∃! K : IntermediateField F E, Module.finrank F K = 2 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hdvd : 2 ∣ Module.finrank F E := even_iff_two_dvd.mp hEven
  refine ⟨IntermediateField.frobeniusPow F E 2,
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd, fun K hK ↦ ?_⟩
  rw [IntermediateField.eq_iff_finrank_eq, hK, IntermediateField.finrank_frobeniusPow_of_dvd hdvd]

/-- Over a finite field `F` inside a finite extension `E`, any quadratic intermediate field `K`
(`Module.finrank F K = 2`) equals `IntermediateField.frobeniusPow F E 2`. -/
theorem eq_frobeniusPow_two_of_finrank_eq_two [Finite F] [Finite E]
    {K : IntermediateField F E} (hK : Module.finrank F K = 2) :
    K = IntermediateField.frobeniusPow F E 2 := by
  have hdvd : 2 ∣ Module.finrank F E := by
    let _ : FiniteDimensional F E := Module.Finite.of_finite
    exact ⟨Module.finrank K E, by rw [← hK, (Module.finrank_mul_finrank F K E).symm]⟩
  rw [IntermediateField.eq_iff_finrank_eq, hK, IntermediateField.finrank_frobeniusPow_of_dvd hdvd]

/-- Any quadratic intermediate field `K : IntermediateField F E` (`Module.finrank F K = 2`) contains
an element `ξ ∈ K` outside the base field `⊥`. -/
theorem exists_mem_notMem_bot_of_finrank_eq_two {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) :
    ∃ ξ : E, ξ ∈ K ∧ ξ ∉ (⊥ : IntermediateField F E) := by
  by_contra! h
  have hdvd := IntermediateField.finrank_dvd_of_le_right (h : K ≤ (⊥ : IntermediateField F E))
  rw [hK, IntermediateField.finrank_bot] at hdvd
  exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)

/-- For a quadratic intermediate field `K : IntermediateField F E` (`Module.finrank F K = 2`) and
any `ξ ∈ K` with `ξ ∉ (⊥ : IntermediateField F E)`, the pair `![1, ⟨ξ, hξK⟩]` is an `F`-basis of
`K`. -/
noncomputable def quadraticBasisOfNotMemBot {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} (hξK : ξ ∈ K)
    (hξF : ξ ∉ (⊥ : IntermediateField F E)) :
    Module.Basis (Fin 2) F K := by
  have hli : LinearIndependent F ![(1 : K), ⟨ξ, hξK⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgE : algebraMap F E (g 0) + algebraMap F E (g 1) * ξ = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using congrArg Subtype.val hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hξF
      rw [IntermediateField.mem_bot]
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      apply mul_left_cancel₀ ((map_ne_zero (algebraMap F E)).mpr h1)
      rw [← map_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ h1, neg_one_mul, map_neg]
      linear_combination -hgE
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hgE
      exact (algebraMap F E).injective (hgE.trans (map_zero _).symm)
    fin_cases i <;> assumption
  have _ : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by omega)
  exact basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hK])

@[simp]
theorem quadraticBasisOfNotMemBot_zero {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} (hξK : ξ ∈ K)
    (hξF : ξ ∉ (⊥ : IntermediateField F E)) :
    quadraticBasisOfNotMemBot hK hξK hξF 0 = 1 := by
  simp [quadraticBasisOfNotMemBot]

@[simp]
theorem quadraticBasisOfNotMemBot_one {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} (hξK : ξ ∈ K)
    (hξF : ξ ∉ (⊥ : IntermediateField F E)) :
    (quadraticBasisOfNotMemBot hK hξK hξF 1 : E) = ξ := by
  simp [quadraticBasisOfNotMemBot]

/-- If `K : IntermediateField F E` has degree `2` over `F` and `ξ ∈ K \ ⊥`, then `{1, ξ}` spans
`K` over `F`. -/
theorem span_pair_one_eq_of_finrank_eq_two {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} (hξK : ξ ∈ K)
    (hξF : ξ ∉ (⊥ : IntermediateField F E)) :
    Submodule.span F ({1, ξ} : Set E) = K.toSubalgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro x (rfl | rfl); exacts [K.one_mem, hξK]
  · let b := quadraticBasisOfNotMemBot hK hξK hξF
    have hval := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Fin.sum_univ_two] at hval
    change ((b.repr ⟨x, hx⟩ 0 • b 0 : K) : E) + ((b.repr ⟨x, hx⟩ 1 • b 1 : K) : E) = x at hval
    rw [SetLike.val_smul, SetLike.val_smul, quadraticBasisOfNotMemBot_zero,
      OneMemClass.coe_one, quadraticBasisOfNotMemBot_one] at hval
    exact hval ▸ add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

/-- Explicit `F`-spanning set `{lam ^ l} ∪ ⋃ i : Fin l, {lam ^ i, ξ * lam ^ i}` for the Type 2
subspace `(Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
Submodule.span F {lam ^ l}` whenever `Module.finrank F K = 2` and `ξ ∈ K \ ⊥`. -/
theorem span_typeTwo_eq_span_quadratic_basis {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} (hξK : ξ ∈ K)
    (hξF : ξ ∉ (⊥ : IntermediateField F E)) (l : ℕ) (lam : E) :
    (Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
        Submodule.span F {lam ^ l} =
      Submodule.span F
        (({lam ^ l} : Set E) ∪ ⋃ i : Fin l, ({lam ^ (i : ℕ), ξ * lam ^ (i : ℕ)} : Set E)) := by
  rw [Submodule.span_union, sup_comm]
  congr 1
  refine le_antisymm ?_ ?_
  · intro x hx
    change x ∈ Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ))) at hx
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ hu hv ↦ add_mem hu hv) ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Or.inl rfl⟩)
    · intro a y _ hy
      have ha : (a : E) ∈ Submodule.span F ({1, ξ} : Set E) :=
        (span_pair_one_eq_of_finrank_eq_two hK hξK hξF).symm ▸ a.2
      obtain ⟨c, d, hcd⟩ : ∃ c d : F, (a : E) = c • (1 : E) + d • ξ := by
        rcases Submodule.mem_sup.mp (Submodule.span_insert (R := F) (1 : E) {ξ} ▸ ha) with
          ⟨u, hu, v, hv, huv⟩
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rcases Submodule.mem_span_singleton.mp hv with ⟨d, rfl⟩
        exact ⟨c, d, huv.symm⟩
      change (a : E) * y ∈ _
      rw [hcd, add_mul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_assoc,
        ← Algebra.smul_def, ← Algebra.smul_def]
      refine add_mem (Submodule.smul_mem _ c hy) (Submodule.smul_mem _ d ?_)
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
        (fun r u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hy
      rintro _ hp
      rcases Set.mem_iUnion.mp hp with ⟨i, rfl | rfl⟩
      · exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Or.inr rfl⟩)
      · have hξ2 : ξ * ξ ∈ Submodule.span F ({1, ξ} : Set E) :=
          (span_pair_one_eq_of_finrank_eq_two hK hξK hξF).symm ▸ K.mul_mem hξK hξK
        rcases Submodule.mem_sup.mp (Submodule.span_insert (R := F) (1 : E) {ξ} ▸ hξ2) with
          ⟨u, hu, v, hv, huv⟩
        rcases Submodule.mem_span_singleton.mp hu with ⟨p, rfl⟩
        rcases Submodule.mem_span_singleton.mp hv with ⟨q, rfl⟩
        rw [← mul_assoc, ← huv, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
        exact add_mem
          (Submodule.smul_mem _ p (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Or.inl rfl⟩)))
          (Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Or.inr rfl⟩)))
  · rw [Submodule.span_le]
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, rfl | rfl⟩
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.smul_mem _ (⟨ξ, hξK⟩ : K) (Submodule.subset_span ⟨i, rfl⟩)

end QuadraticIntermediateField

/-! ### 3. Pigeonhole Principle for Disjoint Multiplicative Shifts -/

section PigeonholeZero

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Over a finite extension `E / F` with `E` finite, any nonzero `F`-subspace `S` satisfying
`2 * Module.finrank F S ≤ Module.finrank F E` admits a nonzero scalar `α : E` with
`S ⊓ smulSubspace α S = ⊥`, so `0 ∈ cyclicInterSpectrum S`. -/
theorem zero_mem_cyclicInterSpectrum [Finite E] {S : Submodule F E}
    (hS : 1 ≤ Module.finrank F S) (h2S : 2 * Module.finrank F S ≤ Module.finrank F E) :
    0 ∈ cyclicInterSpectrum S := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype S := Fintype.ofFinite S
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  let _ : Module.Finite F S := Module.Finite.of_finite
  classical
  set q := Fintype.card F
  set ℓ := Module.finrank F S
  set m := Module.finrank F E
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcardE : Fintype.card E = q ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E),
      Nat.card_eq_fintype_card]
  have hcardS : Fintype.card S = q ^ ℓ := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := S),
      Nat.card_eq_fintype_card]
  let E_nz : Finset E := Finset.univ.erase 0
  let F_nz : Finset F := Finset.univ.erase 0
  let S_nz : Finset S := Finset.univ.erase 0
  let line_y : S → Finset S := fun y ↦ F_nz.image (fun c ↦ c • y)
  let A₁ : Finset E := F_nz.image (algebraMap F E)
  let D : Finset (Σ _ : S, S) := S_nz.sigma (fun y ↦ S_nz \ line_y y)
  let A₂ : Finset E := D.image (fun p ↦ (p.2 : E) * (p.1 : E)⁻¹)
  have hEnz_card : E_nz.card = q ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardE]
  have hFnz_card : F_nz.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hSnz_card : S_nz.card = q ^ ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardS]
  have hA₁_card : A₁.card = q - 1 := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, hFnz_card]
  have hfiber_card : ∀ y ∈ S_nz, (S_nz \ line_y y).card = q ^ ℓ - q := by
    intro y hy
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    have hsub : line_y y ⊆ S_nz := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      exact Finset.mem_erase.mpr ⟨smul_ne_zero (Finset.ne_of_mem_erase hc) hy0, Finset.mem_univ _⟩
    have hinj : Function.Injective (fun c : F ↦ c • y) := fun c₁ c₂ h ↦ by
      dsimp only at h
      have hsub0 : (c₁ - c₂) • y = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hy0)
    have hline_card : (line_y y).card = q - 1 := by
      rw [Finset.card_image_of_injective _ hinj, hFnz_card]
    have hq_le : q ≤ q ^ ℓ := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < q) hS
    rw [Finset.card_sdiff_of_subset hsub, hSnz_card, hline_card]
    omega
  have hD_card : D.card = (q ^ ℓ - 1) * (q ^ ℓ - q) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hfiber_card, Finset.sum_const, hSnz_card,
      smul_eq_mul]
  have hA₂_card : A₂.card ≤ (q ^ ℓ - 1) * (q ^ ℓ - q) :=
    (Finset.card_image_le).trans_eq hD_card
  have hlt : (A₁ ∪ A₂).card < E_nz.card := by
    have hunion : (A₁ ∪ A₂).card ≤ (q - 1) + (q ^ ℓ - 1) * (q ^ ℓ - q) :=
      (Finset.card_union_le A₁ A₂).trans (Nat.add_le_add hA₁_card.le hA₂_card)
    have hq_le : q ≤ q ^ ℓ := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < q) hS
    have hpow_le : q ^ (2 * ℓ) ≤ q ^ m := Nat.pow_le_pow_right (by omega : 0 < q) h2S
    have hpow_sq : q ^ (2 * ℓ) = q ^ ℓ * q ^ ℓ := by rw [two_mul, pow_add]
    let a := q - 1
    let b := q ^ ℓ - q
    have ha1 : 1 ≤ a := by omega
    have hqℓ_eq : q ^ ℓ = b + a + 1 := by omega
    have hstrict : (q - 1) + (q ^ ℓ - 1) * (q ^ ℓ - q) < q ^ (2 * ℓ) - 1 := by
      have h1 : q ^ ℓ - 1 = b + a := by omega
      have h2 : q ^ (2 * ℓ) = (b + a + 1) * (b + a + 1) := by rw [hpow_sq, hqℓ_eq]
      have h3 : (b + a + 1) * (b + a + 1) - 1 = b * b + 2 * a * b + 2 * b + a * a + 2 * a := by
        have hpos : 1 ≤ (b + a + 1) * (b + a + 1) := by nlinarith
        zify [hpos]; ring
      rw [h1, h2, h3]
      change a + (b + a) * b < _
      nlinarith
    have hle_m : q ^ (2 * ℓ) - 1 ≤ E_nz.card := by
      rw [hEnz_card]; exact Nat.sub_le_sub_right hpow_le 1
    exact lt_of_le_of_lt hunion (lt_of_lt_of_le hstrict hle_m)
  have hne : (E_nz \ (A₁ ∪ A₂)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact Nat.not_le_of_lt hlt (Finset.card_le_card hemp)
  rcases hne with ⟨α, hα_mem⟩
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hα_mem
  rcases hα_mem with ⟨hα_nz, hα_notA₁, hα_notA₂⟩
  refine ⟨α, Finset.ne_of_mem_erase hα_nz, ?_⟩
  have hbot : S ⊓ smulSubspace α S = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxS, hxαS⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    rcases mem_smulSubspace.mp hxαS with ⟨y, hyS, hyx⟩
    have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (by rw [← hyx, mul_zero])
    let x' : S := ⟨x, hxS⟩
    let y' : S := ⟨y, hyS⟩
    have hx'_nz : x' ∈ S_nz := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp hx0, Finset.mem_univ _⟩
    have hy'_nz : y' ∈ S_nz := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp hy0, Finset.mem_univ _⟩
    have hα_eq : α = x * y⁻¹ := by rw [← hyx, mul_inv_cancel_right₀ hy0]
    by_cases hline : x' ∈ line_y y'
    · rcases Finset.mem_image.mp hline with ⟨c, hc, hcy⟩
      have hcyE : x = algebraMap F E c * y := by
        simpa [Algebra.smul_def] using (congrArg Subtype.val hcy).symm
      rw [hcyE, mul_inv_cancel_right₀ hy0] at hα_eq
      exact hα_notA₁ (hα_eq ▸ Finset.mem_image_of_mem _ hc)
    · exact hα_notA₂ (hα_eq ▸ Finset.mem_image.mpr
        ⟨⟨y', x'⟩, Finset.mem_sigma.mpr ⟨hy'_nz, Finset.mem_sdiff.mpr ⟨hx'_nz, hline⟩⟩, rfl⟩)
  rw [hbot, finrank_bot]

end PigeonholeZero

/-! ### 4. Sufficiency for Type 1 and Type 2 Subspaces -/

section Sufficiency

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Powers `1, x, ..., x ^ (k - 1)` are `K`-linearly independent whenever `k` is at most the degree
`Module.finrank K ↥(IntermediateField.adjoin K {x})`. -/
theorem linearIndependent_pow_of_le_finrank_adjoin {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {x : L} {k : ℕ}
    (hk : k ≤ Module.finrank K ↥(IntermediateField.adjoin K ({x} : Set L))) :
    LinearIndependent K (fun j : Fin k ↦ x ^ (j : ℕ)) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  have hdim : k ≤ pb.dim := by
    change k ≤ (minpoly K x).natDegree
    rwa [← IntermediateField.adjoin.finrank hx]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hg' : ∑ i : Fin k, g i • pb.basis (Fin.castLE hdim i) = 0 := by
    apply Subtype.ext
    simpa [pb, pb.basis_eq_pow] using hg
  exact Fintype.linearIndependent_iff.mp
    (pb.basis.linearIndependent.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)) g hg' j

/-- Dimension of a truncated power span `Submodule.span K (Set.range (fun j : Fin k ↦ x ^ j))`
when `k ≤ Module.finrank K ↥(IntermediateField.adjoin K {x})`. -/
theorem finrank_span_pow_of_le_finrank_adjoin {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {x : L} {k : ℕ}
    (hk : k ≤ Module.finrank K ↥(IntermediateField.adjoin K ({x} : Set L))) :
    Module.finrank K ↥(Submodule.span K (Set.range (fun j : Fin k ↦ x ^ (j : ℕ)))) = k := by
  rw [finrank_span_eq_card (linearIndependent_pow_of_le_finrank_adjoin hk), Fintype.card_fin]

/-- Sufficiency for Type 1 subspaces: if `S = smulSubspace c (span_F {1, ..., lam ^ (ℓ - 1)})`
satisfies the Type 1 degree conditions with `1 ≤ ℓ` and `2 * ℓ ≤ Module.finrank F E`, then
`Module.finrank F S = ℓ` and `cyclicInterSpectrum S = Set.Icc 0 ℓ`. -/
theorem cyclicInterSpectrum_eq_Icc_of_typeOne [Finite E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h2ℓ : 2 * ℓ ≤ Module.finrank F E) {S : Submodule F E} {c lam : E} (hc : c ≠ 0)
    (hlam : lam ∉ (⊥ : IntermediateField F E))
    (hS : S = smulSubspace c (Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ)))))
    (hdeg_lt :
      Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E →
        2 * ℓ ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) + 1) :
    Module.finrank F S = ℓ ∧ cyclicInterSpectrum S = Set.Icc 0 ℓ := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  set d := Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E))
  have hd_le : d ≤ Module.finrank F E :=
    Submodule.finrank_le (IntermediateField.adjoin F ({lam} : Set E)).toSubalgebra.toSubmodule
  have h2ℓ_d : 2 * ℓ ≤ d + 1 := by
    rcases lt_or_eq_of_le hd_le with hlt | heq
    · exact hdeg_lt hlt
    · omega
  have hlam0 : lam ≠ 0 := by rintro rfl; exact hlam (zero_mem _)
  set S₀ : Submodule F E := Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ)))
  have hS₀_dim : Module.finrank F S₀ = ℓ := finrank_span_pow_of_le_finrank_adjoin (by omega)
  have hS_dim : Module.finrank F S = ℓ := by
    rw [hS, finrank_smulSubspace_of_ne_zero hc, hS₀_dim]
  refine ⟨hS_dim, ?_⟩
  rw [hS, cyclicInterSpectrum_smulSubspace hc]
  refine Set.Subset.antisymm (hS₀_dim ▸ cyclicInterSpectrum_subset_Icc S₀) ?_
  rintro i ⟨_, hiℓ⟩
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · exact zero_mem_cyclicInterSpectrum (hS₀_dim ▸ hℓ) (hS₀_dim ▸ h2ℓ)
  · refine ⟨lam ^ (ℓ - i), pow_ne_zero _ hlam0, ?_⟩
    have hsup_eq : S₀ ⊔ smulSubspace (lam ^ (ℓ - i)) S₀ =
        Submodule.span F (Set.range (fun k : Fin (2 * ℓ - i) ↦ lam ^ (k : ℕ))) := by
      rw [smulSubspace_span, ← Submodule.span_union]
      congr 1; ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_image]
      constructor
      · rintro (⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
        · exact ⟨⟨j.1, by omega⟩, rfl⟩
        · exact ⟨⟨ℓ - i + j.1, by omega⟩, pow_add lam (ℓ - i) j.1⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k.1 < ℓ
        · exact Or.inl ⟨⟨k.1, hk⟩, rfl⟩
        · exact Or.inr ⟨lam ^ (k.1 - (ℓ - i)), ⟨⟨k.1 - (ℓ - i), by omega⟩, rfl⟩,
            by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
    have hsup_dim : Module.finrank F ↥(S₀ ⊔ smulSubspace (lam ^ (ℓ - i)) S₀) = 2 * ℓ - i := by
      rw [hsup_eq]; exact finrank_span_pow_of_le_finrank_adjoin (by omega)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₀ (smulSubspace (lam ^ (ℓ - i)) S₀)
    rw [hsup_dim, finrank_smulSubspace_of_ne_zero (pow_ne_zero _ hlam0), hS₀_dim] at hgrass
    omega

/-- Power-evaluation `K`-linear map `(Fin N → K) →ₗ[K] E` sending `v` to `∑ j, v j • lam ^ j`. -/
private def evalPowLinearMap (K : IntermediateField F E) (lam : E) (N : ℕ) :
    (Fin N → K) →ₗ[K] E where
  toFun v := ∑ j : Fin N, (v j : E) * lam ^ (j : ℕ)
  map_add' u v := by
    simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    rfl

private lemma evalPowLinearMap_injective [FiniteDimensional F E] {K : IntermediateField F E}
    {lam : E} {N : ℕ}
    (hN : N ≤ Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E))) :
    Function.Injective (evalPowLinearMap K lam N) := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite F K E
  have hli := linearIndependent_pow_of_le_finrank_adjoin hN
  intro u v huv
  ext j
  have h0 : ∑ i : Fin N, (u - v) i • lam ^ (i : ℕ) = 0 := by
    change evalPowLinearMap K lam N (u - v) = 0
    rw [map_sub, huv, sub_self]
  have hj := Fintype.linearIndependent_iff.mp hli (u - v) h0 j
  exact congrArg Subtype.val (sub_eq_zero.mp hj)

private lemma evalPowLinearMap_shift_snoc (K : IntermediateField F E) (lam : E) {l s M : ℕ}
    (hM : s + l < M) (w : Fin l → K) (c : K) :
    evalPowLinearMap K lam M (fun k ↦
      if _ : s ≤ k.1 then
        if hk2 : k.1 - s < l then w ⟨k.1 - s, hk2⟩
        else if k.1 = s + l then c else 0
      else 0) =
      lam ^ s * ((∑ j : Fin l, (w j : E) * lam ^ (j : ℕ)) + (c : E) * lam ^ l) := by
  change ∑ k : Fin M, _ = _
  have hRHS : lam ^ s * ((∑ j : Fin l, (w j : E) * lam ^ (j : ℕ)) + (c : E) * lam ^ l) =
      ∑ j : Fin (l + 1),
        lam ^ s * (((Fin.snoc (α := fun _ ↦ K) w c j : K) : E) * lam ^ (j : ℕ)) := by
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]; simp
  have hinj : Function.Injective (fun j : Fin (l + 1) ↦ (⟨s + j.1, by omega⟩ : Fin M)) :=
    fun i j hij ↦ Fin.ext (by have := Fin.mk.inj hij; omega)
  let img := Finset.univ.image (fun j : Fin (l + 1) ↦ (⟨s + j.1, by omega⟩ : Fin M))
  rw [hRHS, ← Finset.sum_subset (s₁ := img) (Finset.subset_univ _) (fun k _ hk_not ↦ by
    by_cases hsk : s ≤ k.1
    · by_cases hlt : k.1 - s < l
      · exact (hk_not (Finset.mem_image.mpr
          ⟨⟨k.1 - s, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hsk)⟩)).elim
      · by_cases heq : k.1 = s + l
        · exact (hk_not (Finset.mem_image.mpr
            ⟨Fin.last l, Finset.mem_univ _, Fin.ext (by simp [heq])⟩)).elim
        · simp [hsk, hlt, heq]
    · simp [hsk]), Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hle' : s ≤ s + l := Nat.le_add_right s l
    have hlt' : ¬ s + l - s < l := by omega
    simp only [hle', ↓reduceDIte, hlt', ↓reduceIte, Fin.snoc_last, Fin.val_last, pow_add]; ring
  · have hle' : s ≤ s + i.1 := Nat.le_add_right s i.1
    have hlt' : s + i.1 - s < l := by omega
    have hsub : (⟨s + i.1 - s, hlt'⟩ : Fin l) = i := Fin.ext (Nat.add_sub_cancel_left s i.1)
    simp only [hle', ↓reduceDIte, hlt', hsub, Fin.snoc_castSucc, Fin.val_castSucc, pow_add]; ring

private lemma finrank_typeTwo_base [FiniteDimensional F E] {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {lam : E} (hlam0 : lam ≠ 0) {N : ℕ}
    (hN : N < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E))) :
    Module.finrank F
      ↥((Submodule.span K (Set.range (fun i : Fin N ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
        Submodule.span F {lam ^ N}) = 2 * N + 1 := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite F K E
  set U_N : Submodule K E := Submodule.span K (Set.range (fun i : Fin N ↦ lam ^ (i : ℕ)))
  have hli := linearIndependent_pow_of_le_finrank_adjoin (K := K) (x := lam)
    (k := N + 1) (by omega)
  have hnot_mem : lam ^ N ∉ U_N := by
    intro hmem
    rcases (Submodule.mem_span_range_iff_exists_fun K).mp hmem with ⟨w, hw⟩
    let g : Fin (N + 1) → K := Fin.snoc w (-1)
    have hg0 : ∑ j : Fin (N + 1), g j • lam ^ (j : ℕ) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, neg_smul,
        one_smul]
      rw [hw, add_neg_cancel]
    have hlast := Fintype.linearIndependent_iff.mp hli g hg0 (Fin.last N)
    simp [g] at hlast
  have hbot : U_N.restrictScalars F ⊓ Submodule.span F {lam ^ N} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxF⟩
    rcases Submodule.mem_span_singleton.mp hxF with ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · simp [ha0]
    · exfalso
      have hmem : (algebraMap F K a)⁻¹ • (a • lam ^ N) ∈ U_N := U_N.smul_mem _ hxU
      have heq : (algebraMap F K a)⁻¹ • (a • lam ^ N) = lam ^ N := by
        rw [← algebraMap_smul K a (lam ^ N),
          inv_smul_smul₀ ((map_ne_zero (algebraMap F K)).mpr ha0)]
      exact hnot_mem (heq ▸ hmem)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U_N.restrictScalars F)
    (Submodule.span F {lam ^ N})
  rw [hbot, finrank_bot, add_zero, finrank_restrictScalars_eq, hK,
    finrank_span_pow_of_le_finrank_adjoin (by omega), finrank_span_singleton (pow_ne_zero N hlam0)]
    at hgrass
  exact hgrass

/-- Sufficiency for Type 2 subspaces: when `Module.finrank F E` is even, `K` has degree `2` over
`F`, `lam ∉ K`, `2 * l < Module.finrank K ↥(IntermediateField.adjoin K {lam})`, and
`S = smulSubspace c ((span_K {1, ..., lam ^ (l - 1)}).restrictScalars F ⊔ span_F {lam ^ l})` with
`2 * (2 * l + 1) ≤ Module.finrank F E`, we have `Module.finrank F S = 2 * l + 1` and
`cyclicInterSpectrum S = Set.Icc 0 (2 * l + 1)`. -/
theorem cyclicInterSpectrum_eq_Icc_of_typeTwo [Finite E] {l : ℕ}
    (h2ℓ : 2 * (2 * l + 1) ≤ Module.finrank F E) {S : Submodule F E} {c lam : E} (hc : c ≠ 0)
    {K : IntermediateField F E} (hK : Module.finrank F K = 2) (hlam : lam ∉ K)
    (hdeg : 2 * l < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)))
    (hS : S = smulSubspace c
      ((Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
        Submodule.span F {lam ^ l})) :
    Module.finrank F S = 2 * l + 1 ∧ cyclicInterSpectrum S = Set.Icc 0 (2 * l + 1) := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite F K E
  have hlam0 : lam ≠ 0 := by rintro rfl; exact hlam (zero_mem _)
  set U_l : Submodule K E := Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))
  set S₀ : Submodule F E := U_l.restrictScalars F ⊔ Submodule.span F {lam ^ l}
  have hS₀_dim : Module.finrank F S₀ = 2 * l + 1 := finrank_typeTwo_base hK hlam0 (by omega)
  have hS_dim : Module.finrank F S = 2 * l + 1 := by
    rw [hS, finrank_smulSubspace_of_ne_zero hc, hS₀_dim]
  refine ⟨hS_dim, ?_⟩
  rw [hS, cyclicInterSpectrum_smulSubspace hc]
  refine Set.Subset.antisymm (hS₀_dim ▸ cyclicInterSpectrum_subset_Icc S₀) ?_
  rintro i ⟨_, hi_le⟩
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · exact zero_mem_cyclicInterSpectrum (by omega) (hS₀_dim ▸ h2ℓ)
  rcases eq_or_lt_of_le hi_le with rfl | hi_lt
  · exact hS₀_dim ▸ finrank_mem_cyclicInterSpectrum S₀
  have hl_pos : 1 ≤ l := by omega
  obtain ⟨ξ, hξK, hξF⟩ := exists_mem_notMem_bot_of_finrank_eq_two hK
  have hξ0 : ξ ≠ 0 := by rintro rfl; exact hξF (zero_mem _)
  have hξ_disj : ∀ a b : F, algebraMap F E a = ξ * algebraMap F E b → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hb0
      apply hξF
      rw [IntermediateField.mem_bot]
      refine ⟨a * b⁻¹, ?_⟩
      apply mul_right_cancel₀ ((map_ne_zero (algebraMap F E)).mpr hb0)
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one, hab]
    subst hb
    rw [map_zero, mul_zero] at hab
    exact ⟨(algebraMap F E).injective (hab.trans (map_zero _).symm), rfl⟩
  by_cases hi_top : i = 2 * l
  · subst hi_top
    refine ⟨ξ, hξ0, ?_⟩
    have hU_ξ : smulSubspace ξ (U_l.restrictScalars F) = U_l.restrictScalars F := by
      rw [← restrictScalars_smulSubspace]
      congr 1
      exact smulSubspace_eq_self_of_mem_bot (IntermediateField.mem_bot.mpr ⟨⟨ξ, hξK⟩, rfl⟩) hξ0 U_l
    have hinf_eq : S₀ ⊓ smulSubspace ξ S₀ = U_l.restrictScalars F := by
      refine le_antisymm ?_ (le_inf le_sup_left (by rw [smulSubspace_sup, hU_ξ]; exact le_sup_left))
      intro z ⟨hz1, hz2⟩
      rcases Submodule.mem_sup.mp hz1 with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₁ with ⟨a, rfl⟩
      rw [smulSubspace_sup, hU_ξ] at hz2
      rcases Submodule.mem_sup.mp hz2 with ⟨u₂, hu₂, v₂, hv₂, huv₂⟩
      rcases mem_smulSubspace.mp hv₂ with ⟨_, hv₂', rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₂' with ⟨b, rfl⟩
      have hdiff : a • lam ^ l - ξ * (b • lam ^ l) ∈ U_l := by
        have : u₂ - u₁ = a • lam ^ l - ξ * (b • lam ^ l) := by linear_combination huv₂
        exact this ▸ U_l.sub_mem hu₂ hu₁
      have ha0 : a = 0 := by
        have hli := linearIndependent_pow_of_le_finrank_adjoin (K := K) (x := lam)
          (k := l + 1) (by omega)
        rcases (Submodule.mem_span_range_iff_exists_fun K).mp hdiff with ⟨w, hw⟩
        let g : Fin (l + 1) → K :=
          Fin.snoc w (-(algebraMap F K a - ⟨ξ, hξK⟩ * algebraMap F K b))
        have hg0 : ∑ j : Fin (l + 1), g j • lam ^ (j : ℕ) = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [g, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          rw [hw]
          change (a • lam ^ l - ξ * (b • lam ^ l)) +
            (-(algebraMap F E a - ξ * algebraMap F E b)) * lam ^ l = 0
          simp only [Algebra.smul_def]; ring
        have hlast := Fintype.linearIndependent_iff.mp hli g hg0 (Fin.last l)
        simp only [g, Fin.snoc_last, neg_eq_zero, sub_eq_zero] at hlast
        exact (hξ_disj a b (congrArg Subtype.val hlast)).1
      subst ha0
      simpa using hu₁
    rw [hinf_eq, finrank_restrictScalars_eq, hK,
      finrank_span_pow_of_le_finrank_adjoin (by omega)]
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
  · -- Even `i = 2 * r` with `1 ≤ r < l`
    have hr1 : 1 ≤ r := by omega
    have hrl : r < l := by omega
    set s := l - r
    have hs1 : 1 ≤ s := by omega
    have hsl : s < l := by omega
    have hlam_s_add_one : lam ^ s + 1 ≠ 0 := by
      intro h0
      have hli := linearIndependent_pow_of_le_finrank_adjoin (K := K) (x := lam)
        (k := s + 1) (by omega)
      classical
      have hne0 : (0 : Fin (s + 1)) ≠ Fin.last s := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [linearIndependent_iff'] at hli
      refine one_ne_zero (hli {0, Fin.last s} (fun _ ↦ 1) ?_ 0 (by simp))
      rw [Finset.sum_pair hne0]
      simp only [one_smul, Fin.val_zero, pow_zero, Fin.val_last]
      linear_combination h0
    set α := ξ * (1 + (lam ^ s)⁻¹)
    have hα0 : α ≠ 0 := mul_ne_zero hξ0 fun h0 ↦ hlam_s_add_one <| by
      have hmul : lam ^ s * (1 + (lam ^ s)⁻¹) = 0 := by rw [h0, mul_zero]
      rwa [mul_add, mul_one, mul_inv_cancel₀ (pow_ne_zero s hlam0)] at hmul
    refine ⟨α, hα0, ?_⟩
    set P_r : Submodule K E := Submodule.span K (Set.range (fun j : Fin r ↦ lam ^ (j : ℕ)))
    set γ := ξ * (lam ^ s + 1) * lam ^ s
    have hγ0 : γ ≠ 0 := mul_ne_zero (mul_ne_zero hξ0 hlam_s_add_one) (pow_ne_zero s hlam0)
    have hscale : smulSubspace (lam ^ s) (S₀ ⊓ smulSubspace α S₀) =
        smulSubspace (lam ^ s) S₀ ⊓ smulSubspace (ξ * (lam ^ s + 1)) S₀ := by
      rw [smulSubspace_inf_of_ne_zero (pow_ne_zero s hlam0), ← smulSubspace_mul]
      have hmul_α : lam ^ s * α = ξ * (lam ^ s + 1) := by
        simp only [α]
        rw [mul_left_comm, mul_add, mul_one, mul_inv_cancel₀ (pow_ne_zero s hlam0), add_comm]
      rw [hmul_α]
    have hinf_eq : smulSubspace (lam ^ s) S₀ ⊓ smulSubspace (ξ * (lam ^ s + 1)) S₀ =
        smulSubspace γ (P_r.restrictScalars F) := by
      refine le_antisymm ?_ ?_
      · intro z ⟨hz_s, hz_ξ⟩
        rcases mem_smulSubspace.mp hz_s with ⟨y, hyS₀, hyz⟩
        rcases mem_smulSubspace.mp hz_ξ with ⟨x, hxS₀, hxz⟩
        rcases Submodule.mem_sup.mp hxS₀ with ⟨ux, hux, vx, hvx, rfl⟩
        rcases Submodule.mem_span_singleton.mp hvx with ⟨a, rfl⟩
        rcases (Submodule.mem_span_range_iff_exists_fun K).mp hux with ⟨c_vec, rfl⟩
        rcases Submodule.mem_sup.mp hyS₀ with ⟨uy, huy, vy, hvy, rfl⟩
        rcases Submodule.mem_span_singleton.mp hvy with ⟨b, rfl⟩
        rcases (Submodule.mem_span_range_iff_exists_fun K).mp huy with ⟨d_vec, rfl⟩
        set x_val := (∑ j : Fin l, c_vec j • lam ^ (j : ℕ)) + a • lam ^ l
        set y_val := (∑ j : Fin l, d_vec j • lam ^ (j : ℕ)) + b • lam ^ l
        have hxy : ξ * (lam ^ s + 1) * x_val = lam ^ s * y_val := hxz.trans hyz.symm
        let ξK : K := ⟨ξ, hξK⟩
        let u₁ : Fin (l + s + 1) → K := fun k ↦
          if _ : 0 ≤ k.1 then
            if hk2 : k.1 - 0 < l then (ξK • c_vec) ⟨k.1 - 0, hk2⟩
            else if k.1 = 0 + l then ξK * algebraMap F K a else 0
          else 0
        let u₂ : Fin (l + s + 1) → K := fun k ↦
          if _ : s ≤ k.1 then
            if hk2 : k.1 - s < l then (ξK • c_vec) ⟨k.1 - s, hk2⟩
            else if k.1 = s + l then ξK * algebraMap F K a else 0
          else 0
        let v_vec : Fin (l + s + 1) → K := fun k ↦
          if _ : s ≤ k.1 then
            if hk2 : k.1 - s < l then d_vec ⟨k.1 - s, hk2⟩
            else if k.1 = s + l then algebraMap F K b else 0
          else 0
        have hc_ξ : (∑ j : Fin l, (((ξK • c_vec) j : K) : E) * lam ^ (j : ℕ)) =
            ξ * ∑ j : Fin l, (c_vec j : E) * lam ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, ξK, mul_assoc]
        have hx_eq' : x_val = (∑ j : Fin l, (c_vec j : E) * lam ^ (j : ℕ)) +
            algebraMap F E a * lam ^ l := by
          simp only [x_val, Algebra.smul_def, IntermediateField.algebraMap_apply]
        have hu_sum : evalPowLinearMap K lam (l + s + 1) (u₁ + u₂) =
            ξ * (lam ^ s + 1) * x_val := by
          rw [map_add, evalPowLinearMap_shift_snoc K lam (by omega),
            evalPowLinearMap_shift_snoc K lam (by omega), hc_ξ, hx_eq']
          have hcoe_a : ((ξK * algebraMap F K a : K) : E) = ξ * algebraMap F E a := rfl
          rw [hcoe_a, pow_zero, one_mul]
          ring
        have hv_sum : evalPowLinearMap K lam (l + s + 1) v_vec = lam ^ s * y_val := by
          rw [evalPowLinearMap_shift_snoc K lam (by omega)]
          simp only [y_val, Algebra.smul_def]
          rfl
        have huv_eq : u₁ + u₂ = v_vec :=
          evalPowLinearMap_injective (by omega) (hu_sum.trans (hxy.trans hv_sum.symm))
        have hc_zero : ∀ j : Fin l, j.1 < s → c_vec j = 0 := by
          intro j hj
          have hk := congrFun huv_eq ⟨j.1, by omega⟩
          simp only [Pi.add_apply, u₁, u₂, v_vec] at hk
          split_ifs at hk <;> try omega
          simp only [Pi.smul_apply, smul_eq_mul, add_zero] at hk
          have hsub_j : (⟨j.1 - 0, by omega⟩ : Fin l) = j := Fin.ext (Nat.sub_zero j.1)
          rw [hsub_j] at hk
          exact (mul_eq_zero.mp hk).resolve_left (Subtype.coe_ne_coe.mp hξ0)
        have ha_zero : a = 0 := by
          have hk := congrFun huv_eq (Fin.last (l + s))
          simp only [Pi.add_apply, u₁, u₂, v_vec, Fin.val_last] at hk
          split_ifs at hk <;> try omega
          rw [zero_add] at hk
          exact (hξ_disj b a (congrArg Subtype.val hk.symm)).2
        rw [mem_smulSubspace]
        refine ⟨∑ i : Fin r, c_vec ⟨s + i.1, by omega⟩ • lam ^ (i : ℕ),
          sum_mem fun i _ ↦ P_r.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
        rw [← hxz]
        have hx_eq : x_val =
            lam ^ s * ∑ i : Fin r, (c_vec ⟨s + i.1, by omega⟩ : E) * lam ^ (i : ℕ) := by
          change (∑ j : Fin l, (c_vec j : E) * lam ^ (j : ℕ)) + a • lam ^ l = _
          rw [ha_zero, zero_smul, add_zero, Finset.mul_sum]
          have hinj : Function.Injective (fun i : Fin r ↦ (⟨s + i.1, by omega⟩ : Fin l)) :=
            fun i j hij ↦ Fin.ext (by have := Fin.mk.inj hij; omega)
          let img := Finset.univ.image (fun i : Fin r ↦ (⟨s + i.1, by omega⟩ : Fin l))
          rw [← Finset.sum_subset (s₁ := img) (Finset.subset_univ _) (fun j _ hj_not ↦ by
            by_cases hsj : s ≤ j.1
            · exact (hj_not (Finset.mem_image.mpr
                ⟨⟨j.1 - s, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hsj)⟩)).elim
            · simp [hc_zero j (by omega)]),
            Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [pow_add]; ring
        change γ * ∑ i : Fin r, (c_vec ⟨s + i.1, by omega⟩ : E) * lam ^ (i : ℕ) = _
        rw [hx_eq]; simp only [γ]; ring
      · rintro z hz
        rcases mem_smulSubspace.mp hz with ⟨w, hw, rfl⟩
        have hsub1 : smulSubspace (ξ * (lam ^ s + 1)) P_r ≤ U_l := by
          rw [smulSubspace_span, Submodule.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          dsimp only
          have hsplit : ξ * (lam ^ s + 1) * lam ^ (j : ℕ) =
              (⟨ξ, hξK⟩ : K) • lam ^ (s + j.1) + (⟨ξ, hξK⟩ : K) • lam ^ (j : ℕ) := by
            change _ = ξ * lam ^ (s + j.1) + ξ * lam ^ (j : ℕ); rw [pow_add]; ring
          rw [hsplit]
          exact add_mem (U_l.smul_mem _ (Submodule.subset_span ⟨⟨s + j.1, by omega⟩, rfl⟩))
            (U_l.smul_mem _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩))
        have hsub2 : smulSubspace (lam ^ s) P_r ≤ U_l := by
          rw [smulSubspace_span, Submodule.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          dsimp only
          rw [← pow_add]
          exact Submodule.subset_span ⟨⟨s + j.1, by omega⟩, rfl⟩
        exact ⟨mem_smulSubspace.mpr ⟨ξ * (lam ^ s + 1) * w,
            Submodule.mem_sup_left (hsub1 (mem_smulSubspace.mpr ⟨w, hw, rfl⟩)),
            by simp only [γ]; ring⟩,
          mem_smulSubspace.mpr ⟨lam ^ s * w,
            Submodule.mem_sup_left (hsub2 (mem_smulSubspace.mpr ⟨w, hw, rfl⟩)),
            by simp only [γ]; ring⟩⟩
    rw [← finrank_smulSubspace_of_ne_zero (pow_ne_zero s hlam0) (S₀ ⊓ smulSubspace α S₀),
      hscale, hinf_eq, finrank_smulSubspace_of_ne_zero hγ0, finrank_restrictScalars_eq,
      hK, finrank_span_pow_of_le_finrank_adjoin (by omega)]
  · -- Odd `i = 2 * r + 1` with `0 ≤ r < l`
    have hrl : r < l := by omega
    set s := l - r
    have hs1 : 1 ≤ s := by omega
    refine ⟨lam ^ s, pow_ne_zero s hlam0, ?_⟩
    set U_ls : Submodule K E :=
      Submodule.span K (Set.range (fun j : Fin (l + s) ↦ lam ^ (j : ℕ)))
    have hU_l_le : U_l ≤ U_ls := Submodule.span_mono <| by
      rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩
    have hshift_le : smulSubspace (lam ^ s) U_l ≤ U_ls := by
      rw [smulSubspace_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      dsimp only
      rw [← pow_add]
      exact Submodule.subset_span ⟨⟨s + j.1, by omega⟩, rfl⟩
    have hU_ls_le : U_ls ≤ U_l ⊔ smulSubspace (lam ^ s) U_l := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hkl : k.1 < l
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨k.1, hkl⟩, rfl⟩)
      · refine Submodule.mem_sup_right (mem_smulSubspace.mpr
          ⟨lam ^ (k.1 - s), Submodule.subset_span ⟨⟨k.1 - s, by omega⟩, rfl⟩, ?_⟩)
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hsup_eq : S₀ ⊔ smulSubspace (lam ^ s) S₀ =
        U_ls.restrictScalars F ⊔ Submodule.span F {lam ^ (l + s)} := by
      refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (sup_le ?_ ?_)
      · exact le_trans (Submodule.restrictScalars_mono F hU_l_le) le_sup_left
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨l, by omega⟩, rfl⟩)
      · rw [smulSubspace_sup, ← restrictScalars_smulSubspace]
        refine sup_le (le_trans (Submodule.restrictScalars_mono F hshift_le) le_sup_left) ?_
        rw [smulSubspace_span, Set.image_singleton, ← pow_add, add_comm s l]
        exact le_sup_right
      · refine le_trans (Submodule.restrictScalars_mono F hU_ls_le) ?_
        rw [Submodule.restrictScalars_sup, restrictScalars_smulSubspace]
        exact sup_le_sup le_sup_left (smulSubspace_mono _ le_sup_left)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.mem_sup_right (mem_smulSubspace.mpr
          ⟨lam ^ l, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
            by rw [← pow_add, add_comm]⟩)
    have hsup_dim : Module.finrank F ↥(S₀ ⊔ smulSubspace (lam ^ s) S₀) = 2 * (l + s) + 1 := by
      rw [hsup_eq]; exact finrank_typeTwo_base hK hlam0 (by omega)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₀ (smulSubspace (lam ^ s) S₀)
    rw [hsup_dim, finrank_smulSubspace_of_ne_zero (pow_ne_zero s hlam0), hS₀_dim] at hgrass; omega

end Sufficiency

/-! ### 5. Stabilizer Fields and Polymorphic Descending Intersection Chains -/

section DescendingChain

variable {B E : Type*} [Field B] [Field E] [Algebra B E]

/-- Multiplicative stabilizer `{ α : E | ∀ x ∈ M, α * x ∈ M }` of a `B`-subspace `M` in a
finite-dimensional extension `E / B`, structured as an intermediate field of `E / B`. -/
def stabilizerField [FiniteDimensional B E] (M : Submodule B E) : IntermediateField B E where
  toSubalgebra :=
    { carrier := { α : E | ∀ x ∈ M, α * x ∈ M }
      mul_mem' := fun hα hβ x hx ↦ by rw [mul_assoc]; exact hα _ (hβ x hx)
      one_mem' := fun x hx ↦ by rw [one_mul]; exact hx
      add_mem' := fun hα hβ x hx ↦ by rw [add_mul]; exact M.add_mem (hα x hx) (hβ x hx)
      zero_mem' := fun x _ ↦ by rw [zero_mul]; exact M.zero_mem
      algebraMap_mem' := fun r x hx ↦ by rw [← Algebra.smul_def]; exact M.smul_mem r hx }
  inv_mem' {α} hα x hx := by
    by_cases hα0 : α = 0
    · rw [hα0, inv_zero, zero_mul]; exact M.zero_mem
    · have hle : smulSubspace α M ≤ M := by rintro _ ⟨y, hy, rfl⟩; exact hα y hy
      have heq : smulSubspace α M = M :=
        Submodule.eq_of_le_of_finrank_eq hle (finrank_smulSubspace_of_ne_zero hα0 M)
      rw [← heq] at hx; rcases mem_smulSubspace.mp hx with ⟨y, hy, rfl⟩
      rwa [inv_mul_cancel_left₀ hα0]

/-- Membership characterization for `stabilizerField M`. -/
@[simp, grind =] theorem mem_stabilizerField [FiniteDimensional B E] {M : Submodule B E} {α : E} :
    α ∈ stabilizerField M ↔ ∀ x ∈ M, α * x ∈ M := by rfl

/-- A nonzero `α : E` lies in `stabilizerField M` if and only if `smulSubspace α M = M`. -/
theorem mem_stabilizerField_iff_smulSubspace_eq [FiniteDimensional B E] {M : Submodule B E}
    {α : E} (hα : α ≠ 0) :
    α ∈ stabilizerField M ↔ smulSubspace α M = M :=
  ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
    (finrank_smulSubspace_of_ne_zero hα M),
    fun heq x hx ↦ heq ▸ mem_smulSubspace.mpr ⟨x, hx, rfl⟩⟩

/-- A nonzero `α : E` lies in `stabilizerField M` iff `M ⊓ smulSubspace α M` has full `B`-rank. -/
theorem mem_stabilizerField_iff_finrank_inf_eq [FiniteDimensional B E] {M : Submodule B E}
    {α : E} (hα : α ≠ 0) :
    α ∈ stabilizerField M ↔
      Module.finrank B ↥(M ⊓ smulSubspace α M) = Module.finrank B M := by
  rw [mem_stabilizerField_iff_smulSubspace_eq hα]
  refine ⟨fun h ↦ by rw [h, inf_idem], fun hdim ↦ ?_⟩
  have heq : M ⊓ smulSubspace α M = M := Submodule.eq_of_le_of_finrank_eq inf_le_left hdim
  exact (Submodule.eq_of_le_of_finrank_eq (le_trans (le_of_eq heq.symm) inf_le_right)
    (finrank_smulSubspace_of_ne_zero hα M).symm).symm

/-- If `N` stabilizes `M`, then `N` also stabilizes `M ⊓ smulSubspace β M` for every `β : E`. -/
theorem le_stabilizerField_inf_smulSubspace [FiniteDimensional B E] {N : IntermediateField B E}
    {M : Submodule B E} (hN : N ≤ stabilizerField M) (β : E) :
    N ≤ stabilizerField (M ⊓ smulSubspace β M) := by
  intro γ hγ x ⟨hxM, hxβM⟩
  refine ⟨hN hγ x hxM, ?_⟩
  rcases mem_smulSubspace.mp hxβM with ⟨y, hyM, rfl⟩
  exact mem_smulSubspace.mpr ⟨γ * y, hN hγ y hyM, mul_left_comm β γ y⟩

/-- Any intermediate field `N` containing an element outside `⊥` has `B`-degree at least `2`. -/
theorem two_le_finrank_of_notMem_bot [FiniteDimensional B E] {N : IntermediateField B E} {α : E}
    (hαN : α ∈ N) (hαB : α ∉ (⊥ : IntermediateField B E)) :
    2 ≤ Module.finrank B N := by
  have hpos : 0 < Module.finrank B N := Module.finrank_pos
  by_contra hlt2
  exact hαB (IntermediateField.finrank_eq_one_iff.mp (by omega : Module.finrank B N = 1) ▸ hαN)

/-- Promotion of a `B`-submodule `M` stabilized by `L : IntermediateField B E` to an
`L`-submodule of `E`. -/
def promoteSubmodule [FiniteDimensional B E] (L : IntermediateField B E)
    (M : Submodule B E) (hL : L ≤ stabilizerField M) : Submodule L E where
  carrier := M
  add_mem' := M.add_mem
  zero_mem' := M.zero_mem
  smul_mem' a x hx := hL a.2 x hx

/-- Membership in `promoteSubmodule L M hL` coincides with membership in `M`. -/
@[simp, grind =] theorem mem_promoteSubmodule [FiniteDimensional B E] {L : IntermediateField B E}
    {M : Submodule B E} {hL : L ≤ stabilizerField M} {x : E} :
    x ∈ promoteSubmodule L M hL ↔ x ∈ M := by rfl

/-- Restricting scalars of `promoteSubmodule L M hL` back to `B` recovers `M`. -/
@[simp] theorem restrictScalars_promoteSubmodule [FiniteDimensional B E]
    (L : IntermediateField B E) (M : Submodule B E) (hL : L ≤ stabilizerField M) :
    (promoteSubmodule L M hL).restrictScalars B = M := by ext x; simp

/-- Multiplicativity of `finrank` when promoting `M` over `L ≤ stabilizerField M`. -/
theorem finrank_eq_mul_of_le_stabilizerField [FiniteDimensional B E]
    (L : IntermediateField B E) (M : Submodule B E) (hL : L ≤ stabilizerField M) :
    Module.finrank B M = Module.finrank B L * Module.finrank L ↥(promoteSubmodule L M hL) :=
  (Module.finrank_mul_finrank B L ↥(promoteSubmodule L M hL)).symm

/-- If `N ≤ stabilizerField M`, then `[N : B]` divides `finrank B ↥(M ⊓ smulSubspace β M)`. -/
theorem finrank_dvd_finrank_inf_smulSubspace_of_le_stabilizerField [FiniteDimensional B E]
    {N : IntermediateField B E} {M : Submodule B E} (hN : N ≤ stabilizerField M) (β : E) :
    Module.finrank B N ∣ Module.finrank B ↥(M ⊓ smulSubspace β M) :=
  ⟨_, finrank_eq_mul_of_le_stabilizerField N _ (le_stabilizerField_inf_smulSubspace hN β)⟩

/-- If `N ≤ stabilizerField M` and `0 ≠ β ∉ stabilizerField M`, then
`finrank B ↥(M ⊓ smulSubspace β M) + [N : B] ≤ finrank B M`. -/
theorem finrank_inf_smulSubspace_add_le_of_notMem_stabilizerField [FiniteDimensional B E]
    {N : IntermediateField B E} {M : Submodule B E} (hN : N ≤ stabilizerField M)
    {β : E} (hβ0 : β ≠ 0) (hβ : β ∉ stabilizerField M) :
    Module.finrank B ↥(M ⊓ smulSubspace β M) + Module.finrank B N ≤ Module.finrank B M := by
  have _ : FiniteDimensional N E := Module.Finite.of_restrictScalars_finite B N E
  have hN_inf := le_stabilizerField_inf_smulSubspace hN β
  set M_N := promoteSubmodule N M hN
  set I_N := promoteSubmodule N (M ⊓ smulSubspace β M) hN_inf
  have hle : I_N ≤ M_N := fun _ hx ↦ hx.1
  have hne : I_N ≠ M_N := fun heq ↦ hβ <| (mem_stabilizerField_iff_finrank_inf_eq hβ0).mpr <| by
    have heqB : M ⊓ smulSubspace β M = M := by
      rw [← restrictScalars_promoteSubmodule N (M ⊓ smulSubspace β M) hN_inf]
      change I_N.restrictScalars B = M
      rw [heq, restrictScalars_promoteSubmodule]
    rw [heqB]
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hmul := Nat.mul_le_mul_left (Module.finrank B N) (Nat.add_one_le_iff.mpr hlt)
  rwa [mul_add, mul_one, ← finrank_eq_mul_of_le_stabilizerField N _ hN_inf,
    ← finrank_eq_mul_of_le_stabilizerField N M hN] at hmul

/-- Iterated intersection chain `H_0 = V`, `H_{r+1} = H_r ⊓ μ⁻¹ H_r`. -/
def descChain (μ : E) (V : Submodule B E) : ℕ → Submodule B E
  | 0 => V
  | r + 1 => descChain μ V r ⊓ smulSubspace μ⁻¹ (descChain μ V r)

/-- Base step `descChain μ V 0 = V`. -/
@[simp] theorem descChain_zero (μ : E) (V : Submodule B E) : descChain μ V 0 = V := by rfl

/-- Successor step of `descChain`: `H_{r+1} = H_r ⊓ smulSubspace μ⁻¹ H_r`. -/
@[simp] theorem descChain_succ (μ : E) (V : Submodule B E) (r : ℕ) :
    descChain μ V (r + 1) = descChain μ V r ⊓ smulSubspace μ⁻¹ (descChain μ V r) := by rfl

private lemma descChain_succ_le (μ : E) (V : Submodule B E) (r : ℕ) :
    descChain μ V (r + 1) ≤ descChain μ V r := inf_le_left

private lemma descChain_antitone (μ : E) (V : Submodule B E) : Antitone (descChain μ V) :=
  antitone_nat_of_succ_le (descChain_succ_le μ V)

private lemma smulSubspace_descChain_succ {μ : E} (hμ0 : μ ≠ 0) (V : Submodule B E) (r : ℕ) :
    smulSubspace μ (descChain μ V (r + 1)) =
      smulSubspace μ (descChain μ V r) ⊓ descChain μ V r := by
  change smulSubspace μ (descChain μ V r ⊓ smulSubspace μ⁻¹ (descChain μ V r)) = _
  rw [smulSubspace_inf_of_ne_zero hμ0, smulSubspace_smulSubspace_inv hμ0]

private lemma finrank_descChain_diff_le_one [FiniteDimensional B E] {μ : E} (hμ0 : μ ≠ 0)
    {V : Submodule B E}
    (h1 : Module.finrank B V - Module.finrank B ↥(V ⊓ smulSubspace μ V) ≤ 1) :
    ∀ r : ℕ,
      Module.finrank B ↥(descChain μ V r) - Module.finrank B ↥(descChain μ V (r + 1)) ≤ 1 := by
  intro r
  induction r with
  | zero =>
    change Module.finrank B V - Module.finrank B ↥(V ⊓ smulSubspace μ⁻¹ V) ≤ 1
    rwa [finrank_inf_smulSubspace_inv hμ0]
  | succ r ih =>
    have hsup_le : Module.finrank B
        ↥(descChain μ V (r + 1) ⊔ smulSubspace μ (descChain μ V (r + 1))) ≤
        Module.finrank B ↥(descChain μ V r) :=
      Submodule.finrank_mono (sup_le (descChain_succ_le μ V r)
        (by rw [smulSubspace_descChain_succ hμ0]; exact inf_le_right))
    have hinf_dim : Module.finrank B ↥(descChain μ V (r + 1 + 1)) =
        Module.finrank B ↥(descChain μ V (r + 1) ⊓ smulSubspace μ (descChain μ V (r + 1))) :=
      finrank_inf_smulSubspace_inv hμ0 (descChain μ V (r + 1))
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (descChain μ V (r + 1))
      (smulSubspace μ (descChain μ V (r + 1)))
    rw [finrank_smulSubspace_of_ne_zero hμ0, ← hinf_dim] at hgrass
    have hle_chain := Submodule.finrank_mono (descChain_succ_le μ V (r + 1))
    have hle_r := Submodule.finrank_mono (descChain_succ_le μ V r)
    omega

private lemma finrank_descChain_eq_sub_of_forall_ne [FiniteDimensional B E] {μ : E} (hμ0 : μ ≠ 0)
    {V : Submodule B E}
    (h1 : Module.finrank B V - Module.finrank B ↥(V ⊓ smulSubspace μ V) ≤ 1) {m : ℕ}
    (hne : ∀ k < m, descChain μ V (k + 1) ≠ descChain μ V k) :
    ∀ k ≤ m, Module.finrank B ↥(descChain μ V k) = Module.finrank B V - k := by
  have hdiff := finrank_descChain_diff_le_one hμ0 h1
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (descChain_succ_le μ V k) (hne k (by omega)))
    have := hdiff k
    have := ih (by omega)
    omega

private lemma descChain_eq_of_ge {μ : E} {V : Submodule B E} {r : ℕ}
    (heq : descChain μ V (r + 1) = descChain μ V r) :
    ∀ s ≥ r, descChain μ V s = descChain μ V r := by
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero => rfl
  | succ k ih =>
    change descChain μ V (r + k) ⊓ smulSubspace μ⁻¹ (descChain μ V (r + k)) = _
    rw [ih]; exact heq

private lemma adjoin_le_stabilizerField_of_descChain_eq [FiniteDimensional B E] {μ : E}
    (hμ0 : μ ≠ 0) {V : Submodule B E} {r : ℕ}
    (heq : descChain μ V (r + 1) = descChain μ V r) :
    IntermediateField.adjoin B ({μ} : Set E) ≤ stabilizerField (descChain μ V r) := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  intro x hx
  have hx' : x ∈ descChain μ V (r + 1) := heq.symm ▸ hx
  rcases mem_smulSubspace.mp hx'.2 with ⟨y, hy, hyx⟩
  have : μ * x = y := by rw [← hyx, mul_inv_cancel_left₀ hμ0]
  rwa [this]

private lemma pow_mul_mem_descChain_sub {μ : E} (hμ0 : μ ≠ 0) (V : Submodule B E) :
    ∀ {k i : ℕ}, i ≤ k → ∀ {x : E}, x ∈ descChain μ V k → μ ^ i * x ∈ descChain μ V (k - i) := by
  intro k i hik x hx
  induction i generalizing k x with
  | zero => simpa using hx
  | succ i ih =>
    rcases k with _ | k
    · omega
    · rcases mem_smulSubspace.mp hx.2 with ⟨y, hy, hyx⟩
      have hμx : μ * x = y := by rw [← hyx, mul_inv_cancel_left₀ hμ0]
      rw [Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc, hμx]
      exact ih (k := k) (by omega) hy

private lemma notMem_descChain_of_sum_pow_mul {μ : E} (hμ0 : μ ≠ 0) {V : Submodule B E}
    {r : ℕ} (hr : 1 ≤ r) {v : E} (hv_in : v ∈ descChain μ V (r - 1))
    (hv_out : v ∉ descChain μ V r) {g : Fin r → B} (hg : ∃ i, g i ≠ 0) :
    (∑ i : Fin r, g i • (μ ^ (i : ℕ) * v)) ∉ descChain μ V r := by
  classical
  intro hsum
  let supp : Finset (Fin r) := Finset.univ.filter (fun i ↦ g i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    rcases hg with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let M : Fin r := supp.max' hsupp_ne
  have hgM : g M ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hg_gt : ∀ i : Fin r, M < i → g i = 0 := fun i hi ↦ by
    by_contra hgi
    exact not_le.mpr hi (Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩))
  have hsum_split : (∑ i : Fin r, g i • (μ ^ (i : ℕ) * v)) =
      g M • (μ ^ (M : ℕ) * v) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < M), g i • (μ ^ (i : ℕ) * v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M)]
    congr 1
    symm
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
      ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩) fun i hi hnot ↦ ?_
    have hi_ne : i ≠ M := Finset.ne_of_mem_erase hi
    have hnot_lt : ¬ i < M := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    rw [hg_gt i (lt_of_le_of_ne (not_lt.mp hnot_lt) hi_ne.symm), zero_smul]
  have hsum_in : (∑ i : Fin r, g i • (μ ^ (i : ℕ) * v)) ∈ descChain μ V (r - M.1) :=
    descChain_antitone μ V (Nat.sub_le r M.1) hsum
  have hrest_in : (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < M), g i • (μ ^ (i : ℕ) * v)) ∈
      descChain μ V (r - M.1) := by
    refine sum_mem fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hiM : i.1 < M.1 := (Finset.mem_filter.mp hi).2
    exact descChain_antitone μ V (by omega)
      (pow_mul_mem_descChain_sub hμ0 V (by omega) hv_in)
  have htop_in : μ ^ (M : ℕ) * v ∈ descChain μ V (r - M.1) := by
    have hsmul : g M • (μ ^ (M : ℕ) * v) ∈ descChain μ V (r - M.1) := by
      have : g M • (μ ^ (M : ℕ) * v) = (∑ i : Fin r, g i • (μ ^ (i : ℕ) * v)) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < M), g i • (μ ^ (i : ℕ) * v) := by
        rw [hsum_split, add_sub_cancel_right]
      exact this ▸ Submodule.sub_mem _ hsum_in hrest_in
    simpa [inv_smul_smul₀ hgM] using Submodule.smul_mem _ (g M)⁻¹ hsmul
  have hback : ∀ t ≤ M.1, μ ^ (M.1 - t) * v ∈ descChain μ V (r - M.1 + t) := by
    intro t ht
    induction t with
    | zero => simpa using htop_in
    | succ t ih =>
      have hin1 : μ ^ (M.1 - (t + 1)) * v ∈ descChain μ V (r - M.1 + t) := by
        have hsub_eq : r - 1 - (M.1 - (t + 1)) = r - M.1 + t := by omega
        exact hsub_eq ▸ pow_mul_mem_descChain_sub hμ0 V (by omega) hv_in
      refine ⟨hin1, mem_smulSubspace.mpr ⟨μ ^ (M.1 - t) * v, ih (by omega), ?_⟩⟩
      have hpow_eq : M.1 - t = (M.1 - (t + 1)) + 1 := by omega
      rw [hpow_eq, pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hμ0]
  have hv_contra := hback M.1 le_rfl
  rw [Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel (by omega)] at hv_contra
  exact hv_out hv_contra

/-- Subcase A of the descending chain: if `descChain μ V n = ⊥`, then `V` is a scaled power span
`smulSubspace c (span_B {1, μ, ..., μ ^ (n - 1)})` with `c ≠ 0`. -/
theorem descChain_eq_bot_structure [FiniteDimensional B E] {μ : E} (hμ0 : μ ≠ 0)
    {V : Submodule B E} {n : ℕ} (hn : 1 ≤ n) (hV_dim : Module.finrank B V = n)
    (hdim1 : Module.finrank B ↥(V ⊓ smulSubspace μ V) = n - 1)
    (hbot : descChain μ V n = ⊥) :
    ∃ c : E, c ≠ 0 ∧
      V = smulSubspace c (Submodule.span B (Set.range (fun i : Fin n ↦ μ ^ (i : ℕ)))) := by
  have hdiff := finrank_descChain_diff_le_one hμ0 (V := V) (by omega)
  have hge : ∀ k ≤ n, n - k ≤ Module.finrank B ↥(descChain μ V k) := by
    intro k hk
    induction k with
    | zero => change n - 0 ≤ Module.finrank B V; omega
    | succ k ih => have := hdiff k; have := ih (by omega); omega
  have hforall_ne : ∀ k < n, descChain μ V (k + 1) ≠ descChain μ V k := by
    intro k hk heq
    have hbot_k : descChain μ V k = ⊥ := (descChain_eq_of_ge heq n (by omega)).symm.trans hbot
    have hk_dim := hge k (by omega)
    rw [hbot_k, finrank_bot] at hk_dim
    omega
  have hdim_nm1 : Module.finrank B ↥(descChain μ V (n - 1)) = 1 := by
    rw [finrank_descChain_eq_sub_of_forall_ne hμ0 (by omega) hforall_ne (n - 1) (by omega),
      hV_dim]
    omega
  have hne_bot : descChain μ V (n - 1) ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hdim_nm1; omega
  obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hc_out : c ∉ descChain μ V n := by rw [hbot]; exact hc0
  have hli : LinearIndependent B (fun i : Fin n ↦ μ ^ (i : ℕ) * c) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    exact notMem_descChain_of_sum_pow_mul hμ0 hn hc_mem hc_out hnot (hg ▸ zero_mem _)
  set S_c := smulSubspace c (Submodule.span B (Set.range (fun i : Fin n ↦ μ ^ (i : ℕ))))
  have hSc_eq : S_c = Submodule.span B (Set.range (fun i : Fin n ↦ μ ^ (i : ℕ) * c)) := by
    dsimp only [S_c]; rw [smulSubspace_span]; congr 1; ext x; simp [mul_comm c]
  have hSc_le : S_c ≤ V := by
    rw [hSc_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact descChain_antitone μ V (Nat.zero_le _)
      (pow_mul_mem_descChain_sub hμ0 V (i := i.1) (by omega) hc_mem)
  have hSc_dim : Module.finrank B S_c = n := by
    rw [hSc_eq, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨c, hc0, (Submodule.eq_of_le_of_finrank_eq hSc_le (hSc_dim.trans hV_dim.symm)).symm⟩

/-- Subcase B of the descending chain: if `descChain μ V n ≠ ⊥`, let `L = B(μ)` (`[L : B] ≥ 2`);
then `V = U.restrictScalars B ⊔ V₀` for an `L`-submodule `U` of positive `L`-dimension, `v ∉ U`,
and `V₀ ≤ (span_L {v}).restrictScalars B` with `1 ≤ finrank B V₀ ≤ [L : B] - 1`. -/
theorem descChain_ne_bot_structure [FiniteDimensional B E] {μ : E} (hμ0 : μ ≠ 0)
    (hμB : μ ∉ (⊥ : IntermediateField B E)) {V : Submodule B E} {n : ℕ} (hn : 2 ≤ n)
    (hV_dim : Module.finrank B V = n)
    (hdim1 : Module.finrank B ↥(V ⊓ smulSubspace μ V) = n - 1)
    (hne_bot : descChain μ V n ≠ ⊥) :
    2 ≤ Module.finrank B ↥(IntermediateField.adjoin B ({μ} : Set E)) ∧
      ∃ (r₀ : ℕ) (U : Submodule ↥(IntermediateField.adjoin B ({μ} : Set E)) E)
        (v : E) (V₀ : Submodule B E),
        1 ≤ r₀ ∧
        r₀ ≤ Module.finrank B ↥(IntermediateField.adjoin B ({μ} : Set E)) - 1 ∧
        1 ≤ Module.finrank ↥(IntermediateField.adjoin B ({μ} : Set E)) U ∧
        U.restrictScalars B = descChain μ V r₀ ∧
        v ∉ U ∧
        V₀ = Submodule.span B (Set.range (fun i : Fin r₀ ↦ μ ^ (i : ℕ) * v)) ∧
        V₀ ≤ (Submodule.span ↥(IntermediateField.adjoin B ({μ} : Set E))
          ({v} : Set E)).restrictScalars B ∧
        Module.finrank B V₀ = r₀ ∧
        V = U.restrictScalars B ⊔ V₀ ∧
        U.restrictScalars B ⊓ V₀ = ⊥ := by
  classical
  set L := IntermediateField.adjoin B ({μ} : Set E)
  have hL_ge2 : 2 ≤ Module.finrank B L :=
    two_le_finrank_of_notMem_bot
      (IntermediateField.subset_adjoin B ({μ} : Set E) (Set.mem_singleton μ)) hμB
  have hex_stop : ∃ r, descChain μ V (r + 1) = descChain μ V r := by
    by_contra! hstrict
    have h0 := finrank_descChain_eq_sub_of_forall_ne hμ0 (V := V) (by omega)
      (fun k _ ↦ hstrict k) n le_rfl
    rw [hV_dim, Nat.sub_self] at h0
    exact hne_bot (Submodule.finrank_eq_zero.mp h0)
  let r₀ := Nat.find hex_stop
  have hr₀_eq : descChain μ V (r₀ + 1) = descChain μ V r₀ := Nat.find_spec hex_stop
  have hr₀_min : ∀ k < r₀, descChain μ V (k + 1) ≠ descChain μ V k :=
    fun k hk ↦ Nat.find_min hex_stop hk
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra hr0
    have hr0_eq : r₀ = 0 := by omega
    rw [hr0_eq] at hr₀_eq
    have h01 : Module.finrank B ↥(descChain μ V 1) = Module.finrank B ↥(descChain μ V 0) :=
      congrArg (fun W : Submodule B E ↦ Module.finrank B W) hr₀_eq
    change Module.finrank B ↥(V ⊓ smulSubspace μ⁻¹ V) = Module.finrank B V at h01
    rw [finrank_inf_smulSubspace_inv hμ0, hdim1, hV_dim] at h01
    omega
  have hdim_upto : ∀ k ≤ r₀, Module.finrank B ↥(descChain μ V k) = n - k := fun k hk ↦ by
    rw [finrank_descChain_eq_sub_of_forall_ne hμ0 (by omega) hr₀_min k hk, hV_dim]
  have hr₀_lt_n : r₀ < n := by
    by_contra hge
    have h0 := hdim_upto n (by omega)
    rw [Nat.sub_self] at h0
    exact hne_bot (Submodule.finrank_eq_zero.mp h0)
  have hstab : L ≤ stabilizerField (descChain μ V r₀) :=
    adjoin_le_stabilizerField_of_descChain_eq hμ0 hr₀_eq
  let U : Submodule L E := promoteSubmodule L (descChain μ V r₀) hstab
  have hU_pos : 1 ≤ Module.finrank L U := by
    have hB_pos : 0 < Module.finrank B ↥(descChain μ V r₀) := by rw [hdim_upto r₀ le_rfl]; omega
    rw [finrank_eq_mul_of_le_stabilizerField L (descChain μ V r₀) hstab] at hB_pos
    change 0 < Module.finrank B L * Module.finrank L U at hB_pos
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hB_pos; omega
  obtain ⟨v, hv_in, hv_out⟩ : ∃ v ∈ descChain μ V (r₀ - 1), v ∉ descChain μ V r₀ := by
    by_contra! hall
    have hsub : r₀ - 1 + 1 = r₀ := by omega
    exact hr₀_min (r₀ - 1) (by omega) (le_antisymm (hsub ▸ descChain_succ_le μ V (r₀ - 1))
      (hsub.symm ▸ hall))
  set V₀ := Submodule.span B (Set.range (fun i : Fin r₀ ↦ μ ^ (i : ℕ) * v))
  have hli : LinearIndependent B (fun i : Fin r₀ ↦ μ ^ (i : ℕ) * v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    exact notMem_descChain_of_sum_pow_mul hμ0 hr₀_pos hv_in hv_out hnot (hg ▸ zero_mem _)
  have hV₀_dim : Module.finrank B V₀ = r₀ := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hV₀_le_Lv : V₀ ≤ (Submodule.span L ({v} : Set E)).restrictScalars B := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hμL : μ ^ (i : ℕ) ∈ L :=
      pow_mem (IntermediateField.subset_adjoin B ({μ} : Set E) (Set.mem_singleton μ)) (i : ℕ)
    exact (Submodule.span L ({v} : Set E)).smul_mem ⟨μ ^ (i : ℕ), hμL⟩
      (Submodule.subset_span (Set.mem_singleton v))
  have hV₀_le_V : V₀ ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact descChain_antitone μ V (Nat.zero_le _)
      (pow_mul_mem_descChain_sub hμ0 V (i := i.1) (by omega) hv_in)
  have hinf_bot : U.restrictScalars B ⊓ V₀ = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzU, hzV₀⟩
    change z ∈ Submodule.span B (Set.range (fun i : Fin r₀ ↦ μ ^ (i : ℕ) * v)) at hzV₀
    rcases (Submodule.mem_span_range_iff_exists_fun B).mp hzV₀ with ⟨g, rfl⟩
    by_cases hg0 : ∃ i, g i ≠ 0
    · exact (notMem_descChain_of_sum_pow_mul hμ0 hr₀_pos hv_in hv_out hg0 hzU).elim
    · push Not at hg0; simp [hg0]
  have hV_eq : V = U.restrictScalars B ⊔ V₀ := by
    have hle : U.restrictScalars B ⊔ V₀ ≤ V :=
      sup_le (descChain_antitone μ V (Nat.zero_le r₀)) hV₀_le_V
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U.restrictScalars B) V₀
    have hU_B_dim : Module.finrank B ↥(U.restrictScalars B) = n - r₀ := hdim_upto r₀ le_rfl
    rw [hinf_bot, finrank_bot, add_zero, hU_B_dim, hV₀_dim] at hgrass
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hr₀_lt_L : r₀ ≤ Module.finrank B L - 1 := by
    have hv0 : v ≠ 0 := by rintro rfl; exact hv_out (zero_mem _)
    have hLv_dim : Module.finrank B ↥((Submodule.span L ({v} : Set E)).restrictScalars B) =
        Module.finrank B L := by
      have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite B L E
      rw [finrank_restrictScalars_eq, finrank_span_singleton hv0, mul_one]
    have hr₀_le_L : r₀ ≤ Module.finrank B L := by
      rw [← hV₀_dim, ← hLv_dim]; exact Submodule.finrank_mono hV₀_le_Lv
    rcases lt_or_eq_of_le hr₀_le_L with hlt | heq
    · omega
    · exfalso
      have hV₀_eq_Lv : V₀ = (Submodule.span L ({v} : Set E)).restrictScalars B :=
        Submodule.eq_of_le_of_finrank_eq hV₀_le_Lv (by omega)
      have hμL : μ ∈ L := IntermediateField.subset_adjoin B ({μ} : Set E) (Set.mem_singleton μ)
      have hV_inv : smulSubspace μ V = V := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_smulSubspace_of_ne_zero hμ0 V)
        rw [hV_eq, smulSubspace_sup, hV₀_eq_Lv]
        refine sup_le (le_trans ?_ le_sup_left) (le_trans ?_ le_sup_right)
        · rintro _ ⟨x, hx, rfl⟩; exact hstab hμL x hx
        · rintro _ ⟨x, hx, rfl⟩; exact (Submodule.span L ({v} : Set E)).smul_mem ⟨μ, hμL⟩ hx
      rw [hV_inv, inf_idem, hV_dim] at hdim1
      omega
  exact ⟨hL_ge2, r₀, U, v, V₀, hr₀_pos, hr₀_lt_L, hU_pos, rfl, hv_out, rfl, hV₀_le_Lv,
    hV₀_dim, hV_eq, hinf_bot⟩

end DescendingChain

end Papers.arxiv_2512_13162
