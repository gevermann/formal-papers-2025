module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, M. S. Al Ghafri, "Composition
   operators on some semi-Hilbert spaces", arXiv:2508.05042 (v1),
   https://arxiv.org/abs/2508.05042v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.SemiHilbert
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.MeasureTheory.Function.ConditionalLExpectation
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Semi-Hilbertian Operator Classes and `L²(μ)` Composition Preliminaries

This module formalizes Section 1 of Y. Estaremi and M. S. Al Ghafri, *Composition operators on
some semi-Hilbert spaces* (`arXiv:2508.05042v1`), together with the abstract semi-Hilbertian
operator classes introduced in Section 2, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2508_05042.semiOrthogonal`: `A`-orthogonal complement `L^{\perp_A}`.
* `Papers.arxiv_2508_05042.douglas_range_inclusion_tfae`: Douglas's range inclusion theorem.
* `Papers.arxiv_2508_05042.existsUnique_reduced_solution`: existence and uniqueness of the
  reduced solution to `A X = B`.
* `Papers.arxiv_2508_05042.semiAdjoint_eq_moorePenrose_comp`: Moore–Penrose formula
  `A.semiAdjoint T = A.moorePenrose hA ∘L T.adjoint ∘L A` under closed range.
* `Papers.arxiv_2508_05042.IsSemiNormal`, `IsSemiQuasinormal`, `IsHyponormal`,
  `IsSemiHyponormal`, `IsSemiIsometry`, `IsSemiUnitary`, `semiKer`, `IsSemiPartialIsometry`:
  semi-Hilbertian operator classes and their Gram characterizations.

## Source correspondence

* Section 1 (`e.a.tex`, lines 66–244): semi-inner product and operator seminorm, `A`-orthogonal
  complements, Douglas's theorem and reduced solutions, Moore–Penrose formula for `A`-adjoints,
  and multiplication, composition, and weighted composition operators on `L²(μ)`.
* Section 2 (`e.a.tex`, lines 290, 367–383, 415–418): `A`-normal, `A`-quasinormal, hyponormal,
  `A`-hyponormal, `A`-isometric, `A`-unitary, and `A`-partial isometric operators.

## Formalization Notes

* Line 103 states `(L^{\perp_A})^{\perp_A} = L^{\perp_A} ∩ R(A)^⊥`; on `ℂ²` with `A = 1` and
  `L = ⊤`, `(⊤^{\perp_1})^{\perp_1} = ⊤ ≠ ⊥`. The true identity for a submodule `L` and `0 ≤ A` is
  `(L^{\perp_A})^{\perp_A} = A⁻¹(\overline{A(L)})`.
* Line 117 writes `B^* B ≤ λ A A^*` instead of `B B^* ≤ λ A A^*`; refuted on `ℂ²` by
  `A = diag(1, 0)` and `B(z₀, z₁) = (z₁, 0)` and repaired to
  `B ∘L B.adjoint ≤ λ • (A ∘L A.adjoint)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace InnerProduct InnerProductSpace ProbabilityTheory
  ComplexOrder ComplexConjugate

namespace Papers.arxiv_2508_05042

/-! ### Part A: Semi-Hilbertian Operator Classes, Orthogonality, and Douglas's Theorem -/

section SemiHilbertBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For `0 ≤ A`, `A.deformedNorm ξ = 0` if and only if `ξ ∈ LinearMap.ker A`. -/
theorem deformedNorm_eq_zero_iff_mem_ker {A : H →L[ℂ] H} (hA : 0 ≤ A) (ξ : H) :
    A.deformedNorm ξ = 0 ↔ ξ ∈ LinearMap.ker (A : H →ₗ[ℂ] H) :=
  A.deformedNorm_eq_zero_iff hA ξ

/-- For `0 ≤ A`, the `A`-seminorm is a definite norm (`‖ξ‖_A = 0 ↔ ξ = 0` for all `ξ`) if and only
if `A` is injective. -/
theorem deformedNorm_eq_zero_iff_eq_zero_iff_injective {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    (∀ ξ : H, A.deformedNorm ξ = 0 ↔ ξ = 0) ↔ Function.Injective A := by
  have hinj : Function.Injective A ↔ LinearMap.ker (A : H →ₗ[ℂ] H) = ⊥ :=
    (LinearMap.ker_eq_bot (f := (A : H →ₗ[ℂ] H))).symm
  rw [hinj, Submodule.eq_bot_iff]
  refine ⟨fun h ξ hξ ↦ (h ξ).mp ((deformedNorm_eq_zero_iff_mem_ker hA ξ).mpr hξ), fun h ξ ↦ ?_⟩
  exact ⟨fun h0 ↦ h ξ ((deformedNorm_eq_zero_iff_mem_ker hA ξ).mp h0), fun h0 ↦ by simp [h0]⟩

/-- For `0 ≤ A` and `ξ ∈ ran A`, `A.deformedNorm ξ = 0` holds if and only if `ξ = 0`. -/
theorem deformedNorm_eq_zero_iff_eq_zero_of_mem_range {A : H →L[ℂ] H} (hA : 0 ≤ A) {ξ : H}
    (hξ : ξ ∈ LinearMap.range (A : H →ₗ[ℂ] H)) :
    A.deformedNorm ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rcases hξ with ⟨η, rfl⟩
  have hAA : A (A η) = 0 := (A.deformedNorm_eq_zero_iff hA (A η)).mp h0
  have hinner : ⟪A η, A η⟫_ℂ = 0 := by
    rw [(nonneg_iff_isPositive.mp hA).inner_left_eq_inner_right, hAA, inner_zero_right]
  exact inner_self_eq_zero.mp hinner

/-- The **`A`-orthogonal complement** `L^{\perp_A}` of a subset `L ⊆ H`, consisting of all `ξ : H`
such that `A.deformedInner ξ η = 0` (`⟪ξ, A η⟫_ℂ = 0`) for every `η ∈ L`. -/
def semiOrthogonal (A : H →L[ℂ] H) (L : Set H) : Submodule ℂ H where
  carrier := {ξ : H | ∀ η ∈ L, A.deformedInner ξ η = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' {x y} hx hy η hη := by
    change ⟪x + y, A η⟫_ℂ = 0
    rw [inner_add_left]
    have hx' : ⟪x, A η⟫_ℂ = 0 := hx η hη
    have hy' : ⟪y, A η⟫_ℂ = 0 := hy η hη
    rw [hx', hy', add_zero]
  smul_mem' c {x} hx η hη := by
    change ⟪c • x, A η⟫_ℂ = 0
    rw [inner_smul_left]
    have hx' : ⟪x, A η⟫_ℂ = 0 := hx η hη
    rw [hx', mul_zero]

theorem semiOrthogonal_def (A : H →L[ℂ] H) (L : Set H) :
    (semiOrthogonal A L : Set H) = {ξ : H | ∀ η ∈ L, A.deformedInner ξ η = 0} := rfl

@[simp, grind =]
theorem mem_semiOrthogonal_iff {A : H →L[ℂ] H} {L : Set H} {ξ : H} :
    ξ ∈ semiOrthogonal A L ↔ ∀ η ∈ L, A.deformedInner ξ η = 0 := Iff.rfl

/-- For `0 ≤ A`, `ξ ∈ semiOrthogonal A L` if and only if `⟪A ξ, η⟫_ℂ = 0` for all `η ∈ L`
(matching the paper's inner-product convention `⟨ξ, η⟩_A = ⟨A ξ, η⟩`). -/
theorem mem_semiOrthogonal_iff_inner_left {A : H →L[ℂ] H} (hA : 0 ≤ A) {L : Set H} {ξ : H} :
    ξ ∈ semiOrthogonal A L ↔ ∀ η ∈ L, ⟪A ξ, η⟫_ℂ = 0 := by
  rw [mem_semiOrthogonal_iff]
  refine forall₂_congr fun η _ ↦ ?_
  rw [deformedInner_apply, (nonneg_iff_isPositive.mp hA).inner_left_eq_inner_right]

private theorem mem_orthogonal_span_iff {S : Set H} {v : H} :
    v ∈ (Submodule.span ℂ S)ᗮ ↔ ∀ u ∈ S, ⟪u, v⟫_ℂ = 0 := by
  refine ⟨fun hv u hu ↦ hv u (Submodule.subset_span hu), fun hv u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => exact hv x hx
  | zero => exact inner_zero_left v
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- `L^{\perp_A} = (span ℂ (A '' L))ᗮ`. -/
theorem semiOrthogonal_eq_orthogonal_image (A : H →L[ℂ] H) (L : Set H) :
    semiOrthogonal A L = (Submodule.span ℂ (A '' L))ᗮ := by
  ext ξ
  rw [mem_semiOrthogonal_iff, mem_orthogonal_span_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    deformedInner_apply, inner_eq_zero_symm]

/-- For `0 ≤ A`, `L^{\perp_A} = A⁻¹((span ℂ L)ᗮ)`. -/
theorem semiOrthogonal_eq_comap_orthogonal {A : H →L[ℂ] H} (hA : 0 ≤ A) (L : Set H) :
    semiOrthogonal A L = ((Submodule.span ℂ L)ᗮ).comap (A : H →ₗ[ℂ] H) := by
  ext ξ
  rw [mem_semiOrthogonal_iff_inner_left hA, Submodule.mem_comap, mem_orthogonal_span_iff]
  exact forall₂_congr fun _ _ ↦ inner_eq_zero_symm

/-- An operator `T` is an **`A`-isometry** if `‖T x‖_A = ‖x‖_A` for every `x : H`. -/
def IsSemiIsometry (A T : H →L[ℂ] H) : Prop :=
  ∀ x : H, A.deformedNorm (T x) = A.deformedNorm x

theorem isSemiIsometry_def (A T : H →L[ℂ] H) :
    IsSemiIsometry A T ↔ ∀ x : H, A.deformedNorm (T x) = A.deformedNorm x := Iff.rfl

@[simp, grind =]
theorem isSemiIsometry_iff (A T : H →L[ℂ] H) :
    IsSemiIsometry A T ↔ ∀ x : H, A.deformedNorm (T x) = A.deformedNorm x := Iff.rfl

end SemiHilbertBasic

section SemiHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive operator `A` on `H`, the `A`-seminorm of `ξ` equals `‖A^{1/2} ξ‖`. -/
theorem deformedNorm_eq_norm_sqrt_apply {A : H →L[ℂ] H} (hA : 0 ≤ A) (ξ : H) :
    A.deformedNorm ξ = ‖CFC.sqrt A ξ‖ := by
  have hsqrt_pos : (CFC.sqrt A).IsPositive := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)
  refine (sq_eq_sq₀ (A.deformedNorm_nonneg ξ) (norm_nonneg _)).mp ?_
  rw [A.sq_deformedNorm hA ξ, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    hsqrt_pos.inner_left_eq_inner_right, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self A hA]

private theorem exists_mem_range_deformedNorm_sub_le {A : H →L[ℂ] H} (hA : 0 ≤ A) (η : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ ∈ LinearMap.range (A : H →ₗ[ℂ] H), A.deformedNorm (η - ξ) ≤ ε := by
  by_cases hη : η = 0
  · exact ⟨0, Submodule.zero_mem _, by simp [hη, hε.le]⟩
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  set δ : ℝ := (ε / ‖η‖) ^ 2 with hδ_def
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hε hη_pos)
  have hsqrtδ : Real.sqrt δ * ‖η‖ = ε := by
    rw [hδ_def, Real.sqrt_sq (div_nonneg hε.le hη_pos.le), div_mul_cancel₀ _ hη_pos.ne']
  have hA_sa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hspec_nonneg : ∀ t ∈ spectrum ℝ A, 0 ≤ t := fun t ht ↦ spectrum_nonneg_of_nonneg hA ht
  let g : ℝ → ℝ := fun t ↦ (t + δ)⁻¹
  have hg_cont : ContinuousOn g (spectrum ℝ A) :=
    ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun t ht ↦
      (add_pos_of_nonneg_of_pos (hspec_nonneg t ht) hδ_pos).ne'
  let ξ : H := A (cfc g A η)
  refine ⟨ξ, ⟨cfc g A η, rfl⟩, ?_⟩
  rw [deformedNorm_eq_norm_sqrt_apply hA]
  let rem : ℝ → ℝ := fun t ↦ Real.sqrt t * (1 - t * g t)
  have hrem_cont : ContinuousOn rem (spectrum ℝ A) :=
    Continuous.continuousOn (Real.continuous_sqrt) |>.mul
      (continuousOn_const.sub (continuousOn_id.mul hg_cont))
  have hop : CFC.sqrt A (η - ξ) = cfc rem A η := by
    have hsqrt_eq : CFC.sqrt A = cfc Real.sqrt A := by
      refine CFC.sqrt_unique (a := A) (b := cfc Real.sqrt A) ?_ ?_
      · rw [← cfc_mul Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
          Real.continuous_sqrt.continuousOn]
        refine (cfc_congr (f := fun t ↦ Real.sqrt t * Real.sqrt t) (g := id) fun t ht ↦ ?_).trans
          (cfc_id' ℝ A)
        exact Real.mul_self_sqrt (hspec_nonneg t ht)
      · exact cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t
    have h1 : (1 : H →L[ℂ] H) - A * cfc g A = cfc (fun t ↦ 1 - t * g t) A := by
      calc (1 : H →L[ℂ] H) - A * cfc g A
          = cfc (1 : ℝ → ℝ) A - cfc (fun t : ℝ ↦ t) A * cfc g A := by
            rw [cfc_one ℝ A, cfc_id' ℝ A]
        _ = cfc (1 : ℝ → ℝ) A - cfc (fun t ↦ t * g t) A := by
            rw [cfc_mul (fun t : ℝ ↦ t) g A continuousOn_id hg_cont]
        _ = cfc (fun t ↦ 1 - t * g t) A :=
            (cfc_sub _ _ A continuousOn_const (continuousOn_id.mul hg_cont)).symm
    have h2 : CFC.sqrt A * (1 - A * cfc g A) = cfc rem A := by
      rw [hsqrt_eq, h1, ← cfc_mul Real.sqrt (fun t ↦ 1 - t * g t) A
        Real.continuous_sqrt.continuousOn (continuousOn_const.sub (continuousOn_id.mul hg_cont))]
    calc CFC.sqrt A (η - ξ)
        = (CFC.sqrt A * (1 - A * cfc g A)) η := by
          simp [ξ, mul_apply_eq_comp, sub_apply, map_sub]
      _ = cfc rem A η := by rw [h2]
  have hrem_norm : ‖cfc rem A‖ ≤ Real.sqrt δ := by
    refine norm_cfc_le (Real.sqrt_nonneg δ) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := hspec_nonneg t ht
    have hden_pos : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ_pos
    have hsimp : rem t = Real.sqrt t * δ / (t + δ) := by
      dsimp only [rem, g]
      field_simp [hden_pos.ne']
      ring
    have hnonneg : 0 ≤ rem t := by
      rw [hsimp]
      positivity
    rw [Real.norm_of_nonneg hnonneg, hsimp, div_le_iff₀ hden_pos]
    have hsq : 0 ≤ (Real.sqrt t - Real.sqrt δ) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt t - Real.sqrt δ) ^ 2 =
        t + δ - 2 * (Real.sqrt t * Real.sqrt δ) := by
      calc (Real.sqrt t - Real.sqrt δ) ^ 2
          = Real.sqrt t ^ 2 + Real.sqrt δ ^ 2 - 2 * (Real.sqrt t * Real.sqrt δ) := by ring
        _ = t + δ - 2 * (Real.sqrt t * Real.sqrt δ) := by
          rw [Real.sq_sqrt ht0, Real.sq_sqrt hδ_pos.le]
    have hamgm : Real.sqrt t * Real.sqrt δ ≤ t + δ := by linarith
    calc Real.sqrt t * δ
        = Real.sqrt δ * (Real.sqrt t * Real.sqrt δ) := by
          rw [mul_comm (Real.sqrt δ), mul_assoc, Real.mul_self_sqrt hδ_pos.le]
      _ ≤ Real.sqrt δ * (t + δ) := mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg δ)
  rw [hop]
  calc ‖cfc rem A η‖ ≤ ‖cfc rem A‖ * ‖η‖ := (cfc rem A).le_opNorm η
    _ ≤ Real.sqrt δ * ‖η‖ := mul_le_mul_of_nonneg_right hrem_norm (norm_nonneg η)
    _ = ε := hsqrtδ

/-- **Operator `A`-seminorm identity on `ran A`**: for `0 ≤ A` and `A^{1/2}`-bounded `T`,
`‖T‖_A = sup_{ξ ∈ ran A, ξ ≠ 0} ‖T ξ‖_A / ‖ξ‖_A`. -/
theorem deformedOpSeminorm_eq_sSup_range {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) :
    A.deformedOpSeminorm T =
      sSup {A.deformedNorm (T ξ) / A.deformedNorm ξ |
        (ξ : H) (_ : ξ ∈ LinearMap.range (A : H →ₗ[ℂ] H)) (_ : ξ ≠ 0)} := by
  set S := {A.deformedNorm (T ξ) / A.deformedNorm ξ |
    (ξ : H) (_ : ξ ∈ LinearMap.range (A : H →ₗ[ℂ] H)) (_ : ξ ≠ 0)}
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun r hr ↦ by
    rcases hr with ⟨ξ, -, -, rfl⟩
    exact div_nonneg (A.deformedNorm_nonneg _) (A.deformedNorm_nonneg _)
  have hupper : ∀ r ∈ S, r ≤ A.deformedOpSeminorm T := by
    rintro _ ⟨ξ, hξ, hne, rfl⟩
    have hpos : 0 < A.deformedNorm ξ := lt_of_le_of_ne (A.deformedNorm_nonneg ξ)
      (Ne.symm (mt (deformedNorm_eq_zero_iff_eq_zero_of_mem_range hA hξ).mp hne))
    exact (div_le_iff₀ hpos).mpr (A.deformedNorm_apply_le hT ξ)
  refine le_antisymm (A.deformedOpSeminorm_le hS_nonneg fun η ↦ ?_)
    (Real.sSup_le hupper (A.deformedOpSeminorm_nonneg T))
  obtain ⟨c, hc, hTc⟩ := hT
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (c + sSup S + 1)
  have hden_pos : 0 < c + sSup S + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden_pos
  obtain ⟨ξ, hξ, hdist⟩ := exists_mem_range_deformedNorm_sub_le hA η hδ
  have hξ_bound : A.deformedNorm (T ξ) ≤ sSup S * A.deformedNorm ξ := by
    by_cases hne : ξ = 0
    · simp [hne]
    · have hpos : 0 < A.deformedNorm ξ := lt_of_le_of_ne (A.deformedNorm_nonneg ξ)
        (Ne.symm (mt (deformedNorm_eq_zero_iff_eq_zero_of_mem_range hA hξ).mp hne))
      exact (div_le_iff₀ hpos).mp (le_csSup ⟨A.deformedOpSeminorm T, hupper⟩ ⟨ξ, hξ, hne, rfl⟩)
  have hTη : A.deformedNorm (T η) ≤ A.deformedNorm (T ξ) + c * δ := by
    calc A.deformedNorm (T η)
        = A.deformedNorm (T ξ + T (η - ξ)) := by rw [← map_add, add_sub_cancel]
      _ ≤ A.deformedNorm (T ξ) + A.deformedNorm (T (η - ξ)) := A.deformedNorm_add_le hA _ _
      _ ≤ A.deformedNorm (T ξ) + c * A.deformedNorm (η - ξ) :=
          add_le_add_right (hTc (η - ξ)) _
      _ ≤ A.deformedNorm (T ξ) + c * δ :=
          add_le_add_right (mul_le_mul_of_nonneg_left hdist hc) _
  have hξη : A.deformedNorm ξ ≤ A.deformedNorm η + δ := by
    calc A.deformedNorm ξ
        = A.deformedNorm (η + -(η - ξ)) := by abel_nf
      _ ≤ A.deformedNorm η + A.deformedNorm (-(η - ξ)) := A.deformedNorm_add_le hA _ _
      _ = A.deformedNorm η + A.deformedNorm (η - ξ) := by rw [A.deformedNorm_neg]
      _ ≤ A.deformedNorm η + δ := add_le_add_right hdist _
  have herr : (c + sSup S) * δ ≤ ε := by
    calc (c + sSup S) * δ
        ≤ (c + sSup S + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ ε hden_pos.ne'
  calc A.deformedNorm (T η)
      ≤ sSup S * (A.deformedNorm η + δ) + c * δ := by
        linarith [mul_le_mul_of_nonneg_left hξη hS_nonneg]
    _ = sSup S * A.deformedNorm η + (c + sSup S) * δ := by ring
    _ ≤ sSup S * A.deformedNorm η + ε := by linarith

/-- Variant of `deformedOpSeminorm_eq_sSup_range` guarding `A.deformedNorm ξ ≠ 0` explicitly. -/
theorem deformedOpSeminorm_eq_sSup_range_deformedNorm_ne_zero {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) :
    A.deformedOpSeminorm T =
      sSup {A.deformedNorm (T ξ) / A.deformedNorm ξ |
        (ξ : H) (_ : ξ ∈ LinearMap.range (A : H →ₗ[ℂ] H)) (_ : A.deformedNorm ξ ≠ 0)} := by
  rw [deformedOpSeminorm_eq_sSup_range hA hT]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun ξ ↦ exists_congr fun hξ ↦ ?_
  have hiff : ξ ≠ 0 ↔ A.deformedNorm ξ ≠ 0 :=
    (not_congr (deformedNorm_eq_zero_iff_eq_zero_of_mem_range hA hξ)).symm
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hiff.mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hiff.mpr h1, h2⟩⟩

/-- **Double `A`-orthogonal formula**: for a submodule `L` of `H` and `0 ≤ A`,
`(L^{\perp_A})^{\perp_A} = A⁻¹(\overline{A(L)})`. -/
theorem semiOrthogonal_semiOrthogonal_eq {A : H →L[ℂ] H} (hA : 0 ≤ A) (L : Submodule ℂ H) :
    semiOrthogonal A (semiOrthogonal A (L : Set H) : Set H) =
      (L.map (A : H →ₗ[ℂ] H)).topologicalClosure.comap (A : H →ₗ[ℂ] H) := by
  have himg : Submodule.span ℂ (A '' (L : Set H)) = L.map (A : H →ₗ[ℂ] H) := by
    change Submodule.span ℂ ((A : H →ₗ[ℂ] H) '' (L : Set H)) = L.map (A : H →ₗ[ℂ] H)
    rw [← LinearMap.map_span, Submodule.span_eq]
  rw [semiOrthogonal_eq_comap_orthogonal hA, Submodule.span_eq,
    semiOrthogonal_eq_orthogonal_image, himg, Submodule.orthogonal_orthogonal_eq_closure]

/-- **Counterexample to line 103**: on `H = EuclideanSpace ℂ (Fin 2)` with the positive operator
`A = 1` and submodule `L = ⊤`, `(L^{\perp_A})^{\perp_A} = ⊤`, whereas
`L^{\perp_A} ⊓ (LinearMap.range A)ᗮ = ⊥`. -/
theorem exists_double_semiOrthogonal_ne_inf_orthogonal_range :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (L : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      0 ≤ A ∧
        semiOrthogonal A (semiOrthogonal A (L : Set (EuclideanSpace ℂ (Fin 2))) :
          Set (EuclideanSpace ℂ (Fin 2))) ≠
          semiOrthogonal A (L : Set (EuclideanSpace ℂ (Fin 2))) ⊓
            (LinearMap.range (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))ᗮ := by
  let I₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  refine ⟨I₂, ⊤, nonneg_iff_isPositive.mpr isPositive_one, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have h1 : semiOrthogonal I₂ ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :
      Set (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    have hself : ⟪ξ, ξ⟫_ℂ = 0 := by simpa [I₂] using hξ ξ trivial
    exact inner_self_eq_zero.mp hself
  have h2 : e₀ ∈ semiOrthogonal I₂
      ((⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) : Set (EuclideanSpace ℂ (Fin 2))) := by
    intro η hη
    rw [SetLike.mem_coe, Submodule.mem_bot] at hη
    simp [hη]
  rw [h1] at h
  rw [h] at h2
  have he₀ : e₀ = 0 := (Submodule.mem_bot ℂ).mp h2.1
  have hcoord : (1 : ℂ) = 0 := by simpa [e₀] using congrArg (fun v ↦ v 0) he₀
  exact one_ne_zero hcoord

/-- **Douglas's Range Inclusion Theorem** (repaired Theorem 1.1): for `A, B : H →L[ℂ] H`, the
following are equivalent:
1. `ran B ≤ ran A`;
2. there exists `λ > 0` such that `B ∘L B.adjoint ≤ (λ : ℂ) • (A ∘L A.adjoint)`;
3. there exists `C : H →L[ℂ] H` such that `A ∘L C = B`. -/
theorem douglas_range_inclusion_tfae (A B : H →L[ℂ] H) :
    [LinearMap.range (B : H →ₗ[ℂ] H) ≤ LinearMap.range (A : H →ₗ[ℂ] H),
      ∃ lam : ℝ, 0 < lam ∧ B ∘L B.adjoint ≤ (lam : ℂ) • (A ∘L A.adjoint),
      ∃ C : H →L[ℂ] H, A ∘L C = B].TFAE := by
  have hd14 : LinearMap.range (B : H →ₗ[ℂ] H) ≤ LinearMap.range (A : H →ₗ[ℂ] H) ↔
      ∃ c : ℝ, 0 ≤ c ∧ B ∘L B.adjoint ≤ ((c ^ 2 : ℝ) : ℂ) • (A ∘L A.adjoint) :=
    (douglas_range_tfae B A).out 1 4
  tfae_have 1 ↔ 3 := range_le_iff_exists_comp_eq B A
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨c, -, hle⟩ := hd14.mp h
    refine ⟨c ^ 2 + 1, by positivity, hle.trans ?_⟩
    have hpos : (A ∘L A.adjoint).IsPositive := isPositive_self_comp_adjoint A
    have hcle : ((c ^ 2 : ℝ) : ℂ) ≤ ((c ^ 2 + 1 : ℝ) : ℂ) := by
      exact_mod_cast le_add_of_nonneg_right zero_le_one
    exact smul_le_smul_of_nonneg_right hcle (nonneg_iff_isPositive.mpr hpos)
  tfae_have 2 → 1 := by
    rintro ⟨lam, hlam, hle⟩
    refine hd14.mpr ⟨Real.sqrt lam, Real.sqrt_nonneg lam, ?_⟩
    rwa [Real.sq_sqrt hlam.le]
  tfae_finish

private noncomputable def finTwoMat (a b c d : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private theorem finTwoMat_apply_zero (a b c d : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    finTwoMat a b c d x 0 = a * x 0 + b * x 1 := by
  simp [finTwoMat, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem finTwoMat_apply_one (a b c d : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    finTwoMat a b c d x 1 = c * x 0 + d * x 1 := by
  simp [finTwoMat, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Counterexample to the `B^* B` typo on line 117**: on `EuclideanSpace ℂ (Fin 2)`, let
`A = diag(1, 0)` and `B(z₀, z₁) = (z₁, 0)`. Then `ran B ≤ ran A`, yet there is no `λ > 0`
satisfying `B.adjoint ∘L B ≤ (λ : ℂ) • (A ∘L A.adjoint)`. -/
theorem exists_range_le_not_adjoint_comp_self_le :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      LinearMap.range (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
        LinearMap.range (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        ¬ ∃ lam : ℝ, 0 < lam ∧ B.adjoint ∘L B ≤ (lam : ℂ) • (A ∘L A.adjoint) := by
  let A := finTwoMat 1 0 0 0
  let B := finTwoMat 0 1 0 0
  refine ⟨A, B, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨B x, ?_⟩
    ext i
    fin_cases i <;>
      simp [A, B, finTwoMat_apply_zero, finTwoMat_apply_one]
  · rintro ⟨lam, -, hle⟩
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hpos := (le_def.mp hle).re_inner_nonneg_left e₁
    have hAe₁ : A.adjoint e₁ = 0 := by
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [adjoint_inner_left, inner_zero_left]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        A, e₁, finTwoMat_apply_zero, finTwoMat_apply_one]
    have hBe₁ : ‖B e₁‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, B, e₁, finTwoMat_apply_zero,
        finTwoMat_apply_one]
    have hval : RCLike.re ⟪(((lam : ℂ) • (A ∘L A.adjoint) - B.adjoint ∘L B) e₁), e₁⟫_ℂ = -1 := by
      rw [sub_apply, smul_apply, comp_apply, hAe₁, map_zero, smul_zero, zero_sub,
        inner_neg_left, comp_apply, adjoint_inner_left, inner_self_eq_norm_sq_to_K]
      rw [← RCLike.ofReal_pow, hBe₁]
      simp
    linarith

/-- **Existence and uniqueness of the reduced Douglas solution**: under `ran B ≤ ran A`, there is a
unique `W : H →L[ℂ] H` satisfying `A ∘L W = B`, `ran W ≤ \overline{ran A^*}`, and `ker W = ker B`,
namely `B.rightFactorThru A`. -/
theorem existsUnique_reduced_solution {A B : H →L[ℂ] H}
    (h : LinearMap.range (B : H →ₗ[ℂ] H) ≤ LinearMap.range (A : H →ₗ[ℂ] H)) :
    (∃! W : H →L[ℂ] H,
      A ∘L W = B ∧
        LinearMap.range (W : H →ₗ[ℂ] H) ≤
          (LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure ∧
        LinearMap.ker (W : H →ₗ[ℂ] H) = LinearMap.ker (B : H →ₗ[ℂ] H)) ∧
      (A ∘L B.rightFactorThru A = B ∧
        LinearMap.range (B.rightFactorThru A : H →ₗ[ℂ] H) ≤
          (LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure ∧
        LinearMap.ker (B.rightFactorThru A : H →ₗ[ℂ] H) = LinearMap.ker (B : H →ₗ[ℂ] H)) := by
  have hex : A ∘L B.rightFactorThru A = B ∧
      LinearMap.range (B.rightFactorThru A : H →ₗ[ℂ] H) ≤
        (LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure ∧
      LinearMap.ker (B.rightFactorThru A : H →ₗ[ℂ] H) = LinearMap.ker (B : H →ₗ[ℂ] H) :=
    ⟨comp_rightFactorThru h, range_rightFactorThru_le_topologicalClosure_range_adjoint B A,
      ker_rightFactorThru h⟩
  refine ⟨⟨B.rightFactorThru A, hex, ?_⟩, hex⟩
  rintro W ⟨hAW, hWrange, -⟩
  exact (eq_rightFactorThru_iff h).mpr ⟨hAW, A.orthogonal_ker.symm ▸ hWrange⟩

/-- Operator-norm closure inclusion
`closure B_A(H) ⊆ {T : ran(T^* A) ≤ \overline{ran A}}`. -/
theorem closure_semiAdjointSubalgebra_subset (A : H →L[ℂ] H) :
    closure (A.semiAdjointSubalgebra : Set (H →L[ℂ] H)) ⊆
      {T : H →L[ℂ] H |
        LinearMap.range ((T.adjoint ∘L A) : H →ₗ[ℂ] H) ≤
          (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure} := by
  have hsub : (A.semiAdjointSubalgebra : Set (H →L[ℂ] H)) ⊆
      {T : H →L[ℂ] H |
        LinearMap.range ((T.adjoint ∘L A) : H →ₗ[ℂ] H) ≤
          (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure} := fun T hT ↦
    hT.trans (Submodule.le_topologicalClosure _)
  refine closure_minimal hsub ?_
  have heq : {T : H →L[ℂ] H |
      LinearMap.range ((T.adjoint ∘L A) : H →ₗ[ℂ] H) ≤
        (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure} =
      ⋂ x : H, {T : H →L[ℂ] H |
        T.adjoint (A x) ∈ (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x ↦ h ⟨x, rfl⟩, ?_⟩
    rintro h _ ⟨x, rfl⟩
    exact h x
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have hcont : Continuous (fun T : H →L[ℂ] H ↦ T.adjoint (A x)) :=
    (ContinuousLinearMap.apply ℂ H (A x)).continuous.comp
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous
  exact (Submodule.isClosed_topologicalClosure _).preimage hcont

/-- **`B_{A^{1/2}}(H)` characterization**: for `0 ≤ A`, `T` admits an `A^{1/2}`-adjoint if and only
if `T` is `A^{1/2}`-bounded (equivalently `∃ c > 0, ∀ ξ, ‖T ξ‖_A ≤ c * ‖ξ‖_A`). -/
theorem hasSemiAdjoint_sqrt_iff_isSemiBounded {A T : H →L[ℂ] H} (hA : 0 ≤ A) :
    (CFC.sqrt A).HasSemiAdjoint T ↔ A.IsSemiBounded T := by
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt A) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  rw [hasSemiAdjoint_def, range_le_iff_exists_adjoint_norm_le, isSemiBounded_def]
  simp only [adjoint_comp, hsqrt_sa.adjoint_eq, adjoint_adjoint, comp_apply,
    ← deformedNorm_eq_norm_sqrt_apply hA]

/-- Strict-positivity constant variant of `hasSemiAdjoint_sqrt_iff_isSemiBounded` matching line 145
(`∃ c > 0, ∀ ξ, ‖T ξ‖_A ≤ c ‖ξ‖_A`). -/
theorem hasSemiAdjoint_sqrt_iff_exists_pos_deformedNorm_le {A T : H →L[ℂ] H} (hA : 0 ≤ A) :
    (CFC.sqrt A).HasSemiAdjoint T ↔
      ∃ c : ℝ, 0 < c ∧ ∀ ξ : H, A.deformedNorm (T ξ) ≤ c * A.deformedNorm ξ := by
  rw [hasSemiAdjoint_sqrt_iff_isSemiBounded hA, isSemiBounded_def]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c + 1, by linarith, fun ξ ↦ (h ξ).trans ?_⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc.le, h⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (A.deformedNorm_nonneg ξ)

/-- **Moore–Penrose formula for the reduced `A`-adjoint**: when `A` has closed range and
`A.HasSemiAdjoint T`, `A.semiAdjoint T = A.moorePenrose hA ∘L T.adjoint ∘L A`. -/
theorem semiAdjoint_eq_moorePenrose_comp {A T : H →L[ℂ] H}
    (hA_closed : IsClosed (LinearMap.range (A : H →ₗ[ℂ] H) : Set H))
    (hT : A.HasSemiAdjoint T) :
    A.semiAdjoint T = A.moorePenrose hA_closed ∘L T.adjoint ∘L A := by
  symm
  rw [semiAdjoint_def, eq_rightFactorThru_iff hT]
  refine ⟨?_, ?_⟩
  · ext ξ
    rw [comp_apply, comp_apply, comp_apply]
    exact A.apply_moorePenrose_of_mem_range hA_closed (hT ⟨ξ, rfl⟩)
  · rintro _ ⟨ξ, rfl⟩
    exact A.moorePenrose_apply_mem_ker_orthogonal hA_closed _

/-! #### Semi-Hilbertian Operator Classes -/

/-- An operator `T` is **`A`-normal** if it admits an `A`-adjoint and commutes with
`A.semiAdjoint T`. -/
def IsSemiNormal (A T : H →L[ℂ] H) : Prop :=
  A.HasSemiAdjoint T ∧ T ∘L A.semiAdjoint T = A.semiAdjoint T ∘L T

theorem isSemiNormal_def (A T : H →L[ℂ] H) :
    IsSemiNormal A T ↔ A.HasSemiAdjoint T ∧ T ∘L A.semiAdjoint T = A.semiAdjoint T ∘L T :=
  Iff.rfl

@[simp, grind =]
theorem isSemiNormal_iff (A T : H →L[ℂ] H) :
    IsSemiNormal A T ↔ A.HasSemiAdjoint T ∧ T ∘L A.semiAdjoint T = A.semiAdjoint T ∘L T :=
  Iff.rfl

/-- An operator `T` is **`A`-quasinormal** if it admits an `A`-adjoint and
`T ∘L A.semiAdjoint T ∘L T = A.semiAdjoint T ∘L (T ∘L T)`. -/
def IsSemiQuasinormal (A T : H →L[ℂ] H) : Prop :=
  A.HasSemiAdjoint T ∧ T ∘L A.semiAdjoint T ∘L T = A.semiAdjoint T ∘L (T ∘L T)

theorem isSemiQuasinormal_def (A T : H →L[ℂ] H) :
    IsSemiQuasinormal A T ↔
      A.HasSemiAdjoint T ∧ T ∘L A.semiAdjoint T ∘L T = A.semiAdjoint T ∘L (T ∘L T) :=
  Iff.rfl

@[simp, grind =]
theorem isSemiQuasinormal_iff (A T : H →L[ℂ] H) :
    IsSemiQuasinormal A T ↔
      A.HasSemiAdjoint T ∧ T ∘L A.semiAdjoint T ∘L T = A.semiAdjoint T ∘L (T ∘L T) :=
  Iff.rfl

/-- Every `A`-normal operator is `A`-quasinormal. -/
theorem IsSemiNormal.isSemiQuasinormal {A T : H →L[ℂ] H} (h : IsSemiNormal A T) :
    IsSemiQuasinormal A T :=
  ⟨h.1, by rw [← comp_assoc, h.2, comp_assoc]⟩

/-- An operator `T` on `H` is **hyponormal** if `T ∘L T.adjoint ≤ T.adjoint ∘L T`. -/
def IsHyponormal (T : H →L[ℂ] H) : Prop :=
  T ∘L T.adjoint ≤ T.adjoint ∘L T

theorem isHyponormal_def (T : H →L[ℂ] H) :
    IsHyponormal T ↔ T ∘L T.adjoint ≤ T.adjoint ∘L T := Iff.rfl

@[simp, grind =]
theorem isHyponormal_iff (T : H →L[ℂ] H) :
    IsHyponormal T ↔ T ∘L T.adjoint ≤ T.adjoint ∘L T := Iff.rfl

/-- An operator `T` is **`A`-hyponormal** if `A.HasSemiAdjoint T` and
`T ∘L A ∘L T.adjoint ≤ T.adjoint ∘L A ∘L T`. -/
def IsSemiHyponormal (A T : H →L[ℂ] H) : Prop :=
  A.HasSemiAdjoint T ∧ T ∘L A ∘L T.adjoint ≤ T.adjoint ∘L A ∘L T

theorem isSemiHyponormal_def (A T : H →L[ℂ] H) :
    IsSemiHyponormal A T ↔ A.HasSemiAdjoint T ∧ T ∘L A ∘L T.adjoint ≤ T.adjoint ∘L A ∘L T :=
  Iff.rfl

@[simp, grind =]
theorem isSemiHyponormal_iff (A T : H →L[ℂ] H) :
    IsSemiHyponormal A T ↔ A.HasSemiAdjoint T ∧ T ∘L A ∘L T.adjoint ≤ T.adjoint ∘L A ∘L T :=
  Iff.rfl

/-- **Gram characterization of `A`-isometries**: for `0 ≤ A`, `T` is an `A`-isometry if and only if
`T.adjoint ∘L A ∘L T = A`. -/
theorem isSemiIsometry_iff_adjoint_comp_eq {A T : H →L[ℂ] H} (hA : 0 ≤ A) :
    IsSemiIsometry A T ↔ T.adjoint ∘L A ∘L T = A := by
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt A) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  have hgram : (CFC.sqrt A ∘L T).adjoint ∘L (CFC.sqrt A ∘L T) = T.adjoint ∘L A ∘L T := by
    rw [adjoint_comp, hsqrt_sa.adjoint_eq]
    calc (T.adjoint ∘L CFC.sqrt A) ∘L (CFC.sqrt A ∘L T)
        = T.adjoint ∘L (CFC.sqrt A * CFC.sqrt A) ∘L T := by
          rw [mul_def, comp_assoc, comp_assoc]
      _ = T.adjoint ∘L A ∘L T := by rw [CFC.sqrt_mul_sqrt_self A hA]
  have hAgram : (CFC.sqrt A).adjoint ∘L CFC.sqrt A = A := by
    rw [hsqrt_sa.adjoint_eq, ← mul_def, CFC.sqrt_mul_sqrt_self A hA]
  rw [isSemiIsometry_def]
  simp_rw [deformedNorm_eq_norm_sqrt_apply hA, ← ContinuousLinearMap.comp_apply (CFC.sqrt A) T]
  rw [← adjoint_comp_self_eq_adjoint_comp_self_iff, hgram, hAgram, eq_comm]

/-- An operator `T` is **`A`-unitary** (in the sense of `e.a.tex`, lines 380–383) if both `T` and
`T.adjoint` are `A`-isometries. -/
def IsSemiUnitary (A T : H →L[ℂ] H) : Prop :=
  IsSemiIsometry A T ∧ IsSemiIsometry A T.adjoint

theorem isSemiUnitary_def (A T : H →L[ℂ] H) :
    IsSemiUnitary A T ↔ IsSemiIsometry A T ∧ IsSemiIsometry A T.adjoint := Iff.rfl

@[simp, grind =]
theorem isSemiUnitary_iff (A T : H →L[ℂ] H) :
    IsSemiUnitary A T ↔ IsSemiIsometry A T ∧ IsSemiIsometry A T.adjoint := Iff.rfl

/-- **Gram characterization of `A`-unitary operators**: for `0 ≤ A`, `T` is `A`-unitary if and only
if `T.adjoint ∘L A ∘L T = A` and `T ∘L A ∘L T.adjoint = A`. -/
theorem isSemiUnitary_iff_comp_eq {A T : H →L[ℂ] H} (hA : 0 ≤ A) :
    IsSemiUnitary A T ↔ T.adjoint ∘L A ∘L T = A ∧ T ∘L A ∘L T.adjoint = A := by
  rw [isSemiUnitary_def, isSemiIsometry_iff_adjoint_comp_eq hA,
    isSemiIsometry_iff_adjoint_comp_eq hA, adjoint_adjoint]

/-- The **`A`-kernel** `\mathcal{N}_A(T)` of `T`, defined as `ker(A^{1/2} ∘L T)`. -/
def semiKer (A T : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.ker ((CFC.sqrt A ∘L T) : H →ₗ[ℂ] H)

theorem semiKer_def (A T : H →L[ℂ] H) :
    semiKer A T = LinearMap.ker ((CFC.sqrt A ∘L T) : H →ₗ[ℂ] H) := rfl

@[simp, grind =]
theorem mem_semiKer_iff {A T : H →L[ℂ] H} {x : H} :
    x ∈ semiKer A T ↔ CFC.sqrt A (T x) = 0 := Iff.rfl

/-- For `0 ≤ A`, `x ∈ semiKer A T` if and only if `A.deformedNorm (T x) = 0`. -/
theorem mem_semiKer_iff_deformedNorm_eq_zero {A T : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    x ∈ semiKer A T ↔ A.deformedNorm (T x) = 0 := by
  rw [mem_semiKer_iff, deformedNorm_eq_norm_sqrt_apply hA, norm_eq_zero]

/-- For `0 ≤ A`, `semiKer A T = ker(A ∘L T)`. -/
theorem semiKer_eq_ker_comp {A T : H →L[ℂ] H} (hA : 0 ≤ A) :
    semiKer A T = LinearMap.ker ((A ∘L T) : H →ₗ[ℂ] H) := by
  ext x
  rw [mem_semiKer_iff_deformedNorm_eq_zero hA, A.deformedNorm_eq_zero_iff hA]
  rfl

/-- An operator `T` is an **`A`-partial isometry** if `‖T x‖_A = ‖x‖_A` for every
`x ∈ (semiKer A T)^{\perp_A}`. -/
def IsSemiPartialIsometry (A T : H →L[ℂ] H) : Prop :=
  ∀ x ∈ semiOrthogonal A (semiKer A T : Set H), A.deformedNorm (T x) = A.deformedNorm x

theorem isSemiPartialIsometry_def (A T : H →L[ℂ] H) :
    IsSemiPartialIsometry A T ↔
      ∀ x ∈ semiOrthogonal A (semiKer A T : Set H), A.deformedNorm (T x) = A.deformedNorm x :=
  Iff.rfl

@[simp, grind =]
theorem isSemiPartialIsometry_iff (A T : H →L[ℂ] H) :
    IsSemiPartialIsometry A T ↔
      ∀ x ∈ semiOrthogonal A (semiKer A T : Set H), A.deformedNorm (T x) = A.deformedNorm x :=
  Iff.rfl

/-- Every `A`-isometry is an `A`-partial isometry. -/
theorem IsSemiIsometry.isSemiPartialIsometry {A T : H →L[ℂ] H} (h : IsSemiIsometry A T) :
    IsSemiPartialIsometry A T :=
  fun x _ ↦ h x

end SemiHilbert

/-! ### Part B: Multiplication, Composition, and Weighted Composition Operators on `L²(μ)` -/

section L2Operators

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-! #### Multiplication Operators on `L²(μ)` -/

/-- Bounded multiplication operator `M_u : L²(μ) →L[ℂ] L²(μ)` induced by an essentially bounded
complex symbol `u : X → ℂ` (`MemLp u ∞ μ`). -/
def mulOp (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  MeasureTheory.Lp.multiplicationOperator (hu.toLp u)

theorem mulOp_def (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ) :
    mulOp μ u hu = MeasureTheory.Lp.multiplicationOperator (hu.toLp u) := rfl

/-- `mulOp μ u hu f` acts pointwise almost everywhere as `x ↦ u x * f x`. -/
theorem coeFn_mulOp (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ) (f : Lp ℂ 2 μ) :
    mulOp μ u hu f =ᵐ[μ] fun x ↦ u x * f x := by
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (hu.toLp u) f, hu.coeFn_toLp]
    with x hx hux
  rw [mulOp_def, hx, hux, smul_eq_mul]

/-- Two `L^∞` symbols that agree `μ`-almost everywhere induce the same multiplication operator. -/
theorem mulOp_congr_ae {u v : X → ℂ} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) (huv : u =ᵐ[μ] v) :
    mulOp μ u hu = mulOp μ v hv := by
  ext f
  filter_upwards [coeFn_mulOp μ u hu f, coeFn_mulOp μ v hv f, huv] with x hu' hv' hx
  rw [hu', hv', hx]

/-- Two multiplication operators on a `σ`-finite measure space are equal if and only if their
symbols agree `μ`-almost everywhere. -/
theorem mulOp_eq_iff_ae_eq [SigmaFinite μ] {u v : X → ℂ} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) :
    mulOp μ u hu = mulOp μ v hv ↔ u =ᵐ[μ] v := by
  refine ⟨fun h ↦ ?_, mulOp_congr_ae hu hv⟩
  have hzero : mulOp μ (u - v) (hu.sub hv) = 0 := by
    ext f
    rw [zero_apply]
    have hf := DFunLike.congr_fun h f
    filter_upwards [coeFn_mulOp μ (u - v) (hu.sub hv) f,
      coeFn_mulOp μ u hu f, coeFn_mulOp μ v hv f,
      Lp.coeFn_sub (mulOp μ u hu f) (mulOp μ v hv f), Lp.coeFn_zero ℂ 2 μ]
      with x hsub hu' hv' hlp h0
    have hdiff : mulOp μ u hu f - mulOp μ v hv f = 0 := sub_eq_zero.mpr hf
    have hx0 : (mulOp μ u hu f - mulOp μ v hv f) x = (0 : Lp ℂ 2 μ) x := by rw [hdiff]
    rw [hsub, Pi.sub_apply, sub_mul, ← hu', ← hv', ← Pi.sub_apply, ← hlp, hx0]
  have hnorm : ‖(hu.sub hv).toLp (u - v)‖ = 0 := by
    rw [← MeasureTheory.Lp.norm_multiplicationOperator (E := ℂ) ((hu.sub hv).toLp (u - v))]
    have heq : MeasureTheory.Lp.multiplicationOperator (E := ℂ) ((hu.sub hv).toLp (u - v)) =
        mulOp μ (u - v) (hu.sub hv) := by
      rw [← mulOp_def]
    rw [heq, hzero, norm_zero]
  have htoLp : (hu.sub hv).toLp (u - v) = 0 := norm_eq_zero.mp hnorm
  filter_upwards [(hu.sub hv).coeFn_toLp, Lp.coeFn_zero ℂ ∞ μ] with x hx h0
  rw [htoLp] at hx
  exact sub_eq_zero.mp (hx.symm.trans h0)

/-- A multiplication operator vanishes on a `σ`-finite space if and only if its symbol vanishes
`μ`-almost everywhere. -/
theorem mulOp_eq_zero_iff_ae_eq_zero [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ) :
    mulOp μ u hu = 0 ↔ u =ᵐ[μ] 0 := by
  have h0 : mulOp μ (0 : X → ℂ) MemLp.zero = 0 := by
    ext f
    rw [zero_apply]
    filter_upwards [coeFn_mulOp μ (0 : X → ℂ) MemLp.zero f, Lp.coeFn_zero ℂ 2 μ] with x hx hz
    rw [hx, Pi.zero_apply, zero_mul, hz, Pi.zero_apply]
  rw [← h0, mulOp_eq_iff_ae_eq hu MemLp.zero]

/-- The Hilbert-space adjoint of `M_u` is `M_{\overline{u}}`. -/
@[simp]
theorem adjoint_mulOp (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ) :
    (mulOp μ u hu).adjoint = mulOp μ (star u) hu.star := by
  rw [mulOp_def, mulOp_def, MeasureTheory.Lp.adjoint_multiplicationOperator]
  congr 1

/-- Composing multiplication operators multiplies their symbols pointwise. -/
theorem mulOp_comp_mulOp (μ : Measure X) {u v : X → ℂ} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ)
    (huv : MemLp (u * v) ∞ μ := hu.mul hv) :
    mulOp μ u hu ∘L mulOp μ v hv = mulOp μ (u * v) huv := by
  ext f
  filter_upwards [coeFn_mulOp μ u hu (mulOp μ v hv f), coeFn_mulOp μ v hv f,
    coeFn_mulOp μ (u * v) huv f] with x hu' hv' huv'
  simp [comp_apply, hu', hv', huv', mul_assoc]

/-- Bounded multiplication operator `M_u : L²(μ) →L[ℂ] L²(μ)` induced by an essentially bounded
real-valued symbol `u : X → ℝ` (`MemLp u ∞ μ`). -/
def realMulOp (μ : Measure X) (u : X → ℝ) (hu : MemLp u ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulOp μ (Complex.ofRealCLM ∘ u) (Complex.ofRealCLM.comp_memLp' hu)

theorem realMulOp_def (μ : Measure X) (u : X → ℝ) (hu : MemLp u ∞ μ) :
    realMulOp μ u hu = mulOp μ (Complex.ofRealCLM ∘ u) (Complex.ofRealCLM.comp_memLp' hu) := rfl

theorem coeFn_realMulOp (μ : Measure X) (u : X → ℝ) (hu : MemLp u ∞ μ) (f : Lp ℂ 2 μ) :
    realMulOp μ u hu f =ᵐ[μ] fun x ↦ (u x : ℂ) * f x :=
  coeFn_mulOp μ _ _ f

theorem realMulOp_congr_ae {u v : X → ℝ} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) (huv : u =ᵐ[μ] v) :
    realMulOp μ u hu = realMulOp μ v hv :=
  mulOp_congr_ae _ _ (huv.mono fun _ hx ↦ congrArg Complex.ofReal hx)

theorem realMulOp_eq_iff_ae_eq [SigmaFinite μ] {u v : X → ℝ} (hu : MemLp u ∞ μ)
    (hv : MemLp v ∞ μ) :
    realMulOp μ u hu = realMulOp μ v hv ↔ u =ᵐ[μ] v := by
  rw [realMulOp_def, realMulOp_def, mulOp_eq_iff_ae_eq]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ Complex.ofReal_injective hx,
    fun h ↦ h.mono fun _ hx ↦ congrArg Complex.ofReal hx⟩

/-- Multiplication by a real-valued `L^∞` symbol is self-adjoint on `L²(μ)`. -/
@[simp]
theorem adjoint_realMulOp (μ : Measure X) (u : X → ℝ) (hu : MemLp u ∞ μ) :
    (realMulOp μ u hu).adjoint = realMulOp μ u hu := by
  rw [realMulOp_def, adjoint_mulOp]
  exact mulOp_congr_ae _ _ (Filter.Eventually.of_forall fun x ↦ Complex.conj_ofReal (u x))

theorem isSelfAdjoint_realMulOp (μ : Measure X) (u : X → ℝ) (hu : MemLp u ∞ μ) :
    IsSelfAdjoint (realMulOp μ u hu) :=
  isSelfAdjoint_iff'.mpr (adjoint_realMulOp μ u hu)

theorem realMulOp_comp_realMulOp (μ : Measure X) {u v : X → ℝ} (hu : MemLp u ∞ μ)
    (hv : MemLp v ∞ μ) (huv : MemLp (u * v) ∞ μ := hu.mul hv) :
    realMulOp μ u hu ∘L realMulOp μ v hv = realMulOp μ (u * v) huv := by
  rw [realMulOp_def, realMulOp_def, realMulOp_def, mulOp_comp_mulOp]
  exact mulOp_congr_ae _ _ (Filter.Eventually.of_forall fun x ↦ (Complex.ofReal_mul _ _).symm)

/-- If `0 ≤ᵐ[μ] u`, then `realMulOp μ u hu` is a positive operator on `L²(μ)` (`0 ≤ M_u`). -/
theorem nonneg_realMulOp_of_ae_nonneg {u : X → ℝ} (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u) :
    0 ≤ realMulOp μ u hu := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_realMulOp μ u hu, fun f ↦ ?_⟩
  rw [reApplyInnerSelf, L2.inner_def]
  have hint : Integrable (fun x ↦ ⟪realMulOp μ u hu f x, f x⟫_ℂ) μ := L2.integrable_inner _ _
  change 0 ≤ Complex.reCLM (∫ x, ⟪realMulOp μ u hu f x, f x⟫_ℂ ∂μ)
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_realMulOp μ u hu f, hu_nn] with x hx hux
  change 0 ≤ RCLike.re ⟪realMulOp μ u hu f x, f x⟫_ℂ
  have hval : ⟪(u x : ℂ) * f x, f x⟫_ℂ = ((u x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm, mul_comm (f x),
      RCLike.conj_mul]
    push_cast
    rfl
  rw [hx, hval]
  change 0 ≤ Complex.re ((u x * ‖f x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_re]
  change 0 ≤ u x at hux
  exact mul_nonneg hux (sq_nonneg _)

/-- Modified inner product formula for `A = M_u` (`e.a.tex`, line 154): in Mathlib's right-linear
convention `A.deformedInner g f = ⟪g, M_u f⟫_ℂ = ∫ u(x) f(x) \overline{g(x)} dμ(x)`. -/
theorem deformedInner_realMulOp (μ : Measure X) (u : X → ℝ) (hu : MemLp u ∞ μ)
    (f g : Lp ℂ 2 μ) :
    (realMulOp μ u hu).deformedInner g f = ∫ x, (u x : ℂ) * f x * conj (g x) ∂μ := by
  rw [deformedInner_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realMulOp μ u hu f] with x hx
  rw [hx, RCLike.inner_apply, mul_assoc]

/-- Squared modified norm formula `(M_u).deformedNorm f ^ 2 = ∫ u(x) ‖f(x)‖^2 dμ(x)` (`e.a.tex`,
line 158) when `0 ≤ᵐ[μ] u`. -/
theorem sq_deformedNorm_realMulOp {u : X → ℝ} (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u)
    (f : Lp ℂ 2 μ) :
    (realMulOp μ u hu).deformedNorm f ^ 2 = ∫ x, u x * ‖f x‖ ^ 2 ∂μ := by
  have hpos := nonneg_realMulOp_of_ae_nonneg hu hu_nn
  rw [(realMulOp μ u hu).sq_deformedNorm hpos f, ← deformedInner_apply,
    deformedInner_realMulOp μ u hu f f]
  have heq : (fun x ↦ (u x : ℂ) * f x * conj (f x)) =
      fun x ↦ ((u x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [mul_assoc, mul_comm (f x), RCLike.conj_mul, ← RCLike.ofReal_pow, Complex.ofReal_mul]
    rfl
  rw [heq]
  change Complex.reCLM (∫ x, Complex.ofRealCLM (u x * ‖f x‖ ^ 2) ∂μ) = _
  have hint : Integrable (fun x ↦ Complex.ofRealCLM (u x * ‖f x‖ ^ 2)) μ := by
    have hinner := L2.integrable_inner (𝕜 := ℂ) f (realMulOp μ u hu f)
    refine hinner.congr ?_
    filter_upwards [coeFn_realMulOp μ u hu f] with x hx
    change ⟪f x, realMulOp μ u hu f x⟫_ℂ = ((u x * ‖f x‖ ^ 2 : ℝ) : ℂ)
    rw [hx, RCLike.inner_apply, mul_assoc, mul_comm (f x), RCLike.conj_mul,
      ← RCLike.ofReal_pow, Complex.ofReal_mul]
    rfl
  rw [← Complex.reCLM.integral_comp_comm hint]
  rfl

/-- Modified norm formula `(M_u).deformedNorm f = √(∫ u(x) ‖f(x)‖^2 dμ(x))` (`e.a.tex`, line 158)
when `0 ≤ᵐ[μ] u`. -/
theorem deformedNorm_realMulOp {u : X → ℝ} (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u)
    (f : Lp ℂ 2 μ) :
    (realMulOp μ u hu).deformedNorm f = Real.sqrt (∫ x, u x * ‖f x‖ ^ 2 ∂μ) := by
  rw [← sq_deformedNorm_realMulOp hu hu_nn f,
    Real.sqrt_sq ((realMulOp μ u hu).deformedNorm_nonneg f)]

/-! #### Bounded Nonsingular Composition Symbols and Radon–Nikodym Densities -/

/-- A self-map `φ : X → X` induces a bounded composition operator on `L²(μ)` when `φ` is measurable
and its pushforward `μ.map φ` is dominated by a finite scalar multiple of `μ`. On a `σ`-finite
measure space `(X, μ)`, this condition implies non-singularity (`μ.map φ ≪ μ`), `σ`-finiteness of
both `μ.map φ` and the pullback trim `μ.trim φ⁻¹`, and essential boundedness of `h_φ = d(μ∘φ⁻¹)/dμ`,
and is equivalent to `L²(μ)`-boundedness of `f ↦ f ∘ φ`. -/
def HasBoundedCompositionOp (μ : Measure X) (φ : X → X) : Prop :=
  Measurable φ ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.map φ ≤ c • μ

theorem hasBoundedCompositionOp_def (μ : Measure X) (φ : X → X) :
    HasBoundedCompositionOp μ φ ↔ Measurable φ ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.map φ ≤ c • μ := Iff.rfl

@[simp, grind =]
theorem hasBoundedCompositionOp_iff (μ : Measure X) (φ : X → X) :
    HasBoundedCompositionOp μ φ ↔ Measurable φ ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.map φ ≤ c • μ := Iff.rfl

theorem HasBoundedCompositionOp.measurable {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    Measurable φ := hφ.1

theorem HasBoundedCompositionOp.quasiMeasurePreserving {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) : QuasiMeasurePreserving φ μ μ :=
  .of_map_le_smul hφ.1 hφ.2.choose_spec.2

/-- Every bounded composition symbol is non-singular (`μ.map φ ≪ μ`). -/
theorem HasBoundedCompositionOp.absolutelyContinuous {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) : μ.map φ ≪ μ :=
  Measure.absolutelyContinuous_of_le_smul hφ.2.choose_spec.2

/-- The identity map induces the identity composition operator. -/
theorem HasBoundedCompositionOp.id (μ : Measure X) : HasBoundedCompositionOp μ id :=
  ⟨measurable_id, 1, ENNReal.one_ne_top, by simp⟩

/-- Bounded composition symbols are closed under composition. -/
theorem HasBoundedCompositionOp.comp {φ ψ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hψ : HasBoundedCompositionOp μ ψ) : HasBoundedCompositionOp μ (ψ ∘ φ) := by
  rcases hφ with ⟨hmφ, c₁, hc₁, hle₁⟩
  rcases hψ with ⟨hmψ, c₂, hc₂, hle₂⟩
  refine ⟨hmψ.comp hmφ, c₁ * c₂, ENNReal.mul_ne_top hc₁ hc₂, ?_⟩
  rw [← Measure.map_map hmψ hmφ, Measure.le_iff]
  intro s hs
  calc (μ.map φ).map ψ s
      = μ.map φ (ψ ⁻¹' s) := Measure.map_apply hmψ hs
    _ ≤ c₁ * μ (ψ ⁻¹' s) := hle₁ (ψ ⁻¹' s)
    _ = c₁ * μ.map ψ s := by rw [Measure.map_apply hmψ hs]
    _ ≤ c₁ * (c₂ * μ s) := mul_le_mul_right (hle₂ s) c₁
    _ = ((c₁ * c₂) • μ) s := by simp [mul_assoc]

/-- On a `σ`-finite measure space, `HasBoundedCompositionOp μ φ` implies `SigmaFinite (μ.map φ)`. -/
theorem HasBoundedCompositionOp.sigmaFinite_map [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) : SigmaFinite (μ.map φ) := by
  rcases hφ with ⟨-, c, hc, hle⟩
  refine ⟨⟨⟨spanningSets μ, fun _ ↦ trivial, fun n ↦ ?_, iUnion_spanningSets μ⟩⟩⟩
  exact (hle (spanningSets μ n)).trans_lt
    (ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top μ n))

/-- On a `σ`-finite measure space, `HasBoundedCompositionOp μ φ` implies that `μ` trimmed to the
pullback σ-algebra `mX.comap φ` is `σ`-finite! -/
theorem HasBoundedCompositionOp.sigmaFinite_trim [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) : SigmaFinite (μ.trim hφ.1.comap_le) := by
  rcases hφ with ⟨hm, c, hc, hle⟩
  refine ⟨⟨⟨fun n ↦ φ ⁻¹' spanningSets μ n,
    fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hmeas : MeasurableSet[mX.comap φ] (φ ⁻¹' spanningSets μ n) :=
      ⟨spanningSets μ n, measurableSet_spanningSets μ n, rfl⟩
    rw [trim_measurableSet_eq hm.comap_le hmeas,
      ← Measure.map_apply hm (measurableSet_spanningSets μ n)]
    exact (hle _).trans_lt (ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top μ n))
  · rw [← Set.preimage_iUnion, iUnion_spanningSets μ, Set.preimage_univ]

/-- The real-valued **Radon–Nikodym density** `h_φ = (d(μ ∘ φ⁻¹)/dμ).toReal`
(`e.a.tex`, line 163). -/
def rnDensity (μ : Measure X) (φ : X → X) : X → ℝ :=
  fun x ↦ ((μ.map φ).rnDeriv μ x).toReal

theorem rnDensity_def (μ : Measure X) (φ : X → X) :
    rnDensity μ φ = fun x ↦ ((μ.map φ).rnDeriv μ x).toReal := rfl

@[simp, grind =]
theorem rnDensity_apply (μ : Measure X) (φ : X → X) (x : X) :
    rnDensity μ φ x = ((μ.map φ).rnDeriv μ x).toReal := rfl

theorem rnDensity_nonneg (μ : Measure X) (φ : X → X) (x : X) : 0 ≤ rnDensity μ φ x :=
  ENNReal.toReal_nonneg

@[fun_prop]
theorem measurable_rnDensity (μ : Measure X) (φ : X → X) : Measurable (rnDensity μ φ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Under `HasBoundedCompositionOp μ φ` on a `σ`-finite measure space, `rnDensity μ φ` is
essentially bounded (`MemLp (rnDensity μ φ) ∞ μ`). -/
theorem HasBoundedCompositionOp.memLp_rnDensity_top [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) : MemLp (rnDensity μ φ) ∞ μ := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  rcases hφ with ⟨_, c, hc, hle⟩
  have hrn_le : (μ.map φ).rnDeriv μ ≤ᵐ[μ] fun _ ↦ c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ ↦ ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (hle s)
  refine memLp_top_of_bound (measurable_rnDensity μ φ).aestronglyMeasurable c.toReal ?_
  filter_upwards [hrn_le] with x hx
  rw [rnDensity_apply, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hc hx

/-- Recovering `(μ.map φ).rnDeriv μ` from `rnDensity μ φ` almost everywhere. -/
theorem ofReal_rnDensity_ae_eq_rnDeriv [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) :
    (fun x ↦ ENNReal.ofReal (rnDensity μ φ x)) =ᵐ[μ] (μ.map φ).rnDeriv μ := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  filter_upwards [Measure.rnDeriv_lt_top (μ.map φ) μ] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- **Boundedness characterization of `HasBoundedCompositionOp`**: on a `σ`-finite measure space,
`HasBoundedCompositionOp μ φ` is equivalent to non-singularity (`μ.map φ ≪ μ`), `σ`-finiteness of
`μ.map φ`, and essential boundedness of `rnDensity μ φ`, and also equivalent to boundedness of
precomposition `f ↦ f ∘ φ` on `L²(μ)`. -/
theorem hasBoundedCompositionOp_iff_memLp_rnDensity_top [SigmaFinite μ] {φ : X → X} :
    HasBoundedCompositionOp μ φ ↔
      Measurable φ ∧ μ.map φ ≪ μ ∧ SigmaFinite (μ.map φ) ∧ MemLp (rnDensity μ φ) ∞ μ := by
  refine ⟨fun hφ ↦ ⟨hφ.1, hφ.absolutelyContinuous, hφ.sigmaFinite_map, hφ.memLp_rnDensity_top⟩,
    fun ⟨hm, hac, hsf, hmem⟩ ↦ ⟨hm, ?_⟩⟩
  let u := hmem.toLp (rnDensity μ φ)
  refine ⟨ENNReal.ofReal ‖u‖, ENNReal.ofReal_ne_top, Measure.le_iff.mpr fun s _ ↦ ?_⟩
  have hubound : ∀ᵐ x ∂μ, (μ.map φ).rnDeriv μ x ≤ ENNReal.ofReal ‖u‖ := by
    filter_upwards [Measure.rnDeriv_lt_top (μ.map φ) μ, hmem.coeFn_toLp,
      Lp.ae_norm_le_norm_top u] with x htop hcoe hle
    rw [← ENNReal.ofReal_toReal htop.ne, ← rnDensity_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    calc rnDensity μ φ x ≤ ‖rnDensity μ φ x‖ := Real.le_norm_self _
      _ = ‖u x‖ := by rw [hcoe]
      _ ≤ ‖u‖ := hle
  rw [← Measure.withDensity_rnDeriv_eq (μ.map φ) μ hac, withDensity_apply']
  calc ∫⁻ x in s, (μ.map φ).rnDeriv μ x ∂μ
      ≤ ∫⁻ _ in s, ENNReal.ofReal ‖u‖ ∂μ :=
        setLIntegral_mono_ae aemeasurable_const (hubound.mono fun _ hx _ ↦ hx)
    _ = (ENNReal.ofReal ‖u‖ • μ) s := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          smul_apply, smul_eq_mul]

/-- Characterization of `HasBoundedCompositionOp μ φ` via `L²(μ)`-norm boundedness of `g ↦ g ∘ φ`
across all square-integrable functions `g : X → ℂ`. -/
theorem hasBoundedCompositionOp_iff_exists_eLpNorm_comp_le [SigmaFinite μ] {φ : X → X} :
    HasBoundedCompositionOp μ φ ↔
      Measurable φ ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ g : X → ℂ, MemLp g 2 μ → eLpNorm (g ∘ φ) 2 μ ≤ ENNReal.ofReal M * eLpNorm g 2 μ := by
  refine ⟨fun hφ ↦ ⟨hφ.1, ?_⟩, fun ⟨hm, M, hM, hbound⟩ ↦ ⟨hm, ?_⟩⟩
  · rcases hφ.2 with ⟨c, hc, hle⟩
    refine ⟨(c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal, ENNReal.toReal_nonneg, fun g _ ↦ ?_⟩
    rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc)]
    exact eLpNorm_comp_le_of_map_le_smul hφ.1.aemeasurable hle 2
  · refine ⟨ENNReal.ofReal (M ^ 2), ENNReal.ofReal_ne_top, ?_⟩
    have hmeas_le : ∀ s : Set X, MeasurableSet s → μ.map φ s ≤ ENNReal.ofReal (M ^ 2) * μ s := by
      intro s hs
      have hacc : ∀ k : ℕ, μ.map φ (s ∩ spanningSets μ k) ≤
          ENNReal.ofReal (M ^ 2) * μ (s ∩ spanningSets μ k) := fun k ↦ by
        let t := s ∩ spanningSets μ k
        have ht : MeasurableSet t := hs.inter (measurableSet_spanningSets μ k)
        have hμt : μ t < ∞ :=
          (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ k)
        let g : X → ℂ := t.indicator (fun _ ↦ (1 : ℂ))
        have hg : MemLp g 2 μ :=
          memLp_indicator_const 2 ht.nullMeasurableSet (1 : ℂ) (Or.inr hμt.ne)
        have hcomp : g ∘ φ = (φ ⁻¹' t).indicator (fun _ ↦ (1 : ℂ)) := by
          ext x
          exact (Set.indicator_comp_right φ (s := t) (g := fun _ ↦ (1 : ℂ))).symm
        have hle2 := hbound g hg
        rw [hcomp, eLpNorm_indicator_const (hm ht).nullMeasurableSet
            two_ne_zero ENNReal.ofNat_ne_top,
          eLpNorm_indicator_const ht.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top] at hle2
        simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat, one_div] at hle2
        have hsq := ENNReal.rpow_le_rpow hle2 (by positivity : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
          ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow hM,
          ← Measure.map_apply hm ht] at hsq
        exact hsq
      have hmono_s : Monotone (fun k ↦ s ∩ spanningSets μ k) :=
        fun _ _ hij ↦ Set.inter_subset_inter_right s (spanningSets_mono hij)
      have hiUnion : (⋃ k, s ∩ spanningSets μ k) = s := by
        rw [← Set.inter_iUnion, iUnion_spanningSets μ, Set.inter_univ]
      have hlhs : Filter.Tendsto (fun k ↦ μ.map φ (s ∩ spanningSets μ k))
          Filter.atTop (nhds (μ.map φ s)) := by
        nth_rw 2 [← hiUnion]
        exact tendsto_measure_iUnion_atTop hmono_s
      have hrhs : Filter.Tendsto
          (fun k ↦ ENNReal.ofReal (M ^ 2) * μ (s ∩ spanningSets μ k))
          Filter.atTop (nhds (ENNReal.ofReal (M ^ 2) * μ s)) := by
        nth_rw 2 [← hiUnion]
        exact ENNReal.Tendsto.const_mul (tendsto_measure_iUnion_atTop hmono_s)
          (Or.inr ENNReal.ofReal_ne_top)
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hacc)
    exact Measure.le_iff.mpr fun s hs ↦ by simpa [smul_apply, smul_eq_mul] using hmeas_le s hs

/-! #### Composition Operators and Conditional Expectation on `L²(μ)` -/

/-- The **bounded composition operator** `C_φ : L²(μ) →L[ℂ] L²(μ)` associated with a measurable
map `φ : X → X` satisfying `HasBoundedCompositionOp μ φ` (`e.a.tex`, line 169). -/
def compOp (μ : Measure X) (φ : X → X) (hφ : HasBoundedCompositionOp μ φ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  MeasureTheory.Lp.compOfMapLeSmul ℂ hφ.1 hφ.2.choose_spec.1 hφ.2.choose_spec.2

theorem compOp_def (μ : Measure X) (φ : X → X) (hφ : HasBoundedCompositionOp μ φ) :
    compOp μ φ hφ =
      MeasureTheory.Lp.compOfMapLeSmul ℂ hφ.1 hφ.2.choose_spec.1 hφ.2.choose_spec.2 := rfl

/-- `compOp μ φ hφ f` acts pointwise almost everywhere as `f ∘ φ`. -/
theorem coeFn_compOp (μ : Measure X) (φ : X → X) (hφ : HasBoundedCompositionOp μ φ)
    (f : Lp ℂ 2 μ) :
    compOp μ φ hφ f =ᵐ[μ] f ∘ φ :=
  MeasureTheory.Lp.coeFn_compOfMapLeSmul hφ.1 hφ.2.choose_spec.1 hφ.2.choose_spec.2 f

@[simp]
theorem compOp_id (μ : Measure X) (hid : HasBoundedCompositionOp μ id := .id μ) :
    compOp μ id hid = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  rw [compOp_def, MeasureTheory.Lp.compOfMapLeSmul_id]

/-- Contravariance of composition operators: `C_{ψ ∘ φ} = C_φ ∘L C_ψ`. -/
theorem compOp_comp (μ : Measure X) {φ ψ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hψ : HasBoundedCompositionOp μ ψ)
    (hψφ : HasBoundedCompositionOp μ (ψ ∘ φ) := hφ.comp hψ) :
    compOp μ (ψ ∘ φ) hψφ = compOp μ φ hφ ∘L compOp μ ψ hψ :=
  MeasureTheory.Lp.compOfMapLeSmul_comp hφ.1 hφ.2.choose_spec.1 hφ.2.choose_spec.2
    hψ.1 hψ.2.choose_spec.1 hψ.2.choose_spec.2 hψφ.2.choose_spec.1 hψφ.2.choose_spec.2

/-- Intertwining of composition and multiplication: `C_φ ∘L M_u = M_{u ∘ φ} ∘L C_φ`. -/
theorem compOp_comp_mulOp (μ : Measure X) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    {u : X → ℂ} (hu : MemLp u ∞ μ)
    (huφ : MemLp (u ∘ φ) ∞ μ := hu.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving) :
    compOp μ φ hφ ∘L mulOp μ u hu = mulOp μ (u ∘ φ) huφ ∘L compOp μ φ hφ := by
  ext f
  have hcomp_mul : ((mulOp μ u hu f) : X → ℂ) ∘ φ =ᵐ[μ] (u ∘ φ) * (f ∘ φ) :=
    hφ.quasiMeasurePreserving.ae_eq_comp (coeFn_mulOp μ u hu f)
  filter_upwards [coeFn_compOp μ φ hφ (mulOp μ u hu f), hcomp_mul,
    coeFn_mulOp μ (u ∘ φ) huφ (compOp μ φ hφ f), coeFn_compOp μ φ hφ f]
    with x hc1 hcm hm2 hc2
  simp only [comp_apply, hc1, hcm, Pi.mul_apply, hm2, hc2]

theorem compOp_comp_realMulOp (μ : Measure X) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    {u : X → ℝ} (hu : MemLp u ∞ μ)
    (huφ : MemLp (u ∘ φ) ∞ μ := hu.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving) :
    compOp μ φ hφ ∘L realMulOp μ u hu = realMulOp μ (u ∘ φ) huφ ∘L compOp μ φ hφ :=
  compOp_comp_mulOp μ hφ (Complex.ofRealCLM.comp_memLp' hu) (Complex.ofRealCLM.comp_memLp' huφ)

/-- The **orthogonal-projection conditional expectation operator** `E^φ : L²(μ) →L[ℂ] L²(μ)` onto
`lpMeas ℂ ℂ (mX.comap φ) 2 μ` (`e.a.tex`, line 165). -/
def condExpL2Op (μ : Measure X) (φ : X → X) (hφ : Measurable φ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.comap_le⟩
  (lpMeas ℂ ℂ (mX.comap φ) 2 μ).starProjection

theorem condExpL2Op_def (μ : Measure X) (φ : X → X) (hφ : Measurable φ) :
    condExpL2Op μ φ hφ =
      (let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.comap_le⟩
       (lpMeas ℂ ℂ (mX.comap φ) 2 μ).starProjection) := rfl

theorem condExpL2Op_eq_coe_condExpL2 (μ : Measure X) (φ : X → X) (hφ : Measurable φ)
    (f : Lp ℂ 2 μ) :
    condExpL2Op μ φ hφ f = (condExpL2 ℂ ℂ hφ.comap_le f : Lp ℂ 2 μ) := rfl

theorem isSelfAdjoint_condExpL2Op (μ : Measure X) (φ : X → X) (hφ : Measurable φ) :
    IsSelfAdjoint (condExpL2Op μ φ hφ) := by
  let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.comap_le⟩
  exact isSelfAdjoint_starProjection (lpMeas ℂ ℂ (mX.comap φ) 2 μ)

@[simp]
theorem adjoint_condExpL2Op (μ : Measure X) (φ : X → X) (hφ : Measurable φ) :
    (condExpL2Op μ φ hφ).adjoint = condExpL2Op μ φ hφ :=
  (isSelfAdjoint_condExpL2Op μ φ hφ).adjoint_eq

@[simp]
theorem condExpL2Op_comp_self (μ : Measure X) (φ : X → X) (hφ : Measurable φ) :
    condExpL2Op μ φ hφ ∘L condExpL2Op μ φ hφ = condExpL2Op μ φ hφ := by
  let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.comap_le⟩
  exact Submodule.isIdempotentElem_starProjection (lpMeas ℂ ℂ (mX.comap φ) 2 μ)

/-- Every image `C_φ f` is `φ⁻¹(Σ)`-measurable, so `E^φ ∘L C_φ = C_φ`. -/
@[simp]
theorem condExpL2Op_comp_compOp (μ : Measure X) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    condExpL2Op μ φ hφ.1 ∘L compOp μ φ hφ = compOp μ φ hφ := by
  let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.1.comap_le⟩
  ext1 f
  rw [comp_apply, condExpL2Op_def]
  refine (Submodule.starProjection_eq_self_iff (K := lpMeas ℂ ℂ (mX.comap φ) 2 μ)).mpr ?_
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  have hsm : StronglyMeasurable[mX.comap φ] (f ∘ φ) :=
    (Lp.stronglyMeasurable f).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  exact hsm.aestronglyMeasurable.congr (coeFn_compOp μ φ hφ f).symm

/-- Passing to adjoints gives `C_φ^* ∘L E^φ = C_φ^*`. -/
@[simp]
theorem adjoint_compOp_comp_condExpL2Op (μ : Measure X) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) :
    (compOp μ φ hφ).adjoint ∘L condExpL2Op μ φ hφ.1 = (compOp μ φ hφ).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (condExpL2Op_comp_compOp μ hφ)
  rwa [adjoint_comp, adjoint_condExpL2Op] at h

/-! #### Doob–Dynkin Fiberwise Quotient `E^φ(f) ∘ φ⁻¹` for `L²` and `L^∞` Functions -/

/-- **Doob–Dynkin quotient of `E^φ f` along `φ`** (`E(f) ∘ φ⁻¹` in `e.a.tex`, line 176): for any
measurable `φ : X → X` and `f : Lp ℂ 2 μ`, since `condExpL2 ℂ ℂ hφ.comap_le f` has an
`(mX.comap φ)`-strongly-measurable representative, Doob–Dynkin (`exists_eq_measurable_comp`) yields
a measurable function `g : X → ℂ` with `g ∘ φ =ᵐ[μ] condExpL2Op μ φ hφ f`. -/
def condExpQuotL2 (μ : Measure X) (φ : X → X) (hφ : Measurable φ) (f : Lp ℂ 2 μ) : X → ℂ :=
  ((aestronglyMeasurable_condExpL2 (𝕜 := ℂ) hφ.comap_le f)
    |>.stronglyMeasurable_mk.exists_eq_measurable_comp).choose

theorem stronglyMeasurable_condExpQuotL2 (μ : Measure X) (φ : X → X) (hφ : Measurable φ)
    (f : Lp ℂ 2 μ) :
    StronglyMeasurable (condExpQuotL2 μ φ hφ f) :=
  ((aestronglyMeasurable_condExpL2 (𝕜 := ℂ) hφ.comap_le f)
    |>.stronglyMeasurable_mk.exists_eq_measurable_comp).choose_spec.1

@[fun_prop]
theorem measurable_condExpQuotL2 (μ : Measure X) (φ : X → X) (hφ : Measurable φ)
    (f : Lp ℂ 2 μ) :
    Measurable (condExpQuotL2 μ φ hφ f) :=
  (stronglyMeasurable_condExpQuotL2 μ φ hφ f).measurable

/-- Composing `condExpQuotL2 μ φ hφ f` with `φ` recovers `E^φ f` almost everywhere:
`(E(f) ∘ φ⁻¹) ∘ φ = E(f)`. -/
theorem condExpQuotL2_comp_ae_eq (μ : Measure X) (φ : X → X) (hφ : Measurable φ)
    (f : Lp ℂ 2 μ) :
    condExpQuotL2 μ φ hφ f ∘ φ =ᵐ[μ] condExpL2Op μ φ hφ f := by
  have heq := ((aestronglyMeasurable_condExpL2 (𝕜 := ℂ) hφ.comap_le f)
    |>.stronglyMeasurable_mk.exists_eq_measurable_comp).choose_spec.2
  exact heq.symm ▸ (aestronglyMeasurable_condExpL2 (𝕜 := ℂ) hφ.comap_le f).ae_eq_mk.symm

/-- Change-of-variables characterization of `condExpQuotL2`: on every measurable set `s` of finite
pushforward measure `(μ.map φ) s < ∞`, `∫_{φ⁻¹(s)} f dμ = ∫_s (E(f) ∘ φ⁻¹) d(μ.map φ)`. -/
theorem setIntegral_condExpQuotL2_map {φ : X → X} (hφ : Measurable φ) (f : Lp ℂ 2 μ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ.map φ s ≠ ∞) :
    ∫ x in s, condExpQuotL2 μ φ hφ f x ∂(μ.map φ) = ∫ x in φ ⁻¹' s, f x ∂μ := by
  have hpre_ne : μ (φ ⁻¹' s) ≠ ∞ := by rwa [Measure.map_apply hφ hs] at hμs
  have hpre_meas : MeasurableSet[mX.comap φ] (φ ⁻¹' s) := ⟨s, hs, rfl⟩
  rw [setIntegral_map hs (stronglyMeasurable_condExpQuotL2 μ φ hφ f).aestronglyMeasurable
    hφ.aemeasurable]
  calc ∫ x in φ ⁻¹' s, condExpQuotL2 μ φ hφ f (φ x) ∂μ
      = ∫ x in φ ⁻¹' s, (condExpL2 ℂ ℂ hφ.comap_le f : Lp ℂ 2 μ) x ∂μ :=
        setIntegral_congr_ae (hφ hs) ((condExpQuotL2_comp_ae_eq μ φ hφ f).mono fun _ hx _ ↦ hx)
    _ = ∫ x in φ ⁻¹' s, f x ∂μ := integral_condExpL2_eq hφ.comap_le f hpre_meas hpre_ne

/-- **Radon–Nikodym formula for `h_φ · (E(f) ∘ φ⁻¹)`**: under `HasBoundedCompositionOp μ φ` on a
`σ`-finite space, `x ↦ (rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hφ.1 f x` belongs to `L²(μ)`! -/
theorem memLp_rnDensity_mul_condExpQuotL2 [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ (rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hφ.1 f x) 2 μ := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  rcases hφ with ⟨hm, c, hc, hle⟩
  have hsm : AEStronglyMeasurable
      (fun x ↦ (rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hm f x) μ :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      (measurable_rnDensity μ φ).aestronglyMeasurable).mul
      (stronglyMeasurable_condExpQuotL2 μ φ hm f).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hrn_le : (μ.map φ).rnDeriv μ ≤ᵐ[μ] fun _ ↦ c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ ↦ ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (hle s)
  have hpoint : ∀ᵐ x ∂μ,
      ‖(rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hm f x‖ₑ ^ (2 : ℝ) ≤
        c * ((μ.map φ).rnDeriv μ x * ‖condExpQuotL2 μ φ hm f x‖ₑ ^ 2) := by
    filter_upwards [hrn_le, Measure.rnDeriv_lt_top (μ.map φ) μ] with x hx htop
    have hrn_eq : ‖(rnDensity μ φ x : ℂ)‖ₑ = (μ.map φ).rnDeriv μ x := by
      rw [← eNorm_norm, Complex.norm_real, eNorm_norm, rnDensity_apply,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop.ne]
    rw [ENNReal.rpow_two, eNorm_mul, mul_pow, hrn_eq, sq ((μ.map φ).rnDeriv μ x), mul_assoc]
    gcongr
  have hac : μ.map φ ≪ μ := Measure.absolutelyContinuous_of_le_smul hle
  have hlin_map : ∫⁻ x, (μ.map φ).rnDeriv μ x * ‖condExpQuotL2 μ φ hm f x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, ‖condExpL2Op μ φ hm f x‖ₑ ^ 2 ∂μ := by
    have hg_meas : Measurable (fun x ↦ ‖condExpQuotL2 μ φ hm f x‖ₑ ^ 2) :=
      (measurable_condExpQuotL2 μ φ hm f).eNorm.pow_const 2
    rw [lintegral_rnDeriv_mul hac hg_meas.aemeasurable, lintegral_map hg_meas hm]
    refine lintegral_congr_ae ?_
    filter_upwards [condExpQuotL2_comp_ae_eq μ φ hm f] with x hx
    dsimp only [Function.comp_apply] at hx ⊢
    rw [hx]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  calc ∫⁻ x, ‖(rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hm f x‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, c * ((μ.map φ).rnDeriv μ x * ‖condExpQuotL2 μ φ hm f x‖ₑ ^ 2) ∂μ :=
        lintegral_mono_ae hpoint
    _ = c * ∫⁻ x, (μ.map φ).rnDeriv μ x * ‖condExpQuotL2 μ φ hm f x‖ₑ ^ 2 ∂μ :=
        lintegral_const_mul c ((Measure.measurable_rnDeriv _ _).mul
          ((measurable_condExpQuotL2 μ φ hm f).eNorm.pow_const 2))
    _ = c * ∫⁻ x, ‖condExpL2Op μ φ hm f x‖ₑ ^ 2 ∂μ := by rw [hlin_map]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top hc.lt_top ?_
        have hmem := (Lp.memLp (condExpL2Op μ φ hm f)).eLpNorm_lt_top
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top] at hmem
        · rw [ENNReal.toReal_ofNat] at hmem
          simpa only [ENNReal.rpow_two] using hmem
        · exact Lp.aestronglyMeasurable _

/-- **Adjoint formula for `C_φ`** (`e.a.tex`, line 176):
`C_φ^* f = h_φ · (E(f) ∘ φ⁻¹)` almost everywhere on `L²(μ)`. -/
theorem coeFn_adjoint_compOp [SigmaFinite μ] {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (f : Lp ℂ 2 μ) :
    (compOp μ φ hφ).adjoint f =ᵐ[μ]
      fun x ↦ (rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hφ.1 f x := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  have hmem := memLp_rnDensity_mul_condExpQuotL2 hφ f
  suffices h : (compOp μ φ hφ).adjoint f = hmem.toLp _ by
    rw [h]
    exact hmem.coeFn_toLp
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪f x, compOp μ φ hφ g x⟫_ℂ ∂μ =
      ∫ x, ⟪condExpL2Op μ φ hφ.1 f x, g (φ x)⟫_ℂ ∂μ := by
    have hinner_eq : ⟪f, compOp μ φ hφ g⟫_ℂ = ⟪condExpL2Op μ φ hφ.1 f, compOp μ φ hφ g⟫_ℂ := by
      rw [(isSelfAdjoint_condExpL2Op μ φ hφ.1).isSymmetric.apply_clm,
        ← ContinuousLinearMap.comp_apply, condExpL2Op_comp_compOp]
    rw [← L2.inner_def, hinner_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_compOp μ φ hφ g] with x hx
    rw [hx, Function.comp_apply]
  rw [h1]
  have h2 : ∫ x, ⟪condExpL2Op μ φ hφ.1 f x, g (φ x)⟫_ℂ ∂μ =
      ∫ x, ⟪condExpQuotL2 μ φ hφ.1 f (φ x), g (φ x)⟫_ℂ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [condExpQuotL2_comp_ae_eq μ φ hφ.1 f] with x hx
    rw [← hx, Function.comp_apply]
  rw [h2]
  have hmap_int : ∫ x, ⟪condExpQuotL2 μ φ hφ.1 f (φ x), g (φ x)⟫_ℂ ∂μ =
      ∫ y, ⟪condExpQuotL2 μ φ hφ.1 f y, g y⟫_ℂ ∂(μ.map φ) := by
    symm
    refine integral_map hφ.1.aemeasurable ?_
    have hsm1 : AEStronglyMeasurable (condExpQuotL2 μ φ hφ.1 f) (μ.map φ) :=
      (stronglyMeasurable_condExpQuotL2 μ φ hφ.1 f).aestronglyMeasurable
    have hsm2 : AEStronglyMeasurable g (μ.map φ) :=
      (Lp.aestronglyMeasurable g).mono_ac hφ.absolutelyContinuous
    exact hsm1.inner hsm2
  rw [hmap_int, ← integral_rnDeriv_smul hφ.absolutelyContinuous]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    Complex.real_smul, rnDensity_apply]
  ring

/-- **Gram operator of `C_φ`** (`e.a.tex`, line 180): `C_φ^* ∘L C_φ = M_{h_φ}`. -/
theorem adjoint_compOp_comp_compOp [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) :
    (compOp μ φ hφ).adjoint ∘L compOp μ φ hφ =
      realMulOp μ (rnDensity μ φ) hφ.memLp_rnDensity_top := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun f ↦ ?_)
  change ⟪((compOp μ φ hφ).adjoint ∘L compOp μ φ hφ) f, f⟫_ℂ =
    ⟪realMulOp μ (rnDensity μ φ) hφ.memLp_rnDensity_top f, f⟫_ℂ
  rw [comp_apply, adjoint_inner_left, L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪compOp μ φ hφ f x, compOp μ φ hφ f x⟫_ℂ ∂μ =
      ∫ x, ⟪f (φ x), f (φ x)⟫_ℂ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_compOp μ φ hφ f] with x hx
    rw [hx, Function.comp_apply]
  rw [h1]
  have h2 : ∫ x, ⟪f (φ x), f (φ x)⟫_ℂ ∂μ = ∫ y, ⟪f y, f y⟫_ℂ ∂(μ.map φ) := by
    symm
    exact integral_map hφ.1.aemeasurable
      (((Lp.aestronglyMeasurable f).mono_ac hφ.absolutelyContinuous).inner
        ((Lp.aestronglyMeasurable f).mono_ac hφ.absolutelyContinuous))
  rw [h2, ← integral_rnDeriv_smul hφ.absolutelyContinuous]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realMulOp μ (rnDensity μ φ) hφ.memLp_rnDensity_top f] with y hy
  rw [hy, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    Complex.real_smul, ← rnDensity_apply]
  ring

/-- Pointwise formula `(C_φ^* C_φ f)(x) = h_φ(x) · f(x)` (`e.a.tex`, line 180). -/
theorem coeFn_adjoint_compOp_comp_compOp [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    ((compOp μ φ hφ).adjoint ∘L compOp μ φ hφ) f =ᵐ[μ]
      fun x ↦ (rnDensity μ φ x : ℂ) * f x := by
  rw [adjoint_compOp_comp_compOp]
  exact coeFn_realMulOp μ (rnDensity μ φ) hφ.memLp_rnDensity_top f

/-- **Co-Gram operator of `C_φ`** (`e.a.tex`, line 184):
`C_φ ∘L C_φ^* = M_{h_φ ∘ φ} ∘L E^φ`. -/
theorem compOp_comp_adjoint_compOp [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ)
    (hmem : MemLp (rnDensity μ φ ∘ φ) ∞ μ :=
      hφ.memLp_rnDensity_top.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving) :
    compOp μ φ hφ ∘L (compOp μ φ hφ).adjoint =
      realMulOp μ (rnDensity μ φ ∘ φ) hmem ∘L condExpL2Op μ φ hφ.1 := by
  ext f
  have hadj := hφ.quasiMeasurePreserving.ae_eq_comp (coeFn_adjoint_compOp hφ f)
  filter_upwards [coeFn_compOp μ φ hφ ((compOp μ φ hφ).adjoint f), hadj,
    condExpQuotL2_comp_ae_eq μ φ hφ.1 f,
    coeFn_realMulOp μ (rnDensity μ φ ∘ φ) hmem (condExpL2Op μ φ hφ.1 f)]
    with x hc1 hadjx hquot hm2
  rw [comp_apply, hc1, hadjx]
  change (rnDensity μ φ (φ x) : ℂ) * (condExpQuotL2 μ φ hφ.1 f ∘ φ) x = _
  rw [hquot, comp_apply, hm2, Function.comp_apply]

/-- Pointwise formula `(C_φ C_φ^* f)(x) = h_φ(φ(x)) · (E^φ f)(x)` (`e.a.tex`, line 184). -/
theorem coeFn_compOp_comp_adjoint_compOp [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    (compOp μ φ hφ ∘L (compOp μ φ hφ).adjoint) f =ᵐ[μ]
      fun x ↦ (rnDensity μ φ (φ x) : ℂ) * condExpL2Op μ φ hφ.1 f x := by
  rw [compOp_comp_adjoint_compOp hφ]
  exact coeFn_realMulOp μ (rnDensity μ φ ∘ φ) _ (condExpL2Op μ φ hφ.1 f)

/-- For nonnegative `h ∈ L^∞(μ)`, `x ↦ √(h x)` also belongs to `L^∞(μ)`. -/
theorem memLp_sqrt_top_of_memLp_top {h : X → ℝ} (hh : MemLp h ∞ μ) :
    MemLp (fun x ↦ Real.sqrt (h x)) ∞ μ := by
  let u := hh.toLp h
  refine memLp_top_of_bound
    (Real.continuous_sqrt.comp_aestronglyMeasurable hh.aestronglyMeasurable)
    (Real.sqrt ‖u‖) ?_
  filter_upwards [hh.coeFn_toLp, Lp.ae_norm_le_norm_top u] with x hcoe hle
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc h x ≤ ‖h x‖ := Real.le_norm_self _
    _ = ‖u x‖ := by rw [hcoe]
    _ ≤ ‖u‖ := hle

/-- **Operator modulus of `C_φ`** (`e.a.tex`, line 188): `|C_φ| = M_{√h_φ}`. -/
theorem modulus_compOp [SigmaFinite μ] {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hsqrt : MemLp (fun x ↦ Real.sqrt (rnDensity μ φ x)) ∞ μ :=
      memLp_sqrt_top_of_memLp_top hφ.memLp_rnDensity_top) :
    (compOp μ φ hφ).modulus = realMulOp μ (fun x ↦ Real.sqrt (rnDensity μ φ x)) hsqrt := by
  symm
  refine eq_modulus_iff.mpr ⟨?_, ?_⟩
  · exact nonneg_iff_isPositive.mp
      (nonneg_realMulOp_of_ae_nonneg hsqrt (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _))
  · rw [realMulOp_comp_realMulOp, adjoint_compOp_comp_compOp]
    refine realMulOp_congr_ae _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Real.mul_self_sqrt (rnDensity_nonneg μ φ x)

/-- Pointwise formula `(|C_φ| f)(x) = √(h_φ(x)) · f(x)` (`e.a.tex`, line 188). -/
theorem coeFn_modulus_compOp [SigmaFinite μ] {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (f : Lp ℂ 2 μ) :
    (compOp μ φ hφ).modulus f =ᵐ[μ] fun x ↦ (Real.sqrt (rnDensity μ φ x) : ℂ) * f x := by
  rw [modulus_compOp hφ]
  exact coeFn_realMulOp μ _ _ f

/-! #### Weighted Composition Operators `W_{u, φ} = M_u ∘L C_φ` on `L²(μ)` -/

/-- The **bounded weighted composition operator** `W_{u, φ} := M_u ∘L C_φ` (`e.a.tex`, line 195)
for `u ∈ L^∞(μ)` and `HasBoundedCompositionOp μ φ`. -/
def weightedCompOp (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ)
    (φ : X → X) (hφ : HasBoundedCompositionOp μ φ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulOp μ u hu ∘L compOp μ φ hφ

theorem weightedCompOp_def (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ)
    (φ : X → X) (hφ : HasBoundedCompositionOp μ φ) :
    weightedCompOp μ u hu φ hφ = mulOp μ u hu ∘L compOp μ φ hφ := rfl

/-- Pointwise formula `(W_{u, φ} f)(x) = u(x) · f(φ(x))` (`e.a.tex`, line 195). -/
theorem coeFn_weightedCompOp (μ : Measure X) (u : X → ℂ) (hu : MemLp u ∞ μ)
    (φ : X → X) (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    weightedCompOp μ u hu φ hφ f =ᵐ[μ] fun x ↦ u x * f (φ x) := by
  filter_upwards [coeFn_mulOp μ u hu (compOp μ φ hφ f), coeFn_compOp μ φ hφ f] with x hm hc
  rw [weightedCompOp_def, comp_apply, hm, hc, Function.comp_apply]

/-- **Adjoint of `W_{u, φ}`** (`e.a.tex`, line 202):
`(W_{u, φ}^* f)(x) = h_φ(x) · (E^φ(\overline{u} · f) ∘ φ⁻¹)(x)`. -/
theorem coeFn_adjoint_weightedCompOp [SigmaFinite μ] (u : X → ℂ) (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    (weightedCompOp μ u hu φ hφ).adjoint f =ᵐ[μ]
      fun x ↦ (rnDensity μ φ x : ℂ) * condExpQuotL2 μ φ hφ.1 (mulOp μ (star u) hu.star f) x := by
  rw [weightedCompOp_def, adjoint_comp, adjoint_mulOp]
  exact coeFn_adjoint_compOp hφ (mulOp μ (star u) hu.star f)

/-- **Weighted Radon–Nikodym Jacobian** `J(u, φ) := h_φ · (E^φ(u) ∘ φ⁻¹)` for a nonnegative
measurable weight `u : X → ℝ`, defined via the pushforward density of `μ.withDensity u`. -/
def weightedJacobian (μ : Measure X) (φ : X → X) (u : X → ℝ) : X → ℝ :=
  fun x ↦ rnDensity μ φ x *
    (((μ.withDensity (fun y ↦ ENNReal.ofReal (u y))).map φ).rnDeriv (μ.map φ) x).toReal

theorem weightedJacobian_def (μ : Measure X) (φ : X → X) (u : X → ℝ) :
    weightedJacobian μ φ u = fun x ↦ rnDensity μ φ x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (u y))).map φ).rnDeriv (μ.map φ) x).toReal := rfl

@[fun_prop]
theorem measurable_weightedJacobian (μ : Measure X) (φ : X → X) (u : X → ℝ) :
    Measurable (weightedJacobian μ φ u) :=
  (measurable_rnDensity μ φ).mul ((Measure.measurable_rnDeriv _ _).ennreal_toReal)

theorem weightedJacobian_nonneg (μ : Measure X) (φ : X → X) (u : X → ℝ) (x : X) :
    0 ≤ weightedJacobian μ φ u x :=
  mul_nonneg (rnDensity_nonneg μ φ x) ENNReal.toReal_nonneg

end L2Operators

end Papers.arxiv_2508_05042
