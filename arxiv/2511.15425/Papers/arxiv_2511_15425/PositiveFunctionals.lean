module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2511_15425.ConvexHulls

import Mathlib.Analysis.Convex.Cone.InnerDual

/-!
# Discretization of Real-Weighted and Positive Linear Functionals

Formalization of general `𝕜`-weighted, real-weighted, and nonnegative-weighted discretization
criteria for linear functionals on finite-dimensional scalar function spaces, finite-domain
positivity, strict positivity, zero-functional boundary behavior, and two non-discretizable
positive counterexamples in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.exists_discretization_kWeights`, `IsRealDiscretizable`,
  `IsRealPreserving`, `isRealPreserving_iff_im_preserved`, `realPartFunctional`,
  `realPartFunctional_re`, `realPartFunctional_im`, `realPartFunctional_unique`,
  `isRealPreserving_iff_exists_real_functional`, `exists_real_discretization_effDim`,
  `isRealDiscretizable_iff_isRealPreserving`: `𝕜`-weighted and real-weighted discretization via
  real-preserving functionals and the real-part functional on `reSubspace V`.
* `Papers.arxiv_2511_15425.IsPositivelyDiscretizable`, `IsPositiveFunctional`,
  `isPositivelyDiscretizable_of_finrank_le_one`, `invOneSubspace`,
  `instFiniteDimensionalInvOneSubspace`, `finrank_invOneSubspace`, `invOneFunctional`,
  `invOneFunctional_isPositive`, `invOneFunctional_not_isPositivelyDiscretizable`: positive
  discretizability in dimension at most `1` and the unbounded positive counterexample on `(0, ∞)`.
* `Papers.arxiv_2511_15425.IsSetPositiveFun`, `IsSetPositiveFunctional`,
  `IsStrictlySetPositiveFunctional`, `exists_pos_discretization_in_set_le_finrank_real`,
  `exists_pos_discretization_le_finrank_real`, `isPositivelyDiscretizable_iff_exists_set_real`,
  `isPositivelyDiscretizable_iff_exists_strictlySetPositive_real`,
  `zero_isPositivelyDiscretizable`, `not_exists_set_strict_of_zero_of_one_mem`,
  `not_exists_set_strict_of_zero_top`: real positive discretizability via `S`-positivity and
  zero-functional boundary remarks.
* `Papers.arxiv_2511_15425.isPositivelyDiscretizable_of_finite`,
  `isPositivelyDiscretizable_of_strictlyPositive`, `sqrtSignSubspace`,
  `instFiniteDimensionalSqrtSignSubspace`, `finrank_sqrtSignSubspace`,
  `continuous_mem_sqrtSignSubspace`, `sqrtSignFunctional`, `sqrtSignFunctional_isPositive`,
  `sqrtSignFunctional_not_isPositivelyDiscretizable`: finite-domain and strictly positive
  discretizability, and the continuous positive counterexample on `[-1, 1]`.

## Source correspondence

* `arXiv:2511.15425v1`, Section 3 (`rem:real-preserving`, `lem:aux_functional`,
  `eqref:ass_real-functional`, `eqref:ass_imaginary-functional`, `thm:real_functionals`):
  `exists_discretization_kWeights`, `IsRealDiscretizable`, `IsRealPreserving`,
  `isRealPreserving_iff_im_preserved`, `realPartFunctional`, `realPartFunctional_re`,
  `realPartFunctional_im`, `realPartFunctional_unique`,
  `isRealPreserving_iff_exists_real_functional`, `exists_real_discretization_effDim`,
  `isRealDiscretizable_iff_isRealPreserving`.
* `arXiv:2511.15425v1`, Section 3 (`eq:pos_discretization`, `ex:pos_discr`,
  `prop:funct_on_finite_domain`, `def:D-positive`, `def:strict_D-positive`,
  `thm:pos_functionals`, `ex:pos_discr_2`): `IsPositivelyDiscretizable`, `IsPositiveFunctional`,
  `isPositivelyDiscretizable_of_finrank_le_one`, `invOneSubspace`, `invOneFunctional`,
  `isPositivelyDiscretizable_of_finite`, `IsSetPositiveFun`, `IsSetPositiveFunctional`,
  `IsStrictlySetPositiveFunctional`, `isPositivelyDiscretizable_iff_exists_set_real`,
  `exists_pos_discretization_le_finrank_real`, `zero_isPositivelyDiscretizable`,
  `not_exists_set_strict_of_zero_top`, `isPositivelyDiscretizable_of_strictlyPositive`,
  `sqrtSignSubspace`, `sqrtSignFunctional`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators NNReal

/-! ### 1. General and Real-Weighted Discretization -/

section RealWeightedDiscretization

/-- Every `𝕜`-linear functional on a finite-dimensional `𝕜`-subspace `V` of `Ω → 𝕜` admits an
exact discretization using `Module.finrank 𝕜 V` nodes in `Ω` and weights in `𝕜`. -/
theorem exists_discretization_kWeights {Ω 𝕜 : Type*} [Field 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] (L : V →ₗ[𝕜] 𝕜) :
    ∃ (x : Fin (Module.finrank 𝕜 V) → Ω) (w : Fin (Module.finrank 𝕜 V) → 𝕜),
      ∀ f : V, L f = ∑ j, w j * (f : Ω → 𝕜) (x j) := by
  let n := Module.finrank 𝕜 V
  by_cases hn0 : n = 0
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hn0
    refine ⟨Fin.elim0 ∘ Fin.cast hn0, Fin.elim0 ∘ Fin.cast hn0, fun f ↦ ?_⟩
    have hf0 : f = 0 := Subtype.ext ((Submodule.mem_bot 𝕜).mp (hbot ▸ f.2))
    simp [hf0]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    let b : Module.Basis (Fin n) 𝕜 V := Module.finBasis 𝕜 V
    let g : Fin n → Ω → 𝕜 := fun i ω ↦ (b i : Ω → 𝕜) ω
    have hli_g : LinearIndependent 𝕜 g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsum : ∑ j : Fin n, c j • b j = 0 := by
        apply Subtype.ext; ext ω; simpa [g, Finset.sum_apply] using congr_fun hc ω
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hsum i
    have hN_eq : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g)) = n := by
      rw [finrank_span_eq_card hli_g, Fintype.card_fin]
    obtain ⟨x₀, hli_x₀, -⟩ := exists_nodes_column_basis g
    let e := (finCongr hN_eq).symm
    let x : Fin n → Ω := x₀ ∘ e
    let col : Fin n → (Fin n → 𝕜) := fun k j ↦ g j (x k)
    have hli_col : LinearIndependent 𝕜 col := hli_x₀.comp e e.injective
    let bcol : Module.Basis (Fin n) 𝕜 (Fin n → 𝕜) :=
      basisOfLinearIndependentOfCardEqFinrank hli_col (by simp)
    let φL : Fin n → 𝕜 := fun j ↦ L (b j)
    let w : Fin n → 𝕜 := bcol.repr φL
    have hφL_eq : φL = ∑ k : Fin n, w k • col k := by
      simpa [w, bcol, coe_basisOfLinearIndependentOfCardEqFinrank] using (bcol.sum_repr φL).symm
    refine ⟨x, w, fun f ↦ ?_⟩
    have hf_eq : f = ∑ j : Fin n, b.repr f j • b j := (b.sum_repr f).symm
    have hL_sum : L f = ∑ j : Fin n, b.repr f j * L (b j) := by
      conv_lhs => rw [hf_eq]
      rw [map_sum]; simp_rw [LinearMap.map_smul, smul_eq_mul]
    rw [hL_sum]
    calc
      ∑ j : Fin n, b.repr f j * L (b j)
        = ∑ j : Fin n, b.repr f j * (∑ k : Fin n, w k * g j (x k)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            simpa [φL, col, Finset.sum_apply, smul_eq_mul] using
              congrArg (b.repr f j * ·) (congr_fun hφL_eq j)
      _ = ∑ k : Fin n, w k * (∑ j : Fin n, b.repr f j * (b j : Ω → 𝕜) (x k)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; ring
      _ = ∑ k : Fin n, w k * (f : Ω → 𝕜) (x k) := Finset.sum_congr rfl fun k _ ↦ by
          have hfx := congr_fun (congrArg Subtype.val hf_eq) (x k)
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at hfx
          rw [← hfx]

/-- A `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜` is discretizable with real weights if there exist
finitely many nodes `x j : Ω` and real weights `w j : ℝ` reproducing `L` on `V`. -/
def IsRealDiscretizable {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : Prop :=
  ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
    ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j)

theorem isRealDiscretizable_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : IsRealDiscretizable L ↔ ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
      ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by rw [IsRealDiscretizable]

@[simp, grind =]
theorem isRealDiscretizable_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : IsRealDiscretizable L ↔ ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
      ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by rw [isRealDiscretizable_def]

/-- A `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜` is real-preserving if it maps every purely
real-valued function in `V` to a real scalar. -/
def IsRealPreserving {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : Prop :=
  ∀ f : V, (∀ ω, RCLike.im ((f : Ω → 𝕜) ω) = 0) → RCLike.im (L f) = 0

theorem isRealPreserving_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : IsRealPreserving L ↔
      ∀ f : V, (∀ ω, RCLike.im ((f : Ω → 𝕜) ω) = 0) → RCLike.im (L f) = 0 := by
  rw [IsRealPreserving]

@[simp, grind =]
theorem isRealPreserving_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : IsRealPreserving L ↔
      ∀ f : V, (∀ ω, RCLike.im ((f : Ω → 𝕜) ω) = 0) → RCLike.im (L f) = 0 := by
  rw [isRealPreserving_def]

/-- A `𝕜`-linear functional `L` is real-preserving iff it maps purely imaginary-valued functions
in `V` to purely imaginary values (valid for every `[RCLike 𝕜]`). -/
theorem isRealPreserving_iff_im_preserved {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} (L : V →ₗ[𝕜] 𝕜) :
    IsRealPreserving L ↔
      ∀ f : V, (∀ ω, RCLike.re ((f : Ω → 𝕜) ω) = 0) → RCLike.re (L f) = 0 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · refine ⟨fun _ f hf ↦ ?_, fun _ _ _ ↦ RCLike.im_eq_zero hI0 _⟩
    have hf0 : f = 0 := Subtype.ext (funext fun ω ↦
      RCLike.ext ((hf ω).trans (by simp)) ((RCLike.im_eq_zero hI0 _).trans (by simp)))
    simp [hf0]
  · constructor
    · intro hL f hf
      have him : ∀ ω, RCLike.im (((RCLike.I : 𝕜) • f : V).1 ω) = 0 := fun ω ↦ by
        change RCLike.im ((RCLike.I : 𝕜) * f.1 ω) = 0; simp [RCLike.mul_im, hI1, hf ω]
      simpa [map_smul, smul_eq_mul, RCLike.mul_im, hI1] using
        hL ((RCLike.I : 𝕜) • f) him
    · intro hL f hf
      have hre : ∀ ω, RCLike.re (((RCLike.I : 𝕜) • f : V).1 ω) = 0 := fun ω ↦ by
        change RCLike.re ((RCLike.I : 𝕜) * f.1 ω) = 0; simp [RCLike.mul_re, hI1, hf ω]
      have hneg : -RCLike.im (L f) = 0 := by
        simpa [map_smul, smul_eq_mul, RCLike.mul_re, hI1] using
          hL ((RCLike.I : 𝕜) • f) hre
      exact neg_eq_zero.mp hneg

private lemma reFun_eq_imp_re_apply_eq {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} {L : V →ₗ[𝕜] 𝕜} (hL : IsRealPreserving L)
    {f₁ f₂ : V} (heq : reFun (f₁ : Ω → 𝕜) = reFun (f₂ : Ω → 𝕜)) :
    RCLike.re (L f₁) = RCLike.re (L f₂) := by
  have hdiff : ∀ ω, RCLike.re (((f₁ - f₂ : V) : Ω → 𝕜) ω) = 0 := fun ω ↦ by
    have h := congr_fun heq ω; simp only [reFun_apply] at h; simp [h]
  have h0 := (isRealPreserving_iff_im_preserved L).mp hL (f₁ - f₂) hdiff
  rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0

private lemma coe_real_smul_sub {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (r : ℝ) (f : V) : r • f = (r : 𝕜) • f :=
  Subtype.ext (by ext ω; simp [RCLike.real_smul_eq_coe_mul])

/-- The unique `ℝ`-linear functional `L̃ : reSubspace V →ₗ[ℝ] ℝ` associated with a
real-preserving functional `L : V →ₗ[𝕜] 𝕜`, characterized by `L̃ (Re f) = Re (L f)`. -/
noncomputable def realPartFunctional {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} (L : V →ₗ[𝕜] 𝕜) (hL : IsRealPreserving L) :
    reSubspace V →ₗ[ℝ] ℝ where
  toFun g :=
    RCLike.re (L ⟨(mem_reSubspace_iff.mp g.2).choose, (mem_reSubspace_iff.mp g.2).choose_spec.1⟩)
  map_add' g₁ g₂ := by
    let f₁ := (mem_reSubspace_iff.mp g₁.2).choose
    have hf₁ := (mem_reSubspace_iff.mp g₁.2).choose_spec
    let f₂ := (mem_reSubspace_iff.mp g₂.2).choose
    have hf₂ := (mem_reSubspace_iff.mp g₂.2).choose_spec
    let f₁₂ := (mem_reSubspace_iff.mp (g₁ + g₂).2).choose
    have hf₁₂ := (mem_reSubspace_iff.mp (g₁ + g₂).2).choose_spec
    have heq : reFun (⟨f₁₂, hf₁₂.1⟩ : V).1 = reFun (⟨f₁, hf₁.1⟩ + ⟨f₂, hf₂.1⟩ : V).1 := by
      change reFun f₁₂ = reFun (f₁ + f₂)
      rw [hf₁₂.2, show (g₁ + g₂ : reSubspace V).1 = g₁.1 + g₂.1 from rfl, ← hf₁.2, ← hf₂.2,
        reFun_add]
    have hre := reFun_eq_imp_re_apply_eq hL heq
    change RCLike.re (L ⟨f₁₂, hf₁₂.1⟩) = RCLike.re (L ⟨f₁, hf₁.1⟩) + RCLike.re (L ⟨f₂, hf₂.1⟩)
    rw [hre, map_add, map_add]
  map_smul' r g := by
    let f := (mem_reSubspace_iff.mp g.2).choose
    have hf := (mem_reSubspace_iff.mp g.2).choose_spec
    let fr := (mem_reSubspace_iff.mp (r • g).2).choose
    have hfr := (mem_reSubspace_iff.mp (r • g).2).choose_spec
    have heq : reFun (⟨fr, hfr.1⟩ : V).1 = reFun (r • (⟨f, hf.1⟩ : V)).1 := by
      change reFun fr = reFun (r • f)
      rw [hfr.2, show (r • g : reSubspace V).1 = r • g.1 from rfl, ← hf.2, reFun_real_smul]
    have hre := reFun_eq_imp_re_apply_eq hL heq
    change RCLike.re (L ⟨fr, hfr.1⟩) = r • RCLike.re (L ⟨f, hf.1⟩)
    rw [hre, coe_real_smul_sub, L.map_smul, smul_eq_mul, RCLike.mul_re]; simp

@[simp, grind =]
theorem realPartFunctional_re {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (hL : IsRealPreserving L) (f : V) :
    realPartFunctional L hL ⟨reFun (f : Ω → 𝕜), reFun_mem_reSubspace f.2⟩ = RCLike.re (L f) := by
  let f₀ := (mem_reSubspace_iff.mp (reFun_mem_reSubspace f.2)).choose
  have hf₀ := (mem_reSubspace_iff.mp (reFun_mem_reSubspace f.2)).choose_spec
  change RCLike.re (L ⟨f₀, hf₀.1⟩) = RCLike.re (L f)
  exact reFun_eq_imp_re_apply_eq hL hf₀.2

@[simp, grind =]
theorem realPartFunctional_im {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (hL : IsRealPreserving L) (f : V) :
    realPartFunctional L hL ⟨imFun (f : Ω → 𝕜), imFun_mem_reSubspace f.2⟩ = RCLike.im (L f) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · have him0 : imFun (f : Ω → 𝕜) = 0 := by
      ext ω; rw [imFun_apply, Pi.zero_apply]; exact RCLike.im_eq_zero hI0 _
    have h0 : (⟨imFun (f : Ω → 𝕜), imFun_mem_reSubspace f.2⟩ : reSubspace V) = 0 :=
      Subtype.ext him0
    rw [h0, map_zero, RCLike.im_eq_zero hI0]
  · let g : V := -(RCLike.I : 𝕜) • f
    have hre_g : reFun (g : Ω → 𝕜) = imFun (f : Ω → 𝕜) := by
      ext ω; simp [g, RCLike.mul_re, hI1]
    have hg_sub : (⟨imFun (f : Ω → 𝕜), imFun_mem_reSubspace f.2⟩ : reSubspace V) =
        ⟨reFun (g : Ω → 𝕜), reFun_mem_reSubspace g.2⟩ := Subtype.ext hre_g.symm
    rw [hg_sub, realPartFunctional_re]
    simp [g, map_smul, smul_eq_mul, RCLike.mul_re, hI1]

/-- Uniqueness of the `ℝ`-linear functional `L̃ : reSubspace V →ₗ[ℝ] ℝ` satisfying
`RCLike.re (L f) = L̃ (Re f)`. -/
theorem realPartFunctional_unique {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (L₁ L₂ : reSubspace V →ₗ[ℝ] ℝ)
    (h₁ : ∀ f : V, RCLike.re (L f) = L₁ ⟨reFun (f : Ω → 𝕜), reFun_mem_reSubspace f.2⟩)
    (h₂ : ∀ f : V, RCLike.re (L f) = L₂ ⟨reFun (f : Ω → 𝕜), reFun_mem_reSubspace f.2⟩) :
    L₁ = L₂ := by
  ext g; obtain ⟨f, hf, hfg⟩ := mem_reSubspace_iff.mp g.2
  rw [show g = ⟨reFun f, reFun_mem_reSubspace hf⟩ from Subtype.ext hfg.symm,
    ← h₁ ⟨f, hf⟩, ← h₂ ⟨f, hf⟩]

/-- A `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜` is real-preserving iff there exists `L̃` on
`reSubspace V` satisfying `Re ∘ L = L̃ ∘ Re`. -/
theorem isRealPreserving_iff_exists_real_functional {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} (L : V →ₗ[𝕜] 𝕜) :
    IsRealPreserving L ↔
      ∃ Ltilde : reSubspace V →ₗ[ℝ] ℝ,
        ∀ f : V, RCLike.re (L f) = Ltilde ⟨reFun (f : Ω → 𝕜), reFun_mem_reSubspace f.2⟩ := by
  refine ⟨fun hL ↦ ⟨realPartFunctional L hL, fun f ↦ (realPartFunctional_re L hL f).symm⟩, ?_⟩
  rintro ⟨Ltilde, hLtilde⟩ f hf
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · exact RCLike.im_eq_zero hI0 _
  · let g : V := (RCLike.I : 𝕜) • f
    have hre0 : reFun (g : Ω → 𝕜) = 0 := by ext ω; simp [g, RCLike.mul_re, hI1, hf ω]
    have hreL : RCLike.re (L g) = 0 := by
      rw [hLtilde g, show (⟨reFun (g : Ω → 𝕜), reFun_mem_reSubspace g.2⟩ : reSubspace V) = 0
        from Subtype.ext hre0, map_zero]
    have him : -RCLike.im (L f) = 0 := by
      simpa [g, map_smul, smul_eq_mul, RCLike.mul_re, hI1] using hreL
    exact neg_eq_zero.mp him

/-- Every real-preserving `𝕜`-linear functional on a finite-dimensional `V` admits a real-weighted
discretization with `effDim V` nodes. -/
theorem exists_real_discretization_effDim {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} [FiniteDimensional 𝕜 V]
    (L : V →ₗ[𝕜] 𝕜) (hL : IsRealPreserving L) :
    ∃ (x : Fin (effDim V) → Ω) (w : Fin (effDim V) → ℝ),
      ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by
  obtain ⟨x₀, w₀, hdisc⟩ := exists_discretization_kWeights (reSubspace V) (realPartFunctional L hL)
  let e := (finCongr (effDim_def V).symm).symm
  refine ⟨x₀ ∘ e, w₀ ∘ e, fun f ↦ RCLike.ext ?_ ?_⟩
  · rw [← realPartFunctional_re L hL f, hdisc ⟨reFun f.1, reFun_mem_reSubspace f.2⟩, map_sum,
      ← (Equiv.sum_comp e (fun k ↦ w₀ k * reFun f.1 (x₀ k)))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_re, reFun_apply]
  · rw [← realPartFunctional_im L hL f, hdisc ⟨imFun f.1, imFun_mem_reSubspace f.2⟩, map_sum,
      ← (Equiv.sum_comp e (fun k ↦ w₀ k * imFun f.1 (x₀ k)))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_im, imFun_apply]

/-- A `𝕜`-linear functional on a finite-dimensional space `V` is discretizable with real weights
iff it is real-preserving. -/
theorem isRealDiscretizable_iff_isRealPreserving {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} [FiniteDimensional 𝕜 V] (L : V →ₗ[𝕜] 𝕜) :
    IsRealDiscretizable L ↔ IsRealPreserving L := by
  refine ⟨?_, fun hL ↦
    let ⟨x, w, h⟩ := exists_real_discretization_effDim L hL
    ⟨effDim V, x, w, h⟩⟩
  rintro ⟨N, x, w, hdisc⟩ f hf
  rw [hdisc f, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [RCLike.mul_im, hf (x j)]

end RealWeightedDiscretization

/-! ### 2. Positive Discretizability, Special Cases, and Examples -/

section PositiveDiscretizationReal

/-- A `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜` is positively discretizable if there exist finitely
many nodes `x j : Ω` and nonnegative real weights `w j ≥ 0` reproducing `L` on `V`. -/
def IsPositivelyDiscretizable {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : Prop :=
  ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
    (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j)

theorem isPositivelyDiscretizable_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : IsPositivelyDiscretizable L ↔ ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by
  rw [IsPositivelyDiscretizable]

@[simp, grind =]
theorem isPositivelyDiscretizable_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : IsPositivelyDiscretizable L ↔ ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by
  rw [isPositivelyDiscretizable_def]

/-- The zero `𝕜`-linear functional `(0 : V →ₗ[𝕜] 𝕜)` on any subspace `V` (including `V = ⊥`) is
always positively discretizable. -/
theorem zero_isPositivelyDiscretizable {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) : IsPositivelyDiscretizable (0 : V →ₗ[𝕜] 𝕜) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun _ ↦ by simp⟩

/-- An `ℝ`-linear functional `L : V →ₗ[ℝ] ℝ` is positive if `f ≥ 0` implies `L f ≥ 0`. -/
def IsPositiveFunctional {Ω : Type*} {V : Submodule ℝ (Ω → ℝ)} (L : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : V, (∀ ω, 0 ≤ (f : Ω → ℝ) ω) → 0 ≤ L f

theorem isPositiveFunctional_def {Ω : Type*} {V : Submodule ℝ (Ω → ℝ)} (L : V →ₗ[ℝ] ℝ) :
    IsPositiveFunctional L ↔ ∀ f : V, (∀ ω, 0 ≤ (f : Ω → ℝ) ω) → 0 ≤ L f := by
  rw [IsPositiveFunctional]

@[simp, grind =]
theorem isPositiveFunctional_iff {Ω : Type*} {V : Submodule ℝ (Ω → ℝ)} (L : V →ₗ[ℝ] ℝ) :
    IsPositiveFunctional L ↔ ∀ f : V, (∀ ω, 0 ≤ (f : Ω → ℝ) ω) → 0 ≤ L f := by
  rw [isPositiveFunctional_def]

/-- A real function `f : Ω → ℝ` is `S`-positive if `0 ≤ f ω` for all `ω ∈ S`. -/
def IsSetPositiveFun {Ω : Type*} (S : Set Ω) (f : Ω → ℝ) : Prop := ∀ ω ∈ S, 0 ≤ f ω

theorem isSetPositiveFun_def {Ω : Type*} (S : Set Ω) (f : Ω → ℝ) :
    IsSetPositiveFun S f ↔ ∀ ω ∈ S, 0 ≤ f ω := by rw [IsSetPositiveFun]

@[simp, grind =]
theorem isSetPositiveFun_iff {Ω : Type*} (S : Set Ω) (f : Ω → ℝ) :
    IsSetPositiveFun S f ↔ ∀ ω ∈ S, 0 ≤ f ω := by rw [isSetPositiveFun_def]

/-- An `ℝ`-linear functional `L : V →ₗ[ℝ] ℝ` is `S`-positive if `IsSetPositiveFun S f.1 → 0 ≤ L f`.
-/
def IsSetPositiveFunctional {Ω : Type*} (S : Set Ω) {V : Submodule ℝ (Ω → ℝ)}
    (L : V →ₗ[ℝ] ℝ) : Prop := ∀ f : V, IsSetPositiveFun S (f : Ω → ℝ) → 0 ≤ L f

theorem isSetPositiveFunctional_def {Ω : Type*} (S : Set Ω) {V : Submodule ℝ (Ω → ℝ)}
    (L : V →ₗ[ℝ] ℝ) : IsSetPositiveFunctional S L ↔
      ∀ f : V, IsSetPositiveFun S (f : Ω → ℝ) → 0 ≤ L f := by rw [IsSetPositiveFunctional]

@[simp, grind =]
theorem isSetPositiveFunctional_iff {Ω : Type*} (S : Set Ω) {V : Submodule ℝ (Ω → ℝ)}
    (L : V →ₗ[ℝ] ℝ) : IsSetPositiveFunctional S L ↔
      ∀ f : V, IsSetPositiveFun S (f : Ω → ℝ) → 0 ≤ L f := by rw [isSetPositiveFunctional_def]

/-- An `ℝ`-linear functional `L : V →ₗ[ℝ] ℝ` is strictly `S`-positive if it is `S`-positive and
every `S`-positive function `f ∈ V` not vanishing identically on `S` satisfies `0 < L f`. -/
def IsStrictlySetPositiveFunctional {Ω : Type*} (S : Set Ω) {V : Submodule ℝ (Ω → ℝ)}
    (L : V →ₗ[ℝ] ℝ) : Prop :=
  IsSetPositiveFunctional S L ∧
    ∀ f : V, IsSetPositiveFun S (f : Ω → ℝ) → (∃ ω ∈ S, (f : Ω → ℝ) ω ≠ 0) → 0 < L f

theorem isStrictlySetPositiveFunctional_def {Ω : Type*} (S : Set Ω) {V : Submodule ℝ (Ω → ℝ)}
    (L : V →ₗ[ℝ] ℝ) : IsStrictlySetPositiveFunctional S L ↔ IsSetPositiveFunctional S L ∧
      ∀ f : V, IsSetPositiveFun S (f : Ω → ℝ) → (∃ ω ∈ S, (f : Ω → ℝ) ω ≠ 0) → 0 < L f := by
  rw [IsStrictlySetPositiveFunctional]

@[simp, grind =]
theorem isStrictlySetPositiveFunctional_iff {Ω : Type*} (S : Set Ω) {V : Submodule ℝ (Ω → ℝ)}
    (L : V →ₗ[ℝ] ℝ) : IsStrictlySetPositiveFunctional S L ↔ IsSetPositiveFunctional S L ∧
      ∀ f : V, IsSetPositiveFun S (f : Ω → ℝ) → (∃ ω ∈ S, (f : Ω → ℝ) ω ≠ 0) → 0 < L f := by
  rw [isStrictlySetPositiveFunctional_def]

/-- Strict `S`-positivity is equivalent to `S`-positivity together with vanishing on `S` for all
`S`-positive functions in `ker L`. -/
theorem isStrictlySetPositiveFunctional_iff_isSetPositive_and_ker_vanish {Ω : Type*} (S : Set Ω)
    {V : Submodule ℝ (Ω → ℝ)} (L : V →ₗ[ℝ] ℝ) :
    IsStrictlySetPositiveFunctional S L ↔ IsSetPositiveFunctional S L ∧
      ∀ f : V, f ∈ LinearMap.ker L → IsSetPositiveFun S (f : Ω → ℝ) →
        ∀ ω ∈ S, (f : Ω → ℝ) ω = 0 := by
  rw [isStrictlySetPositiveFunctional_iff]
  refine and_congr_right fun hpos ↦
    ⟨fun hstrict f hfker hfS ω hω ↦ ?_, fun hker f hfS ⟨ω, hω, hne⟩ ↦ ?_⟩
  · by_contra hne
    have hlt := hstrict f hfS ⟨ω, hω, hne⟩
    rw [LinearMap.mem_ker.mp hfker] at hlt; exact lt_irrefl 0 hlt
  · exact lt_of_le_of_ne (hpos f hfS) fun heq0 ↦
      hne (hker f (LinearMap.mem_ker.mpr heq0.symm) hfS ω hω)

/-- Every positive `ℝ`-linear functional on a real function space of dimension `≤ 1` is positively
discretizable. -/
theorem isPositivelyDiscretizable_of_finrank_le_one {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V ≤ 1)
    {L : V →ₗ[ℝ] ℝ} (hL : IsPositiveFunctional L) : IsPositivelyDiscretizable L := by
  by_cases hL0 : L = 0
  · exact hL0 ▸ zero_isPositivelyDiscretizable V
  · obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : V, L φ₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hL0 (LinearMap.ext fun v ↦ by simpa using hall v)
    obtain ⟨φ, hφ_pos⟩ : ∃ φ : V, 0 < L φ :=
      (lt_or_gt_of_ne hφ₀).elim (fun h ↦ ⟨-φ₀, by simpa using neg_pos.mpr h⟩) fun h ↦ ⟨φ₀, h⟩
    obtain ⟨x₀, hφx₀⟩ : ∃ x₀ : Ω, 0 < (φ : Ω → ℝ) x₀ := by
      by_contra hnone; push Not at hnone
      have hle := hL (-φ) fun ω ↦ by simp [hnone ω]
      rw [map_neg] at hle; linarith
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hφ_pos
    have hspan : Submodule.span ℝ ({φ} : Set V) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rwa [finrank_span_singleton hφ_ne]
    let w₀ : ℝ := L φ / (φ : Ω → ℝ) x₀
    refine ⟨1, fun _ ↦ x₀, fun _ ↦ w₀, fun _ ↦ div_nonneg hφ_pos.le hφx₀.le, fun f ↦ ?_⟩
    have hf_mem : f ∈ Submodule.span ℝ ({φ} : Set V) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf_mem
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      map_smul, smul_eq_mul, Submodule.coe_smul_of_tower, Pi.smul_apply, RCLike.ofReal_real_eq_id,
      id_eq, w₀]
    rw [mul_left_comm, div_mul_cancel₀ _ hφx₀.ne']

private lemma nonneg_of_forall_pos_le_one {a b : ℝ}
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ a + b * u) : 0 ≤ a := by
  by_contra hlt; push Not at hlt
  let u : ℝ := min 1 (-a / (2 * (|b| + 1)))
  have hu_pos : 0 < u := lt_min one_pos (div_pos (neg_pos.mpr hlt) (by positivity))
  have h1 := h u hu_pos (min_le_left _ _)
  have h_abs : b * u ≤ |b| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu_pos.le
  have h_bound : |b| * u < -a := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (|b| + 1))]
    nlinarith [abs_nonneg b]
  linarith

/-- Two-dimensional subspace of functions on `{x : ℝ // 0 < x}` spanned by `x ↦ 1 / x` and `1`. -/
noncomputable def invOneSubspace : Submodule ℝ ({x : ℝ // 0 < x} → ℝ) :=
  Submodule.span ℝ (Set.range ![fun x ↦ 1 / (x : ℝ), fun _ ↦ (1 : ℝ)])

theorem invOneSubspace_def :
    invOneSubspace =
      Submodule.span ℝ (Set.range ![fun x : {x : ℝ // 0 < x} ↦ 1 / (x : ℝ), fun _ ↦ (1 : ℝ)]) := by
  rw [invOneSubspace]

/-- Finite-dimensionality of `invOneSubspace`. -/
instance instFiniteDimensionalInvOneSubspace : FiniteDimensional ℝ invOneSubspace := by
  rw [invOneSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Membership of `x ↦ 1 / x` in `invOneSubspace`. -/
theorem invFun_mem_invOneSubspace :
    (fun x : {x : ℝ // 0 < x} ↦ 1 / (x : ℝ)) ∈ invOneSubspace := by
  rw [invOneSubspace_def]; exact Submodule.subset_span ⟨0, rfl⟩

/-- Membership of the constant function `1` in `invOneSubspace`. -/
theorem constOne_mem_invOneSubspace :
    (fun _ : {x : ℝ // 0 < x} ↦ (1 : ℝ)) ∈ invOneSubspace := by
  rw [invOneSubspace_def]; exact Submodule.subset_span ⟨1, rfl⟩

private lemma linearIndependent_invOne :
    LinearIndependent ℝ ![fun x : {x : ℝ // 0 < x} ↦ 1 / (x : ℝ), fun _ ↦ (1 : ℝ)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congr_fun hc ⟨1, one_pos⟩
  have h2 := congr_fun hc ⟨2, two_pos⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_one, mul_one, Pi.zero_apply] at h1 h2
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  fin_cases i <;> assumption

private noncomputable def invOneBasis : Module.Basis (Fin 2) ℝ invOneSubspace :=
  (Module.Basis.span linearIndependent_invOne).map
    (LinearEquiv.ofEq _ _ invOneSubspace_def.symm)

private lemma invOneBasis_zero :
    invOneBasis 0 = ⟨fun x ↦ 1 / (x : ℝ), invFun_mem_invOneSubspace⟩ := by
  apply Subtype.ext; simp [invOneBasis, Module.Basis.span_apply]

private lemma invOneBasis_one :
    invOneBasis 1 = ⟨fun _ ↦ (1 : ℝ), constOne_mem_invOneSubspace⟩ := by
  apply Subtype.ext; simp [invOneBasis, Module.Basis.span_apply]

@[simp, grind =]
theorem finrank_invOneSubspace : Module.finrank ℝ invOneSubspace = 2 := by
  rw [Module.finrank_eq_card_basis invOneBasis, Fintype.card_fin]

/-- Linear functional on `invOneSubspace` mapping `x ↦ 1 / x` to `1` and `1` to `0`. -/
noncomputable def invOneFunctional : invOneSubspace →ₗ[ℝ] ℝ :=
  invOneBasis.constr ℝ ![1, 0]

/-- Evaluation of `invOneFunctional` on the generator `x ↦ 1 / x`. -/
theorem invOneFunctional_apply_inv :
    invOneFunctional ⟨fun x ↦ 1 / (x : ℝ), invFun_mem_invOneSubspace⟩ = 1 := by
  rw [← invOneBasis_zero]
  change invOneBasis.constr ℝ ![1, 0] (invOneBasis 0) = 1
  rw [Module.Basis.constr_basis]; rfl

@[simp, grind =]
theorem invOneFunctional_apply_one :
    invOneFunctional ⟨fun _ ↦ (1 : ℝ), constOne_mem_invOneSubspace⟩ = 0 := by
  rw [← invOneBasis_one]
  change invOneBasis.constr ℝ ![1, 0] (invOneBasis 1) = 0
  rw [Module.Basis.constr_basis]; rfl

/-- `invOneFunctional` is a positive linear functional on `invOneSubspace`. -/
theorem invOneFunctional_isPositive : IsPositiveFunctional invOneFunctional := by
  intro f hf
  let c := invOneBasis.repr f
  have hf_eq : f = c 0 • invOneBasis 0 + c 1 • invOneBasis 1 := by
    rw [← invOneBasis.sum_repr f, Fin.sum_univ_two]
  have hc0 : 0 ≤ c 0 := nonneg_of_forall_pos_le_one fun t ht _ ↦ by
    have hcoeff := congr_fun (congrArg Subtype.val hf_eq) ⟨t, ht⟩
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      invOneBasis_zero, invOneBasis_one] at hcoeff
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hcoeff
    have hmul := mul_nonneg (hcoeff ▸ hf ⟨t, ht⟩) ht.le
    have hsimp : (c 0 * (1 / t) + c 1) * t = c 0 + c 1 * t := by field_simp
    linarith
  have hL : invOneFunctional f = c 0 := by
    rw [hf_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      invOneBasis_zero, invOneBasis_one, invOneFunctional_apply_inv, invOneFunctional_apply_one,
      mul_one, mul_zero, add_zero]
  linarith

/-- `invOneFunctional` is not positively discretizable. -/
theorem invOneFunctional_not_isPositivelyDiscretizable :
    ¬ IsPositivelyDiscretizable invOneFunctional := by
  rintro ⟨N, x, w, hw, hdisc⟩
  have h0 : (0 : ℝ) = ∑ j : Fin N, w j := by
    simpa [invOneFunctional_apply_one] using hdisc ⟨fun _ ↦ 1, constOne_mem_invOneSubspace⟩
  have hw0 : ∀ j : Fin N, w j = 0 :=
    fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hw k)).mp h0.symm j (Finset.mem_univ j)
  have h1 := hdisc ⟨fun t ↦ 1 / (t : ℝ), invFun_mem_invOneSubspace⟩
  rw [invOneFunctional_apply_inv] at h1; simp [hw0] at h1

private lemma exists_pos_discretization_of_strict_on_set_aux :
    ∀ (d : ℕ) {Ω : Type*} (V : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ (S : Set Ω), S.Nonempty → ∀ (L : V →ₗ[ℝ] ℝ),
        IsStrictlySetPositiveFunctional S L →
        ∃ (k : ℕ) (_ : k ≤ d) (x : Fin k → Ω) (w : Fin k → ℝ),
          (∀ j, x j ∈ S) ∧ (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, w j * (f : Ω → ℝ) (x j)
  | 0, Ω, V, _, hd, _, _, _, _ => by
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun f ↦ ?_⟩
    have hf0 : f = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ f.2))
    simp [hf0]
  | d + 1, Ω, V, _, hd, S, hS, L, hL => by
    classical
    by_cases hL0 : L = 0
    · refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
        fun f ↦ by simp [hL0]⟩
    · let b := (Module.finBasis ℝ V).reindex (finCongr hd)
      let E := EuclideanSpace ℝ (Fin (d + 1))
      let φVec : Ω → E := fun ω ↦ WithLp.toLp 2 (fun i ↦ (b i : Ω → ℝ) ω)
      let φL : E := WithLp.toLp 2 (fun i ↦ L (b i))
      let M : Set E := coneHull (φVec '' S)
      let Φ_cl : ProperCone ℝ E := ⟨(PointedCone.hull ℝ (φVec '' S)).closure, isClosed_closure⟩
      have hΦ_cl_set : (Φ_cl : Set E) = closure M := by
        change closure (PointedCone.hull ℝ (φVec '' S) : Set E) = closure (coneHull (φVec '' S))
        rw [coneHull_def]
      have hφL_cl : φL ∈ closure M := by
        rw [← hΦ_cl_set]; change φL ∈ Φ_cl
        rw [← ProperCone.innerDual_innerDual Φ_cl, ProperCone.mem_innerDual]
        intro c hc; rw [SetLike.mem_coe, ProperCone.mem_innerDual] at hc
        let f_c : V := ∑ i : Fin (d + 1), c.ofLp i • b i
        have hf_c_pos : IsSetPositiveFun S (f_c : Ω → ℝ) := fun ω hω ↦ by
          have h_eq : (f_c : Ω → ℝ) ω = inner ℝ (φVec ω) c := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [f_c, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, φVec, dotProduct, star_trivial]
          rw [h_eq]; exact hc (hΦ_cl_set ▸ subset_closure (subset_coneHull _ ⟨ω, hω, rfl⟩))
        have hinner_eq : inner ℝ φL c = L f_c := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [f_c, map_sum, map_smul, smul_eq_mul, φL, dotProduct, star_trivial]
        rw [real_inner_comm, hinner_eq]; exact hL.1 f_c hf_c_pos
      by_cases hφL_mem : φL ∈ M
      · obtain ⟨k, hk_le, w, v, hw, hv, hsum⟩ := caratheodory_coneHull hφL_mem
        choose x hxS hxv using fun j : Fin k ↦ hv j
        refine ⟨k, hk_le.trans ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin),
          x, w, hxS, hw, fun f ↦ ?_⟩
        have hcoord : ∀ i : Fin (d + 1), L (b i) = ∑ j : Fin k, w j * (b i : Ω → ℝ) (x j) := by
          intro i
          have hi := congrFun (congrArg (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)) hsum) i
          rw [map_sum] at hi
          simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul] at hi
          change (∑ j : Fin k, w j * (v j).ofLp i) = L (b i) at hi
          rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← hxv j]
        have hf_eq : f = ∑ i : Fin (d + 1), b.repr f i • b i := (b.sum_repr f).symm
        calc
          L f = ∑ i, b.repr f i * L (b i) := by
            conv_lhs => rw [hf_eq]
            rw [map_sum]; simp_rw [LinearMap.map_smul, smul_eq_mul]
          _ = ∑ i, b.repr f i * (∑ j, w j * (b i : Ω → ℝ) (x j)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
          _ = ∑ j, w j * (∑ i, b.repr f i * (b i : Ω → ℝ) (x j)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ j, w j * (f : Ω → ℝ) (x j) := Finset.sum_congr rfl fun j _ ↦ by
            have hfx := congr_fun (congrArg Subtype.val hf_eq) (x j)
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] at hfx
            rw [← hfx]
      · have hM_conv : Convex ℝ M := by
          change Convex ℝ (coneHull (φVec '' S)); rw [coneHull_def]
          exact (PointedCone.hull ℝ (φVec '' S)).convex
        obtain ⟨ψ, c, hsupp, hψ_φL⟩ :=
          exists_isSupportingHyperplane hM_conv ⟨hφL_cl, fun hi ↦ hφL_mem (interior_subset hi)⟩
        rw [isSupportingHyperplane_def] at hsupp
        obtain ⟨hψ_ne, hψ_le, -⟩ := hsupp
        have hc_nonneg : 0 ≤ c := by simpa using hψ_le 0 (zero_mem_coneHull _)
        have hψ_nonpos_M : ∀ v ∈ M, ψ v ≤ 0 := fun v hv ↦ by
          by_contra hpos; push Not at hpos
          let t : ℝ := (c + 1) / ψ v
          have ht_pos : 0 < t := div_pos (by linarith) hpos
          have htv_mem : t • v ∈ M := by
            rw [mem_coneHull_iff]
            change (⟨t, ht_pos.le⟩ : ℝ≥0) • v ∈ PointedCone.hull ℝ (φVec '' S)
            exact Submodule.smul_mem _ _ (mem_coneHull_iff.mp hv)
          have hle := hψ_le (t • v) htv_mem
          rw [map_smul, smul_eq_mul] at hle; dsimp [t] at hle
          rw [div_mul_cancel₀ _ hpos.ne'] at hle; linarith
        have hc_eq : c = 0 := le_antisymm (hψ_φL ▸ (isClosed_Iic.preimage ψ.continuous
          |>.closure_subset_iff.mpr hψ_nonpos_M) hφL_cl) hc_nonneg
        let eVec : Fin (d + 1) → E := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
        let nCoord : Fin (d + 1) → ℝ := fun i ↦ -ψ (eVec i)
        have hψ_eval : ∀ v : E, ψ v = ∑ i : Fin (d + 1), v.ofLp i * ψ (eVec i) := fun v ↦ by
          have hv : v = ∑ i, v.ofLp i • eVec i := by
            apply (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).injective
            ext i
            rw [map_sum]
            simp [eVec, Pi.single_apply]
          conv_lhs => rw [hv, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
        let g : V := ∑ i : Fin (d + 1), nCoord i • b i
        have hg_ne : g ≠ 0 := fun hg0 ↦ hψ_ne (by
          have hn0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) nCoord hg0
          ext v; rw [hψ_eval v]; simp [fun i ↦ neg_eq_zero.mp (hn0 i)])
        have hLg : L g = 0 := by
          have hsum : L g = -ψ φL := by
            rw [hψ_eval φL, ← Finset.sum_neg_distrib]
            simp only [g, map_sum, map_smul, smul_eq_mul, nCoord, φL]
            exact Finset.sum_congr rfl fun i _ ↦ by
              change -ψ (eVec i) * L (b i) = -(L (b i) * ψ (eVec i)); ring
          rw [hsum, hψ_φL, hc_eq, neg_zero]
        have hg_pos : IsSetPositiveFun S (g : Ω → ℝ) := fun ω hω ↦ by
          have hg_eq : (g : Ω → ℝ) ω = -ψ (φVec ω) := by
            rw [hψ_eval (φVec ω), ← Finset.sum_neg_distrib]
            simp only [g, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, nCoord, φVec]
            exact Finset.sum_congr rfl fun i _ ↦ by
              change -ψ (eVec i) * (b i : Ω → ℝ) ω = -((b i : Ω → ℝ) ω * ψ (eVec i)); ring
          linarith [hψ_nonpos_M (φVec ω) (subset_coneHull _ ⟨ω, hω, rfl⟩)]
        have hg_vanish :=
          (isStrictlySetPositiveFunctional_iff_isSetPositive_and_ker_vanish S L).mp
            hL |>.2 g (LinearMap.mem_ker.mpr hLg) hg_pos
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ ({g} : Set V))
        let V' : Submodule ℝ (Ω → ℝ) := W.map V.subtype
        have hV'_le : V' ≤ V := by rintro f ⟨w, _, rfl⟩; exact w.2
        have hdim_V' : Module.finrank ℝ V' = d := by
          have hW_dim : Module.finrank ℝ V' = Module.finrank ℝ W :=
            (Submodule.equivMapOfInjective V.subtype Subtype.val_injective W).finrank_eq.symm
          have hsum_dim := Submodule.finrank_add_eq_of_isCompl hW
          rw [finrank_span_singleton hg_ne, hd] at hsum_dim; omega
        let L' : V' →ₗ[ℝ] ℝ := L.comp (Submodule.inclusion hV'_le)
        have hL'_strict : IsStrictlySetPositiveFunctional S L' :=
          (isStrictlySetPositiveFunctional_iff S L').mpr
            ⟨fun f hf ↦ hL.1 ⟨f.1, hV'_le f.2⟩ hf,
              fun f hf hne ↦ hL.2 ⟨f.1, hV'_le f.2⟩ hf hne⟩
        obtain ⟨k, hk_le, x, w, hxS, hw, hdisc'⟩ :=
          exists_pos_discretization_of_strict_on_set_aux d V' hdim_V' S hS L' hL'_strict
        refine ⟨k, hk_le.trans (Nat.le_succ d), x, w, hxS, hw, fun f ↦ ?_⟩
        have hf_top : f ∈ Submodule.span ℝ ({g} : Set V) ⊔ W :=
          hW.sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hf_top
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hv_mem : (v : Ω → ℝ) ∈ V' := ⟨v, hv, rfl⟩
        rw [map_add, map_smul, smul_eq_mul, hLg, mul_zero, zero_add,
          show L v = L' ⟨v.1, hv_mem⟩ from rfl, hdisc' ⟨v.1, hv_mem⟩]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [hg_vanish (x j) (hxS j)]

/-- If `L : V →ₗ[ℝ] ℝ` is strictly `S`-positive on a nonempty `S ⊆ Ω`, then `L` admits a
nonnegative-weighted discretization with at most `Module.finrank ℝ V` nodes all lying in `S`. -/
theorem exists_pos_discretization_in_set_le_finrank_real {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ V] {S : Set Ω} (hS : S.Nonempty)
    {L : V →ₗ[ℝ] ℝ} (hL : IsStrictlySetPositiveFunctional S L) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ V) (x : Fin k → Ω) (w : Fin k → ℝ),
      (∀ j, x j ∈ S) ∧ (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, w j * (f : Ω → ℝ) (x j) :=
  exists_pos_discretization_of_strict_on_set_aux (Module.finrank ℝ V) V rfl S hS L hL

private lemma posDisc_to_strict_set {Ω : Type*} {V : Submodule ℝ (Ω → ℝ)}
    {L : V →ₗ[ℝ] ℝ} (hL : L ≠ 0) {N : ℕ} (x : Fin N → Ω) (w : Fin N → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hdisc : ∀ f : V, L f = ∑ j, w j * (f : Ω → ℝ) (x j)) :
    let S : Set Ω := {ω : Ω | ∃ j : Fin N, x j = ω ∧ 0 < w j}
    S.Nonempty ∧ IsStrictlySetPositiveFunctional S L := by
  let S : Set Ω := {ω : Ω | ∃ j : Fin N, x j = ω ∧ 0 < w j}
  have hS : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hw0 : ∀ j : Fin N, w j = 0 := fun j ↦ (eq_or_lt_of_le (hw j)).elim Eq.symm fun hp ↦ by
      have hm : x j ∈ S := ⟨j, rfl, hp⟩; rw [hempty] at hm; exact False.elim hm
    apply hL; ext f; simp [hdisc f, hw0]
  refine ⟨hS, (isStrictlySetPositiveFunctional_iff S L).mpr
    ⟨(isSetPositiveFunctional_iff S L).mpr fun f hf ↦ ?_, fun f hf ⟨ω, hω, hne⟩ ↦ ?_⟩⟩
  · rw [hdisc f]
    exact Finset.sum_nonneg fun j _ ↦ (eq_or_lt_of_le (hw j)).elim
      (fun hj0 ↦ by simp [← hj0]) fun hjpos ↦ mul_nonneg (hw j) (hf (x j) ⟨j, rfl, hjpos⟩)
  · rcases hω with ⟨j₀, rfl, hj₀⟩
    rw [hdisc f]
    refine Finset.sum_pos' (fun j _ ↦ (eq_or_lt_of_le (hw j)).elim
      (fun hj0 ↦ by simp [← hj0]) fun hjpos ↦ mul_nonneg (hw j) (hf (x j) ⟨j, rfl, hjpos⟩))
      ⟨j₀, Finset.mem_univ j₀,
        mul_pos hj₀ (lt_of_le_of_ne (hf (x j₀) ⟨j₀, rfl, hj₀⟩) hne.symm)⟩

/-- Every positively discretizable real linear functional on `V` admits a positive discretization
with at most `Module.finrank ℝ V` nodes. -/
theorem exists_pos_discretization_le_finrank_real {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] ℝ}
    (hL : IsPositivelyDiscretizable L) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ V) (x : Fin k → Ω) (w : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, w j * (f : Ω → ℝ) (x j) := by
  by_cases hL0 : L = 0
  · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun f ↦ by simp [hL0]⟩
  · obtain ⟨N, x, w, hw, hdisc⟩ := (isPositivelyDiscretizable_iff L).mp hL
    obtain ⟨hS, hstrict⟩ := posDisc_to_strict_set hL0 x w hw fun f ↦ by simpa using hdisc f
    obtain ⟨k, hk, y, wy, -, hwy, hdisc'⟩ :=
      exists_pos_discretization_in_set_le_finrank_real hS hstrict
    exact ⟨k, hk, y, wy, hwy, hdisc'⟩

/-- A nontrivial `ℝ`-linear functional `L : V →ₗ[ℝ] ℝ` on a finite-dimensional real function
space is positively discretizable iff there exists a nonempty `S ⊆ Ω` on which `L` is
`S`-positive and every `S`-positive function in `ker L` vanishes on `S`. -/
theorem isPositivelyDiscretizable_iff_exists_set_real {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] ℝ} (hL : L ≠ 0) :
    IsPositivelyDiscretizable L ↔
      ∃ S : Set Ω, S.Nonempty ∧ IsSetPositiveFunctional S L ∧
        ∀ f : V, f ∈ LinearMap.ker L → IsSetPositiveFun S (f : Ω → ℝ) →
          ∀ ω ∈ S, (f : Ω → ℝ) ω = 0 := by
  constructor
  · intro hdisc
    obtain ⟨N, x, w, hw, hdisc_eq⟩ := (isPositivelyDiscretizable_iff L).mp hdisc
    obtain ⟨hS, hstrict⟩ := posDisc_to_strict_set hL x w hw fun f ↦ by simpa using hdisc_eq f
    exact ⟨_, hS,
      (isStrictlySetPositiveFunctional_iff_isSetPositive_and_ker_vanish _ L).mp hstrict⟩
  · rintro ⟨S, hS, hpos, hker⟩
    obtain ⟨k, -, x, w, -, hw, hdisc⟩ := exists_pos_discretization_in_set_le_finrank_real hS
      ((isStrictlySetPositiveFunctional_iff_isSetPositive_and_ker_vanish S L).mpr ⟨hpos, hker⟩)
    exact (isPositivelyDiscretizable_iff L).mpr ⟨k, x, w, hw, fun f ↦ by simpa using hdisc f⟩

/-- Equivalence of positive discretizability with existence of a nonempty set `S ⊆ Ω` on which
`L` is strictly `S`-positive. -/
theorem isPositivelyDiscretizable_iff_exists_strictlySetPositive_real {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] ℝ} (hL : L ≠ 0) :
    IsPositivelyDiscretizable L ↔
      ∃ S : Set Ω, S.Nonempty ∧ IsStrictlySetPositiveFunctional S L := by
  rw [isPositivelyDiscretizable_iff_exists_set_real hL]
  exact exists_congr fun S ↦ and_congr_right fun _ ↦
    (isStrictlySetPositiveFunctional_iff_isSetPositive_and_ker_vanish S L).symm

/-- For any domain `Ω`, if `V : Submodule ℝ (Ω → ℝ)` contains the constant function `1`
(for example `V = Submodule.span ℝ {1}` or `V = ⊤`), then no nonempty subset `S ⊆ Ω` makes the
zero functional `0 : V →ₗ[ℝ] ℝ` `S`-positive with vanishing kernel on `S`-positive elements. -/
theorem not_exists_set_strict_of_zero_of_one_mem {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} (h1 : (fun _ : Ω ↦ (1 : ℝ)) ∈ V) :
    ¬ ∃ S : Set Ω, S.Nonempty ∧
      IsSetPositiveFunctional S (0 : V →ₗ[ℝ] ℝ) ∧
      ∀ f : V, f ∈ LinearMap.ker (0 : V →ₗ[ℝ] ℝ) → IsSetPositiveFun S (f : Ω → ℝ) →
        ∀ ω ∈ S, (f : Ω → ℝ) ω = 0 := by
  rintro ⟨S, ⟨ω₀, hω₀⟩, -, hker⟩
  exact one_ne_zero (hker ⟨fun _ ↦ 1, h1⟩ (LinearMap.mem_ker.mpr rfl)
    ((isSetPositiveFun_iff S _).mpr fun _ _ ↦ zero_le_one) ω₀ hω₀)

/-- For any domain `Ω` (in particular any nonempty `Ω`), on `V = ⊤ : Submodule ℝ (Ω → ℝ)` with
`L = 0`, no nonempty subset `S ⊆ Ω` makes `L` `S`-positive with `S`-positive kernel elements
vanishing on `S`. -/
theorem not_exists_set_strict_of_zero_top {Ω : Type*} :
    ¬ ∃ S : Set Ω, S.Nonempty ∧
      IsSetPositiveFunctional S (0 : (⊤ : Submodule ℝ (Ω → ℝ)) →ₗ[ℝ] ℝ) ∧
      ∀ f : (⊤ : Submodule ℝ (Ω → ℝ)),
        f ∈ LinearMap.ker (0 : (⊤ : Submodule ℝ (Ω → ℝ)) →ₗ[ℝ] ℝ) →
        IsSetPositiveFun S (f : Ω → ℝ) → ∀ ω ∈ S, (f : Ω → ℝ) ω = 0 :=
  not_exists_set_strict_of_zero_of_one_mem Submodule.mem_top

/-- Every positive `ℝ`-linear functional on a subspace `V` of functions on a finite domain `Ω` is
positively discretizable. -/
theorem isPositivelyDiscretizable_of_finite {Ω : Type*} [Finite Ω]
    {V : Submodule ℝ (Ω → ℝ)} {L : V →ₗ[ℝ] ℝ} (hL : IsPositiveFunctional L) :
    IsPositivelyDiscretizable L := by
  classical
  cases nonempty_fintype Ω
  have hclaim : ∀ n : ℕ, ∀ S : Finset Ω, S.card = n →
      IsSetPositiveFunctional (S : Set Ω) L → IsPositivelyDiscretizable L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hS_pos
      by_cases hL0 : L = 0
      · exact hL0 ▸ zero_isPositivelyDiscretizable V
      · by_cases hS_strict : IsStrictlySetPositiveFunctional (S : Set Ω) L
        · have hS_ne : (S : Set Ω).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Finset.coe_eq_empty] at hempty; subst hempty
            obtain ⟨f, hf⟩ : ∃ f : V, L f ≠ 0 := by
              by_contra hall; push Not at hall
              exact hL0 (LinearMap.ext fun v ↦ by simpa using hall v)
            rcases lt_or_gt_of_ne hf with hlt | hgt
            · linarith [hS_pos f ((isSetPositiveFun_iff _ _).mpr fun _ hmem ↦ by simp at hmem)]
            · have hle := hS_pos (-f) ((isSetPositiveFun_iff _ _).mpr fun _ hmem ↦ by simp at hmem)
              rw [map_neg] at hle; linarith
          exact (isPositivelyDiscretizable_iff_exists_strictlySetPositive_real hL0).mpr
            ⟨S, hS_ne, hS_strict⟩
        · rw [isStrictlySetPositiveFunctional_iff] at hS_strict; push Not at hS_strict
          obtain ⟨g, hgS, ⟨x₀, hx₀S, hgx₀_ne⟩, hgL_le⟩ := hS_strict hS_pos
          have hgL_eq : L g = 0 := le_antisymm hgL_le (hS_pos g hgS)
          have hgx₀_pos : 0 < (g : Ω → ℝ) x₀ :=
            lt_of_le_of_ne ((isSetPositiveFun_iff _ _).mp hgS x₀ hx₀S) hgx₀_ne.symm
          let S' := S.erase x₀
          have hS'_pos : IsSetPositiveFunctional (S' : Set Ω) L :=
            (isSetPositiveFunctional_iff _ L).mpr fun f hfS' ↦ by
              let c : ℝ := max 0 (-(f : Ω → ℝ) x₀ / (g : Ω → ℝ) x₀)
              have hc_nn : 0 ≤ c := le_max_left 0 _
              have hc_ge : -(f : Ω → ℝ) x₀ / (g : Ω → ℝ) x₀ ≤ c := le_max_right 0 _
              have hf_mod : IsSetPositiveFun (S : Set Ω) ((f + c • g : V) : Ω → ℝ) :=
                (isSetPositiveFun_iff _ _).mpr fun ω hωS ↦ by
                  by_cases hω : ω = x₀
                  · subst hω
                    have hmul := mul_le_mul_of_nonneg_right hc_ge hgx₀_pos.le
                    rw [div_mul_cancel₀ _ hgx₀_pos.ne'] at hmul
                    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
                      Pi.smul_apply, smul_eq_mul]
                    linarith
                  · simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
                      Pi.smul_apply, smul_eq_mul]
                    exact add_nonneg
                      ((isSetPositiveFun_iff _ _).mp hfS' ω
                        (Finset.mem_erase.mpr ⟨hω, Finset.mem_coe.mp hωS⟩))
                      (mul_nonneg hc_nn ((isSetPositiveFun_iff _ _).mp hgS ω hωS))
              have hL_mod := hS_pos (f + c • g) hf_mod
              rwa [map_add, map_smul, smul_eq_mul, hgL_eq, mul_zero, add_zero] at hL_mod
          exact ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem (Finset.mem_coe.mp hx₀S))
            S' rfl hS'_pos
  exact hclaim Finset.univ.card Finset.univ rfl ((isSetPositiveFunctional_iff _ L).mpr fun f hf ↦
    hL f fun ω ↦ (isSetPositiveFun_iff _ _).mp hf ω (Finset.mem_coe.mpr (Finset.mem_univ ω)))

/-- Every strictly positive `ℝ`-linear functional (`f ≥ 0 ∧ f ≠ 0 → L f > 0`) on a
finite-dimensional real function space is positively discretizable. -/
theorem isPositivelyDiscretizable_of_strictlyPositive {Ω : Type*}
    {V : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] ℝ}
    (hL : ∀ f : V, (∀ ω, 0 ≤ (f : Ω → ℝ) ω) → f ≠ 0 → 0 < L f) :
    IsPositivelyDiscretizable L := by
  by_cases hL0 : L = 0
  · exact hL0 ▸ zero_isPositivelyDiscretizable V
  · have hV_ne : V ≠ ⊥ := fun hbot ↦ hL0 (LinearMap.ext fun f ↦ by
      have hf0 : f = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ f.2))
      simp [hf0])
    obtain ⟨f₀, hf₀_mem, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
    have hΩ : (Set.univ : Set Ω).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.univ_eq_empty_iff] at hempty
      exact hf₀ (congrArg Subtype.val (Subsingleton.elim (⟨f₀, hf₀_mem⟩ : V) 0))
    refine (isPositivelyDiscretizable_iff_exists_strictlySetPositive_real hL0).mpr
      ⟨Set.univ, hΩ, (isStrictlySetPositiveFunctional_iff Set.univ L).mpr
        ⟨(isSetPositiveFunctional_iff Set.univ L).mpr fun f hf ↦ ?_,
          fun f hf ⟨ω, _, hne⟩ ↦ ?_⟩⟩
    · by_cases hf0 : f = 0; · simp [hf0]
      · exact (hL f (fun ω ↦ (isSetPositiveFun_iff _ _).mp hf ω (Set.mem_univ ω)) hf0).le
    · exact hL f (fun ω ↦ (isSetPositiveFun_iff _ _).mp hf ω (Set.mem_univ ω))
        (fun h0 ↦ hne (by simp [h0]))

/-- Two-dimensional space of continuous functions on `[-1, 1]` spanned by `x ↦ sign(x) √|x|` and
`x ↦ max 0 x`. -/
noncomputable def sqrtSignSubspace : Submodule ℝ (Set.Icc (-1 : ℝ) 1 → ℝ) :=
  Submodule.span ℝ (Set.range
    ![fun x ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|, fun x ↦ max (0 : ℝ) (x : ℝ)])

theorem sqrtSignSubspace_def :
    sqrtSignSubspace = Submodule.span ℝ (Set.range
      ![fun x : Set.Icc (-1 : ℝ) 1 ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|,
        fun x ↦ max (0 : ℝ) (x : ℝ)]) := by
  rw [sqrtSignSubspace]

/-- Finite-dimensionality of `sqrtSignSubspace`. -/
instance instFiniteDimensionalSqrtSignSubspace : FiniteDimensional ℝ sqrtSignSubspace := by
  rw [sqrtSignSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Membership of the first generator `x ↦ sign(x) √|x|` in `sqrtSignSubspace`. -/
theorem sqrtSignPhi1_mem_sqrtSignSubspace :
    (fun x : Set.Icc (-1 : ℝ) 1 ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|) ∈ sqrtSignSubspace := by
  rw [sqrtSignSubspace_def]; exact Submodule.subset_span ⟨0, rfl⟩

/-- Membership of the second generator `x ↦ max 0 x` in `sqrtSignSubspace`. -/
theorem sqrtSignPhi2_mem_sqrtSignSubspace :
    (fun x : Set.Icc (-1 : ℝ) 1 ↦ max (0 : ℝ) (x : ℝ)) ∈ sqrtSignSubspace := by
  rw [sqrtSignSubspace_def]; exact Submodule.subset_span ⟨1, rfl⟩

private lemma linearIndependent_sqrtSign : LinearIndependent ℝ
    ![fun x : Set.Icc (-1 : ℝ) 1 ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|,
      fun x ↦ max (0 : ℝ) (x : ℝ)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congr_fun hc ⟨-1, by norm_num⟩
  have h2 := congr_fun hc ⟨1, by norm_num⟩
  have hs1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (1 : ℝ) = 1 := Real.sign_one
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, abs_neg, abs_one, Real.sqrt_one, hs1, hs2,
    Pi.zero_apply] at h1 h2
  have hm1 : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
  have hm2 : max (0 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  rw [hm1] at h1; rw [hm2] at h2
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  fin_cases i <;> assumption

private noncomputable def sqrtSignBasis : Module.Basis (Fin 2) ℝ sqrtSignSubspace :=
  (Module.Basis.span linearIndependent_sqrtSign).map
    (LinearEquiv.ofEq _ _ sqrtSignSubspace_def.symm)

private lemma sqrtSignBasis_zero :
    sqrtSignBasis 0 = ⟨fun x ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|,
      sqrtSignPhi1_mem_sqrtSignSubspace⟩ := by
  apply Subtype.ext; simp [sqrtSignBasis, Module.Basis.span_apply]

private lemma sqrtSignBasis_one :
    sqrtSignBasis 1 = ⟨fun x ↦ max (0 : ℝ) (x : ℝ), sqrtSignPhi2_mem_sqrtSignSubspace⟩ := by
  apply Subtype.ext; simp [sqrtSignBasis, Module.Basis.span_apply]

@[simp, grind =]
theorem finrank_sqrtSignSubspace : Module.finrank ℝ sqrtSignSubspace = 2 := by
  rw [Module.finrank_eq_card_basis sqrtSignBasis, Fintype.card_fin]

/-- Continuity of the first generator `x ↦ Real.sign x * √|x|` on `[-1, 1]`. -/
theorem continuous_sqrtSignPhi1 :
    Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|) := by
  have h_eq : (fun x : ℝ ↦ Real.sign x * Real.sqrt |x|) =
      fun x ↦ if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x) := by
    ext x; rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim, neg_one_mul]
    · simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt,
        ite_eq_left_iff.mpr fun h ↦ (h hgt.le).elim, one_mul]
  have hcont : Continuous (fun x : ℝ ↦ Real.sign x * Real.sqrt |x|) := by
    rw [h_eq]
    refine Continuous.if_le Real.continuous_sqrt (Real.continuous_sqrt.comp continuous_neg).neg
      continuous_const continuous_id fun x hx ↦ ?_
    have : x = 0 := hx.symm; subst this; simp
  exact hcont.comp continuous_subtype_val

/-- Continuity of the second generator `x ↦ max 0 x` on `[-1, 1]`. -/
theorem continuous_sqrtSignPhi2 :
    Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ max (0 : ℝ) (x : ℝ)) :=
  continuous_const.max continuous_subtype_val

/-- Every function in `sqrtSignSubspace` is continuous on `[-1, 1]`. -/
theorem continuous_mem_sqrtSignSubspace (f : sqrtSignSubspace) :
    Continuous (f : Set.Icc (-1 : ℝ) 1 → ℝ) := by
  let c := sqrtSignBasis.repr f
  have hf_eq : (f : Set.Icc (-1 : ℝ) 1 → ℝ) = fun x : Set.Icc (-1 : ℝ) 1 ↦
      c 0 * (Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|) + c 1 * max 0 (x : ℝ) := by
    have hsum : f = c 0 • sqrtSignBasis 0 + c 1 • sqrtSignBasis 1 := by
      rw [← sqrtSignBasis.sum_repr f, Fin.sum_univ_two]
    ext x
    have hx := congr_fun (congrArg Subtype.val hsum) x
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      sqrtSignBasis_zero, sqrtSignBasis_one] at hx
    simpa using hx
  rw [hf_eq]
  exact (continuous_const.mul continuous_sqrtSignPhi1).add
    (continuous_const.mul continuous_sqrtSignPhi2)

/-- Linear functional on `sqrtSignSubspace` mapping `x ↦ sign(x) √|x|` to `1` and
`x ↦ max 0 x` to `0`. -/
noncomputable def sqrtSignFunctional : sqrtSignSubspace →ₗ[ℝ] ℝ :=
  sqrtSignBasis.constr ℝ ![1, 0]

@[simp, grind =]
theorem sqrtSignFunctional_apply_sqrtSign :
    sqrtSignFunctional ⟨fun x ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|,
      sqrtSignPhi1_mem_sqrtSignSubspace⟩ = 1 := by
  rw [← sqrtSignBasis_zero]
  change sqrtSignBasis.constr ℝ ![1, 0] (sqrtSignBasis 0) = 1
  rw [Module.Basis.constr_basis]; rfl

@[simp, grind =]
theorem sqrtSignFunctional_apply_max :
    sqrtSignFunctional ⟨fun x ↦ max (0 : ℝ) (x : ℝ), sqrtSignPhi2_mem_sqrtSignSubspace⟩ = 0 := by
  rw [← sqrtSignBasis_one]
  change sqrtSignBasis.constr ℝ ![1, 0] (sqrtSignBasis 1) = 0
  rw [Module.Basis.constr_basis]; rfl

/-- `sqrtSignFunctional` is a positive linear functional on `sqrtSignSubspace`. -/
theorem sqrtSignFunctional_isPositive : IsPositiveFunctional sqrtSignFunctional := by
  intro f hf
  let c := sqrtSignBasis.repr f
  have hf_eq : f = c 0 • sqrtSignBasis 0 + c 1 • sqrtSignBasis 1 := by
    rw [← sqrtSignBasis.sum_repr f, Fin.sum_univ_two]
  have hval : ∀ x : Set.Icc (-1 : ℝ) 1, (f : Set.Icc (-1 : ℝ) 1 → ℝ) x =
      c 0 * (Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|) + c 1 * max 0 (x : ℝ) := fun x ↦ by
    have hx := congr_fun (congrArg Subtype.val hf_eq) x
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      sqrtSignBasis_zero, sqrtSignBasis_one] at hx
    simpa using hx
  have hc0_le : c 0 ≤ 0 := by
    have hneg := hf ⟨-1, by norm_num⟩
    rw [hval ⟨-1, by norm_num⟩, Real.sign_of_neg (by norm_num)] at hneg
    simp at hneg; linarith
  have hc0_ge : 0 ≤ c 0 := nonneg_of_forall_pos_le_one fun u hu0 hu1 ↦ by
    let t : ℝ := u ^ 2
    have ht0 : 0 < t := sq_pos_of_pos hu0
    have ht1 : t ≤ 1 := by nlinarith
    have h_nn := hf ⟨t, by linarith, ht1⟩
    rw [hval ⟨t, by linarith, ht1⟩, Real.sign_of_pos ht0, abs_of_pos ht0,
      Real.sqrt_sq hu0.le, max_eq_right ht0.le, one_mul] at h_nn
    rw [show c 0 * u + c 1 * u ^ 2 = u * (c 0 + c 1 * u) by ring] at h_nn
    exact nonneg_of_mul_nonneg_right h_nn hu0
  have hL : sqrtSignFunctional f = c 0 := by
    rw [hf_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      sqrtSignBasis_zero, sqrtSignBasis_one, sqrtSignFunctional_apply_sqrtSign,
      sqrtSignFunctional_apply_max, mul_one, mul_zero, add_zero]
  linarith

/-- `sqrtSignFunctional` is not positively discretizable. -/
theorem sqrtSignFunctional_not_isPositivelyDiscretizable :
    ¬ IsPositivelyDiscretizable sqrtSignFunctional := by
  intro hdisc
  have hne : sqrtSignFunctional ≠ 0 := fun h0 ↦ by
    have h1 := sqrtSignFunctional_apply_sqrtSign; simp [h0] at h1
  obtain ⟨S, -, hS_pos, hS_ker⟩ :=
    (isPositivelyDiscretizable_iff_exists_set_real hne).mp hdisc
  let φ₁ : sqrtSignSubspace := ⟨fun x ↦ Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|,
    sqrtSignPhi1_mem_sqrtSignSubspace⟩
  let φ₂ : sqrtSignSubspace := ⟨fun x ↦ max (0 : ℝ) (x : ℝ), sqrtSignPhi2_mem_sqrtSignSubspace⟩
  have hS_nonpos : ∀ x ∈ S, (x : ℝ) ≤ 0 := fun x hx ↦ max_eq_left_iff.mp <|
    hS_ker φ₂ (LinearMap.mem_ker.mpr sqrtSignFunctional_apply_max)
      ((isSetPositiveFun_iff S _).mpr fun _ _ ↦ le_max_left _ _) x hx
  have hneg_pos : IsSetPositiveFun S ((-φ₁ : sqrtSignSubspace) : Set.Icc (-1 : ℝ) 1 → ℝ) :=
    (isSetPositiveFun_iff S _).mpr fun x hx ↦ by
      change 0 ≤ -(Real.sign (x : ℝ) * Real.sqrt |(x : ℝ)|)
      rcases eq_or_lt_of_le (hS_nonpos x hx) with hx0 | hxneg
      · simp [hx0]
      · rw [Real.sign_of_neg hxneg, neg_one_mul, neg_neg]; exact Real.sqrt_nonneg _
  have hL_neg := hS_pos (-φ₁) hneg_pos
  rw [map_neg, sqrtSignFunctional_apply_sqrtSign] at hL_neg; linarith

end PositiveDiscretizationReal

end Papers.arxiv_2511_15425
