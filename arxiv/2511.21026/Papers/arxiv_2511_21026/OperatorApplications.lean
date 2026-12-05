module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (2025-11-26), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpin
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Papers.arxiv_2511_21026.Preliminaries
public import Papers.arxiv_2511_21026.SpectralDecomposition

/-!
# `C*`-Algebra Endomorphisms, UHF Shifts, Twisted Weyl Algebra, and Numerical Setup

This module formalizes Sections 5.2, 5.4, and 8.1 of Marwa Ennaceur, *"Spectral Theory and Almost
Periodic Structures in Hom--Lie Banach Algebras"* (`arXiv:2511.21026`, 2025-11-26), under
standard Lean axioms:

1. **`C*`-algebra endomorphisms and UHF shift dynamics (§5.2, Example 5.3)**:
   - Contractivity and Hom--Lie structure of unital `*`-endomorphisms (`starAlgHom_norm_apply_le`,
     `starAlgHomCLM`, `isHomLie_starAlgHom`, `starAlgHom_comm_adTwisted`).
   - Canonical two-sided UHF `C*`-algebra `UHFAlg := CStarAlgebra.QuasiLocalSpin ℤ (Fin 2)` and
     its bilateral shift `*`-automorphisms `uhfShiftZPow` and `uhfShift` (`isHomLie_uhfShift`).
   - Exact §5.2 and Example 5.3 refutations on `CStarMatrix (Fin 2) (Fin 2) ℂ` and `UHFAlg`:
     - `not_bdd_orbit_selfAdjoint_cstarMat2`: on `CStarMatrix (Fin 2) (Fin 2) ℂ` with `α = id` and
       self-adjoint `X = diag(1, 0)`, `innerTwistedGroup id X t E_{01} = exp(t) • E_{01}`, so the
       orbit is unbounded (`main.tex:748–754`).
     - `infinite_orbit_uhfShiftZPow_elementary`: for the elementary single-site projection
       `uhfElemDiag0` (`IsSelfAdjoint`), `‖uhfShiftZPow m uhfElemDiag0 - uhfShiftZPow n
       uhfElemDiag0‖ = 1` for all `m ≠ n`, so its bilateral-shift orbit is infinite and not
       relatively compact (`main.tex:763`).
     - `uhfShift_uhfElemDiag0_ne` and `uhfShift_uhfDiagInterval_ne`: `uhfElemDiag0` and constant
       finite-interval elementary tensors `uhfDiagInterval N` on `Icc (-N : ℤ) N` are not fixed by
       `uhfShift` (`main.tex:772`).
     - `not_isCompact_orbit_uhfShift_selfAdjoint_elementary`: for self-adjoint `X = uhfElemDiag0`
       and `a₀ = uhfElemE01`, `δ(a₀) = adTwisted uhfShift X a₀` is localized at `{1}`, commutes
       with `X` (`adTwisted_uhfElemDiag0_sq_a0`), yields `T(t)(a₀) = a₀ + t • δ(a₀)` with
       `‖T(t)(a₀)‖ ≥ |t|`, and hence has unbounded, non-relatively-compact orbit
       (`main.tex:766–770`).
   - Explicit finite-dimensional witness `isCompact_orbit_mat2_diag` and `bohrSpectrum_mat2_diag` on
     `Matrix (Fin 2) (Fin 2) ℂ` with `α = id` and skew-adjoint generator `diag(i, 0)`.
2. **Twisted Weyl algebra shear dynamics (§5.4)**: CCR preservation `[p, q] = i I`
   (`weyl_twist_ccr`), twisted oscillator coordinates, non-commutation
   `[α_ε, δ_ε] ≠ 0`, and explicit polynomial differential-operator realization
   `weyl_twist_exists_witness`.
3. **Finite-dimensional numerical illustration setup (§8.1)**: diagonal unitary twist `U_N`,
   diagonal generator `X_N`, cyclic shift `S`, commutation, and exact eigenaction on matrix units.

## Source correspondence

- `main.tex`: §5.2 (ll. 734–781), §5.4 (ll. 801–870), §8.1
  (ll. 950–971).
-/

@[expose] public section

namespace Papers.arxiv_2511_21026

noncomputable section

/-! ### 1. `C*`-Algebra Endomorphisms and UHF Shift Dynamics (§5.2, Example 5.3) -/

section CStarEndomorphism

section GeneralCStar

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A]

/-- Every unital `*`-endomorphism of a unital `C*`-algebra is norm-contractive. -/
theorem starAlgHom_norm_apply_le (α : A →⋆ₐ[ℂ] A) (a : A) : ‖α a‖ ≤ ‖a‖ := by
  let : CStarAlgebra A := {}
  exact NonUnitalStarAlgHom.norm_apply_le α a

/-- View a unital `*`-endomorphism `α : A →⋆ₐ[ℂ] A` of a unital `C*`-algebra as a bounded
complex-linear operator `A →L[ℂ] A`. -/
def starAlgHomCLM (α : A →⋆ₐ[ℂ] A) : A →L[ℂ] A :=
  LinearMap.mkContinuous α.toLinearMap 1 fun a ↦ by
    rw [one_mul]; exact starAlgHom_norm_apply_le α a

@[simp, grind =]
theorem starAlgHomCLM_apply (α : A →⋆ₐ[ℂ] A) (a : A) : starAlgHomCLM α a = α a := rfl

theorem norm_starAlgHomCLM_le (α : A →⋆ₐ[ℂ] A) : ‖starAlgHomCLM α‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Any unital `*`-endomorphism `α` of a unital `C*`-algebra induces a Hom--Lie Banach algebra
structure via `[a, b]_α = α(a b - b a)`. -/
theorem isHomLie_starAlgHom (α : A →⋆ₐ[ℂ] A) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A (starAlgHomCLM α)).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul
    A (starAlgHomCLM α) (fun x y ↦ map_mul α x y)

/-- If `α X = X`, then `α` commutes with `adTwisted (starAlgHomCLM α) X`. -/
theorem starAlgHom_comm_adTwisted (α : A →⋆ₐ[ℂ] A) {X : A} (hX : α X = X) :
    (starAlgHomCLM α).comp (adTwisted (starAlgHomCLM α) X) =
      (adTwisted (starAlgHomCLM α) X).comp (starAlgHomCLM α) :=
  adTwisted_comm_twist_of_map_mul (starAlgHomCLM α) (fun x y ↦ map_mul α x y) hX

end GeneralCStar

section UHFExample

open scoped ComplexOrder

private lemma innerTwistedGroup_apply_of_adTwisted_eq_smul
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    (α : A →L[ℂ] A) (X : A) {v : A} {μ : ℂ}
    (hv : adTwisted α X v = μ • v) (t : ℝ) :
    innerTwistedGroup α X t v = Complex.exp ((t : ℂ) * μ) • v := by
  have hpow : ∀ n : ℕ, (((t : ℂ) • adTwisted α X) ^ n) v = (((t : ℂ) * μ) ^ n) • v := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, hv, smul_smul, smul_smul, pow_succ']; congr 1; ring
  let ev : (A →L[ℂ] A) →L[ℂ] A := ContinuousLinearMap.apply ℂ A v
  have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((t : ℂ) • adTwisted α X) ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • adTwisted α X)
  rw [innerTwistedGroup_apply]; change ev (NormedSpace.exp ((t : ℂ) • adTwisted α X)) = _
  rw [NormedSpace.exp_eq_tsum ℂ]; dsimp only; rw [ev.map_tsum hsum]
  have hterm : (fun n : ℕ ↦ ev ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • adTwisted α X) ^ n)) =
      fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • ((t : ℂ) * μ) ^ n) • v := by
    ext n; simp only [ev, ContinuousLinearMap.apply_apply, smul_apply, hpow n]; rw [smul_smul]; rfl
  rw [hterm, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  have hcexp := ((NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) * μ)).hasSum).smul_const v
  simpa only [NormedSpace.expSeries_apply_eq] using hcexp.tsum_eq

/-- The canonical two-sided UHF `C*`-algebra `⨂_{n ∈ ℤ} M₂(ℂ)` of type `2^∞`. -/
abbrev UHFAlg := CStarAlgebra.QuasiLocalSpin ℤ (Fin 2)

/-- The `ℤ`-action of bilateral shift `*`-automorphisms on `UHFAlg`, shifting site `i` to
`i + k`. -/
def uhfShiftZPow (k : ℤ) : UHFAlg →L[ℂ] UHFAlg :=
  starAlgHomCLM (CStarAlgebra.quasiLocalSpinMap (Equiv.addRight k).toEmbedding)

/-- Definitional unfolding of `uhfShiftZPow`. -/
theorem uhfShiftZPow_def (k : ℤ) :
    uhfShiftZPow k =
      starAlgHomCLM (CStarAlgebra.quasiLocalSpinMap (Equiv.addRight k).toEmbedding) := rfl

@[simp, grind =]
theorem uhfShiftZPow_apply (k : ℤ) (a : UHFAlg) :
    uhfShiftZPow k a = CStarAlgebra.quasiLocalSpinMap (Equiv.addRight k).toEmbedding a := rfl

theorem uhfShiftZPow_zero : uhfShiftZPow 0 = ContinuousLinearMap.id ℂ UHFAlg := by
  ext a
  have hemb : (Equiv.addRight (0 : ℤ)).toEmbedding = Function.Embedding.refl ℤ := by
    ext x; simp
  simp only [uhfShiftZPow_apply, ContinuousLinearMap.id_apply]
  rw [hemb, CStarAlgebra.quasiLocalSpinMap_id]
  rfl

theorem uhfShiftZPow_add (k m : ℤ) :
    uhfShiftZPow (k + m) = (uhfShiftZPow k).comp (uhfShiftZPow m) := by
  ext a
  have hcomp :
      ((Equiv.addRight m).toEmbedding).trans (Equiv.addRight k).toEmbedding =
        (Equiv.addRight (k + m)).toEmbedding := by
    ext x
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    omega
  simp only [ContinuousLinearMap.comp_apply, uhfShiftZPow_apply]
  rw [← StarAlgHom.comp_apply, CStarAlgebra.quasiLocalSpinMap_comp, hcomp]

/-- The bilateral shift `*`-automorphism `α` on `UHFAlg`, shifting site `i` to `i + 1`. -/
def uhfShift : UHFAlg →L[ℂ] UHFAlg := uhfShiftZPow 1

/-- Definitional unfolding of `uhfShift`. -/
theorem uhfShift_def : uhfShift = uhfShiftZPow 1 := rfl

theorem uhfShift_mul (a b : UHFAlg) : uhfShift (a * b) = uhfShift a * uhfShift b := by
  simp [uhfShift_def, uhfShiftZPow_apply]

theorem uhfShift_one : uhfShift (1 : UHFAlg) = 1 := by
  simp [uhfShift_def, uhfShiftZPow_apply]

theorem uhfShift_star (a : UHFAlg) : uhfShift (star a) = star (uhfShift a) := by
  rw [uhfShift_def, uhfShiftZPow_apply, uhfShiftZPow_apply, map_star]

theorem norm_uhfShift (a : UHFAlg) : ‖uhfShift a‖ = ‖a‖ := by
  simp [uhfShift_def, uhfShiftZPow_apply]

/-- `(UHFAlg, [·, ·]_α, α)` is a Hom--Lie Banach algebra. -/
theorem isHomLie_uhfShift :
    (HomBanachBracketAlgebra.ofBanachAlgebra UHFAlg uhfShift).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul UHFAlg uhfShift uhfShift_mul

/-- Canonical bijection between spin configurations on the singleton site `{k}` and `Fin 2`. -/
def singletonSiteConfigEquiv (k : ℤ) : (({k} : Finset ℤ) → Fin 2) ≃ Fin 2 where
  toFun σ := σ ⟨k, Finset.mem_singleton_self k⟩
  invFun s _ := s
  left_inv σ := by
    ext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  right_inv _ := rfl

private lemma cstarMatrix_reindexₐ_apply {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : CStarMatrix m m ℂ) (i j : n) :
    CStarMatrix.reindexₐ ℂ ℂ e M i j = M (e.symm i) (e.symm j) := rfl

/-- Canonical unital `*`-homomorphism embedding `CStarMatrix (Fin 2) (Fin 2) ℂ` at lattice site
`k : ℤ` into `UHFAlg`. -/
def uhfSiteEmbed (k : ℤ) : CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] UHFAlg :=
  (CStarAlgebra.quasiLocalSpinEmbed ({k} : Finset ℤ)).comp
    (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv k).symm).toStarAlgHom

theorem norm_uhfSiteEmbed (k : ℤ) (x : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ‖uhfSiteEmbed k x‖ = ‖x‖ := by
  dsimp only [uhfSiteEmbed, StarAlgHom.comp_apply]
  rw [StarAlgEquiv.toStarAlgHom_apply, CStarAlgebra.norm_quasiLocalSpinEmbed,
    StarAlgEquiv.norm_map (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv k).symm) x]

theorem uhfShiftZPow_uhfSiteEmbed (m k : ℤ) (x : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    uhfShiftZPow m (uhfSiteEmbed k x) = uhfSiteEmbed (k + m) x := by
  rw [uhfShiftZPow_apply]
  dsimp only [uhfSiteEmbed, StarAlgHom.comp_apply]
  rw [StarAlgEquiv.toStarAlgHom_apply, StarAlgEquiv.toStarAlgHom_apply,
    CStarAlgebra.quasiLocalSpinMap_embed]
  have hsub : ({k} : Finset ℤ).map (Equiv.addRight m).toEmbedding ⊆ ({k + m} : Finset ℤ) := by
    simp
  rw [← CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion hsub]
  congr 1
  apply CStarMatrix.ofMatrix.symm.injective
  ext σ τ
  rw [CStarAlgebra.ofMatrix_symm_cstarSpinInclusion, TauCeti.QuantumSpin.inclusion_apply]
  have hcond : ∀ i : ({k + m} : Finset ℤ),
      (i : ℤ) ∉ ({k} : Finset ℤ).map (Equiv.addRight m).toEmbedding → σ i = τ i := by
    intro ⟨j, hj⟩ hnot
    exfalso
    apply hnot
    simp [Finset.mem_singleton.mp hj]
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc), CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarAlgebra.cstarSpinMapRegion_apply,
    cstarMatrix_reindexₐ_apply, cstarMatrix_reindexₐ_apply, Equiv.symm_symm, Equiv.symm_symm]
  rfl

theorem uhfShift_uhfSiteEmbed (k : ℤ) (x : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    uhfShift (uhfSiteEmbed k x) = uhfSiteEmbed (k + 1) x :=
  uhfShiftZPow_uhfSiteEmbed 1 k x

theorem commute_uhfSiteEmbed {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂)
    (x y : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    Commute (uhfSiteEmbed k₁ x) (uhfSiteEmbed k₂ y) :=
  CStarAlgebra.commute_quasiLocalSpinEmbed_of_disjoint
    (Finset.disjoint_singleton.mpr hk) _ _

/-- Elementary single-site self-adjoint projection `diag(1, 0)` embedded at site `0` in `UHFAlg`. -/
def uhfElemDiag0 : UHFAlg :=
  uhfSiteEmbed 0 (CStarMatrix.ofMatrix (Matrix.diagonal ![1, 0]))

/-- Elementary single-site matrix unit `E_{01}` embedded at site `0` in `UHFAlg`. -/
def uhfElemE01 : UHFAlg :=
  uhfSiteEmbed 0 (CStarMatrix.ofMatrix (Matrix.single 0 1 1))

private lemma isSelfAdjoint_cstarMat2_diag :
    IsSelfAdjoint (CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0])) := by
  rw [isSelfAdjoint_iff]
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma cstarMat2_diag_mul_self :
    CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0]) *
        CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0]) =
      CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0]) := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem isSelfAdjoint_uhfElemDiag0 : IsSelfAdjoint uhfElemDiag0 :=
  isSelfAdjoint_cstarMat2_diag.map (uhfSiteEmbed 0)

/-- On the finite-dimensional `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` with `α = id` and
the self-adjoint generator `X = diag(1, 0)`, the inner twisted group satisfies
`T(t) E_{01} = exp(t) • E_{01}`, so the orbit `{T(t) E_{01} : t ∈ ℝ}` is unbounded
(`main.tex:748–754`). -/
theorem not_bdd_orbit_selfAdjoint_cstarMat2 :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let α := ContinuousLinearMap.id ℂ A
    let X : A := CStarMatrix.ofMatrix (Matrix.diagonal ![1, 0])
    let e01 : A := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
    IsSelfAdjoint X ∧
      (∀ t : ℝ, innerTwistedGroup α X t e01 = Complex.exp (t : ℂ) • e01) ∧
      ¬ Bornology.IsBounded (Set.range fun t : ℝ ↦ innerTwistedGroup α X t e01) := by
  dsimp only
  set A := CStarMatrix (Fin 2) (Fin 2) ℂ
  set α := ContinuousLinearMap.id ℂ A
  set X : A := CStarMatrix.ofMatrix (Matrix.diagonal ![1, 0])
  set e01 : A := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  have had : adTwisted α X e01 = (1 : ℂ) • e01 := by
    rw [one_smul, adTwisted_apply, ContinuousLinearMap.id_apply]
    apply CStarMatrix.ofMatrix.symm.injective
    change Matrix.diagonal ![(1 : ℂ), 0] * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) -
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) * Matrix.diagonal ![(1 : ℂ), 0] =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have horb : ∀ t : ℝ, innerTwistedGroup α X t e01 = Complex.exp (t : ℂ) • e01 := fun t ↦ by
    simpa using innerTwistedGroup_apply_of_adTwisted_eq_smul α X had t
  refine ⟨isSelfAdjoint_cstarMat2_diag, horb, fun hbdd ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbdd.exists_norm_le
  have he01_ge : (1 : ℝ) ≤ ‖e01‖ := by
    have h01 : (1 : ℝ) = ‖e01 0 1‖ := by simp [e01]
    rw [h01]
    exact CStarMatrix.norm_entry_le_norm
  have hle := hC (innerTwistedGroup α X (max C 0 + 1) e01) ⟨max C 0 + 1, rfl⟩
  rw [horb (max C 0 + 1), norm_smul, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  have hexp : max C 0 + 2 ≤ Real.exp (max C 0 + 1) * ‖e01‖ := by
    have h1 : max C 0 + 2 ≤ Real.exp (max C 0 + 1) := by
      linarith [Real.add_one_le_exp (max C 0 + 1)]
    exact h1.trans (le_mul_of_one_le_right (Real.exp_pos _).le he01_ge)
  linarith [le_max_left C 0]

/-- Distinct bilateral shifts of the elementary projection `uhfElemDiag0` are at unit norm
distance `‖uhfShiftZPow m uhfElemDiag0 - uhfShiftZPow n uhfElemDiag0‖ = 1` for all `m ≠ n`. -/
theorem norm_uhfShiftZPow_uhfElemDiag0_sub {m n : ℤ} (hmn : m ≠ n) :
    ‖uhfShiftZPow m uhfElemDiag0 - uhfShiftZPow n uhfElemDiag0‖ = 1 := by
  let P : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.diagonal ![1, 0])
  have hm : uhfShiftZPow m uhfElemDiag0 = uhfSiteEmbed m P := by
    simpa [uhfElemDiag0, P] using uhfShiftZPow_uhfSiteEmbed m 0 P
  have hn : uhfShiftZPow n uhfElemDiag0 = uhfSiteEmbed n P := by
    simpa [uhfElemDiag0, P] using uhfShiftZPow_uhfSiteEmbed n 0 P
  rw [hm, hn]
  set a := uhfSiteEmbed m P
  set b := uhfSiteEmbed n P
  set d := a - b
  have hastar : star a = a := (isSelfAdjoint_cstarMat2_diag.map (uhfSiteEmbed m)).star_eq
  have hbstar : star b = b := (isSelfAdjoint_cstarMat2_diag.map (uhfSiteEmbed n)).star_eq
  have hamul : a * a = a := by
    dsimp only [a]; rw [← map_mul, cstarMat2_diag_mul_self]
  have hbmul : b * b = b := by
    dsimp only [b]; rw [← map_mul, cstarMat2_diag_mul_self]
  have hab : a * b = b * a := (commute_uhfSiteEmbed hmn P P).eq
  have hdstar : star d = d := by rw [star_sub, hastar, hbstar]
  have hd3 : d * d * d = d := by
    have hd2 : d * d = a - b * a - b * a + b := by
      calc (a - b) * (a - b)
          = a * a - a * b - b * a + b * b := by
              simp only [mul_sub, sub_mul]; abel
        _ = a - b * a - b * a + b := by rw [hamul, hbmul, hab]
    calc (d * d) * d
        = (a - b * a - b * a + b) * (a - b) := by rw [hd2]
      _ = a * a - a * b - (b * a) * a + (b * a) * b - (b * a) * a + (b * a) * b +
            b * a - b * b := by
          simp only [mul_sub, sub_mul, add_mul]; abel
      _ = a - b * a - b * a + b * a - b * a + b * a + b * a - b := by
          have hbaa : (b * a) * a = b * a := by rw [mul_assoc, hamul]
          have hbab : (b * a) * b = b * a := by rw [← hab, mul_assoc, hbmul, hab]
          rw [hamul, hbmul, hab, hbaa, hbab]
      _ = a - b := by abel
  set q := d * d
  have hqstar : star q = q := by rw [star_mul, hdstar]
  have hqmul : q * q = q := by
    calc (d * d) * (d * d) = (d * d * d) * d := by simp only [mul_assoc]
      _ = d * d := by rw [hd3]
  have hqnorm : ‖q‖ * ‖q‖ = ‖q‖ := by
    calc ‖q‖ * ‖q‖ = ‖star q * q‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖q‖ := by rw [hqstar, hqmul]
  have hdnorm : ‖d‖ * ‖d‖ = ‖q‖ := by
    calc ‖d‖ * ‖d‖ = ‖star d * d‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖q‖ := by rw [hdstar]
  have hd_ne : d ≠ 0 := by
    let Λ : Finset ℤ := {m, n}
    have hmΛ : ({m} : Finset ℤ) ⊆ Λ := by simp [Λ]
    have hnΛ : ({n} : Finset ℤ) ⊆ Λ := by simp [Λ]
    let M : CStarMatrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
      CStarAlgebra.cstarSpinInclusion hmΛ
        (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv m).symm P) -
      CStarAlgebra.cstarSpinInclusion hnΛ
        (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv n).symm P)
    have hd_eq : d = CStarAlgebra.quasiLocalSpinEmbed Λ M := by
      dsimp only [d, a, b, uhfSiteEmbed, M, StarAlgHom.comp_apply]
      rw [StarAlgEquiv.toStarAlgHom_apply, StarAlgEquiv.toStarAlgHom_apply, map_sub,
        CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion hmΛ,
        CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion hnΛ]
    intro hd0
    rw [hd_eq, ← map_zero (CStarAlgebra.quasiLocalSpinEmbed Λ)] at hd0
    have hM0 : M = 0 := CStarAlgebra.quasiLocalSpinEmbed_injective Λ hd0
    let σ : Λ → Fin 2 := fun k ↦ if k.1 = m then 0 else 1
    have hentry := congrArg (fun N : CStarMatrix (Λ → Fin 2) (Λ → Fin 2) ℂ ↦ N σ σ) hM0
    simp only [M, CStarMatrix.sub_apply, CStarMatrix.zero_apply, sub_eq_zero] at hentry
    have hm_entry :
        CStarAlgebra.cstarSpinInclusion hmΛ
          (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv m).symm P) σ σ = 1 := by
      rw [CStarAlgebra.cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
        TauCeti.QuantumSpin.inclusion_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ ↦ rfl) h),
        CStarMatrix.ofMatrix_symm_apply, cstarMatrix_reindexₐ_apply, Equiv.symm_symm]
      have hσm :
          singletonSiteConfigEquiv m (Finset.restrict₂ (π := fun _ ↦ Fin 2) hmΛ σ) = 0 := by
        change σ ⟨m, hmΛ (Finset.mem_singleton_self m)⟩ = 0
        simp [σ]
      rw [hσm]
      simp [P]
    have hn_entry :
        CStarAlgebra.cstarSpinInclusion hnΛ
          (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv n).symm P) σ σ = 0 := by
      rw [CStarAlgebra.cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
        TauCeti.QuantumSpin.inclusion_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ ↦ rfl) h),
        CStarMatrix.ofMatrix_symm_apply, cstarMatrix_reindexₐ_apply, Equiv.symm_symm]
      have hσn :
          singletonSiteConfigEquiv n (Finset.restrict₂ (π := fun _ ↦ Fin 2) hnΛ σ) = 1 := by
        change σ ⟨n, hnΛ (Finset.mem_singleton_self n)⟩ = 1
        simp [σ, hmn.symm]
      rw [hσn]
      simp [P]
    rw [hm_entry, hn_entry] at hentry
    exact one_ne_zero hentry
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hq_ne : ‖q‖ ≠ 0 := by rw [← hdnorm]; positivity
  have hq_one : ‖q‖ = 1 := mul_left_cancel₀ hq_ne (by simpa using hqnorm)
  nlinarith [hdnorm, hq_one]

/-- For the elementary projection `uhfElemDiag0`, the bilateral-shift orbit
`{uhfShiftZPow n uhfElemDiag0 : n ∈ ℤ}` is infinite and not relatively compact
(`main.tex:763`). -/
theorem infinite_orbit_uhfShiftZPow_elementary :
    IsSelfAdjoint uhfElemDiag0 ∧
      (Set.range fun n : ℤ ↦ uhfShiftZPow n uhfElemDiag0).Infinite ∧
      ¬ IsCompact (closure (Set.range fun n : ℤ ↦ uhfShiftZPow n uhfElemDiag0)) := by
  refine ⟨isSelfAdjoint_uhfElemDiag0, ?_, ?_⟩
  · refine Set.infinite_range_of_injective fun m n heq ↦ ?_
    by_contra hmn
    have h1 := norm_uhfShiftZPow_uhfElemDiag0_sub hmn
    rw [heq, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  · intro hcomp
    let f : ℤ → UHFAlg := fun n ↦ uhfShiftZPow n uhfElemDiag0
    have htb : TotallyBounded (Set.range f) := hcomp.totallyBounded.subset subset_closure
    obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
    have hball : ∀ n : ℤ, ∃ y ∈ t, f n ∈ Metric.ball y (1 / 2) := fun n ↦ by
      have hmem := ht (Set.mem_range_self n)
      simpa only [Set.mem_iUnion, exists_prop] using hmem
    have : Finite t := ht_fin.to_subtype
    let g : ℤ → t := fun n ↦ ⟨(hball n).choose, (hball n).choose_spec.1⟩
    obtain ⟨m, n, hmn, hgn⟩ := Finite.exists_ne_map_eq_of_infinite g
    set y := (g m).1
    have hm_ball : f m ∈ Metric.ball y (1 / 2) := (hball m).choose_spec.2
    have hn_ball : f n ∈ Metric.ball y (1 / 2) := by
      have h := (hball n).choose_spec.2
      rwa [show (hball n).choose = y from congrArg Subtype.val hgn.symm] at h
    have hdist : dist (f m) (f n) < 1 := by
      calc dist (f m) (f n)
          ≤ dist (f m) y + dist (f n) y := dist_triangle_right (f m) (f n) y
        _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hm_ball) (Metric.mem_ball.mp hn_ball)
        _ = 1 := by norm_num
    rw [dist_eq_norm] at hdist
    linarith [norm_uhfShiftZPow_uhfElemDiag0_sub hmn]

/-- The elementary single-site projection `uhfElemDiag0` is not fixed by `uhfShift`. -/
theorem uhfShift_uhfElemDiag0_ne : uhfShift uhfElemDiag0 ≠ uhfElemDiag0 := by
  intro heq
  have h1 := norm_uhfShiftZPow_uhfElemDiag0_sub (show (1 : ℤ) ≠ 0 by omega)
  rw [uhfShiftZPow_zero, ContinuousLinearMap.id_apply, ← uhfShift_def, heq, sub_self, norm_zero]
    at h1
  exact zero_ne_one h1

/-- Constant-entry finite-support elementary tensor `⨂_{k ∈ Λ} B` in `UHFAlg`, acting as `B` at
every site `k ∈ Λ` and as the identity matrix `I` outside `Λ`. -/
def uhfConstTensor (Λ : Finset ℤ) (B : Matrix (Fin 2) (Fin 2) ℂ) : UHFAlg :=
  CStarAlgebra.quasiLocalSpinEmbed Λ
    (CStarMatrix.ofMatrix (Matrix.of fun σ τ : Λ → Fin 2 ↦ ∏ k : Λ, B (σ k) (τ k)))

/-- Constant-entry finite-support elementary tensor on `Icc (-N : ℤ) N` with `diag(1, 0)` at
each site (`main.tex:772`). -/
def uhfDiagInterval (N : ℕ) : UHFAlg :=
  uhfConstTensor (Finset.Icc (-N : ℤ) N) (Matrix.diagonal ![1, 0])

/-- Every constant-entry finite-support elementary tensor `uhfDiagInterval N` (`N : ℕ`) is
self-adjoint. -/
theorem isSelfAdjoint_uhfDiagInterval (N : ℕ) : IsSelfAdjoint (uhfDiagInterval N) := by
  dsimp only [uhfDiagInterval, uhfConstTensor]
  refine IsSelfAdjoint.map (CStarAlgebra.quasiLocalSpinEmbed _) ?_
  rw [isSelfAdjoint_iff]
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply]
  ext σ τ
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  generalize ha : τ k = a
  generalize hb : σ k = b
  fin_cases a <;> fin_cases b <;> simp

/-- For every `N : ℕ`, the constant-entry finite-support elementary tensor `uhfDiagInterval N` on
`Icc (-N : ℤ) N` with `diag(1, 0)` at each site is NOT fixed by `uhfShift` (refuting
`main.tex:772`). -/
theorem uhfShift_uhfDiagInterval_ne (N : ℕ) : uhfShift (uhfDiagInterval N) ≠ uhfDiagInterval N := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let Λ : Finset ℤ := Finset.Icc (-N : ℤ) N
  let Ω : Finset ℤ := Finset.Icc (-N : ℤ) (N + 1)
  let f : ℤ ↪ ℤ := (Equiv.addRight (1 : ℤ)).toEmbedding
  have hΛ : Λ ⊆ Ω := Finset.Icc_subset_Icc_right (by omega)
  have hΛ' : Λ.map f ⊆ Ω := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_Icc] at hk ⊢
    change -↑N ≤ k + 1 ∧ k + 1 ≤ ↑N + 1
    omega
  let M₁ : CStarMatrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun σ τ : Λ → Fin 2 ↦ ∏ k : Λ, P (σ k) (τ k))
  let M₂ : CStarMatrix (Λ.map f → Fin 2) (Λ.map f → Fin 2) ℂ :=
    CStarAlgebra.cstarSpinMapRegion f Λ M₁
  have hLHS : uhfShift (uhfDiagInterval N) =
      CStarAlgebra.quasiLocalSpinEmbed Ω (CStarAlgebra.cstarSpinInclusion hΛ' M₂) := by
    change uhfShiftZPow 1 (CStarAlgebra.quasiLocalSpinEmbed Λ M₁) = _
    rw [uhfShiftZPow_apply, CStarAlgebra.quasiLocalSpinMap_embed,
      CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion hΛ']
  have hRHS : uhfDiagInterval N =
      CStarAlgebra.quasiLocalSpinEmbed Ω (CStarAlgebra.cstarSpinInclusion hΛ M₁) := by
    change CStarAlgebra.quasiLocalSpinEmbed Λ M₁ = _
    rw [CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion hΛ]
  intro heq
  rw [hLHS, hRHS] at heq
  have hMat : CStarAlgebra.cstarSpinInclusion hΛ' M₂ = CStarAlgebra.cstarSpinInclusion hΛ M₁ :=
    CStarAlgebra.quasiLocalSpinEmbed_injective Ω heq
  let σ : Ω → Fin 2 := fun j ↦ if j.1 = (N : ℤ) + 1 then 1 else 0
  have hval := congrArg (fun X : CStarMatrix (Ω → Fin 2) (Ω → Fin 2) ℂ ↦ X σ σ) hMat
  have h1 : CStarAlgebra.cstarSpinInclusion hΛ M₁ σ σ = 1 := by
    rw [CStarAlgebra.cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
      TauCeti.QuantumSpin.inclusion_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ ↦ rfl) h)]
    simp only [M₁, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hk_ne : (k : ℤ) ≠ (N : ℤ) + 1 := by
      have hk := (Finset.mem_Icc.mp k.2).2
      omega
    have hσk : σ ⟨k.1, hΛ k.2⟩ = 0 := by simp [σ, hk_ne]
    simp [P, hσk]
  have h2 : CStarAlgebra.cstarSpinInclusion hΛ' M₂ σ σ = 0 := by
    rw [CStarAlgebra.cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
      TauCeti.QuantumSpin.inclusion_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ ↦ rfl) h)]
    simp only [CStarMatrix.ofMatrix_symm_apply, M₂, CStarAlgebra.cstarSpinMapRegion_apply, M₁,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    have hN_mem : (N : ℤ) ∈ Λ := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨(N : ℤ), hN_mem⟩ : Λ)) ?_
    have hσN :
        Finset.restrict₂ (π := fun _ ↦ Fin 2) hΛ' σ
          ⟨f (N : ℤ), Finset.mem_map_of_mem f hN_mem⟩ = 1 := by
      change (if (N : ℤ) + 1 = (N : ℤ) + 1 then (1 : Fin 2) else 0) = 1
      simp
    rw [hσN]
    simp [P]
  rw [h1, h2] at hval
  exact zero_ne_one hval

/-- For `X = uhfElemDiag0` and `a₀ = uhfElemE01`, `adTwisted uhfShift X a₀` is supported at site
`{1}`. -/
theorem adTwisted_uhfElemDiag0_a0 :
    adTwisted uhfShift uhfElemDiag0 uhfElemE01 =
      uhfSiteEmbed 1 (CStarMatrix.ofMatrix (Matrix.single 0 1 1)) := by
  rw [adTwisted_apply]
  have hcomm :
      CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0]) *
          CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) -
        CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) *
          CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0]) =
      CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
    apply CStarMatrix.ofMatrix.symm.injective
    change Matrix.diagonal ![(1 : ℂ), 0] * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) -
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) * Matrix.diagonal ![(1 : ℂ), 0] =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsub : uhfElemDiag0 * uhfElemE01 - uhfElemE01 * uhfElemDiag0 = uhfElemE01 := by
    dsimp only [uhfElemDiag0, uhfElemE01]
    rw [← map_mul (uhfSiteEmbed 0), ← map_mul (uhfSiteEmbed 0), ← map_sub (uhfSiteEmbed 0),
      hcomm]
  rw [hsub]
  simpa [uhfElemE01] using uhfShift_uhfSiteEmbed 0 (CStarMatrix.ofMatrix (Matrix.single 0 1 1))

/-- Because `adTwisted uhfShift uhfElemDiag0 uhfElemE01` is supported at `{1}` and `uhfElemDiag0`
is supported at `{0}`, they commute, so `δ²(a₀) = 0`. -/
theorem adTwisted_uhfElemDiag0_sq_a0 :
    adTwisted uhfShift uhfElemDiag0 (adTwisted uhfShift uhfElemDiag0 uhfElemE01) = 0 := by
  rw [adTwisted_uhfElemDiag0_a0, adTwisted_apply]
  have hcomm :
      uhfElemDiag0 * uhfSiteEmbed 1 (CStarMatrix.ofMatrix (Matrix.single 0 1 1)) =
        uhfSiteEmbed 1 (CStarMatrix.ofMatrix (Matrix.single 0 1 1)) * uhfElemDiag0 :=
    (commute_uhfSiteEmbed (show (0 : ℤ) ≠ 1 by omega) _ _).eq
  rw [hcomm, sub_self, map_zero]

/-- Explicit flow formula `T(t)(a₀) = a₀ + t • δ(a₀)` for `X = uhfElemDiag0` and
`a₀ = uhfElemE01`. -/
theorem innerTwistedGroup_uhfShift_uhfElemDiag0_a0 (t : ℝ) :
    innerTwistedGroup uhfShift uhfElemDiag0 t uhfElemE01 =
      uhfElemE01 + (t : ℂ) • adTwisted uhfShift uhfElemDiag0 uhfElemE01 := by
  set δ := adTwisted uhfShift uhfElemDiag0
  have hpow_zero : ∀ m : ℕ, 2 ≤ m → (((t : ℂ) • δ) ^ m) uhfElemE01 = 0 := by
    intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h2 : (((t : ℂ) • δ) ^ 2) uhfElemE01 = 0 := by
      rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      change (t : ℂ) • δ (((t : ℂ) • δ) uhfElemE01) = 0
      rw [smul_apply, map_smul, smul_smul, adTwisted_uhfElemDiag0_sq_a0, smul_zero]
    rw [add_comm, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      h2, map_zero]
  let ev : (UHFAlg →L[ℂ] UHFAlg) →L[ℂ] UHFAlg := ContinuousLinearMap.apply ℂ UHFAlg uhfElemE01
  have hsum : Summable (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • ((t : ℂ) • δ) ^ m) := by
    simpa only [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • δ)
  have hsum_ev : Summable (fun m : ℕ ↦ ev ((m.factorial : ℂ)⁻¹ • ((t : ℂ) • δ) ^ m)) :=
    hsum.map ev ev.continuous
  rw [innerTwistedGroup_apply]; change ev (NormedSpace.exp ((t : ℂ) • δ)) = _
  rw [NormedSpace.exp_eq_tsum ℂ, ev.map_tsum hsum, hsum_ev.tsum_eq_zero_add, tsum_eq_single 0]
  · simp only [ev, ContinuousLinearMap.apply_apply, smul_apply, pow_zero, one_smul,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_apply_eq_self, zero_add, pow_one,
      Nat.factorial_one]
  · intro m hm
    simp only [ev, ContinuousLinearMap.apply_apply, smul_apply, hpow_zero (m + 1) (by omega),
      smul_zero]

/-- Linear lower bound `|t| ≤ ‖T(t)(a₀)‖` for `X = uhfElemDiag0` and `a₀ = uhfElemE01`. -/
theorem norm_innerTwistedGroup_uhfShift_uhfElemDiag0_a0_ge (t : ℝ) :
    |t| ≤ ‖innerTwistedGroup uhfShift uhfElemDiag0 t uhfElemE01‖ := by
  rw [innerTwistedGroup_uhfShift_uhfElemDiag0_a0 t, adTwisted_uhfElemDiag0_a0]
  let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  let Λ : Finset ℤ := {0, 1}
  have h0 : ({0} : Finset ℤ) ⊆ Λ := by simp [Λ]
  have h1 : ({1} : Finset ℤ) ⊆ Λ := by simp [Λ]
  let M : CStarMatrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
    CStarAlgebra.cstarSpinInclusion h0
      (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv 0).symm E01) +
    (t : ℂ) • CStarAlgebra.cstarSpinInclusion h1
      (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv 1).symm E01)
  have heq : uhfElemE01 + (t : ℂ) • uhfSiteEmbed 1 E01 =
      CStarAlgebra.quasiLocalSpinEmbed Λ M := by
    dsimp only [uhfElemE01, uhfSiteEmbed, M, E01, StarAlgHom.comp_apply]
    rw [StarAlgEquiv.toStarAlgHom_apply, StarAlgEquiv.toStarAlgHom_apply, map_add, map_smul,
      CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion h0,
      CStarAlgebra.quasiLocalSpinEmbed_cstarSpinInclusion h1]
  rw [heq, CStarAlgebra.norm_quasiLocalSpinEmbed]
  let σ : Λ → Fin 2 := fun _ ↦ 0
  let τ : Λ → Fin 2 := fun k ↦ if k.1 = 0 then 0 else 1
  have hm0 :
      CStarAlgebra.cstarSpinInclusion h0
        (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv 0).symm E01) σ τ = 0 := by
    rw [CStarAlgebra.cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
      TauCeti.QuantumSpin.inclusion_apply]
    have hnot : ¬ ∀ i : Λ, (i : ℤ) ∉ ({0} : Finset ℤ) → σ i = τ i := by
      intro hall
      have h01 := hall ⟨1, h1 (Finset.mem_singleton_self 1)⟩ (by simp)
      simp [σ, τ] at h01
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
  have hm1 :
      CStarAlgebra.cstarSpinInclusion h1
        (CStarMatrix.reindexₐ ℂ ℂ (singletonSiteConfigEquiv 1).symm E01) σ τ = 1 := by
    rw [CStarAlgebra.cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
      TauCeti.QuantumSpin.inclusion_apply]
    have hagree : ∀ i : Λ, (i : ℤ) ∉ ({1} : Finset ℤ) → σ i = τ i := by
      intro i hi
      rcases Finset.mem_insert.mp (show (i : ℤ) ∈ insert (0 : ℤ) {1} from i.2) with hi0 | hi1
      · simp [σ, τ, hi0]
      · exact False.elim (hi (Finset.mem_singleton.mpr (Finset.mem_singleton.mp hi1)))
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hagree h), CStarMatrix.ofMatrix_symm_apply,
      cstarMatrix_reindexₐ_apply, Equiv.symm_symm]
    have hσ1 :
        singletonSiteConfigEquiv 1 (Finset.restrict₂ (π := fun _ ↦ Fin 2) h1 σ) = 0 := rfl
    have hτ1 :
        singletonSiteConfigEquiv 1 (Finset.restrict₂ (π := fun _ ↦ Fin 2) h1 τ) = 1 := by
      change τ ⟨1, h1 (Finset.mem_singleton_self 1)⟩ = 1
      simp [τ]
    rw [hσ1, hτ1]
    simp [E01]
  have hentry : M σ τ = (t : ℂ) := by
    dsimp only [M]
    rw [CStarMatrix.add_apply, CStarMatrix.smul_apply, hm0, hm1, zero_add, smul_eq_mul, mul_one]
  have h1 : |t| ≤ ‖M σ τ‖ := by
    rw [hentry, Complex.norm_real, Real.norm_eq_abs]
  exact h1.trans CStarMatrix.norm_entry_le_norm

/-- For the self-adjoint elementary projection `X = uhfElemDiag0` and `a₀ = uhfElemE01`, the orbit
`{T(t) a₀ : t ∈ ℝ}` grows linearly in `|t|` (`‖T(t) a₀‖ ≥ |t|`) and is therefore unbounded and not
relatively compact (refuting `main.tex:766–770`). -/
theorem not_isCompact_orbit_uhfShift_selfAdjoint_elementary :
    ¬ Bornology.IsBounded
        (Set.range fun t : ℝ ↦ innerTwistedGroup uhfShift uhfElemDiag0 t uhfElemE01) ∧
      ¬ IsCompact
        (closure (Set.range fun t : ℝ ↦ innerTwistedGroup uhfShift uhfElemDiag0 t uhfElemE01)) := by
  have hnotbdd :
      ¬ Bornology.IsBounded
        (Set.range fun t : ℝ ↦ innerTwistedGroup uhfShift uhfElemDiag0 t uhfElemE01) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    have hle := hM (innerTwistedGroup uhfShift uhfElemDiag0 (max M 0 + 1) uhfElemE01)
      ⟨max M 0 + 1, rfl⟩
    have hge := norm_innerTwistedGroup_uhfShift_uhfElemDiag0_a0_ge (max M 0 + 1)
    have habs : |max M 0 + 1| = max M 0 + 1 := abs_of_pos (by positivity)
    linarith [le_max_left M 0]
  exact ⟨hnotbdd, fun hcomp ↦ hnotbdd (hcomp.isBounded.subset subset_closure)⟩

section Mat2Witness

open scoped Matrix.Norms.L2Operator

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private def mat2E (i j : Fin 2) : Mat2 := Matrix.single i j 1

private lemma mat2_decomp (A : Mat2) :
    A = A 0 0 • mat2E 0 0 + A 1 1 • mat2E 1 1 + A 0 1 • mat2E 0 1 + A 1 0 • mat2E 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E]

private lemma mat2_diag_ad_00 :
    adTwisted (ContinuousLinearMap.id ℂ Mat2) (Matrix.diagonal ![Complex.I, 0]) (mat2E 0 0) =
      (0 : ℂ) • mat2E 0 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [mat2E, adTwisted_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_diag_ad_11 :
    adTwisted (ContinuousLinearMap.id ℂ Mat2) (Matrix.diagonal ![Complex.I, 0]) (mat2E 1 1) =
      (0 : ℂ) • mat2E 1 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [mat2E, adTwisted_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_diag_ad_01 :
    adTwisted (ContinuousLinearMap.id ℂ Mat2) (Matrix.diagonal ![Complex.I, 0]) (mat2E 0 1) =
      Complex.I • mat2E 0 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [mat2E, adTwisted_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_diag_ad_10 :
    adTwisted (ContinuousLinearMap.id ℂ Mat2) (Matrix.diagonal ![Complex.I, 0]) (mat2E 1 0) =
      (-Complex.I) • mat2E 1 0 := by
  refine neg_inj.mp ?_; rw [← neg_smul, neg_neg]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [mat2E, adTwisted_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit finite-dimensional witness on `Matrix (Fin 2) (Fin 2) ℂ` with `α = id` and
skew-adjoint generator `X = diag(i, 0)` (`X^* = -X`): every orbit `{T(t) A : t ∈ ℝ}` is bounded
and hence has compact closure. -/
theorem isCompact_orbit_mat2_diag (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
        (Matrix.diagonal ![Complex.I, 0]) t A)) := by
  set α2 := ContinuousLinearMap.id ℂ Mat2
  set X2 : Mat2 := Matrix.diagonal ![Complex.I, 0]
  have hsmul : ∀ (t : ℝ) (c : ℂ) (B : Mat2),
      innerTwistedGroup α2 X2 t (c • B) = c • innerTwistedGroup α2 X2 t B := fun t c B ↦ by
    rw [innerTwistedGroup_apply, innerTwistedGroup_apply, map_smul]
  have hbound : ∀ t : ℝ, ‖innerTwistedGroup α2 X2 t A‖ ≤
      ‖A 0 0 • mat2E 0 0‖ + ‖A 1 1 • mat2E 1 1‖ + ‖A 0 1 • mat2E 0 1‖ + ‖A 1 0 • mat2E 1 0‖ := by
    intro t
    have hform : innerTwistedGroup α2 X2 t A =
        A 0 0 • mat2E 0 0 + A 1 1 • mat2E 1 1 +
          (Complex.exp ((t : ℂ) * Complex.I) * A 0 1) • mat2E 0 1 +
          (Complex.exp ((t : ℂ) * (-Complex.I)) * A 1 0) • mat2E 1 0 := by
      conv_lhs => rw [mat2_decomp A]
      simp only [map_add, hsmul]
      rw [innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_00 t,
        innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_11 t,
        innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_01 t,
        innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_10 t]
      simp [smul_smul, mul_comm]
    rw [hform]
    have hn1 : ‖(Complex.exp ((t : ℂ) * Complex.I) * A 0 1) • mat2E 0 1‖ = ‖A 0 1 • mat2E 0 1‖ := by
      rw [norm_smul, norm_mul, Complex.norm_exp]; simp [norm_smul]
    have hn2 : ‖(Complex.exp ((t : ℂ) * (-Complex.I)) * A 1 0) • mat2E 1 0‖ =
        ‖A 1 0 • mat2E 1 0‖ := by
      rw [norm_smul, norm_mul, Complex.norm_exp]; simp [norm_smul]
    calc ‖_‖ ≤ ‖A 0 0 • mat2E 0 0 + A 1 1 • mat2E 1 1 +
          (Complex.exp ((t : ℂ) * Complex.I) * A 0 1) • mat2E 0 1‖ +
          ‖(Complex.exp ((t : ℂ) * (-Complex.I)) * A 1 0) • mat2E 1 0‖ := norm_add_le _ _
      _ ≤ (‖A 0 0 • mat2E 0 0 + A 1 1 • mat2E 1 1‖ +
          ‖(Complex.exp ((t : ℂ) * Complex.I) * A 0 1) • mat2E 0 1‖) +
          ‖A 1 0 • mat2E 1 0‖ := add_le_add (norm_add_le _ _) (le_of_eq hn2)
      _ ≤ (‖A 0 0 • mat2E 0 0‖ + ‖A 1 1 • mat2E 1 1‖ + ‖A 0 1 • mat2E 0 1‖) +
          ‖A 1 0 • mat2E 1 0‖ :=
          add_le_add (add_le_add (norm_add_le _ _) (le_of_eq hn1)) le_rfl
  have : ProperSpace Mat2 := FiniteDimensional.proper ℂ Mat2
  exact (isBounded_iff_forall_norm_le.mpr
    ⟨_, by rintro _ ⟨t, rfl⟩; exact hbound t⟩).isCompact_closure

/-- Non-vacuous Bohr spectrum on `Matrix (Fin 2) (Fin 2) ℂ` with `α = id` and skew-adjoint
`X = diag(i, 0)`: `bohrSpectrum = {0, i, -i}` (Example 5.3). -/
theorem bohrSpectrum_mat2_diag :
    bohrSpectrum (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (Matrix.diagonal ![Complex.I, 0]) isCompact_orbit_mat2_diag =
      ({0, Complex.I, -Complex.I} : Set ℂ) := by
  set α2 := ContinuousLinearMap.id ℂ Mat2
  set X2 : Mat2 := Matrix.diagonal ![Complex.I, 0]
  have hproj : ∀ (η : ℝ) (v : Mat2),
      (∀ t : ℝ, innerTwistedGroup α2 X2 t v = Complex.exp ((η : ℂ) * Complex.I * t) • v) →
      bohrCoeff α2 X2 isCompact_orbit_mat2_diag η v = v := fun η v hv ↦ by
    rw [bohrCoeff_def]
    exact ((innerTwistedGroup α2 X2).bohrProj_apply_eq_self_iff
      (isComplexLinear_innerTwistedGroup α2 X2) isCompact_orbit_mat2_diag η v).mpr hv
  have hp00 : bohrCoeff α2 X2 isCompact_orbit_mat2_diag 0 (mat2E 0 0) = mat2E 0 0 :=
    hproj 0 _ fun t ↦ by
      simpa using innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_00 t
  have hp11 : bohrCoeff α2 X2 isCompact_orbit_mat2_diag 0 (mat2E 1 1) = mat2E 1 1 :=
    hproj 0 _ fun t ↦ by
      simpa using innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_11 t
  have hp01 : bohrCoeff α2 X2 isCompact_orbit_mat2_diag 1 (mat2E 0 1) = mat2E 0 1 :=
    hproj 1 _ fun t ↦ by
      simpa [mul_comm] using innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_01 t
  have hp10 : bohrCoeff α2 X2 isCompact_orbit_mat2_diag (-1) (mat2E 1 0) = mat2E 1 0 :=
    hproj (-1) _ fun t ↦ by
      have h := innerTwistedGroup_apply_of_adTwisted_eq_smul α2 X2 mat2_diag_ad_10 t
      have harg : (t : ℂ) * (-Complex.I) = ((-1 : ℝ) : ℂ) * Complex.I * (t : ℂ) := by
        push_cast; ring
      simpa [harg] using h
  ext lam; simp only [mem_bohrSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, rfl, hne⟩
    by_cases h0 : ω = 0
    · simp [h0]
    · by_cases h1 : ω = 1
      · simp [h1]
      · by_cases hm1 : ω = -1
        · simp [hm1]
        · exfalso; apply hne; refine ContinuousLinearMap.ext fun A ↦ ?_
          have hz : ∀ {η : ℝ} {v : Mat2},
              bohrCoeff α2 X2 isCompact_orbit_mat2_diag η v = v → ω ≠ η →
              bohrCoeff α2 X2 isCompact_orbit_mat2_diag ω v = 0 := fun hv hne' ↦ by
            rw [← hv, bohrCoeff_def, bohrCoeff_def]
            exact (innerTwistedGroup α2 X2).bohrProj_bohrProj_eq_zero
              (isComplexLinear_innerTwistedGroup α2 X2) isCompact_orbit_mat2_diag hne' _
          dsimp only [α2, X2] at hz hp00 hp11 hp01 hp10
          rw [zero_apply]; conv_lhs => rw [mat2_decomp A]
          simp only [map_add, map_smul, hz hp00 h0, hz hp11 h0, hz hp01 h1, hz hp10 hm1,
            smul_zero, add_zero]
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, by simp, fun hz ↦ ?_⟩; rw [hz, zero_apply] at hp00
      have h := congrArg (fun M : Mat2 ↦ M 0 0) hp00; simp [mat2E] at h
    · refine ⟨1, by simp, fun hz ↦ ?_⟩; rw [hz, zero_apply] at hp01
      have h := congrArg (fun M : Mat2 ↦ M 0 1) hp01; simp [mat2E] at h
    · refine ⟨-1, by simp, fun hz ↦ ?_⟩; rw [hz, zero_apply] at hp10
      have h := congrArg (fun M : Mat2 ↦ M 1 0) hp10; simp [mat2E] at h

end Mat2Witness

end UHFExample

end CStarEndomorphism

/-! ### 2. Twisted Weyl Algebra Shear Dynamics (§5.4) -/

section TwistedWeyl

section AbstractWeyl

variable {W : Type*} [Ring W] [Algebra ℂ W]

/-- The algebraic inner `α_ε`-twisted derivation `δ_ε(a) = α_ε(X a - a X)` on a complex
associative algebra. -/
def weylTwistedDeriv (α_ε : W →ₐ[ℂ] W) (X a : W) : W := α_ε (X * a - a * X)

theorem weylTwistedDeriv_def (α_ε : W →ₐ[ℂ] W) (X : W) :
    weylTwistedDeriv α_ε X = fun a ↦ α_ε (X * a - a * X) := rfl

@[simp, grind =]
theorem weylTwistedDeriv_apply (α_ε : W →ₐ[ℂ] W) (X a : W) :
    weylTwistedDeriv α_ε X a = α_ε (X * a - a * X) := rfl

/-- The phase-space shear `α_ε(p) = p`, `α_ε(q) = q + ε • p` preserves the canonical commutation
relation `p * q - q * p = Complex.I • 1`. -/
theorem weyl_twist_ccr {p q : W} (hpq : p * q - q * p = Complex.I • (1 : W))
    (α_ε : W →ₐ[ℂ] W) : α_ε (p * q - q * p) = Complex.I • (1 : W) := by
  rw [hpq, map_smul, map_one]

/-- Rewriting the anisotropic harmonic oscillator `X = ω₁ • p² + ω₂ • q²` in the twisted
position coordinate `Q = q + ε • p`. -/
theorem weyl_hamiltonian_twisted_coords (p q : W) (ε ω₁ ω₂ : ℂ) :
    let Q := q + ε • p; let X := ω₁ • (p * p) + ω₂ • (q * q)
    X = ω₁ • (p * p) + ω₂ • ((Q - ε • p) * (Q - ε • p)) := by
  dsimp only; rw [add_sub_cancel_right]

private lemma weyl_osc_comm_p {p q : W} (hpq : p * q - q * p = Complex.I • (1 : W)) (ω₁ ω₂ : ℂ) :
    (ω₁ • (p * p) + ω₂ • (q * q)) * p - p * (ω₁ • (p * p) + ω₂ • (q * q)) =
      -(2 * ω₂ * Complex.I) • q := by
  have hqp : q * p - p * q = -(Complex.I • (1 : W)) := by rw [← hpq]; abel
  have hq2 : (q * q) * p - p * (q * q) = -(2 * Complex.I) • q := by
    have h1 : (q * q) * p - p * (q * q) = q * (q * p - p * q) + (q * p - p * q) * q := by
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    rw [h1, hqp, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      ← neg_add, ← add_smul, ← two_mul, neg_smul]
  have hsplit :
      (ω₁ • (p * p) + ω₂ • (q * q)) * p - p * (ω₁ • (p * p) + ω₂ • (q * q)) =
        ω₁ • ((p * p) * p - p * (p * p)) + ω₂ • ((q * q) * p - p * (q * q)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have hpp : (p * p) * p - p * (p * p) = 0 := by rw [mul_assoc, sub_self]
  rw [hsplit, hpp, smul_zero, zero_add, hq2, smul_smul]; congr 1; ring

/-- Exact commutator of `α_ε` and `δ_ε` evaluated on `q`:
`α_ε (δ_ε q) - δ_ε (α_ε q) = (2 * ε * ω₂ * Complex.I) • (q + ε • p)`. -/
theorem weyl_twist_deriv_comm_q {p q : W} (hpq : p * q - q * p = Complex.I • (1 : W))
    (ε ω₁ ω₂ : ℂ) (α_ε : W →ₐ[ℂ] W) (hαp : α_ε p = p) (hαq : α_ε q = q + ε • p) :
    let X := ω₁ • (p * p) + ω₂ • (q * q)
    α_ε (weylTwistedDeriv α_ε X q) - weylTwistedDeriv α_ε X (α_ε q) =
      (2 * ε * ω₂ * Complex.I) • (q + ε • p) := by
  dsimp only
  have hp2 : (p * p) * q - q * (p * p) = (2 * Complex.I) • p := by
    have h1 : (p * p) * q - q * (p * p) = p * (p * q - q * p) + (p * q - q * p) * p := by
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    rw [h1, hpq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← add_smul, ← two_mul]
  have hXq : (ω₁ • (p * p) + ω₂ • (q * q)) * q - q * (ω₁ • (p * p) + ω₂ • (q * q)) =
      (2 * ω₁ * Complex.I) • p := by
    have hsplit :
        (ω₁ • (p * p) + ω₂ • (q * q)) * q - q * (ω₁ • (p * p) + ω₂ • (q * q)) =
          ω₁ • ((p * p) * q - q * (p * p)) + ω₂ • ((q * q) * q - q * (q * q)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    have hqq : (q * q) * q - q * (q * q) = 0 := by rw [mul_assoc, sub_self]
    rw [hsplit, hp2, hqq, smul_zero, add_zero, smul_smul]; congr 1; ring
  have hδq : weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) q = (2 * ω₁ * Complex.I) • p := by
    rw [weylTwistedDeriv_apply, hXq, map_smul, hαp]
  have hδp : weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) p =
      -(2 * ω₂ * Complex.I) • (q + ε • p) := by
    rw [weylTwistedDeriv_apply, weyl_osc_comm_p hpq, map_smul, hαq]
  have hδαq :
      weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) (α_ε q) =
        weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) q +
          ε • weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) p := by
    rw [hαq, weylTwistedDeriv_apply, weylTwistedDeriv_apply, weylTwistedDeriv_apply]
    have hlin :
        (ω₁ • (p * p) + ω₂ • (q * q)) * (q + ε • p) -
            (q + ε • p) * (ω₁ • (p * p) + ω₂ • (q * q)) =
          ((ω₁ • (p * p) + ω₂ • (q * q)) * q - q * (ω₁ • (p * p) + ω₂ • (q * q))) +
            ε • ((ω₁ • (p * p) + ω₂ • (q * q)) * p - p * (ω₁ • (p * p) + ω₂ • (q * q))) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul,
        mul_comm ω₁ ε, mul_comm ω₂ ε]; abel_nf
    rw [hlin, map_add, map_smul]
  rw [hδαq, hδq, hδp, map_smul, hαp, smul_smul, sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul]
  congr 1; ring

/-- Exact commutator of `α_ε` and `δ_ε` evaluated on `p`:
`α_ε (δ_ε p) - δ_ε (α_ε p) = -(2 * ε * ω₂ * Complex.I) • p`. -/
theorem weyl_twist_deriv_comm_p {p q : W} (hpq : p * q - q * p = Complex.I • (1 : W))
    (ε ω₁ ω₂ : ℂ) (α_ε : W →ₐ[ℂ] W) (hαp : α_ε p = p) (hαq : α_ε q = q + ε • p) :
    let X := ω₁ • (p * p) + ω₂ • (q * q)
    α_ε (weylTwistedDeriv α_ε X p) - weylTwistedDeriv α_ε X (α_ε p) =
      -(2 * ε * ω₂ * Complex.I) • p := by
  dsimp only
  have hδp : weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) p =
      -(2 * ω₂ * Complex.I) • (q + ε • p) := by
    rw [weylTwistedDeriv_apply, weyl_osc_comm_p hpq, map_smul, hαq]
  rw [hαp, hδp, map_smul, map_add, map_smul, hαq, hαp, smul_add, smul_add, smul_smul,
    add_sub_cancel_left]
  congr 1; ring

/-- Non-commutation of `α_ε` and `δ_ε` whenever `ε ≠ 0`, `ω₂ ≠ 0`, and `p ≠ 0` (§5.4). -/
theorem weyl_twist_deriv_not_comm {p q : W} (hpq : p * q - q * p = Complex.I • (1 : W))
    {ε ω₂ : ℂ} (hε : ε ≠ 0) (hω₂ : ω₂ ≠ 0) (hp : p ≠ 0) (ω₁ : ℂ)
    (α_ε : W →ₐ[ℂ] W) (hαp : α_ε p = p) (hαq : α_ε q = q + ε • p) :
    let X := ω₁ • (p * p) + ω₂ • (q * q)
    α_ε (weylTwistedDeriv α_ε X p) ≠ weylTwistedDeriv α_ε X (α_ε p) := by
  dsimp only; intro heq
  have hzero : α_ε (weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) p) -
      weylTwistedDeriv α_ε (ω₁ • (p * p) + ω₂ • (q * q)) (α_ε p) = 0 := sub_eq_zero.mpr heq
  rw [weyl_twist_deriv_comm_p hpq ε ω₁ ω₂ α_ε hαp hαq, smul_eq_zero] at hzero
  rcases hzero with hc | hp0
  · exact neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε) hω₂) Complex.I_ne_zero) hc
  · exact hp hp0

end AbstractWeyl

section WeylWitness

private lemma weylD_pow_eq_zero_of_natDegree_lt {m : ℕ} {f : Polynomial ℂ}
    (hm : f.natDegree < m) : (Polynomial.derivative ^ m) f = 0 := by
  have hpow : ∀ k : ℕ, (Polynomial.derivative ^ k) f = Polynomial.derivative^[k] f := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
  rw [hpow]; exact Polynomial.iterate_derivative_eq_zero hm

private lemma natDegree_weylD_pow_le (m : ℕ) (f : Polynomial ℂ) :
    ((Polynomial.derivative ^ m) f).natDegree ≤ f.natDegree := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans ih)

private lemma weylShear_sum_eq_of_lt (c : ℂ) (f : Polynomial ℂ) {M : ℕ}
    (hM : f.natDegree < M) :
    ∑ k ∈ Finset.range M,
        (c ^ k / (k.factorial : ℂ)) • (Polynomial.derivative ^ (2 * k)) f =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        (c ^ k / (k.factorial : ℂ)) • (Polynomial.derivative ^ (2 * k)) f := by
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hM)) ?_).symm
  intro k _ hk; rw [Finset.mem_range, not_lt] at hk
  rw [weylD_pow_eq_zero_of_natDegree_lt (by omega : f.natDegree < 2 * k), smul_zero]

private def weylShear (c : ℂ) : Module.End ℂ (Polynomial ℂ) where
  toFun f := ∑ k ∈ Finset.range (f.natDegree + 1),
    (c ^ k / (k.factorial : ℂ)) • (Polynomial.derivative ^ (2 * k)) f
  map_add' f g := by
    change ∑ k ∈ Finset.range ((f + g).natDegree + 1), _ =
      (∑ k ∈ Finset.range (f.natDegree + 1), _) + (∑ k ∈ Finset.range (g.natDegree + 1), _)
    rw [← weylShear_sum_eq_of_lt c (f + g) (Nat.lt_succ_of_le (Polynomial.natDegree_add_le f g)),
      ← weylShear_sum_eq_of_lt c f (Nat.lt_succ_of_le (le_max_left f.natDegree g.natDegree)),
      ← weylShear_sum_eq_of_lt c g (Nat.lt_succ_of_le (le_max_right f.natDegree g.natDegree))]
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    change ∑ k ∈ Finset.range ((r • f).natDegree + 1), _ =
      r • ∑ k ∈ Finset.range (f.natDegree + 1), _
    rw [← weylShear_sum_eq_of_lt c (r • f)
        (Nat.lt_succ_of_le (le_max_left (r • f).natDegree f.natDegree)),
      ← weylShear_sum_eq_of_lt c f
        (Nat.lt_succ_of_le (le_max_right (r • f).natDegree f.natDegree))]
    simp_rw [map_smul, smul_comm _ r, ← Finset.smul_sum]

private lemma weylShear_zero : weylShear 0 = 1 := by
  refine LinearMap.ext fun f ↦ ?_
  change ∑ k ∈ Finset.range (f.natDegree + 1),
      ((0 : ℂ) ^ k / (k.factorial : ℂ)) • (Polynomial.derivative ^ (2 * k)) f = f
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private lemma weylShear_add (c₁ c₂ : ℂ) : weylShear c₁ * weylShear c₂ = weylShear (c₁ + c₂) := by
  refine LinearMap.ext fun f ↦ ?_
  let M := f.natDegree + 1
  have hL : (weylShear c₁ * weylShear c₂) f =
      ∑ ij ∈ Finset.range M ×ˢ Finset.range M,
        ((c₁ ^ ij.1 / (ij.1.factorial : ℂ)) * (c₂ ^ ij.2 / (ij.2.factorial : ℂ))) •
          (Polynomial.derivative ^ (2 * (ij.1 + ij.2))) f := by
    change weylShear c₁ (∑ j ∈ Finset.range M,
        (c₂ ^ j / (j.factorial : ℂ)) • (Polynomial.derivative ^ (2 * j)) f) = _
    rw [map_sum]; simp_rw [map_smul]; rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdeg : ((Polynomial.derivative ^ (2 * j)) f).natDegree < M :=
      Nat.lt_succ_of_le (natDegree_weylD_pow_le (2 * j) f)
    change (c₂ ^ j / (j.factorial : ℂ)) •
        (∑ i ∈ Finset.range (((Polynomial.derivative ^ (2 * j)) f).natDegree + 1),
          (c₁ ^ i / (i.factorial : ℂ)) •
            (Polynomial.derivative ^ (2 * i)) ((Polynomial.derivative ^ (2 * j)) f)) = _
    rw [← weylShear_sum_eq_of_lt c₁ ((Polynomial.derivative ^ (2 * j)) f) hdeg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm (c₂ ^ j / _), ← mul_apply_eq_comp, ← pow_add, ← mul_add]
  have hR : weylShear (c₁ + c₂) f =
      ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range (k + 1),
        ((c₁ ^ m / (m.factorial : ℂ)) * (c₂ ^ (k - m) / ((k - m).factorial : ℂ))) •
          (Polynomial.derivative ^ (2 * k)) f := by
    change ∑ k ∈ Finset.range M,
        ((c₁ + c₂) ^ k / (k.factorial : ℂ)) • (Polynomial.derivative ^ (2 * k)) f = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbin : (c₁ + c₂) ^ k / (k.factorial : ℂ) =
        ∑ m ∈ Finset.range (k + 1),
          (c₁ ^ m / (m.factorial : ℂ)) * (c₂ ^ (k - m) / ((k - m).factorial : ℂ)) := by
      rw [Commute.add_pow (Commute.all c₁ c₂), Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hfac := Nat.choose_mul_factorial_mul_factorial hmle
      have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((k - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfacC : (Nat.choose k m : ℂ) * (m.factorial : ℂ) * ((k - m).factorial : ℂ) =
          (k.factorial : ℂ) := by exact_mod_cast hfac
      field_simp; linear_combination (c₁ ^ m * c₂ ^ (k - m)) * hfacC
    rw [hbin, Finset.sum_smul]
  rw [hL, hR, Finset.sum_sigma']
  let s := (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < M)
  have hfilt :
      ∑ ij ∈ Finset.range M ×ˢ Finset.range M,
          ((c₁ ^ ij.1 / (ij.1.factorial : ℂ)) * (c₂ ^ ij.2 / (ij.2.factorial : ℂ))) •
            (Polynomial.derivative ^ (2 * (ij.1 + ij.2))) f =
        ∑ ij ∈ s,
          ((c₁ ^ ij.1 / (ij.1.factorial : ℂ)) * (c₂ ^ ij.2 / (ij.2.factorial : ℂ))) •
            (Polynomial.derivative ^ (2 * (ij.1 + ij.2))) f := by
    refine (Finset.sum_filter_of_ne fun p _ hp ↦ ?_).symm
    by_contra hnot
    rw [not_lt] at hnot
    exact hp (by
      rw [weylD_pow_eq_zero_of_natDegree_lt (by omega : f.natDegree < 2 * (p.1 + p.2)), smul_zero])
  rw [hfilt]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun q _ ↦ (q.2, q.1 - q.2))
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨hp.2, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · ext <;> simp
  · rcases q with ⟨k, m⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    dsimp only; rw [show m + (k - m) = k by omega]
  · dsimp only; rw [Nat.add_sub_cancel_left]

private lemma weylD_pow_mul_X (m : ℕ) (f : Polynomial ℂ) :
    (Polynomial.derivative ^ m) (Polynomial.X * f) =
      Polynomial.X * (Polynomial.derivative ^ m) f +
        (m : ℂ) • (Polynomial.derivative ^ (m - 1)) f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      ← mul_apply_eq_comp, ← pow_succ']
    rcases k with _ | k'
    · simp [add_comm]
    · simp only [Nat.add_sub_cancel]; rw [← mul_apply_eq_comp, ← pow_succ']; push_cast; module

private lemma weylShear_mul_X (c : ℂ) (f : Polynomial ℂ) :
    weylShear c (Polynomial.X * f) =
      Polynomial.X * weylShear c f + (2 * c) • Polynomial.derivative (weylShear c f) := by
  let N := max (Polynomial.X * f).natDegree f.natDegree + 1
  have hXf : (Polynomial.X * f).natDegree < N + 1 := by omega
  have hfN : f.natDegree < N := by omega
  have hfN1 : f.natDegree < N + 1 := by omega
  have hLHS : weylShear c (Polynomial.X * f) =
      ∑ k ∈ Finset.range (N + 1),
        (c ^ k / (k.factorial : ℂ)) • (Polynomial.derivative ^ (2 * k)) (Polynomial.X * f) :=
    (weylShear_sum_eq_of_lt c (Polynomial.X * f) hXf).symm
  rw [hLHS, Finset.sum_range_succ']
  have hstep : ∀ j : ℕ,
      (c ^ (j + 1) / ((j + 1).factorial : ℂ)) •
          (Polynomial.derivative ^ (2 * (j + 1))) (Polynomial.X * f) =
        (c ^ (j + 1) / ((j + 1).factorial : ℂ)) •
            (Polynomial.X * (Polynomial.derivative ^ (2 * (j + 1))) f) +
          (2 * c) • ((c ^ j / (j.factorial : ℂ)) •
            Polynomial.derivative ((Polynomial.derivative ^ (2 * j)) f)) := by
    intro j
    rw [weylD_pow_mul_X (2 * (j + 1)) f, smul_add]; congr 1
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub, smul_smul]
    have hpow : (Polynomial.derivative ^ (2 * j + 1)) f =
        Polynomial.derivative ((Polynomial.derivative ^ (2 * j)) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow, smul_smul]; congr 1
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp
  simp_rw [hstep, Finset.sum_add_distrib]
  have hfirst :
      (∑ j ∈ Finset.range N, (c ^ (j + 1) / ((j + 1).factorial : ℂ)) •
          (Polynomial.X * (Polynomial.derivative ^ (2 * (j + 1))) f)) +
        (c ^ 0 / ((0 : ℕ).factorial : ℂ)) • (Polynomial.derivative ^ (2 * 0)) (Polynomial.X * f) =
      Polynomial.X * weylShear c f := by
    have h0 : (c ^ 0 / ((0 : ℕ).factorial : ℂ)) •
        (Polynomial.derivative ^ (2 * 0)) (Polynomial.X * f) =
        (c ^ 0 / ((0 : ℕ).factorial : ℂ)) • (Polynomial.X * (Polynomial.derivative ^ (2 * 0)) f)
          := by simp
    rw [h0, ← Finset.sum_range_succ' (fun k ↦
      (c ^ k / (k.factorial : ℂ)) • (Polynomial.X * (Polynomial.derivative ^ (2 * k)) f)) N]
    simp_rw [← Algebra.mul_smul_comm]
    rw [← Finset.mul_sum, weylShear_sum_eq_of_lt c f hfN1]; rfl
  have hsecond :
      ∑ j ∈ Finset.range N, (2 * c) • ((c ^ j / (j.factorial : ℂ)) •
          Polynomial.derivative ((Polynomial.derivative ^ (2 * j)) f)) =
        (2 * c) • Polynomial.derivative (weylShear c f) := by
    rw [← Finset.smul_sum]; congr 1
    have hsumf : weylShear c f =
        ∑ j ∈ Finset.range N,
          (c ^ j / (j.factorial : ℂ)) • (Polynomial.derivative ^ (2 * j)) f :=
      (weylShear_sum_eq_of_lt c f hfN).symm
    rw [hsumf, map_sum]; simp_rw [map_smul]
  rw [add_right_comm, hfirst, hsecond]

/-- Concrete non-vacuity witness for Section 5.4: on `Module.End ℂ (Polynomial ℂ)`, the operators
`p = i d/dx`, `q = x`, and conjugation `α_ε(T) = exp((i ε / 2) d²/dx²) T exp(-(i ε / 2) d²/dx²)`
satisfy `[p, q] = i I`, `p ≠ 0`, `α_ε(p) = p`, and `α_ε(q) = q + ε p` for all `ε : ℂ`. -/
theorem weyl_twist_exists_witness (ε : ℂ) :
    ∃ (p q : Module.End ℂ (Polynomial ℂ))
      (α_ε : Module.End ℂ (Polynomial ℂ) →ₐ[ℂ] Module.End ℂ (Polynomial ℂ)),
      p * q - q * p = Complex.I • (1 : Module.End ℂ (Polynomial ℂ)) ∧
      p ≠ 0 ∧ α_ε p = p ∧ α_ε q = q + ε • p := by
  let q : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X
  let p : Module.End ℂ (Polynomial ℂ) := Complex.I • Polynomial.derivative
  let c : ℂ := (Complex.I * ε) / 2
  have hinv1 : weylShear c * weylShear (-c) = 1 := by
    rw [weylShear_add, add_neg_cancel, weylShear_zero]
  have hinv2 : weylShear (-c) * weylShear c = 1 := by
    rw [weylShear_add, neg_add_cancel, weylShear_zero]
  let α_ε : Module.End ℂ (Polynomial ℂ) →ₐ[ℂ] Module.End ℂ (Polynomial ℂ) :=
    { toFun := fun T ↦ weylShear c * T * weylShear (-c)
      map_one' := by simp [hinv1]
      map_mul' := fun T S ↦ by
        calc weylShear c * (T * S) * weylShear (-c)
            = weylShear c * T * (weylShear (-c) * weylShear c) * S * weylShear (-c) := by
                rw [hinv2]; simp [mul_assoc]
          _ = (weylShear c * T * weylShear (-c)) * (weylShear c * S * weylShear (-c)) := by
                simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun T S ↦ by simp [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hinv1] }
  refine ⟨p, q, α_ε, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f ↦ ?_
    change Complex.I • Polynomial.derivative (Polynomial.X * f) -
        Polynomial.X * (Complex.I • Polynomial.derivative f) = Complex.I • f
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, smul_add,
      Algebra.mul_smul_comm, add_sub_cancel_right]
  · intro hp0
    have hX := congrArg (fun T : Module.End ℂ (Polynomial ℂ) ↦ T Polynomial.X) hp0
    simp [p] at hX
  · have hcomm : weylShear c * p = p * weylShear c := by
      refine LinearMap.ext fun f ↦ ?_
      have hcommD : weylShear c (Polynomial.derivative f) =
          Polynomial.derivative (weylShear c f) := by
        change (∑ k ∈ Finset.range ((Polynomial.derivative f).natDegree + 1), _) =
          Polynomial.derivative (∑ k ∈ Finset.range (f.natDegree + 1), _)
        rw [← weylShear_sum_eq_of_lt c (Polynomial.derivative f)
          (Nat.lt_succ_of_le (le_max_left (Polynomial.derivative f).natDegree f.natDegree)),
          ← weylShear_sum_eq_of_lt c f
            (Nat.lt_succ_of_le (le_max_right (Polynomial.derivative f).natDegree f.natDegree)),
          map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
      change weylShear c (Complex.I • Polynomial.derivative f) =
        Complex.I • Polynomial.derivative (weylShear c f)
      rw [map_smul, hcommD]
    change weylShear c * p * weylShear (-c) = p
    rw [hcomm, mul_assoc, hinv1, mul_one]
  · have hshearQ : weylShear c * q = (q + ε • p) * weylShear c := by
      refine LinearMap.ext fun f ↦ ?_
      change weylShear c (Polynomial.X * f) =
        Polynomial.X * weylShear c f + ε • (Complex.I • Polynomial.derivative (weylShear c f))
      rw [weylShear_mul_X c f, smul_smul]; congr 2; simp [c]; ring
    change weylShear c * q * weylShear (-c) = q + ε • p
    rw [hshearQ, mul_assoc, hinv1, mul_one]

end WeylWitness

end TwistedWeyl

/-! ### 3. Finite-Dimensional Numerical Illustration Setup (§8.1) -/

section NumericalSetup

open scoped Matrix.Norms.L2Operator

/-- The irrational rotation parameter `ω = √2 / 10` in Section 8.1. -/
def numOmega : ℝ := Real.sqrt 2 / 10

/-- Definitional unfolding of `numOmega`. -/
theorem numOmega_def : numOmega = Real.sqrt 2 / 10 := rfl

/-- The diagonal unitary matrix `U = diag(exp(2π i k ω))_{k=0}^{N-1}` on `M_N(ℂ)`. -/
def numU (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (numOmega : ℂ))

theorem star_numU_mul_self (N : ℕ) : star (numU N) * numU N = 1 := by
  ext i j
  rw [numU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    have harg :
        starRingEnd ℂ (2 * Real.pi * Complex.I * (i.val : ℂ) * (numOmega : ℂ)) +
          2 * Real.pi * Complex.I * (i.val : ℂ) * (numOmega : ℂ) = 0 := by
      simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]; ring
    rw [harg, Complex.exp_zero]; simp
  · simp [h]

theorem numU_mul_star_self (N : ℕ) : numU N * star (numU N) = 1 := by
  ext i j
  rw [numU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    have harg :
        2 * Real.pi * Complex.I * (i.val : ℂ) * (numOmega : ℂ) +
          starRingEnd ℂ (2 * Real.pi * Complex.I * (i.val : ℂ) * (numOmega : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]; ring
    rw [harg, Complex.exp_zero]; simp
  · simp [h]

/-- The inner unitary conjugation automorphism `α(T) = U T U^*` on `M_N(ℂ)`. -/
def numTwist (N : ℕ) (T : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  numU N * T * star (numU N)

theorem numTwist_def (N : ℕ) (T : Matrix (Fin N) (Fin N) ℂ) :
    numTwist N T = numU N * T * star (numU N) := rfl

theorem numTwist_mul (N : ℕ) (T S : Matrix (Fin N) (Fin N) ℂ) :
    numTwist N (T * S) = numTwist N T * numTwist N S := by
  calc numU N * (T * S) * star (numU N)
      = numU N * T * (star (numU N) * numU N) * S * star (numU N) := by
        rw [star_numU_mul_self N]; simp [mul_assoc]
    _ = numTwist N T * numTwist N S := by simp [numTwist, mul_assoc]

theorem numTwist_one (N : ℕ) : numTwist N 1 = 1 := by
  rw [numTwist_def, mul_one, numU_mul_star_self]

theorem norm_numU_le (N : ℕ) : ‖numU N‖ ≤ 1 := by
  have hone : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self, star_numU_mul_self]
  exact hone

/-- The bounded linear twisting automorphism `α_N : M_N(ℂ) →L[ℂ] M_N(ℂ)`. -/
def numTwistCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous
    { toFun := numTwist N
      map_add' := fun T S ↦ by simp [numTwist, mul_add, add_mul]
      map_smul' := fun c T ↦ by simp [numTwist] }
    1 fun T ↦ by
      change ‖numTwist N T‖ ≤ 1 * ‖T‖
      rw [one_mul, numTwist_def]
      calc ‖numU N * T * star (numU N)‖
          ≤ ‖numU N * T‖ * ‖star (numU N)‖ := norm_mul_le _ _
        _ ≤ (‖numU N‖ * ‖T‖) * ‖numU N‖ := by
            rw [norm_star]; exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖T‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (norm_numU_le N) (norm_nonneg T))
              (norm_numU_le N) (norm_nonneg _) (by positivity)
        _ = ‖T‖ := by ring

@[simp, grind =]
theorem numTwistCLM_apply (N : ℕ) (T : Matrix (Fin N) (Fin N) ℂ) :
    numTwistCLM N T = numTwist N T := rfl

/-- `(M_N(ℂ), [·, ·]_α, α)` is a Hom--Lie Banach algebra. -/
theorem isHomLie_numTwist (N : ℕ) :
    (HomBanachBracketAlgebra.ofBanachAlgebra
      (Matrix (Fin N) (Fin N) ℂ) (numTwistCLM N)).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul
    (Matrix (Fin N) (Fin N) ℂ) (numTwistCLM N) (fun T S ↦ numTwist_mul N T S)

/-- The diagonal Hamiltonian `X = diag(exp(i k ω))_{k=0}^{N-1}` on `M_N(ℂ)`. -/
def numX (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦
    Complex.exp (Complex.I * (k.val : ℂ) * (numOmega : ℂ))

/-- Definitional unfolding of `numX`. -/
theorem numX_def (N : ℕ) :
    numX N = Matrix.diagonal fun k : Fin N ↦
      Complex.exp (Complex.I * (k.val : ℂ) * (numOmega : ℂ)) := rfl

/-- The cyclic shift matrix `(S)_{k,ℓ} = δ_{k+1, ℓ}` on `M_N(ℂ)` (`N ≥ 1`). -/
def numShift (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k l : Fin N ↦ if k + 1 = l then (1 : ℂ) else 0

@[simp, grind =]
theorem numShift_apply (N : ℕ) [NeZero N] (k l : Fin N) :
    numShift N k l = if k + 1 = l then (1 : ℂ) else 0 := rfl

/-- `numX N` is fixed by `numTwist N` because both `numU N` and `numX N` are diagonal. -/
theorem numTwist_numX (N : ℕ) : numTwist N (numX N) = numX N := by
  have hcomm : numU N * numX N = numX N * numU N := by
    rw [numU, numX, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact mul_comm _ _
  calc numU N * numX N * star (numU N)
      = numX N * (numU N * star (numU N)) := by rw [hcomm, mul_assoc]
    _ = numX N := by rw [numU_mul_star_self N, mul_one]

/-- `numTwistCLM N` commutes with `adTwisted (numTwistCLM N) (numX N)` (§8.1). -/
theorem numTwistCLM_comm_adTwisted_numX (N : ℕ) :
    (numTwistCLM N).comp (adTwisted (numTwistCLM N) (numX N)) =
      (adTwisted (numTwistCLM N) (numX N)).comp (numTwistCLM N) :=
  adTwisted_comm_twist_of_map_mul
    (numTwistCLM N) (fun T S ↦ numTwist_mul N T S) (numTwist_numX N)

private lemma diagonal_mul_single_one (N : ℕ) (d : Fin N → ℂ) (j k : Fin N) :
    Matrix.diagonal d * Matrix.single j k (1 : ℂ) = d j • Matrix.single j k (1 : ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul, ite_mul, zero_mul]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

private lemma single_one_mul_diagonal (N : ℕ) (e : Fin N → ℂ) (j k : Fin N) :
    Matrix.single j k (1 : ℂ) * Matrix.diagonal e = e k • Matrix.single j k (1 : ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_zero]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- Exact eigenaction of `adTwisted (numTwistCLM N) (numX N)` on every matrix unit
`Matrix.single j k (1 : ℂ)` (§8.1). -/
theorem adTwisted_numX_single (N : ℕ) (j k : Fin N) :
    adTwisted (numTwistCLM N) (numX N) (Matrix.single j k (1 : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) - (k.val : ℂ)) * (numOmega : ℂ)) *
        (Complex.exp (Complex.I * (j.val : ℂ) * (numOmega : ℂ)) -
          Complex.exp (Complex.I * (k.val : ℂ) * (numOmega : ℂ)))) •
        Matrix.single j k (1 : ℂ) := by
  rw [adTwisted_apply, numTwistCLM_apply, numTwist_def]
  have hcomm :
      numX N * Matrix.single j k (1 : ℂ) - Matrix.single j k (1 : ℂ) * numX N =
        (Complex.exp (Complex.I * (j.val : ℂ) * (numOmega : ℂ)) -
          Complex.exp (Complex.I * (k.val : ℂ) * (numOmega : ℂ))) •
          Matrix.single j k (1 : ℂ) := by
    rw [numX, diagonal_mul_single_one, single_one_mul_diagonal, ← sub_smul]
  have hconj :
      numU N * Matrix.single j k (1 : ℂ) * star (numU N) =
        Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) - (k.val : ℂ)) * (numOmega : ℂ)) •
          Matrix.single j k (1 : ℂ) := by
    rw [numU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      diagonal_mul_single_one, smul_mul_assoc, single_one_mul_diagonal, smul_smul]
    congr 1
    simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring
  rw [hcomm, mul_smul_comm, smul_mul_assoc, hconj, smul_smul, mul_comm]

end NumericalSetup

end

end Papers.arxiv_2511_21026
