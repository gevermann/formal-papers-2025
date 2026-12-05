module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauritz van Luijk, Alexander Stottmeister,
   Henrik Wilming, "Uniqueness of purifications is equivalent to Haag duality", arXiv:2509.12911
   (v1), https://arxiv.org/abs/2509.12911v1, DOI: https://doi.org/10.1103/d7nm-gx37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorLattice
public import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Bipartite von Neumann Algebras: Local Tomography, Haag Duality, and the Uhlmann Property

Core definitions and basic structural relations for a pair of commuting concrete von Neumann
algebras $M_A, M_B \subseteq \mathcal{B}(\mathcal{H})$ modeling a bipartite quantum system on a
complex Hilbert space $\mathcal{H}$:

* `IsCommutingPair`: $M_A \le M_B'$ (equivalently $[a, b] = 0$ for all $a \in M_A$, $b \in M_B$).
* `HasLocalTomography`: $M_A \vee M_B = \mathcal{B}(\mathcal{H})$, equivalent to trivial joint
  commutant $M_A' \cap M_B' = \mathbb{C} 1_{\mathcal{H}}$, implying automatic factoriality of both
  $M_A$ and $M_B$ when they commute, and failing whenever $M_A$ or $M_B$ has a nontrivial center.
* `HasHaagDuality`: $M_B = M_A'$ (equivalently $M_A = M_B'$), together with its relationship to
  factors, local tomography, and irreducible subfactor inclusions $M_A \le M_B'$.
* `HasSameMarginal` and `HasUhlmannProperty`: equality of reduced vector states on $M_A$ and
  approximate unitary equivalence of purifications via $\mathcal{U}(M_B)$, together with invariance
  under passing to any weak-operator (or strong-operator) dense unitary subgroup
  $G_B \le \mathcal{U}(M_B)$.

## Main declarations

* `Papers.arxiv_2509_12911.IsCommutingPair`
* `Papers.arxiv_2509_12911.HasLocalTomography`,
  `Papers.arxiv_2509_12911.hasLocalTomography_iff_commutant_inf_eq_bot`,
  `Papers.arxiv_2509_12911.HasLocalTomography.isFactor_left`,
  `Papers.arxiv_2509_12911.HasLocalTomography.isFactor_right`,
  `Papers.arxiv_2509_12911.exists_nonscalar_unitary_and_ne_of_not_isFactor`
* `Papers.arxiv_2509_12911.HasHaagDuality`,
  `Papers.arxiv_2509_12911.hasHaagDuality_comm_iff`,
  `Papers.arxiv_2509_12911.HasHaagDuality.hasLocalTomography_of_isFactor`,
  `Papers.arxiv_2509_12911.isIrreducibleSubfactor_commutant_of_hasLocalTomography`,
  `Papers.arxiv_2509_12911.not_hasHaagDuality_iff_lt_commutant`
* `Papers.arxiv_2509_12911.HasSameMarginal`,
  `Papers.arxiv_2509_12911.HasUhlmannProperty`,
  `Papers.arxiv_2509_12911.hasUhlmannProperty_iff_of_dense_unitary_wot`,
  `Papers.arxiv_2509_12911.hasUhlmannProperty_iff_of_dense_unitary_sot`

## Source correspondence

* `main-v1.tex` (`arXiv:2509.12911v1`, Section 1):
  * Section 1.1 (`\label{eq:factor}`, local tomography): `HasLocalTomography`,
    `hasLocalTomography_iff_commutant_inf_eq_bot`, `HasLocalTomography.isFactor_left`,
    `HasLocalTomography.isFactor_right`, `hasLocalTomography_iff_isFactor_and_sup_eq_top`,
    `exists_nonscalar_unitary_and_ne_of_not_isFactor`.
  * Section 1.2 (Haag duality): `HasHaagDuality`, `hasHaagDuality_comm_iff`,
    `HasHaagDuality.isCommutingPair`, `HasHaagDuality.isFactor_right`,
    `HasHaagDuality.isFactor_left`, `HasHaagDuality.hasLocalTomography_of_isFactor`,
    `isIrreducibleSubfactor_commutant_of_hasLocalTomography`,
    `not_hasHaagDuality_iff_lt_commutant`.
  * Section 1.3 (`\label{def:uhlmann}`, Uhlmann property): `HasSameMarginal`,
    `HasUhlmannProperty`, `hasUhlmannProperty_iff_of_dense_unitary_wot`,
    `hasUhlmannProperty_iff_of_dense_unitary_sot`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2509_12911

section BipartiteAlgebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Commuting Pairs of von Neumann Algebras -/

/-- Two concrete von Neumann algebras `M_A` and `M_B` on `H` form a **commuting pair** if
`M_A ≤ M_B'`, equivalently every element of `M_A` commutes with every element of `M_B`. -/
def IsCommutingPair (M_A M_B : VonNeumannAlgebra H) : Prop :=
  M_A ≤ M_B.commutant

/-- Definitional unfolding of `IsCommutingPair`. -/
theorem isCommutingPair_def (M_A M_B : VonNeumannAlgebra H) :
    IsCommutingPair M_A M_B = (M_A ≤ M_B.commutant) := rfl

/-- Characterization of `IsCommutingPair M_A M_B` as `M_A ≤ M_B'`. -/
@[simp, grind =]
theorem isCommutingPair_iff {M_A M_B : VonNeumannAlgebra H} :
    IsCommutingPair M_A M_B ↔ M_A ≤ M_B.commutant := Iff.rfl

/-- Elementwise commutativity characterization of `IsCommutingPair`. -/
theorem isCommutingPair_iff_forall_mul_comm {M_A M_B : VonNeumannAlgebra H} :
    IsCommutingPair M_A M_B ↔ ∀ a ∈ M_A, ∀ b ∈ M_B, a * b = b * a := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha ↦ ?_⟩
  · exact (VonNeumannAlgebra.mem_commutant_iff.mp (h ha) b hb).symm
  · exact VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ (h a ha b hb).symm

/-- `IsCommutingPair` is symmetric in the two subsystems. -/
theorem IsCommutingPair.symm {M_A M_B : VonNeumannAlgebra H} (h : IsCommutingPair M_A M_B) :
    IsCommutingPair M_B M_A :=
  VonNeumannAlgebra.le_commutant_comm.mp h

/-- Symmetry equivalence for `IsCommutingPair`. -/
theorem isCommutingPair_comm_iff {M_A M_B : VonNeumannAlgebra H} :
    IsCommutingPair M_A M_B ↔ IsCommutingPair M_B M_A :=
  ⟨IsCommutingPair.symm, IsCommutingPair.symm⟩

/-- Every element of `M_A` commutes with every element of `M_B` in a commuting pair. -/
theorem IsCommutingPair.mul_comm {M_A M_B : VonNeumannAlgebra H} (h : IsCommutingPair M_A M_B)
    {a b : H →L[ℂ] H} (ha : a ∈ M_A) (hb : b ∈ M_B) : a * b = b * a :=
  (isCommutingPair_iff_forall_mul_comm.mp h) a ha b hb

/-! ### Local Tomography -/

/-- A pair of concrete von Neumann algebras `M_A, M_B` on `H` satisfies **local tomography** if they
jointly generate all bounded operators on `H`: `M_A ⊔ M_B = ⊤`. -/
def HasLocalTomography (M_A M_B : VonNeumannAlgebra H) : Prop :=
  M_A ⊔ M_B = ⊤

/-- Definitional unfolding of `HasLocalTomography`. -/
theorem hasLocalTomography_def (M_A M_B : VonNeumannAlgebra H) :
    HasLocalTomography M_A M_B = (M_A ⊔ M_B = ⊤) := rfl

/-- Characterization of `HasLocalTomography`. -/
@[simp, grind =]
theorem hasLocalTomography_iff {M_A M_B : VonNeumannAlgebra H} :
    HasLocalTomography M_A M_B ↔ M_A ⊔ M_B = ⊤ := Iff.rfl

/-- `HasLocalTomography` is symmetric in `M_A` and `M_B`. -/
theorem HasLocalTomography.symm {M_A M_B : VonNeumannAlgebra H} (h : HasLocalTomography M_A M_B) :
    HasLocalTomography M_B M_A := by
  rw [hasLocalTomography_iff, sup_comm]
  exact h

/-- Local tomography `M_A ⊔ M_B = ⊤` holds if and only if the joint commutant `M_A' ⊓ M_B'` is
trivial (`⊥`). -/
theorem hasLocalTomography_iff_commutant_inf_eq_bot {M_A M_B : VonNeumannAlgebra H} :
    HasLocalTomography M_A M_B ↔ M_A.commutant ⊓ M_B.commutant = ⊥ := by
  rw [hasLocalTomography_iff, ← VonNeumannAlgebra.commutant_eq_bot_iff,
    VonNeumannAlgebra.commutant_sup]

/-- **Automatic factoriality under local tomography**: if `M_A` and `M_B` commute and satisfy
local tomography, then `M_A` is a factor (`M_A ⊓ M_A' = ⊥`). -/
theorem HasLocalTomography.isFactor_left {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) (hloc : HasLocalTomography M_A M_B) : M_A.IsFactor := by
  rw [VonNeumannAlgebra.isFactor_iff, ← le_bot_iff]
  have h1 : M_A.center ≤ M_A.commutant ⊓ M_B.commutant :=
    le_inf inf_le_right (inf_le_left.trans hcomm)
  rwa [hasLocalTomography_iff_commutant_inf_eq_bot.mp hloc] at h1

/-- **Automatic factoriality under local tomography**: if `M_A` and `M_B` commute and satisfy
local tomography, then `M_B` is a factor (`M_B ⊓ M_B' = ⊥`). -/
theorem HasLocalTomography.isFactor_right {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) (hloc : HasLocalTomography M_A M_B) : M_B.IsFactor :=
  hloc.symm.isFactor_left hcomm.symm

/-- For commuting von Neumann algebras `M_A, M_B`, local tomography holds if and only if both
`M_A` and `M_B` are factors satisfying `M_A ⊔ M_B = ⊤`. -/
theorem hasLocalTomography_iff_isFactor_and_sup_eq_top {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) :
    HasLocalTomography M_A M_B ↔ M_A.IsFactor ∧ M_B.IsFactor ∧ M_A ⊔ M_B = ⊤ :=
  ⟨fun h ↦ ⟨h.isFactor_left hcomm, h.isFactor_right hcomm, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- **Non-factoriality obstruction to local tomography**: if `M_A` commutes with `M_B` and `M_A` is
not a factor, then there exist a unitary `u ∈ M_A` commuting with both `M_A` and `M_B` and a unit
vector `Ψ : H` such that `u Ψ ≠ Ψ` while `⟪u Ψ, a * b (u Ψ)⟫ = ⟪Ψ, a * b Ψ⟫` for all `a ∈ M_A` and
`b ∈ M_B`. -/
theorem exists_nonscalar_unitary_and_ne_of_not_isFactor {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) (hnf : ¬ M_A.IsFactor) :
    ∃ (u : unitary M_A) (Ψ : H), ‖Ψ‖ = 1 ∧ (u : H →L[ℂ] H) Ψ ≠ Ψ ∧
      (∀ a ∈ M_A, (u : H →L[ℂ] H) * a = a * (u : H →L[ℂ] H)) ∧
      (∀ b ∈ M_B, (u : H →L[ℂ] H) * b = b * (u : H →L[ℂ] H)) ∧
      (∀ a ∈ M_A, ∀ b ∈ M_B,
        ⟪(u : H →L[ℂ] H) Ψ, (a * b) ((u : H →L[ℂ] H) Ψ)⟫_ℂ = ⟪Ψ, (a * b) Ψ⟫_ℂ) := by
  have hcenter_ne : M_A.center ≠ ⊥ := by simpa [VonNeumannAlgebra.isFactor_iff] using hnf
  obtain ⟨z, hz_mem, hz_not_bot⟩ : ∃ z : H →L[ℂ] H, z ∈ M_A.center ∧
      z ∉ (⊥ : VonNeumannAlgebra H) := by
    by_contra hall; push Not at hall
    exact hcenter_ne (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  -- Extract a self-adjoint element `s ∈ M_A.center` not in `⊥` from `z`'s real/imaginary parts.
  let zRe : H →L[ℂ] H := (2⁻¹ : ℂ) • (z + star z)
  let zIm : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (z - star z)
  have hz_decomp : zRe + Complex.I • zIm = z := by
    dsimp [zRe, zIm]
    rw [smul_smul, mul_comm (-2⁻¹ : ℂ) Complex.I, ← mul_assoc, Complex.I_mul_I]
    module
  have hre_or_im : zRe ∉ (⊥ : VonNeumannAlgebra H) ∨ zIm ∉ (⊥ : VonNeumannAlgebra H) := by
    by_contra hboth; push Not at hboth
    apply hz_not_bot
    rw [← hz_decomp]
    exact add_mem hboth.1 ((⊥ : VonNeumannAlgebra H).toStarSubalgebra.smul_mem hboth.2 Complex.I)
  obtain ⟨s, hs_sa, hs_center, hs_not_bot⟩ : ∃ s : H →L[ℂ] H,
      IsSelfAdjoint s ∧ s ∈ M_A.center ∧ s ∉ (⊥ : VonNeumannAlgebra H) := by
    rcases hre_or_im with hre | him
    · refine ⟨zRe, ?_, ?_, hre⟩
      · dsimp [zRe]; rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
        congr 1; simp
      · exact M_A.center.toStarSubalgebra.smul_mem (add_mem hz_mem (star_mem hz_mem)) (2⁻¹ : ℂ)
    · refine ⟨zIm, ?_, ?_, him⟩
      · dsimp [zIm]; rw [IsSelfAdjoint, star_smul, star_sub, star_star, star_mul, Complex.star_def,
          Complex.conj_I]
        have hcoeff : -Complex.I * (starRingEnd ℂ) (-(2⁻¹ : ℂ)) = -(-(2⁻¹ : ℂ) * Complex.I) := by
          simp only [map_neg, map_inv₀, Complex.conj_ofNat]
          ring
        rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
      · exact M_A.center.toStarSubalgebra.smul_mem
          (sub_mem hz_mem (star_mem hz_mem)) (-(2⁻¹ : ℂ) * Complex.I)
  let r : ℝ := ‖s‖ + 1
  have hr_pos : 0 < r := by positivity
  let a : H →L[ℂ] H := (r⁻¹ : ℝ) • s
  have ha_sa : IsSelfAdjoint a := by
    dsimp [a]; rw [IsSelfAdjoint, star_smul, hs_sa.star_eq, star_trivial]
  have ha_center : a ∈ M_A.center := by
    dsimp [a]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact M_A.center.toStarSubalgebra.smul_mem hs_center ((r⁻¹ : ℝ) : ℂ)
  have ha_norm : ‖a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]
    linarith
  have ha_not_bot : a ∉ (⊥ : VonNeumannAlgebra H) := by
    intro ha_bot
    apply hs_not_bot
    have hs_eq : s = r • a := by
      dsimp [a]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [hs_eq, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (⊥ : VonNeumannAlgebra H).toStarSubalgebra.smul_mem ha_bot (r : ℂ)
  let _ := CStarAlgebra.spectralOrder (M_A.center.toStarSubalgebra)
  let _ := CStarAlgebra.spectralOrderedRing (M_A.center.toStarSubalgebra)
  let uCenter : unitary (M_A.center.toStarSubalgebra) :=
    selfAdjoint.unitarySelfAddISMul ⟨⟨a, ha_center⟩, Subtype.ext ha_sa.star_eq⟩ ha_norm
  let u : unitary M_A :=
    ⟨⟨(uCenter : M_A.center.toStarSubalgebra).1,
        (VonNeumannAlgebra.mem_center_iff.mp (uCenter : M_A.center.toStarSubalgebra).2).1⟩,
      by
        obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp uCenter.2
        have h1' : star (uCenter : M_A.center.toStarSubalgebra).1 *
            (uCenter : M_A.center.toStarSubalgebra).1 = 1 :=
          congrArg Subtype.val h1
        have h2' : (uCenter : M_A.center.toStarSubalgebra).1 *
            star (uCenter : M_A.center.toStarSubalgebra).1 = 1 :=
          congrArg Subtype.val h2
        exact Unitary.mem_iff.mpr ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
  let U : H →L[ℂ] H := (u : M_A.toStarSubalgebra)
  have hU_center : U ∈ M_A.center := (uCenter : M_A.center.toStarSubalgebra).2
  have hU_not_bot : U ∉ (⊥ : VonNeumannAlgebra H) := by
    intro hU_bot
    apply ha_not_bot
    have hre_U : (2⁻¹ : ℂ) • U + (2⁻¹ : ℂ) • star U = a := by
      have h1 : (2⁻¹ : ℝ) • U + (2⁻¹ : ℝ) • star U = a := by
        have hval := congrArg
          (fun x : selfAdjoint M_A.center.toStarSubalgebra ↦ (x.1 : H →L[ℂ] H))
          (selfAdjoint.realPart_unitarySelfAddISMul ⟨⟨a, ha_center⟩, Subtype.ext ha_sa.star_eq⟩
            ha_norm)
        simpa [U, u, uCenter, realPart_apply_coe] using hval
      simpa [RCLike.real_smul_eq_coe_smul (K := ℂ)] using h1
    rw [← hre_U]
    exact add_mem ((⊥ : VonNeumannAlgebra H).toStarSubalgebra.smul_mem hU_bot (2⁻¹ : ℂ))
      ((⊥ : VonNeumannAlgebra H).toStarSubalgebra.smul_mem (star_mem hU_bot) (2⁻¹ : ℂ))
  -- Since `U ∉ ⊥`, `U ≠ 1`, so there is a nonzero unit vector `Ψ` with `U Ψ ≠ Ψ`.
  have hU_ne_one : U ≠ 1 := fun h1 ↦ hU_not_bot (h1 ▸ one_mem (⊥ : VonNeumannAlgebra H))
  obtain ⟨v, hv⟩ : ∃ v : H, U v ≠ v := by
    by_contra hall; push Not at hall
    exact hU_ne_one (ContinuousLinearMap.ext hall)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hv (by simp [hv0])
  let Ψ : H := ‖v‖⁻¹ • v
  have hΨ_norm : ‖Ψ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hUΨ_ne : U Ψ ≠ Ψ := by
    intro heq
    apply hv
    have := congrArg (fun x : H ↦ ‖v‖ • x) heq
    simpa [Ψ, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne)] using this
  have hU_comm_A : ∀ a ∈ M_A, U * a = a * U := fun a ha ↦
    (VonNeumannAlgebra.mem_commutant_iff.mp
      (VonNeumannAlgebra.mem_center_iff.mp hU_center).2 a ha).symm
  have hU_comm_B : ∀ b ∈ M_B, U * b = b * U := fun b hb ↦
    (VonNeumannAlgebra.mem_commutant_iff.mp
      (hcomm (VonNeumannAlgebra.mem_center_iff.mp hU_center).1) b hb).symm
  refine ⟨u, Ψ, hΨ_norm, hUΨ_ne, hU_comm_A, hU_comm_B, fun a ha b hb ↦ ?_⟩
  have hU_star_mul : star U * U = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self u)
  have hU_ab : U * (a * b) = (a * b) * U := by
    rw [← mul_assoc, hU_comm_A a ha, mul_assoc, hU_comm_B b hb, ← mul_assoc]
  change ⟪U Ψ, (a * b) (U Ψ)⟫_ℂ = ⟪Ψ, (a * b) Ψ⟫_ℂ
  rw [← mul_apply_eq_comp, ← hU_ab, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, hU_star_mul, one_apply_eq_self]

/-! ### Haag Duality -/

/-- A pair of von Neumann algebras `M_A, M_B` on `H` satisfies **Haag duality** if `M_B = M_A'`. -/
def HasHaagDuality (M_A M_B : VonNeumannAlgebra H) : Prop :=
  M_B = M_A.commutant

/-- Definitional unfolding of `HasHaagDuality`. -/
theorem hasHaagDuality_def (M_A M_B : VonNeumannAlgebra H) :
    HasHaagDuality M_A M_B = (M_B = M_A.commutant) := rfl

/-- Characterization of `HasHaagDuality`. -/
@[simp, grind =]
theorem hasHaagDuality_iff {M_A M_B : VonNeumannAlgebra H} :
    HasHaagDuality M_A M_B ↔ M_B = M_A.commutant := Iff.rfl

/-- Haag duality `M_B = M_A'` is equivalent to `M_A = M_B'`. -/
theorem hasHaagDuality_comm_iff {M_A M_B : VonNeumannAlgebra H} :
    HasHaagDuality M_A M_B ↔ HasHaagDuality M_B M_A := by
  rw [hasHaagDuality_iff, hasHaagDuality_iff]
  exact ⟨fun h ↦ by rw [h, VonNeumannAlgebra.commutant_commutant],
    fun h ↦ by rw [h, VonNeumannAlgebra.commutant_commutant]⟩

/-- Haag duality implies `M_A` and `M_B` commute. -/
theorem HasHaagDuality.isCommutingPair {M_A M_B : VonNeumannAlgebra H}
    (h : HasHaagDuality M_A M_B) : IsCommutingPair M_A M_B := by
  rw [isCommutingPair_iff, h, VonNeumannAlgebra.commutant_commutant]

/-- If `M_A` is a factor and Haag duality holds, then `M_B` is also a factor. -/
theorem HasHaagDuality.isFactor_right {M_A M_B : VonNeumannAlgebra H}
    (h : HasHaagDuality M_A M_B) (hfA : M_A.IsFactor) : M_B.IsFactor := by
  rw [h]; exact VonNeumannAlgebra.isFactor_commutant_iff.mpr hfA

/-- If `M_B` is a factor and Haag duality holds, then `M_A` is also a factor. -/
theorem HasHaagDuality.isFactor_left {M_A M_B : VonNeumannAlgebra H}
    (h : HasHaagDuality M_A M_B) (hfB : M_B.IsFactor) : M_A.IsFactor :=
  (hasHaagDuality_comm_iff.mp h).isFactor_right hfB

/-- If `M_A` is a factor and Haag duality holds, then local tomography holds. -/
theorem HasHaagDuality.hasLocalTomography_of_isFactor {M_A M_B : VonNeumannAlgebra H}
    (h : HasHaagDuality M_A M_B) (hfA : M_A.IsFactor) : HasLocalTomography M_A M_B := by
  rw [hasLocalTomography_iff, h]
  exact VonNeumannAlgebra.isFactor_iff_sup_commutant_eq_top.mp hfA

/-- When `M_A, M_B` commute and satisfy local tomography, `M_A ≤ M_B'` is an irreducible subfactor
inclusion (`M_A ≤ M_B'` with trivial relative commutant `M_A' ⊓ M_B' = ⊥`). -/
theorem isIrreducibleSubfactor_commutant_of_hasLocalTomography {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) (hloc : HasLocalTomography M_A M_B) :
    M_A.IsIrreducibleSubfactor M_B.commutant := by
  rw [VonNeumannAlgebra.isIrreducibleSubfactor_iff, VonNeumannAlgebra.relCommutant_def, inf_comm]
  exact ⟨hcomm, hasLocalTomography_iff_commutant_inf_eq_bot.mp hloc⟩

/-- For a commuting pair `M_A ≤ M_B'`, Haag duality fails if and only if the inclusion `M_A < M_B'`
is strict. -/
theorem not_hasHaagDuality_iff_lt_commutant {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) :
    ¬ HasHaagDuality M_A M_B ↔ M_A < M_B.commutant := by
  rw [hasHaagDuality_comm_iff, hasHaagDuality_iff, lt_iff_le_and_ne]
  exact ⟨fun hne ↦ ⟨hcomm, hne⟩, fun ⟨_, hne⟩ ↦ hne⟩

/-! ### Reduced States and the Uhlmann Property -/

/-- Two vectors `Ψ, Φ : H` induce the **same reduced functional (marginal)** on `M_A` if
`⟪Ψ, a Ψ⟫ = ⟪Φ, a Φ⟫` for every `a ∈ M_A`. -/
def HasSameMarginal (M_A : VonNeumannAlgebra H) (Ψ Φ : H) : Prop :=
  ∀ a ∈ M_A, ⟪Ψ, a Ψ⟫_ℂ = ⟪Φ, a Φ⟫_ℂ

/-- Definitional unfolding of `HasSameMarginal`. -/
theorem hasSameMarginal_def (M_A : VonNeumannAlgebra H) (Ψ Φ : H) :
    HasSameMarginal M_A Ψ Φ = ∀ a ∈ M_A, ⟪Ψ, a Ψ⟫_ℂ = ⟪Φ, a Φ⟫_ℂ := rfl

/-- Characterization of `HasSameMarginal`. -/
@[simp, grind =]
theorem hasSameMarginal_iff {M_A : VonNeumannAlgebra H} {Ψ Φ : H} :
    HasSameMarginal M_A Ψ Φ ↔ ∀ a ∈ M_A, ⟪Ψ, a Ψ⟫_ℂ = ⟪Φ, a Φ⟫_ℂ := Iff.rfl

/-- `HasSameMarginal` is reflexive. -/
theorem hasSameMarginal_refl (M_A : VonNeumannAlgebra H) (Ψ : H) :
    HasSameMarginal M_A Ψ Ψ := fun _ _ ↦ rfl

/-- `HasSameMarginal` is symmetric. -/
theorem HasSameMarginal.symm {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (h : HasSameMarginal M_A Ψ Φ) : HasSameMarginal M_A Φ Ψ :=
  fun a ha ↦ (h a ha).symm

/-- `HasSameMarginal` is transitive. -/
theorem HasSameMarginal.trans {M_A : VonNeumannAlgebra H} {Ψ Φ Ξ : H}
    (h1 : HasSameMarginal M_A Ψ Φ) (h2 : HasSameMarginal M_A Φ Ξ) :
    HasSameMarginal M_A Ψ Ξ :=
  fun a ha ↦ (h1 a ha).trans (h2 a ha)

/-- Vectors with the same marginal on `M_A` have equal norms (evaluating at `1 ∈ M_A`). -/
theorem HasSameMarginal.norm_eq {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (h : HasSameMarginal M_A Ψ Φ) : ‖Ψ‖ = ‖Φ‖ := by
  have h1 := h 1 (one_mem M_A)
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h1
  have hsq : ‖Ψ‖ ^ 2 = ‖Φ‖ ^ 2 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg Ψ, norm_nonneg Φ]

/-- Acting by a unitary `w ∈ M_A'` preserves the reduced marginal on `M_A`. -/
theorem hasSameMarginal_of_unitary_commutant {M_A : VonNeumannAlgebra H}
    (w : unitary M_A.commutant) (Ψ : H) :
    HasSameMarginal M_A Ψ ((w : H →L[ℂ] H) Ψ) := by
  intro a ha
  let W : H →L[ℂ] H := (w : M_A.commutant.toStarSubalgebra)
  have hW : W ∈ M_A.commutant := (w : M_A.commutant.toStarSubalgebra).2
  have hW_star_mul : star W * W = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self w)
  have hWa : W * a = a * W := (VonNeumannAlgebra.mem_commutant_iff.mp hW a ha).symm
  change ⟪Ψ, a Ψ⟫_ℂ = ⟪W Ψ, a (W Ψ)⟫_ℂ
  rw [← mul_apply_eq_comp, ← hWa, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, hW_star_mul]
  rfl

/-- A pair of commuting von Neumann algebras `M_A, M_B` on `H` has the **Uhlmann property** if
whenever two pure state vectors `Φ, Ψ : H` (`‖Φ‖ = 1`, `‖Ψ‖ = 1`) satisfy
`⟪Ψ, a Ψ⟫ = ⟪Φ, a Φ⟫` for all `a ∈ M_A`, for every `ε > 0` there exists a unitary `u ∈ M_B`
such that `|⟪Ψ, u Φ⟫| ≥ 1 - ε`. -/
def HasUhlmannProperty (M_A M_B : VonNeumannAlgebra H) : Prop :=
  ∀ ⦃Φ Ψ : H⦄, ‖Φ‖ = 1 → ‖Ψ‖ = 1 → HasSameMarginal M_A Ψ Φ →
    ∀ ε : ℝ, 0 < ε → ∃ u : unitary M_B, 1 - ε ≤ ‖⟪Ψ, (u : H →L[ℂ] H) Φ⟫_ℂ‖

/-- Definitional unfolding of `HasUhlmannProperty`. -/
theorem hasUhlmannProperty_def (M_A M_B : VonNeumannAlgebra H) :
    HasUhlmannProperty M_A M_B =
      (∀ ⦃Φ Ψ : H⦄, ‖Φ‖ = 1 → ‖Ψ‖ = 1 → HasSameMarginal M_A Ψ Φ →
        ∀ ε : ℝ, 0 < ε → ∃ u : unitary M_B, 1 - ε ≤ ‖⟪Ψ, (u : H →L[ℂ] H) Φ⟫_ℂ‖) := rfl

/-- Characterization of `HasUhlmannProperty`. -/
@[grind =]
theorem hasUhlmannProperty_iff {M_A M_B : VonNeumannAlgebra H} :
    HasUhlmannProperty M_A M_B ↔
      ∀ ⦃Φ Ψ : H⦄, ‖Φ‖ = 1 → ‖Ψ‖ = 1 → HasSameMarginal M_A Ψ Φ →
        ∀ ε : ℝ, 0 < ε → ∃ u : unitary M_B, 1 - ε ≤ ‖⟪Ψ, (u : H →L[ℂ] H) Φ⟫_ℂ‖ := Iff.rfl

/-- **Weakly-dense unitary subgroup invariance**: if `G_B` is a subgroup of `unitary M_B` whose
image in `H →WOT[ℂ] H` is dense in `unitary M_B`, then `(M_A, M_B)` has the Uhlmann property if
and only if the approximating unitaries can always be chosen from `G_B`. -/
theorem hasUhlmannProperty_iff_of_dense_unitary_wot {M_A M_B : VonNeumannAlgebra H}
    (G_B : Subgroup (unitary M_B))
    (hdense : ((fun u : unitary M_B ↦ (u : H →L[ℂ] H)) '' Set.univ) ⊆
      ContinuousLinearMapWOT.toCLM ''
        closure ((fun u : G_B ↦ ContinuousLinearMapWOT.ofCLM ((u : unitary M_B) : H →L[ℂ] H)) ''
          Set.univ)) :
    HasUhlmannProperty M_A M_B ↔
      ∀ ⦃Φ Ψ : H⦄, ‖Φ‖ = 1 → ‖Ψ‖ = 1 → HasSameMarginal M_A Ψ Φ →
        ∀ ε : ℝ, 0 < ε → ∃ u : G_B, 1 - ε ≤ ‖⟪Ψ, ((u : unitary M_B) : H →L[ℂ] H) Φ⟫_ℂ‖ := by
  refine ⟨fun hUhl Φ Ψ hΦ hΨ hmarg ε hε ↦ ?_,
    fun hGB Φ Ψ hΦ hΨ hmarg ε hε ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hUhl hΦ hΨ hmarg (ε / 2) (half_pos hε)
    obtain ⟨T, hT_cl, hT_eq⟩ := hdense ⟨u₀, Set.mem_univ u₀, rfl⟩
    have hcont : Continuous fun S : H →WOT[ℂ] H ↦
        ‖⟪Ψ, ContinuousLinearMapWOT.toCLM S Φ⟫_ℂ - ⟪Ψ, ContinuousLinearMapWOT.toCLM T Φ⟫_ℂ‖ :=
      ((continuous_sub_right ⟪Ψ, ContinuousLinearMapWOT.toCLM T Φ⟫_ℂ).comp
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id Φ Ψ)).norm
    have hball : {S : H →WOT[ℂ] H |
        ‖⟪Ψ, ContinuousLinearMapWOT.toCLM S Φ⟫_ℂ - ⟪Ψ, ContinuousLinearMapWOT.toCLM T Φ⟫_ℂ‖ <
          ε / 2} ∈ nhds T :=
      (isOpen_lt hcont continuous_const).mem_nhds (by simp [half_pos hε])
    obtain ⟨_, hdiff, u, -, rfl⟩ := mem_closure_iff_nhds.mp hT_cl _ hball
    rw [Set.mem_ofPred_eq, ContinuousLinearMapWOT.toCLM_ofCLM, hT_eq] at hdiff
    refine ⟨u, ?_⟩
    have htri : ‖⟪Ψ, (u₀ : H →L[ℂ] H) Φ⟫_ℂ‖ ≤
        ‖⟪Ψ, ((u : unitary M_B) : H →L[ℂ] H) Φ⟫_ℂ‖ +
          ‖⟪Ψ, ((u : unitary M_B) : H →L[ℂ] H) Φ⟫_ℂ - ⟪Ψ, (u₀ : H →L[ℂ] H) Φ⟫_ℂ‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_add_norm_sub' ⟪Ψ, (u₀ : H →L[ℂ] H) Φ⟫_ℂ
        ⟪Ψ, ((u : unitary M_B) : H →L[ℂ] H) Φ⟫_ℂ
    linarith
  · obtain ⟨u, hu⟩ := hGB hΦ hΨ hmarg ε hε
    exact ⟨(u : unitary M_B), hu⟩

/-- **Strongly-dense unitary subgroup invariance**: if `G_B` is a subgroup of `unitary M_B` whose
image in `H →Lₚₜ[ℂ] H` is dense in `unitary M_B`, then `(M_A, M_B)` has the Uhlmann property if
and only if the approximating unitaries can always be chosen from `G_B`. -/
theorem hasUhlmannProperty_iff_of_dense_unitary_sot {M_A M_B : VonNeumannAlgebra H}
    (G_B : Subgroup (unitary M_B))
    (hdense : ((fun u : unitary M_B ↦ (u : H →L[ℂ] H)) '' Set.univ) ⊆
      (fun T : H →Lₚₜ[ℂ] H ↦ (T : H →L[ℂ] H)) ''
        closure ((fun u : G_B ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
            ((u : unitary M_B) : H →L[ℂ] H)) '' Set.univ)) :
    HasUhlmannProperty M_A M_B ↔
      ∀ ⦃Φ Ψ : H⦄, ‖Φ‖ = 1 → ‖Ψ‖ = 1 → HasSameMarginal M_A Ψ Φ →
        ∀ ε : ℝ, 0 < ε → ∃ u : G_B, 1 - ε ≤ ‖⟪Ψ, ((u : unitary M_B) : H →L[ℂ] H) Φ⟫_ℂ‖ := by
  refine hasUhlmannProperty_iff_of_dense_unitary_wot G_B fun x hx ↦ ?_
  obtain ⟨T, hT_cl, hT_eq⟩ := hdense hx
  refine ⟨ContinuousLinearMapWOT.ofCLM (T : H →L[ℂ] H), ?_, hT_eq⟩
  have hmap := mem_closure_image
    (ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM).continuousAt hT_cl
  refine closure_mono ?_ hmap
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  exact ⟨u, Set.mem_univ u, rfl⟩

end BipartiteAlgebras

end Papers.arxiv_2509_12911
