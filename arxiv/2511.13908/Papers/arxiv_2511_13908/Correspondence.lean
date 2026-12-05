module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13908.SphericalCharacters

import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Bijective Correspondence and Equivalence of Delsarte/Turán Extremal Problems

This module formalizes Section 3 and Sections 4.1–4.2 of Ramabulana's paper *"Delsarte-Type
Extremal Problems and Convolution Roots on Homogeneous Spaces"* (`arXiv:2511.13908v1`):

* Kernel `G`-invariance identities, support equivariance `supp_g Φ = g • supp_1 Φ`, and a formal
  counterexample to the literal claim `supp_g Φ = supp_h Φ` (`main.tex:255`, logged in
  `README.md#formalization-notes`).
* **Theorem 3 (`correspondence_complex`, `correspondence_real`, `main.tex:298-307`)**: bijective
  correspondence `J` between continuous positive definite `K`-bi-invariant functions on `G` and
  continuous positive definite `G`-invariant kernels on `G ⧸ K`.
* **Lemma 4 (`G_invconv`, `main.tex:315-317`)**: `G`-invariance of kernel convolution `Φ₁ * Φ₂`.
* **Theorem 5 (`preservesconvolution`, `main.tex:334-336`)**: `J(φ₁ * φ₂) = J(φ₁) * J(φ₂)`.
* **Theorem 6 (`support_diag_one_iff`, `support_sign_iff`, `support_integral_eq`,
  `main.tex:389-399`)**: normalization, sign, and quotient-integral preservation under `J`.
* Basepoint independence (`main.tex:440-445`, `\eqref{independence}`), **Theorem 7
  (`turanconstants`, `main.tex:476-481`)**: `𝒞_{G/K}(U, V) = 𝒞_G^K(U, V)`, and **Corollary 8
  (`turanconstants_turan`, `main.tex:482-487`)**: `𝒯_{G/K}(U) = 𝒯_G^K(U)`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ComplexOrder Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. `G`-Invariant Kernel Properties, Support Equivariance, and `L255` Counterexample -/

/-- If `Φ` is `G`-invariant, then `Φ(xK, yK) = Φ(1K, x⁻¹ y K)` (`main.tex:251`). -/
theorem IsGInvariantKernel.apply_mk_eq_one_inv_mul {G E : Type*} [Group G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → E} (hΦ : IsGInvariantKernel K Φ) (x y : G) :
    Φ (QuotientGroup.mk x) (QuotientGroup.mk y) =
      Φ (QuotientGroup.mk 1) (QuotientGroup.mk (x⁻¹ * y)) := by
  have h := (isGInvariantKernel_iff.mp hΦ) x⁻¹ (QuotientGroup.mk x) (QuotientGroup.mk y)
  simpa [QuotientGroup.mk_mul] using h.symm

/-- Positive part `Φ_+` of a `G`-invariant real kernel is `G`-invariant (`main.tex:257`). -/
theorem IsGInvariantKernel.posPart {G : Type*} [Group G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} (hΦ : IsGInvariantKernel K Φ) :
    IsGInvariantKernel K (fun p q ↦ posPartFun (Φ p) q) := by
  rw [isGInvariantKernel_iff] at hΦ ⊢
  intro g x y
  simp [posPartFun_apply, hΦ g x y]

/-- Negative part `Φ_-` of a `G`-invariant real kernel is `G`-invariant (`main.tex:257`). -/
theorem IsGInvariantKernel.negPart {G : Type*} [Group G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} (hΦ : IsGInvariantKernel K Φ) :
    IsGInvariantKernel K (fun p q ↦ negPartFun (Φ p) q) := by
  rw [isGInvariantKernel_iff] at hΦ ⊢
  intro g x y
  simp [negPartFun_apply, hΦ g x y]

/-- Sharp equivariance law for `kernelSupportAt` (`main.tex:253-256`, repaired): for a
`G`-invariant kernel `Φ`, `supp_g Φ = g • supp_1 Φ`. -/
theorem IsGInvariantKernel.kernelSupportAt_eq_smul {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Zero E] {K : Subgroup G} {Φ : (G ⧸ K) → (G ⧸ K) → E}
    (hΦ : IsGInvariantKernel K Φ) (g : G) :
    kernelSupportAt K Φ g = g • kernelSupport K Φ := by
  rw [kernelSupport_def, kernelSupportAt_def, kernelSupportAt_def]
  have hset : {x : G | Φ (QuotientGroup.mk g) (QuotientGroup.mk x) ≠ 0} =
      (Homeomorph.mulLeft g) '' {y : G | Φ (QuotientGroup.mk 1) (QuotientGroup.mk y) ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, Homeomorph.coe_mulLeft, mem_image]
    constructor
    · intro hx
      refine ⟨g⁻¹ * x, ?_, by group⟩
      rwa [← hΦ.apply_mk_eq_one_inv_mul g x]
    · rintro ⟨y, hy, rfl⟩
      rwa [hΦ.apply_mk_eq_one_inv_mul g (g * y), inv_mul_cancel_left]
  rw [hset, ← Homeomorph.image_closure (Homeomorph.mulLeft g)]
  rfl

/-- If `Φ` is `G`-invariant and `Φ(xK, yK) ≠ 0`, then `x⁻¹ y ∈ supp Φ` (`main.tex:256`). -/
theorem IsGInvariantKernel.inv_mul_mem_kernelSupport {G E : Type*} [Group G] [TopologicalSpace G]
    [Zero E] {K : Subgroup G} {Φ : (G ⧸ K) → (G ⧸ K) → E}
    (hΦ : IsGInvariantKernel K Φ) {x y : G}
    (hne : Φ (QuotientGroup.mk x) (QuotientGroup.mk y) ≠ 0) :
    x⁻¹ * y ∈ kernelSupport K Φ := by
  rw [kernelSupport_def, kernelSupportAt_def]
  apply subset_closure
  rw [mem_ofPred_eq, ← hΦ.apply_mk_eq_one_inv_mul x y]
  exact hne

/-- Non-vacuity witness for the standing locally compact group / compact subgroup hypotheses of
the `main.tex:255` support counterexample (`G = ℤˣ`, `K = ⊥`). -/
theorem nonvacuous_standing_kernelSupportAt :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (K : Subgroup G) (_ : CompactSpace K),
      (P1G_quot G K).Nonempty := by
  refine ⟨ℤˣ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⊥, inferInstance, ⟨fun _ _ ↦ 1, ?_⟩⟩
  rw [mem_P1G_quot_iff, mem_PG_quot_iff]
  refine ⟨⟨continuous_const, ?_, isGInvariantKernel_iff.mpr fun _ _ _ ↦ rfl⟩, fun _ ↦ rfl⟩
  rw [isPDKernel_iff]
  intro n _ a
  simp only [Complex.ofReal_one]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (1 : ℂ) * a i * star (a j)) =
      (∑ i : Fin n, a i) * star (∑ j : Fin n, a j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.mul_sum]
  rw [hsum, mul_comm]
  exact star_mul_self_nonneg (∑ i, a i)

/-- **Counterexample to `main.tex:255` (`README.md#formalization-notes`)**: on the locally compact
group `G = ℤˣ` with
compact subgroup `K = ⊥`, there exist a normalized continuous positive definite `G`-invariant
kernel `Φ ∈ P_1^G(G / K)` and elements `g, h ∈ G` such that `supp_g Φ ≠ supp_h Φ`. -/
theorem exists_P1G_quot_kernelSupportAt_ne :
    ∃ Φ ∈ P1G_quot ℤˣ ⊥, ∃ g h : ℤˣ, kernelSupportAt ⊥ Φ g ≠ kernelSupportAt ⊥ Φ h := by
  let φ : ℤˣ → ℝ := Group.diracIndicator ℤˣ
  have hφ_bi : TauCeti.IsBiInvariant (⊥ : Subgroup ℤˣ) φ := TauCeti.isBiInvariant_bot φ
  let Φ := kernelOfBiInvariant (⊥ : Subgroup ℤˣ) φ hφ_bi
  have hφ_pd : Group.IsPositiveType (fun x : ℤˣ ↦ (φ x : ℂ)) := by
    have heq : (fun x : ℤˣ ↦ (φ x : ℂ)) = Group.diracIndicator ℤˣ := by
      ext x
      by_cases hx : x = 1
      · subst hx; simp [φ]
      · simp [φ, Group.diracIndicator_of_ne_one hx]
    rw [heq]
    exact Group.IsPositiveType.diracIndicator
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    let qmap : ℤˣ × ℤˣ → (ℤˣ ⧸ (⊥ : Subgroup ℤˣ)) × (ℤˣ ⧸ (⊥ : Subgroup ℤˣ)) :=
      Prod.map QuotientGroup.mk QuotientGroup.mk
    have hq : Topology.IsQuotientMap qmap :=
      (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
    rw [hq.continuous_iff]
    exact continuous_of_discreteTopology
  have hΦ_mem : Φ ∈ P1G_quot ℤˣ ⊥ := by
    rw [mem_P1G_quot_iff, mem_PG_quot_iff]
    refine ⟨⟨hΦ_cont, ?_, isGInvariantKernel_iff.mpr fun g p q ↦ ?_⟩, fun q ↦ ?_⟩
    · rw [isPDKernel_iff]
      intro n x a
      choose y hy using fun i : Fin n ↦ QuotientGroup.mk_surjective (x i)
      simp_rw [← hy, Φ, kernelOfBiInvariant_mk]
      exact isPDKernel_iff.mp ((isPDKernel_inv_mul_iff_isPositiveType _).mpr hφ_pd) n y a
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      change kernelOfBiInvariant ⊥ φ hφ_bi (QuotientGroup.mk (g * x)) (QuotientGroup.mk (g * y)) =
        kernelOfBiInvariant ⊥ φ hφ_bi (QuotientGroup.mk x) (QuotientGroup.mk y)
      rw [kernelOfBiInvariant_mk, kernelOfBiInvariant_mk]
      congr 1
      group
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      simp [Φ, φ]
  refine ⟨Φ, hΦ_mem, 1, -1, fun heq ↦ ?_⟩
  have hmem1 : (1 : ℤˣ) ∈ kernelSupportAt ⊥ Φ 1 := by
    rw [kernelSupportAt_def]
    apply subset_closure
    rw [mem_ofPred_eq]
    dsimp only [Φ]
    rw [kernelOfBiInvariant_mk]
    simp [φ]
  rw [heq, kernelSupportAt_def, (isClosed_discrete _).closure_eq, mem_ofPred_eq] at hmem1
  dsimp only [Φ] at hmem1
  rw [kernelOfBiInvariant_mk] at hmem1
  apply hmem1
  have hne : (-1 : ℤˣ)⁻¹ * (1 : ℤˣ) ≠ 1 := by decide
  exact Group.diracIndicator_of_ne_one hne

/-! ### 2. Theorem 3: Bijective Correspondence -/

/-- Continuity of `Function.uncurry (kernelOfBiInvariant K φ hφ)` when `φ` is continuous. -/
theorem continuous_uncurry_kernelOfBiInvariant {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] (K : Subgroup G)
    {φ : G → E} (hφ_cont : Continuous φ) (hφ_bi : TauCeti.IsBiInvariant K φ) :
    Continuous (Function.uncurry (kernelOfBiInvariant K φ hφ_bi)) := by
  let qmap : G × G → (G ⧸ K) × (G ⧸ K) := Prod.map QuotientGroup.mk QuotientGroup.mk
  have hq : Topology.IsQuotientMap qmap :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  rw [hq.continuous_iff]
  have hcomp : Function.uncurry (kernelOfBiInvariant K φ hφ_bi) ∘ qmap =
      fun p : G × G ↦ φ (p.1⁻¹ * p.2) := by
    ext ⟨x, y⟩
    simp [qmap]
  rw [hcomp]
  exact hφ_cont.comp (continuous_fst.inv.mul continuous_snd)

/-- `kernelOfBiInvariant K φ hφ` is `G`-invariant (`main.tex:275-280`). -/
theorem isGInvariantKernel_kernelOfBiInvariant {G E : Type*} [Group G] (K : Subgroup G)
    (φ : G → E) (hφ_bi : TauCeti.IsBiInvariant K φ) :
    IsGInvariantKernel K (kernelOfBiInvariant K φ hφ_bi) := by
  rw [isGInvariantKernel_iff]
  intro g p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  change kernelOfBiInvariant K φ hφ_bi (QuotientGroup.mk (g * x)) (QuotientGroup.mk (g * y)) = _
  rw [kernelOfBiInvariant_mk, kernelOfBiInvariant_mk]
  congr 1
  group

/-- `kernelOfBiInvariant K φ hφ` is positive definite whenever `φ` is positive definite
(`main.tex:281-284`). -/
theorem isPDKernel_kernelOfBiInvariant {G : Type*} [Group G] (K : Subgroup G)
    {φ : G → ℂ} (hφ_pd : Group.IsPositiveType φ) (hφ_bi : TauCeti.IsBiInvariant K φ) :
    IsPDKernel (kernelOfBiInvariant K φ hφ_bi) := by
  rw [isPDKernel_iff]
  intro n p a
  choose x hx using fun i : Fin n ↦ QuotientGroup.mk_surjective (p i)
  simp_rw [← hx, kernelOfBiInvariant_mk]
  exact isPDKernel_iff.mp ((isPDKernel_inv_mul_iff_isPositiveType φ).mpr hφ_pd) n x a

/-- Continuity of `biInvariantOfKernel K Φ` when `Φ` is jointly continuous (`main.tex:289`). -/
theorem continuous_biInvariantOfKernel {G E : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] (K : Subgroup G) {Φ : (G ⧸ K) → (G ⧸ K) → E}
    (hΦ_cont : Continuous (Function.uncurry Φ)) :
    Continuous (biInvariantOfKernel K Φ) := by
  have heq : biInvariantOfKernel K Φ =
      Function.uncurry Φ ∘ fun g : G ↦ (QuotientGroup.mk 1, QuotientGroup.mk g) := by
    ext g
    simp [biInvariantOfKernel_apply]
  rw [heq]
  exact hΦ_cont.comp (continuous_const.prodMk QuotientGroup.continuous_mk)

/-- `biInvariantOfKernel K Φ` is `K`-bi-invariant when `Φ` is `G`-invariant (`main.tex:290-293`).
-/
theorem isBiInvariant_biInvariantOfKernel {G E : Type*} [Group G] (K : Subgroup G)
    {Φ : (G ⧸ K) → (G ⧸ K) → E} (hΦ_inv : IsGInvariantKernel K Φ) :
    TauCeti.IsBiInvariant K (biInvariantOfKernel K Φ) := by
  rw [TauCeti.isBiInvariant_iff]
  intro g k₁ k₂
  rw [biInvariantOfKernel_apply, biInvariantOfKernel_apply]
  have h1 : QuotientGroup.mk ((k₁ : G) * g * (k₂ : G)) =
      (k₁ : G) • (QuotientGroup.mk g : G ⧸ K) := by
    change QuotientGroup.mk ((k₁ : G) * g * (k₂ : G)) = QuotientGroup.mk ((k₁ : G) * g)
    exact QuotientGroup.eq.mpr (by simp [mul_assoc])
  have h0 : ((k₁ : G)⁻¹ • (QuotientGroup.mk 1 : G ⧸ K)) = QuotientGroup.mk 1 := by
    change QuotientGroup.mk ((k₁ : G)⁻¹ * 1) = QuotientGroup.mk 1
    exact QuotientGroup.eq.mpr (by simp)
  rw [h1,
    ← (isGInvariantKernel_iff.mp hΦ_inv) (k₁ : G)⁻¹ (QuotientGroup.mk 1)
      ((k₁ : G) • QuotientGroup.mk g),
    inv_smul_smul, h0]

/-- `biInvariantOfKernel K Φ` is positive definite when `Φ` is `G`-invariant and positive definite
(`main.tex:294-297`). -/
theorem isPositiveType_biInvariantOfKernel {G : Type*} [Group G] (K : Subgroup G)
    {Φ : (G ⧸ K) → (G ⧸ K) → ℂ} (hΦ_pd : IsPDKernel Φ) (hΦ_inv : IsGInvariantKernel K Φ) :
    Group.IsPositiveType (biInvariantOfKernel K Φ) := by
  rw [← isPDKernel_inv_mul_iff_isPositiveType, isPDKernel_iff]
  intro n x a
  have h_eq : ∀ i j : Fin n,
      biInvariantOfKernel K Φ ((x i)⁻¹ * x j) =
        Φ (QuotientGroup.mk (x i)) (QuotientGroup.mk (x j)) := fun i j ↦ by
    rw [biInvariantOfKernel_apply, ← hΦ_inv.apply_mk_eq_one_inv_mul (x i) (x j)]
  simp_rw [h_eq]
  exact isPDKernel_iff.mp hΦ_pd n (fun i ↦ QuotientGroup.mk (x i)) a

/-- Left-inverse identity `biInvariantOfKernel K (kernelOfBiInvariant K φ hφ) = φ`. -/
@[simp]
theorem biInvariantOfKernel_kernelOfBiInvariant {G E : Type*} [Group G] (K : Subgroup G)
    (φ : G → E) (hφ : TauCeti.IsBiInvariant K φ) :
    biInvariantOfKernel K (kernelOfBiInvariant K φ hφ) = φ := by
  ext g
  rw [biInvariantOfKernel_apply, kernelOfBiInvariant_mk, inv_one, one_mul]

/-- Right-inverse identity `kernelOfBiInvariant K (biInvariantOfKernel K Φ) _ = Φ` for any
`G`-invariant kernel `Φ`. -/
theorem kernelOfBiInvariant_biInvariantOfKernel {G E : Type*} [Group G] (K : Subgroup G)
    {Φ : (G ⧸ K) → (G ⧸ K) → E} (hΦ : IsGInvariantKernel K Φ) :
    kernelOfBiInvariant K (biInvariantOfKernel K Φ) (isBiInvariant_biInvariantOfKernel K hΦ) = Φ :=
  by
  ext p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [kernelOfBiInvariant_mk, biInvariantOfKernel_apply, ← hΦ.apply_mk_eq_one_inv_mul x y]

/-- **Theorem 3, complex-valued (`correspondence_complex`, `main.tex:298-307`)**: bijective
correspondence between continuous positive definite `K`-bi-invariant functions `φ : G → ℂ` and
continuous positive definite `G`-invariant kernels `Φ : (G ⧸ K) → (G ⧸ K) → ℂ`. -/
def correspondence_complex {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) : P_GK_complex G K ≃ PG_quotComplex G K where
  toFun φ := ⟨kernelOfBiInvariant K φ.1 (mem_P_GK_complex_iff.mp φ.2).2.2, by
    obtain ⟨hcont, hpd, hbi⟩ := mem_P_GK_complex_iff.mp φ.2
    rw [mem_PG_quotComplex_iff]
    exact ⟨continuous_uncurry_kernelOfBiInvariant K hcont hbi,
      isPDKernel_kernelOfBiInvariant K hpd hbi,
      isGInvariantKernel_kernelOfBiInvariant K φ.1 hbi⟩⟩
  invFun Φ := ⟨biInvariantOfKernel K Φ.1, by
    obtain ⟨hcont, hpd, hinv⟩ := mem_PG_quotComplex_iff.mp Φ.2
    rw [mem_P_GK_complex_iff]
    exact ⟨continuous_biInvariantOfKernel K hcont,
      isPositiveType_biInvariantOfKernel K hpd hinv,
      isBiInvariant_biInvariantOfKernel K hinv⟩⟩
  left_inv φ := Subtype.ext (biInvariantOfKernel_kernelOfBiInvariant K φ.1 _)
  right_inv Φ := Subtype.ext
    (kernelOfBiInvariant_biInvariantOfKernel K (mem_PG_quotComplex_iff.mp Φ.2).2.2)

/-- **Theorem 3, real-valued (`correspondence_real`, `main.tex:298-314`)**: bijective
correspondence `J : P(G, K) ≃ P^G(G / K)`. -/
def correspondence_real {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) : P_GK G K ≃ PG_quot G K where
  toFun φ := ⟨kernelOfBiInvariant K φ.1 (mem_P_GK_iff.mp φ.2).2.2, by
    obtain ⟨hcont, hpd, hbi⟩ := mem_P_GK_iff.mp φ.2
    rw [mem_PG_quot_iff]
    refine ⟨continuous_uncurry_kernelOfBiInvariant K hcont hbi, ?_,
      isGInvariantKernel_kernelOfBiInvariant K φ.1 hbi⟩
    have hbiℂ : TauCeti.IsBiInvariant K (fun g : G ↦ Complex.ofReal (φ.1 g)) := by
      rw [TauCeti.isBiInvariant_iff]
      intro g k₁ k₂
      exact congrArg Complex.ofReal (hbi.apply g k₁ k₂)
    have hcoe : (fun p q : G ⧸ K ↦ Complex.ofReal (kernelOfBiInvariant K φ.1 hbi p q)) =
        kernelOfBiInvariant K (fun g ↦ Complex.ofReal (φ.1 g)) hbiℂ := by
      ext p q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      simp
    rw [hcoe]
    exact isPDKernel_kernelOfBiInvariant K (isRealPositiveDefinite_iff.mp hpd) hbiℂ⟩
  invFun Φ := ⟨biInvariantOfKernel K Φ.1, by
    obtain ⟨hcont, hpd, hinv⟩ := mem_PG_quot_iff.mp Φ.2
    rw [mem_P_GK_iff]
    refine ⟨continuous_biInvariantOfKernel K hcont, ?_,
      isBiInvariant_biInvariantOfKernel K hinv⟩
    rw [isRealPositiveDefinite_iff]
    have hinvℂ : IsGInvariantKernel K (fun p q : G ⧸ K ↦ Complex.ofReal (Φ.1 p q)) :=
      isGInvariantKernel_iff.mpr fun g p q ↦
        congrArg Complex.ofReal ((isGInvariantKernel_iff.mp hinv) g p q)
    have heqℂ : (fun g : G ↦ Complex.ofReal (biInvariantOfKernel K Φ.1 g)) =
        biInvariantOfKernel K (fun p q : G ⧸ K ↦ Complex.ofReal (Φ.1 p q)) := by
      ext g
      simp [biInvariantOfKernel_apply]
    rw [heqℂ]
    exact isPositiveType_biInvariantOfKernel K hpd hinvℂ⟩
  left_inv φ := Subtype.ext (biInvariantOfKernel_kernelOfBiInvariant K φ.1 _)
  right_inv Φ := Subtype.ext
    (kernelOfBiInvariant_biInvariantOfKernel K (mem_PG_quot_iff.mp Φ.2).2.2)

@[simp]
theorem correspondence_real_apply_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (φ : P_GK G K) (x y : G) :
    (correspondence_real K φ).1 (QuotientGroup.mk x) (QuotientGroup.mk y) = φ.1 (x⁻¹ * y) := by
  simp [correspondence_real]

@[simp]
theorem correspondence_real_symm_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (Φ : PG_quot G K) (x : G) :
    ((correspondence_real K).symm Φ).1 x = Φ.1 (QuotientGroup.mk 1) (QuotientGroup.mk x) := by
  simp [correspondence_real]

/-- Positive linearity of `J` (`main.tex:386`): `J(s φ₁ + t φ₂) = s J(φ₁) + t J(φ₂)`. -/
theorem kernelOfBiInvariant_smul_add {G : Type*} [Group G] (K : Subgroup G)
    {φ₁ φ₂ : G → ℝ} (hφ₁ : TauCeti.IsBiInvariant K φ₁) (hφ₂ : TauCeti.IsBiInvariant K φ₂)
    (s t : ℝ) :
    kernelOfBiInvariant K (s • φ₁ + t • φ₂) ((hφ₁.smul s).add (hφ₂.smul t)) =
      s • kernelOfBiInvariant K φ₁ hφ₁ + t • kernelOfBiInvariant K φ₂ hφ₂ := by
  ext p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  simp

/-! ### 3. Lemma 4 (`G-invconv`) and Theorem 5 (`preservesconvolution`) -/

private lemma measurePreserving_quotSmul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)] (g : G) :
    MeasurePreserving (Homeomorph.smul g) (quotMeasure μ K) (quotMeasure μ K) := by
  have : SMulInvariantMeasure G (G ⧸ K) (quotMeasure μ K) :=
    quotMeasure_def μ K ▸ Measure.smulInvariantMeasure_map_quotientGroup_mk μ K
  refine ⟨(Homeomorph.smul g).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (Homeomorph.smul g).measurable hs]
  exact SMulInvariantMeasure.measure_preimage_smul g hs

/-- **Lemma 4 (`G_invconv`, `main.tex:315-317`)**: if `Φ₁, Φ₂ : G/K × G/K → ℝ` are `G`-invariant
kernels, then `Φ₁ * Φ₂` is also `G`-invariant. -/
theorem G_invconv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (K : Subgroup G) [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {Φ₁ Φ₂ : (G ⧸ K) → (G ⧸ K) → ℝ} (hΦ₁ : IsGInvariantKernel K Φ₁)
    (hΦ₂ : IsGInvariantKernel K Φ₂) :
    IsGInvariantKernel K (kernelConv μ K Φ₁ Φ₂) := by
  rw [isGInvariantKernel_iff] at hΦ₁ hΦ₂ ⊢
  intro g x y
  rw [kernelConv_apply, kernelConv_apply]
  have h1 : ∀ z : G ⧸ K, Φ₁ (g • x) z * Φ₂ z (g • y) = Φ₁ x (g⁻¹ • z) * Φ₂ (g⁻¹ • z) y :=
    fun z ↦ by rw [← hΦ₁ g⁻¹ (g • x) z, ← hΦ₂ g⁻¹ z (g • y), inv_smul_smul, inv_smul_smul]
  simp_rw [h1]
  exact (measurePreserving_quotSmul μ K g⁻¹).integral_comp (Homeomorph.smul g⁻¹).measurableEmbedding
    fun z ↦ Φ₁ x z * Φ₂ z y

/-- Real convolution `groupConvReal μ φ₁ φ₂` of `K`-bi-invariant functions is `K`-bi-invariant. -/
theorem isBiInvariant_groupConvReal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {K : Subgroup G} {φ₁ φ₂ : G → ℝ}
    (hφ₁ : TauCeti.IsBiInvariant K φ₁) (hφ₂ : TauCeti.IsBiInvariant K φ₂) :
    TauCeti.IsBiInvariant K (groupConvReal μ φ₁ φ₂) := by
  rw [TauCeti.isBiInvariant_iff]
  intro x k₁ k₂
  rw [groupConvReal_apply, groupConvReal_apply,
    ← integral_mul_left_eq_self (fun y ↦ φ₁ y * φ₂ (y⁻¹ * ((k₁ : G) * x * (k₂ : G)))) (k₁ : G)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : φ₁ ((k₁ : G) * y) = φ₁ y := hφ₁.mul_left y k₁
  have h2 : ((k₁ : G) * y)⁻¹ * ((k₁ : G) * x * (k₂ : G)) = y⁻¹ * x * (k₂ : G) := by group
  rw [h1, h2, hφ₂.mul_right (y⁻¹ * x) k₂]

/-- Inversion identity `(φ₁ * φ₂)(x⁻¹) = (φ₂ * φ₁)(x)` for real positive definite functions,
giving `(φ₁ * φ₂)(x⁻¹) = (φ₁ * φ₂)(x)` when `φ₁ * φ₂ = φ₂ * φ₁` (`main.tex:331-333`,
`\eqref{symmetry}`). -/
theorem groupConvReal_inv_eq_comm {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {φ₁ φ₂ : G → ℝ}
    (hφ₁ : IsRealPositiveDefinite φ₁) (hφ₂ : IsRealPositiveDefinite φ₂) (x : G) :
    groupConvReal μ φ₁ φ₂ x⁻¹ = groupConvReal μ φ₂ φ₁ x := by
  rw [groupConvReal_apply, groupConvReal_apply,
    ← integral_mul_left_eq_self (fun y ↦ φ₁ y * φ₂ (y⁻¹ * x⁻¹)) x⁻¹]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have h1 : (x⁻¹ * z)⁻¹ * x⁻¹ = z⁻¹ := by group
  have h2 : (x⁻¹ * z)⁻¹ = z⁻¹ * x := by group
  rw [h1, hφ₂.map_inv z, ← hφ₁.map_inv (x⁻¹ * z), h2, mul_comm]

/-- **Theorem 5 (`preservesconvolution`, `main.tex:334-336`)**: the correspondence `J` intertwines
group convolution with homogeneous-space kernel convolution:
`J(φ₁ * φ₂) = J(φ₁) * J(φ₂)`. -/
theorem preservesconvolution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (K : Subgroup G) [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {φ₁ φ₂ : G → ℝ} (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (hφ₁_bi : TauCeti.IsBiInvariant K φ₁) (hφ₂_bi : TauCeti.IsBiInvariant K φ₂) :
    kernelOfBiInvariant K (groupConvReal μ φ₁ φ₂) (isBiInvariant_groupConvReal μ hφ₁_bi hφ₂_bi) =
      kernelConv μ K (kernelOfBiInvariant K φ₁ hφ₁_bi) (kernelOfBiInvariant K φ₂ hφ₂_bi) := by
  let Φ₁ := kernelOfBiInvariant K φ₁ hφ₁_bi
  let Φ₂ := kernelOfBiInvariant K φ₂ hφ₂_bi
  have hΦ₁_cont : Continuous (Function.uncurry Φ₁) :=
    continuous_uncurry_kernelOfBiInvariant K hφ₁_cont hφ₁_bi
  have hΦ₂_cont : Continuous (Function.uncurry Φ₂) :=
    continuous_uncurry_kernelOfBiInvariant K hφ₂_cont hφ₂_bi
  ext p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [kernelOfBiInvariant_mk, groupConvReal_apply, kernelConv_apply, quotMeasure_def]
  have hint_cont : Continuous fun w : G ⧸ K ↦
      Φ₁ (QuotientGroup.mk x) w * Φ₂ w (QuotientGroup.mk y) :=
    (hΦ₁_cont.comp (continuous_const.prodMk continuous_id)).mul
      (hΦ₂_cont.comp (continuous_id.prodMk continuous_const))
  rw [MeasureTheory.integral_map_quotientGroup_mk_eq μ K
    hint_cont.measurable.aestronglyMeasurable]
  simp_rw [Φ₁, Φ₂, kernelOfBiInvariant_mk]
  rw [← integral_mul_left_eq_self (fun z ↦ φ₁ (x⁻¹ * z) * φ₂ (z⁻¹ * y)) x]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

/-! ### 4. Theorem 6: Diagonal Normalization, Sign, and Integral Identity -/

/-- **Theorem 6(i) (`support_diag_one_iff`, `main.tex:392`)**: for a `G`-invariant kernel `Φ` and
`φ(g) = Φ(K, gK)`, `(∀ g : G, Φ(gK, gK) = 1) ↔ φ(1) = 1`. -/
theorem support_diag_one_iff {G E : Type*} [Group G] [One E] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → E} (hΦ : IsGInvariantKernel K Φ) :
    (∀ g : G, Φ (QuotientGroup.mk g) (QuotientGroup.mk g) = 1) ↔
      biInvariantOfKernel K Φ 1 = 1 := by
  rw [biInvariantOfKernel_apply]
  refine ⟨fun h ↦ h 1, fun h g ↦ ?_⟩
  rw [hΦ.apply_mk_eq_one_inv_mul g g, inv_mul_cancel, h]

/-- **Theorem 6(ii) (`support_sign_iff`, `main.tex:393`)**: for `φ(g) = Φ(K, gK)`,
`Φ(K, gK) ≤ 0 ↔ φ(g) ≤ 0` and `0 ≤ Φ(K, gK) ↔ 0 ≤ φ(g)`. -/
theorem support_sign_iff {G E : Type*} [Group G] [Zero E] [LE E] (K : Subgroup G)
    (Φ : (G ⧸ K) → (G ⧸ K) → E) (g : G) :
    (Φ (QuotientGroup.mk 1) (QuotientGroup.mk g) ≤ 0 ↔ biInvariantOfKernel K Φ g ≤ 0) ∧
      (0 ≤ Φ (QuotientGroup.mk 1) (QuotientGroup.mk g) ↔ 0 ≤ biInvariantOfKernel K Φ g) := by
  simp [biInvariantOfKernel_apply]

/-- **Theorem 6(iii), complex-valued (`support_integral_eq_complex`, `main.tex:394-397`)**:
`∫_G φ(g) dμ(g) = ∫_{G/K} Φ(K, gK) dμ_{G/K}(gK)` for every continuous `G`-invariant kernel `Φ`
(including all `φ ∈ C_c^K(G)`). -/
theorem support_integral_eq_complex {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {Φ : (G ⧸ K) → (G ⧸ K) → ℂ} (hΦ_cont : Continuous (Function.uncurry Φ)) :
    ∫ g, biInvariantOfKernel K Φ g ∂μ =
      ∫ q : G ⧸ K, Φ (QuotientGroup.mk 1) q ∂(quotMeasure μ K) := by
  have hq_cont : Continuous fun q : G ⧸ K ↦ Φ (QuotientGroup.mk 1) q :=
    hΦ_cont.comp (continuous_const.prodMk continuous_id)
  rw [quotMeasure_def,
    MeasureTheory.integral_map_quotientGroup_mk_eq μ K hq_cont.measurable.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun g ↦ biInvariantOfKernel_apply K Φ g)

/-- **Theorem 6(iii), real-valued (`support_integral_eq_real`, `main.tex:394-397`)**:
`∫_G φ(g) dμ(g) = ∫_{G/K} Φ(K, gK) dμ_{G/K}(gK)` for every continuous real kernel `Φ` on `G ⧸ K`.
-/
theorem support_integral_eq_real {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} (hΦ_cont : Continuous (Function.uncurry Φ)) :
    ∫ g, biInvariantOfKernel K Φ g ∂μ =
      ∫ q : G ⧸ K, Φ (QuotientGroup.mk 1) q ∂(quotMeasure μ K) := by
  have hq_cont : Continuous fun q : G ⧸ K ↦ Φ (QuotientGroup.mk 1) q :=
    hΦ_cont.comp (continuous_const.prodMk continuous_id)
  rw [quotMeasure_def,
    MeasureTheory.integral_map_quotientGroup_mk_eq μ K hq_cont.measurable.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun g ↦ biInvariantOfKernel_apply K Φ g)

/-! ### 5. Basepoint Independence, Theorem 7 (`turanconstants`), and Corollary 8 -/

/-- Basepoint independence (`main.tex:440-445`, `\eqref{independence}`): for any `G`-invariant
kernel `Φ` on `G ⧸ K` and any `x ∈ G`,
`∫_{G/K} Φ(xK, q) dμ_{G/K}(q) = ∫_{G/K} Φ(1K, q) dμ_{G/K}(q)`. -/
theorem integral_quotMeasure_GInvariant_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} (hΦ : IsGInvariantKernel K Φ) (x : G) :
    ∫ q : G ⧸ K, Φ (QuotientGroup.mk x) q ∂(quotMeasure μ K) =
      ∫ q : G ⧸ K, Φ (QuotientGroup.mk 1) q ∂(quotMeasure μ K) := by
  have h1 : ∀ q : G ⧸ K,
      Φ (QuotientGroup.mk x) q = Φ (QuotientGroup.mk 1) (x⁻¹ • q) := fun q ↦ by
    have h := (isGInvariantKernel_iff.mp hΦ) x⁻¹ (QuotientGroup.mk x) q
    simpa [QuotientGroup.mk_mul] using h.symm
  simp_rw [h1]
  exact (measurePreserving_quotSmul μ K x⁻¹).integral_comp (Homeomorph.smul x⁻¹).measurableEmbedding
    fun q ↦ Φ (QuotientGroup.mk 1) q

/-- Positive/negative part support identity between `Φ` and `φ = biInvariantOfKernel K Φ`. -/
theorem kernelSupport_posNegPart_eq_tsupport {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup G) (Φ : (G ⧸ K) → (G ⧸ K) → ℝ) :
    kernelSupport K (fun p q ↦ posPartFun (Φ p) q) = tsupport (posPartFun (biInvariantOfKernel K Φ))
      ∧
    kernelSupport K (fun p q ↦ negPartFun (Φ p) q) =
      tsupport (negPartFun (biInvariantOfKernel K Φ)) := by
  refine ⟨?_, ?_⟩
  · rw [kernelSupport_def, kernelSupportAt_def, tsupport]
    congr 1
    ext x
    simp [posPartFun_apply, biInvariantOfKernel_apply]
  · rw [kernelSupport_def, kernelSupportAt_def, tsupport]
    congr 1
    ext x
    simp [negPartFun_apply, biInvariantOfKernel_apply]

/-- Bijection `F_GK K U V ≃ F_quot K U V` between Delsarte admissible classes on `G` and `G ⧸ K`
(`main.tex:476-490`). -/
def correspondence_F_GK_equiv_F_quot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (U V : Set G) :
    F_GK K U V ≃ F_quot K U V where
  toFun φ := ⟨(correspondence_real K ⟨φ.1, (mem_P1_GK_iff.mp (mem_F_GK_iff.mp φ.2).1).1⟩).1, by
    obtain ⟨hP1, hU, hV⟩ := mem_F_GK_iff.mp φ.2
    obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
    let Φ := (correspondence_real K ⟨φ.1, hP⟩).1
    have hΦ_PG : Φ ∈ PG_quot G K := (correspondence_real K ⟨φ.1, hP⟩).2
    have hΦ_inv : IsGInvariantKernel K Φ := (mem_PG_quot_iff.mp hΦ_PG).2.2
    have hbi_eq : biInvariantOfKernel K Φ = φ.1 :=
      biInvariantOfKernel_kernelOfBiInvariant K φ.1 (mem_P_GK_iff.mp hP).2.2
    rw [mem_F_quot_iff, mem_P1G_quot_iff]
    refine ⟨⟨hΦ_PG, fun q ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact (support_diag_one_iff hΦ_inv).mpr (by rwa [hbi_eq]) g
    · rw [(kernelSupport_posNegPart_eq_tsupport K Φ).1, hbi_eq]
      exact hU
    · rw [(kernelSupport_posNegPart_eq_tsupport K Φ).2, hbi_eq]
      exact hV⟩
  invFun Φ :=
    ⟨((correspondence_real K).symm ⟨Φ.1, (mem_P1G_quot_iff.mp (mem_F_quot_iff.mp Φ.2).1).1⟩).1, by
    obtain ⟨hP1G, hU, hV⟩ := mem_F_quot_iff.mp Φ.2
    obtain ⟨hPG, hdiag⟩ := mem_P1G_quot_iff.mp hP1G
    have hΦ_inv : IsGInvariantKernel K Φ.1 := (mem_PG_quot_iff.mp hPG).2.2
    rw [mem_F_GK_iff, mem_P1_GK_iff]
    refine ⟨⟨((correspondence_real K).symm ⟨Φ.1, hPG⟩).2, ?_⟩, ?_, ?_⟩
    · exact (support_diag_one_iff hΦ_inv).mp fun g ↦ hdiag (QuotientGroup.mk g)
    · change tsupport (posPartFun (biInvariantOfKernel K Φ.1)) ⊆ U
      rw [← (kernelSupport_posNegPart_eq_tsupport K Φ.1).1]
      exact hU
    · change tsupport (negPartFun (biInvariantOfKernel K Φ.1)) ⊆ V
      rw [← (kernelSupport_posNegPart_eq_tsupport K Φ.1).2]
      exact hV⟩
  left_inv φ := Subtype.ext (biInvariantOfKernel_kernelOfBiInvariant K φ.1
    (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp φ.2).1).1).2.2)
  right_inv Φ := Subtype.ext (kernelOfBiInvariant_biInvariantOfKernel K
    (mem_PG_quot_iff.mp (mem_P1G_quot_iff.mp (mem_F_quot_iff.mp Φ.2).1).1).2.2)

/-- **Theorem 7 (`turanconstants`, `main.tex:476-481`)**: equivalence of the Delsarte extremal
constants on `G ⧸ K` and `G`: `𝒞_{G/K}(U, V) = 𝒞_G^K(U, V)`. -/
theorem turanconstants {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)] (U V : Set G) :
    C_quot μ K U V = C_GK μ K U V := by
  rw [C_quot_def, C_GK_def]
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    let φ := correspondence_F_GK_equiv_F_quot K U V |>.symm ⟨Φ, hΦ⟩
    refine ⟨φ.1, φ.2, ?_⟩
    have hcont : Continuous (Function.uncurry Φ) :=
      (mem_PG_quot_iff.mp (mem_P1G_quot_iff.mp (mem_F_quot_iff.mp hΦ).1).1).1
    exact support_integral_eq_real μ K hcont
  · rintro ⟨φ, hφ, rfl⟩
    let Φ := correspondence_F_GK_equiv_F_quot K U V ⟨φ, hφ⟩
    refine ⟨Φ.1, Φ.2, ?_⟩
    have hcont : Continuous (Function.uncurry Φ.1) :=
      (mem_PG_quot_iff.mp (mem_P1G_quot_iff.mp (mem_F_quot_iff.mp Φ.2).1).1).1
    have hbi : biInvariantOfKernel K Φ.1 = φ :=
      biInvariantOfKernel_kernelOfBiInvariant K φ
        (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp hφ).1).1).2.2
    rw [← support_integral_eq_real μ K hcont, hbi]

/-- **Corollary 8 (`turanconstants_turan`, `main.tex:482-487`)**: equivalence of the Turán
extremal constants on `G ⧸ K` and `G`: `𝒯_{G/K}(U) = 𝒯_G^K(U)`. -/
theorem turanconstants_turan {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)] (U : Set G) :
    T_quot μ K U = T_GK μ K U := by
  rw [T_quot_eq_C_quot, T_GK_eq_C_GK]
  exact turanconstants μ K U U

end Papers.arxiv_2511_13908
