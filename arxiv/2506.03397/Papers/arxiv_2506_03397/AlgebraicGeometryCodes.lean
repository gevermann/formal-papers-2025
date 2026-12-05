module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import PaperLib.InformationTheory.Coding.HermitianDual
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

/-!
# Algebraic Geometry Codes, Canonical Duality, and Hermitian Self-Orthogonality

This module formalizes Section 2.2 of V. Nourozi, *"Reinforcement Learning Enhanced Greedy
Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$"* (`arXiv:2506.03397v1`), under standard
Lean axioms:

1. Functional Algebraic Geometry (Goppa) evaluation codes $C_{\mathcal{L}}(D, G)$
   (`TauCeti.Divisor.goppaEvalCode`) and differential Goppa codes $C_\Omega(D, G)$
   (`TauCeti.Divisor.goppaDiffCode`) over algebraic function fields.
2. Designed minimum distance $d^* = n - \deg(G)$ with $d(C_{\mathcal{L}}(D, G)) \ge d^*$,
   nonspecial Riemann–Roch dimension $k = \deg(G) - g + 1$ when $2g - 2 < \deg(G) < n$, Euclidean
   duality $C_{\mathcal{L}}(D, G)^\perp = C_\Omega(D, G) = C_{\mathcal{L}}(D, D - G + K)$ via a
   canonical Weil differential $\eta$ with constant nonzero local component $\eta_{P_i}(1) = c$,
   dual dimension $k^\perp = n - k$, and dual designed distance bound
   $d^\perp \ge \deg(G) - 2g + 2$.
3. The $q$-power Hermitian inner product $\langle a, b \rangle_H = \sum_{i=1}^n a_i b_i^q$,
   Hermitian dual $C^{\perp H}$, Hermitian self-orthogonality $C \subseteq C^{\perp H}$, and their
   bridges to `RingEquiv.galoisDual` and `Submodule.euclideanDual`.

## Main declarations

- `Papers.«arxiv-2506.03397».goppaDesignedDistance`,
  `Papers.«arxiv-2506.03397».goppaDualDesignedDistance`,
  `Papers.«arxiv-2506.03397».disjoint_support_goppaEvalDivisor_iff`,
  `Papers.«arxiv-2506.03397».goppaDesignedDistance_le_hammingMinDist_goppaEvalCode`,
  `Papers.«arxiv-2506.03397».finrank_goppaEvalCode_eq_degree_sub_genus_add_one`,
  `Papers.«arxiv-2506.03397».euclideanDual_goppaEvalCode_eq_goppaDiffCode`,
  `Papers.«arxiv-2506.03397».goppaDiffCode_eq_goppaEvalCode_of_isGreatest`,
  `Papers.«arxiv-2506.03397».euclideanDual_goppaEvalCode_eq_of_isGreatest`,
  `Papers.«arxiv-2506.03397».euclideanDual_goppaEvalCode_eq_of_weilDifferentialDivisor`,
  `Papers.«arxiv-2506.03397».finrank_euclideanDual_goppaEvalCode`,
  `Papers.«arxiv-2506.03397».goppaDualDesignedDistance_le_hammingMinDist_euclideanDual`.
- `Papers.«arxiv-2506.03397».powVec`, `Papers.«arxiv-2506.03397».hermitianInnerProduct`,
  `Papers.«arxiv-2506.03397».hermitianDualSet`,
  `Papers.«arxiv-2506.03397».IsHermitianSelfOrthogonal`,
  `Papers.«arxiv-2506.03397».hermitianDualSubmodule`,
  `Papers.«arxiv-2506.03397».mem_hermitianDualSubmodule_iff_mem_hermitianDualSet`,
  `Papers.«arxiv-2506.03397».isHermitianSelfOrthogonal_iff_le_galoisDual`,
  `Papers.«arxiv-2506.03397».two_mul_finrank_le_card_of_isHermitianSelfOrthogonal`,
  `Papers.«arxiv-2506.03397».hermitianInnerProduct_eq_codingTheory_hermitianInner`,
  `Papers.«arxiv-2506.03397».hermitianDualSubmodule_qFrobeniusEquiv_eq_hermitianDual`,
  `Papers.«arxiv-2506.03397».isHermitianSelfOrthogonal_iff_paperLib`.

## Source correspondence

- `new.tex` (`\label{sec:prelim}`, Section 2.2, lines 130–175):
  - `\label{def:AGcode}` (Definition 2.2 and AG code properties, lines 130–164):
    `disjoint_support_goppaEvalDivisor_iff`, `goppaDesignedDistance`, `goppaDualDesignedDistance`,
    `goppaDesignedDistance_le_hammingMinDist_goppaEvalCode`,
    `finrank_goppaEvalCode_eq_degree_sub_genus_add_one`,
    `euclideanDual_goppaEvalCode_eq_goppaDiffCode`,
    `goppaDiffCode_eq_goppaEvalCode_of_isGreatest`,
    `euclideanDual_goppaEvalCode_eq_of_isGreatest`,
    `euclideanDual_goppaEvalCode_eq_of_weilDifferentialDivisor`,
    `finrank_euclideanDual_goppaEvalCode`,
    `goppaDualDesignedDistance_le_hammingMinDist_euclideanDual`.
  - Hermitian Self-Orthogonality (lines 165–175):
    `hermitianInnerProduct`, `hermitianDualSet`, `IsHermitianSelfOrthogonal`,
    `hermitianDualSubmodule`, `mem_hermitianDualSubmodule_iff_mem_hermitianDualSet`,
    `isHermitianSelfOrthogonal_iff_le_galoisDual`,
    `two_mul_finrank_le_card_of_isHermitianSelfOrthogonal`.

-/

public section

open TauCeti
open TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2506_03397

/-! ### Algebraic Geometry (Goppa) codes, duals, and designed distances -/

section AlgebraicGeometryCodes

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- **Goppa designed distance** $d^* = n - \deg(G)$ of the algebraic geometry code
$C_{\mathcal{L}}(D, G)$ of length $n = |\iota|$. -/
noncomputable def goppaDesignedDistance (ι : Type*) [Fintype ι] (G : Divisor k F) : ℤ :=
  (Fintype.card ι : ℤ) - Divisor.degree G

/-- Definitional formula for `goppaDesignedDistance`. -/
@[simp, grind =]
theorem goppaDesignedDistance_def (ι : Type*) [Fintype ι] (G : Divisor k F) :
    goppaDesignedDistance ι G = (Fintype.card ι : ℤ) - Divisor.degree G := by
  rfl

variable [Fintype ι]

/-- Equivalence between support disjointness $\mathrm{supp}(G) \cap \mathrm{supp}(D) = \varnothing$
and the placewise vanishing condition $\forall i, G(P_i) = 0$ for $D = \sum_i P_i$. -/
theorem disjoint_support_goppaEvalDivisor_iff {P : ι → Place k F} {G : Divisor k F} :
    Disjoint G.support (Divisor.goppaEvalDivisor P).support ↔ ∀ i : ι, G.coeff (P i) = 0 := by
  rw [Finset.disjoint_iff_ne]
  refine ⟨fun h i ↦ ?_, fun h Q hQ R hR ↦ ?_⟩
  · by_contra hne
    have hmemG : P i ∈ G.support := WeilDivisor.mem_support_iff.mpr hne
    have hmemD : P i ∈ (Divisor.goppaEvalDivisor P).support :=
      Divisor.mem_support_goppaEvalDivisor.mpr ⟨i, rfl⟩
    exact h (P i) hmemG (P i) hmemD rfl
  · obtain ⟨i, rfl⟩ := Divisor.mem_support_goppaEvalDivisor.mp hR
    rintro rfl
    exact WeilDivisor.mem_support_iff.mp hQ (h i)

/-- **Dual Goppa designed distance** $d^{\perp *} = \deg(G) - 2g + 2$ of the dual code
$C_{\mathcal{L}}(D, G)^\perp$. -/
noncomputable def goppaDualDesignedDistance (G : Divisor k F) : ℤ :=
  Divisor.degree G - 2 * (genus k F : ℤ) + 2

/-- Definitional formula for `goppaDualDesignedDistance`. -/
@[simp, grind =]
theorem goppaDualDesignedDistance_def (G : Divisor k F) :
    goppaDualDesignedDistance G = Divisor.degree G - 2 * (genus k F : ℤ) + 2 := by
  rfl

/-- **Minimum distance lower bound $d \ge d^* = n - \deg(G)$** for the Algebraic Geometry code
$C_{\mathcal{L}}(D, G)$. -/
theorem goppaDesignedDistance_le_hammingMinDist_goppaEvalCode [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hne : Divisor.goppaEvalCode hP hG ≠ ⊥) :
    goppaDesignedDistance ι G ≤
      (Set.hammingMinDist (Divisor.goppaEvalCode hP hG : Set (ι → k)) : ℤ) :=
  Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hG hne

/-- **Riemann–Roch dimension formula $k = \dim_{\mathbb{F}_q} C_{\mathcal{L}}(D, G) =
\deg(G) - g + 1$** when $2g - 2 < \deg(G) < n$. -/
theorem finrank_goppaEvalCode_eq_degree_sub_genus_add_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hlow : 2 * (genus k F : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card ι) :
    (Module.finrank k (Divisor.goppaEvalCode hP hG) : ℤ) =
      Divisor.degree G - (genus k F : ℤ) + 1 := by
  have h := Divisor.finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hG hlow hhigh
  linarith

/-- **Euclidean dual characterization $C_{\mathcal{L}}(D, G)^\perp = C_\Omega(D, G)$**:
the Euclidean dual of the functional Goppa code is the differential Goppa code. -/
theorem euclideanDual_goppaEvalCode_eq_goppaDiffCode
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    Submodule.euclideanDual (Divisor.goppaEvalCode hP hG) = Divisor.goppaDiffCode P G :=
  (Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG).symm

/-- Local additive commutative group instance on `Module.Dual R M`. -/
local instance instAddCommGroupModuleDual {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M] :
    AddCommGroup (Module.Dual R M) := LinearMap.addCommGroup

private theorem valuation_le_exp_neg_one_of_lt_one {Q : Place k F} {x : F}
    (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]; omega

private theorem repartitionDualComponent_apply_eq_evalAtRational_mul
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) :=
    hDQ ▸ valuation_le_exp_neg_one_of_lt_one (Q.valuation_sub_evalAtRational_lt_one hQ z)
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill; exact hkill

/-- **Identification of the differential Goppa code $C_\Omega(D, G)$ with the functional Goppa code
$C_{\mathcal{L}}(D, D - G + K)$** via a canonical Weil differential $\eta$ with divisor $K$ having
simple poles at the evaluation places $P_i$ and constant nonzero local component
$\eta_{P_i}(1) = c \neq 0$. -/
theorem goppaDiffCode_eq_goppaEvalCode_of_isGreatest
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G K : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hDK : ∀ i, (Divisor.goppaEvalDivisor P - G + K).coeff (P i) = 0)
    {η : Module.Dual k ↥(repartitionSpace k F)}
    (hK : IsGreatest {D : Divisor k F | η ∈ weilDifferentialFiltration D} K)
    {c : k} (hc0 : c ≠ 0) (hc : ∀ i, repartitionDualComponent η (P i) 1 = c) :
    Divisor.goppaDiffCode P G = Divisor.goppaEvalCode hP hDK := by
  have hKpole : ∀ i, K.coeff (P i) = -1 := fun i ↦ by
    have h1 := hDK i
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      Divisor.coeff_goppaEvalDivisor_apply hPinj i, hG i] at h1
    omega
  have hdiv_eq : K - (G - Divisor.goppaEvalDivisor P) = Divisor.goppaEvalDivisor P - G + K := by
    abel
  have hmap_apply (f : riemannRochSpace (Divisor.goppaEvalDivisor P - G + K)) :
      ∃ ω : ↥(weilDifferentialFiltration (G - Divisor.goppaEvalDivisor P)),
        ω.1 = repartitionDualMul hF f.1 η ∧
        Divisor.goppaDiffLinearMap P G ω = c • Divisor.goppaEvalLinearMap hP hDK f := by
    have hf' : f.1 ∈ riemannRochSpace (K - (G - Divisor.goppaEvalDivisor P)) := hdiv_eq.symm ▸ f.2
    have hωmem : repartitionDualMul hF f.1 η ∈
        weilDifferentialFiltration (G - Divisor.goppaEvalDivisor P) :=
      (repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace hF hK
        (G - Divisor.goppaEvalDivisor P) f.1).mpr hf'
    refine ⟨⟨repartitionDualMul hF f.1 η, hωmem⟩, rfl, funext fun i ↦ ?_⟩
    rw [Divisor.goppaDiffLinearMap_apply, repartitionDualComponent_repartitionDualMul, mul_one,
      Pi.smul_apply, smul_eq_mul, Divisor.goppaEvalLinearMap_apply]
    have hcomp := repartitionDualComponent_apply_eq_evalAtRational_mul hK.1 (hP i) (hKpole i)
      ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace (hDK i) f.2⟩
    rw [hcomp, hc i, mul_comm]
  ext v
  rw [Divisor.mem_goppaDiffCode_iff, Divisor.mem_goppaEvalCode_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, rfl⟩
    let e := riemannRochSpaceEquivWeilDifferentialFiltration hF hex hK
      (G - Divisor.goppaEvalDivisor P)
    let f := e.symm ω
    let f₀ : riemannRochSpace (Divisor.goppaEvalDivisor P - G + K) := ⟨f.1, hdiv_eq ▸ f.2⟩
    obtain ⟨ω₀, hω₀_eq, hω₀_val⟩ := hmap_apply f₀
    have hef : (e f : Module.Dual k ↥(repartitionSpace k F)) = repartitionDualMul hF f.1 η :=
      riemannRochSpaceEquivWeilDifferentialFiltration_apply hF hex hK
        (G - Divisor.goppaEvalDivisor P) f
    have hω_val : ω.1 = (e f : Module.Dual k ↥(repartitionSpace k F)) :=
      congrArg Subtype.val (e.apply_symm_apply ω).symm
    have hω_eq : ω = ω₀ := Subtype.ext ((hω_val.trans hef).trans hω₀_eq.symm)
    refine ⟨c • f₀, ?_⟩
    rw [map_smul, hω_eq, hω₀_val]
  · rintro ⟨f, rfl⟩
    obtain ⟨ω₀, _, hω₀_val⟩ := hmap_apply (c⁻¹ • f)
    refine ⟨ω₀, ?_⟩
    rw [hω₀_val, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- **Canonical-divisor characterization of the Euclidean dual of a Goppa evaluation code**:
$C_{\mathcal{L}}(D, G)^\perp = C_{\mathcal{L}}(D, D - G + K)$ whenever $K$ is the greatest
bounding divisor of a Weil differential $\eta$ with constant nonzero local component
$\eta_{P_i}(1) = c \neq 0$ at the evaluation places $P_i$. -/
theorem euclideanDual_goppaEvalCode_eq_of_isGreatest
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G K : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hDK : ∀ i, (Divisor.goppaEvalDivisor P - G + K).coeff (P i) = 0)
    {η : Module.Dual k ↥(repartitionSpace k F)}
    (hK : IsGreatest {D : Divisor k F | η ∈ weilDifferentialFiltration D} K)
    {c : k} (hc0 : c ≠ 0) (hc : ∀ i, repartitionDualComponent η (P i) 1 = c) :
    Submodule.euclideanDual (Divisor.goppaEvalCode hP hG) = Divisor.goppaEvalCode hP hDK := by
  rw [euclideanDual_goppaEvalCode_eq_goppaDiffCode hF hex hPinj hP hG,
    goppaDiffCode_eq_goppaEvalCode_of_isGreatest hF hex hPinj hP hG hDK hK hc0 hc]

/-- **Canonical-divisor characterization of $C_{\mathcal{L}}(D, G)^\perp$ in terms of
`weilDifferentialDivisor`**: if $\eta \in \mathrm{weilDifferentialSpace}\,k\,F$ is a nonzero Weil
differential with divisor $\mathrm{div}(\eta) = K$ and constant nonzero local component
$\eta_{P_i}(1) = c \neq 0$ at every evaluation place $P_i$, then
$C_{\mathcal{L}}(D, G)^\perp = C_{\mathcal{L}}(D, D - G + K)$. -/
theorem euclideanDual_goppaEvalCode_eq_of_weilDifferentialDivisor
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G K : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hDK : ∀ i, (Divisor.goppaEvalDivisor P - G + K).coeff (P i) = 0)
    {η : Module.Dual k ↥(repartitionSpace k F)}
    (hηmem : η ∈ weilDifferentialSpace k F) (hη0 : η ≠ 0)
    (hdiv : weilDifferentialDivisor hF hex hηmem hη0 = K)
    {c : k} (hc0 : c ≠ 0) (hc : ∀ i, repartitionDualComponent η (P i) 1 = c) :
    Submodule.euclideanDual (Divisor.goppaEvalCode hP hG) = Divisor.goppaEvalCode hP hDK :=
  euclideanDual_goppaEvalCode_eq_of_isGreatest hF hex hPinj hP hG hDK
    (hdiv ▸ isGreatest_weilDifferentialDivisor hF hex hηmem hη0) hc0 hc

/-- **Dual code dimension $k^\perp = n - k$**: the dimension of $C_{\mathcal{L}}(D, G)^\perp$ is
$n - \dim_k C_{\mathcal{L}}(D, G)$. -/
theorem finrank_euclideanDual_goppaEvalCode
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    Module.finrank k (Submodule.euclideanDual (Divisor.goppaEvalCode hP hG)) =
      Fintype.card ι - Module.finrank k (Divisor.goppaEvalCode hP hG) := by
  have h := Submodule.finrank_add_finrank_euclideanDual (Divisor.goppaEvalCode hP hG)
  omega

/-- **Dual minimum distance lower bound $d^\perp \ge \deg(G) - 2g + 2$** for the dual code
$C_{\mathcal{L}}(D, G)^\perp$. -/
theorem goppaDualDesignedDistance_le_hammingMinDist_euclideanDual [DecidableEq k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hne : Submodule.euclideanDual (Divisor.goppaEvalCode hP hG) ≠ ⊥) :
    goppaDualDesignedDistance G ≤
      (Set.hammingMinDist
        (Submodule.euclideanDual (Divisor.goppaEvalCode hP hG) : Set (ι → k)) : ℤ) := by
  rw [euclideanDual_goppaEvalCode_eq_goppaDiffCode hF hex hPinj hP hG] at hne ⊢
  have h := Divisor.degree_sub_two_mul_genus_sub_two_le_hammingMinDist_goppaDiffCode
    hF hex hPinj hP hG hne
  rw [goppaDualDesignedDistance_def]
  linarith

end AlgebraicGeometryCodes

/-! ### Hermitian inner product, Hermitian dual, and Hermitian self-orthogonality -/

section HermitianSelfOrthogonality

variable {k ι : Type*} [CommRing k]

/-- Coordinatewise $q$-th power operation $b \mapsto (b_1^q, \dots, b_n^q)$ on vectors in
$k^\iota$. -/
def powVec (q : ℕ) (b : ι → k) : ι → k :=
  fun i ↦ (b i) ^ q

/-- Coordinatewise evaluation of `powVec`. -/
@[simp, grind =]
theorem powVec_apply (q : ℕ) (b : ι → k) (i : ι) :
    powVec q b i = (b i) ^ q := by
  rfl

variable [Fintype ι]

/-- The **$q$-power Hermitian inner product** $\langle a, b \rangle_H = \sum_{i=1}^n a_i b_i^q$
on $k^\iota$. -/
def hermitianInnerProduct (q : ℕ) (a b : ι → k) : k :=
  ∑ i : ι, a i * (b i) ^ q

/-- Definitional expansion of `hermitianInnerProduct`. -/
theorem hermitianInnerProduct_def (q : ℕ) (a b : ι → k) :
    hermitianInnerProduct q a b = ∑ i : ι, a i * (b i) ^ q := by
  rfl

/-- The $q$-power Hermitian inner product $\langle a, b \rangle_H$ equals the standard Euclidean
dot product $a \cdot b^{(q)}$ with `powVec q b`. -/
theorem hermitianInnerProduct_eq_dotProduct_powVec (q : ℕ) (a b : ι → k) :
    hermitianInnerProduct q a b = a ⬝ᵥ powVec q b := by
  rfl

/-- Linearity of `hermitianInnerProduct` in its first argument: addition. -/
@[simp, grind =]
theorem hermitianInnerProduct_add_left (q : ℕ) (a₁ a₂ b : ι → k) :
    hermitianInnerProduct q (a₁ + a₂) b =
      hermitianInnerProduct q a₁ b + hermitianInnerProduct q a₂ b := by
  simp only [hermitianInnerProduct_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `hermitianInnerProduct` in its first argument: scalar multiplication. -/
@[simp, grind =]
theorem hermitianInnerProduct_smul_left (q : ℕ) (c : k) (a b : ι → k) :
    hermitianInnerProduct q (c • a) b = c * hermitianInnerProduct q a b := by
  simp only [hermitianInnerProduct_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- `hermitianInnerProduct` vanishes when its first argument is zero. -/
@[simp, grind =]
theorem hermitianInnerProduct_zero_left (q : ℕ) (b : ι → k) :
    hermitianInnerProduct q 0 b = 0 := by
  simp [hermitianInnerProduct_def]

/-- `hermitianInnerProduct` vanishes when its second argument is zero and $q \ge 1$. -/
@[simp, grind =]
theorem hermitianInnerProduct_zero_right {q : ℕ} (hq : 0 < q) (a : ι → k) :
    hermitianInnerProduct q a 0 = 0 := by
  simp [hermitianInnerProduct_def, zero_pow hq.ne']

/-- Semilinearity of `hermitianInnerProduct` in its second argument under scalar multiplication:
$\langle a, c \cdot b \rangle_H = c^q \langle a, b \rangle_H$. -/
@[simp, grind =]
theorem hermitianInnerProduct_smul_right (q : ℕ) (c : k) (a b : ι → k) :
    hermitianInnerProduct q a (c • b) = c ^ q * hermitianInnerProduct q a b := by
  rw [hermitianInnerProduct_def, hermitianInnerProduct_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

/-- The **Hermitian dual** $C^{\perp H} = \{v \in k^\iota \mid \forall c \in C,
\langle v, c \rangle_H = 0\}$ of a code $C \subseteq k^\iota$. -/
def hermitianDualSet (q : ℕ) (C : Set (ι → k)) : Set (ι → k) :=
  {v | ∀ c ∈ C, hermitianInnerProduct q v c = 0}

/-- Definitional formula for `hermitianDualSet`. -/
theorem hermitianDualSet_def (q : ℕ) (C : Set (ι → k)) :
    hermitianDualSet q C = {v | ∀ c ∈ C, hermitianInnerProduct q v c = 0} := by
  rfl

/-- Membership characterization for `hermitianDualSet`. -/
@[simp, grind =]
theorem mem_hermitianDualSet_iff (q : ℕ) (C : Set (ι → k)) (v : ι → k) :
    v ∈ hermitianDualSet q C ↔ ∀ c ∈ C, hermitianInnerProduct q v c = 0 := Iff.rfl

/-- A code $C \subseteq k^\iota$ is **Hermitian self-orthogonal** if $C \subseteq C^{\perp H}$. -/
def IsHermitianSelfOrthogonal (q : ℕ) (C : Set (ι → k)) : Prop :=
  C ⊆ hermitianDualSet q C

/-- Definitional formula for `IsHermitianSelfOrthogonal`. -/
theorem isHermitianSelfOrthogonal_def (q : ℕ) (C : Set (ι → k)) :
    IsHermitianSelfOrthogonal q C ↔ C ⊆ hermitianDualSet q C := Iff.rfl

/-- Unfolded pairwise orthogonality characterization of `IsHermitianSelfOrthogonal`:
$C \subseteq C^{\perp H} \iff \forall a \in C, \forall b \in C, \langle a, b \rangle_H = 0$. -/
theorem isHermitianSelfOrthogonal_iff (q : ℕ) (C : Set (ι → k)) :
    IsHermitianSelfOrthogonal q C ↔
      ∀ a ∈ C, ∀ b ∈ C, hermitianInnerProduct q a b = 0 := Iff.rfl

/-- **Euclidean-dual characterization of Hermitian self-orthogonality**:
A linear code $C : \mathrm{Submodule}\,k\,(\iota \to k)$ is Hermitian self-orthogonal if and only if
for every $c \in C$, its coordinatewise $q$-th power vector `powVec q c` lies in the Euclidean dual
$C^\perp = \mathrm{Submodule.euclideanDual}\,C$. -/
theorem isHermitianSelfOrthogonal_iff_powVec_mem_euclideanDual
    (q : ℕ) (C : Submodule k (ι → k)) :
    IsHermitianSelfOrthogonal q (C : Set (ι → k)) ↔
      ∀ c ∈ C, powVec q c ∈ Submodule.euclideanDual C := by
  rw [isHermitianSelfOrthogonal_iff]
  simp only [Submodule.mem_euclideanDual, SetLike.mem_coe,
    hermitianInnerProduct_eq_dotProduct_powVec]
  exact ⟨fun h c hc a ha ↦ h a ha c hc, fun h a ha c hc ↦ h c hc a ha⟩

/-- The **Hermitian dual submodule** associated to a ring automorphism $\sigma : k \simeq+* k$
acting on the right factor via `RingEquiv.galoisDual σ.symm C`. -/
noncomputable def hermitianDualSubmodule (σ : k ≃+* k) (C : Submodule k (ι → k)) :
    Submodule k (ι → k) :=
  RingEquiv.galoisDual σ.symm C

/-- Definitional expansion of `hermitianDualSubmodule`. -/
theorem hermitianDualSubmodule_def (σ : k ≃+* k) (C : Submodule k (ι → k)) :
    hermitianDualSubmodule σ C = RingEquiv.galoisDual σ.symm C := by
  rfl

/-- When $\sigma : k \simeq+* k$ is the $q$-power Frobenius automorphism
($\forall x, \sigma x = x^q$), membership in `hermitianDualSubmodule σ C` coincides with membership
in `hermitianDualSet q C`. -/
theorem mem_hermitianDualSubmodule_iff_mem_hermitianDualSet
    (σ : k ≃+* k) (q : ℕ) (hσ : ∀ x : k, σ x = x ^ q)
    (C : Submodule k (ι → k)) (v : ι → k) :
    v ∈ hermitianDualSubmodule σ C ↔ v ∈ hermitianDualSet q (C : Set (ι → k)) := by
  rw [hermitianDualSubmodule_def, RingEquiv.mem_galoisDual, mem_hermitianDualSet_iff]
  refine forall₂_congr fun c _ ↦ ?_
  rw [← σ.map_eq_zero_iff, map_sum, hermitianInnerProduct_def]
  refine Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [map_mul, σ.apply_symm_apply, hσ (c i), mul_comm]

/-- For an involutive automorphism $\sigma : k \simeq+* k$ (such as the $q$-power Frobenius
$x \mapsto x^q$ on $\mathbb{F}_{q^2}$), `hermitianDualSubmodule σ C` is equal to
`RingEquiv.galoisDual σ C`. -/
theorem hermitianDualSubmodule_eq_galoisDual_of_involutive
    (σ : k ≃+* k) (hinv : Function.Involutive σ) (C : Submodule k (ι → k)) :
    hermitianDualSubmodule σ C = RingEquiv.galoisDual σ C := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hinv.leftInverse_iff.mp σ.left_inv)
  rw [hermitianDualSubmodule_def, hsymm]

/-- When $\sigma : k \simeq+* k$ satisfies $\forall x, \sigma x = x^q$ and is involutive, a linear
code $C$ is Hermitian self-orthogonal iff $C \le \mathrm{RingEquiv.galoisDual}\,\sigma\,C$. -/
theorem isHermitianSelfOrthogonal_iff_le_galoisDual
    (σ : k ≃+* k) (q : ℕ) (hσ : ∀ x : k, σ x = x ^ q) (hinv : Function.Involutive σ)
    (C : Submodule k (ι → k)) :
    IsHermitianSelfOrthogonal q (C : Set (ι → k)) ↔ C ≤ RingEquiv.galoisDual σ C := by
  rw [← hermitianDualSubmodule_eq_galoisDual_of_involutive σ hinv C,
    isHermitianSelfOrthogonal_def, IsConcreteLE.le_iff]
  exact forall₂_congr fun v _ ↦
    (mem_hermitianDualSubmodule_iff_mem_hermitianDualSet σ q hσ C v).symm

/-- Over a field $K$, the dimensions of a linear code $C$ and its Hermitian dual submodule add up
to the code length $|\iota|$. -/
theorem finrank_add_finrank_hermitianDualSubmodule
    {K : Type*} [Field K] (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    Module.finrank K C + Module.finrank K (hermitianDualSubmodule σ C) = Fintype.card ι :=
  RingEquiv.finrank_add_finrank_galoisDual σ.symm C

/-- Over a field $K$ equipped with a $q$-power automorphism $\sigma : K \simeq+* K$, any Hermitian
self-orthogonal linear code $C \subseteq K^\iota$ has dimension at most $|\iota| / 2$
($2 \dim_K C \le |\iota|$). -/
theorem two_mul_finrank_le_card_of_isHermitianSelfOrthogonal
    {K : Type*} [Field K] (σ : K ≃+* K) (q : ℕ) (hσ : ∀ x : K, σ x = x ^ q)
    {C : Submodule K (ι → K)} (hC : IsHermitianSelfOrthogonal q (C : Set (ι → K))) :
    2 * Module.finrank K C ≤ Fintype.card ι := by
  have hle : C ≤ hermitianDualSubmodule σ C := fun v hv ↦
    (mem_hermitianDualSubmodule_iff_mem_hermitianDualSet σ q hσ C v).mpr (hC hv)
  have hdim : Module.finrank K C ≤ Module.finrank K (hermitianDualSubmodule σ C) :=
    Submodule.finrank_mono hle
  have hsum := finrank_add_finrank_hermitianDualSubmodule σ C
  omega

/-- Bridge to the canonical `CodingTheory.hermitianInner` (which conjugates the left argument
rather than the right): `hermitianInnerProduct q a b = CodingTheory.hermitianInner q b a`. -/
theorem hermitianInnerProduct_eq_codingTheory_hermitianInner (q : ℕ) (a b : ι → k) :
    hermitianInnerProduct q a b = CodingTheory.hermitianInner q b a := by
  rw [hermitianInnerProduct_def, CodingTheory.hermitianInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) ((b i) ^ q)

/-- Over a finite field $K$ of cardinality $q^2$, `hermitianDualSubmodule` with respect to
`FiniteField.qFrobeniusEquiv K q hq` coincides with `Submodule.hermitianDual q hq`. -/
theorem hermitianDualSubmodule_qFrobeniusEquiv_eq_hermitianDual
    {K : Type*} [Field K] [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (C : Submodule K (ι → K)) :
    hermitianDualSubmodule (FiniteField.qFrobeniusEquiv K q hq) C =
      Submodule.hermitianDual q hq C := by
  rw [hermitianDualSubmodule_eq_galoisDual_of_involutive _
    (FiniteField.qFrobeniusEquiv_involutive hq), Submodule.hermitianDual_def]

/-- Over a finite field $K$ of cardinality $q^2$, `IsHermitianSelfOrthogonal q C` is equivalent to
the canonical `Submodule.IsHermitianSelfOrthogonal q hq C`. -/
theorem isHermitianSelfOrthogonal_iff_paperLib
    {K : Type*} [Field K] [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (C : Submodule K (ι → K)) :
    IsHermitianSelfOrthogonal q (C : Set (ι → K)) ↔
      Submodule.IsHermitianSelfOrthogonal q hq C := by
  rw [isHermitianSelfOrthogonal_iff_le_galoisDual (FiniteField.qFrobeniusEquiv K q hq) q
    (FiniteField.qFrobeniusEquiv_apply hq) (FiniteField.qFrobeniusEquiv_involutive hq) C,
    Submodule.isHermitianSelfOrthogonal_def, Submodule.hermitianDual_def]

end HermitianSelfOrthogonality

end Papers.arxiv_2506_03397
