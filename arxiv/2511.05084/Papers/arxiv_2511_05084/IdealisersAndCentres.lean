module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.RankMetricBasics
public import Papers.arxiv_2511_05084.SkewQuotient
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Idealisers, Centralisers, Centres, and Nuclear Parameters of Rank-Metric Codes

This module formalizes Subsection 5.1 (together with Lemma 5.3 and supporting results of
Lunardon--Trombetti--Zhou) of
*Adjoint and duality for rank-metric codes in a skew polynomial framework* (`arXiv:2511.05084v1`):

1. **Representation independence (`lm:indipendencerepresentation`)**:
   `isCodeEquiv_image_algEquiv` shows that images of a subset $C \subseteq R_F$ under different
   $E_F$-algebra isomorphisms $R_F \simeqₐ[E_F] M_n(E_F)$ are code-equivalent.
2. **Idealisers, centralisers, and centres**:
   `leftIdealiser`, `rightIdealiser`, `centraliser`, and `codeCentre`, together with
   Lunardon--Trombetti--Zhou dualities (`leftIdealiserDualRingEquiv`,
   `rightIdealiserDualRingEquiv`), row/column surjectivity (`exists_vecMul_eq_of_isMRD`,
   `exists_mulVec_eq_of_isMRD`), full rank-weight spectrum (`exists_rank_eq_of_isMRD`), and
   invertible-matrix existence (`exists_isUnit_of_isMRD`).
3. **Centraliser field theorems (`prop:centraliserisfield`, `cor:centraliserisfieldMRD`) and
   equivalence invariance of nuclear parameters (`prop:idequiv`)**:
   `centraliser_contains_field`, `isField_centraliser_of_isMRD`, `isField_codeCentre_of_isMRD`,
   `centraliserAlgEquivOfIsMRD`, `exists_isCodeEquiv_one_mem_of_isMRD`,
   `leftIdealiserRingEquivOfIsCodeEquiv`, `rightIdealiserRingEquivOfIsCodeEquiv`,
   `centraliserRingEquivOfIsCodeEquiv`, `codeCentreRingEquivOfIsCodeEquiv`, `nuclearParameters`,
   and `nuclearParameters_eq_of_isCodeEquiv`.

## Main declarations

* `Papers.«arxiv-2511.05084».isCodeEquiv_image_algEquiv`
* `Papers.«arxiv-2511.05084».leftIdealiser`, `Papers.«arxiv-2511.05084».rightIdealiser`,
  `Papers.«arxiv-2511.05084».centraliser`, `Papers.«arxiv-2511.05084».codeCentre`
* `Papers.«arxiv-2511.05084».leftIdealiserDualRingEquiv`,
  `Papers.«arxiv-2511.05084».rightIdealiserDualRingEquiv`
* `Papers.«arxiv-2511.05084».exists_mulVec_eq_of_isMRD`,
  `Papers.«arxiv-2511.05084».exists_vecMul_eq_of_isMRD`,
  `Papers.«arxiv-2511.05084».exists_rank_eq_of_isMRD`,
  `Papers.«arxiv-2511.05084».exists_isUnit_of_isMRD`
* `Papers.«arxiv-2511.05084».isField_centraliser_of_isMRD`,
  `Papers.«arxiv-2511.05084».centraliserAlgEquivOfIsMRD`,
  `Papers.«arxiv-2511.05084».nuclearParameters`,
  `Papers.«arxiv-2511.05084».nuclearParameters_eq_of_isCodeEquiv`

Formalizes Lemma 5.3 and Subsection 5.1 of `newmain.tex`
(`arXiv:2511.05084v1`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_05084

/-! ### Representation independence (`lm:indipendencerepresentation`) -/

section RepresentationIndependence

/-- **Representation independence** (`lm:indipendencerepresentation`): if $A$ is a
$K$-algebra (e.g. finite-dimensional central simple) and $M_1, M_2 : A \simeqₐ[K] M_n(K)$ are
two $K$-algebra isomorphisms, then for any subset $C \subseteq A$ the image codes $M_1(C)$ and
$M_2(C)$ in $M_n(K)$ are equivalent. -/
theorem isCodeEquiv_image_algEquiv {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (M₁ M₂ : A ≃ₐ[K] Matrix (Fin n) (Fin n) K) (C : Set A) :
    IsCodeEquiv (M₁ '' C) (M₂ '' C) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, RingEquiv.refl K, ?_⟩
    ext X
    simp only [Set.mem_image, Units.val_one, one_mul, mul_one]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨M₁ a, ⟨a, ha, rfl⟩, ?_⟩
      ext i j; exact Fin.elim0 i
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      ext i j; exact Fin.elim0 i
  · have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    have _ : Algebra.IsCentral K (Matrix (Fin n) (Fin n) K) :=
      Algebra.IsCentral.matrix K K (Fin n)
    let φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K := M₁.symm.trans M₂
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K φ
    refine ⟨u, u⁻¹, RingEquiv.refl K, ?_⟩
    ext X
    simp only [Set.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨M₁ a, ⟨a, ha, rfl⟩, ?_⟩
      have h1 := hu (M₁ a)
      simp only [φ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h1
      simpa using h1.symm
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      have h1 := hu (M₁ a)
      simp only [φ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h1
      simpa using h1

end RepresentationIndependence

/-! ### Idealisers, centralisers, centre, and Lunardon--Trombetti--Zhou lemmas -/

section IdealisersAndLTZ

variable {K : Type*} [Field K] {n : ℕ}

/-- The **left idealiser** $\mathcal{I}_\ell(C) = \{ A \in M_n(K) \mid A C \subseteq C \}$ of an
additive rank-metric code $C \le M_n(K)$. -/
def leftIdealiser (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Subring (Matrix (Fin n) (Fin n) K) where
  carrier := { A | ∀ X ∈ C, A * X ∈ C }
  one_mem' X hX := by simp only [one_mul]; exact hX
  mul_mem' hA hB X hX := by rw [Matrix.mul_assoc]; exact hA _ (hB X hX)
  zero_mem' X _ := by simp
  add_mem' hA hB X hX := by rw [Matrix.add_mul]; exact C.add_mem (hA X hX) (hB X hX)
  neg_mem' hA X hX := by rw [Matrix.neg_mul]; exact C.neg_mem (hA X hX)

/-- The **right idealiser** $\mathcal{I}_r(C) = \{ B \in M_n(K) \mid C B \subseteq C \}$ of an
additive rank-metric code $C \le M_n(K)$. -/
def rightIdealiser (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Subring (Matrix (Fin n) (Fin n) K) where
  carrier := { B | ∀ X ∈ C, X * B ∈ C }
  one_mem' X hX := by simp only [mul_one]; exact hX
  mul_mem' hA hB X hX := by rw [← Matrix.mul_assoc]; exact hB _ (hA X hX)
  zero_mem' X _ := by simp
  add_mem' hA hB X hX := by rw [Matrix.mul_add]; exact C.add_mem (hA X hX) (hB X hX)
  neg_mem' hA X hX := by rw [Matrix.mul_neg]; exact C.neg_mem (hA X hX)

/-- The **centraliser** $\mathrm{Cen}(C) = \{ A \in M_n(K) \mid \forall X \in C,\, A X = X A \}$ of
an additive rank-metric code $C \le M_n(K)$. -/
def centraliser (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Subring (Matrix (Fin n) (Fin n) K) where
  carrier := { A | ∀ X ∈ C, A * X = X * A }
  one_mem' X _ := by simp
  mul_mem' hA hB X hX := by
    rw [Matrix.mul_assoc, hB X hX, ← Matrix.mul_assoc, hA X hX, Matrix.mul_assoc]
  zero_mem' X _ := by simp
  add_mem' hA hB X hX := by rw [Matrix.add_mul, Matrix.mul_add, hA X hX, hB X hX]
  neg_mem' hA X hX := by rw [Matrix.neg_mul, Matrix.mul_neg, hA X hX]

/-- The **centre** $Z(C) = \mathcal{I}_\ell(C) \cap \mathrm{Cen}(C)$ of an additive rank-metric
code $C \le M_n(K)$. -/
def codeCentre (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Subring (Matrix (Fin n) (Fin n) K) :=
  leftIdealiser C ⊓ centraliser C

@[simp]
lemma mem_leftIdealiser_iff (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (A : Matrix (Fin n) (Fin n) K) : A ∈ leftIdealiser C ↔ ∀ X ∈ C, A * X ∈ C := Iff.rfl

@[simp]
lemma mem_rightIdealiser_iff (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (B : Matrix (Fin n) (Fin n) K) : B ∈ rightIdealiser C ↔ ∀ X ∈ C, X * B ∈ C := Iff.rfl

@[simp]
lemma mem_centraliser_iff (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (A : Matrix (Fin n) (Fin n) K) : A ∈ centraliser C ↔ ∀ X ∈ C, A * X = X * A := Iff.rfl

@[simp]
lemma mem_codeCentre_iff (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (A : Matrix (Fin n) (Fin n) K) :
    A ∈ codeCentre C ↔ A ∈ leftIdealiser C ∧ A ∈ centraliser C := Iff.rfl

/-- **Lunardon--Trombetti--Zhou left idealiser duality**:
$A \in \mathcal{I}_\ell(C)$ if and only if $A^\top \in \mathcal{I}_\ell(C^\perp)$. -/
theorem leftIdealiser_dualAddSubgroup_eq_adjoint [Finite K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) (A : Matrix (Fin n) (Fin n) K) :
    A ∈ leftIdealiser C ↔ Aᵀ ∈ leftIdealiser (dualAddSubgroup C) := by
  simp only [mem_leftIdealiser_iff, mem_dualAddSubgroup_iff, rankMetricBilin_mul_left_transpose]
  refine ⟨fun hA Y hY X hX ↦ hY (A * X) (hA X hX), fun h X hX ↦ ?_⟩
  rw [← dualAddSubgroup_dualAddSubgroup C, mem_dualAddSubgroup_iff]
  exact fun Y hY ↦ (rankMetricBilin_symm _ _).trans (h Y hY X hX)

/-- **Lunardon--Trombetti--Zhou right idealiser duality**:
$B \in \mathcal{I}_r(C)$ if and only if $B^\top \in \mathcal{I}_r(C^\perp)$. -/
theorem rightIdealiser_dualAddSubgroup_eq_adjoint [Finite K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) (B : Matrix (Fin n) (Fin n) K) :
    B ∈ rightIdealiser C ↔ Bᵀ ∈ rightIdealiser (dualAddSubgroup C) := by
  simp only [mem_rightIdealiser_iff, mem_dualAddSubgroup_iff, rankMetricBilin_mul_right_transpose]
  refine ⟨fun hB Y hY X hX ↦ hY (X * B) (hB X hX), fun h X hX ↦ ?_⟩
  rw [← dualAddSubgroup_dualAddSubgroup C, mem_dualAddSubgroup_iff]
  exact fun Y hY ↦ (rankMetricBilin_symm _ _).trans (h Y hY X hX)

/-- Anti-isomorphism (ring equivalence with opposite ring) between $\mathcal{I}_\ell(C)$ and
$\mathcal{I}_\ell(C^\perp)^{\mathrm{op}}$ via matrix transposition. -/
def leftIdealiserDualRingEquiv [Finite K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    leftIdealiser C ≃+* (leftIdealiser (dualAddSubgroup C))ᵐᵒᵖ where
  toFun A := MulOpposite.op ⟨A.1ᵀ, (leftIdealiser_dualAddSubgroup_eq_adjoint C A.1).mp A.2⟩
  invFun B := ⟨B.unop.1ᵀ, (leftIdealiser_dualAddSubgroup_eq_adjoint C B.unop.1ᵀ).mpr (by simp)⟩
  left_inv A := by ext; simp
  right_inv B := MulOpposite.unop_injective (by ext; simp)
  map_mul' A₁ A₂ := MulOpposite.unop_injective (by ext; simp [Matrix.transpose_mul])
  map_add' A₁ A₂ := MulOpposite.unop_injective (by ext; simp [Matrix.transpose_add])

/-- Anti-isomorphism (ring equivalence with opposite ring) between $\mathcal{I}_r(C)$ and
$\mathcal{I}_r(C^\perp)^{\mathrm{op}}$ via matrix transposition. -/
def rightIdealiserDualRingEquiv [Finite K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    rightIdealiser C ≃+* (rightIdealiser (dualAddSubgroup C))ᵐᵒᵖ where
  toFun B := MulOpposite.op ⟨B.1ᵀ, (rightIdealiser_dualAddSubgroup_eq_adjoint C B.1).mp B.2⟩
  invFun A := ⟨A.unop.1ᵀ, (rightIdealiser_dualAddSubgroup_eq_adjoint C A.unop.1ᵀ).mpr (by simp)⟩
  left_inv B := by ext; simp
  right_inv A := MulOpposite.unop_injective (by ext; simp)
  map_mul' B₁ B₂ := MulOpposite.unop_injective (by ext; simp [Matrix.transpose_mul])
  map_add' B₁ B₂ := MulOpposite.unop_injective (by ext; simp [Matrix.transpose_add])

lemma natCard_leftIdealiser_dualAddSubgroup [Finite K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Nat.card (leftIdealiser (dualAddSubgroup C)) = Nat.card (leftIdealiser C) :=
  (Nat.card_congr ((leftIdealiserDualRingEquiv C).toEquiv.trans MulOpposite.opEquiv.symm)).symm

lemma natCard_rightIdealiser_dualAddSubgroup [Finite K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Nat.card (rightIdealiser (dualAddSubgroup C)) = Nat.card (rightIdealiser C) :=
  (Nat.card_congr ((rightIdealiserDualRingEquiv C).toEquiv.trans MulOpposite.opEquiv.symm)).symm

private lemma exists_submodule_le_finrank_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) {k : ℕ}
    (hk₁ : Module.finrank K U ≤ k) (hk₂ : k ≤ Module.finrank K V) :
    ∃ S : Submodule K V, U ≤ S ∧ Module.finrank K S = k := by
  obtain ⟨t, hk_eq⟩ := Nat.exists_eq_add_of_le hk₁
  subst hk_eq
  clear hk₁
  revert hk₂
  induction t with
  | zero => intro _; exact ⟨U, le_rfl, add_zero _⟩
  | succ t ih =>
    intro hk₂
    obtain ⟨S₀, hUS₀, hdim₀⟩ := ih (by omega)
    have hne_top : S₀ ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hdim₀; omega
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S₀ := by by_contra! h; exact hne_top (Submodule.eq_top_iff'.mpr h)
    refine ⟨S₀ ⊔ Submodule.span K {v}, hUS₀.trans le_sup_left, ?_⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ S₀.zero_mem)
    have hdisj : Disjoint S₀ (Submodule.span K {v}) :=
      (Submodule.disjoint_span_singleton' hv0).mpr hv
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Submodule.span K {v})
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0, hdim₀] at hsum
    omega

private lemma exists_submodule_finrank_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (hk : k ≤ Module.finrank K V) :
    ∃ S : Submodule K V, Module.finrank K S = k := by
  obtain ⟨S, _, hdim⟩ := exists_submodule_le_finrank_eq (⊥ : Submodule K V) (by simp) hk
  exact ⟨S, hdim⟩

private noncomputable def resColSubmodule (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (S : Submodule K (Fin n → K)) : C → (S →ₗ[K] (Fin n → K)) :=
  fun Y ↦ Y.1.mulVecLin.comp S.subtype

private lemma resColSubmodule_injective
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    {S : Submodule K (Fin n → K)}
    (hdim : n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 1 ≤ Module.finrank K S) :
    Function.Injective (resColSubmodule C S) := by
  classical
  rintro ⟨Y₁, hY₁⟩ ⟨Y₂, hY₂⟩ h12
  ext i j
  by_contra hij
  have hne : Y₁ - Y₂ ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp (congrFun (congrFun h0 i) j))
  have hker : S ≤ LinearMap.ker (Y₁ - Y₂).mulVecLin := by
    intro v hv
    have hv12 := DFunLike.congr_fun h12 ⟨v, hv⟩
    simp only [resColSubmodule, LinearMap.comp_apply, Submodule.coe_subtype,
      Matrix.coe_mulVecLin] at hv12
    rw [LinearMap.mem_ker, Matrix.coe_mulVecLin, Matrix.sub_mulVec, hv12, sub_self]
  have hrk := (Y₁ - Y₂).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hle_ker := Submodule.finrank_mono hker
  have hd_le := minRankDist_le_rank_of_ne_zero (C.sub_mem hY₁ hY₂) hne
  change (Y₁ - Y₂).rank + Module.finrank K (LinearMap.ker (Y₁ - Y₂).mulVecLin) = n at hrk
  omega

private noncomputable def resColSubmoduleEquiv [Fintype K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (S : Submodule K (Fin n → K))
    (hdim : Module.finrank K S = n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 1) :
    C ≃ (S →ₗ[K] (Fin n → K)) := by
  classical
  have hinj := resColSubmodule_injective C hdim.ge
  have hcardC : Fintype.card C =
      (Fintype.card K) ^ (n * (n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 1)) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq (C : Set (Matrix (Fin n) (Fin n) K))).trans hC.2
  have : Finite (S →ₗ[K] (Fin n → K)) := Finite.of_injective _ DFunLike.coe_injective
  have := Fintype.ofFinite (S →ₗ[K] (Fin n → K))
  have hcardHom : Fintype.card (S →ₗ[K] (Fin n → K)) =
      (Fintype.card K) ^ (n * (n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 1)) := by
    rw [Module.card_eq_pow_finrank (K := K), Module.finrank_linearMap,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim, mul_comm]
  exact Equiv.ofBijective (resColSubmodule C S)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardC.trans hcardHom.symm⟩)

private lemma natCard_ker_submodule_eq [Fintype K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    {r : ℕ} (hdr : minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) ≤ r) (hrn : r ≤ n)
    (U : Submodule K (Fin n → K)) (hU : Module.finrank K U = n - r) :
    Nat.card { Y : C // U ≤ LinearMap.ker Y.1.mulVecLin } =
      (Fintype.card K) ^ (n * (r - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 1)) := by
  classical
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  have hdim_le : Module.finrank K U ≤ n - d + 1 := by omega
  have hdim_n : n - d + 1 ≤ Module.finrank K (Fin n → K) := by
    have hd1 : 1 ≤ d := one_le_minRankDist_of_two_le_ncard (Set.toFinite _) hC.1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
  obtain ⟨S, hUS, hS⟩ := exists_submodule_le_finrank_eq U hdim_le hdim_n
  let pre : (S →ₗ[K] (Fin n → K)) →ₗ[K] (U →ₗ[K] (Fin n → K)) :=
    { toFun := fun f ↦ f.comp (Submodule.inclusion hUS),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective pre := by
    intro g
    obtain ⟨p, hp⟩ := (Submodule.inclusion hUS).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hUS))
    refine ⟨g.comp p, ?_⟩
    ext ⟨u, hu⟩
    have hpu : p (Submodule.inclusion hUS ⟨u, hu⟩) = ⟨u, hu⟩ := DFunLike.congr_fun hp ⟨u, hu⟩
    change g (p (Submodule.inclusion hUS ⟨u, hu⟩)) _ = g ⟨u, hu⟩ _
    rw [hpu]
  have hrk := pre.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_linearMap, Module.finrank_linearMap,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hU, hS] at hrk
  have hker_dim : Module.finrank K (LinearMap.ker pre) = n * (r - d + 1) := by
    have hsub : (n - d + 1) * n = (n - r) * n + n * (r - d + 1) := by
      rw [show n - d + 1 = (n - r) + (r - d + 1) by omega, add_mul, mul_comm (r - d + 1) n]
    omega
  have : Finite (S →ₗ[K] (Fin n → K)) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (LinearMap.ker pre) := Finite.of_injective _ Subtype.coe_injective
  have := Fintype.ofFinite (LinearMap.ker pre)
  have hcard_ker : Nat.card (LinearMap.ker pre) = (Fintype.card K) ^ (n * (r - d + 1)) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hker_dim]
  let eC := resColSubmoduleEquiv C hC S hS
  let eSub : { Y : C // U ≤ LinearMap.ker Y.1.mulVecLin } ≃ LinearMap.ker pre :=
    { toFun := fun ⟨Y, hY⟩ ↦ ⟨eC Y, LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨u, hu⟩ ↦ hY hu)⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨eC.symm f, fun {u} hu ↦ by
        have h1 := DFunLike.congr_fun (eC.apply_symm_apply f) ⟨u, hUS hu⟩
        have h2 := DFunLike.congr_fun (LinearMap.mem_ker.mp hf) ⟨u, hu⟩
        change (eC.symm f).1.mulVec u = f ⟨u, hUS hu⟩ at h1
        exact h1.trans h2⟩
      left_inv := fun ⟨Y, _⟩ ↦ Subtype.ext (eC.symm_apply_apply Y)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (eC.apply_symm_apply f) }
  exact (Nat.card_congr eSub).trans hcard_ker

/-- **Lunardon--Trombetti--Zhou column-surjectivity theorem**: for an additive MRD code
$C \le M_n(K)$ and any nonzero $v \in K^n$ and $w \in K^n$, there exists $Y \in C$ such that
$Y v = w$. -/
theorem exists_mulVec_eq_of_isMRD [Fintype K] {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) {v : Fin n → K} (hv : v ≠ 0)
    (w : Fin n → K) :
    ∃ Y ∈ C, Y.mulVec v = w := by
  classical
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  have hd_le : d ≤ n := (minRankDist_le_min (Set.toFinite _) hC.1).trans (min_le_right n n)
  let L₁ := Submodule.span K {v}
  have hL₁ : Module.finrank K L₁ = 1 := finrank_span_singleton hv
  have hdim_le : Module.finrank K L₁ ≤ n - d + 1 := by omega
  have hdim_n : n - d + 1 ≤ Module.finrank K (Fin n → K) := by
    have hd1 : 1 ≤ d := one_le_minRankDist_of_two_le_ncard (Set.toFinite _) hC.1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
  obtain ⟨S, hLS, hS⟩ := exists_submodule_le_finrank_eq L₁ hdim_le hdim_n
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by by_contra! h; exact hv (funext h)
  let φ : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x ↦ (x i₀ * (v i₀)⁻¹) • w
      map_add' := fun x y ↦ by simp [add_mul, add_smul]
      map_smul' := fun c x ↦ by simp [mul_assoc, mul_smul] }
  obtain ⟨⟨Y, hY⟩, hres⟩ := (resColSubmoduleEquiv C hC S hS).surjective (φ.comp S.subtype)
  refine ⟨Y, hY, ?_⟩
  have h1 := DFunLike.congr_fun hres ⟨v, hLS (Submodule.subset_span (Set.mem_singleton v))⟩
  simpa [resColSubmoduleEquiv, resColSubmodule, φ, mul_inv_cancel₀ hi₀] using h1

/-- **Lunardon--Trombetti--Zhou row-surjectivity theorem**: for an additive MRD code
$C \le M_n(K)$ and any nonzero $v \in K^n$ and $w \in K^n$, there exists $Y \in C$ such that
$v Y = w$. -/
theorem exists_vecMul_eq_of_isMRD [Fintype K] {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) {v : Fin n → K} (hv : v ≠ 0)
    (w : Fin n → K) :
    ∃ Y ∈ C, Matrix.vecMul v Y = w := by
  have hCT : IsMRDCode (adjointAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) := by
    rw [coe_adjointAddSubgroup, isMRDCode_adjointCode]; exact hC
  obtain ⟨Y, hY, hmul⟩ := exists_mulVec_eq_of_isMRD hCT hv w
  rcases hY with ⟨X, hX, rfl⟩
  exact ⟨X, hX, by simpa [Matrix.mulVec_transpose] using hmul⟩

private lemma natCard_finrank_one_le [Fintype K] {Q : Type*} [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K Q] {r : ℕ} (hQ : Module.finrank K Q = r) :
    Nat.card { L : Submodule K Q // Module.finrank K L = 1 } ≤ (Fintype.card K) ^ r - 1 := by
  classical
  let e : Q ≃ₗ[K] (Fin r → K) := LinearEquiv.ofFinrankEq Q (Fin r → K) (by simp [hQ])
  let pick : { L : Submodule K Q // Module.finrank K L = 1 } → { x : Fin r → K // x ≠ 0 } :=
    fun ⟨L, hL⟩ ↦
      have hne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL; exact one_ne_zero hL.symm
      ⟨e (Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)),
        (map_ne_zero_iff e e.injective).mpr
          (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)).2⟩
  have hinj : Function.Injective pick := by
    rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ h12
    have hne₁ : L₁ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL₁; exact one_ne_zero hL₁.symm
    have hne₂ : L₂ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL₂; exact one_ne_zero hL₂.symm
    have hx₁ := Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne₁)
    have hx₂ := Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne₂)
    have hsp₁ : Submodule.span K {Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne₁)} =
        L₁ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₁.1))
        ((finrank_span_singleton hx₁.2).trans hL₁.symm)
    have hsp₂ : Submodule.span K {Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne₂)} =
        L₂ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₂.1))
        ((finrank_span_singleton hx₂.2).trans hL₂.symm)
    have h12' : Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne₁) =
        Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne₂) :=
      e.injective (Subtype.ext_iff.mp h12)
    exact Subtype.ext (hsp₁.symm.trans (h12' ▸ hsp₂))
  have hcard1 := Nat.card_le_card_of_injective pick hinj
  have hcard2 : Nat.card { x : Fin r → K // x ≠ 0 } = (Fintype.card K) ^ r - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; simp
  exact hcard1.trans_eq hcard2

/-- **Lunardon--Trombetti--Zhou rank-weight spectrum lemma**: an additive MRD code
$C \le M_n(K)$ of minimum distance $d$ contains matrices of every rank $r$ with $d \le r \le n$. -/
theorem exists_rank_eq_of_isMRD [Fintype K] {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) {r : ℕ}
    (hdr : minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) ≤ r) (hrn : r ≤ n) :
    ∃ Y ∈ C, Y.rank = r := by
  classical
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdr
  cases t with
  | zero =>
    obtain ⟨Y, hY, _, hr⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hC.1
    exact ⟨Y, hY, hr⟩
  | succ t =>
    by_contra! hno
    set r := d + (t + 1)
    have hn_pos : 0 < n := pos_of_isMRDCode hC
    have hnr : n - r ≤ Module.finrank K (Fin n → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
    obtain ⟨U, hU⟩ := exists_submodule_finrank_eq (K := K) (V := Fin n → K) hnr
    let Sub1 := { V : Submodule K (Fin n → K) // U ≤ V ∧ Module.finrank K V = n - r + 1 }
    let C_U := { Y : C // U ≤ LinearMap.ker Y.1.mulVecLin }
    let C_V : Sub1 → Type _ :=
      fun V ↦ { Y : C // V.1 ≤ LinearMap.ker Y.1.mulVecLin ∧ Y.1 ≠ 0 }
    let f : Unit ⊕ (Σ V : Sub1, C_V V) → C_U := fun x ↦ match x with
      | Sum.inl () => ⟨⟨0, C.zero_mem⟩, by simp⟩
      | Sum.inr ⟨V, ⟨Y, hVY, _⟩⟩ => ⟨Y, V.2.1.trans hVY⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨⟨Y, hY⟩, hUY⟩
      by_cases hY0 : Y = 0
      · exact ⟨Sum.inl (), Subtype.ext (Subtype.ext hY0.symm)⟩
      · have hrk := Y.mulVecLin.finrank_range_add_finrank_ker
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
        change Y.rank + Module.finrank K (LinearMap.ker Y.mulVecLin) = n at hrk
        have hUlt : U < LinearMap.ker Y.mulVecLin := by
          refine lt_of_le_of_ne hUY fun heq ↦ hno Y hY ?_
          rw [← heq, hU] at hrk; omega
        obtain ⟨v, hv_ker, hvU⟩ : ∃ v ∈ LinearMap.ker Y.mulVecLin, v ∉ U := by
          by_contra! h; exact hUlt.not_ge (fun x hx ↦ h x hx)
        let V : Submodule K (Fin n → K) := U ⊔ Submodule.span K {v}
        have hv0 : v ≠ 0 := fun h0 ↦ hvU (h0 ▸ U.zero_mem)
        have hdisj : Disjoint U (Submodule.span K {v}) :=
          (Submodule.disjoint_span_singleton' hv0).mpr hvU
        have hVdim : Module.finrank K V = n - r + 1 := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v})
          rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0, hU] at hsum
          exact hsum
        exact ⟨Sum.inr ⟨⟨V, le_sup_left, hVdim⟩,
          ⟨⟨Y, hY⟩, sup_le hUY (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_ker)), hY0⟩⟩,
          rfl⟩
    have hcard_CU := natCard_ker_submodule_eq C hC hdr hrn U hU
    have hcard_CV : ∀ V : Sub1, Nat.card (C_V V) = (Fintype.card K) ^ (n * (t + 1)) - 1 := by
      intro V
      have htot := natCard_ker_submodule_eq C hC (by omega : d ≤ r - 1) (by omega : r - 1 ≤ n)
        V.1 (by rw [V.2.2]; omega)
      rw [show r - 1 - d + 1 = t + 1 by omega] at htot
      let e0 : { Y : C // V.1 ≤ LinearMap.ker Y.1.mulVecLin } ≃ Unit ⊕ C_V V :=
        { toFun := fun ⟨Y, hY⟩ ↦ if h0 : Y.1 = 0 then Sum.inl () else Sum.inr ⟨Y, hY, h0⟩
          invFun := fun x ↦ match x with
            | Sum.inl () => ⟨⟨0, C.zero_mem⟩, by simp⟩
            | Sum.inr ⟨Y, hY, _⟩ => ⟨Y, hY⟩
          left_inv := fun ⟨⟨Y, _⟩, _⟩ ↦ by by_cases h0 : Y = 0 <;> simp [h0]
          right_inv := fun x ↦ by
            rcases x with ⟨⟩ | ⟨⟨⟨Y, _⟩, _, h0⟩⟩
            · simp
            · simp [h0] }
      have hcard_sum := Nat.card_congr e0
      rw [htot, Nat.card_sum, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hcard_sum
      have hpow1 : 1 ≤ (Fintype.card K) ^ (n * (t + 1)) := Nat.one_le_pow _ _ Fintype.card_pos
      omega
    let Q := (Fin n → K) ⧸ U
    have hQ : Module.finrank K Q = r := by
      have hq := Submodule.finrank_quotient_add_finrank U
      change Module.finrank K Q + Module.finrank K U = Module.finrank K (Fin n → K) at hq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hU] at hq
      omega
    let mapQ : Sub1 → { L : Submodule K Q // Module.finrank K L = 1 } :=
      fun V ↦ ⟨V.1.map (Submodule.mkQ U), by
        have hrk := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ U).comp V.1.subtype)
        rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
          (Submodule.comapSubtypeEquivOfLe V.2.1).finrank_eq, hU, V.2.2] at hrk
        exact Nat.add_right_cancel (hrk.trans (Nat.add_comm _ 1))⟩
    have hmapQ_inj : Function.Injective mapQ := by
      rintro ⟨V₁, hU₁, _⟩ ⟨V₂, hU₂, _⟩ h12
      have hc1 : (V₁.map (Submodule.mkQ U)).comap (Submodule.mkQ U) = V₁ := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_of_le_left hU₁]
      have hc2 : (V₂.map (Submodule.mkQ U)).comap (Submodule.mkQ U) = V₂ := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_of_le_left hU₂]
      exact Subtype.ext (hc1.symm.trans
        ((congrArg (Submodule.comap (Submodule.mkQ U)) (Subtype.ext_iff.mp h12)).trans hc2))
    have hSub1_le : Nat.card Sub1 ≤ (Fintype.card K) ^ n - 1 := by
      have h1 := (Nat.card_le_card_of_injective mapQ hmapQ_inj).trans (natCard_finrank_one_le hQ)
      have hpow_le := Nat.pow_le_pow_right (Fintype.card_pos (α := K)) hrn
      omega
    have hcard_le := Nat.card_le_card_of_injective _ (Function.injective_surjInv hsurj)
    have : Fintype Sub1 := Fintype.ofFinite Sub1
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Σ V : Sub1, C_V V), Fintype.card_sigma,
      hcard_CU, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hcard_le
    simp_rw [← Nat.card_eq_fintype_card (α := C_V _)] at hcard_le
    simp_rw [hcard_CV] at hcard_le
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card (α := Sub1)] at hcard_le
    set q := Fintype.card K
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hq1 : 1 ≤ q := by omega
    set a := q ^ n
    set b := q ^ (n * (t + 1))
    have ha2 : 2 ≤ a := hq2.trans (by simpa using Nat.pow_le_pow_right hq1 hn_pos)
    have hb2 : 2 ≤ b :=
      hq2.trans (by simpa using Nat.pow_le_pow_right hq1 (Nat.mul_pos hn_pos (Nat.succ_pos t)))
    have hpow_split : q ^ (n * (r - d + 1)) = b * a := by
      rw [show n * (r - d + 1) = n * (t + 1) + n by
        rw [show r - d + 1 = (t + 1) + 1 by omega, mul_add, mul_one], pow_add]
    have hle1 : b * a ≤ 1 + (a - 1) * (b - 1) := by
      rw [← hpow_split]
      exact hcard_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hSub1_le) 1)
    have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha2
    have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb2
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega] at hle1
    nlinarith

/-- Every additive MRD code $C \le M_n(K)$ contains an invertible matrix. -/
theorem exists_isUnit_of_isMRD [Fintype K] {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) :
    ∃ Y ∈ C, IsUnit Y := by
  classical
  have hd_le : minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) ≤ n :=
    (minRankDist_le_min (Set.toFinite _) hC.1).trans (min_le_right n n)
  obtain ⟨Y, hY, hr⟩ := exists_rank_eq_of_isMRD hC hd_le le_rfl
  refine ⟨Y, hY, ?_⟩
  have hr' : Y.rank = Fintype.card (Fin n) := hr.trans (Fintype.card_fin n).symm
  have hsurj : Function.Surjective Y.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr'
  exact Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.injective_iff_surjective.mpr hsurj)

private lemma card_le_singletonBound_of_range_le [Fintype K]
    (H : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (hH : 2 ≤ (H : Set (Matrix (Fin n) (Fin n) K)).ncard)
    (V : Submodule K (Fin n → K))
    {s : ℕ} (hs : s ≤ n) (hV : Module.finrank K V = s)
    (hrk : ∀ Z ∈ H, LinearMap.range Z.mulVecLin ≤ V) :
    (H : Set (Matrix (Fin n) (Fin n) K)).ncard ≤
      (Fintype.card K) ^ (n * (s - minRankDist (H : Set (Matrix (Fin n) (Fin n) K)) + 1)) := by
  classical
  have hd1 : 1 ≤ minRankDist (H : Set (Matrix (Fin n) (Fin n) K)) :=
    one_le_minRankDist_of_two_le_ncard (Set.toFinite _) hH
  have hd_le_s : minRankDist (H : Set (Matrix (Fin n) (Fin n) K)) ≤ s := by
    obtain ⟨Z, hZ, _, hZrk⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hH
    have hle : Module.finrank K (LinearMap.range Z.mulVecLin) ≤ Module.finrank K V :=
      Submodule.finrank_mono (hrk Z hZ)
    rw [← Matrix.rank, hZrk, hV] at hle
    exact hle
  have hs_pos : 0 < s := lt_of_lt_of_le hd1 hd_le_s
  have hn_pos : 0 < n := lt_of_lt_of_le hs_pos hs
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl V
  have hU_rk : Module.finrank K U = n - s := by
    have heq : ((Fin n → K) ⧸ V) ≃ₗ[K] U := Submodule.quotientEquivOfIsCompl V U hU
    have hq := Submodule.finrank_quotient_add_finrank V
    rw [heq.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hV] at hq
    omega
  let W := (Fin n → K) ⧸ U
  have hW : Module.finrank K W = s := by
    have hq := Submodule.finrank_quotient_add_finrank U
    change Module.finrank K W + Module.finrank K U = Module.finrank K (Fin n → K) at hq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hU_rk] at hq
    omega
  let eW : W ≃ₗ[K] (Fin s → K) := LinearEquiv.ofFinrankEq W (Fin s → K) (by simp [hW])
  let π : (Fin n → K) →ₗ[K] (Fin s → K) := eW.toLinearMap.comp (Submodule.mkQ U)
  let Φ : Matrix (Fin n) (Fin n) K →+ Matrix (Fin s) (Fin n) K :=
    { toFun := fun Z ↦ LinearMap.toMatrix' (π.comp Z.mulVecLin)
      map_zero' := by simp
      map_add' := fun Z₁ Z₂ ↦ by
        have hadd : π.comp (Z₁ + Z₂).mulVecLin = π.comp Z₁.mulVecLin + π.comp Z₂.mulVecLin := by
          ext v; simp
        rw [hadd, map_add] }
  have hΦ_rk : ∀ Z ∈ H, (Φ Z).rank = Z.rank := by
    intro Z hZ
    have hdisj : Disjoint U (LinearMap.range Z.mulVecLin) :=
      hU.disjoint.symm.mono_right (hrk Z hZ)
    have hker_eq : LinearMap.ker (π.comp Z.mulVecLin) = LinearMap.ker Z.mulVecLin := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, π, LinearEquiv.coe_coe,
        EmbeddingLike.map_eq_zero_iff]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hv ↦ Submodule.disjoint_def.mp hdisj _ hv (LinearMap.mem_range_self _ v),
        fun hv ↦ by rw [hv]; exact U.zero_mem⟩
    have hnull1 := LinearMap.finrank_range_add_finrank_ker (π.comp Z.mulVecLin)
    have hnull2 := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
    rw [hker_eq] at hnull1
    have hlin : (Φ Z).mulVecLin = π.comp Z.mulVecLin := by
      ext v i
      simp only [Φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply]
      rw [Finset.sum_eq_single v
        (fun x _ hxv ↦ by simp [hxv])
        (fun hm ↦ absurd (Finset.mem_univ v) hm)]
      simp
    have hrk1 : Module.finrank K (LinearMap.range (π.comp Z.mulVecLin)) = Z.rank := by
      change _ = Module.finrank K (LinearMap.range Z.mulVecLin)
      omega
    change Module.finrank K (LinearMap.range (Φ Z).mulVecLin) = Z.rank
    rw [hlin, hrk1]
  have hΦ_inj : Set.InjOn Φ (H : Set (Matrix (Fin n) (Fin n) K)) := by
    intro Z₁ hZ₁ Z₂ hZ₂ hEq
    have hsub : Z₁ - Z₂ ∈ H := H.sub_mem hZ₁ hZ₂
    have h0 : (Φ (Z₁ - Z₂)).rank = 0 := by rw [map_sub, hEq, sub_self, Matrix.rank_zero]
    rw [hΦ_rk (Z₁ - Z₂) hsub] at h0
    by_contra hne
    have hsub0 : Z₁ - Z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (Z₁ - Z₂).rank := by
      have : 1 ≤ minRankDist ({0, Z₁ - Z₂} : Set (Matrix (Fin n) (Fin n) K)) :=
        one_le_minRankDist_of_two_le_ncard (Set.toFinite _) (by rw [Set.ncard_pair (Ne.symm hsub0)])
      have h0mem : (0 : Matrix (Fin n) (Fin n) K) ∈ ({0, Z₁ - Z₂} : Set _) :=
        Set.mem_insert _ _
      have h1mem : Z₁ - Z₂ ∈ ({0, Z₁ - Z₂} : Set _) :=
        Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hle := minRankDist_le_rank_sub h0mem h1mem (Ne.symm hsub0)
      have hrk_neg : (0 - (Z₁ - Z₂)).rank = (Z₁ - Z₂).rank := by
        rw [zero_sub]
        have hrng : LinearMap.range (-(Z₁ - Z₂)).mulVecLin =
            LinearMap.range (Z₁ - Z₂).mulVecLin := by
          ext w
          refine ⟨fun ⟨v, hv⟩ ↦ ⟨-v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨-v, ?_⟩⟩
          · have hv' : (-(Z₁ - Z₂)) *ᵥ v = w := hv
            change (Z₁ - Z₂) *ᵥ (-v) = w
            rw [Matrix.mulVec_neg, ← Matrix.neg_mulVec]
            exact hv'
          · have hv' : (Z₁ - Z₂) *ᵥ v = w := hv
            change (-(Z₁ - Z₂)) *ᵥ (-v) = w
            rw [Matrix.mulVec_neg, ← Matrix.neg_mulVec, neg_neg]
            exact hv'
        change Module.finrank K (LinearMap.range (-(Z₁ - Z₂)).mulVecLin) =
          Module.finrank K (LinearMap.range (Z₁ - Z₂).mulVecLin)
        rw [hrng]
      rw [hrk_neg] at hle
      exact lt_of_lt_of_le Nat.zero_lt_one (this.trans hle)
    omega
  let H' : Set (Matrix (Fin s) (Fin n) K) := Φ '' (H : Set (Matrix (Fin n) (Fin n) K))
  have hH'_card : H'.ncard = (H : Set (Matrix (Fin n) (Fin n) K)).ncard :=
    Set.InjOn.ncard_image hΦ_inj
  have hH'_dist : minRankDist H' = minRankDist (H : Set (Matrix (Fin n) (Fin n) K)) := by
    rw [minRankDist_def, minRankDist_def]; congr 1; ext d; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hne, rfl⟩
      refine ⟨A, hA, B, hB, fun h ↦ hne (congrArg Φ h), ?_⟩
      rw [← map_sub, hΦ_rk _ (H.sub_mem hA hB)]
    · rintro ⟨A, hA, B, hB, hne, rfl⟩
      refine ⟨Φ A, ⟨A, hA, rfl⟩, Φ B, ⟨B, hB, rfl⟩, fun h ↦ hne (hΦ_inj hA hB h), ?_⟩
      rw [← map_sub, hΦ_rk _ (H.sub_mem hA hB)]
  have hbound := card_le_singletonBound hs_pos hn_pos H' (hH'_card.symm ▸ hH)
  rw [hH'_card, hH'_dist, max_eq_right hs, min_eq_left hs] at hbound
  exact hbound

private lemma isUnit_of_mem_leftIdealiser_of_ne_zero [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (hd : 2 ≤ minRankDist (C : Set (Matrix (Fin n) (Fin n) K)))
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ leftIdealiser C) (hA0 : A ≠ 0) :
    IsUnit A := by
  classical
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  have hn : 0 < n := pos_of_isMRDCode hC
  have hdn : d ≤ n := (minRankDist_le_min (Set.toFinite _) hC.1).trans (min_le_right n n)
  let L_A : C →+ C :=
    { toFun := fun X ↦ ⟨A * X.1, hA X.1 X.2⟩
      map_zero' := Subtype.ext (Matrix.mul_zero A)
      map_add' := fun X Y ↦ Subtype.ext (Matrix.mul_add A X.1 Y.1) }
  have hinj : Function.Injective L_A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨X, hX⟩ hAX0
    have hAX : A * X = 0 := Subtype.ext_iff.mp hAX0
    by_contra hX0
    have hX_ne : X ≠ 0 := fun h ↦ hX0 (Subtype.ext h)
    have hX_rk : d ≤ X.rank := minRankDist_le_rank_of_ne_zero hX hX_ne
    have hA_rk : 1 ≤ A.rank := by
      by_contra h0
      have hAr : A.rank = 0 := Nat.eq_zero_of_not_pos h0
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hAr
      apply hA0
      ext i j
      have hi : (A *ᵥ Pi.single j 1) i = 0 := congrFun (DFunLike.congr_fun hAr (Pi.single j 1)) i
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hi
      exact hi
    have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAX
    rw [Fintype.card_fin] at hsum
    have hAr_le : A.rank ≤ n - d := by omega
    have hkerA_rk : Module.finrank K (LinearMap.ker A.mulVecLin) = n - A.rank := by
      have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
      change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n at hnull
      omega
    let K₀ : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
      { carrier := { Z ∈ C | A * Z = 0 }
        zero_mem' := ⟨C.zero_mem, Matrix.mul_zero A⟩
        add_mem' := fun ⟨hZ₁, h1⟩ ⟨hZ₂, h2⟩ ↦
          ⟨C.add_mem hZ₁ hZ₂, by rw [Matrix.mul_add, h1, h2, add_zero]⟩
        neg_mem' := fun ⟨hZ, h1⟩ ↦ ⟨C.neg_mem hZ, by rw [Matrix.mul_neg, h1, neg_zero]⟩ }
    have hK₀_two : 2 ≤ (K₀ : Set (Matrix (Fin n) (Fin n) K)).ncard := by
      have hsub : ({0, X} : Set (Matrix (Fin n) (Fin n) K)) ⊆ (K₀ : Set _) := by
        rintro Z (rfl | rfl); exacts [K₀.zero_mem, ⟨hX, hAX⟩]
      exact (Set.ncard_pair hX_ne.symm) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have hK₀_d : d ≤ minRankDist (K₀ : Set (Matrix (Fin n) (Fin n) K)) := by
      obtain ⟨Z, hZ, hZ0, hZrk⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hK₀_two
      rw [← hZrk]
      exact minRankDist_le_rank_of_ne_zero hZ.1 hZ0
    have hK₀_bound := card_le_singletonBound_of_range_le K₀ hK₀_two
      (LinearMap.ker A.mulVecLin) (Nat.sub_le n A.rank) hkerA_rk fun Z hZ ↦ by
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hZ.2, Matrix.zero_mulVec]
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hK₀_card_lt : (K₀ : Set (Matrix (Fin n) (Fin n) K)).ncard <
        (C : Set (Matrix (Fin n) (Fin n) K)).ncard := by
      rw [hC.2]
      refine lt_of_le_of_lt hK₀_bound ?_
      exact Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.mul_lt_mul_of_pos_left (by omega) hn)
    let R_A : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
      { carrier := Set.range (fun X : C ↦ (L_A X).1)
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨X₁, rfl⟩ ⟨X₂, rfl⟩
          exact ⟨X₁ + X₂, by simp⟩
        neg_mem' := by
          rintro _ ⟨X₁, rfl⟩
          exact ⟨-X₁, by simp⟩ }
    have hcard_mul : (R_A : Set (Matrix (Fin n) (Fin n) K)).ncard *
        (K₀ : Set (Matrix (Fin n) (Fin n) K)).ncard =
        (C : Set (Matrix (Fin n) (Fin n) K)).ncard := by
      let G := AddMonoidHom.range L_A
      have hG : (G : Set C).ncard = (R_A : Set (Matrix (Fin n) (Fin n) K)).ncard := by
        have : (R_A : Set (Matrix (Fin n) (Fin n) K)) = Subtype.val '' (G : Set C) := by
          ext Z
          exact ⟨fun ⟨Y, hY⟩ ↦ ⟨L_A Y, ⟨Y, rfl⟩, hY⟩, fun ⟨_, ⟨Y, rfl⟩, hY⟩ ↦ ⟨Y, hY⟩⟩
        rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hker_card : (AddMonoidHom.ker L_A : Set C).ncard =
          (K₀ : Set (Matrix (Fin n) (Fin n) K)).ncard := by
        have : (K₀ : Set (Matrix (Fin n) (Fin n) K)) =
            Subtype.val '' (AddMonoidHom.ker L_A : Set C) := by
          ext Z; constructor
          · rintro ⟨hZC, hAZ⟩
            exact ⟨⟨Z, hZC⟩, Subtype.ext hAZ, rfl⟩
          · rintro ⟨⟨Z, hZC⟩, hkerZ, rfl⟩
            exact ⟨hZC, Subtype.ext_iff.mp hkerZ⟩
        rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [← hG, ← hker_card, ← Nat.card_coe_set_eq (G : Set C),
        ← Nat.card_coe_set_eq (AddMonoidHom.ker L_A : Set C),
        ← Nat.card_coe_set_eq (C : Set (Matrix (Fin n) (Fin n) K))]
      change Nat.card G * Nat.card (AddMonoidHom.ker L_A) = Nat.card C
      have hquot := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddMonoidHom.ker L_A)
      rw [hquot]
      have e : G ≃+ (C ⧸ AddMonoidHom.ker L_A) :=
        (QuotientAddGroup.quotientKerEquivRange L_A).symm
      rw [Nat.card_congr e.toEquiv]
    have hrange_two : 2 ≤ (R_A : Set (Matrix (Fin n) (Fin n) K)).ncard := by
      by_contra hlt2
      have hle1 : (R_A : Set (Matrix (Fin n) (Fin n) K)).ncard ≤ 1 :=
        Nat.lt_succ_iff.mp (not_le.mp hlt2)
      have hmul_le : (R_A : Set (Matrix (Fin n) (Fin n) K)).ncard *
          (K₀ : Set (Matrix (Fin n) (Fin n) K)).ncard ≤
          1 * (K₀ : Set (Matrix (Fin n) (Fin n) K)).ncard :=
        Nat.mul_le_mul_right _ hle1
      rw [hcard_mul, one_mul] at hmul_le
      exact not_lt_of_ge hmul_le hK₀_card_lt
    have hR_sub : (R_A : Set (Matrix (Fin n) (Fin n) K)) ⊆ (C : Set _) := by
      rintro _ ⟨Y, rfl⟩; exact (L_A Y).2
    have hR_d : d ≤ minRankDist (R_A : Set (Matrix (Fin n) (Fin n) K)) := by
      obtain ⟨Z, hZ, hZ0, hZrk⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hrange_two
      rw [← hZrk]
      exact minRankDist_le_rank_of_ne_zero (hR_sub hZ) hZ0
    have hR_bound := card_le_singletonBound_of_range_le R_A hrange_two
      (LinearMap.range A.mulVecLin) (hAr_le.trans (Nat.sub_le n d)) rfl fun Z hZ ↦ by
        rcases hZ with ⟨Y, rfl⟩
        rintro _ ⟨v, rfl⟩
        exact ⟨Y.1.mulVec v, by simp [L_A, Matrix.mulVec_mulVec]⟩
    have hC_le : (C : Set (Matrix (Fin n) (Fin n) K)).ncard ≤
        (Fintype.card K) ^
          (n * (A.rank - minRankDist (R_A : Set (Matrix (Fin n) (Fin n) K)) + 1) +
            n * (n - A.rank - minRankDist (K₀ : Set (Matrix (Fin n) (Fin n) K)) + 1)) := by
      rw [← hcard_mul, pow_add]
      exact Nat.mul_le_mul hR_bound hK₀_bound
    rw [hC.2] at hC_le
    have hexp : n * (n - d + 1) ≤
        n * (A.rank - minRankDist (R_A : Set (Matrix (Fin n) (Fin n) K)) + 1) +
          n * (n - A.rank - minRankDist (K₀ : Set (Matrix (Fin n) (Fin n) K)) + 1) :=
      (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := K))).mp hC_le
    rw [← Nat.mul_add] at hexp
    have hexp' : n - d + 1 ≤
        (A.rank - minRankDist (R_A : Set (Matrix (Fin n) (Fin n) K)) + 1) +
          (n - A.rank - minRankDist (K₀ : Set (Matrix (Fin n) (Fin n) K)) + 1) :=
      Nat.le_of_mul_le_mul_left hexp hn
    have hd_ge2 : 2 ≤ d := hd
    have hR_le : minRankDist (R_A : Set (Matrix (Fin n) (Fin n) K)) ≤ A.rank := by
      obtain ⟨Z, hZ, _, hZrk⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hrange_two
      rcases hZ with ⟨Y, rfl⟩
      rw [← hZrk]
      exact Matrix.rank_mul_le_left A Y.1
    have hK₀_le : minRankDist (K₀ : Set (Matrix (Fin n) (Fin n) K)) ≤ n - A.rank := by
      obtain ⟨Z, hZ, _, hZrk⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hK₀_two
      rw [← hZrk]
      have hs := Matrix.rank_add_rank_le_card_of_mul_eq_zero hZ.2
      rw [Fintype.card_fin] at hs
      omega
    omega
  have hsurj : Function.Surjective L_A :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2
  obtain ⟨Y, hY, huY⟩ := exists_isUnit_of_isMRD hC
  obtain ⟨⟨X, hX⟩, hAX⟩ := hsurj ⟨Y, hY⟩
  have hAX' : A * X = Y := Subtype.ext_iff.mp hAX
  rcases huY with ⟨u, rfl⟩
  have h1 : A * (X * u⁻¹.1) = 1 := by
    rw [← Matrix.mul_assoc, hAX', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact ⟨⟨A, X * u⁻¹.1, h1, mul_eq_one_comm.mp h1⟩, rfl⟩

/-- **Lunardon--Trombetti--Zhou left idealiser field theorem**: if $C \le M_n(K)$ is an additive MRD
code with minimum rank distance $d(C) \ge 2$, then its left idealiser $\mathcal{I}_\ell(C)$ is a
field. -/
theorem isField_leftIdealiser_of_isMRD [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (hd : 2 ≤ minRankDist (C : Set (Matrix (Fin n) (Fin n) K))) :
    IsField (leftIdealiser C) := by
  classical
  have hn : 0 < n := pos_of_isMRDCode hC
  have hnt : Nontrivial (leftIdealiser C) := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrFun (congrFun (Subtype.ext_iff.mp h) ⟨0, hn⟩) ⟨0, hn⟩
    simp at h00⟩⟩
  have hnz : NoZeroDivisors (leftIdealiser C) := ⟨fun {a b} hab ↦ by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rcases isUnit_of_mem_leftIdealiser_of_ne_zero hC hd a.2 (fun h ↦ ha (Subtype.ext h)) with
        ⟨u, hu⟩
      have h1 : u.1 * b.1 = 0 := hu ▸ Subtype.ext_iff.mp hab
      exact Subtype.ext (by simpa [Matrix.mul_assoc] using congrArg (u⁻¹.1 * ·) h1)⟩
  exact @Finite.isDomain_to_isField (leftIdealiser C) _ _ (@NoZeroDivisors.to_isDomain _ _ hnt hnz)

/-- **Lunardon--Trombetti--Zhou right idealiser field theorem**: if $C \le M_n(K)$ is an additive
MRD code with minimum rank distance $d(C) \ge 2$, then its right idealiser $\mathcal{I}_r(C)$ is a
field. -/
theorem isField_rightIdealiser_of_isMRD [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (hd : 2 ≤ minRankDist (C : Set (Matrix (Fin n) (Fin n) K))) :
    IsField (rightIdealiser C) := by
  have hn : 0 < n := pos_of_isMRDCode hC
  have hCT : IsMRDCode (adjointAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) := by
    rw [coe_adjointAddSubgroup, isMRDCode_adjointCode]; exact hC
  have hdT : 2 ≤ minRankDist (adjointAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) := by
    rw [coe_adjointAddSubgroup, minRankDist_adjointCode]; exact hd
  have hfL := isField_leftIdealiser_of_isMRD hCT hdT
  have : Nontrivial (leftIdealiser (adjointAddSubgroup C)) := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrFun (congrFun (Subtype.ext_iff.mp h) ⟨0, hn⟩) ⟨0, hn⟩
    simp at h00⟩⟩
  let e : rightIdealiser C ≃+* (leftIdealiser (adjointAddSubgroup C))ᵐᵒᵖ :=
    { toFun := fun B ↦ MulOpposite.op ⟨B.1ᵀ, by
        rintro _ ⟨X, hX, rfl⟩
        exact ⟨X * B.1, B.2 X hX, Matrix.transpose_mul X B.1⟩⟩
      invFun := fun A ↦ ⟨A.unop.1ᵀ, fun X hX ↦ by
        obtain ⟨Y, hY, hYX⟩ := A.unop.2 Xᵀ ⟨X, hX, rfl⟩
        have h1 := congrArg Matrix.transpose hYX
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at h1
        exact h1 ▸ hY⟩
      left_inv := fun B ↦ by ext; simp
      right_inv := fun A ↦ MulOpposite.unop_injective (by ext; simp)
      map_mul' := fun B₁ B₂ ↦ MulOpposite.unop_injective (by ext; simp [Matrix.transpose_mul])
      map_add' := fun B₁ B₂ ↦ MulOpposite.unop_injective (by ext; simp [Matrix.transpose_add]) }
  have hfOp : IsField (leftIdealiser (adjointAddSubgroup C))ᵐᵒᵖ :=
    { exists_pair_ne := ⟨MulOpposite.op 1, MulOpposite.op 0,
        fun h ↦ one_ne_zero (MulOpposite.op_injective h)⟩
      mul_comm := fun a b ↦ MulOpposite.unop_injective (hfL.mul_comm b.unop a.unop)
      mul_inv_cancel := fun {a} ha ↦ by
        obtain ⟨b, hb⟩ := hfL.mul_inv_cancel (fun h ↦ ha (MulOpposite.unop_injective h))
        exact ⟨MulOpposite.op b, MulOpposite.unop_injective (by
          change b * a.unop = 1; rw [hfL.mul_comm]; exact hb)⟩ }
  exact @MulEquiv.isField _ _ _ _ hfOp e.toMulEquiv

end IdealisersAndLTZ

/-! ### Centraliser field theorem and equivalence invariance of nuclear parameters -/

section CentraliserAndNuclearParameters

variable {K : Type*} [Field K] {n : ℕ}

instance instAlgebraCentraliser (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Algebra K (centraliser C) where
  smul c A := ⟨c • A.1, fun X hX ↦ by rw [Matrix.smul_mul, A.2 X hX, Matrix.mul_smul]⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K (Matrix (Fin n) (Fin n) K) c, fun X _ ↦ by
        simp [Algebra.algebraMap_eq_smul_one]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' a b := Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' a b := Subtype.ext (map_add _ a b) }
  commutes' c A := Subtype.ext (Algebra.commutes c A.1)
  smul_def' c A := Subtype.ext (Algebra.smul_def c A.1)

/-- For $n > 0$ and any additive code $C \le M_n(K)$, the centraliser $\mathrm{Cen}(C)$ contains a
subfield isomorphic to $K$ via scalar matrices. -/
theorem centraliser_contains_field (hn : 0 < n) (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Function.Injective (algebraMap K (centraliser C)) := by
  intro a b hab
  have hmat : algebraMap K (Matrix (Fin n) (Fin n) K) a =
      algebraMap K (Matrix (Fin n) (Fin n) K) b :=
    Subtype.ext_iff.mp hab
  have h00 := congrFun (congrFun hmat ⟨0, hn⟩) ⟨0, hn⟩
  simpa [Algebra.algebraMap_eq_smul_one] using h00

private lemma isUnit_of_mem_centraliser_of_ne_zero [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ centraliser C) (hne : A ≠ 0) :
    IsUnit A := by
  classical
  by_contra hnu
  have hninj : ¬ Function.Injective Aᵀ.mulVecLin := by
    intro hinj
    have huT : IsUnit Aᵀ := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact hnu ((Matrix.isUnit_iff_isUnit_det A).mpr
      (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det Aᵀ).mp huT))
  obtain ⟨v, hv0, hvA⟩ : ∃ v : Fin n → K, v ≠ 0 ∧ Matrix.vecMul v A = 0 := by
    rw [injective_iff_map_eq_zero] at hninj
    push Not at hninj
    rcases hninj with ⟨v, hvA, hv0⟩
    exact ⟨v, hv0, by simpa [Matrix.mulVec_transpose] using hvA⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin n, A i ≠ 0 := by
    by_contra! h; exact hne (Matrix.ext fun i j ↦ congrFun (h i) j)
  obtain ⟨Y, hY, hvY⟩ := exists_vecMul_eq_of_isMRD hC hv0 (Pi.single i 1)
  have hcomm : A * Y = Y * A := hA Y hY
  have hcalc : A i = 0 := by
    calc
      A i = Matrix.vecMul (Pi.single i 1) A := by
            ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      _ = Matrix.vecMul (Matrix.vecMul v Y) A := by rw [hvY]
      _ = Matrix.vecMul v (Y * A) := by rw [Matrix.vecMul_vecMul]
      _ = Matrix.vecMul v (A * Y) := by rw [hcomm]
      _ = Matrix.vecMul (Matrix.vecMul v A) Y := by rw [Matrix.vecMul_vecMul]
      _ = Matrix.vecMul 0 Y := by rw [hvA]
      _ = 0 := Matrix.zero_vecMul Y
  exact hi hcalc

private lemma isField_subring_of_centraliser [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (S : Subring (Matrix (Fin n) (Fin n) K)) (hSC : S ≤ centraliser C) :
    IsField S := by
  classical
  have hn : 0 < n := pos_of_isMRDCode hC
  have hnt : Nontrivial S := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrFun (congrFun (Subtype.ext_iff.mp h) ⟨0, hn⟩) ⟨0, hn⟩
    simp at h00⟩⟩
  have hnz : NoZeroDivisors S := ⟨fun {a b} hab ↦ by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rcases isUnit_of_mem_centraliser_of_ne_zero hC (hSC a.2) (fun h ↦ ha (Subtype.ext h)) with
        ⟨u, hu⟩
      have h1 : u.1 * b.1 = 0 := hu ▸ Subtype.ext_iff.mp hab
      exact Subtype.ext (by simpa [Matrix.mul_assoc] using congrArg (u⁻¹.1 * ·) h1)⟩
  exact @Finite.isDomain_to_isField S _ _ (@NoZeroDivisors.to_isDomain _ _ hnt hnz)

/-- If $C \le M_n(K)$ is an additive MRD code, then $\mathrm{Cen}(C)$ is a field. -/
theorem isField_centraliser_of_isMRD [Fintype K] {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) :
    IsField (centraliser C) :=
  isField_subring_of_centraliser hC (centraliser C) le_rfl

/-- If $C \le M_n(K)$ is an additive MRD code, then its centre $Z(C)$ is a field. -/
theorem isField_codeCentre_of_isMRD [Fintype K] {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) :
    IsField (codeCentre C) :=
  isField_subring_of_centraliser hC (codeCentre C) inf_le_right

/-- Auxiliary $K$-algebra isomorphism $B \simeqₐ[K] K$ when a finite field $B$ embeds into
$M_n(K)$ and commutes with a matrix of rank $n - 1$. -/
noncomputable def centraliserAlgEquivAux {B : Type*} [Field B] [Algebra K B]
    (hn : 0 < n) (φ : B →ₐ[K] Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (hcomm : ∀ b : B, φ b * X = X * φ b) (hrank : X.rank = n - 1) :
    B ≃ₐ[K] K := by
  let modB : Module B (Fin n → K) :=
    { smul := fun b v ↦ (φ b).mulVec v
      one_smul := fun v ↦ by change (φ 1).mulVec v = v; simp
      mul_smul := fun a b v ↦ by
        change (φ (a * b)).mulVec v = (φ a).mulVec ((φ b).mulVec v)
        simp [Matrix.mulVec_mulVec]
      smul_zero := fun b ↦ Matrix.mulVec_zero _
      smul_add := fun b u v ↦ Matrix.mulVec_add _ u v
      add_smul := fun a b v ↦ by
        change (φ (a + b)).mulVec v = (φ a).mulVec v + (φ b).mulVec v
        simp [Matrix.add_mulVec]
      zero_smul := fun v ↦ by change (φ 0).mulVec v = 0; simp }
  let towerB : @IsScalarTower K B (Fin n → K) _ modB.toSMul _ :=
    ⟨fun c b v ↦ by
      change (φ (c • b)).mulVec v = c • (φ b).mulVec v
      rw [map_smul, Matrix.smul_mulVec]⟩
  have : Nontrivial (Matrix (Fin n) (Fin n) K) :=
    ⟨⟨1, 0, fun h ↦ by have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩; simp at this⟩⟩
  have hfinB : @Module.Finite K B _ _ (Algebra.toModule) :=
    Module.Finite.of_injective φ.toLinearMap (RingHom.injective φ.toRingHom)
  have hdvd_n : Module.finrank K B ∣ n := by
    have hmul := @Module.finrank_mul_finrank K B (Fin n → K) _ _ _ _ modB _ towerB _ inferInstance
      (Module.Free.of_divisionRing K B) (@Module.Free.of_divisionRing B (Fin n → K) _ _ modB)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hmul
    exact ⟨@Module.finrank B (Fin n → K) _ _ modB, hmul.symm⟩
  have hdvd_rank : Module.finrank K B ∣ n - 1 := by
    let rngK : Submodule K (Fin n → K) := LinearMap.range X.mulVecLin
    let modR : Module B rngK :=
      { smul := fun b y ↦ ⟨(φ b).mulVec y.1, by
          rcases y with ⟨y, x, rfl⟩
          refine ⟨(φ b).mulVec x, ?_⟩
          change X.mulVec ((φ b).mulVec x) = (φ b).mulVec (X.mulVec x)
          rw [Matrix.mulVec_mulVec, ← hcomm b, ← Matrix.mulVec_mulVec]⟩
        one_smul := fun ⟨y, hy⟩ ↦ Subtype.ext (by
          change (φ 1).mulVec y = y
          simp)
        mul_smul := fun a b ⟨y, hy⟩ ↦ Subtype.ext (by
          change (φ (a * b)).mulVec y = (φ a).mulVec ((φ b).mulVec y)
          simp [Matrix.mulVec_mulVec])
        smul_zero := fun b ↦ Subtype.ext (by change (φ b).mulVec 0 = 0; exact Matrix.mulVec_zero _)
        smul_add := fun b ⟨y₁, _⟩ ⟨y₂, _⟩ ↦ Subtype.ext (Matrix.mulVec_add _ y₁ y₂)
        add_smul := fun a b ⟨y, _⟩ ↦ Subtype.ext (by
          change (φ (a + b)).mulVec y = (φ a).mulVec y + (φ b).mulVec y
          simp [Matrix.add_mulVec])
        zero_smul := fun ⟨y, _⟩ ↦ Subtype.ext (by
          change (φ 0).mulVec y = 0
          simp) }
    let towerR : @IsScalarTower K B rngK _ modR.toSMul _ :=
      ⟨fun c b ⟨y, _⟩ ↦ Subtype.ext (by
        change (φ (c • b)).mulVec y = c • (φ b).mulVec y
        rw [map_smul, Matrix.smul_mulVec])⟩
    have hmul := @Module.finrank_mul_finrank K B rngK _ _ _ _ modR _ towerR _ inferInstance
      (Module.Free.of_divisionRing K B) (@Module.Free.of_divisionRing B rngK _ _ modR)
    change Module.finrank K B * @Module.finrank B rngK _ _ modR = X.rank at hmul
    rw [hrank] at hmul
    exact ⟨@Module.finrank B rngK _ _ modR, hmul.symm⟩
  have hm1 : Module.finrank K B = 1 := by
    have h1 : Module.finrank K B ∣ n - (n - 1) := Nat.dvd_sub hdvd_n hdvd_rank
    rw [show n - (n - 1) = 1 by omega] at h1
    exact Nat.dvd_one.mp h1
  have hinj : Function.Injective (Algebra.ofId K B) :=
    RingHom.injective (Algebra.ofId K B).toRingHom
  have hdim_eq : Module.finrank K K = Module.finrank K B := by rw [hm1, Module.finrank_self]
  have hsurj : Function.Surjective (Algebra.ofId K B) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
      (show Function.Injective (Algebra.ofId K B).toLinearMap from hinj)
  exact (AlgEquiv.ofBijective (Algebra.ofId K B) ⟨hinj, hsurj⟩).symm

/-- If $C \le M_n(K)$ is an additive MRD code with minimum distance $d(C) < n$, then its
centraliser $\mathrm{Cen}(C)$ is isomorphic as a $K$-algebra to $K$. -/
noncomputable def centraliserAlgEquivOfIsMRD [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (hd : minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) < n) :
    centraliser C ≃ₐ[K] K := by
  classical
  have hn : 0 < n := pos_of_isMRDCode hC
  have hex := exists_rank_eq_of_isMRD hC (Nat.le_pred_of_lt hd) (Nat.sub_le n 1)
  let X := Classical.choose hex
  have hX := Classical.choose_spec hex
  have hf : IsField (centraliser C) := isField_centraliser_of_isMRD hC
  let φ : centraliser C →ₐ[K] Matrix (Fin n) (Fin n) K :=
    { toRingHom := (centraliser C).subtype, commutes' := fun _ ↦ rfl }
  exact @centraliserAlgEquivAux K _ n (centraliser C) hf.toField (instAlgebraCentraliser C) hn φ X
    (fun b ↦ b.2 X hX.1) hX.2

/-- Every additive MRD code $C \le M_n(K)$ is equivalent to an additive MRD code containing the
identity matrix. -/
theorem exists_isCodeEquiv_one_mem_of_isMRD [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K))) :
    ∃ C' : AddSubgroup (Matrix (Fin n) (Fin n) K),
      IsCodeEquiv (C : Set (Matrix (Fin n) (Fin n) K))
        (C' : Set (Matrix (Fin n) (Fin n) K)) ∧
      (1 : Matrix (Fin n) (Fin n) K) ∈ C' := by
  obtain ⟨Y, hY, huY⟩ := exists_isUnit_of_isMRD hC
  rcases huY with ⟨u, rfl⟩
  let C' : AddSubgroup (Matrix (Fin n) (Fin n) K) := C.map (AddMonoidHom.mulLeft u⁻¹.1)
  refine ⟨C', ⟨u⁻¹, 1, RingEquiv.refl K, ?_⟩, ⟨u.1, hY, by simp⟩⟩
  ext A; simp [C']

/-- Conjugation/automorphism ring isomorphism between subrings satisfying a pointwise membership
transfer condition. -/
noncomputable def subringConjRingEquiv
    (S₁ S₂ : Subring (Matrix (Fin n) (Fin n) K))
    (U : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K)
    (hmem : ∀ A : Matrix (Fin n) (Fin n) K, A ∈ S₁ ↔ U.1 * A.map ρ * U⁻¹.1 ∈ S₂) :
    S₁ ≃+* S₂ := by
  classical
  let e : Matrix (Fin n) (Fin n) K ≃+* Matrix (Fin n) (Fin n) K := RingEquiv.mapMatrix ρ
  let conj : Matrix (Fin n) (Fin n) K ≃+* Matrix (Fin n) (Fin n) K :=
    { toFun := fun A ↦ U.1 * e A * U⁻¹.1
      invFun := fun B ↦ e.symm (U⁻¹.1 * B * U.1)
      left_inv := fun A ↦ by ext i j; simp [e, Matrix.mul_assoc]
      right_inv := fun B ↦ by
        simp only [map_mul, RingEquiv.apply_symm_apply, Matrix.mul_assoc, Units.mul_inv,
          Matrix.mul_one, Units.mul_inv_cancel_left]
      map_mul' := fun A₁ A₂ ↦ by simp [Matrix.mul_assoc]
      map_add' := fun A₁ A₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul] }
  have hmem' : ∀ A : Matrix (Fin n) (Fin n) K, A ∈ S₁ ↔ conj A ∈ S₂ := hmem
  refine
    { toFun := fun A ↦ ⟨conj A.1, (hmem' A.1).mp A.2⟩
      invFun := fun B ↦ ⟨conj.symm B.1, (hmem' (conj.symm B.1)).mpr (by simp)⟩
      left_inv := fun A ↦ Subtype.ext (conj.left_inv A.1)
      right_inv := fun B ↦ Subtype.ext (conj.right_inv B.1)
      map_mul' := fun A₁ A₂ ↦ Subtype.ext (conj.map_mul A₁.1 A₂.1)
      map_add' := fun A₁ A₂ ↦ Subtype.ext (conj.map_add A₁.1 A₂.1) }

/-- Membership transfer for left idealisers under code equivalence. -/
lemma mem_leftIdealiser_conj_iff
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (U V : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K)
    (hC₂ : (C₂ : Set (Matrix (Fin n) (Fin n) K)) =
      (fun A ↦ U.1 * A.map ρ * V.1) '' (C₁ : Set (Matrix (Fin n) (Fin n) K)))
    (A : Matrix (Fin n) (Fin n) K) :
    A ∈ leftIdealiser C₁ ↔ U.1 * A.map ρ * U⁻¹.1 ∈ leftIdealiser C₂ := by
  have hmem2 : ∀ Z, Z ∈ C₂ ↔ ∃ X ∈ C₁, U.1 * X.map ρ * V.1 = Z := fun Z ↦ by
    rw [← SetLike.mem_coe, hC₂]; rfl
  simp only [mem_leftIdealiser_iff, hmem2]
  constructor
  · rintro hA _ ⟨X, hX, rfl⟩
    exact ⟨A * X, hA X hX, by simp [Matrix.map_mul, Matrix.mul_assoc]⟩
  · rintro hB X hX
    obtain ⟨Y, hY, hYX⟩ := hB (U.1 * X.map ρ * V.1) ⟨X, hX, rfl⟩
    have hYX' : U.1 * (A * X).map ρ * V.1 = U.1 * Y.map ρ * V.1 := by
      rw [hYX]; simp [Matrix.map_mul, Matrix.mul_assoc]
    exact (codeEquiv_map_injective U V ρ hYX') ▸ hY

/-- Membership transfer for right idealisers under code equivalence. -/
lemma mem_rightIdealiser_conj_iff
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (U V : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K)
    (hC₂ : (C₂ : Set (Matrix (Fin n) (Fin n) K)) =
      (fun A ↦ U.1 * A.map ρ * V.1) '' (C₁ : Set (Matrix (Fin n) (Fin n) K)))
    (B : Matrix (Fin n) (Fin n) K) :
    B ∈ rightIdealiser C₁ ↔ V⁻¹.1 * B.map ρ * (V⁻¹)⁻¹.1 ∈ rightIdealiser C₂ := by
  have hmem2 : ∀ Z, Z ∈ C₂ ↔ ∃ X ∈ C₁, U.1 * X.map ρ * V.1 = Z := fun Z ↦ by
    rw [← SetLike.mem_coe, hC₂]; rfl
  simp only [inv_inv, mem_rightIdealiser_iff, hmem2]
  constructor
  · rintro hB _ ⟨X, hX, rfl⟩
    exact ⟨X * B, hB X hX, by simp [Matrix.map_mul, Matrix.mul_assoc]⟩
  · rintro hA X hX
    obtain ⟨Y, hY, hYX⟩ := hA (U.1 * X.map ρ * V.1) ⟨X, hX, rfl⟩
    have hYX' : U.1 * (X * B).map ρ * V.1 = U.1 * Y.map ρ * V.1 := by
      rw [hYX]; simp [Matrix.map_mul, Matrix.mul_assoc]
    exact (codeEquiv_map_injective U V ρ hYX') ▸ hY

/-- Ring isomorphism between left idealisers of equivalent additive codes. -/
noncomputable def leftIdealiserRingEquivOfIsCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K))) :
    leftIdealiser C₁ ≃+* leftIdealiser C₂ := by
  classical
  let U := Classical.choose h
  let V := Classical.choose (Classical.choose_spec h)
  let ρ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  exact subringConjRingEquiv (leftIdealiser C₁) (leftIdealiser C₂) U ρ
    (mem_leftIdealiser_conj_iff U V ρ
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))

/-- Ring isomorphism between right idealisers of equivalent additive codes. -/
noncomputable def rightIdealiserRingEquivOfIsCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K))) :
    rightIdealiser C₁ ≃+* rightIdealiser C₂ := by
  classical
  let U := Classical.choose h
  let V := Classical.choose (Classical.choose_spec h)
  let ρ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  exact subringConjRingEquiv (rightIdealiser C₁) (rightIdealiser C₂) V⁻¹ ρ
    (mem_rightIdealiser_conj_iff U V ρ
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))

/-- Right-scaling an additive code containing `1` by an invertible codeword preserves its
centraliser and centre. -/
lemma centraliser_and_codeCentre_eq_mulRight_unit
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)} (h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ C)
    (E : (Matrix (Fin n) (Fin n) K)ˣ) (hE : E.1 ∈ C) :
    let C' : AddSubgroup (Matrix (Fin n) (Fin n) K) := C.map (AddMonoidHom.mulRight E⁻¹.1)
    centraliser C = centraliser C' ∧ codeCentre C = codeCentre C' := by
  intro C'
  have hL : E⁻¹.1 * E.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hR : E.1 * E⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmemC' : ∀ Z : Matrix (Fin n) (Fin n) K, Z ∈ C' ↔ Z * E.1 ∈ C := fun Z ↦
    ⟨fun ⟨Y, hY, hy⟩ ↦ hy ▸ by simpa [Matrix.mul_assoc, hL] using hY,
     fun hZE ↦ ⟨Z * E.1, hZE, by simp [Matrix.mul_assoc]⟩⟩
  have hcen : centraliser C = centraliser C' := by
    ext A
    simp only [mem_centraliser_iff]
    constructor
    · intro hA Z hZ
      have hZE := (hmemC' Z).mp hZ
      have hAE : A * E.1 = E.1 * A := hA E.1 hE
      have hAEinv : A * E⁻¹.1 = E⁻¹.1 * A := by
        calc A * E⁻¹.1 = E⁻¹.1 * (E.1 * A) * E⁻¹.1 := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
          _ = E⁻¹.1 * (A * E.1) * E⁻¹.1 := by rw [hAE]
          _ = E⁻¹.1 * A := by simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
      calc A * Z = A * (Z * E.1) * E⁻¹.1 := by simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
        _ = (Z * E.1) * A * E⁻¹.1 := by rw [hA (Z * E.1) hZE]
        _ = (Z * E.1) * (A * E⁻¹.1) := by simp only [Matrix.mul_assoc]
        _ = (Z * (E.1 * E⁻¹.1)) * A := by rw [hAEinv]; simp only [Matrix.mul_assoc]
        _ = Z * A := by rw [hR, Matrix.mul_one]
    · intro hA X hX
      have hAEinv : A * E⁻¹.1 = E⁻¹.1 * A :=
        hA E⁻¹.1 ((hmemC' E⁻¹.1).mpr (by simpa [hL] using h1))
      have hAE : A * E.1 = E.1 * A := by
        calc A * E.1 = E.1 * (E⁻¹.1 * A) * E.1 := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
          _ = E.1 * (A * E⁻¹.1) * E.1 := by rw [hAEinv]
          _ = E.1 * A := by simp only [Matrix.mul_assoc, hL, Matrix.mul_one]
      calc A * X = A * (X * E⁻¹.1) * E.1 := by simp only [Matrix.mul_assoc, hL, Matrix.mul_one]
        _ = (X * E⁻¹.1) * A * E.1 := by
          rw [hA (X * E⁻¹.1) ((hmemC' _).mpr (by simpa [Matrix.mul_assoc, hL] using hX))]
        _ = (X * E⁻¹.1) * (A * E.1) := by simp only [Matrix.mul_assoc]
        _ = (X * (E⁻¹.1 * E.1)) * A := by rw [hAE]; simp only [Matrix.mul_assoc]
        _ = X * A := by rw [hL, Matrix.mul_one]
  refine ⟨hcen, ?_⟩
  ext A
  simp only [mem_codeCentre_iff, hcen, mem_leftIdealiser_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun hA Z hZ ↦ (hmemC' _).mpr (by simpa [Matrix.mul_assoc] using hA _ ((hmemC' Z).mp hZ)),
    fun hA X hX ↦ by
      have h1' := (hmemC' _).mp
        (hA _ ((hmemC' (X * E⁻¹.1)).mpr (by simpa [Matrix.mul_assoc, hL] using hX)))
      simpa [Matrix.mul_assoc, hL] using h1'⟩

/-- Membership transfer for centralisers under unitary conjugation equivalence. -/
lemma mem_centraliser_conj_iff
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (U : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K)
    (hC₂ : (C₂ : Set (Matrix (Fin n) (Fin n) K)) =
      (fun A ↦ U.1 * A.map ρ * U⁻¹.1) '' (C₁ : Set (Matrix (Fin n) (Fin n) K)))
    (A : Matrix (Fin n) (Fin n) K) :
    A ∈ centraliser C₁ ↔ U.1 * A.map ρ * U⁻¹.1 ∈ centraliser C₂ := by
  have hmem2 : ∀ Z, Z ∈ C₂ ↔ ∃ X ∈ C₁, U.1 * X.map ρ * U⁻¹.1 = Z := fun Z ↦ by
    rw [← SetLike.mem_coe, hC₂]; rfl
  simp only [mem_centraliser_iff, hmem2]
  constructor
  · rintro hA _ ⟨X, hX, rfl⟩
    have hAX : (A * X).map ρ = (X * A).map ρ := congrArg (·.map ρ) (hA X hX)
    simp only [Matrix.map_mul] at hAX
    calc
      U.1 * A.map ρ * U⁻¹.1 * (U.1 * X.map ρ * U⁻¹.1)
          = U.1 * (A.map ρ * X.map ρ) * U⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = U.1 * (X.map ρ * A.map ρ) * U⁻¹.1 := by rw [hAX]
      _ = U.1 * X.map ρ * U⁻¹.1 * (U.1 * A.map ρ * U⁻¹.1) := by simp [Matrix.mul_assoc]
  · rintro hB X hX
    have hcomm := hB (U.1 * X.map ρ * U⁻¹.1) ⟨X, hX, rfl⟩
    have hL : U.1 * (A * X).map ρ * U⁻¹.1 = U.1 * (X * A).map ρ * U⁻¹.1 := by
      simpa [Matrix.map_mul, Matrix.mul_assoc] using hcomm
    exact codeEquiv_map_injective U U⁻¹ ρ hL

lemma isCodeEquiv_conjugate_of_one_mem
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K)))
    (h1₂ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₂) :
    ∃ (E : (Matrix (Fin n) (Fin n) K)ˣ) (U : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K),
      E.1 ∈ C₁ ∧
      (C₂ : Set (Matrix (Fin n) (Fin n) K)) =
        (fun A ↦ U.1 * A.map ρ * U⁻¹.1) ''
          ((C₁.map (AddMonoidHom.mulRight E⁻¹.1) : AddSubgroup _) :
            Set (Matrix (Fin n) (Fin n) K)) := by
  classical
  rcases h with ⟨U, V, ρ, hC₂⟩
  obtain ⟨E₀, hE₀, hUEV⟩ : (1 : Matrix (Fin n) (Fin n) K) ∈
      (fun A ↦ U.1 * A.map ρ * V.1) '' (C₁ : Set (Matrix (Fin n) (Fin n) K)) :=
    hC₂ ▸ h1₂
  have hdet : U.1.det * (E₀.map ρ).det * V.1.det = 1 := by
    have hd := congrArg Matrix.det hUEV
    simp only [Matrix.det_mul, Matrix.det_one] at hd
    exact hd
  have huE₀ : IsUnit E₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hmap0 : (E₀.map ρ).det = 0 := by
      change (ρ.toRingHom.mapMatrix E₀).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    rw [hmap0, mul_zero, zero_mul] at hdet
    exact zero_ne_one hdet
  rcases huE₀ with ⟨E, rfl⟩
  let φ : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K := ρ.toRingHom.mapMatrix
  let Eρ : (Matrix (Fin n) (Fin n) K)ˣ := Units.map φ.toMonoidHom E
  have hUEV' : U.1 * Eρ.1 * V.1 = 1 := by simpa [Eρ, φ] using hUEV
  have hV_eq : V.1 = Eρ⁻¹.1 * U⁻¹.1 := by
    calc
      V.1 = Eρ⁻¹.1 * U⁻¹.1 * (U.1 * Eρ.1 * V.1) := by simp [Matrix.mul_assoc]
      _ = Eρ⁻¹.1 * U⁻¹.1 := by rw [hUEV', Matrix.mul_one]
  refine ⟨E, U, ρ, hE₀, ?_⟩
  rw [hC₂]
  ext A
  simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_map, AddMonoidHom.mulRight_apply]
  have hmap : ∀ B : Matrix (Fin n) (Fin n) K, (B * E⁻¹.1).map ρ = B.map ρ * Eρ⁻¹.1 :=
    fun B ↦ by simp [Eρ, φ, Matrix.map_mul]
  exact ⟨fun ⟨B, hB, hBA⟩ ↦ ⟨B * E⁻¹.1, ⟨B, hB, rfl⟩,
      by rw [← hBA, hmap, hV_eq]; simp [Matrix.mul_assoc]⟩,
    fun ⟨_, ⟨B, hB, rfl⟩, hBA⟩ ↦ ⟨B, hB,
      by rw [← hBA, hmap, hV_eq]; simp [Matrix.mul_assoc]⟩⟩

/-- Ring isomorphism between centralisers of equivalent additive codes containing the identity. -/
noncomputable def centraliserRingEquivOfIsCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K)))
    (h1₁ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₁)
    (h1₂ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₂) :
    centraliser C₁ ≃+* centraliser C₂ := by
  classical
  have hex := isCodeEquiv_conjugate_of_one_mem h h1₂
  let E := Classical.choose hex
  let U := Classical.choose (Classical.choose_spec hex)
  let ρ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  have hcen := (centraliser_and_codeCentre_eq_mulRight_unit h1₁ E hspec.1).1
  exact (RingEquiv.subringCongr hcen).trans
    (subringConjRingEquiv _ (centraliser C₂) U ρ (mem_centraliser_conj_iff U ρ hspec.2))

/-- Ring isomorphism between centres of equivalent additive codes containing the identity. -/
noncomputable def codeCentreRingEquivOfIsCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K)))
    (h1₁ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₁)
    (h1₂ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₂) :
    codeCentre C₁ ≃+* codeCentre C₂ := by
  classical
  have hex := isCodeEquiv_conjugate_of_one_mem h h1₂
  let E := Classical.choose hex
  let U := Classical.choose (Classical.choose_spec hex)
  let ρ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  have hZ := (centraliser_and_codeCentre_eq_mulRight_unit h1₁ E hspec.1).2
  have hmem : ∀ A : Matrix (Fin n) (Fin n) K,
      A ∈ codeCentre (C₁.map (AddMonoidHom.mulRight E⁻¹.1)) ↔
        U.1 * A.map ρ * U⁻¹.1 ∈ codeCentre C₂ :=
    fun A ↦ and_congr
      (mem_leftIdealiser_conj_iff U U⁻¹ ρ hspec.2 A)
      (mem_centraliser_conj_iff U ρ hspec.2 A)
  exact (RingEquiv.subringCongr hZ).trans (subringConjRingEquiv _ (codeCentre C₂) U ρ hmem)

theorem card_leftIdealiser_eq_of_isCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K))) :
    Nat.card (leftIdealiser C₁) = Nat.card (leftIdealiser C₂) :=
  Nat.card_congr (leftIdealiserRingEquivOfIsCodeEquiv h).toEquiv

theorem card_rightIdealiser_eq_of_isCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K))) :
    Nat.card (rightIdealiser C₁) = Nat.card (rightIdealiser C₂) :=
  Nat.card_congr (rightIdealiserRingEquivOfIsCodeEquiv h).toEquiv

theorem card_centraliser_eq_of_isCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K)))
    (h1₁ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₁)
    (h1₂ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₂) :
    Nat.card (centraliser C₁) = Nat.card (centraliser C₂) :=
  Nat.card_congr (centraliserRingEquivOfIsCodeEquiv h h1₁ h1₂).toEquiv

theorem card_codeCentre_eq_of_isCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K)))
    (h1₁ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₁)
    (h1₂ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₂) :
    Nat.card (codeCentre C₁) = Nat.card (codeCentre C₂) :=
  Nat.card_congr (codeCentreRingEquivOfIsCodeEquiv h h1₁ h1₂).toEquiv

/-- The **nuclear parameters** of an additive rank-metric code $C \le M_n(K)$, given by the tuple
$(|C|, |\mathcal{I}_\ell(C)|, |\mathcal{I}_r(C)|, |\mathrm{Cen}(C)|, |Z(C)|)$. -/
noncomputable def nuclearParameters (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    ℕ × ℕ × ℕ × ℕ × ℕ :=
  (Nat.card C, Nat.card (leftIdealiser C), Nat.card (rightIdealiser C),
    Nat.card (centraliser C), Nat.card (codeCentre C))

/-- Equivalence invariance of the nuclear parameters for additive codes containing the identity. -/
theorem nuclearParameters_eq_of_isCodeEquiv
    {C₁ C₂ : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv (C₁ : Set (Matrix (Fin n) (Fin n) K))
      (C₂ : Set (Matrix (Fin n) (Fin n) K)))
    (h1₁ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₁)
    (h1₂ : (1 : Matrix (Fin n) (Fin n) K) ∈ C₂) :
    nuclearParameters C₁ = nuclearParameters C₂ := by
  have hcardC : Nat.card C₁ = Nat.card C₂ := by
    change Nat.card (C₁ : Set (Matrix (Fin n) (Fin n) K)) =
      Nat.card (C₂ : Set (Matrix (Fin n) (Fin n) K))
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact ncard_eq_of_isCodeEquiv h
  simp only [nuclearParameters, hcardC, card_leftIdealiser_eq_of_isCodeEquiv h,
    card_rightIdealiser_eq_of_isCodeEquiv h, card_centraliser_eq_of_isCodeEquiv h h1₁ h1₂,
    card_codeCentre_eq_of_isCodeEquiv h h1₁ h1₂]

end CentraliserAndNuclearParameters

end Papers.arxiv_2511_05084
