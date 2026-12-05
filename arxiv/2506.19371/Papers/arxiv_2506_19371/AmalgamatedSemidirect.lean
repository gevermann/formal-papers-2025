module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Appendix E: Amalgamated Semidirect Products

Formalization of Appendix E (*Un exercice de théorie des groupes : produits semi-directs
amalgamés*) of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et
$Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`, French original).

## Main declarations

- `conjActionHom`: conjugation action `L →* MulAut K` of a subgroup
  `L ≤ Subgroup.normalizer (K : Set G)`.
- `semidirectMulEquivSup`: isomorphism `K ⋊[conjActionHom K L hL] L ≃* (K ⊔ L : Subgroup G)`
  when `L ≤ Subgroup.normalizer (K : Set G)` and `Disjoint K L` (Appendix E *Proposition*).
- `amalgAntiDiagHom`: the anti-diagonal homomorphism `μ : M →* K ⋊[ψ] L`,
  `m ↦ ⟨(κ m)⁻¹, lam m⟩`.
- `amalgAntiDiagHom_range_normal`: normality of `(amalgAntiDiagHom ψ κ lam h_inner).range` in
  `K ⋊[ψ] L` (Appendix E *Lemme*).
- `AmalgamatedSemidirectProduct`: quotient
  `(K ⋊[ψ] L) ⧸ (amalgAntiDiagHom ψ κ lam h_inner).range` with canonical embeddings `amalgInl`,
  `amalgInr` and universal lift `amalgLift` (Appendix E *Définition*).
- `amalgamatedSemidirectMulEquivSup`: isomorphism from the amalgamated semidirect product of
  `K` and `L` over `M = K ⊓ L` onto `(K ⊔ L : Subgroup G)` when
  `L ≤ Subgroup.normalizer (K : Set G)` (Appendix E *Corollaire*).

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`, lines 3106–3128 (Appendix E *Proposition*):
  `semidirectMulEquivSup`.
- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`, lines 3132–3196 and 3263–3280 (amalgamation
  setup and Appendix E *Lemme*): `amalgAntiDiagHom`, `conj_amalgAntiDiagHom`,
  `amalgAntiDiagHom_range_normal`.
- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`, lines 3197–3223 (Appendix E *Définition*):
  `AmalgamatedSemidirectProduct`, `amalgInl`, `amalgInr`, `amalgLift`.
- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`, lines 3224–3261 (Appendix E *Corollaire*):
  `ker_semidirectToSupHom`, `amalgamatedSemidirectMulEquivSup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_19371

section Subgroups

variable {G : Type*} [Group G]

/-- Conjugation action `L →* MulAut K` of a subgroup `L ≤ Subgroup.normalizer (K : Set G)` on
`K`, sending `l : L` to the automorphism `k ↦ l k l⁻¹`. -/
def conjActionHom (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    L →* MulAut K :=
  K.normalizerMonoidHom.comp (Subgroup.inclusion hL)

theorem conjActionHom_def (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    conjActionHom K L hL = K.normalizerMonoidHom.comp (Subgroup.inclusion hL) :=
  rfl

@[simp, grind =]
theorem conjActionHom_apply_coe (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G))
    (l : L) (k : K) :
    ((conjActionHom K L hL l k : K) : G) = (l : G) * (k : G) * (l : G)⁻¹ :=
  rfl

/-- When `L ≤ Subgroup.normalizer (K : Set G)`, every element of `K ⊔ L` is a product `k * l`
with `k ∈ K` and `l ∈ L`. -/
theorem mem_sup_iff_exists_mul {K L : Subgroup G} (hL : L ≤ Subgroup.normalizer (K : Set G))
    (g : G) :
    g ∈ K ⊔ L ↔ ∃ k ∈ K, ∃ l ∈ L, g = k * l := by
  constructor
  · intro hx
    rw [Subgroup.sup_eq_closure] at hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y (hy | hy)
      · exact ⟨y, hy, 1, L.one_mem, (mul_one y).symm⟩
      · exact ⟨1, K.one_mem, y, hy, (one_mul y).symm⟩
    · exact ⟨1, K.one_mem, 1, L.one_mem, (mul_one 1).symm⟩
    · rintro _ _ _ _ ⟨k₁, hk₁, l₁, hl₁, rfl⟩ ⟨k₂, hk₂, l₂, hl₂, rfl⟩
      refine ⟨k₁ * (l₁ * k₂ * l₁⁻¹), K.mul_mem hk₁ ((hL hl₁ k₂).mp hk₂),
        l₁ * l₂, L.mul_mem hl₁ hl₂, ?_⟩
      group
    · rintro _ _ ⟨k, hk, l, hl, rfl⟩
      have hlinv : l⁻¹ ∈ Subgroup.normalizer (K : Set G) :=
        (Subgroup.normalizer (K : Set G)).inv_mem (hL hl)
      have hk' : l⁻¹ * k⁻¹ * l ∈ K := by
        simpa [inv_inv] using (hlinv k⁻¹).mp (K.inv_mem hk)
      refine ⟨l⁻¹ * k⁻¹ * l, hk', l⁻¹, L.inv_mem hl, ?_⟩
      group
  · rintro ⟨k, hk, l, hl, rfl⟩
    exact Subgroup.mul_mem_sup hk hl

/-- The carrier set of `K ⊔ L` equals `{g | ∃ k ∈ K, ∃ l ∈ L, g = k * l}` whenever
`L ≤ Subgroup.normalizer (K : Set G)`. -/
theorem coe_sup_eq_setOf_mul {K L : Subgroup G} (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    ((K ⊔ L : Subgroup G) : Set G) = {g | ∃ k ∈ K, ∃ l ∈ L, g = k * l} := by
  ext g
  exact mem_sup_iff_exists_mul hL g

/-- Multiplication homomorphism `K ⋊[conjActionHom K L hL] L →* (K ⊔ L : Subgroup G)` sending
`⟨k, l⟩` to `k * l`. -/
def semidirectToSupHom (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    K ⋊[conjActionHom K L hL] L →* (K ⊔ L : Subgroup G) where
  toFun x := ⟨(x.left : G) * (x.right : G), Subgroup.mul_mem_sup x.left.2 x.right.2⟩
  map_one' := by
    ext
    simp
  map_mul' x y := by
    ext
    change ((x.left : G) * ((x.right : G) * (y.left : G) * (x.right : G)⁻¹)) *
        ((x.right : G) * (y.right : G)) =
      ((x.left : G) * (x.right : G)) * ((y.left : G) * (y.right : G))
    group

theorem semidirectToSupHom_def (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G))
    (x : K ⋊[conjActionHom K L hL] L) :
    semidirectToSupHom K L hL x =
      ⟨(x.left : G) * (x.right : G), Subgroup.mul_mem_sup x.left.2 x.right.2⟩ :=
  rfl

@[simp, grind =]
theorem semidirectToSupHom_apply_coe (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G))
    (x : K ⋊[conjActionHom K L hL] L) :
    ((semidirectToSupHom K L hL x : (K ⊔ L : Subgroup G)) : G) = (x.left : G) * (x.right : G) :=
  rfl

/-- When `L ≤ Subgroup.normalizer (K : Set G)`, `semidirectToSupHom K L hL` is surjective onto
`K ⊔ L`. -/
theorem semidirectToSupHom_surjective {K L : Subgroup G}
    (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    Function.Surjective (semidirectToSupHom K L hL) := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hk, l, hl, rfl⟩ := (mem_sup_iff_exists_mul hL g).mp hg
  exact ⟨⟨⟨k, hk⟩, ⟨l, hl⟩⟩, rfl⟩

/-- When `L ≤ Subgroup.normalizer (K : Set G)` and `Disjoint K L`, `semidirectToSupHom K L hL`
is injective. -/
theorem semidirectToSupHom_injective_of_disjoint {K L : Subgroup G}
    (hL : L ≤ Subgroup.normalizer (K : Set G)) (hdisj : Disjoint K L) :
    Function.Injective (semidirectToSupHom K L hL) := by
  intro x y hxy
  have hmul : (x.left : G) * (x.right : G) = (y.left : G) * (y.right : G) :=
    congrArg Subtype.val hxy
  have heq : (y.left : G)⁻¹ * (x.left : G) = (y.right : G) * (x.right : G)⁻¹ := by
    calc
      (y.left : G)⁻¹ * (x.left : G) =
          (y.left : G)⁻¹ * ((x.left : G) * (x.right : G)) * (x.right : G)⁻¹ := by group
      _ = (y.left : G)⁻¹ * ((y.left : G) * (y.right : G)) * (x.right : G)⁻¹ := by rw [hmul]
      _ = (y.right : G) * (x.right : G)⁻¹ := by group
  have hkMem : (y.left : G)⁻¹ * (x.left : G) ∈ K :=
    K.mul_mem (K.inv_mem y.left.2) x.left.2
  have hlMem : (y.left : G)⁻¹ * (x.left : G) ∈ L := by
    rw [heq]
    exact L.mul_mem y.right.2 (L.inv_mem x.right.2)
  have h1 : (y.left : G)⁻¹ * (x.left : G) = 1 :=
    Subgroup.disjoint_def.mp hdisj hkMem hlMem
  have h2 : (y.right : G) * (x.right : G)⁻¹ = 1 := heq.symm.trans h1
  ext
  · exact (inv_mul_eq_one.mp h1).symm
  · exact (mul_inv_eq_one.mp h2).symm

/-- **Appendix E Proposition**: If `K` and `L` are subgroups of `G` with
`L ≤ Subgroup.normalizer (K : Set G)` and `Disjoint K L`, then `K ⋊[conjActionHom K L hL] L` is
isomorphic to `K ⊔ L` via `(k, l) ↦ k * l`. -/
noncomputable def semidirectMulEquivSup (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G)) (hdisj : Disjoint K L) :
    K ⋊[conjActionHom K L hL] L ≃* (K ⊔ L : Subgroup G) :=
  MulEquiv.ofBijective (semidirectToSupHom K L hL)
    ⟨semidirectToSupHom_injective_of_disjoint hL hdisj, semidirectToSupHom_surjective hL⟩

theorem semidirectMulEquivSup_def (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G))
    (hdisj : Disjoint K L) (x : K ⋊[conjActionHom K L hL] L) :
    semidirectMulEquivSup K L hL hdisj x = semidirectToSupHom K L hL x :=
  rfl

@[simp, grind =]
theorem semidirectMulEquivSup_apply_coe (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G)) (hdisj : Disjoint K L)
    (x : K ⋊[conjActionHom K L hL] L) :
    ((semidirectMulEquivSup K L hL hdisj x : (K ⊔ L : Subgroup G)) : G) =
      (x.left : G) * (x.right : G) :=
  rfl

@[simp]
theorem semidirectMulEquivSup_symm_mul (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G)) (hdisj : Disjoint K L) (k : K) (l : L) :
    (semidirectMulEquivSup K L hL hdisj).symm ⟨(k : G) * (l : G), Subgroup.mul_mem_sup k.2 l.2⟩ =
      ⟨k, l⟩ :=
  (semidirectMulEquivSup K L hL hdisj).symm_apply_apply ⟨k, l⟩

end Subgroups

section Amalgamation

variable {K L M : Type*} [Group K] [Group L] [Group M]

/-- Equivalence between relational equivariance `lam m' = l * lam m * l⁻¹ → ψ l (κ m) = κ m'`
and the explicit `(Equiv.ofInjective lam hlam).symm` formulation when `lam` is injective and has
normal range in `L`. -/
theorem equivariance_iff_ofInjective {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    (hlam : Function.Injective lam) (h_norm : (lam.range).Normal) :
    (∀ (l : L) (m m' : M), lam m' = l * lam m * l⁻¹ → ψ l (κ m) = κ m') ↔
      ∀ (l : L) (m : M),
        ψ l (κ m) =
          κ ((Equiv.ofInjective lam hlam).symm
            ⟨l * lam m * l⁻¹, h_norm.conj_mem _ ⟨m, rfl⟩ l⟩) := by
  constructor
  · intro h l m
    apply h l m
    exact congrArg Subtype.val
      ((Equiv.ofInjective lam hlam).apply_symm_apply
        ⟨l * lam m * l⁻¹, h_norm.conj_mem _ ⟨m, rfl⟩ l⟩)
  · intro h l m m' hm'
    rw [h l m]
    congr 1
    apply (Equiv.ofInjective lam hlam).injective
    have happly :=
      (Equiv.ofInjective lam hlam).apply_symm_apply
        ⟨l * lam m * l⁻¹, h_norm.conj_mem _ ⟨m, rfl⟩ l⟩
    exact happly.trans (Subtype.ext hm'.symm)

/-- The anti-diagonal embedding `μ : M →* K ⋊[ψ] L`, `m ↦ ⟨(κ m)⁻¹, lam m⟩`, when `ψ ∘ lam`
acts by conjugation via `κ`. -/
def amalgAntiDiagHom (ψ : L →* MulAut K) (κ : M →* K) (lam : M →* L)
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹) :
    M →* K ⋊[ψ] L where
  toFun m := ⟨(κ m)⁻¹, lam m⟩
  map_one' := by
    ext
    · simp
    · simp
  map_mul' m m' := by
    ext
    · simp only [SemidirectProduct.mul_left, map_mul, mul_inv_rev, h_inner]
      group
    · simp

theorem amalgAntiDiagHom_def (ψ : L →* MulAut K) (κ : M →* K) (lam : M →* L)
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹) (m : M) :
    amalgAntiDiagHom ψ κ lam h_inner m = ⟨(κ m)⁻¹, lam m⟩ :=
  rfl

@[simp, grind =]
theorem amalgAntiDiagHom_left (ψ : L →* MulAut K) (κ : M →* K) (lam : M →* L)
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹) (m : M) :
    (amalgAntiDiagHom ψ κ lam h_inner m).left = (κ m)⁻¹ :=
  rfl

@[simp, grind =]
theorem amalgAntiDiagHom_right (ψ : L →* MulAut K) (κ : M →* K) (lam : M →* L)
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹) (m : M) :
    (amalgAntiDiagHom ψ κ lam h_inner m).right = lam m :=
  rfl

/-- `amalgAntiDiagHom` is injective whenever `κ` is injective. -/
theorem amalgAntiDiagHom_injective_of_left {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹)
    (hκ : Function.Injective κ) :
    Function.Injective (amalgAntiDiagHom ψ κ lam h_inner) := by
  intro m₁ m₂ hm
  have hleft : (κ m₁)⁻¹ = (κ m₂)⁻¹ := congrArg SemidirectProduct.left hm
  exact hκ (inv_injective hleft)

/-- `amalgAntiDiagHom` is injective whenever `lam` is injective. -/
theorem amalgAntiDiagHom_injective_of_right {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹)
    (hlam : Function.Injective lam) :
    Function.Injective (amalgAntiDiagHom ψ κ lam h_inner) := by
  intro m₁ m₂ hm
  exact hlam (congrArg SemidirectProduct.right hm)

/-- Conjugation formula `x * μ(m) * x⁻¹ = μ(m')` in `K ⋊[ψ] L` whenever
`lam m' = x.right * lam m * x.right⁻¹`. -/
theorem conj_amalgAntiDiagHom {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    (h_equiv : ∀ (l : L) (m m' : M), lam m' = l * lam m * l⁻¹ → ψ l (κ m) = κ m')
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹)
    (x : K ⋊[ψ] L) {m m' : M} (hm' : lam m' = x.right * lam m * x.right⁻¹) :
    x * amalgAntiDiagHom ψ κ lam h_inner m * x⁻¹ = amalgAntiDiagHom ψ κ lam h_inner m' := by
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, amalgAntiDiagHom_left, amalgAntiDiagHom_right]
    have h1 : ψ x.right (κ m)⁻¹ = (κ m')⁻¹ := by
      rw [map_inv, h_equiv x.right m m' hm']
    have h2 : ψ (x.right * lam m) (ψ x.right⁻¹ x.left⁻¹) = κ m' * x.left⁻¹ * (κ m')⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, congrArg ψ hm'.symm, h_inner]
    rw [h1, h2]
    group
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      amalgAntiDiagHom_right, hm']

/-- **Appendix E Lemma**: Under the equivariance and innerness conditions on `(ψ, κ, lam)`, the
image `(amalgAntiDiagHom ψ κ lam h_inner).range` is a normal subgroup of `K ⋊[ψ] L`. -/
theorem amalgAntiDiagHom_range_normal {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    (h_norm : (lam.range).Normal)
    (h_equiv : ∀ (l : L) (m m' : M), lam m' = l * lam m * l⁻¹ → ψ l (κ m) = κ m')
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹) :
    (amalgAntiDiagHom ψ κ lam h_inner).range.Normal where
  conj_mem := by
    rintro _ ⟨m, rfl⟩ x
    obtain ⟨m', hm'⟩ := h_norm.conj_mem (lam m) ⟨m, rfl⟩ x.right
    exact ⟨m', (conj_amalgAntiDiagHom h_equiv h_inner x hm').symm⟩

/-- **Appendix E Definition**: The amalgamated semidirect product `K ⋊_{ψ, M} L` defined as
the quotient `(K ⋊[ψ] L) ⧸ (amalgAntiDiagHom ψ κ lam h_inner).range`. -/
def AmalgamatedSemidirectProduct (ψ : L →* MulAut K) (κ : M →* K) (lam : M →* L)
    (h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹) : Type _ :=
  (K ⋊[ψ] L) ⧸ (amalgAntiDiagHom ψ κ lam h_inner).range

instance instGroupAmalgamatedSemidirectProduct {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] :
    Group (AmalgamatedSemidirectProduct ψ κ lam h_inner) :=
  QuotientGroup.Quotient.group _

/-- Quotient homomorphism `K ⋊[ψ] L →* AmalgamatedSemidirectProduct ψ κ lam h_inner`. -/
def amalgQuotientMk {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] :
    K ⋊[ψ] L →* AmalgamatedSemidirectProduct ψ κ lam h_inner :=
  QuotientGroup.mk' (amalgAntiDiagHom ψ κ lam h_inner).range

theorem amalgQuotientMk_surjective {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] :
    Function.Surjective (amalgQuotientMk (h_inner := h_inner)) :=
  QuotientGroup.mk'_surjective _

theorem amalgQuotientMk_eq_iff {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] (x y : K ⋊[ψ] L) :
    amalgQuotientMk (h_inner := h_inner) x = amalgQuotientMk (h_inner := h_inner) y ↔
      x⁻¹ * y ∈ (amalgAntiDiagHom ψ κ lam h_inner).range :=
  QuotientGroup.eq

/-- Canonical left homomorphism `K →* AmalgamatedSemidirectProduct ψ κ lam h_inner`. -/
def amalgInl {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] :
    K →* AmalgamatedSemidirectProduct ψ κ lam h_inner :=
  (amalgQuotientMk (h_inner := h_inner)).comp SemidirectProduct.inl

/-- Canonical right homomorphism `L →* AmalgamatedSemidirectProduct ψ κ lam h_inner`. -/
def amalgInr {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] :
    L →* AmalgamatedSemidirectProduct ψ κ lam h_inner :=
  (amalgQuotientMk (h_inner := h_inner)).comp SemidirectProduct.inr

theorem amalgInl_def {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] (k : K) :
    amalgInl (h_inner := h_inner) k =
      amalgQuotientMk (h_inner := h_inner) (SemidirectProduct.inl k) :=
  rfl

theorem amalgInr_def {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] (l : L) :
    amalgInr (h_inner := h_inner) l =
      amalgQuotientMk (h_inner := h_inner) (SemidirectProduct.inr l) :=
  rfl

/-- Every element `amalgQuotientMk x` decomposes as `amalgInl x.left * amalgInr x.right`. -/
theorem amalgInl_mul_amalgInr_eq {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] (x : K ⋊[ψ] L) :
    amalgInl (h_inner := h_inner) x.left * amalgInr (h_inner := h_inner) x.right =
      amalgQuotientMk (h_inner := h_inner) x := by
  simp only [amalgInl, amalgInr, MonoidHom.comp_apply, ← map_mul,
    SemidirectProduct.inl_left_mul_inr_right]

/-- The amalgamating relation `amalgInl (κ m) = amalgInr (lam m)` in
`AmalgamatedSemidirectProduct`. -/
theorem amalgInl_kappa_eq_amalgInr_lambda {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] (m : M) :
    amalgInl (h_inner := h_inner) (κ m) = amalgInr (h_inner := h_inner) (lam m) := by
  rw [amalgInl_def, amalgInr_def, amalgQuotientMk_eq_iff]
  refine ⟨m, ?_⟩
  ext
  · simp
  · simp

/-- Conjugation of `amalgInl k` by `amalgInr l` equals `amalgInl (ψ l k)`. -/
theorem amalgInr_conj_amalgInl {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] (l : L) (k : K) :
    amalgInr (h_inner := h_inner) l * amalgInl (h_inner := h_inner) k *
        (amalgInr (h_inner := h_inner) l)⁻¹ =
      amalgInl (h_inner := h_inner) (ψ l k) := by
  simp only [amalgInl, amalgInr, MonoidHom.comp_apply, ← map_inv, ← map_mul,
    SemidirectProduct.inl_aut]

/-- `amalgInl` is injective whenever `lam` is injective. -/
theorem amalgInl_injective {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    (hlam : Function.Injective lam) :
    Function.Injective (amalgInl (h_inner := h_inner)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro k hk
  rw [MonoidHom.mem_ker, amalgInl_def, ← map_one (amalgQuotientMk (h_inner := h_inner)),
    amalgQuotientMk_eq_iff] at hk
  obtain ⟨m, hm⟩ := hk
  have hm_right : (amalgAntiDiagHom ψ κ lam h_inner m).right =
      ((SemidirectProduct.inl k : K ⋊[ψ] L)⁻¹ * 1).right :=
    congrArg SemidirectProduct.right hm
  simp only [amalgAntiDiagHom_right, mul_one, SemidirectProduct.inv_right,
    SemidirectProduct.right_inl, inv_one] at hm_right
  have hm_eq : m = 1 := hlam (hm_right.trans (map_one lam).symm)
  have hm_left : (amalgAntiDiagHom ψ κ lam h_inner m).left =
      ((SemidirectProduct.inl k : K ⋊[ψ] L)⁻¹ * 1).left :=
    congrArg SemidirectProduct.left hm
  simp only [amalgAntiDiagHom_left, mul_one, SemidirectProduct.inv_left,
    SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply,
    SemidirectProduct.left_inl] at hm_left
  rw [hm_eq, map_one, inv_one] at hm_left
  exact inv_eq_one.mp hm_left.symm

/-- `amalgInr` is injective whenever `κ` is injective. -/
theorem amalgInr_injective {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    (hκ : Function.Injective κ) :
    Function.Injective (amalgInr (h_inner := h_inner)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro l hl
  rw [MonoidHom.mem_ker, amalgInr_def, ← map_one (amalgQuotientMk (h_inner := h_inner)),
    amalgQuotientMk_eq_iff] at hl
  obtain ⟨m, hm⟩ := hl
  have hm_left : (amalgAntiDiagHom ψ κ lam h_inner m).left =
      ((SemidirectProduct.inr l : K ⋊[ψ] L)⁻¹ * 1).left :=
    congrArg SemidirectProduct.left hm
  simp only [amalgAntiDiagHom_left, mul_one, SemidirectProduct.inv_left,
    SemidirectProduct.left_inr, inv_one, map_one] at hm_left
  have hm_eq : m = 1 := hκ ((inv_eq_one.mp hm_left).trans (map_one κ).symm)
  have hm_right : (amalgAntiDiagHom ψ κ lam h_inner m).right =
      ((SemidirectProduct.inr l : K ⋊[ψ] L)⁻¹ * 1).right :=
    congrArg SemidirectProduct.right hm
  simp only [amalgAntiDiagHom_right, mul_one, SemidirectProduct.inv_right,
    SemidirectProduct.right_inr] at hm_right
  have hl_inv : l⁻¹ = 1 := hm_right.symm.trans (by rw [hm_eq, map_one])
  exact inv_eq_one.mp hl_inv

/-- The images of `amalgInl` and `amalgInr` intersect precisely in the common image of `M`. -/
theorem range_amalgInl_inf_range_amalgInr {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal] :
    (amalgInl (h_inner := h_inner)).range ⊓ (amalgInr (h_inner := h_inner)).range =
      ((amalgInl (h_inner := h_inner)).comp κ).range := by
  ext z
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, MonoidHom.comp_apply]
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
    rw [amalgInl_def, amalgInr_def, amalgQuotientMk_eq_iff] at hl
    obtain ⟨m, hm⟩ := hl
    have hm_right : (amalgAntiDiagHom ψ κ lam h_inner m).right =
        ((SemidirectProduct.inr l : K ⋊[ψ] L)⁻¹ * SemidirectProduct.inl k).right :=
      congrArg SemidirectProduct.right hm
    simp only [amalgAntiDiagHom_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one] at hm_right
    have hm_left : (amalgAntiDiagHom ψ κ lam h_inner m).left =
        ((SemidirectProduct.inr l : K ⋊[ψ] L)⁻¹ * SemidirectProduct.inl k).left :=
      congrArg SemidirectProduct.left hm
    simp only [amalgAntiDiagHom_left, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, SemidirectProduct.right_inr, SemidirectProduct.left_inr,
      inv_one, SemidirectProduct.left_inl, ← hm_right, h_inner, mul_one, mul_inv_cancel,
      one_mul] at hm_left
    have hk_eq : k = (κ m)⁻¹ := by
      calc
        k = (κ m)⁻¹ * (κ m * k * (κ m)⁻¹) * κ m := by group
        _ = (κ m)⁻¹ * (κ m)⁻¹ * κ m := by rw [← hm_left]
        _ = (κ m)⁻¹ := by group
    exact ⟨m⁻¹, by rw [map_inv, ← hk_eq]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨⟨κ m, rfl⟩, ⟨lam m, (amalgInl_kappa_eq_amalgInr_lambda (h_inner := h_inner) m).symm⟩⟩

/-- Universal property of `AmalgamatedSemidirectProduct`: compatible homomorphisms `fK : K →* H`
and `fL : L →* H` satisfying the semidirect equivariance condition and `fK ∘ κ = fL ∘ lam` descend
uniquely to `AmalgamatedSemidirectProduct ψ κ lam h_inner →* H`. -/
def amalgLift {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    {H : Type*} [Group H] (fK : K →* H) (fL : L →* H)
    (h_act : ∀ (l : L) (k : K), fK (ψ l k) = fL l * fK k * (fL l)⁻¹)
    (h_amalg : ∀ (m : M), fK (κ m) = fL (lam m)) :
    AmalgamatedSemidirectProduct ψ κ lam h_inner →* H :=
  QuotientGroup.lift (amalgAntiDiagHom ψ κ lam h_inner).range
    (SemidirectProduct.lift fK fL fun l ↦ by
      ext k
      exact h_act l k)
    (by
      rintro _ ⟨m, rfl⟩
      simp [SemidirectProduct.lift, h_amalg m])

@[simp]
theorem amalgLift_comp_amalgInl {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    {H : Type*} [Group H] (fK : K →* H) (fL : L →* H)
    (h_act : ∀ (l : L) (k : K), fK (ψ l k) = fL l * fK k * (fL l)⁻¹)
    (h_amalg : ∀ (m : M), fK (κ m) = fL (lam m)) :
    (amalgLift fK fL h_act h_amalg).comp (amalgInl (h_inner := h_inner)) = fK := by
  ext k
  exact SemidirectProduct.lift_inl fK fL (fun l ↦ by ext x; exact h_act l x) k

@[simp]
theorem amalgLift_comp_amalgInr {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    {H : Type*} [Group H] (fK : K →* H) (fL : L →* H)
    (h_act : ∀ (l : L) (k : K), fK (ψ l k) = fL l * fK k * (fL l)⁻¹)
    (h_amalg : ∀ (m : M), fK (κ m) = fL (lam m)) :
    (amalgLift fK fL h_act h_amalg).comp (amalgInr (h_inner := h_inner)) = fL := by
  ext l
  exact SemidirectProduct.lift_inr fK fL (fun g ↦ by ext x; exact h_act g x) l

@[simp]
theorem amalgLift_amalgInl {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    {H : Type*} [Group H] (fK : K →* H) (fL : L →* H)
    (h_act : ∀ (l : L) (k : K), fK (ψ l k) = fL l * fK k * (fL l)⁻¹)
    (h_amalg : ∀ (m : M), fK (κ m) = fL (lam m)) (k : K) :
    amalgLift fK fL h_act h_amalg (amalgInl (h_inner := h_inner) k) = fK k :=
  DFunLike.congr_fun (amalgLift_comp_amalgInl fK fL h_act h_amalg) k

@[simp]
theorem amalgLift_amalgInr {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    {H : Type*} [Group H] (fK : K →* H) (fL : L →* H)
    (h_act : ∀ (l : L) (k : K), fK (ψ l k) = fL l * fK k * (fL l)⁻¹)
    (h_amalg : ∀ (m : M), fK (κ m) = fL (lam m)) (l : L) :
    amalgLift fK fL h_act h_amalg (amalgInr (h_inner := h_inner) l) = fL l :=
  DFunLike.congr_fun (amalgLift_comp_amalgInr fK fL h_act h_amalg) l

/-- Two homomorphisms out of `AmalgamatedSemidirectProduct` are equal if they agree after
precomposition with `amalgInl` and `amalgInr`. -/
theorem amalgHom_ext {ψ : L →* MulAut K} {κ : M →* K} {lam : M →* L}
    {h_inner : ∀ (m : M) (k : K), ψ (lam m) k = κ m * k * (κ m)⁻¹}
    [(amalgAntiDiagHom ψ κ lam h_inner).range.Normal]
    {H : Type*} [Group H] {f g : AmalgamatedSemidirectProduct ψ κ lam h_inner →* H}
    (hK : f.comp (amalgInl (h_inner := h_inner)) = g.comp (amalgInl (h_inner := h_inner)))
    (hL : f.comp (amalgInr (h_inner := h_inner)) = g.comp (amalgInr (h_inner := h_inner))) :
    f = g := by
  apply QuotientGroup.monoidHom_ext
  apply SemidirectProduct.hom_ext
  · exact hK
  · exact hL

end Amalgamation

section InternalAmalgamation

variable {G : Type*} [Group G]

/-- When `L ≤ Subgroup.normalizer (K : Set G)`, the image of `K ⊓ L` inside `L` is a normal
subgroup of `L`. -/
theorem inf_range_inclusion_right_normal (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    ((Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L)).range).Normal where
  conj_mem := by
    rintro _ ⟨m, rfl⟩ l
    have hmK : (l : G) * (m : G) * (l : G)⁻¹ ∈ K := (hL l.2 (m : G)).mp m.2.1
    have hmL : (l : G) * (m : G) * (l : G)⁻¹ ∈ L :=
      L.mul_mem (L.mul_mem l.2 m.2.2) (L.inv_mem l.2)
    refine ⟨⟨(l : G) * (m : G) * (l : G)⁻¹, ⟨hmK, hmL⟩⟩, ?_⟩
    ext
    rfl

/-- Equivariance of `conjActionHom K L hL` on the canonical inclusions of `K ⊓ L`. -/
theorem conjActionHom_inf_equiv (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G))
    (l : L) (m m' : (K ⊓ L : Subgroup G))
    (hm' : Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m' =
      l * Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m * l⁻¹) :
    conjActionHom K L hL l (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m) =
      Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m' := by
  ext
  exact (congrArg Subtype.val hm').symm

/-- Innerness of `conjActionHom K L hL` along `K ⊓ L →* L`. -/
theorem conjActionHom_inf_inner (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G))
    (m : (K ⊓ L : Subgroup G)) (k : K) :
    conjActionHom K L hL (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m) k =
      Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m * k *
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m)⁻¹ := by
  ext
  rfl

/-- The kernel of `semidirectToSupHom K L hL : K ⋊[conjActionHom K L hL] L →* (K ⊔ L : Subgroup G)`
equals the range of the anti-diagonal embedding of `M = K ⊓ L`. -/
theorem ker_semidirectToSupHom (K L : Subgroup G) (hL : L ≤ Subgroup.normalizer (K : Set G)) :
    (semidirectToSupHom K L hL).ker =
      (amalgAntiDiagHom (conjActionHom K L hL)
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
        (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
        (conjActionHom_inf_inner K L hL)).range := by
  ext x
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, semidirectToSupHom_apply_coe, OneMemClass.coe_one,
    MonoidHom.mem_range]
  constructor
  · intro hx
    have hinv : (x.left : G) = (x.right : G)⁻¹ := mul_eq_one_iff_eq_inv.mp hx
    have hrK : (x.right : G) ∈ K := by
      have : ((x.right : G)⁻¹) ∈ K := hinv ▸ x.left.2
      exact K.inv_mem_iff.mp this
    refine ⟨⟨(x.right : G), ⟨hrK, x.right.2⟩⟩, ?_⟩
    ext
    · exact hinv.symm
    · rfl
  · rintro ⟨m, rfl⟩
    simp

/-- **Appendix E Corollary**: If `K` and `L` are subgroups of `G` with
`L ≤ Subgroup.normalizer (K : Set G)`, then the multiplication map `(k, l) ↦ k * l` induces a
group isomorphism from the amalgamated semidirect product of `K` and `L` over `M = K ⊓ L` onto
`K ⊔ L`. -/
noncomputable def amalgamatedSemidirectMulEquivSup (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G))
    [(amalgAntiDiagHom (conjActionHom K L hL)
      (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
      (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
      (conjActionHom_inf_inner K L hL)).range.Normal] :
    AmalgamatedSemidirectProduct (conjActionHom K L hL)
      (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
      (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
      (conjActionHom_inf_inner K L hL) ≃* (K ⊔ L : Subgroup G) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_semidirectToSupHom K L hL).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (semidirectToSupHom K L hL)
      (semidirectToSupHom_surjective hL))

@[simp]
theorem amalgamatedSemidirectMulEquivSup_mk_coe (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G))
    [(amalgAntiDiagHom (conjActionHom K L hL)
      (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
      (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
      (conjActionHom_inf_inner K L hL)).range.Normal]
    (x : K ⋊[conjActionHom K L hL] L) :
    ((amalgamatedSemidirectMulEquivSup K L hL
      (amalgQuotientMk (h_inner := conjActionHom_inf_inner K L hL) x) :
      (K ⊔ L : Subgroup G)) : G) = (x.left : G) * (x.right : G) :=
  rfl

@[simp]
theorem amalgamatedSemidirectMulEquivSup_amalgInl_coe (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G))
    [(amalgAntiDiagHom (conjActionHom K L hL)
      (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
      (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
      (conjActionHom_inf_inner K L hL)).range.Normal]
    (k : K) :
    ((amalgamatedSemidirectMulEquivSup K L hL
      (amalgInl (h_inner := conjActionHom_inf_inner K L hL) k) :
      (K ⊔ L : Subgroup G)) : G) = (k : G) := by
  change (k : G) * (1 : G) = (k : G)
  exact mul_one (k : G)

@[simp]
theorem amalgamatedSemidirectMulEquivSup_amalgInr_coe (K L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (K : Set G))
    [(amalgAntiDiagHom (conjActionHom K L hL)
      (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
      (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
      (conjActionHom_inf_inner K L hL)).range.Normal]
    (l : L) :
    ((amalgamatedSemidirectMulEquivSup K L hL
      (amalgInr (h_inner := conjActionHom_inf_inner K L hL) l) :
      (K ⊔ L : Subgroup G)) : G) = (l : G) := by
  change (1 : G) * (l : G) = (l : G)
  exact one_mul (l : G)

end InternalAmalgamation

section NonTrivialExample

private abbrev q8RotSubgroup : Subgroup (QuaternionGroup 2) :=
  Subgroup.zpowers (QuaternionGroup.a (1 : ZMod (2 * 2)))

private abbrev q8ReflSubgroup : Subgroup (QuaternionGroup 2) :=
  Subgroup.zpowers (QuaternionGroup.xa (0 : ZMod (2 * 2)))

private theorem q8Refl_le_normalizer :
    q8ReflSubgroup ≤ Subgroup.normalizer (q8RotSubgroup : Set (QuaternionGroup 2)) := by
  rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
  intro h
  have hconj :
      QuaternionGroup.xa (0 : ZMod (2 * 2)) * QuaternionGroup.a (1 : ZMod (2 * 2)) *
        (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹ =
      (QuaternionGroup.a (1 : ZMod (2 * 2)))⁻¹ := by
    decide
  have hconjInv :
      (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹ * QuaternionGroup.a (1 : ZMod (2 * 2)) *
        QuaternionGroup.xa (0 : ZMod (2 * 2)) =
      (QuaternionGroup.a (1 : ZMod (2 * 2)))⁻¹ := by
    decide
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    dsimp only
    rw [zpow_neg, ← conj_zpow, hconj, inv_zpow]
  · rintro ⟨n, hn⟩
    have h1 :
        (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹ *
          (QuaternionGroup.xa (0 : ZMod (2 * 2)) * h *
            (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹) *
          QuaternionGroup.xa (0 : ZMod (2 * 2)) = h := by
      group
    rw [← h1, ← hn]
    refine ⟨-n, ?_⟩
    dsimp only
    have hconj_n := conj_zpow (a := (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹)
      (b := QuaternionGroup.a (1 : ZMod (2 * 2))) (i := n)
    rw [inv_inv, hconjInv, inv_zpow] at hconj_n
    exact (zpow_neg _ _).trans hconj_n

/-- Non-vacuity and non-triviality check: inside the quaternion group `QuaternionGroup 2` (`Q₈`),
the cyclic subgroups `K = ⟨a 1⟩` and `L = ⟨xa 0⟩` satisfy `L ≤ N(K)`, have nontrivial overlap
`K ⊓ L ≠ ⊥`, and yield a genuinely non-abelian `AmalgamatedSemidirectProduct`. -/
theorem exists_nonabelian_amalgamatedSemidirectProduct :
    ∃ (K L : Subgroup (QuaternionGroup 2))
      (hL : L ≤ Subgroup.normalizer (K : Set (QuaternionGroup 2)))
      (_ : (amalgAntiDiagHom (conjActionHom K L hL)
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
        (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
        (conjActionHom_inf_inner K L hL)).range.Normal),
      K ⊓ L ≠ ⊥ ∧
        ∃ x y : AmalgamatedSemidirectProduct (conjActionHom K L hL)
          (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
          (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
          (conjActionHom_inf_inner K L hL),
          x * y ≠ y * x := by
  have hN := amalgAntiDiagHom_range_normal
    (inf_range_inclusion_right_normal q8RotSubgroup q8ReflSubgroup q8Refl_le_normalizer)
    (conjActionHom_inf_equiv q8RotSubgroup q8ReflSubgroup q8Refl_le_normalizer)
    (conjActionHom_inf_inner q8RotSubgroup q8ReflSubgroup q8Refl_le_normalizer)
  refine ⟨q8RotSubgroup, q8ReflSubgroup, q8Refl_le_normalizer, hN, ?_, ?_⟩
  · intro hbot
    have ha2K : QuaternionGroup.a (2 : ZMod (2 * 2)) ∈ q8RotSubgroup :=
      ⟨2, by decide⟩
    have ha2L : QuaternionGroup.a (2 : ZMod (2 * 2)) ∈ q8ReflSubgroup :=
      ⟨2, by decide⟩
    have ha2 : QuaternionGroup.a (2 : ZMod (2 * 2)) ∈ (⊥ : Subgroup (QuaternionGroup 2)) :=
      hbot ▸ Subgroup.mem_inf.mpr ⟨ha2K, ha2L⟩
    have hne : QuaternionGroup.a (2 : ZMod (2 * 2)) ≠ 1 := by decide
    exact hne (Subgroup.mem_bot.mp ha2)
  · let e := amalgamatedSemidirectMulEquivSup q8RotSubgroup q8ReflSubgroup q8Refl_le_normalizer
    have ha1 : QuaternionGroup.a (1 : ZMod (2 * 2)) ∈ q8RotSubgroup ⊔ q8ReflSubgroup :=
      Subgroup.mem_sup_left ⟨1, by decide⟩
    have hxa0 : QuaternionGroup.xa (0 : ZMod (2 * 2)) ∈ q8RotSubgroup ⊔ q8ReflSubgroup :=
      Subgroup.mem_sup_right ⟨1, by decide⟩
    refine ⟨e.symm ⟨QuaternionGroup.a (1 : ZMod (2 * 2)), ha1⟩,
      e.symm ⟨QuaternionGroup.xa (0 : ZMod (2 * 2)), hxa0⟩, ?_⟩
    intro hcomm
    have hval := congrArg (fun z ↦ (e z : QuaternionGroup 2)) hcomm
    simp only [map_mul, MulEquiv.apply_symm_apply, Subgroup.coe_mul] at hval
    exact absurd hval (by decide)

end NonTrivialExample

end Papers.arxiv_2506_19371
